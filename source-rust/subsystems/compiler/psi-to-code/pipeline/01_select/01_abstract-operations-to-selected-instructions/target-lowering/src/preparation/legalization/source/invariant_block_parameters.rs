// Canonicalizes loop- and state-invariant structural and scalar block parameters on
// `LegalizedScalarFunction` by rewriting uses directly to their strictly dominating root.
//
// Omega lowers loops and state machines into nested machines whose live borrows
// (`src: @[u8]`, `ts: @mutable TokenStream`, etc.) and invariant scalars are passed as
// explicit block parameters across every transition edge. When every reachable incoming
// path supplies the same whole, unprojected, strictly dominating root with matching type,
// access, multiplicity, and qualifications, we eliminate the block parameter so
// downstream lowering avoids per-block stack slots, edge copies, and bridge blocks
// without altering values, aliasing, ownership, cleanup, effects, or proofs.
//
// How it works:
// 1. `CfgDominance::compute` builds reachability, reverse postorder, Cooper-Harvey-Kennedy
//    immediate dominators, and Euler-tour `(tin, tout)` timestamps so every dominance
//    query runs in O(1).
// 2. Both `eliminate_structural` and `eliminate_scalar` run a two-pass flat-lattice
//    worklist (`Top -> Candidate(root) -> Bottom`). Pass 1 finds roots defined outside
//    the candidate set (entry parameters, entry-block owned homes when entry has no
//    predecessors, or established byte views). Pass 2 catches inner loops that are
//    invariant over a strictly dominating outer block parameter that varied in Pass 1.
// 3. Before mutating anything, we drop any candidate whose target root is itself being
//    eliminated, then audit every occurrence across all blocks (including unreachable
//    blocks) and fail closed on any unsupported instruction or non-dominated use.
// 4. Surviving parameters are renumbered consistently across block declarations,
//    `structural_places`, and embedded `StructuralParameterDeclaration` copies, and all
//    uses and edge bindings are rewritten in place.
//
// Scope boundary: we intentionally leave projected borrows, non-unrestricted
// multiplicities, qualified parameters, `StructuralCase` payload targets, and any
// parameter touched by reference-graph, system, foreign, atomic, claim, or lifecycle
// instructions as explicit block parameters. Downstream stages rely on those explicit
// custody boundaries and should not have to reconstruct them.
//
// Provenance: unit tests live in `tests.rs` and `tests/call_operands.rs`.

use crate::target_lowering::dense_id_map::{DenseIdMap, DenseIdSet};

use abstract_operations::{StructuralCopyPath, StructuralScalarStoreDestination};
use calling_conventions::ValuePlacement;
use legalized_operations::{
    InvariantScalarParameter, LegalizedDescriptorOrigin, LegalizedRuntimeIndexOperand,
    LegalizedScalarArgument, LegalizedScalarBlock, LegalizedScalarCall, LegalizedScalarFunction,
    LegalizedScalarInstruction, LegalizedScalarInstructionKind as Kind, LegalizedScalarReturnValue,
    LegalizedScalarSuccessor, LegalizedScalarTerminator as Terminator, LegalizedStructuralBinding,
    LegalizedStructuralCaseSource, LegalizedStructuralContract,
};
use operation_evidence::provenance::ValueDefinitionSite;
use semantic_vocabulary::{
    BlockId, ClosedScalarType, OperationId, PlaceId, StructuralPlaceKind, StructuralTypeId, ValueId,
};
use target_vocabulary::TargetStructuralArgumentSource;
use terminal_psi::{
    RecordFieldValue, StructuralAccess, StructuralMultiplicity, StructuralOperationResult,
    StructuralParameterDeclaration, StructuralPathSegment,
};

pub(crate) fn eliminate(function: &mut LegalizedScalarFunction) -> Vec<InvariantScalarParameter> {
    if function.blocks.len() <= 1 {
        return Vec::new();
    }
    let mut has_non_entry_structural = false;
    let mut has_non_entry_scalar = false;
    for block in &function.blocks {
        if block.id == function.entry_block {
            continue;
        }
        has_non_entry_structural |= !block.structural_parameters.is_empty();
        has_non_entry_scalar |= !block.parameters.is_empty();
        if has_non_entry_structural && has_non_entry_scalar {
            break;
        }
    }
    if !has_non_entry_structural && !has_non_entry_scalar {
        return Vec::new();
    }
    let Some(dominance) = CfgDominance::compute(function) else {
        return Vec::new();
    };
    if has_non_entry_structural {
        eliminate_structural(function, &dominance);
    }
    let mut eliminated = Vec::new();
    if has_non_entry_scalar {
        eliminate_scalar(function, &dominance, &mut eliminated);
    }
    eliminated
}

struct CfgDominance {
    entry_idx: usize, // Index of `function.entry_block` in `function.blocks`.
    entry_has_predecessors: bool, // Blocks entry-block owned homes from acting as loop-invariant roots when entry is a loop header.
    reachable: Vec<bool>, // Indexed by block index; unreachable blocks are excluded from lattice edges but still audited.
    tin: Vec<u32>,        // Dominator-tree Euler-tour entry timestamp; 0 for unreachable blocks.
    tout: Vec<u32>, // Dominator-tree Euler-tour exit timestamp; `a` dominates `b` iff `tin[a] <= tin[b]` and `tout[b] <= tout[a]`.
}

impl CfgDominance {
    fn compute(function: &LegalizedScalarFunction) -> Option<Self> {
        let block_count = function.blocks.len();
        let entry_idx = function.block_index(function.entry_block)?;
        let mut succ_offsets = Vec::with_capacity(block_count + 1);
        let mut succ_targets = Vec::with_capacity(block_count.saturating_mul(2));
        succ_offsets.push(0);
        for block in &function.blocks {
            let mut missing_target = false;
            visit_terminator_targets(&block.terminator, |target| {
                if !missing_target {
                    if let Some(target_idx) = function.block_index(target) {
                        succ_targets.push(target_idx);
                    } else {
                        missing_target = true;
                    }
                }
            });
            if missing_target {
                return None;
            }
            succ_offsets.push(succ_targets.len());
        }

        // Compute reachability and reverse postorder via iterative DFS from entry.
        let mut reachable = vec![false; block_count];
        let mut rpo = Vec::with_capacity(block_count);
        let mut stack: Vec<(usize, usize)> = vec![(entry_idx, succ_offsets[entry_idx])];
        reachable[entry_idx] = true;
        while let Some((node, edge_cursor)) = stack.pop() {
            let edge_end = succ_offsets[node + 1];
            if edge_cursor < edge_end {
                stack.push((node, edge_cursor + 1));
                let succ = succ_targets[edge_cursor];
                if !reachable[succ] {
                    reachable[succ] = true;
                    stack.push((succ, succ_offsets[succ]));
                }
            } else {
                rpo.push(node);
            }
        }
        rpo.reverse();

        let mut rpo_index = vec![usize::MAX; block_count];
        for (order_pos, &block_index) in rpo.iter().enumerate() {
            rpo_index[block_index] = order_pos;
        }

        let mut pred_counts = vec![0usize; block_count];
        let mut total_reachable_edges = 0usize;
        for &source_block in &rpo {
            for &target_block in
                &succ_targets[succ_offsets[source_block]..succ_offsets[source_block + 1]]
            {
                pred_counts[target_block] += 1;
                total_reachable_edges += 1;
            }
        }
        let entry_has_predecessors = pred_counts[entry_idx] != 0;
        let mut pred_offsets = Vec::with_capacity(block_count + 1);
        let mut pred_cursor = Vec::with_capacity(block_count);
        let mut running = 0usize;
        pred_offsets.push(0);
        for &count in &pred_counts {
            pred_cursor.push(running);
            running += count;
            pred_offsets.push(running);
        }
        let mut pred_targets = vec![0usize; total_reachable_edges];
        for &source_block in &rpo {
            for &target_block in
                &succ_targets[succ_offsets[source_block]..succ_offsets[source_block + 1]]
            {
                let slot = pred_cursor[target_block];
                pred_targets[slot] = source_block;
                pred_cursor[target_block] = slot + 1;
            }
        }

        // Cooper-Harvey-Kennedy immediate dominators in O(B) space.
        let mut idom = vec![usize::MAX; block_count];
        idom[entry_idx] = entry_idx;
        let intersect = |mut left: usize, mut right: usize, idom: &[usize]| -> usize {
            while left != right {
                while rpo_index[left] > rpo_index[right] {
                    left = idom[left];
                }
                while rpo_index[right] > rpo_index[left] {
                    right = idom[right];
                }
            }
            left
        };
        let mut changed = true;
        while changed {
            changed = false;
            for &block_index in rpo.iter().skip(1) {
                let mut new_idom = usize::MAX;
                for &pred_index in
                    &pred_targets[pred_offsets[block_index]..pred_offsets[block_index + 1]]
                {
                    if idom[pred_index] != usize::MAX {
                        new_idom = if new_idom == usize::MAX {
                            pred_index
                        } else {
                            intersect(pred_index, new_idom, &idom)
                        };
                    }
                }
                if new_idom != usize::MAX && idom[block_index] != new_idom {
                    idom[block_index] = new_idom;
                    changed = true;
                }
            }
        }

        // Build CSR dominator-tree children and compute Euler-tour `(tin, tout)`
        // timestamps so every `dominates(a, b)` query runs in O(1) time.
        let mut child_counts = vec![0usize; block_count];
        let mut total_children = 0usize;
        for (block_index, &parent_index) in idom.iter().enumerate() {
            if block_index != entry_idx && parent_index != usize::MAX {
                child_counts[parent_index] += 1;
                total_children += 1;
            }
        }
        let mut child_offsets = Vec::with_capacity(block_count + 1);
        let mut child_cursors = Vec::with_capacity(block_count);
        let mut child_running = 0usize;
        child_offsets.push(0);
        for &count in &child_counts {
            child_cursors.push(child_running);
            child_running += count;
            child_offsets.push(child_running);
        }
        let mut child_targets = vec![0usize; total_children];
        for (block_index, &parent_index) in idom.iter().enumerate() {
            if block_index != entry_idx && parent_index != usize::MAX {
                let slot = child_cursors[parent_index];
                child_targets[slot] = block_index;
                child_cursors[parent_index] = slot + 1;
            }
        }

        let mut tin = vec![0u32; block_count];
        let mut tout = vec![0u32; block_count];
        let mut timer = 1u32;
        let mut tour_stack: Vec<(usize, usize)> = Vec::with_capacity(rpo.len());
        tin[entry_idx] = timer;
        timer += 1;
        tour_stack.push((entry_idx, child_offsets[entry_idx]));
        while let Some((node, child_cursor)) = tour_stack.pop() {
            let child_end = child_offsets[node + 1];
            if child_cursor < child_end {
                tour_stack.push((node, child_cursor + 1));
                let child = child_targets[child_cursor];
                tin[child] = timer;
                timer += 1;
                tour_stack.push((child, child_offsets[child]));
            } else {
                tout[node] = timer;
                timer += 1;
            }
        }

        Some(Self {
            entry_idx,
            entry_has_predecessors,
            reachable,
            tin,
            tout,
        })
    }

    fn dominates(&self, dominator: usize, node: usize) -> bool {
        self.reachable[dominator]
            && self.reachable[node]
            && self.tin[dominator] <= self.tin[node]
            && self.tout[node] <= self.tout[dominator]
    }

    fn strictly_dominates(&self, dominator: usize, node: usize) -> bool {
        dominator != node && self.dominates(dominator, node)
    }
}

fn solve_flat_lattice_worklist<Id>(
    keys: &[Id],
    incoming: &DenseIdMap<Id, Option<Vec<Id>>>,
    state: &mut DenseIdMap<Id, Lattice<Id>>,
    mut evaluate: impl FnMut(Id, &DenseIdMap<Id, Lattice<Id>>) -> Lattice<Id>,
) where
    Id: arena::NumericId + Copy + Eq,
{
    if keys.is_empty() {
        return;
    }
    let key_count = keys.len();
    let mut slot_of: DenseIdMap<Id, usize> = DenseIdMap::new();
    for (slot_index, &key) in keys.iter().enumerate() {
        slot_of.insert(key, slot_index);
    }

    let mut dependent_counts = vec![0usize; key_count];
    let mut total_dependents = 0usize;
    for &key in keys {
        if state.get(&key).copied().unwrap_or(Lattice::Bottom) == Lattice::Bottom {
            continue;
        }
        let Some(Some(sources)) = incoming.get(&key) else {
            continue;
        };
        for &source_id in sources {
            if source_id != key
                && let Some(&source_slot) = slot_of.get(&source_id)
            {
                dependent_counts[source_slot] += 1;
                total_dependents += 1;
            }
        }
    }
    let mut dependent_offsets = Vec::with_capacity(key_count + 1);
    let mut dependent_cursors = Vec::with_capacity(key_count);
    let mut running = 0usize;
    dependent_offsets.push(0);
    for &count in &dependent_counts {
        dependent_cursors.push(running);
        running += count;
        dependent_offsets.push(running);
    }
    let mut dependents = vec![0usize; total_dependents];
    for (target_slot, &key) in keys.iter().enumerate() {
        if state.get(&key).copied().unwrap_or(Lattice::Bottom) == Lattice::Bottom {
            continue;
        }
        let Some(Some(sources)) = incoming.get(&key) else {
            continue;
        };
        for &source_id in sources {
            if source_id != key
                && let Some(&source_slot) = slot_of.get(&source_id)
            {
                let write_slot = dependent_cursors[source_slot];
                dependents[write_slot] = target_slot;
                dependent_cursors[source_slot] = write_slot + 1;
            }
        }
    }

    let mut in_queue = vec![false; key_count];
    let mut queue = std::collections::VecDeque::with_capacity(key_count);
    for (slot_index, &key) in keys.iter().enumerate() {
        if state.get(&key).copied().unwrap_or(Lattice::Bottom) != Lattice::Bottom {
            in_queue[slot_index] = true;
            queue.push_back(slot_index);
        }
    }
    while let Some(slot_index) = queue.pop_front() {
        in_queue[slot_index] = false;
        let key = keys[slot_index];
        let current = state.get(&key).copied().unwrap_or(Lattice::Bottom);
        if current == Lattice::Bottom {
            continue;
        }
        let next = evaluate(key, state);
        if next != current {
            state.insert(key, next);
            for &dependent_slot in
                &dependents[dependent_offsets[slot_index]..dependent_offsets[slot_index + 1]]
            {
                if !in_queue[dependent_slot]
                    && state
                        .get(&keys[dependent_slot])
                        .copied()
                        .unwrap_or(Lattice::Bottom)
                        != Lattice::Bottom
                {
                    in_queue[dependent_slot] = true;
                    queue.push_back(dependent_slot);
                }
            }
        }
    }
}

fn visit_terminator_targets(terminator: &Terminator, mut visit: impl FnMut(BlockId)) {
    match terminator {
        Terminator::Jump { successor, .. } => visit(successor.target),
        Terminator::Conditional {
            when_true,
            when_false,
            ..
        } => {
            visit(when_true.target);
            visit(when_false.target);
        }
        Terminator::StructuralCase { cases, .. } => {
            for case in cases {
                visit(case.target);
            }
        }
        Terminator::EliminateEmpty { .. }
        | Terminator::InvokeNoNormal { .. }
        | Terminator::ExternalCompletion { .. }
        | Terminator::Crash { .. }
        | Terminator::PrivilegeExit { .. }
        | Terminator::Return(_)
        | Terminator::ReturnCleanup { .. } => {}
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Lattice<T: Copy + Eq> {
    Top,
    Candidate(T),
    Bottom,
}

impl<T: Copy + Eq> Lattice<T> {
    fn meet(self, other: Self) -> Self {
        match (self, other) {
            (Self::Top, candidate) | (candidate, Self::Top) => candidate,
            (Self::Candidate(first_value), Self::Candidate(second_value))
                if first_value == second_value =>
            {
                Self::Candidate(first_value)
            }
            _ => Self::Bottom,
        }
    }
}

// ============================================================================
// Part 1: Invariant Borrowed Structural Block Parameters
// ============================================================================

#[derive(Clone)]
enum StructuralRoot {
    EntryParameter {
        declaration: StructuralParameterDeclaration,
        placement: ValuePlacement,
    },
    BlockParameter {
        block_idx: usize,
        block: BlockId,
        declaration: StructuralParameterDeclaration,
    },
    OwnedHome {
        block_idx: usize,
        operation: OperationId,
        result: StructuralOperationResult,
    },
    EstablishedByteView {
        block_idx: usize,
        operation: OperationId,
        place: PlaceId,
        structural_type: StructuralTypeId,
    },
}

impl StructuralRoot {
    fn def_block_idx(&self) -> usize {
        match self {
            Self::EntryParameter { .. } => usize::MAX, // Sentinel: always entry_idx
            Self::BlockParameter { block_idx, .. }
            | Self::OwnedHome { block_idx, .. }
            | Self::EstablishedByteView { block_idx, .. } => *block_idx,
        }
    }

    fn effective_def_block(&self, entry_idx: usize) -> usize {
        match self {
            Self::EntryParameter { .. } => entry_idx,
            Self::BlockParameter { .. }
            | Self::OwnedHome { .. }
            | Self::EstablishedByteView { .. } => self.def_block_idx(),
        }
    }

    fn place(&self) -> PlaceId {
        match self {
            Self::EntryParameter { declaration, .. } | Self::BlockParameter { declaration, .. } => {
                declaration.place
            }
            Self::OwnedHome { result, .. } => result.place,
            Self::EstablishedByteView { place, .. } => *place,
        }
    }

    fn is_owned_home(&self) -> bool {
        matches!(self, Self::OwnedHome { .. })
    }

    fn compatible_with(&self, param: &StructuralParameterDeclaration) -> bool {
        match self {
            Self::EntryParameter { declaration, .. } | Self::BlockParameter { declaration, .. } => {
                same_borrowed_contract(declaration, param)
            }
            Self::OwnedHome { result, .. } => {
                result.structural_type == param.structural_type
                    && matches!(
                        param.access,
                        StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
                    )
                    && param.multiplicity == StructuralMultiplicity::Unrestricted
                    && param.qualifications.is_empty()
                    && param.projected_qualifications.is_empty()
                    && param.additional_input_qualifications.is_empty()
            }
            Self::EstablishedByteView {
                structural_type, ..
            } => {
                *structural_type == param.structural_type
                    && param.access == StructuralAccess::SharedBorrow
                    && param.multiplicity == StructuralMultiplicity::Unrestricted
                    && param.qualifications.is_empty()
                    && param.projected_qualifications.is_empty()
                    && param.additional_input_qualifications.is_empty()
            }
        }
    }

    fn call_source(&self) -> TargetStructuralArgumentSource {
        match self {
            Self::EntryParameter { placement, .. } => {
                TargetStructuralArgumentSource::Placement(placement.clone())
            }
            Self::BlockParameter {
                block, declaration, ..
            } => TargetStructuralArgumentSource::BlockParameter {
                block: *block,
                place: declaration.place,
            },
            Self::OwnedHome { operation, .. } => TargetStructuralArgumentSource::StructuralHome {
                psi_operation: *operation,
            },
            Self::EstablishedByteView { operation, .. } => {
                TargetStructuralArgumentSource::EstablishedByteView {
                    psi_operation: *operation,
                }
            }
        }
    }

    fn store_destination(&self) -> Option<StructuralScalarStoreDestination> {
        match self {
            Self::EntryParameter { declaration, .. } => Some(
                StructuralScalarStoreDestination::Parameter(declaration.clone()),
            ),
            Self::BlockParameter { declaration, .. }
                if declaration.access != StructuralAccess::Owned =>
            {
                Some(StructuralScalarStoreDestination::Parameter(
                    declaration.clone(),
                ))
            }
            Self::BlockParameter { .. } => None,
            Self::OwnedHome {
                operation, result, ..
            } => Some(StructuralScalarStoreDestination::OwnedResult {
                producer: *operation,
                result: result.clone(),
            }),
            Self::EstablishedByteView { .. } => None,
        }
    }

    fn case_source(&self) -> Option<LegalizedStructuralCaseSource> {
        match self {
            Self::EntryParameter { declaration, .. } => {
                if declaration.access == StructuralAccess::Owned {
                    Some(LegalizedStructuralCaseSource::Parameter {
                        declaration: declaration.clone(),
                    })
                } else {
                    Some(LegalizedStructuralCaseSource::BorrowedParameter {
                        declaration: declaration.clone(),
                    })
                }
            }
            Self::BlockParameter {
                block, declaration, ..
            } => Some(LegalizedStructuralCaseSource::BlockParameter {
                block: *block,
                declaration: declaration.clone(),
            }),
            Self::OwnedHome {
                operation, result, ..
            } => Some(LegalizedStructuralCaseSource::OperationResult {
                operation: *operation,
                result: result.clone(),
            }),
            Self::EstablishedByteView { .. } => None,
        }
    }
}

fn is_immutable_borrowed_or_view_parameter(
    param: &StructuralParameterDeclaration,
    contract: &LegalizedStructuralContract,
) -> bool {
    if param.multiplicity != StructuralMultiplicity::Unrestricted {
        return false;
    }
    if param.access != StructuralAccess::Owned {
        return true;
    }
    // Borrowed byte/element view descriptors (`@[u8]`, `@mutable [T]`) carry
    // `access == Owned` on the 16-byte descriptor value while their referent
    // is borrowed; the descriptor header (pointer, length) is immutable.
    terminal_semantics::descriptor_parameter_access(param, contract.structural_types.iter())
        .is_some()
}

fn same_borrowed_contract(
    first: &StructuralParameterDeclaration,
    second: &StructuralParameterDeclaration,
) -> bool {
    first.structural_type == second.structural_type
        && first.access == second.access
        && first.multiplicity == second.multiplicity
        && first.qualifications == second.qualifications
        && first.projected_qualifications == second.projected_qualifications
        && first.additional_input_qualifications == second.additional_input_qualifications
}

fn collect_structural_roots(
    function: &LegalizedScalarFunction,
    contract: &LegalizedStructuralContract,
    dominance: &CfgDominance,
) -> DenseIdMap<PlaceId, StructuralRoot> {
    let mut roots = DenseIdMap::new();
    for param in &contract.parameters {
        if is_immutable_borrowed_or_view_parameter(&param.semantic, contract) {
            roots.insert(
                param.semantic.place,
                StructuralRoot::EntryParameter {
                    declaration: param.semantic.clone(),
                    placement: param.target.placement.clone(),
                },
            );
        }
    }

    // Dominating owned local homes established once in an entry block with no
    // backedges (e.g., `let tbl: [u8; 128] = "..."` or `mutable st: S = ...`).
    if !dominance.entry_has_predecessors {
        let entry_block = &function.blocks[dominance.entry_idx];
        for instr in &entry_block.instructions {
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "only structural-establishing LegalizedScalarInstructionKind variants introduce entry-block owned-home or byte-view roots"
            )]
            match &instr.kind {
                Kind::EstablishRecord { result, .. }
                | Kind::EstablishScalarArray { result, .. }
                | Kind::EstablishStructuralArray { result, .. }
                | Kind::EstablishZeroedStructural { result, .. }
                | Kind::EstablishStructuralLocal { result, .. }
                | Kind::EstablishCase { result, .. } => {
                    if result.multiplicity == StructuralMultiplicity::Unrestricted
                        && result.claims.is_empty()
                        && result.qualifications.is_empty()
                        && result.projected_qualifications.is_empty()
                        && result.additional_input_qualifications.is_empty()
                    {
                        roots.insert(
                            result.place,
                            StructuralRoot::OwnedHome {
                                block_idx: dominance.entry_idx,
                                operation: instr.operation,
                                result: result.clone(),
                            },
                        );
                    }
                }
                Kind::EstablishByteSequenceLiteral {
                    destination,
                    structural_type,
                    ..
                } if structural_type.shape.is_borrowed_byte_view() => {
                    roots.insert(
                        destination.id,
                        StructuralRoot::EstablishedByteView {
                            block_idx: dominance.entry_idx,
                            operation: instr.operation,
                            place: destination.id,
                            structural_type: structural_type.id,
                        },
                    );
                }
                _ => {}
            }
        }
    }

    for (block_idx, block) in function.blocks.iter().enumerate() {
        if block_idx == dominance.entry_idx || !dominance.reachable[block_idx] {
            continue;
        }
        for param in block.structural_parameters.iter() {
            if is_immutable_borrowed_or_view_parameter(param, contract) {
                roots.insert(
                    param.place,
                    StructuralRoot::BlockParameter {
                        block_idx,
                        block: block.id,
                        declaration: param.clone(),
                    },
                );
            }
        }
    }
    roots
}

fn collect_transparent_shared_view_copies(
    function: &LegalizedScalarFunction,
    contract: &LegalizedStructuralContract,
    dominance: &CfgDominance,
) -> DenseIdMap<PlaceId, (usize, PlaceId, StructuralTypeId)> {
    let mut copies = DenseIdMap::new();
    for (block_idx, block) in function.blocks.iter().enumerate() {
        if !dominance.reachable[block_idx] {
            continue;
        }
        for instr in &block.instructions {
            if instr.result.is_some() {
                continue;
            }
            let Kind::StructuralLeafCopy {
                result,
                source,
                path,
                byte_offset,
                indices,
                ..
            } = &instr.kind
            else {
                continue;
            };
            let whole = matches!(path, StructuralCopyPath::Ordinary(segs) if segs.is_empty());
            if !whole
                || *byte_offset != 0
                || !indices.is_empty()
                || result.place == *source
                || result.multiplicity != StructuralMultiplicity::Unrestricted
                || !result.claims.is_empty()
                || !result.qualification_establishments.is_empty()
                || !result.qualifications.is_empty()
                || !result.projected_qualifications.is_empty()
                || !result.additional_input_qualifications.is_empty()
            {
                continue;
            }
            let is_shared_view = terminal_semantics::descriptor_results::descriptor_value_access(
                contract.structural_types.iter(),
                result.structural_type,
                result.multiplicity,
            ) == Some(StructuralAccess::SharedBorrow);
            if is_shared_view {
                copies.insert(result.place, (block_idx, *source, result.structural_type));
            }
        }
    }
    copies
}

fn unwrap_same_block_view_copy(
    mut place: PlaceId,
    pred_idx: usize,
    expected_type: StructuralTypeId,
    copies: &DenseIdMap<PlaceId, (usize, PlaceId, StructuralTypeId)>,
) -> PlaceId {
    let mut steps = 0usize;
    while let Some(&(def_block_idx, source, ty)) = copies.get(&place) {
        if def_block_idx != pred_idx || ty != expected_type || steps > copies.len() {
            break;
        }
        place = source;
        steps += 1;
    }
    place
}

fn eliminate_structural(function: &mut LegalizedScalarFunction, dominance: &CfgDominance) {
    let Some(contract) = function.structural.as_ref() else {
        return;
    };

    // Collect non-entry reachable borrowed/view structural block parameters.
    let mut candidates: DenseIdMap<PlaceId, (usize, BlockId, StructuralParameterDeclaration)> =
        DenseIdMap::new();
    for (block_idx, block) in function.blocks.iter().enumerate() {
        if block_idx == dominance.entry_idx || !dominance.reachable[block_idx] {
            continue;
        }
        for param in block.structural_parameters.iter() {
            if is_immutable_borrowed_or_view_parameter(param, contract) {
                candidates.insert(param.place, (block_idx, block.id, param.clone()));
            }
        }
    }
    if candidates.is_empty() {
        return;
    }

    // Whole copies of immutable shared-view descriptors (`@[u8]`, `@[T]`) emitted
    // in a predecessor block right before a state transition carry the exact same
    // `(ptr, len)` descriptor bytes as their source.
    let transparent_view_copies =
        collect_transparent_shared_view_copies(function, contract, dominance);

    // Collect every reachable incoming binding for each candidate.
    let mut incoming: DenseIdMap<PlaceId, Option<Vec<PlaceId>>> = candidates
        .keys()
        .map(|place| (place, Some(Vec::new())))
        .collect();

    for (pred_idx, block) in function.blocks.iter().enumerate() {
        if !dominance.reachable[pred_idx] {
            continue;
        }
        let mut visit_edge = |target: BlockId, bindings: &[LegalizedStructuralBinding]| {
            let Some(target_idx) = function.block_index(target) else {
                return;
            };
            if target_idx == dominance.entry_idx || !dominance.reachable[target_idx] {
                return;
            }
            for param in function.blocks[target_idx].structural_parameters.iter() {
                let Some(entry) = incoming.get_mut(&param.place) else {
                    continue;
                };
                let Some(list) = entry.as_mut() else {
                    continue;
                };
                let mut found: Option<PlaceId> = None;
                let mut valid = true;
                for binding in bindings {
                    if binding.semantic.parameter != param.place {
                        continue;
                    }
                    if found.is_some()
                        || !binding.indices.is_empty()
                        || !binding.semantic.argument.path.is_empty()
                        || binding.semantic.argument.access != param.access
                    {
                        valid = false;
                        break;
                    }
                    let source = if transparent_view_copies.is_empty() {
                        binding.semantic.argument.place
                    } else {
                        unwrap_same_block_view_copy(
                            binding.semantic.argument.place,
                            pred_idx,
                            param.structural_type,
                            &transparent_view_copies,
                        )
                    };
                    found = Some(source);
                }
                if valid && let Some(source) = found {
                    list.push(source);
                } else {
                    *entry = None;
                }
            }
        };

        match &block.terminator {
            Terminator::Jump { successor, .. } => {
                visit_edge(successor.target, &successor.structural_bindings);
            }
            Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => {
                visit_edge(when_true.target, &when_true.structural_bindings);
                visit_edge(when_false.target, &when_false.structural_bindings);
            }
            Terminator::StructuralCase { cases, .. } => {
                for case in cases {
                    visit_edge(case.target, &case.structural_bindings);
                }
            }
            Terminator::Return(_)
            | Terminator::ReturnCleanup { .. }
            | Terminator::InvokeNoNormal { .. }
            | Terminator::ExternalCompletion { .. }
            | Terminator::EliminateEmpty { .. }
            | Terminator::Crash { .. }
            | Terminator::PrivilegeExit { .. } => {}
        }
    }

    // Pass 1: monotone lattice over candidate components to find roots outside the candidates.
    let mut state: DenseIdMap<PlaceId, Lattice<PlaceId>> = DenseIdMap::new();
    for (place, edges) in &incoming {
        let init = match edges {
            Some(list) if !list.is_empty() => Lattice::Top,
            _ => Lattice::Bottom,
        };
        state.insert(place, init);
    }

    let candidate_places: Vec<PlaceId> = candidates.keys().collect();
    solve_flat_lattice_worklist(&candidate_places, &incoming, &mut state, |place, state| {
        let Some((_, _, decl)) = candidates.get(&place) else {
            return Lattice::Bottom;
        };
        let Some(Some(sources)) = incoming.get(&place) else {
            return Lattice::Bottom;
        };
        let mut accumulator = Lattice::Top;
        for &source in sources {
            if source == place {
                continue;
            }
            let contrib = if let Some((_, _, src_decl)) = candidates.get(&source) {
                if same_borrowed_contract(src_decl, decl) {
                    state.get(&source).copied().unwrap_or(Lattice::Bottom)
                } else {
                    Lattice::Bottom
                }
            } else {
                Lattice::Candidate(source)
            };
            accumulator = accumulator.meet(contrib);
            if accumulator == Lattice::Bottom {
                break;
            }
        }
        accumulator
    });

    // Pass 2: inner loops whose invariant root is a strictly dominating outer block parameter
    // that stayed `Bottom` in Pass 1 (varies across the outer loop's own predecessors).
    let mut pass2: DenseIdMap<PlaceId, Lattice<PlaceId>> = DenseIdMap::new();
    for (place, &st) in &state {
        if st == Lattice::Bottom
            && incoming.get(&place).is_some_and(|edges| {
                edges
                    .as_ref()
                    .is_some_and(|edge_list| !edge_list.is_empty())
            })
        {
            pass2.insert(place, Lattice::Top);
        }
    }
    let pass2_keys: Vec<PlaceId> = pass2.keys().collect();
    solve_flat_lattice_worklist(&pass2_keys, &incoming, &mut pass2, |place, pass2| {
        let Some(&(block_idx, _, ref decl)) = candidates.get(&place) else {
            return Lattice::Bottom;
        };
        let Some(Some(sources)) = incoming.get(&place) else {
            return Lattice::Bottom;
        };
        let mut accumulator = Lattice::Top;
        for &source in sources {
            if source == place {
                continue;
            }
            let contrib = if let Some(&(src_block_idx, _, ref src_decl)) = candidates.get(&source) {
                if !same_borrowed_contract(src_decl, decl) {
                    Lattice::Bottom
                } else if dominance.strictly_dominates(src_block_idx, block_idx)
                    && state.get(&source).copied() == Some(Lattice::Bottom)
                {
                    Lattice::Candidate(source)
                } else if let Some(&p2) = pass2.get(&source) {
                    p2
                } else {
                    Lattice::Bottom
                }
            } else {
                Lattice::Bottom
            };
            accumulator = accumulator.meet(contrib);
            if accumulator == Lattice::Bottom {
                break;
            }
        }
        accumulator
    });

    let has_any_candidate_root = candidates.keys().any(|place| {
        matches!(
            state.get(&place).copied().unwrap_or(Lattice::Bottom),
            Lattice::Candidate(_)
        ) || matches!(pass2.get(&place).copied(), Some(Lattice::Candidate(_)))
    });
    if !has_any_candidate_root {
        return;
    }

    let roots = collect_structural_roots(function, contract, dominance);
    let mut resolved: DenseIdMap<PlaceId, StructuralRoot> = DenseIdMap::new();
    for (place, &(block_idx, _, ref decl)) in &candidates {
        let root_place = match state.get(&place).copied().unwrap_or(Lattice::Bottom) {
            Lattice::Candidate(root) => Some(root),
            Lattice::Bottom => match pass2.get(&place).copied() {
                Some(Lattice::Candidate(root)) => Some(root),
                _ => None,
            },
            Lattice::Top => None,
        };
        let Some(root_place) = root_place else {
            continue;
        };
        if root_place == place {
            continue;
        }
        let Some(root) = roots.get(&root_place) else {
            continue;
        };
        if !root.compatible_with(decl) {
            continue;
        }
        let def_block = root.effective_def_block(dominance.entry_idx);
        if !dominance.strictly_dominates(def_block, block_idx) {
            continue;
        }
        resolved.insert(place, root.clone());
    }
    if resolved.is_empty() {
        return;
    }

    // Never map to a place that is itself being eliminated.
    let mut filtered_out = true;
    while filtered_out {
        filtered_out = false;
        let to_drop: Vec<PlaceId> = resolved
            .iter()
            .filter(|(_, root)| resolved.contains_key(&root.place()))
            .map(|(place, _)| place)
            .collect();
        for place in to_drop {
            resolved.remove(&place);
            filtered_out = true;
        }
    }

    // Audit every occurrence of every candidate place across the entire function
    // (including unreachable blocks) and fail closed on any unsupported use.
    // Unreachable blocks stay in `function.blocks`, so dropping a parameter they
    // still reference would leave a dangling `PlaceId` in surviving IR.
    let mut rejected = DenseIdSet::new();
    for (use_block_idx, block) in function.blocks.iter().enumerate() {
        for instr in &block.instructions {
            audit_instruction_places(
                instr,
                use_block_idx,
                dominance,
                &candidates,
                &resolved,
                &mut rejected,
            );
        }
        audit_terminator_places(
            &block.terminator,
            use_block_idx,
            dominance,
            &candidates,
            &resolved,
            &mut rejected,
        );
    }

    for place in rejected.iter() {
        resolved.remove(&place);
    }
    if resolved.is_empty() {
        return;
    }

    // Remove eliminated block parameters, renumber surviving positions, and record
    // position updates so embedded copies of surviving `StructuralParameterDeclaration`s
    // stay consistent with `structural_places` and `block.structural_parameters`.
    let mut renumbered_positions: DenseIdMap<PlaceId, u32> = DenseIdMap::new();
    for (block_idx, block) in function.blocks.iter_mut().enumerate() {
        if block_idx == dominance.entry_idx || block.structural_parameters.is_empty() {
            continue;
        }
        if !block
            .structural_parameters
            .iter()
            .any(|place| resolved.contains_key(&place.place))
        {
            continue;
        }
        let mut kept = Vec::with_capacity(block.structural_parameters.len());
        for param in block.structural_parameters.iter() {
            if resolved.contains_key(&param.place) {
                continue;
            }
            let new_pos = kept.len() as u32;
            let mut updated = param.clone();
            if updated.position != new_pos {
                updated.position = new_pos;
                renumbered_positions.insert(updated.place, new_pos);
            }
            kept.push(updated);
        }
        block.structural_parameters = kept.into();
    }

    // Update `structural_places` in the function's structural contract.
    if let Some(contract) = function.structural.as_mut() {
        contract.structural_places.retain(|place_decl| {
            !(matches!(place_decl.kind, StructuralPlaceKind::BlockParameter { .. })
                && resolved.contains_key(&place_decl.id))
        });
        for place_decl in &mut contract.structural_places {
            if let StructuralPlaceKind::BlockParameter { position, .. } = &mut place_decl.kind
                && let Some(&new_pos) = renumbered_positions.get(&place_decl.id)
            {
                *position = new_pos;
            }
        }
    }

    // Rewrite every surviving block's instructions, terminators, and remaining edge bindings.
    for block in &mut function.blocks {
        for instr in &mut block.instructions {
            rewrite_instruction_places(instr, &resolved, &renumbered_positions);
        }
        rewrite_terminator_places(&mut block.terminator, &resolved, &renumbered_positions);
    }
}

fn audit_call_places(
    call: &LegalizedScalarCall,
    use_block_idx: usize,
    dominance: &CfgDominance,
    candidates: &DenseIdMap<PlaceId, (usize, BlockId, StructuralParameterDeclaration)>,
    resolved: &DenseIdMap<PlaceId, StructuralRoot>,
    rejected: &mut DenseIdSet<PlaceId>,
) {
    for origin in &call.descriptor_origins {
        match origin {
            LegalizedDescriptorOrigin::Argument { source, .. } => {
                if resolved.contains_key(&source.place) {
                    rejected.insert(source.place);
                }
            }
            LegalizedDescriptorOrigin::Literal { place, .. } => {
                if resolved.contains_key(place) {
                    rejected.insert(*place);
                }
            }
            LegalizedDescriptorOrigin::Opaque | LegalizedDescriptorOrigin::Empty => {}
        }
    }
    if !call.access_bindings.is_empty() {
        for arg in &call.arguments {
            if let LegalizedScalarArgument::Structural {
                semantic, target, ..
            } = arg
            {
                if resolved.contains_key(&semantic.place) {
                    rejected.insert(semantic.place);
                }
                if resolved.contains_key(&target.place) {
                    rejected.insert(target.place);
                }
            }
        }
    }
    for arg in &call.arguments {
        let LegalizedScalarArgument::Structural {
            semantic, target, ..
        } = arg
        else {
            continue;
        };
        if resolved.contains_key(&semantic.place) || resolved.contains_key(&target.place) {
            if semantic.place != target.place {
                rejected.insert(semantic.place);
                rejected.insert(target.place);
                continue;
            }
            let place = semantic.place;
            let Some(root) = resolved.get(&place) else {
                continue;
            };
            let Some(&(_, param_block, ref param_decl)) = candidates.get(&place) else {
                rejected.insert(place);
                continue;
            };
            let ok = dominance
                .dominates(root.effective_def_block(dominance.entry_idx), use_block_idx)
                && target.root_structural_type == param_decl.structural_type
                && target.source
                    == TargetStructuralArgumentSource::BlockParameter {
                        block: param_block,
                        place,
                    };
            if !ok {
                rejected.insert(place);
            }
        }
    }
}

fn audit_instruction_places(
    instr: &LegalizedScalarInstruction,
    use_block_idx: usize,
    dominance: &CfgDominance,
    candidates: &DenseIdMap<PlaceId, (usize, BlockId, StructuralParameterDeclaration)>,
    resolved: &DenseIdMap<PlaceId, StructuralRoot>,
    rejected: &mut DenseIdSet<PlaceId>,
) {
    let check_generic = |place: PlaceId,
                         allow_owned_home: bool,
                         rejected: &mut DenseIdSet<PlaceId>| {
        if let Some(root) = resolved.get(&place)
            && (!dominance.dominates(root.effective_def_block(dominance.entry_idx), use_block_idx)
                || (!allow_owned_home && root.is_owned_home()))
        {
            rejected.insert(place);
        }
    };
    let reject_if_candidate = |place: PlaceId, rejected: &mut DenseIdSet<PlaceId>| {
        if resolved.contains_key(&place) {
            rejected.insert(place);
        }
    };

    match &instr.kind {
        Kind::Call(call) => {
            audit_call_places(
                call,
                use_block_idx,
                dominance,
                candidates,
                resolved,
                rejected,
            );
        }
        Kind::ByteSequenceRead { source, .. }
        | Kind::ByteSequenceLength { source, .. }
        | Kind::ByteSequenceWrite {
            destination: source,
            ..
        }
        | Kind::ByteSequenceSubslice { source, .. }
        | Kind::ElementViewRead { source, .. }
        | Kind::ElementViewLength { source, .. }
        | Kind::ElementViewWrite {
            destination: source,
            ..
        }
        | Kind::ElementViewSubslice { source, .. }
        | Kind::EstablishElementView { source, .. }
        | Kind::ElementViewFixedArray { source, .. }
        | Kind::StructuralByteSequenceFieldRead { source, .. }
        | Kind::StructuralByteSequenceFieldLength { source, .. }
        | Kind::StructuralByteSequenceFieldByteStore {
            destination: source,
            ..
        }
        | Kind::PackedIntegerUnary { source, .. }
        | Kind::PackedFloatUnary { source, .. } => {
            check_generic(source.place, false, rejected);
        }
        Kind::StructuralScalarFieldRead { source, .. } => {
            check_generic(source.place, true, rejected);
        }
        Kind::PrimitiveScalarRead { source, .. }
        | Kind::StructuralLeafCopy { source, .. }
        | Kind::StructuralCaseMembership { source, .. } => {
            check_generic(*source, true, rejected);
        }
        Kind::StructuralScalarFieldStore {
            destination, path, ..
        }
        | Kind::WriteOnlyPrimitiveStore {
            destination, path, ..
        } => {
            let place = destination.place();
            if let Some(root) = resolved.get(&place) {
                let is_view_descriptor = candidates
                    .get(&place)
                    .is_some_and(|(_, _, decl)| decl.access == StructuralAccess::Owned);
                let dest_ok = match destination {
                    StructuralScalarStoreDestination::Parameter(_) => true,
                    StructuralScalarStoreDestination::OwnedBlockParameter { .. } => {
                        is_view_descriptor && !path.is_empty()
                    }
                    StructuralScalarStoreDestination::OwnedResult { .. } => false,
                };
                let ok = dominance
                    .dominates(root.effective_def_block(dominance.entry_idx), use_block_idx)
                    && dest_ok
                    && (!is_view_descriptor || !path.is_empty())
                    && root.store_destination().is_some();
                if !ok {
                    rejected.insert(place);
                }
            }
        }
        Kind::StoreStructuralField {
            destination,
            path,
            value,
            ..
        } => {
            let place = destination.place();
            if let Some(root) = resolved.get(&place) {
                let is_view_descriptor = candidates
                    .get(&place)
                    .is_some_and(|(_, _, decl)| decl.access == StructuralAccess::Owned);
                let dest_ok = match destination {
                    StructuralScalarStoreDestination::Parameter(_) => true,
                    StructuralScalarStoreDestination::OwnedBlockParameter { .. } => {
                        is_view_descriptor && !path.is_empty()
                    }
                    StructuralScalarStoreDestination::OwnedResult { .. } => false,
                };
                let ok = dominance
                    .dominates(root.effective_def_block(dominance.entry_idx), use_block_idx)
                    && dest_ok
                    && (!is_view_descriptor || !path.is_empty())
                    && root.store_destination().is_some();
                if !ok {
                    rejected.insert(place);
                }
            }
            reject_if_candidate(*value, rejected);
        }
        Kind::ByteSequencePredicate { operand, .. } => {
            check_generic(operand.source(), false, rejected);
        }
        Kind::ByteSequenceEqual { left, right }
        | Kind::EstablishByteSequenceConcatenation { left, right, .. } => {
            check_generic(left.source(), false, rejected);
            check_generic(right.source(), false, rejected);
        }
        Kind::ByteSequenceStore {
            destination,
            source,
            ..
        } => {
            check_generic(*destination, false, rejected);
            check_generic(*source, false, rejected);
        }
        Kind::StructuralByteSequenceFieldStore {
            destination,
            source,
            ..
        }
        | Kind::StructuralByteViewFieldStore {
            destination,
            source,
            ..
        } => {
            check_generic(destination.place, false, rejected);
            check_generic(*source, false, rejected);
        }
        Kind::PackedIntegerBinary { left, right, .. }
        | Kind::PackedFloatBinary { left, right, .. } => {
            check_generic(left.place, false, rejected);
            check_generic(right.place, false, rejected);
        }
        Kind::PackedIntegerTernary {
            a: first_operand,
            b: second_operand,
            c: third_operand,
            ..
        }
        | Kind::PackedFloatTernary {
            a: first_operand,
            b: second_operand,
            c: third_operand,
            ..
        } => {
            check_generic(first_operand.place, false, rejected);
            check_generic(second_operand.place, false, rejected);
            check_generic(third_operand.place, false, rejected);
        }
        Kind::EstablishRecord { fields, .. } | Kind::EstablishCase { fields, .. } => {
            for field in fields {
                if let RecordFieldValue::Structural(arg) = &field.value {
                    check_generic(arg.place, false, rejected);
                }
            }
        }
        Kind::EstablishStructuralArray { elements, .. } => {
            for arg in elements {
                check_generic(arg.place, false, rejected);
            }
        }
        // Fail closed on any reference-graph, system, foreign, atomic, claim, or
        // lifecycle instruction mentioning a candidate place.
        Kind::InstallStaticInterrupt {
            arguments, calls, ..
        } => {
            for arg in arguments {
                reject_if_candidate(arg.place, rejected);
            }
            for call in calls {
                for arg in &call.arguments {
                    if let LegalizedScalarArgument::Structural {
                        semantic, target, ..
                    } = arg
                    {
                        reject_if_candidate(semantic.place, rejected);
                        reject_if_candidate(target.place, rejected);
                    }
                }
            }
        }
        Kind::StaticInterrupt { token, .. } => reject_if_candidate(token.place, rejected),
        Kind::AccessLifecycle { operands, .. } => {
            for arg in operands.arguments() {
                reject_if_candidate(arg.place, rejected);
            }
        }
        Kind::ReleaseActivationClaim { source, .. }
        | Kind::SplitActivationClaim { source, .. }
        | Kind::EstablishAccessReference { source, .. }
        | Kind::UpgradeMutability { source, .. }
        | Kind::EstablishReference { source, .. }
        | Kind::DecomposeStructuralValue { subject: source } => {
            reject_if_candidate(source.place, rejected);
        }
        Kind::CoreResidentStore {
            value: target_operations::CoreResidentValueSource::Structural { source, .. },
            ..
        }
        | Kind::CoreResidentProject {
            address_source:
                target_operations::CoreResidentAddressSource::PinnedField { source, .. }
                | target_operations::CoreResidentAddressSource::PlaceAddress { source, .. },
            ..
        } => {
            reject_if_candidate(source.place, rejected);
        }
        Kind::CoreResidentStore {
            value:
                target_operations::CoreResidentValueSource::Scalar { .. }
                | target_operations::CoreResidentValueSource::ZeroBytes { .. }
                | target_operations::CoreResidentValueSource::CopyBytes { .. },
            ..
        }
        | Kind::CoreResidentLoad { .. }
        | Kind::CoreResidentProject {
            address_source:
                target_operations::CoreResidentAddressSource::ScalarAddress(_)
                | target_operations::CoreResidentAddressSource::Slice { .. },
            ..
        } => {}
        Kind::MergeActivationClaim { lower, upper, .. } => {
            reject_if_candidate(lower.place, rejected);
            reject_if_candidate(upper.place, rejected);
        }
        Kind::ObserveStorageLocation { source, .. }
        | Kind::GlobalDescriptorTable { source, .. }
        | Kind::FxState { source, .. }
        | Kind::ReleaseReference { source, .. }
        | Kind::PrimitiveLocalStore {
            destination: source,
            ..
        } => {
            reject_if_candidate(*source, rejected);
        }
        Kind::ActivateTaskRegister {
            gdt,
            task_state,
            scratch,
            ..
        } => {
            reject_if_candidate(gdt.place, rejected);
            reject_if_candidate(task_state.place, rejected);
            reject_if_candidate(scratch.place, rejected);
        }
        Kind::ReloadSegmentDescriptors { gdt, scratch, .. } => {
            reject_if_candidate(gdt.place, rejected);
            reject_if_candidate(scratch.place, rejected);
        }
        Kind::AccessorScalarAccess {
            location, transfer, ..
        } => {
            reject_if_candidate(location.place, rejected);
            if let target_vocabulary::storage::AccessorTransfer::Structural {
                replacement: Some((arg, _)),
                ..
            } = transfer
            {
                reject_if_candidate(arg.place, rejected);
            }
        }
        Kind::AtomicAccess { location, .. } => reject_if_candidate(location.place, rejected),
        Kind::NormalizedForeignCall(call) => {
            for arg in &call.structural_arguments {
                reject_if_candidate(arg.place, rejected);
            }
        }
        Kind::BoundarySettlement(settlement) => {
            for arg in &settlement.arguments {
                reject_if_candidate(arg.place, rejected);
            }
        }
        Kind::RegisterAccess { event, .. } => {
            if let terminal_psi::RegisterAccessEvent::PrefetchRead { source, .. } = event {
                reject_if_candidate(*source, rejected);
            }
        }
        Kind::EstablishActivationClaim { .. }
        | Kind::EstablishNativeCodeLayout { .. }
        | Kind::ProgramImageAddress { .. }
        | Kind::MachineAddress { .. }
        | Kind::ReadSegmentSelector { .. }
        | Kind::ReadTaskRegister { .. }
        | Kind::PortWrite { .. }
        | Kind::AtomicFence { .. }
        | Kind::SelectMachine { .. }
        | Kind::FloatResultPolicy { .. }
        | Kind::IeeeFloatCompare { .. }
        | Kind::IeeeFloatClassify { .. }
        | Kind::NearestIeeeFloatArithmetic { .. }
        | Kind::EstablishScalarArray { .. }
        | Kind::EstablishZeroedStructural { .. }
        | Kind::EstablishStructuralLocal { .. }
        | Kind::BorrowAt { .. }
        | Kind::EstablishPrimitiveLocal { .. }
        | Kind::EstablishTrivialAffineLocal { .. }
        | Kind::HostedWriteByteI32 { .. }
        | Kind::AlphaConsoleReadByte { .. }
        | Kind::AlphaConsoleWriteByte { .. }
        | Kind::EstablishByteSequenceLiteral { .. }
        | Kind::Constant(_)
        | Kind::BooleanNot { .. }
        | Kind::IntegerWiden { .. }
        | Kind::ScalarRepresentationView { .. }
        | Kind::IntegerExactCast { .. }
        | Kind::SaturatingBinary { .. }
        | Kind::TrappingBinary { .. }
        | Kind::TrappingConvert { .. }
        | Kind::WrappingRemainder { .. }
        | Kind::WrappingDivide { .. }
        | Kind::WrappingAdd { .. }
        | Kind::WrappingSubtract { .. }
        | Kind::WrappingMultiply { .. }
        | Kind::WrappingShiftLeft { .. }
        | Kind::WrappingShiftRight { .. }
        | Kind::ExactShiftLeft { .. }
        | Kind::ExactShiftRight { .. }
        | Kind::ExactBinary { .. }
        | Kind::BitwiseAnd { .. }
        | Kind::BitwiseOr { .. }
        | Kind::BitwiseXor { .. }
        | Kind::BitwiseNot { .. }
        | Kind::BitOp { .. }
        | Kind::Compare { .. } => {}
    }
}

fn audit_terminator_places(
    terminator: &Terminator,
    use_block_idx: usize,
    dominance: &CfgDominance,
    candidates: &DenseIdMap<PlaceId, (usize, BlockId, StructuralParameterDeclaration)>,
    resolved: &DenseIdMap<PlaceId, StructuralRoot>,
    rejected: &mut DenseIdSet<PlaceId>,
) {
    let audit_successor = |succ: &LegalizedScalarSuccessor, rejected: &mut DenseIdSet<PlaceId>| {
        for (_, call) in &succ.cleanup_calls {
            audit_call_places(
                call,
                use_block_idx,
                dominance,
                candidates,
                resolved,
                rejected,
            );
        }
        for binding in &succ.structural_bindings {
            if !resolved.contains_key(&binding.semantic.parameter)
                && let Some(root) = resolved.get(&binding.semantic.argument.place)
                && !dominance
                    .dominates(root.effective_def_block(dominance.entry_idx), use_block_idx)
            {
                rejected.insert(binding.semantic.argument.place);
            }
        }
    };
    match terminator {
        Terminator::Jump { successor, .. } => audit_successor(successor, rejected),
        Terminator::Conditional {
            when_true,
            when_false,
            ..
        } => {
            audit_successor(when_true, rejected);
            audit_successor(when_false, rejected);
        }
        Terminator::StructuralCase { source, cases, .. } => {
            let place = source.place();
            if let Some(root) = resolved.get(&place) {
                let ok = dominance
                    .dominates(root.effective_def_block(dominance.entry_idx), use_block_idx)
                    && matches!(source, LegalizedStructuralCaseSource::BlockParameter { .. })
                    && root.case_source().is_some();
                if !ok {
                    rejected.insert(place);
                }
            }
            for case in cases {
                for action in &case.cleanup_actions {
                    if resolved.contains_key(&action.place()) {
                        rejected.insert(action.place());
                    }
                }
                for (_, call) in &case.cleanup_calls {
                    audit_call_places(
                        call,
                        use_block_idx,
                        dominance,
                        candidates,
                        resolved,
                        rejected,
                    );
                }
                for binding in &case.structural_bindings {
                    if !resolved.contains_key(&binding.semantic.parameter)
                        && let Some(root) = resolved.get(&binding.semantic.argument.place)
                        && !dominance
                            .dominates(root.effective_def_block(dominance.entry_idx), use_block_idx)
                    {
                        rejected.insert(binding.semantic.argument.place);
                    }
                }
            }
        }
        Terminator::InvokeNoNormal { call, .. } => {
            audit_call_places(
                call,
                use_block_idx,
                dominance,
                candidates,
                resolved,
                rejected,
            );
        }
        Terminator::EliminateEmpty { source, .. } => {
            if resolved.contains_key(source) {
                rejected.insert(*source);
            }
        }
        Terminator::ExternalCompletion {
            structural_arguments,
            ..
        } => {
            for arg in structural_arguments {
                if resolved.contains_key(&arg.place) {
                    rejected.insert(arg.place);
                }
            }
        }
        Terminator::Return(returned) => {
            audit_return_places(&returned.value, resolved, rejected);
        }
        Terminator::ReturnCleanup { returned, calls } => {
            audit_return_places(&returned.value, resolved, rejected);
            for (_, call) in calls {
                audit_call_places(
                    call,
                    use_block_idx,
                    dominance,
                    candidates,
                    resolved,
                    rejected,
                );
            }
        }
        Terminator::PrivilegeExit {
            restored_registers: Some(regs),
            ..
        } => {
            if resolved.contains_key(&regs.source) {
                rejected.insert(regs.source);
            }
        }
        Terminator::Crash { .. }
        | Terminator::PrivilegeExit {
            restored_registers: None,
            ..
        } => {}
    }
}

fn audit_return_places(
    value: &LegalizedScalarReturnValue,
    resolved: &DenseIdMap<PlaceId, StructuralRoot>,
    rejected: &mut DenseIdSet<PlaceId>,
) {
    match value {
        LegalizedScalarReturnValue::SharedDescriptor { place }
        | LegalizedScalarReturnValue::StructuralParameter { place } => {
            if resolved.contains_key(place) {
                rejected.insert(*place);
            }
        }
        LegalizedScalarReturnValue::Structural { source } => {
            if resolved.contains_key(&source.place()) {
                rejected.insert(source.place());
            }
        }
        LegalizedScalarReturnValue::Unit | LegalizedScalarReturnValue::Value { .. } => {}
    }
}

fn rewrite_place(place: &mut PlaceId, resolved: &DenseIdMap<PlaceId, StructuralRoot>) {
    if let Some(root) = resolved.get(place) {
        *place = root.place();
    }
}

fn rewrite_store_destination(
    destination: &mut StructuralScalarStoreDestination,
    resolved: &DenseIdMap<PlaceId, StructuralRoot>,
    renumbered_positions: &DenseIdMap<PlaceId, u32>,
) {
    let place = destination.place();
    if let Some(root) = resolved.get(&place)
        && let Some(new_dest) = root.store_destination()
    {
        *destination = new_dest;
    }
    match destination {
        StructuralScalarStoreDestination::Parameter(decl)
        | StructuralScalarStoreDestination::OwnedBlockParameter {
            parameter: decl, ..
        } => {
            if let Some(&new_pos) = renumbered_positions.get(&decl.place) {
                decl.position = new_pos;
            }
        }
        StructuralScalarStoreDestination::OwnedResult { .. } => {}
    }
}

fn rewrite_call_places(
    call: &mut LegalizedScalarCall,
    resolved: &DenseIdMap<PlaceId, StructuralRoot>,
) {
    for arg in &mut call.arguments {
        let LegalizedScalarArgument::Structural {
            semantic, target, ..
        } = arg
        else {
            continue;
        };
        if let Some(root) = resolved.get(&semantic.place) {
            semantic.place = root.place();
            target.place = root.place();
            target.source = root.call_source();
        }
    }
}

fn rewrite_instruction_places(
    instr: &mut LegalizedScalarInstruction,
    resolved: &DenseIdMap<PlaceId, StructuralRoot>,
    renumbered_positions: &DenseIdMap<PlaceId, u32>,
) {
    match &mut instr.kind {
        Kind::Call(call) => rewrite_call_places(call, resolved),
        Kind::ByteSequenceRead { source, .. }
        | Kind::ByteSequenceLength { source, .. }
        | Kind::ByteSequenceWrite {
            destination: source,
            ..
        }
        | Kind::ByteSequenceSubslice { source, .. }
        | Kind::ElementViewRead { source, .. }
        | Kind::ElementViewLength { source, .. }
        | Kind::ElementViewWrite {
            destination: source,
            ..
        }
        | Kind::ElementViewSubslice { source, .. }
        | Kind::EstablishElementView { source, .. }
        | Kind::ElementViewFixedArray { source, .. }
        | Kind::StructuralByteSequenceFieldRead { source, .. }
        | Kind::StructuralByteSequenceFieldLength { source, .. }
        | Kind::StructuralByteSequenceFieldByteStore {
            destination: source,
            ..
        }
        | Kind::StructuralScalarFieldRead { source, .. }
        | Kind::PackedIntegerUnary { source, .. }
        | Kind::PackedFloatUnary { source, .. } => {
            rewrite_place(&mut source.place, resolved);
        }
        Kind::PrimitiveScalarRead { source, .. }
        | Kind::StructuralLeafCopy { source, .. }
        | Kind::StructuralCaseMembership { source, .. } => {
            rewrite_place(source, resolved);
        }
        Kind::StructuralScalarFieldStore { destination, .. }
        | Kind::WriteOnlyPrimitiveStore { destination, .. }
        | Kind::StoreStructuralField { destination, .. } => {
            rewrite_store_destination(destination, resolved, renumbered_positions);
        }
        Kind::ByteSequencePredicate { operand, .. } => {
            rewrite_place(&mut operand.argument_mut().place, resolved);
        }
        Kind::ByteSequenceEqual { left, right }
        | Kind::EstablishByteSequenceConcatenation { left, right, .. } => {
            rewrite_place(&mut left.argument_mut().place, resolved);
            rewrite_place(&mut right.argument_mut().place, resolved);
        }
        Kind::ByteSequenceStore {
            destination,
            source,
            ..
        } => {
            rewrite_place(destination, resolved);
            rewrite_place(source, resolved);
        }
        Kind::StructuralByteSequenceFieldStore {
            destination,
            source,
            ..
        }
        | Kind::StructuralByteViewFieldStore {
            destination,
            source,
            ..
        } => {
            rewrite_place(&mut destination.place, resolved);
            rewrite_place(source, resolved);
        }
        Kind::PackedIntegerBinary { left, right, .. }
        | Kind::PackedFloatBinary { left, right, .. } => {
            rewrite_place(&mut left.place, resolved);
            rewrite_place(&mut right.place, resolved);
        }
        Kind::PackedIntegerTernary {
            a: first_operand,
            b: second_operand,
            c: third_operand,
            ..
        }
        | Kind::PackedFloatTernary {
            a: first_operand,
            b: second_operand,
            c: third_operand,
            ..
        } => {
            rewrite_place(&mut first_operand.place, resolved);
            rewrite_place(&mut second_operand.place, resolved);
            rewrite_place(&mut third_operand.place, resolved);
        }
        Kind::EstablishRecord { fields, .. } | Kind::EstablishCase { fields, .. } => {
            for field in fields {
                if let RecordFieldValue::Structural(arg) = &mut field.value {
                    rewrite_place(&mut arg.place, resolved);
                }
            }
        }
        Kind::EstablishStructuralArray { elements, .. } => {
            for arg in elements {
                rewrite_place(&mut arg.place, resolved);
            }
        }
        // Places mentioned by fail-closed instructions below were rejected during
        // `audit_instruction_places` and cannot appear in `resolved`.
        Kind::InstallStaticInterrupt { .. }
        | Kind::StaticInterrupt { .. }
        | Kind::AccessLifecycle { .. }
        | Kind::ReleaseActivationClaim { .. }
        | Kind::SplitActivationClaim { .. }
        | Kind::MergeActivationClaim { .. }
        | Kind::CoreResidentStore { .. }
        | Kind::CoreResidentLoad { .. }
        | Kind::CoreResidentProject { .. }
        | Kind::EstablishAccessReference { .. }
        | Kind::UpgradeMutability { .. }
        | Kind::EstablishReference { .. }
        | Kind::DecomposeStructuralValue { .. }
        | Kind::ObserveStorageLocation { .. }
        | Kind::GlobalDescriptorTable { .. }
        | Kind::FxState { .. }
        | Kind::ReleaseReference { .. }
        | Kind::PrimitiveLocalStore { .. }
        | Kind::ActivateTaskRegister { .. }
        | Kind::ReloadSegmentDescriptors { .. }
        | Kind::AccessorScalarAccess { .. }
        | Kind::AtomicAccess { .. }
        | Kind::NormalizedForeignCall(_)
        | Kind::BoundarySettlement(_)
        | Kind::EstablishActivationClaim { .. }
        | Kind::EstablishNativeCodeLayout { .. }
        | Kind::ProgramImageAddress { .. }
        | Kind::MachineAddress { .. }
        | Kind::ReadSegmentSelector { .. }
        | Kind::ReadTaskRegister { .. }
        | Kind::RegisterAccess { .. }
        | Kind::PortWrite { .. }
        | Kind::AtomicFence { .. }
        | Kind::SelectMachine { .. }
        | Kind::FloatResultPolicy { .. }
        | Kind::IeeeFloatCompare { .. }
        | Kind::IeeeFloatClassify { .. }
        | Kind::NearestIeeeFloatArithmetic { .. }
        | Kind::EstablishScalarArray { .. }
        | Kind::EstablishZeroedStructural { .. }
        | Kind::EstablishStructuralLocal { .. }
        | Kind::BorrowAt { .. }
        | Kind::EstablishPrimitiveLocal { .. }
        | Kind::EstablishTrivialAffineLocal { .. }
        | Kind::HostedWriteByteI32 { .. }
        | Kind::AlphaConsoleReadByte { .. }
        | Kind::AlphaConsoleWriteByte { .. }
        | Kind::EstablishByteSequenceLiteral { .. }
        | Kind::Constant(_)
        | Kind::BooleanNot { .. }
        | Kind::IntegerWiden { .. }
        | Kind::ScalarRepresentationView { .. }
        | Kind::IntegerExactCast { .. }
        | Kind::SaturatingBinary { .. }
        | Kind::TrappingBinary { .. }
        | Kind::TrappingConvert { .. }
        | Kind::WrappingRemainder { .. }
        | Kind::WrappingDivide { .. }
        | Kind::WrappingAdd { .. }
        | Kind::WrappingSubtract { .. }
        | Kind::WrappingMultiply { .. }
        | Kind::WrappingShiftLeft { .. }
        | Kind::WrappingShiftRight { .. }
        | Kind::ExactShiftLeft { .. }
        | Kind::ExactShiftRight { .. }
        | Kind::ExactBinary { .. }
        | Kind::BitwiseAnd { .. }
        | Kind::BitwiseOr { .. }
        | Kind::BitwiseXor { .. }
        | Kind::BitwiseNot { .. }
        | Kind::BitOp { .. }
        | Kind::Compare { .. } => {}
    }
}

fn rewrite_case_source(
    source: &mut LegalizedStructuralCaseSource,
    resolved: &DenseIdMap<PlaceId, StructuralRoot>,
    renumbered_positions: &DenseIdMap<PlaceId, u32>,
) {
    let place = source.place();
    if let Some(root) = resolved.get(&place)
        && let Some(new_source) = root.case_source()
    {
        *source = new_source;
    }
    if let LegalizedStructuralCaseSource::BlockParameter { declaration, .. } = source
        && let Some(&new_pos) = renumbered_positions.get(&declaration.place)
    {
        declaration.position = new_pos;
    }
}

fn rewrite_structural_bindings(
    bindings: &mut Vec<LegalizedStructuralBinding>,
    resolved: &DenseIdMap<PlaceId, StructuralRoot>,
) {
    bindings.retain(|binding| !resolved.contains_key(&binding.semantic.parameter));
    for binding in bindings {
        rewrite_place(&mut binding.semantic.argument.place, resolved);
    }
}

fn rewrite_terminator_places(
    terminator: &mut Terminator,
    resolved: &DenseIdMap<PlaceId, StructuralRoot>,
    renumbered_positions: &DenseIdMap<PlaceId, u32>,
) {
    let rewrite_successor = |succ: &mut LegalizedScalarSuccessor| {
        for (_, call) in &mut succ.cleanup_calls {
            rewrite_call_places(call, resolved);
        }
        rewrite_structural_bindings(&mut succ.structural_bindings, resolved);
    };
    match terminator {
        Terminator::Jump { successor, .. } => rewrite_successor(successor),
        Terminator::Conditional {
            when_true,
            when_false,
            ..
        } => {
            rewrite_successor(when_true);
            rewrite_successor(when_false);
        }
        Terminator::StructuralCase { source, cases, .. } => {
            rewrite_case_source(source, resolved, renumbered_positions);
            for case in cases {
                for (_, call) in &mut case.cleanup_calls {
                    rewrite_call_places(call, resolved);
                }
                rewrite_structural_bindings(&mut case.structural_bindings, resolved);
            }
        }
        Terminator::InvokeNoNormal { call, .. } => rewrite_call_places(call, resolved),
        Terminator::ReturnCleanup { returned, calls } => {
            if let LegalizedScalarReturnValue::Structural { source } = &mut returned.value {
                rewrite_case_source(source, resolved, renumbered_positions);
            }
            for (_, call) in calls {
                rewrite_call_places(call, resolved);
            }
        }
        Terminator::Return(returned) => {
            if let LegalizedScalarReturnValue::Structural { source } = &mut returned.value {
                rewrite_case_source(source, resolved, renumbered_positions);
            }
        }
        Terminator::EliminateEmpty { .. }
        | Terminator::ExternalCompletion { .. }
        | Terminator::Crash { .. }
        | Terminator::PrivilegeExit { .. } => {}
    }
}

// ============================================================================
// Part 2: Invariant Scalar Block Parameters
// ============================================================================

fn eliminate_scalar(
    function: &mut LegalizedScalarFunction,
    dominance: &CfgDominance,
    eliminated: &mut Vec<InvariantScalarParameter>,
) {
    // Exclude any scalar block parameter bound by a StructuralCase payload.
    let mut case_payload_params = DenseIdSet::new();
    let mut has_case_predecessor = vec![false; function.blocks.len()];
    for (pred_idx, block) in function.blocks.iter().enumerate() {
        if !dominance.reachable[pred_idx] {
            continue;
        }
        if let Terminator::StructuralCase { cases, .. } = &block.terminator {
            for case in cases {
                if let Some(target_idx) = function.block_index(case.target) {
                    has_case_predecessor[target_idx] = true;
                }
                for payload in &case.payloads {
                    case_payload_params.insert(payload.parameter.value);
                }
            }
        }
    }

    let mut candidates: DenseIdMap<ValueId, (usize, ClosedScalarType)> = DenseIdMap::new();
    for (block_idx, block) in function.blocks.iter().enumerate() {
        if block_idx == dominance.entry_idx
            || !dominance.reachable[block_idx]
            || has_case_predecessor[block_idx]
        {
            continue;
        }
        for param in &block.parameters {
            if !case_payload_params.contains(&param.value) {
                candidates.insert(param.value, (block_idx, param.scalar_type));
            }
        }
    }
    if candidates.is_empty() {
        return;
    }

    // Collect reachable incoming bindings for each scalar candidate.
    let mut incoming: DenseIdMap<ValueId, Option<Vec<ValueId>>> = candidates
        .keys()
        .map(|value_id| (value_id, Some(Vec::new())))
        .collect();

    for (pred_idx, block) in function.blocks.iter().enumerate() {
        if !dominance.reachable[pred_idx] {
            continue;
        }
        let mut visit_edge = |succ: &LegalizedScalarSuccessor| {
            let Some(target_idx) = function.block_index(succ.target) else {
                return;
            };
            if target_idx == dominance.entry_idx || !dominance.reachable[target_idx] {
                return;
            }
            for param in &function.blocks[target_idx].parameters {
                let Some(entry) = incoming.get_mut(&param.value) else {
                    continue;
                };
                let Some(list) = entry.as_mut() else {
                    continue;
                };
                let mut found: Option<ValueId> = None;
                let mut valid = true;
                for binding in &succ.bindings {
                    if binding.parameter != param.value {
                        continue;
                    }
                    if found.is_some() {
                        valid = false;
                        break;
                    }
                    found = Some(binding.argument);
                }
                if valid && let Some(arg) = found {
                    list.push(arg);
                } else {
                    *entry = None;
                }
            }
        };
        match &block.terminator {
            Terminator::Jump { successor, .. } => visit_edge(successor),
            Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => {
                visit_edge(when_true);
                visit_edge(when_false);
            }
            Terminator::StructuralCase { .. }
            | Terminator::Return(_)
            | Terminator::ReturnCleanup { .. }
            | Terminator::InvokeNoNormal { .. }
            | Terminator::ExternalCompletion { .. }
            | Terminator::EliminateEmpty { .. }
            | Terminator::Crash { .. }
            | Terminator::PrivilegeExit { .. } => {}
        }
    }

    // Pass 1: monotone lattice to find invariant external roots.
    let mut state: DenseIdMap<ValueId, Lattice<ValueId>> = DenseIdMap::new();
    for (value, edges) in &incoming {
        let init = match edges {
            Some(list) if !list.is_empty() => Lattice::Top,
            _ => Lattice::Bottom,
        };
        state.insert(value, init);
    }

    let candidate_values: Vec<ValueId> = candidates.keys().collect();
    solve_flat_lattice_worklist(&candidate_values, &incoming, &mut state, |value, state| {
        let Some(&(_, scalar_type)) = candidates.get(&value) else {
            return Lattice::Bottom;
        };
        let Some(Some(sources)) = incoming.get(&value) else {
            return Lattice::Bottom;
        };
        let mut accumulator = Lattice::Top;
        for &source in sources {
            if source == value {
                continue;
            }
            let contrib = if let Some(&(_, src_ty)) = candidates.get(&source) {
                if src_ty == scalar_type {
                    state.get(&source).copied().unwrap_or(Lattice::Bottom)
                } else {
                    Lattice::Bottom
                }
            } else {
                Lattice::Candidate(source)
            };
            accumulator = accumulator.meet(contrib);
            if accumulator == Lattice::Bottom {
                break;
            }
        }
        accumulator
    });

    // Pass 2: inner loops invariant over a strictly dominating outer block parameter.
    let mut pass2: DenseIdMap<ValueId, Lattice<ValueId>> = DenseIdMap::new();
    for (value, &st) in &state {
        if st == Lattice::Bottom
            && incoming.get(&value).is_some_and(|edges| {
                edges
                    .as_ref()
                    .is_some_and(|edge_list| !edge_list.is_empty())
            })
        {
            pass2.insert(value, Lattice::Top);
        }
    }
    let pass2_keys: Vec<ValueId> = pass2.keys().collect();
    solve_flat_lattice_worklist(&pass2_keys, &incoming, &mut pass2, |value, pass2| {
        let Some(&(block_idx, scalar_type)) = candidates.get(&value) else {
            return Lattice::Bottom;
        };
        let Some(Some(sources)) = incoming.get(&value) else {
            return Lattice::Bottom;
        };
        let mut accumulator = Lattice::Top;
        for &source in sources {
            if source == value {
                continue;
            }
            let contrib = if let Some(&(src_block_idx, src_ty)) = candidates.get(&source) {
                if src_ty != scalar_type {
                    Lattice::Bottom
                } else if dominance.strictly_dominates(src_block_idx, block_idx)
                    && state.get(&source).copied() == Some(Lattice::Bottom)
                {
                    Lattice::Candidate(source)
                } else if let Some(&p2) = pass2.get(&source) {
                    p2
                } else {
                    Lattice::Bottom
                }
            } else {
                Lattice::Bottom
            };
            accumulator = accumulator.meet(contrib);
            if accumulator == Lattice::Bottom {
                break;
            }
        }
        accumulator
    });

    let has_any_candidate_root = candidates.keys().any(|value| {
        matches!(
            state.get(&value).copied().unwrap_or(Lattice::Bottom),
            Lattice::Candidate(_)
        ) || matches!(pass2.get(&value).copied(), Some(Lattice::Candidate(_)))
    });
    if !has_any_candidate_root {
        return;
    }

    // Record defining block and ClosedScalarType of every reachable scalar value.
    let mut value_defs: DenseIdMap<ValueId, (usize, ClosedScalarType)> = DenseIdMap::new();
    for param in &function.parameters {
        value_defs.insert(param.value, (dominance.entry_idx, param.scalar_type));
    }
    for (block_idx, block) in function.blocks.iter().enumerate() {
        if !dominance.reachable[block_idx] {
            continue;
        }
        for param in &block.parameters {
            value_defs.insert(param.value, (block_idx, param.scalar_type));
        }
        for instr in &block.instructions {
            if let Some(result) = &instr.result {
                value_defs.insert(result.value, (block_idx, result.scalar_type));
            }
        }
    }

    let mut resolved: DenseIdMap<ValueId, ValueId> = DenseIdMap::new();
    for (value, &(block_idx, scalar_type)) in &candidates {
        let root_val = match state.get(&value).copied().unwrap_or(Lattice::Bottom) {
            Lattice::Candidate(root) => Some(root),
            Lattice::Bottom => match pass2.get(&value).copied() {
                Some(Lattice::Candidate(root)) => Some(root),
                _ => None,
            },
            Lattice::Top => None,
        };
        let Some(root_val) = root_val else {
            continue;
        };
        if root_val == value {
            continue;
        }
        let Some(&(root_block_idx, root_type)) = value_defs.get(&root_val) else {
            continue;
        };
        if root_type != scalar_type || !dominance.strictly_dominates(root_block_idx, block_idx) {
            continue;
        }
        resolved.insert(value, root_val);
    }
    if resolved.is_empty() {
        return;
    }

    // Never map to a value that is itself being eliminated.
    let mut filtered_out = true;
    while filtered_out {
        filtered_out = false;
        let to_drop: Vec<ValueId> = resolved
            .iter()
            .filter(|(_, root)| resolved.contains_key(root))
            .map(|(value_id, _)| value_id)
            .collect();
        for value_id in to_drop {
            resolved.remove(&value_id);
            filtered_out = true;
        }
    }

    // Fail closed if any candidate appears in an unsupported value position or in an
    // unreachable/non-dominated block.
    let mut rejected = DenseIdSet::new();
    for (use_block_idx, block) in function.blocks.iter().enumerate() {
        let check_dom = |value_id: ValueId, rejected: &mut DenseIdSet<ValueId>| {
            if let Some(&root) = resolved.get(&value_id)
                && let Some(&(root_block_idx, _)) = value_defs.get(&root)
                && !dominance.dominates(root_block_idx, use_block_idx)
            {
                rejected.insert(value_id);
            }
        };
        for instr in &block.instructions {
            instr.visit_scalar_operands(|value_id| check_dom(value_id, &mut rejected));
            audit_unsupported_scalar_uses(instr, &resolved, &mut rejected);
        }
        audit_terminator_scalar_uses(
            &block.terminator,
            use_block_idx,
            dominance,
            &value_defs,
            &resolved,
            &mut rejected,
        );
    }
    for value_id in rejected.iter() {
        resolved.remove(&value_id);
    }
    if resolved.is_empty() {
        return;
    }

    // Remove eliminated scalar block parameters and renumber remaining positions.
    for (block_idx, block) in function.blocks.iter_mut().enumerate() {
        if block_idx == dominance.entry_idx || block.parameters.is_empty() {
            continue;
        }
        if !block
            .parameters
            .iter()
            .any(|parameter| resolved.contains_key(&parameter.value))
        {
            continue;
        }
        block
            .parameters
            .retain(|parameter| !resolved.contains_key(&parameter.value));
        for (param_index, param) in block.parameters.iter_mut().enumerate() {
            param.definition_site = ValueDefinitionSite::BlockParameter {
                block: block.id,
                position: param_index as u32,
            };
        }
    }

    // Publish exactly the final substitutions used below, after rejecting
    // unsupported uses and roots that would themselves be removed.
    eliminated.extend(
        resolved
            .iter()
            .map(|(parameter, &root)| InvariantScalarParameter {
                machine: function.machine,
                parameter,
                root,
            }),
    );

    // Rewrite every scalar operand and remaining edge binding.
    for block in &mut function.blocks {
        rewrite_block_scalars(block, &resolved);
    }
}

fn audit_call_unsupported_scalars(
    call: &LegalizedScalarCall,
    resolved: &DenseIdMap<ValueId, ValueId>,
    rejected: &mut DenseIdSet<ValueId>,
) {
    for arg in &call.arguments {
        if let LegalizedScalarArgument::Structural {
            semantic,
            target,
            indices,
        } = arg
        {
            for seg in semantic.path.iter().chain(&target.path) {
                if let StructuralPathSegment::RuntimeIndex { index, .. } = seg
                    && resolved.contains_key(index)
                {
                    rejected.insert(*index);
                }
            }
            for runtime_index in &target.indices {
                let value_id = runtime_index.operand.source_value();
                if resolved.contains_key(&value_id) {
                    rejected.insert(value_id);
                }
            }
            for runtime_index in indices {
                if resolved.contains_key(&runtime_index.operand.value) {
                    rejected.insert(runtime_index.operand.value);
                }
            }
        }
    }
}

fn audit_unsupported_scalar_uses(
    instr: &LegalizedScalarInstruction,
    resolved: &DenseIdMap<ValueId, ValueId>,
    rejected: &mut DenseIdSet<ValueId>,
) {
    let reject = |value_id: ValueId, rejected: &mut DenseIdSet<ValueId>| {
        if resolved.contains_key(&value_id) {
            rejected.insert(value_id);
        }
    };
    let reject_path = |path: &[StructuralPathSegment], rejected: &mut DenseIdSet<ValueId>| {
        for seg in path {
            if let StructuralPathSegment::RuntimeIndex { index, .. } = seg {
                reject(*index, rejected);
            }
        }
    };
    match &instr.kind {
        Kind::Call(call) => audit_call_unsupported_scalars(call, resolved, rejected),
        Kind::NormalizedForeignCall(call) => {
            for arg in &call.scalar_arguments {
                reject(arg.source.source_value(), rejected);
            }
            for idxs in &call.structural_indices {
                for runtime_index in idxs {
                    reject(runtime_index.operand.value, rejected);
                }
            }
            for arg in &call.structural_arguments {
                reject_path(&arg.path, rejected);
            }
        }
        Kind::RegisterAccess { event, .. } => {
            for &value_id in event.inputs() {
                reject(value_id, rejected);
            }
        }
        Kind::AtomicAccess {
            location,
            indices,
            event,
            ..
        } => {
            reject_path(&location.path, rejected);
            for index in indices {
                reject(index.operand.value, rejected);
            }
            for value_id in event.operands() {
                reject(value_id, rejected);
            }
        }
        Kind::InstallStaticInterrupt {
            arguments,
            indices,
            calls,
            ..
        } => {
            for arg in arguments {
                reject_path(&arg.path, rejected);
            }
            for runtime_index in indices.iter().flatten() {
                reject(runtime_index.operand.value, rejected);
            }
            for call in calls {
                audit_call_unsupported_scalars(call, resolved, rejected);
                if let Some(sel) = call.target.selector() {
                    reject(sel, rejected);
                }
                for arg in &call.arguments {
                    if let LegalizedScalarArgument::Scalar { source, .. } = arg {
                        reject(source.value, rejected);
                    }
                }
            }
        }
        Kind::StaticInterrupt { token, indices, .. } => {
            reject_path(&token.path, rejected);
            for runtime_index in indices {
                reject(runtime_index.operand.value, rejected);
            }
        }
        Kind::AccessLifecycle {
            operands, indices, ..
        } => {
            for arg in operands.arguments() {
                reject_path(&arg.path, rejected);
            }
            for runtime_index in indices {
                reject(runtime_index.operand.value, rejected);
            }
        }
        Kind::ActivateTaskRegister {
            gdt,
            task_state,
            scratch,
            indices,
            ..
        } => {
            for arg in [gdt, task_state, scratch] {
                reject_path(&arg.path, rejected);
            }
            for runtime_index in indices.iter().flatten() {
                reject(runtime_index.operand.value, rejected);
            }
        }
        Kind::ReloadSegmentDescriptors {
            gdt,
            scratch,
            indices,
            ..
        } => {
            for arg in [gdt, scratch] {
                reject_path(&arg.path, rejected);
            }
            for runtime_index in indices.iter().flatten() {
                reject(runtime_index.operand.value, rejected);
            }
        }
        Kind::AccessorScalarAccess {
            location,
            indices,
            transfer,
            ..
        } => {
            reject_path(&location.path, rejected);
            for runtime_index in indices {
                reject(runtime_index.operand.value, rejected);
            }
            if let target_vocabulary::storage::AccessorTransfer::Structural {
                replacement: Some((arg, sels)),
                ..
            } = transfer
            {
                reject_path(&arg.path, rejected);
                for runtime_index in sels {
                    reject(runtime_index.operand.value, rejected);
                }
            }
        }
        Kind::StructuralLeafCopy {
            path: StructuralCopyPath::Ordinary(segs),
            ..
        } => {
            reject_path(segs, rejected);
        }
        Kind::StructuralScalarFieldRead { source, .. }
        | Kind::StructuralByteSequenceFieldStore {
            destination: source,
            ..
        }
        | Kind::StructuralByteSequenceFieldByteStore {
            destination: source,
            ..
        }
        | Kind::PackedIntegerUnary { source, .. }
        | Kind::PackedFloatUnary { source, .. } => {
            reject_path(&source.path, rejected);
        }
        Kind::PackedIntegerBinary { left, right, .. }
        | Kind::PackedFloatBinary { left, right, .. } => {
            reject_path(&left.path, rejected);
            reject_path(&right.path, rejected);
        }
        Kind::PackedIntegerTernary {
            a: first_operand,
            b: second_operand,
            c: third_operand,
            ..
        }
        | Kind::PackedFloatTernary {
            a: first_operand,
            b: second_operand,
            c: third_operand,
            ..
        } => {
            reject_path(&first_operand.path, rejected);
            reject_path(&second_operand.path, rejected);
            reject_path(&third_operand.path, rejected);
        }
        Kind::EstablishStructuralArray { elements, .. } => {
            for arg in elements {
                reject_path(&arg.path, rejected);
            }
        }
        Kind::ReleaseActivationClaim { source, .. }
        | Kind::SplitActivationClaim { source, .. }
        | Kind::DecomposeStructuralValue { subject: source } => {
            reject_path(&source.path, rejected);
        }
        Kind::CoreResidentStore {
            value: target_operations::CoreResidentValueSource::Structural { source, .. },
            ..
        }
        | Kind::CoreResidentProject {
            address_source:
                target_operations::CoreResidentAddressSource::PinnedField { source, .. }
                | target_operations::CoreResidentAddressSource::PlaceAddress { source, .. },
            ..
        } => {
            reject_path(&source.path, rejected);
        }
        Kind::CoreResidentStore {
            value:
                target_operations::CoreResidentValueSource::Scalar { .. }
                | target_operations::CoreResidentValueSource::ZeroBytes { .. }
                | target_operations::CoreResidentValueSource::CopyBytes { .. },
            ..
        }
        | Kind::CoreResidentLoad { .. }
        | Kind::CoreResidentProject {
            address_source:
                target_operations::CoreResidentAddressSource::ScalarAddress(_)
                | target_operations::CoreResidentAddressSource::Slice { .. },
            ..
        } => {}
        Kind::MergeActivationClaim { lower, upper, .. } => {
            reject_path(&lower.path, rejected);
            reject_path(&upper.path, rejected);
        }
        Kind::ReleaseReference { path, .. } => {
            reject_path(path, rejected);
        }
        Kind::BoundarySettlement(settlement) => {
            for arg in &settlement.arguments {
                reject_path(&arg.path, rejected);
            }
        }
        Kind::ByteSequencePredicate { operand, .. } => {
            reject_path(&operand.argument().path, rejected);
        }
        Kind::ByteSequenceEqual { left, right }
        | Kind::EstablishByteSequenceConcatenation { left, right, .. } => {
            reject_path(&left.argument().path, rejected);
            reject_path(&right.argument().path, rejected);
        }
        // All scalar operands and runtime-index paths in the remaining variants are
        // rewritten by `rewrite_block_scalars`, or the variant carries no scalar operands.
        Kind::EstablishActivationClaim { .. }
        | Kind::EstablishScalarArray { .. }
        | Kind::EstablishRecord { .. }
        | Kind::EstablishCase { .. }
        | Kind::HostedWriteByteI32 { .. }
        | Kind::AlphaConsoleWriteByte { .. }
        | Kind::AlphaConsoleReadByte { .. }
        | Kind::StructuralScalarFieldStore { .. }
        | Kind::WriteOnlyPrimitiveStore { .. }
        | Kind::EstablishPrimitiveLocal { .. }
        | Kind::PrimitiveLocalStore { .. }
        | Kind::ByteSequenceLength { .. }
        | Kind::ElementViewLength { .. }
        | Kind::StructuralByteSequenceFieldLength { .. }
        | Kind::StructuralByteViewFieldStore { .. }
        | Kind::GlobalDescriptorTable { .. }
        | Kind::FxState { .. }
        | Kind::ObserveStorageLocation { .. }
        | Kind::PrimitiveScalarRead { .. }
        | Kind::StructuralCaseMembership { .. }
        | Kind::StoreStructuralField { .. }
        | Kind::StructuralLeafCopy {
            path: StructuralCopyPath::Case(_),
            ..
        }
        | Kind::ByteSequenceSubslice { .. }
        | Kind::ElementViewSubslice { .. }
        | Kind::ByteSequenceStore { .. }
        | Kind::ByteSequenceWrite { .. }
        | Kind::ElementViewWrite { .. }
        | Kind::ByteSequenceRead { .. }
        | Kind::StructuralByteSequenceFieldRead { .. }
        | Kind::ElementViewRead { .. }
        | Kind::BorrowAt { .. }
        | Kind::EstablishAccessReference { .. }
        | Kind::UpgradeMutability { .. }
        | Kind::ElementViewFixedArray { .. }
        | Kind::EstablishReference { .. }
        | Kind::EstablishElementView { .. }
        | Kind::BooleanNot { .. }
        | Kind::IntegerWiden { .. }
        | Kind::BitwiseNot { .. }
        | Kind::BitOp { .. }
        | Kind::IntegerExactCast { .. }
        | Kind::ScalarRepresentationView { .. }
        | Kind::TrappingConvert { .. }
        | Kind::SaturatingBinary { .. }
        | Kind::TrappingBinary { .. }
        | Kind::ExactBinary { .. }
        | Kind::WrappingRemainder { .. }
        | Kind::WrappingDivide { .. }
        | Kind::WrappingAdd { .. }
        | Kind::WrappingSubtract { .. }
        | Kind::WrappingMultiply { .. }
        | Kind::WrappingShiftLeft { .. }
        | Kind::WrappingShiftRight { .. }
        | Kind::ExactShiftLeft { .. }
        | Kind::ExactShiftRight { .. }
        | Kind::BitwiseAnd { .. }
        | Kind::BitwiseOr { .. }
        | Kind::BitwiseXor { .. }
        | Kind::Compare { .. }
        | Kind::IeeeFloatCompare { .. }
        | Kind::IeeeFloatClassify { .. }
        | Kind::NearestIeeeFloatArithmetic { .. }
        | Kind::FloatResultPolicy { .. }
        | Kind::EstablishNativeCodeLayout { .. }
        | Kind::ProgramImageAddress { .. }
        | Kind::MachineAddress { .. }
        | Kind::ReadSegmentSelector { .. }
        | Kind::ReadTaskRegister { .. }
        | Kind::PortWrite { .. }
        | Kind::AtomicFence { .. }
        | Kind::SelectMachine { .. }
        | Kind::EstablishZeroedStructural { .. }
        | Kind::EstablishStructuralLocal { .. }
        | Kind::EstablishTrivialAffineLocal { .. }
        | Kind::EstablishByteSequenceLiteral { .. }
        | Kind::Constant(_) => {}
    }
}

fn audit_terminator_scalar_uses(
    terminator: &Terminator,
    use_block_idx: usize,
    dominance: &CfgDominance,
    value_defs: &DenseIdMap<ValueId, (usize, ClosedScalarType)>,
    resolved: &DenseIdMap<ValueId, ValueId>,
    rejected: &mut DenseIdSet<ValueId>,
) {
    let check_dom = |value_id: ValueId, rejected: &mut DenseIdSet<ValueId>| {
        if let Some(&root) = resolved.get(&value_id)
            && let Some(&(root_block_idx, _)) = value_defs.get(&root)
            && !dominance.dominates(root_block_idx, use_block_idx)
        {
            rejected.insert(value_id);
        }
    };
    let reject = |value_id: ValueId, rejected: &mut DenseIdSet<ValueId>| {
        if resolved.contains_key(&value_id) {
            rejected.insert(value_id);
        }
    };
    let audit_succ = |succ: &LegalizedScalarSuccessor, rejected: &mut DenseIdSet<ValueId>| {
        for (_, call) in &succ.cleanup_calls {
            audit_call_unsupported_scalars(call, resolved, rejected);
            if let Some(sel) = call.target.selector() {
                check_dom(sel, rejected);
            }
            for arg in &call.arguments {
                if let LegalizedScalarArgument::Scalar { source, .. } = arg {
                    check_dom(source.value, rejected);
                }
            }
        }
        for binding in &succ.bindings {
            if !resolved.contains_key(&binding.parameter) {
                check_dom(binding.argument, rejected);
            }
        }
        for sb in &succ.structural_bindings {
            for seg in &sb.semantic.argument.path {
                if let StructuralPathSegment::RuntimeIndex { index, .. } = seg {
                    reject(*index, rejected);
                }
            }
            for runtime_index in &sb.indices {
                reject(runtime_index.operand.value, rejected);
            }
        }
    };
    match terminator {
        Terminator::Jump { successor, .. } => audit_succ(successor, rejected),
        Terminator::Conditional {
            condition,
            when_true,
            when_false,
            ..
        } => {
            check_dom(*condition, rejected);
            audit_succ(when_true, rejected);
            audit_succ(when_false, rejected);
        }
        Terminator::Return(returned) => {
            if let LegalizedScalarReturnValue::Value { value, .. } = returned.value {
                check_dom(value, rejected);
            }
        }
        Terminator::ReturnCleanup { returned, calls } => {
            if let LegalizedScalarReturnValue::Value { value, .. } = returned.value {
                check_dom(value, rejected);
            }
            for (_, call) in calls {
                audit_call_unsupported_scalars(call, resolved, rejected);
                if let Some(sel) = call.target.selector() {
                    check_dom(sel, rejected);
                }
                for arg in &call.arguments {
                    if let LegalizedScalarArgument::Scalar { source, .. } = arg {
                        check_dom(source.value, rejected);
                    }
                }
            }
        }
        Terminator::InvokeNoNormal { call, .. } => {
            audit_call_unsupported_scalars(call, resolved, rejected);
            if let Some(sel) = call.target.selector() {
                check_dom(sel, rejected);
            }
            for arg in &call.arguments {
                if let LegalizedScalarArgument::Scalar { source, .. } = arg {
                    check_dom(source.value, rejected);
                }
            }
        }
        Terminator::ExternalCompletion {
            arguments,
            structural_arguments,
            ..
        } => {
            for arg in arguments {
                reject(arg.source.source_value(), rejected);
            }
            for arg in structural_arguments {
                for seg in &arg.path {
                    if let StructuralPathSegment::RuntimeIndex { index, .. } = seg {
                        reject(*index, rejected);
                    }
                }
            }
        }
        Terminator::EliminateEmpty { path, .. } => {
            for seg in path {
                if let StructuralPathSegment::RuntimeIndex { index, .. } = seg {
                    reject(*index, rejected);
                }
            }
        }
        Terminator::StructuralCase {
            path,
            indices,
            cases,
            ..
        } => {
            for seg in path {
                if let StructuralPathSegment::RuntimeIndex { index, .. } = seg {
                    reject(*index, rejected);
                }
            }
            for runtime_index in indices {
                reject(runtime_index.operand.value, rejected);
            }
            for case in cases {
                for (_, call) in &case.cleanup_calls {
                    audit_call_unsupported_scalars(call, resolved, rejected);
                    if let Some(sel) = call.target.selector() {
                        check_dom(sel, rejected);
                    }
                    for arg in &call.arguments {
                        if let LegalizedScalarArgument::Scalar { source, .. } = arg {
                            check_dom(source.value, rejected);
                        }
                    }
                }
                for sb in &case.structural_bindings {
                    for seg in &sb.semantic.argument.path {
                        if let StructuralPathSegment::RuntimeIndex { index, .. } = seg {
                            reject(*index, rejected);
                        }
                    }
                    for runtime_index in &sb.indices {
                        reject(runtime_index.operand.value, rejected);
                    }
                }
            }
        }
        Terminator::Crash { .. } => {}
        Terminator::PrivilegeExit {
            operands,
            restored_registers,
            ..
        } => {
            for operand in operands {
                reject(*operand, rejected);
            }
            if let Some(regs) = restored_registers {
                for seg in &regs.path {
                    if let StructuralPathSegment::RuntimeIndex { index, .. } = seg {
                        reject(*index, rejected);
                    }
                }
                for runtime_index in &regs.indices {
                    reject(runtime_index.operand.value, rejected);
                }
            }
        }
    }
}

fn remap_val(value_id: &mut ValueId, map: &DenseIdMap<ValueId, ValueId>) {
    if let Some(&root) = map.get(value_id) {
        *value_id = root;
    }
}

fn remap_path_indices(path: &mut [StructuralPathSegment], map: &DenseIdMap<ValueId, ValueId>) {
    for seg in path {
        if let StructuralPathSegment::RuntimeIndex { index, .. } = seg {
            remap_val(index, map);
        }
    }
}

fn remap_runtime_indices(
    indices: &mut [LegalizedRuntimeIndexOperand],
    map: &DenseIdMap<ValueId, ValueId>,
) {
    for runtime_index in indices {
        remap_val(&mut runtime_index.operand.value, map);
    }
}

fn remap_call_scalars(call: &mut LegalizedScalarCall, map: &DenseIdMap<ValueId, ValueId>) {
    if let target_vocabulary::NativeCallTarget::Callable { callee, .. } = &mut call.target {
        remap_val(callee, map);
    }
    for arg in &mut call.arguments {
        if let LegalizedScalarArgument::Scalar { source, .. } = arg {
            remap_val(&mut source.value, map);
        }
    }
}

fn rewrite_block_scalars(block: &mut LegalizedScalarBlock, map: &DenseIdMap<ValueId, ValueId>) {
    let mut map_fn = |value_id: ValueId| map.get(&value_id).copied().unwrap_or(value_id);
    for instr in &mut block.instructions {
        match &mut instr.kind {
            Kind::EstablishActivationClaim { committed, .. }
            | Kind::SplitActivationClaim {
                committed_at: committed,
                ..
            } => remap_val(committed, map),
            Kind::EstablishByteSequenceConcatenation { left, right, .. } => {
                left.remap_length(&mut map_fn);
                right.remap_length(&mut map_fn);
            }
            Kind::EstablishScalarArray { elements, .. } => {
                for value_id in elements {
                    remap_val(value_id, map);
                }
            }
            Kind::EstablishRecord { fields, .. } | Kind::EstablishCase { fields, .. } => {
                for field in fields {
                    match &mut field.value {
                        RecordFieldValue::Scalar { value, .. }
                        | RecordFieldValue::PendingScalar { value } => remap_val(value, map),
                        RecordFieldValue::Structural(arg) => {
                            remap_path_indices(&mut arg.path, map);
                        }
                        RecordFieldValue::Uninitialized => {}
                    }
                }
            }
            Kind::HostedWriteByteI32 { source, .. }
            | Kind::AlphaConsoleWriteByte { source, .. } => remap_val(source, map),
            Kind::AlphaConsoleReadByte { .. } => {}
            Kind::StructuralScalarFieldStore {
                path,
                value,
                indices,
                ..
            }
            | Kind::WriteOnlyPrimitiveStore {
                path,
                value,
                indices,
                ..
            } => {
                remap_path_indices(path, map);
                remap_runtime_indices(indices, map);
                remap_val(&mut value.value, map);
            }
            Kind::EstablishPrimitiveLocal { value, .. }
            | Kind::PrimitiveLocalStore { value, .. } => remap_val(&mut value.value, map),
            Kind::ByteSequenceLength {
                source, indices, ..
            }
            | Kind::ElementViewLength {
                source, indices, ..
            }
            | Kind::StructuralByteSequenceFieldLength {
                source, indices, ..
            }
            | Kind::StructuralByteViewFieldStore {
                destination: source,
                indices,
                ..
            } => {
                remap_path_indices(&mut source.path, map);
                remap_runtime_indices(indices, map);
            }
            Kind::GlobalDescriptorTable { path, indices, .. }
            | Kind::FxState { path, indices, .. }
            | Kind::ObserveStorageLocation { path, indices, .. }
            | Kind::PrimitiveScalarRead { path, indices, .. }
            | Kind::StructuralCaseMembership { path, indices, .. }
            | Kind::StoreStructuralField { path, indices, .. } => {
                remap_path_indices(path, map);
                remap_runtime_indices(indices, map);
            }
            Kind::StructuralLeafCopy { indices, .. } => remap_runtime_indices(indices, map),
            Kind::ByteSequencePredicate { operand, .. } => operand.remap_length(&mut map_fn),
            Kind::ByteSequenceEqual { left, right } => {
                left.remap_length(&mut map_fn);
                right.remap_length(&mut map_fn);
            }
            Kind::ByteSequenceSubslice {
                source,
                indices,
                start,
                end,
                length,
                ..
            }
            | Kind::ElementViewSubslice {
                source,
                indices,
                start,
                end,
                length,
                ..
            } => {
                remap_path_indices(&mut source.path, map);
                remap_runtime_indices(indices, map);
                remap_val(start, map);
                remap_val(end, map);
                remap_val(length, map);
            }
            Kind::ByteSequenceStore { length, .. }
            | Kind::StructuralByteSequenceFieldStore { length, .. } => remap_val(length, map),
            Kind::ByteSequenceWrite {
                destination,
                indices,
                index,
                value,
                length,
                ..
            } => {
                remap_path_indices(&mut destination.path, map);
                remap_runtime_indices(indices, map);
                remap_val(index, map);
                remap_val(value, map);
                remap_val(length, map);
            }
            Kind::StructuralByteSequenceFieldByteStore {
                index,
                value,
                length,
                ..
            } => {
                remap_val(index, map);
                remap_val(value, map);
                remap_val(length, map);
            }
            Kind::ElementViewWrite {
                path,
                destination,
                indices,
                index,
                value,
                length,
                ..
            } => {
                remap_path_indices(path, map);
                remap_path_indices(&mut destination.path, map);
                remap_runtime_indices(indices, map);
                remap_val(index, map);
                remap_val(value, map);
                remap_val(length, map);
            }
            Kind::ByteSequenceRead {
                source,
                indices,
                index,
                length,
                ..
            }
            | Kind::StructuralByteSequenceFieldRead {
                source,
                indices,
                index,
                length,
                ..
            } => {
                remap_path_indices(&mut source.path, map);
                remap_runtime_indices(indices, map);
                remap_val(index, map);
                remap_val(length, map);
            }
            Kind::ElementViewRead {
                source,
                path,
                indices,
                index,
                length,
                ..
            } => {
                remap_path_indices(&mut source.path, map);
                remap_path_indices(path, map);
                remap_runtime_indices(indices, map);
                remap_val(index, map);
                remap_val(length, map);
            }
            Kind::BorrowAt {
                address,
                element_count,
                ..
            } => {
                remap_val(address, map);
                if let Some(count) = element_count {
                    remap_val(count, map);
                }
            }
            Kind::EstablishAccessReference {
                source, indices, ..
            }
            | Kind::UpgradeMutability {
                source, indices, ..
            } => {
                remap_path_indices(&mut source.path, map);
                remap_runtime_indices(indices, map);
            }
            Kind::ElementViewFixedArray {
                source,
                indices,
                length,
                ..
            } => {
                remap_path_indices(&mut source.path, map);
                remap_runtime_indices(indices, map);
                remap_val(length, map);
            }
            Kind::EstablishReference {
                source,
                indices,
                storage,
                ..
            } => {
                remap_path_indices(&mut source.path, map);
                remap_runtime_indices(indices, map);
                if let Some(storage) = storage {
                    remap_val(&mut storage.byte_offset, map);
                    if let Some((end, _)) = &mut storage.window_end {
                        remap_val(end, map);
                    }
                }
            }
            Kind::EstablishElementView {
                source,
                indices,
                region,
                ..
            } => {
                remap_path_indices(&mut source.path, map);
                remap_runtime_indices(indices, map);
                match region {
                    terminal_psi::ElementViewRegion::WholeCollection => {}
                    terminal_psi::ElementViewRegion::WholeRepresentation {
                        source_length, ..
                    } => remap_val(source_length, map),
                    terminal_psi::ElementViewRegion::RepresentationBytes { start, end, .. } => {
                        remap_val(start, map);
                        remap_val(end, map);
                    }
                }
            }
            Kind::AccessorScalarAccess { transfer, .. } => {
                if let target_vocabulary::storage::AccessorTransfer::Scalar {
                    replacement: Some(value),
                } = transfer
                {
                    remap_val(value, map);
                }
            }
            Kind::ActivateTaskRegister { selector, .. }
            | Kind::ReloadSegmentDescriptors { selector, .. } => remap_val(selector, map),
            Kind::BooleanNot { operand }
            | Kind::IntegerWiden { operand, .. }
            | Kind::BitwiseNot { operand }
            | Kind::BitOp { operand, .. }
            | Kind::IntegerExactCast { operand, .. }
            | Kind::ScalarRepresentationView { operand, .. }
            | Kind::TrappingConvert { operand, .. } => remap_val(operand, map),
            Kind::Call(call) => remap_call_scalars(call, map),
            Kind::SaturatingBinary { left, right, .. }
            | Kind::TrappingBinary { left, right, .. }
            | Kind::ExactBinary { left, right, .. }
            | Kind::WrappingRemainder { left, right, .. }
            | Kind::WrappingDivide { left, right, .. }
            | Kind::WrappingAdd { left, right }
            | Kind::WrappingSubtract { left, right }
            | Kind::WrappingMultiply { left, right }
            | Kind::WrappingShiftLeft {
                value: left,
                count: right,
            }
            | Kind::WrappingShiftRight {
                value: left,
                count: right,
            }
            | Kind::ExactShiftLeft {
                value: left,
                count: right,
                ..
            }
            | Kind::ExactShiftRight {
                value: left,
                count: right,
                ..
            }
            | Kind::BitwiseAnd { left, right }
            | Kind::BitwiseOr { left, right }
            | Kind::BitwiseXor { left, right }
            | Kind::Compare { left, right, .. }
            | Kind::IeeeFloatCompare { left, right, .. } => {
                remap_val(left, map);
                remap_val(right, map);
            }
            Kind::IeeeFloatClassify { argument, .. } => remap_val(argument, map),
            Kind::NearestIeeeFloatArithmetic { arguments, .. } => {
                for arg in arguments {
                    remap_val(arg, map);
                }
            }
            Kind::FloatResultPolicy { policy, .. } => policy.map_operands(&mut map_fn),
            Kind::InstallStaticInterrupt { .. }
            | Kind::StaticInterrupt { .. }
            | Kind::AccessLifecycle { .. }
            | Kind::ReleaseActivationClaim { .. }
            | Kind::MergeActivationClaim { .. }
            | Kind::EstablishNativeCodeLayout { .. }
            | Kind::ProgramImageAddress { .. }
            | Kind::MachineAddress { .. }
            | Kind::ReadSegmentSelector { .. }
            | Kind::ReadTaskRegister { .. }
            | Kind::RegisterAccess { .. }
            | Kind::PortWrite { .. }
            | Kind::AtomicFence { .. }
            | Kind::SelectMachine { .. }
            | Kind::AtomicAccess { .. }
            | Kind::PackedIntegerUnary { .. }
            | Kind::PackedIntegerBinary { .. }
            | Kind::PackedFloatUnary { .. }
            | Kind::PackedFloatBinary { .. }
            | Kind::PackedIntegerTernary { .. }
            | Kind::PackedFloatTernary { .. }
            | Kind::EstablishStructuralArray { .. }
            | Kind::EstablishZeroedStructural { .. }
            | Kind::EstablishStructuralLocal { .. }
            | Kind::ReleaseReference { .. }
            | Kind::StructuralScalarFieldRead { .. }
            | Kind::DecomposeStructuralValue { .. }
            | Kind::EstablishTrivialAffineLocal { .. }
            | Kind::EstablishByteSequenceLiteral { .. }
            | Kind::Constant(_)
            | Kind::BoundarySettlement(_)
            | Kind::NormalizedForeignCall(_) => {}
            Kind::CoreResidentStore { address, value, .. } => {
                remap_val(address, map);
                match value {
                    target_operations::CoreResidentValueSource::Scalar { value, .. } => {
                        remap_val(value, map);
                    }
                    target_operations::CoreResidentValueSource::ZeroBytes { byte_length } => {
                        remap_val(byte_length, map);
                    }
                    target_operations::CoreResidentValueSource::CopyBytes {
                        source_address,
                        byte_length,
                    } => {
                        remap_val(source_address, map);
                        remap_val(byte_length, map);
                    }
                    target_operations::CoreResidentValueSource::Structural { .. } => {}
                }
            }
            Kind::CoreResidentLoad { address, .. } => {
                remap_val(address, map);
            }
            Kind::CoreResidentProject { address_source, .. } => match address_source {
                target_operations::CoreResidentAddressSource::ScalarAddress(address) => {
                    remap_val(address, map);
                }
                target_operations::CoreResidentAddressSource::Slice { base, count } => {
                    remap_val(base, map);
                    remap_val(count, map);
                }
                target_operations::CoreResidentAddressSource::PinnedField { .. }
                | target_operations::CoreResidentAddressSource::PlaceAddress { .. } => {}
            },
        }
    }

    let rewrite_succ = |succ: &mut LegalizedScalarSuccessor| {
        for (_, call) in &mut succ.cleanup_calls {
            remap_call_scalars(call, map);
        }
        succ.bindings
            .retain(|binding| !map.contains_key(&binding.parameter));
        for binding in &mut succ.bindings {
            remap_val(&mut binding.argument, map);
        }
    };
    match &mut block.terminator {
        Terminator::Jump { successor, .. } => rewrite_succ(successor),
        Terminator::Conditional {
            condition,
            when_true,
            when_false,
            ..
        } => {
            remap_val(condition, map);
            rewrite_succ(when_true);
            rewrite_succ(when_false);
        }
        Terminator::Return(returned) => {
            if let LegalizedScalarReturnValue::Value { value, .. } = &mut returned.value {
                remap_val(value, map);
            }
        }
        Terminator::ReturnCleanup { returned, calls } => {
            if let LegalizedScalarReturnValue::Value { value, .. } = &mut returned.value {
                remap_val(value, map);
            }
            for (_, call) in calls {
                remap_call_scalars(call, map);
            }
        }
        Terminator::InvokeNoNormal { call, .. } => remap_call_scalars(call, map),
        Terminator::StructuralCase { cases, .. } => {
            for case in cases {
                for (_, call) in &mut case.cleanup_calls {
                    remap_call_scalars(call, map);
                }
            }
        }
        Terminator::PrivilegeExit {
            operands,
            restored_registers,
            ..
        } => {
            for operand in operands {
                remap_val(operand, map);
            }
            if let Some(regs) = restored_registers {
                remap_path_indices(&mut regs.path, map);
                remap_runtime_indices(&mut regs.indices, map);
            }
        }
        Terminator::EliminateEmpty { .. }
        | Terminator::ExternalCompletion { .. }
        | Terminator::Crash { .. } => {}
    }
}

#[cfg(test)]
mod tests;
