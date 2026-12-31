// Reconstructs the live frontier and retained loans at every possibly suspending
// call directly from a lowered `TerminalMachine`.
//
// Per `wiki/spec/terminal-psi/calls_and_outcomes.md#suspension`, a suspension
// site binds the exact call, crossing, callee, and commitment to the ordered
// live frontier. While the call is parked, the operation has not completed and
// its result is not yet established, so the frontier consists of everything the
// caller will still use after resumption plus every structural argument lent or
// passed to the call. Lowering publishes one site and one plan per possibly
// suspending call, and the checker reconstructs both with these same functions
// and compares so a plan is never taken on a producer's word.
//
// `BlockLiveness` computes word-packed backward liveness over all blocks of a
// machine using a CSR predecessor worklist (`solve_entering_liveness_worklist`).
// Scalars are SSA values; structural roots follow the same single-producer rule
// (operation result, block/machine parameter, or the establishing destination of
// a byte literal / trivial affine local), with every later read, store, or
// cleanup acting as a use. `MachineFrontiers` caches block liveness, sorted
// scalar declarations, and a lazily built `LoanGraph` (`loans.rs`) so machines
// with no live borrows skip descriptor-flow analysis altogether.

// This module reconstructs call-site frontiers and loan lineages from lowered
// `TerminalPsi` operations. It does not choose stack-frame layouts, emit
// coroutine state machines, or decide suspension-crossing admission rules.

// Companion loan-lineage tracing lives in `suspension_frontier/loans.rs`;
// liveness worklist and bitset unit tests live at the bottom of this file.

mod loans;

use crate::descriptors::row_source::DescriptorRowSource;
use semantic_vocabulary::{
    OperationId, PlaceId, ScalarType, StructuralTypeId, SuspensionCrossingId,
    TargetMachineCallable, ValueId,
};
use terminal_psi::{
    Block, Operation, OperationResult, StructuralAccess, StructuralArgument, StructuralPathSegment,
    TerminalMachine, TerminalModule, TerminalSuspensionCallPlan, TerminalSuspensionCallSite,
    TerminalSuspensionCallTarget, TerminalSuspensionLiveValue, TerminalSuspensionPlace,
    TerminalSuspensionStorage, TerminalSuspensionValueLoans, TerminalSuspensionValueType,
};

use self::loans::LoanGraph;

/// A call through a machine value uses that value's public contract, not a
/// guess about the body it selects. A declared call uses its selected,
/// machine or boundary contract. Returns `None` when no contract is available.
pub fn call_may_suspend(module: &TerminalModule, operation: &Operation) -> Option<bool> {
    suspension_call(module, operation).map(|(_, may_suspend)| may_suspend)
}

/// Like `call_may_suspend`, but narrows a `CallMachine` to the union of its
/// resolved selections' published suspension contracts when `callable_values`
/// is supplied (`wiki/spec/language/effects.md#known-dynamic-selections`).
pub fn call_may_suspend_in(
    module: &TerminalModule,
    machine: semantic_vocabulary::MachineId,
    operation: &Operation,
    callable_values: Option<&crate::callable_values::CallableValueProgram<'_>>,
) -> Option<bool> {
    if let Some(call) = operation.kind.callable_invocation()
        && let Some(values) = callable_values
        && let Ok(possibilities) = crate::callable_values::resolve_callable_value(
            values,
            crate::callable_values::CallableValueQuery::Scalar {
                machine,
                value: call.callee,
                contract: call.contract,
            },
        )
        && (!possibilities.descriptors.is_empty()
            || !possibilities.inputs.is_empty()
            || !possibilities.unresolved_ceilings.is_empty())
    {
        let mut may_suspend = false;
        for descriptor_id in &possibilities.descriptors {
            let descriptor = module.execution.callables.descriptor(*descriptor_id)?;
            let target = module.machine(descriptor.machine)?;
            may_suspend |= target.published_may_suspend;
        }
        for input in &possibilities.inputs {
            may_suspend |= module
                .execution
                .callables
                .contract(input.contract)?
                .envelope
                .suspends;
        }
        for ceiling in &possibilities.unresolved_ceilings {
            may_suspend |= module
                .execution
                .callables
                .contract(*ceiling)?
                .envelope
                .suspends;
        }
        return Some(may_suspend);
    }
    call_may_suspend(module, operation)
}

fn suspension_call(
    module: &TerminalModule,
    operation: &Operation,
) -> Option<(TerminalSuspensionCallTarget, bool)> {
    if let Some(call) = operation.kind.callable_invocation() {
        let may_suspend = module
            .execution
            .callables
            .contract(call.contract)?
            .envelope
            .suspends;
        return Some((
            TerminalSuspensionCallTarget::Callable {
                callee: call.callee,
                contract: call.contract,
            },
            may_suspend,
        ));
    }
    let inputs = operation.declared_invocation()?;
    let may_suspend = match (inputs.callee, inputs.required_contract) {
        (TargetMachineCallable::Machine(body), Some(required)) => module
            .invocation_machine_contract(body, Some(required))
            .map(|contract| contract.published_may_suspend),
        (TargetMachineCallable::Machine(callee), None) => module
            .machine(callee)
            .map(|machine| machine.published_may_suspend),
        (TargetMachineCallable::Boundary(boundary), _) => module
            .boundary_machine(boundary)
            .and_then(|boundary| boundary.declaration.as_ref())
            .map(|declaration| declaration.source.published_may_suspend),
    }?;
    let target = match inputs.callee {
        TargetMachineCallable::Machine(callee) => TerminalSuspensionCallTarget::Machine(callee),
        TargetMachineCallable::Boundary(boundary) => {
            TerminalSuspensionCallTarget::Boundary(boundary)
        }
    };
    Some((target, may_suspend))
}

/// One thing liveness follows: a scalar value or a whole structural root.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Name {
    Value(ValueId),
    Root(PlaceId),
}

fn push_path_values(path: &[StructuralPathSegment], uses: &mut Vec<Name>) {
    for segment in path {
        if let StructuralPathSegment::RuntimeIndex { index, .. } = segment {
            uses.push(Name::Value(*index));
        }
    }
}

fn push_operation_uses(operation: &Operation, uses: &mut Vec<Name>) {
    let mut kind = operation.kind.clone();
    kind.map_scalar_uses(&mut |value| {
        uses.push(Name::Value(value));
        value
    });
    operation.kind.visit_storage_uses_with_arguments(
        |_| true,
        |storage, _| {
            use terminal_psi::StructuralStorageUse;
            let root = match storage {
                StructuralStorageUse::Place(root)
                | StructuralStorageUse::Canonical { root, .. }
                | StructuralStorageUse::ObservedField { root, .. } => root,
                StructuralStorageUse::Projection(projection) => {
                    push_path_values(projection.path, uses);
                    projection.root
                }
                StructuralStorageUse::Element { descriptor, path } => {
                    push_path_values(descriptor.path, uses);
                    push_path_values(path, uses);
                    descriptor.root
                }
                StructuralStorageUse::Type(_) => return,
            };
            uses.push(Name::Root(root));
        },
    );
    for argument in operation.kind.structural_arguments() {
        uses.push(Name::Root(argument.place));
        push_path_values(&argument.path, uses);
    }
}

fn operation_definition(operation: &Operation) -> Option<Name> {
    match &operation.result {
        OperationResult::Unit => match &operation.kind {
            terminal_psi::OperationKind::EstablishByteSequenceLiteral { destination, .. }
            | terminal_psi::OperationKind::EstablishTrivialAffineLocal { destination } => {
                Some(Name::Root(*destination))
            }
            _ => None,
        },
        OperationResult::Scalar(value) => Some(Name::Value(value.id)),
        OperationResult::Structural(result) => Some(Name::Root(result.place)),
    }
}

fn push_terminator_uses(block: &Block, uses: &mut Vec<Name>) {
    block.terminator.visit_scalar_uses(&mut |value| {
        uses.push(Name::Value(value));
    });
    block.terminator.visit_storage_uses_with_arguments(
        |_| true,
        |projection| {
            uses.push(Name::Root(projection.root));
            push_path_values(projection.path, uses);
        },
    );
    for (_, arguments) in block.terminator.successor_storage_transfers() {
        for argument in arguments {
            uses.push(Name::Root(argument.place));
            push_path_values(&argument.path, uses);
        }
    }
}

/// What `block` defines on entry: its own parameters.
fn entry_definitions(block: &Block) -> impl Iterator<Item = Name> + '_ {
    block
        .parameters
        .iter()
        .map(|parameter| Name::Value(parameter.id))
        .chain(
            block
                .structural_parameters
                .iter()
                .map(|parameter| Name::Root(parameter.place)),
        )
}

fn sort_dedup_if_needed<T: Ord>(items: &mut Vec<T>) {
    if items.len() <= 1 || items.windows(2).all(|pair| pair[0] < pair[1]) {
        return;
    }
    if !items.is_sorted() {
        items.sort_unstable();
    }
    items.dedup();
}

const LIVE_SET_MAX_DENSE_WORDS: usize = 1024;
const LIVE_SET_SPARSE_INITIAL_SLOTS: usize = 16;

#[derive(Default)]
struct PackedRawIdSet {
    dense_words: Vec<u64>,     // Bit `raw_id - 1` for IDs `1..=65_536`.
    touched_words: Vec<usize>, // Indices of non-zero words so draining is O(touched), not O(max_id).
    sparse_slots: Vec<u64>,    // Power-of-two linear-probing table for IDs > 65_536; 0 = empty.
    sparse_len: usize,
}

impl PackedRawIdSet {
    fn key_hash(raw_id: u64) -> usize {
        use std::hash::BuildHasher;
        arena::BuildIndexHasher.hash_one(raw_id) as usize
    }

    fn grow_sparse(&mut self, new_capacity: usize) {
        let mut rebuilt = vec![0u64; new_capacity];
        let mask = new_capacity - 1;
        for &existing in &self.sparse_slots {
            if existing != 0 {
                let mut slot_index = Self::key_hash(existing) & mask;
                while rebuilt[slot_index] != 0 {
                    slot_index = (slot_index + 1) & mask;
                }
                rebuilt[slot_index] = existing;
            }
        }
        self.sparse_slots = rebuilt;
    }

    fn insert_raw(&mut self, raw_id: u64) {
        debug_assert!(raw_id > 0);
        let zero_based = raw_id - 1;
        if zero_based < (LIVE_SET_MAX_DENSE_WORDS as u64) * 64 {
            let word_index = (zero_based >> 6) as usize;
            if word_index >= self.dense_words.len() {
                self.dense_words.resize(word_index + 1, 0);
            }
            let prev = self.dense_words[word_index];
            if prev == 0 {
                self.touched_words.push(word_index);
            }
            self.dense_words[word_index] = prev | (1u64 << (zero_based & 63));
            return;
        }
        if self.sparse_slots.is_empty() {
            self.sparse_slots = vec![0u64; LIVE_SET_SPARSE_INITIAL_SLOTS];
        }
        let mask = self.sparse_slots.len() - 1;
        let mut slot_index = Self::key_hash(raw_id) & mask;
        loop {
            let existing = self.sparse_slots[slot_index];
            if existing == raw_id {
                return;
            }
            if existing == 0 {
                break;
            }
            slot_index = (slot_index + 1) & mask;
        }
        if self.sparse_len.saturating_add(1).saturating_mul(4)
            > self.sparse_slots.len().saturating_mul(3)
        {
            self.grow_sparse(self.sparse_slots.len().saturating_mul(2));
            let mask = self.sparse_slots.len() - 1;
            slot_index = Self::key_hash(raw_id) & mask;
            while self.sparse_slots[slot_index] != 0 {
                slot_index = (slot_index + 1) & mask;
            }
        }
        self.sparse_slots[slot_index] = raw_id;
        self.sparse_len += 1;
    }

    fn remove_raw(&mut self, raw_id: u64) {
        debug_assert!(raw_id > 0);
        let zero_based = raw_id - 1;
        if zero_based < (LIVE_SET_MAX_DENSE_WORDS as u64) * 64 {
            let word_index = (zero_based >> 6) as usize;
            if let Some(word) = self.dense_words.get_mut(word_index) {
                *word &= !(1u64 << (zero_based & 63));
            }
            return;
        }
        if self.sparse_len == 0 {
            return;
        }
        let mask = self.sparse_slots.len() - 1;
        let mut slot_index = Self::key_hash(raw_id) & mask;
        loop {
            let existing = self.sparse_slots[slot_index];
            if existing == 0 {
                return;
            }
            if existing == raw_id {
                break;
            }
            slot_index = (slot_index + 1) & mask;
        }
        // Tombstone-free backward-shift deletion to keep linear-probe chains intact.
        let mut hole = slot_index;
        let mut cursor = (hole + 1) & mask;
        loop {
            let candidate = self.sparse_slots[cursor];
            if candidate == 0 {
                self.sparse_slots[hole] = 0;
                self.sparse_len -= 1;
                return;
            }
            let home = Self::key_hash(candidate) & mask;
            let dist_candidate = cursor.wrapping_sub(home) & mask;
            let dist_hole = cursor.wrapping_sub(hole) & mask;
            if dist_candidate >= dist_hole {
                self.sparse_slots[hole] = candidate;
                hole = cursor;
            }
            cursor = (cursor + 1) & mask;
        }
    }

    fn drain_sorted_into<T>(&mut self, out: &mut Vec<T>, wrap: impl Fn(u64) -> T) {
        if self.touched_words.len() > 1 {
            self.touched_words.sort_unstable();
        }
        for &word_index in &self.touched_words {
            let mut word = std::mem::take(&mut self.dense_words[word_index]);
            while word != 0 {
                let bit = word.trailing_zeros();
                let raw_id = ((word_index as u64) << 6) + u64::from(bit) + 1;
                out.push(wrap(raw_id));
                word &= word - 1;
            }
        }
        self.touched_words.clear();
        if self.sparse_len > 0 {
            let mut sparse_ids = Vec::with_capacity(self.sparse_len);
            for slot in &mut self.sparse_slots {
                if *slot != 0 {
                    sparse_ids.push(std::mem::take(slot));
                }
            }
            self.sparse_len = 0;
            sparse_ids.sort_unstable();
            for raw_id in sparse_ids {
                out.push(wrap(raw_id));
            }
        }
    }
}

/// Packed bitset + sparse open-addressed set of live `Name`s, mirroring the
/// O(1) per-operation bitset transfer pass in `suspension_frontier.omg`.
#[derive(Default)]
struct LiveNameSet {
    values: PackedRawIdSet,
    roots: PackedRawIdSet,
}

impl LiveNameSet {
    fn insert(&mut self, name: Name) {
        match name {
            Name::Value(id) => self.values.insert_raw(id.get()),
            Name::Root(id) => self.roots.insert_raw(id.get()),
        }
    }

    fn remove(&mut self, name: Name) {
        match name {
            Name::Value(id) => self.values.remove_raw(id.get()),
            Name::Root(id) => self.roots.remove_raw(id.get()),
        }
    }

    fn drain_sorted_into(&mut self, out: &mut Vec<Name>) {
        self.values.drain_sorted_into(out, |raw_id| {
            Name::Value(ValueId::new(raw_id).expect("non-zero value id"))
        });
        self.roots.drain_sorted_into(out, |raw_id| {
            Name::Root(PlaceId::new(raw_id).expect("non-zero place id"))
        });
    }
}

/// The sorted unique names live after the operation at `position` of `block`,
/// given what is live when the block ends.
fn live_after(block: &Block, position: usize, mut live: Vec<Name>) -> Vec<Name> {
    let mut live_set = LiveNameSet::default();
    for name in live.drain(..) {
        live_set.insert(name);
    }
    let mut op_uses = Vec::new();
    push_terminator_uses(block, &mut op_uses);
    for used in op_uses.drain(..) {
        live_set.insert(used);
    }
    for operation in block.operations.iter().skip(position + 1).rev() {
        if let Some(defined) = operation_definition(operation) {
            live_set.remove(defined);
        }
        push_operation_uses(operation, &mut op_uses);
        for used in op_uses.drain(..) {
            live_set.insert(used);
        }
    }
    live_set.drain_sorted_into(&mut live);
    live
}

/// Word-packed backward liveness over all blocks of a machine.
struct BlockLiveness {
    names: Vec<Name>,   // Sorted unique names across all blocks; index is bit position.
    words: usize,       // `names.len().div_ceil(64)` `u64` words per block.
    entering: Vec<u64>, // Flattened `block_count * words` live-in bitsets.
}

impl BlockLiveness {
    fn compute(body: crate::module_analyses::body_cursor::MachineBodyRef<'_>) -> Self {
        let block_count = body.len();
        if block_count == 0 {
            return Self {
                names: Vec::new(),
                words: 0,
                entering: Vec::new(),
            };
        }
        // Pass 1: extract each block's upward-exposed uses and killed defs into
        // flat CSR arrays using O(1) bitset ops (reusing per-block scratch).
        let mut block_use_offsets: Vec<usize> = Vec::with_capacity(block_count + 1);
        let mut block_use_names: Vec<Name> = Vec::new();
        let mut block_def_offsets: Vec<usize> = Vec::with_capacity(block_count + 1);
        let mut block_def_names: Vec<Name> = Vec::new();
        block_use_offsets.push(0);
        block_def_offsets.push(0);
        let mut all_names: Vec<Name> = Vec::new();
        let mut use_set = LiveNameSet::default();
        let mut uses: Vec<Name> = Vec::new();
        let mut defs: Vec<Name> = Vec::new();
        let mut op_uses = Vec::new();
        for block_slot in 0..block_count {
            let block = body.block_at(block_slot);
            uses.clear();
            defs.clear();
            push_terminator_uses(&block, &mut op_uses);
            for used in op_uses.drain(..) {
                use_set.insert(used);
            }
            for operation in block.operations.iter().rev() {
                if let Some(defined) = operation_definition(operation) {
                    use_set.remove(defined);
                    defs.push(defined);
                }
                push_operation_uses(operation, &mut op_uses);
                for used in op_uses.drain(..) {
                    use_set.insert(used);
                }
            }
            for defined in entry_definitions(&block) {
                use_set.remove(defined);
                defs.push(defined);
            }
            use_set.drain_sorted_into(&mut uses);
            sort_dedup_if_needed(&mut defs);
            all_names.extend_from_slice(&uses);
            all_names.extend_from_slice(&defs);
            block_use_names.extend_from_slice(&uses);
            block_def_names.extend_from_slice(&defs);
            block_use_offsets.push(block_use_names.len());
            block_def_offsets.push(block_def_names.len());
        }
        sort_dedup_if_needed(&mut all_names);
        let words = all_names.len().div_ceil(64);
        if words == 0 {
            return Self {
                names: all_names,
                words: 0,
                entering: Vec::new(),
            };
        }
        let mut use_bits = vec![0u64; block_count * words];
        let mut def_bits = vec![0u64; block_count * words];
        for block_index in 0..block_count {
            let base = block_index * words;
            for name in
                &block_use_names[block_use_offsets[block_index]..block_use_offsets[block_index + 1]]
            {
                let name_index = all_names
                    .binary_search(name)
                    .expect("name collected in pass 1");
                use_bits[base + (name_index / 64)] |= 1u64 << (name_index % 64);
            }
            for name in
                &block_def_names[block_def_offsets[block_index]..block_def_offsets[block_index + 1]]
            {
                let name_index = all_names
                    .binary_search(name)
                    .expect("name collected in pass 1");
                def_bits[base + (name_index / 64)] |= 1u64 << (name_index % 64);
            }
        }
        // Pre-resolve successor block indices into a flat CSR-style list.
        let mut succ_offsets = Vec::with_capacity(block_count + 1);
        let mut succ_targets = Vec::new();
        for block_slot in 0..block_count {
            succ_offsets.push(succ_targets.len());
            body.visit_successor_targets(block_slot, |successor| {
                if let Some(slot) = body.block_slot(successor) {
                    succ_targets.push(slot);
                }
            });
        }
        succ_offsets.push(succ_targets.len());

        // Fast exit when no CFG edges exist: `entering == use_bits` directly.
        if succ_targets.is_empty() {
            return Self {
                names: all_names,
                words,
                entering: use_bits,
            };
        }

        // Pass 2: word-packed backward liveness via CSR predecessor worklist.
        let entering = solve_entering_liveness_worklist(
            block_count,
            words,
            &succ_offsets,
            &succ_targets,
            &use_bits,
            &def_bits,
        );
        Self {
            names: all_names,
            words,
            entering,
        }
    }

    fn collect_live_out(
        &self,
        body: crate::module_analyses::body_cursor::MachineBodyRef<'_>,
        block: &Block,
    ) -> Result<Vec<Name>, &'static str> {
        let mut live_out_bits = vec![0u64; self.words];
        for successor in block.terminator.successor_target_iter() {
            let slot = body
                .block_slot(successor)
                .ok_or("a suspension crossing's block leaves for an absent block")?;
            let base = slot * self.words;
            for word_index in 0..self.words {
                live_out_bits[word_index] |= self.entering[base + word_index];
            }
        }
        let mut out = Vec::new();
        for (word_index, &word) in live_out_bits.iter().enumerate() {
            let mut bits = word;
            while bits != 0 {
                let tz = bits.trailing_zeros() as usize;
                out.push(self.names[word_index * 64 + tz]);
                bits &= bits - 1;
            }
        }
        Ok(out)
    }
}

pub(super) fn contains_borrows(
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    type_id: StructuralTypeId,
) -> bool {
    types.has_borrowed_storage(type_id)
}

fn loans_of(
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    structural_type: StructuralTypeId,
    access: StructuralAccess,
) -> TerminalSuspensionValueLoans {
    if access == StructuralAccess::Owned && !contains_borrows(types, structural_type) {
        TerminalSuspensionValueLoans::ViewFree
    } else {
        TerminalSuspensionValueLoans::Unresolved
    }
}

/// Crossings in one caller share its block liveness and the transport of its
/// reference descriptors. A machine without a live reference needs no descriptor graph.
pub struct MachineFrontiers<'a, 'r> {
    module: &'a TerminalModule,
    machine: &'a TerminalMachine,
    rows: DescriptorRowSource<'r, 'a>,
    liveness: BlockLiveness,
    scalar_declarations: std::cell::OnceCell<Vec<(ValueId, ScalarType, TerminalSuspensionStorage)>>, // Sorted by `ValueId`, built lazily on first `call_plan`.
    loan_graph: std::cell::OnceCell<LoanGraph>, // Built lazily only when a call actually has live or passed borrows.
}

impl<'a, 'r> MachineFrontiers<'a, 'r> {
    pub fn new(module: &'a TerminalModule, machine: &'a TerminalMachine) -> Self {
        Self::with_rows(DescriptorRowSource::new(module), machine)
    }

    /// `new`, reading the machine's reference rows from the module's shared
    /// analyses, so the frontiers of several callers adapt each body once.
    pub fn new_in(analyses: &'r crate::ModuleAnalyses<'a>, machine: &'a TerminalMachine) -> Self {
        Self::with_rows(DescriptorRowSource::of(analyses), machine)
    }

    fn with_rows(rows: DescriptorRowSource<'r, 'a>, machine: &'a TerminalMachine) -> Self {
        let module = rows.module();
        Self {
            module,
            machine,
            rows,
            liveness: BlockLiveness::compute(
                crate::module_analyses::body_cursor::MachineBodyRef::from_machine_in(
                    module, machine,
                ),
            ),
            scalar_declarations: Default::default(),
            loan_graph: Default::default(),
        }
    }

    fn scalar_declarations(&self) -> &[(ValueId, ScalarType, TerminalSuspensionStorage)] {
        self.scalar_declarations.get_or_init(|| {
            let machine = self.machine;
            let mut declarations = Vec::new();
            for declared in &machine.parameters {
                declarations.push((
                    declared.id,
                    declared.scalar_type,
                    TerminalSuspensionStorage::Parameter,
                ));
            }
            let body = crate::module_analyses::body_cursor::MachineBodyRef::from_machine_in(
                self.module,
                machine,
            );
            for block_slot in 0..body.len() {
                for declared in body.block_parameters(block_slot) {
                    declarations.push((
                        declared.id,
                        declared.scalar_type,
                        TerminalSuspensionStorage::Parameter,
                    ));
                }
                for op_index in 0..body.block_op_count(block_slot) {
                    if let Some((slab, op_row)) = body.slab_op_row(block_slot, op_index) {
                        if op_row.result_kind == 1
                            && let terminal_psi::machines::body_slab::ResultFields::Scalar(result) =
                                op_row.header(slab).result
                        {
                            declarations.push((
                                result.id,
                                result.scalar_type,
                                TerminalSuspensionStorage::Local,
                            ));
                        }
                    } else if let Some(result) =
                        body.op_at(block_slot, op_index).result.scalar_ref()
                    {
                        declarations.push((
                            result.id,
                            result.scalar_type,
                            TerminalSuspensionStorage::Local,
                        ));
                    }
                }
            }
            if declarations.len() > 1 && !declarations.windows(2).all(|pair| pair[0].0 < pair[1].0)
            {
                if !declarations.is_sorted_by_key(|(id, _, _)| *id) {
                    declarations.sort_by_key(|(id, _, _)| *id);
                }
                declarations.dedup_by_key(|(id, _, _)| *id);
            }
            declarations
        })
    }

    fn loan_graph(&self) -> &LoanGraph {
        self.loan_graph
            .get_or_init(|| LoanGraph::build(self.module, self.machine, &self.rows))
    }

    fn call_needs_loans(&self, call: &Operation, live: &[Name]) -> bool {
        let types = self.rows.type_index();
        let root_has_borrows = |root: PlaceId| {
            self.machine
                .structural_parameter(root)
                .is_some_and(|param| param.access != StructuralAccess::Owned)
                || self
                    .machine
                    .structural_place_type(root)
                    .is_some_and(|ty| contains_borrows(types, ty))
        };
        live.iter().any(|name| match *name {
            Name::Root(root) => root_has_borrows(root),
            Name::Value(_) => false,
        }) || terminal_psi::call_structural_arguments(&call.kind)
            .iter()
            .any(|arg| {
                arg.access != StructuralAccess::Owned
                    || self
                        .machine
                        .structural_place_type(arg.place)
                        .and_then(|root_ty| {
                            crate::runtime_structural_path_tip(types, root_ty, &arg.path)
                        })
                        .is_some_and(|tip| contains_borrows(types, tip.id))
            })
    }

    pub fn call_plan(
        &self,
        operation: OperationId,
        crossing: SuspensionCrossingId,
    ) -> Result<TerminalSuspensionCallPlan, &'static str> {
        let module = self.module;
        let machine = self.machine;
        let body =
            crate::module_analyses::body_cursor::MachineBodyRef::from_machine_in(module, machine);
        let (block_position, position) = (0..body.len())
            .find_map(|block_position| {
                (0..body.block_op_count(block_position))
                    .find(|&op_index| body.op_id_at(block_position, op_index) == operation)
                    .map(|position| (block_position, position))
            })
            .ok_or("a suspension crossing names no operation of its machine")?;
        let block = body.block_at(block_position);
        let call = &block.operations[position];
        let (target, true) = suspension_call(module, call)
            .ok_or("a suspension crossing has no call with a published contract")?
        else {
            return Err("a suspension crossing is on a call that cannot suspend");
        };
        let live_out = self.liveness.collect_live_out(body, &block)?;
        let mut live = live_after(&block, position, live_out);
        // The parked call has not completed, so its result is not established.
        if let Some(defined) = operation_definition(call)
            && let Ok(defined_index) = live.binary_search(&defined)
        {
            live.remove(defined_index);
        }

        let at = (block.id, position as u32);
        let types = self.rows.type_index();
        let has_loans = self.call_needs_loans(call, &live);
        if has_loans {
            self.loan_graph()
                .retain_backing_roots(types, machine, at, call, &mut live);
        }

        let scalar_decls = self.scalar_declarations();
        let scalar_type = |value: ValueId| {
            scalar_decls
                .binary_search_by_key(&value, |(id, _, _)| *id)
                .ok()
                .map(|decl_index| (scalar_decls[decl_index].1, scalar_decls[decl_index].2))
        };
        let mut rows = Vec::new();
        for name in &live {
            match *name {
                Name::Value(value) => {
                    let (scalar, storage) = scalar_type(value)
                        .ok_or("a live scalar has no declaration in its machine")?;
                    rows.push(TerminalSuspensionLiveValue {
                        place: TerminalSuspensionPlace::Scalar(value),
                        value_type: TerminalSuspensionValueType::Scalar(scalar),
                        storage,
                        claim_count: 0,
                        claims: Vec::new(),
                        loans: TerminalSuspensionValueLoans::ViewFree,
                    });
                }
                Name::Root(root) => {
                    let structural_type = machine
                        .structural_place_type(root)
                        .ok_or("a live structural root has no declared type")?;
                    let parameter = machine.structural_parameter(root);
                    let (access, storage) = match parameter {
                        Some(parameter) => (parameter.access, TerminalSuspensionStorage::Parameter),
                        None => (StructuralAccess::Owned, TerminalSuspensionStorage::Local),
                    };
                    rows.push(TerminalSuspensionLiveValue {
                        place: TerminalSuspensionPlace::Structural(StructuralArgument {
                            place: root,
                            path: terminal_psi::ThinList::new(),
                            access,
                        }),
                        value_type: TerminalSuspensionValueType::Structural(structural_type),
                        storage,
                        claim_count: 0,
                        claims: Vec::new(),
                        loans: loans_of(types, structural_type, access),
                    });
                }
            }
        }
        // What the call was lent or given stays with the incomplete callee.
        for argument in terminal_psi::call_structural_arguments(&call.kind) {
            let root = machine
                .structural_place_type(argument.place)
                .ok_or("a call argument names a root with no declared type")?;
            let structural_type = crate::runtime_structural_path_tip(types, root, &argument.path)
                .ok_or("a call argument's path selects no declared type")?
                .id;
            rows.push(TerminalSuspensionLiveValue {
                place: TerminalSuspensionPlace::Structural(argument.clone()),
                value_type: TerminalSuspensionValueType::Structural(structural_type),
                storage: TerminalSuspensionStorage::CallArgument,
                claim_count: 0,
                claims: Vec::new(),
                loans: loans_of(types, structural_type, argument.access),
            });
        }
        if rows.len() > 1
            && !rows.is_sorted_by(|left, right| {
                (&left.place, left.storage, left.value_type)
                    <= (&right.place, right.storage, right.value_type)
            })
        {
            rows.sort_by(|left, right| {
                (&left.place, left.storage, left.value_type).cmp(&(
                    &right.place,
                    right.storage,
                    right.value_type,
                ))
            });
        }
        let live_value_count = u32::try_from(rows.len())
            .map_err(|_| "a suspension frontier holds more rows than a plan can count")?;
        let loans = if has_loans {
            self.loan_graph()
                .populate_loans(types, machine, at, &mut rows)?
        } else {
            Default::default()
        };
        Ok(TerminalSuspensionCallPlan {
            operation,
            crossing,
            target,
            live_value_count,
            live_values: rows,
            loans,
        })
    }
}

/// The site of `plan`: the same call and crossing, with the commitment to
/// its frontier.
pub fn call_site(
    module: &TerminalModule,
    plan: &TerminalSuspensionCallPlan,
) -> TerminalSuspensionCallSite {
    TerminalSuspensionCallSite {
        operation: plan.operation,
        crossing: plan.crossing,
        target: plan.target,
        frontier_commitment: terminal_psi::suspension_frontier_commitment(&module.identities, plan),
    }
}

fn solve_entering_liveness_worklist(
    block_count: usize,
    words_per_block: usize,
    succ_offsets: &[usize],
    succ_targets: &[usize],
    use_bits: &[u64],
    def_bits: &[u64],
) -> Vec<u64> {
    let mut entering = use_bits.to_vec();
    if block_count == 0 || words_per_block == 0 || succ_targets.is_empty() {
        return entering;
    }
    let mut pred_counts = vec![0usize; block_count];
    for &succ_block in succ_targets {
        pred_counts[succ_block] += 1;
    }
    let mut pred_offsets = Vec::with_capacity(block_count + 1);
    let mut running_offset = 0usize;
    for &count in &pred_counts {
        pred_offsets.push(running_offset);
        running_offset += count;
    }
    pred_offsets.push(running_offset);
    let mut pred_targets = vec![0usize; running_offset];
    let mut write_cursors = pred_offsets[..block_count].to_vec();
    for block_index in 0..block_count {
        for &succ_block in &succ_targets[succ_offsets[block_index]..succ_offsets[block_index + 1]] {
            let cursor = write_cursors[succ_block];
            pred_targets[cursor] = block_index;
            write_cursors[succ_block] = cursor + 1;
        }
    }

    // Seed blocks with successors in ascending order so LIFO pops visit reverse order first.
    let mut worklist: Vec<usize> = Vec::with_capacity(block_count);
    let mut in_worklist = vec![false; block_count];
    for block_index in 0..block_count {
        if succ_offsets[block_index] < succ_offsets[block_index + 1] {
            worklist.push(block_index);
            in_worklist[block_index] = true;
        }
    }
    let mut live_out = vec![0u64; words_per_block];
    while let Some(block_index) = worklist.pop() {
        in_worklist[block_index] = false;
        let succ_slice = &succ_targets[succ_offsets[block_index]..succ_offsets[block_index + 1]];
        live_out.fill(0);
        for &succ_block in succ_slice {
            let succ_base = succ_block * words_per_block;
            for word_index in 0..words_per_block {
                live_out[word_index] |= entering[succ_base + word_index];
            }
        }
        let block_base = block_index * words_per_block;
        let mut block_changed = false;
        for word_index in 0..words_per_block {
            let next_word = use_bits[block_base + word_index]
                | (live_out[word_index] & !def_bits[block_base + word_index]);
            if next_word != entering[block_base + word_index] {
                entering[block_base + word_index] = next_word;
                block_changed = true;
            }
        }
        if block_changed {
            for &pred_block in
                &pred_targets[pred_offsets[block_index]..pred_offsets[block_index + 1]]
            {
                if !in_worklist[pred_block] {
                    in_worklist[pred_block] = true;
                    worklist.push(pred_block);
                }
            }
        }
    }
    entering
}

#[cfg(test)]
mod liveness_worklist_tests {
    use super::solve_entering_liveness_worklist;

    #[test]
    fn entering_liveness_worklist_handles_loop_backedges_and_kills() {
        // CFG: 0 -> 1, 1 -> {2, 3}, 2 -> 1 (backedge), 3 -> {}
        // Names: n0=bit0, n1=bit1, n2=bit2, n3=bit3.
        let succ_offsets = [0usize, 1, 3, 4, 4];
        let succ_targets = [1usize, 2, 3, 1];
        let use_bits = [0u64, 0b0010, 0b1000, 0b0001];
        let def_bits = [0b0010u64, 0b1100, 0, 0];
        let entering = solve_entering_liveness_worklist(
            4,
            1,
            &succ_offsets,
            &succ_targets,
            &use_bits,
            &def_bits,
        );
        assert_eq!(entering, vec![0b0001, 0b0011, 0b1011, 0b0001]);
    }

    #[test]
    fn live_name_set_handles_dense_word_boundaries_and_sparse_deletions() {
        use super::{LiveNameSet, Name, PlaceId, ValueId};

        let val = |raw| Name::Value(ValueId::new(raw).expect("nonzero"));
        let root = |raw| Name::Root(PlaceId::new(raw).expect("nonzero"));
        let mut set = LiveNameSet::default();
        for item in [
            root(200_000),
            val(129),
            val(1),
            root(64),
            val(100_000),
            val(64),
            val(100_001),
            root(1),
            val(65),
            root(100_000),
        ] {
            set.insert(item);
        }
        // Duplicate insert + remove dense & sparse entries + re-insert dense entry.
        set.insert(val(64));
        set.remove(val(64));
        set.remove(val(100_000));
        set.remove(root(100_000));
        set.remove(val(999_999));
        set.insert(val(65));

        let mut drained = Vec::new();
        set.drain_sorted_into(&mut drained);
        assert_eq!(
            drained,
            vec![
                val(1),
                val(65),
                val(129),
                val(100_001),
                root(1),
                root(64),
                root(200_000),
            ]
        );
        // Set must be completely empty after drain for block-scratch reuse.
        drained.clear();
        set.drain_sorted_into(&mut drained);
        assert!(drained.is_empty());
    }
}
