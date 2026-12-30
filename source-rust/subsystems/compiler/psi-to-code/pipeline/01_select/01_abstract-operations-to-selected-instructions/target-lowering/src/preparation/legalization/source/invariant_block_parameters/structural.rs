// Loop- and state-invariant structural block-parameter root discovery and lattice elimination.

use super::structural_audit_rewrite::{
    audit_call_places, audit_foreign_call_places, audit_instruction_places, audit_kind_places,
    audit_terminator_places, rewrite_call_places, rewrite_instruction_places, rewrite_kind_places,
    rewrite_terminator_places,
};
use super::{CfgDominance, Lattice, solve_flat_lattice_worklist};
use crate::target_lowering::dense_id_map::{DenseIdMap, DenseIdSet};
use abstract_operations::{StructuralCopyPath, StructuralScalarStoreDestination};
use calling_conventions::ValuePlacement;
use legalized_operations::{
    LegalizedScalarFunction, LegalizedScalarInstructionKind as Kind,
    LegalizedScalarTerminator as Terminator, LegalizedStructuralBinding,
    LegalizedStructuralCaseSource, LegalizedStructuralContract,
};
use semantic_vocabulary::{BlockId, OperationId, PlaceId, StructuralPlaceKind, StructuralTypeId};
use target_vocabulary::TargetStructuralArgumentSource;
use terminal_psi::{
    StructuralAccess, StructuralMultiplicity, StructuralOperationResult,
    StructuralParameterDeclaration,
};

#[derive(Clone)]
pub(super) enum StructuralRoot {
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

    pub(super) fn effective_def_block(&self, entry_index: usize) -> usize {
        match self {
            Self::EntryParameter { .. } => entry_index,
            Self::BlockParameter { .. }
            | Self::OwnedHome { .. }
            | Self::EstablishedByteView { .. } => self.def_block_idx(),
        }
    }

    pub(super) fn place(&self) -> PlaceId {
        match self {
            Self::EntryParameter { declaration, .. } | Self::BlockParameter { declaration, .. } => {
                declaration.place
            }
            Self::OwnedHome { result, .. } => result.place,
            Self::EstablishedByteView { place, .. } => *place,
        }
    }

    pub(super) fn is_owned_home(&self) -> bool {
        matches!(self, Self::OwnedHome { .. })
    }

    fn compatible_with(&self, parameter: &StructuralParameterDeclaration) -> bool {
        match self {
            Self::EntryParameter { declaration, .. } | Self::BlockParameter { declaration, .. } => {
                same_borrowed_contract(declaration, parameter)
            }
            Self::OwnedHome { result, .. } => {
                result.structural_type == parameter.structural_type
                    && matches!(
                        parameter.access,
                        StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
                    )
                    && parameter.multiplicity == StructuralMultiplicity::Unrestricted
                    && parameter.qualifications.is_empty()
                    && parameter.projected_qualifications.is_empty()
                    && parameter.additional_input_qualifications.is_empty()
            }
            Self::EstablishedByteView {
                structural_type, ..
            } => {
                *structural_type == parameter.structural_type
                    && parameter.access == StructuralAccess::SharedBorrow
                    && parameter.multiplicity == StructuralMultiplicity::Unrestricted
                    && parameter.qualifications.is_empty()
                    && parameter.projected_qualifications.is_empty()
                    && parameter.additional_input_qualifications.is_empty()
            }
        }
    }

    pub(super) fn call_source(&self) -> TargetStructuralArgumentSource {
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

    pub(super) fn store_destination(&self) -> Option<StructuralScalarStoreDestination> {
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

    pub(super) fn case_source(&self) -> Option<LegalizedStructuralCaseSource> {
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
    parameter: &StructuralParameterDeclaration,
    contract: &LegalizedStructuralContract,
    declarations: Option<legalized_operations::native_geometry::NativeDeclarations<'_>>,
) -> bool {
    if parameter.multiplicity != StructuralMultiplicity::Unrestricted {
        return false;
    }
    if parameter.access != StructuralAccess::Owned {
        return true;
    }
    // Borrowed byte/element view descriptors (`@[u8]`, `@mutable [T]`) carry
    // `access == Owned` on the 16-byte descriptor value while their referent
    // is borrowed; the descriptor header (pointer, length) is immutable.
    match declarations {
        Some(declarations) => {
            terminal_semantics::descriptor_parameter_access(parameter, declarations)
        }
        None => terminal_semantics::descriptor_parameter_access(
            parameter,
            contract.structural_types.iter(),
        ),
    }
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
    declarations: Option<legalized_operations::native_geometry::NativeDeclarations<'_>>,
) -> DenseIdMap<PlaceId, StructuralRoot> {
    let mut roots = DenseIdMap::new();
    for parameter in contract.parameters.iter() {
        if is_immutable_borrowed_or_view_parameter(&parameter.semantic, contract, declarations) {
            roots.insert(
                parameter.semantic.place,
                StructuralRoot::EntryParameter {
                    declaration: parameter.semantic.clone(),
                    placement: parameter.target.placement.clone(),
                },
            );
        }
    }

    // Dominating owned local homes established once in an entry block with no
    // backedges (e.g., `let tbl: [u8; 128] = "..."` or `mutable st: S = ...`).
    if !dominance.entry_has_predecessors {
        let entry_block = &function.blocks[dominance.entry_idx];
        for instruction in &entry_block.instructions {
            match &instruction.kind {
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
                                operation: instruction.operation,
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
                            operation: instruction.operation,
                            place: destination.id,
                            structural_type: structural_type.id,
                        },
                    );
                }
                Kind::InstallStaticInterrupt { .. }
                | Kind::StaticInterrupt { .. }
                | Kind::AccessLifecycle { .. }
                | Kind::EstablishActivationClaim { .. }
                | Kind::ReleaseActivationClaim { .. }
                | Kind::SplitActivationClaim { .. }
                | Kind::MergeActivationClaim { .. }
                | Kind::CoreResidentStore { .. }
                | Kind::CoreResidentLoad { .. }
                | Kind::CoreResidentProject { .. }
                | Kind::EstablishNativeCodeLayout { .. }
                | Kind::ProgramImageAddress { .. }
                | Kind::MachineAddress { .. }
                | Kind::ObserveStorageLocation { .. }
                | Kind::ActivateTaskRegister { .. }
                | Kind::ReloadSegmentDescriptors { .. }
                | Kind::ReadSegmentSelector { .. }
                | Kind::ReadTaskRegister { .. }
                | Kind::GlobalDescriptorTable { .. }
                | Kind::FxState { .. }
                | Kind::RegisterAccess { .. }
                | Kind::PortWrite { .. }
                | Kind::AccessorScalarAccess { .. }
                | Kind::AtomicFence { .. }
                | Kind::SelectMachine { .. }
                | Kind::FloatResultPolicy { .. }
                | Kind::AtomicAccess { .. }
                | Kind::IeeeFloatCompare { .. }
                | Kind::IeeeFloatClassify { .. }
                | Kind::NearestIeeeFloatArithmetic { .. }
                | Kind::EstablishByteSequenceConcatenation { .. }
                | Kind::PackedIntegerUnary { .. }
                | Kind::PackedIntegerBinary { .. }
                | Kind::PackedFloatUnary { .. }
                | Kind::PackedFloatBinary { .. }
                | Kind::PackedIntegerTernary { .. }
                | Kind::PackedFloatTernary { .. }
                | Kind::EstablishAccessReference { .. }
                | Kind::ElementViewFixedArray { .. }
                | Kind::BorrowAt { .. }
                | Kind::UpgradeMutability { .. }
                | Kind::EstablishReference { .. }
                | Kind::ReleaseReference { .. }
                | Kind::EstablishPrimitiveLocal { .. }
                | Kind::PrimitiveLocalStore { .. }
                | Kind::PrimitiveScalarRead { .. }
                | Kind::StructuralScalarFieldRead { .. }
                | Kind::StructuralByteSequenceFieldRead { .. }
                | Kind::StructuralByteSequenceFieldLength { .. }
                | Kind::ByteSequenceStore { .. }
                | Kind::StructuralByteSequenceFieldStore { .. }
                | Kind::StructuralByteViewFieldStore { .. }
                | Kind::StructuralByteSequenceFieldByteStore { .. }
                | Kind::StructuralCaseMembership { .. }
                | Kind::StructuralLeafCopy { .. }
                | Kind::StoreStructuralField { .. }
                | Kind::DecomposeStructuralValue { .. }
                | Kind::EstablishTrivialAffineLocal { .. }
                | Kind::WriteOnlyPrimitiveStore { .. }
                | Kind::HostedWriteByteI32 { .. }
                | Kind::AlphaConsoleReadByte { .. }
                | Kind::AlphaConsoleWriteByte { .. }
                | Kind::StructuralScalarFieldStore { .. }
                | Kind::EstablishByteSequenceLiteral { .. }
                | Kind::ByteSequenceSubslice { .. }
                | Kind::ByteSequenceWrite { .. }
                | Kind::ByteSequenceRead { .. }
                | Kind::ByteSequenceLength { .. }
                | Kind::ByteSequencePredicate { .. }
                | Kind::ByteSequenceEqual { .. }
                | Kind::EstablishElementView { .. }
                | Kind::ElementViewWrite { .. }
                | Kind::ElementViewSubslice { .. }
                | Kind::ElementViewRead { .. }
                | Kind::ElementViewLength { .. }
                | Kind::Constant(_)
                | Kind::BooleanNot { .. }
                | Kind::IntegerWiden { .. }
                | Kind::ScalarRepresentationView { .. }
                | Kind::IntegerExactCast { .. }
                | Kind::Call(_)
                | Kind::BoundarySettlement(_)
                | Kind::NormalizedForeignCall(_)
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
    }

    for (block_idx, block) in function.blocks.iter().enumerate() {
        if block_idx == dominance.entry_idx || !dominance.reachable[block_idx] {
            continue;
        }
        for parameter in block.structural_parameters.iter() {
            if is_immutable_borrowed_or_view_parameter(parameter, contract, declarations) {
                roots.insert(
                    parameter.place,
                    StructuralRoot::BlockParameter {
                        block_idx,
                        block: block.id,
                        declaration: parameter.clone(),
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
    declarations: Option<legalized_operations::native_geometry::NativeDeclarations<'_>>,
) -> DenseIdMap<PlaceId, (usize, PlaceId, StructuralTypeId)> {
    let mut copies = DenseIdMap::new();
    for (block_index, block) in function.blocks.iter().enumerate() {
        if !dominance.reachable[block_index] {
            continue;
        }
        for instruction in &block.instructions {
            if instruction.result.is_some() {
                continue;
            }
            let Kind::StructuralLeafCopy {
                result,
                source,
                path,
                byte_offset,
                indices,
                ..
            } = &instruction.kind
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
            let is_shared_view = match declarations {
                Some(declarations) => {
                    terminal_semantics::descriptor_results::descriptor_value_access_in(
                        declarations,
                        result.structural_type,
                        result.multiplicity,
                    )
                }
                None => terminal_semantics::descriptor_results::descriptor_value_access(
                    contract.structural_types.iter(),
                    result.structural_type,
                    result.multiplicity,
                ),
            } == Some(StructuralAccess::SharedBorrow);
            if is_shared_view {
                copies.insert(result.place, (block_index, *source, result.structural_type));
            }
        }
    }
    copies
}

fn unwrap_same_block_view_copy(
    mut place: PlaceId,
    pred_index: usize,
    expected_type: StructuralTypeId,
    copies: &DenseIdMap<PlaceId, (usize, PlaceId, StructuralTypeId)>,
) -> PlaceId {
    let mut steps = 0usize;
    while let Some(&(def_block_idx, source, ty)) = copies.get(&place) {
        if def_block_idx != pred_index || ty != expected_type || steps > copies.len() {
            break;
        }
        place = source;
        steps += 1;
    }
    place
}

pub(super) fn eliminate_structural(
    function: &mut LegalizedScalarFunction,
    dominance: &CfgDominance,
    declarations: Option<legalized_operations::native_geometry::NativeDeclarations<'_>>,
) {
    let Some(contract) = function.structural.as_ref() else {
        return;
    };

    // Collect non-entry reachable borrowed/view structural block parameters.
    let mut candidates: DenseIdMap<PlaceId, (usize, BlockId, StructuralParameterDeclaration)> =
        DenseIdMap::new();
    for (block_index, block) in function.blocks.iter().enumerate() {
        if block_index == dominance.entry_idx || !dominance.reachable[block_index] {
            continue;
        }
        for parameter in block.structural_parameters.iter() {
            if is_immutable_borrowed_or_view_parameter(parameter, contract, declarations) {
                candidates.insert(parameter.place, (block_index, block.id, parameter.clone()));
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
        collect_transparent_shared_view_copies(function, contract, dominance, declarations);

    // Collect every reachable incoming binding for each candidate.
    let mut incoming: DenseIdMap<PlaceId, Option<Vec<PlaceId>>> = candidates
        .keys()
        .map(|place| (place, Some(Vec::new())))
        .collect();

    for (pred_index, block) in function.blocks.iter().enumerate() {
        if !dominance.reachable[pred_index] {
            continue;
        }
        let mut visit_edge = |target: BlockId, bindings: &[LegalizedStructuralBinding]| {
            let Some(target_idx) = function.block_index(target) else {
                return;
            };
            if target_idx == dominance.entry_idx || !dominance.reachable[target_idx] {
                return;
            }
            for parameter in function.blocks[target_idx].structural_parameters.iter() {
                let Some(entry) = incoming.get_mut(&parameter.place) else {
                    continue;
                };
                let Some(list) = entry.as_mut() else {
                    continue;
                };
                let mut found: Option<PlaceId> = None;
                let mut valid = true;
                for binding in bindings {
                    if binding.semantic.parameter != parameter.place {
                        continue;
                    }
                    if found.is_some()
                        || !binding.indices.is_empty()
                        || !binding.semantic.argument.path.is_empty()
                        || binding.semantic.argument.access != parameter.access
                    {
                        valid = false;
                        break;
                    }
                    let source = if transparent_view_copies.is_empty() {
                        binding.semantic.argument.place
                    } else {
                        unwrap_same_block_view_copy(
                            binding.semantic.argument.place,
                            pred_index,
                            parameter.structural_type,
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
                for case in cases.iter() {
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
        let Some(&(block_index, _, ref decl)) = candidates.get(&place) else {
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
                } else if dominance.strictly_dominates(src_block_idx, block_index)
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

    let roots = collect_structural_roots(function, contract, dominance, declarations);
    let mut resolved: DenseIdMap<PlaceId, StructuralRoot> = DenseIdMap::new();
    for (place, &(block_index, _, ref decl)) in &candidates {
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
        if !dominance.strictly_dominates(def_block, block_index) {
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
    for (use_block_index, block) in function.blocks.iter().enumerate() {
        for instr in &block.instructions {
            audit_instruction_places(
                instr,
                use_block_index,
                dominance,
                &candidates,
                &resolved,
                &mut rejected,
            );
        }
        audit_terminator_places(
            &block.terminator,
            use_block_index,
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
    for (block_index, block) in function.blocks.iter_mut().enumerate() {
        if block_index == dominance.entry_idx || block.structural_parameters.is_empty() {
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
        for parameter in block.structural_parameters.iter() {
            if resolved.contains_key(&parameter.place) {
                continue;
            }
            let new_pos = kept.len() as u32;
            let mut updated = parameter.clone();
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
        let needs_update = contract.structural_places.iter().any(|place_decl| {
            matches!(place_decl.kind, StructuralPlaceKind::BlockParameter { .. })
                && (resolved.contains_key(&place_decl.id)
                    || renumbered_positions.contains_key(&place_decl.id))
        });
        if needs_update {
            let mut updated_places = Vec::with_capacity(contract.structural_places.len());
            for place_decl in contract.structural_places.iter() {
                if matches!(place_decl.kind, StructuralPlaceKind::BlockParameter { .. })
                    && resolved.contains_key(&place_decl.id)
                {
                    continue;
                }
                let mut next = *place_decl;
                if let StructuralPlaceKind::BlockParameter { position, .. } = &mut next.kind
                    && let Some(&new_pos) = renumbered_positions.get(&next.id)
                {
                    *position = new_pos;
                }
                updated_places.push(next);
            }
            contract.structural_places = updated_places.into();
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

fn record_entry_structural_root(
    roots: &mut DenseIdMap<PlaceId, StructuralRoot>,
    entry_idx: usize,
    operation: OperationId,
    kind: &Kind,
) {
    match kind {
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
                        block_idx: entry_idx,
                        operation,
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
                    block_idx: entry_idx,
                    operation,
                    place: destination.id,
                    structural_type: structural_type.id,
                },
            );
        }
        Kind::InstallStaticInterrupt { .. }
        | Kind::StaticInterrupt { .. }
        | Kind::AccessLifecycle { .. }
        | Kind::EstablishActivationClaim { .. }
        | Kind::ReleaseActivationClaim { .. }
        | Kind::SplitActivationClaim { .. }
        | Kind::MergeActivationClaim { .. }
        | Kind::CoreResidentStore { .. }
        | Kind::CoreResidentLoad { .. }
        | Kind::CoreResidentProject { .. }
        | Kind::EstablishNativeCodeLayout { .. }
        | Kind::ProgramImageAddress { .. }
        | Kind::MachineAddress { .. }
        | Kind::ObserveStorageLocation { .. }
        | Kind::ActivateTaskRegister { .. }
        | Kind::ReloadSegmentDescriptors { .. }
        | Kind::ReadSegmentSelector { .. }
        | Kind::ReadTaskRegister { .. }
        | Kind::GlobalDescriptorTable { .. }
        | Kind::FxState { .. }
        | Kind::RegisterAccess { .. }
        | Kind::PortWrite { .. }
        | Kind::AccessorScalarAccess { .. }
        | Kind::AtomicFence { .. }
        | Kind::SelectMachine { .. }
        | Kind::FloatResultPolicy { .. }
        | Kind::AtomicAccess { .. }
        | Kind::IeeeFloatCompare { .. }
        | Kind::IeeeFloatClassify { .. }
        | Kind::NearestIeeeFloatArithmetic { .. }
        | Kind::EstablishByteSequenceConcatenation { .. }
        | Kind::PackedIntegerUnary { .. }
        | Kind::PackedIntegerBinary { .. }
        | Kind::PackedFloatUnary { .. }
        | Kind::PackedFloatBinary { .. }
        | Kind::PackedIntegerTernary { .. }
        | Kind::PackedFloatTernary { .. }
        | Kind::EstablishAccessReference { .. }
        | Kind::ElementViewFixedArray { .. }
        | Kind::BorrowAt { .. }
        | Kind::UpgradeMutability { .. }
        | Kind::EstablishReference { .. }
        | Kind::ReleaseReference { .. }
        | Kind::EstablishPrimitiveLocal { .. }
        | Kind::PrimitiveLocalStore { .. }
        | Kind::PrimitiveScalarRead { .. }
        | Kind::StructuralScalarFieldRead { .. }
        | Kind::StructuralByteSequenceFieldRead { .. }
        | Kind::StructuralByteSequenceFieldLength { .. }
        | Kind::ByteSequenceStore { .. }
        | Kind::StructuralByteSequenceFieldStore { .. }
        | Kind::StructuralByteViewFieldStore { .. }
        | Kind::StructuralByteSequenceFieldByteStore { .. }
        | Kind::StructuralCaseMembership { .. }
        | Kind::StructuralLeafCopy { .. }
        | Kind::StoreStructuralField { .. }
        | Kind::DecomposeStructuralValue { .. }
        | Kind::EstablishTrivialAffineLocal { .. }
        | Kind::WriteOnlyPrimitiveStore { .. }
        | Kind::HostedWriteByteI32 { .. }
        | Kind::AlphaConsoleReadByte { .. }
        | Kind::AlphaConsoleWriteByte { .. }
        | Kind::StructuralScalarFieldStore { .. }
        | Kind::EstablishByteSequenceLiteral { .. }
        | Kind::ByteSequenceSubslice { .. }
        | Kind::ByteSequenceWrite { .. }
        | Kind::ByteSequenceRead { .. }
        | Kind::ByteSequenceLength { .. }
        | Kind::ByteSequencePredicate { .. }
        | Kind::ByteSequenceEqual { .. }
        | Kind::EstablishElementView { .. }
        | Kind::ElementViewWrite { .. }
        | Kind::ElementViewSubslice { .. }
        | Kind::ElementViewRead { .. }
        | Kind::ElementViewLength { .. }
        | Kind::Constant(_)
        | Kind::BooleanNot { .. }
        | Kind::IntegerWiden { .. }
        | Kind::ScalarRepresentationView { .. }
        | Kind::IntegerExactCast { .. }
        | Kind::Call(_)
        | Kind::BoundarySettlement(_)
        | Kind::NormalizedForeignCall(_)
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

fn collect_structural_roots_on_slab(
    slab: &legalized_operations::LegalizedSlab,
    function: &LegalizedScalarFunction,
    contract: &LegalizedStructuralContract,
    dominance: &CfgDominance,
    declarations: Option<legalized_operations::native_geometry::NativeDeclarations<'_>>,
) -> DenseIdMap<PlaceId, StructuralRoot> {
    let mut roots = DenseIdMap::new();
    for parameter in contract.parameters.iter() {
        if is_immutable_borrowed_or_view_parameter(&parameter.semantic, contract, declarations) {
            roots.insert(
                parameter.semantic.place,
                StructuralRoot::EntryParameter {
                    declaration: parameter.semantic.clone(),
                    placement: parameter.target.placement.clone(),
                },
            );
        }
    }
    if !dominance.entry_has_predecessors {
        for op_index in slab.block_op_range(dominance.entry_idx) {
            let row = &slab.ops[op_index];
            if let Some(kind) = slab.structural(row) {
                record_entry_structural_root(
                    &mut roots,
                    dominance.entry_idx,
                    slab.op_meta(row).operation,
                    kind,
                );
            }
        }
    }
    for (block_idx, block) in function.blocks.iter().enumerate() {
        if block_idx == dominance.entry_idx || !dominance.reachable[block_idx] {
            continue;
        }
        for parameter in block.structural_parameters.iter() {
            if is_immutable_borrowed_or_view_parameter(parameter, contract, declarations) {
                roots.insert(
                    parameter.place,
                    StructuralRoot::BlockParameter {
                        block_idx,
                        block: block.id,
                        declaration: parameter.clone(),
                    },
                );
            }
        }
    }
    roots
}

fn collect_transparent_shared_view_copies_on_slab(
    slab: &legalized_operations::LegalizedSlab,
    function: &LegalizedScalarFunction,
    contract: &LegalizedStructuralContract,
    dominance: &CfgDominance,
    declarations: Option<legalized_operations::native_geometry::NativeDeclarations<'_>>,
) -> DenseIdMap<PlaceId, (usize, PlaceId, StructuralTypeId)> {
    let mut copies = DenseIdMap::new();
    if slab.cold_structural.is_empty() {
        return copies;
    }
    for (block_index, _) in function.blocks.iter().enumerate() {
        if !dominance.reachable[block_index] {
            continue;
        }
        for op_index in slab.block_op_range(block_index) {
            let row = &slab.ops[op_index];
            if slab.op_meta(row).definition_site.is_some() {
                continue;
            }
            let Some(Kind::StructuralLeafCopy {
                result,
                source,
                path,
                byte_offset,
                indices,
                ..
            }) = slab.structural(row)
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
            let is_shared_view = match declarations {
                Some(declarations) => {
                    terminal_semantics::descriptor_results::descriptor_value_access_in(
                        declarations,
                        result.structural_type,
                        result.multiplicity,
                    )
                }
                None => terminal_semantics::descriptor_results::descriptor_value_access(
                    contract.structural_types.iter(),
                    result.structural_type,
                    result.multiplicity,
                ),
            } == Some(StructuralAccess::SharedBorrow);
            if is_shared_view {
                copies.insert(result.place, (block_index, *source, result.structural_type));
            }
        }
    }
    copies
}

pub(super) fn eliminate_structural_on_slab(
    slab: &mut legalized_operations::LegalizedSlab,
    function: &mut LegalizedScalarFunction,
    dominance: &CfgDominance,
    declarations: Option<legalized_operations::native_geometry::NativeDeclarations<'_>>,
) {
    let Some(contract) = function.structural.as_ref() else {
        return;
    };

    let mut candidates: DenseIdMap<PlaceId, (usize, BlockId, StructuralParameterDeclaration)> =
        DenseIdMap::new();
    for (block_index, block) in function.blocks.iter().enumerate() {
        if block_index == dominance.entry_idx || !dominance.reachable[block_index] {
            continue;
        }
        for parameter in block.structural_parameters.iter() {
            if is_immutable_borrowed_or_view_parameter(parameter, contract, declarations) {
                candidates.insert(parameter.place, (block_index, block.id, parameter.clone()));
            }
        }
    }
    if candidates.is_empty() {
        return;
    }

    let transparent_view_copies = collect_transparent_shared_view_copies_on_slab(
        slab,
        function,
        contract,
        dominance,
        declarations,
    );

    let mut incoming: DenseIdMap<PlaceId, Option<Vec<PlaceId>>> = candidates
        .keys()
        .map(|place| (place, Some(Vec::new())))
        .collect();

    for (pred_index, block) in function.blocks.iter().enumerate() {
        if !dominance.reachable[pred_index] {
            continue;
        }
        let mut visit_edge = |target: BlockId, bindings: &[LegalizedStructuralBinding]| {
            let Some(target_idx) = function.block_index(target) else {
                return;
            };
            if target_idx == dominance.entry_idx || !dominance.reachable[target_idx] {
                return;
            }
            for parameter in function.blocks[target_idx].structural_parameters.iter() {
                let Some(entry) = incoming.get_mut(&parameter.place) else {
                    continue;
                };
                let Some(list) = entry.as_mut() else {
                    continue;
                };
                let mut found: Option<PlaceId> = None;
                let mut valid = true;
                for binding in bindings {
                    if binding.semantic.parameter != parameter.place {
                        continue;
                    }
                    if found.is_some()
                        || !binding.indices.is_empty()
                        || !binding.semantic.argument.path.is_empty()
                        || binding.semantic.argument.access != parameter.access
                    {
                        valid = false;
                        break;
                    }
                    let source = if transparent_view_copies.is_empty() {
                        binding.semantic.argument.place
                    } else {
                        unwrap_same_block_view_copy(
                            binding.semantic.argument.place,
                            pred_index,
                            parameter.structural_type,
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
                for case in cases.iter() {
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
        let Some(&(block_index, _, ref decl)) = candidates.get(&place) else {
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
                } else if dominance.strictly_dominates(src_block_idx, block_index)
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

    let roots = collect_structural_roots_on_slab(slab, function, contract, dominance, declarations);
    let mut resolved: DenseIdMap<PlaceId, StructuralRoot> = DenseIdMap::new();
    for (place, &(block_index, _, ref decl)) in &candidates {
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
        if !dominance.strictly_dominates(def_block, block_index) {
            continue;
        }
        resolved.insert(place, root.clone());
    }
    if resolved.is_empty() {
        return;
    }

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

    let mut rejected = DenseIdSet::new();
    let has_cold_place_ops = !slab.cold_calls.is_empty() || !slab.cold_structural.is_empty();
    for (use_block_index, block) in function.blocks.iter().enumerate() {
        if has_cold_place_ops {
            for op_index in slab.block_op_range(use_block_index) {
                let row = &slab.ops[op_index];
                if let Some(call) = slab.call(row) {
                    audit_call_places(
                        call,
                        use_block_index,
                        dominance,
                        &candidates,
                        &resolved,
                        &mut rejected,
                    );
                } else if let Some(kind) = slab.structural(row) {
                    audit_kind_places(
                        kind,
                        use_block_index,
                        dominance,
                        &candidates,
                        &resolved,
                        &mut rejected,
                    );
                }
            }
        }
        audit_terminator_places(
            &block.terminator,
            use_block_index,
            dominance,
            &candidates,
            &resolved,
            &mut rejected,
        );
    }
    for call in &slab.cold_foreign_calls {
        audit_foreign_call_places(call, &resolved, &mut rejected);
    }

    for place in rejected.iter() {
        resolved.remove(&place);
    }
    if resolved.is_empty() {
        return;
    }

    let mut renumbered_positions: DenseIdMap<PlaceId, u32> = DenseIdMap::new();
    for (block_index, block) in function.blocks.iter_mut().enumerate() {
        if block_index == dominance.entry_idx || block.structural_parameters.is_empty() {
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
        for parameter in block.structural_parameters.iter() {
            if resolved.contains_key(&parameter.place) {
                continue;
            }
            let new_pos = kept.len() as u32;
            let mut updated = parameter.clone();
            if updated.position != new_pos {
                updated.position = new_pos;
                renumbered_positions.insert(updated.place, new_pos);
            }
            kept.push(updated);
        }
        block.structural_parameters = kept.into();
    }

    if let Some(contract) = function.structural.as_mut() {
        let needs_update = contract.structural_places.iter().any(|place_decl| {
            matches!(place_decl.kind, StructuralPlaceKind::BlockParameter { .. })
                && (resolved.contains_key(&place_decl.id)
                    || renumbered_positions.contains_key(&place_decl.id))
        });
        if needs_update {
            let mut updated_places = Vec::with_capacity(contract.structural_places.len());
            for place_decl in contract.structural_places.iter() {
                if matches!(place_decl.kind, StructuralPlaceKind::BlockParameter { .. })
                    && resolved.contains_key(&place_decl.id)
                {
                    continue;
                }
                let mut next = *place_decl;
                if let StructuralPlaceKind::BlockParameter { position, .. } = &mut next.kind
                    && let Some(&new_pos) = renumbered_positions.get(&next.id)
                {
                    *position = new_pos;
                }
                updated_places.push(next);
            }
            contract.structural_places = updated_places.into();
        }
    }

    for call in &mut slab.cold_calls {
        rewrite_call_places(std::sync::Arc::make_mut(call), &resolved);
    }
    for kind in &mut slab.cold_structural {
        rewrite_kind_places(kind, &resolved, &renumbered_positions);
    }
    for block in &mut function.blocks {
        rewrite_terminator_places(&mut block.terminator, &resolved, &renumbered_positions);
    }
}
