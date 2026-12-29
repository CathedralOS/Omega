// Publishes logical linear claim names, call/cleanup transfers, and boundary
// completion compositions after storage lowering; Stage 06 reconstructs and
// checks them independently.

use crate::{MachineNames, MachineSources};
use semantic_vocabulary::{ClaimId, MachineId, StructuralTypeId};
use terminal_check_tables::{Checked, Construct, Refusal, RefusalReason};
use terminal_psi::{
    EntryClaim, MachineContract, OperationKind, StructuralAccess, StructuralDomainDeclaration,
    StructuralFieldType, StructuralTypeDeclaration, StructuralTypeShape,
    TerminalAffineCleanupAction, TerminalMachine, TerminalModule, Terminator,
};
use terminal_semantics::plain_affine::{ClaimsPlan, Error as ClaimError};

// In publication order, one-based machine IDs usually name their slots
// directly. Only sparse or reordered modules need an owned lookup table.
enum MachineOrdinals {
    Dense(usize), // Machine IDs are 1..=len in publication order, so slot = id - 1.
    Sparse(arena::FlatFnvMap<u64, usize>), // O(1) lookup by MachineId when IDs are sparse or reordered.
}

impl MachineOrdinals {
    fn new(module: &TerminalModule) -> Option<Self> {
        if module
            .machines
            .iter()
            .enumerate()
            .all(|(ordinal, machine)| machine.id.get() == ordinal as u64 + 1)
        {
            return Some(Self::Dense(module.machines.len()));
        }
        let mut map = arena::FlatFnvMap::with_capacity(module.machines.len());
        for (ordinal, machine) in module.machines.iter().enumerate() {
            if map.insert(machine.id.get(), ordinal).is_some() {
                return None;
            }
        }
        Some(Self::Sparse(map))
    }

    fn get(&self, machine: MachineId) -> Option<usize> {
        match self {
            Self::Dense(count) => usize::try_from(machine.get() - 1)
                .ok()
                .filter(|ordinal| ordinal < count),
            Self::Sparse(map) => map.get(machine.get()).copied(),
        }
    }
}

pub(crate) struct ClaimOrigins<'a> {
    pub(crate) sources: &'a terminal_check_tables::CheckingRows<MachineId, MachineSources>,
    pub(crate) names: &'a terminal_check_tables::CheckingRows<MachineId, MachineNames>,
}

pub(crate) fn preparation_error(
    machine: MachineId,
    error: terminal_semantics::plain_affine::Error,
    origins: Option<&ClaimOrigins<'_>>,
) -> Refusal {
    let refusal = crate::lower::machine_order::WalkRefusal::new(&error);
    Refusal {
        reason: refusal.reason,
        site: terminal_check_tables::RefusalSite::Machine(machine, refusal.concerns),
        source_span: origins.and_then(|origins| {
            refusal
                .origin(origins.sources.get(machine))
                .and_then(|origin| origin.span())
                .or_else(|| origins.names.get(machine)?.declared)
        }),
        detail: format!("preparing logical claim transport: {}", refusal.detail).into_boxed_str(),
        obligation: None,
    }
}

/// Compute, for each densely-indexed structural type, whether it or any
/// reachable child/referent/element type can carry a linear claim or is an
/// unmonomorphized type parameter. Returns `None` when structural types are
/// not densely indexed so callers fall back conservatively.
fn type_needs_claims(types: &[terminal_psi::StructuralTypeDeclaration]) -> Option<Vec<bool>> {
    if types
        .iter()
        .enumerate()
        .any(|(slot, decl)| decl.id.get() as usize != slot + 1)
    {
        return None;
    }
    let mut needs: Vec<bool> = types
        .iter()
        .map(|decl| {
            decl.owns_linear_claim || matches!(decl.shape, StructuralTypeShape::TypeParameter)
        })
        .collect();
    if !needs.iter().any(|&flag| flag) {
        return Some(needs);
    }
    let type_count = types.len();
    let mut reverse_edges: Vec<(u32, u32)> = Vec::new();
    for (parent_slot, decl) in types.iter().enumerate() {
        if needs[parent_slot] {
            continue;
        }
        let mut hit_missing_child = false;
        let edge_start = reverse_edges.len();
        for (_, field) in decl.shape.fields_with_case() {
            if !field.relevance.is_erased()
                && let StructuralFieldType::Structural(child) = field.field_type
            {
                let child_slot = (child.get() as usize).wrapping_sub(1);
                if child_slot < type_count {
                    reverse_edges.push((child_slot as u32, parent_slot as u32));
                } else {
                    hit_missing_child = true;
                    break;
                }
            }
        }
        if !hit_missing_child {
            let direct_child = match decl.shape {
                StructuralTypeShape::FixedArray { element, .. }
                | StructuralTypeShape::ElementView { element, .. } => Some(element),
                StructuralTypeShape::Reference { referent, .. } => Some(referent),
                _ => None,
            };
            if let Some(child) = direct_child {
                let child_slot = (child.get() as usize).wrapping_sub(1);
                if child_slot < type_count {
                    reverse_edges.push((child_slot as u32, parent_slot as u32));
                } else {
                    hit_missing_child = true;
                }
            }
        }
        if hit_missing_child {
            reverse_edges.truncate(edge_start);
            needs[parent_slot] = true;
        }
    }
    terminal_semantics::dependents::mark_dependents(&reverse_edges, &mut needs).ok()?;
    Some(needs)
}

fn type_flag(flags: &[bool], type_id: StructuralTypeId) -> bool {
    // Conservatively assume claims may be produced when the type index is absent.
    flags.get((type_id.get() as usize).wrapping_sub(1)).copied() != Some(false)
}

/// Conservative static check for whether `machine` can produce any non-empty
/// `ClaimsPlan` row or trigger any claim-specific refusal after `storage_plan`
/// has already succeeded on `module`.
fn machine_needs_claim_walk(
    machine: &TerminalMachine,
    type_flags: &[bool],
    stable_accessor_boundaries: &[semantic_vocabulary::BoundaryMachineId],
    ordinals: &MachineOrdinals,
    callee_has_claims: &[bool],
) -> bool {
    if !machine.contract.entry_claims.is_empty()
        || !machine.block_entry_claims.is_empty()
        || !machine.content_entry_claims.is_empty()
        || !machine.loan_completions.is_empty()
    {
        return true;
    }
    if machine
        .contract
        .structural_parameters
        .iter()
        .any(|param| type_flag(type_flags, param.structural_type))
    {
        return true;
    }
    if let terminal_psi::TerminalMachineResult::Structural(result) = &machine.contract.result
        && type_flag(type_flags, result.structural_type)
    {
        return true;
    }
    for place in &machine.structural_places {
        let Some(ty) = machine.structural_place_type(place.id) else {
            return true;
        };
        if type_flag(type_flags, ty) {
            return true;
        }
    }
    let mut result_ops = Vec::new();
    let mut return_edges = Vec::new();
    for block in &machine.blocks {
        if block
            .structural_parameters
            .iter()
            .any(|param| type_flag(type_flags, param.structural_type))
        {
            return true;
        }
        for operation in &block.operations {
            if let terminal_psi::OperationResult::Structural(result) = &operation.result {
                if !result.claims.is_empty() || type_flag(type_flags, result.structural_type) {
                    return true;
                }
                result_ops.push(operation.id);
            }
            match &operation.kind {
                OperationKind::BoundaryCall {
                    boundary,
                    completion_receipts,
                    ..
                } => {
                    if !completion_receipts.is_empty()
                        || stable_accessor_boundaries.binary_search(boundary).is_ok()
                    {
                        return true;
                    }
                }
                OperationKind::ReleaseActivationClaim { .. }
                | OperationKind::EstablishActivationClaim { .. }
                | OperationKind::SplitActivationClaim { .. }
                | OperationKind::MergeActivationClaim { .. }
                | OperationKind::DecomposeStructuralValue { .. }
                | OperationKind::TransformContent { .. }
                | OperationKind::CallMachine { .. } => {
                    return true;
                }
                OperationKind::CpuSupports { .. }
                | OperationKind::ActivateTaskRegister { .. }
                | OperationKind::PackedIntegerUnary { .. }
                | OperationKind::PackedIntegerBinary { .. }
                | OperationKind::PackedIntegerTernary { .. }
                | OperationKind::PackedFloatUnary { .. }
                | OperationKind::PackedFloatBinary { .. }
                | OperationKind::PackedFloatTernary { .. }
                | OperationKind::ReadTaskRegister { .. }
                | OperationKind::ReloadSegmentDescriptors { .. }
                | OperationKind::ReadSegmentSelector { .. }
                | OperationKind::ReadScalarApplication { .. }
                | OperationKind::EstablishNativeCodeLayout { .. }
                | OperationKind::MachineAddress { .. }
                | OperationKind::BorrowAt { .. }
                | OperationKind::UpgradeMutability { .. }
                | OperationKind::StorageAddress { .. }
                | OperationKind::StorageAlignment { .. }
                | OperationKind::FixedArrayLength { .. }
                | OperationKind::GlobalDescriptorTable { .. }
                | OperationKind::FxState { .. }
                | OperationKind::EstablishAccessReference { .. }
                | OperationKind::EstablishReference { .. }
                | OperationKind::ReleaseReference { .. }
                | OperationKind::EstablishScalarArray { .. }
                | OperationKind::EstablishStructuralArray { .. }
                | OperationKind::EstablishZeroedStructural { .. }
                | OperationKind::EstablishStructuralLocal { .. }
                | OperationKind::EstablishPrimitiveLocal { .. }
                | OperationKind::PrimitiveScalarRead { .. }
                | OperationKind::StructuralByteSequenceFieldLength { .. }
                | OperationKind::StructuralByteSequenceFieldByteStore { .. }
                | OperationKind::WriteOnlyPrimitiveStore { .. }
                | OperationKind::ByteSequenceStore { .. }
                | OperationKind::StructuralByteSequenceFieldStore { .. }
                | OperationKind::StructuralByteViewFieldStore { .. }
                | OperationKind::StructuralByteSequenceFieldRead { .. }
                | OperationKind::StructuralScalarFieldStore { .. }
                | OperationKind::MoveStructuralField { .. }
                | OperationKind::StoreStructuralField { .. }
                | OperationKind::EstablishScalarCase { .. }
                | OperationKind::EstablishStructuralCase { .. }
                | OperationKind::StructuralCaseMembership { .. }
                | OperationKind::MoveStructuralValue { .. }
                | OperationKind::StructuralLeafCopy { .. }
                | OperationKind::StructuralCaseLeafCopy { .. }
                | OperationKind::EstablishByteSequenceConcatenation { .. }
                | OperationKind::EstablishByteSequenceLiteral { .. }
                | OperationKind::ByteSequenceLength { .. }
                | OperationKind::ByteSequenceRead { .. }
                | OperationKind::ByteSequenceWrite { .. }
                | OperationKind::ByteSequenceSubslice { .. }
                | OperationKind::ByteSequencePredicate { .. }
                | OperationKind::ByteSequenceEqual { .. }
                | OperationKind::EstablishElementView { .. }
                | OperationKind::EstablishMutableElementView { .. }
                | OperationKind::ElementViewLength { .. }
                | OperationKind::ElementViewRead { .. }
                | OperationKind::ElementViewSubslice { .. }
                | OperationKind::ElementViewFixedArray { .. }
                | OperationKind::ElementViewWrite { .. }
                | OperationKind::EstablishTrivialAffineLocal { .. }
                | OperationKind::EstablishRecord { .. }
                | OperationKind::SelectMachine { .. }
                | OperationKind::Call { .. }
                | OperationKind::CallUnit { .. }
                | OperationKind::CallStructuralScalar { .. }
                | OperationKind::CallStructural { .. }
                | OperationKind::CallStructuralWithScalarArguments { .. }
                | OperationKind::PortWrite { .. }
                | OperationKind::RegisterAccess { .. }
                | OperationKind::IntegerConstant { .. }
                | OperationKind::BooleanConstant { .. }
                | OperationKind::IeeeFloatConstant { .. }
                | OperationKind::FloatResultPolicy { .. }
                | OperationKind::IeeeFloatCompare { .. }
                | OperationKind::ScalarRepresentationView { .. }
                | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                | OperationKind::BooleanStructuralField { .. }
                | OperationKind::ScalarStructuralField { .. }
                | OperationKind::BooleanNot { .. }
                | OperationKind::BooleanEqual { .. }
                | OperationKind::IntegerEqual { .. }
                | OperationKind::IntegerLessThan { .. }
                | OperationKind::IntegerLessOrEqual { .. }
                | OperationKind::IntegerBitwiseNot { .. }
                | OperationKind::IntegerBitOp { .. }
                | OperationKind::IntegerWiden { .. }
                | OperationKind::IntegerExactCast { .. }
                | OperationKind::IntegerBitwiseAnd { .. }
                | OperationKind::IntegerBitwiseOr { .. }
                | OperationKind::IntegerBitwiseXor { .. }
                | OperationKind::WrappingIntegerShiftLeft { .. }
                | OperationKind::WrappingIntegerShiftRight { .. }
                | OperationKind::ExactIntegerShiftLeft { .. }
                | OperationKind::ExactIntegerShiftRight { .. }
                | OperationKind::ExactIntegerAdd { .. }
                | OperationKind::ExactIntegerSubtract { .. }
                | OperationKind::ExactIntegerMultiply { .. }
                | OperationKind::ExactIntegerDivide { .. }
                | OperationKind::ExactIntegerRemainder { .. }
                | OperationKind::WrappingIntegerDivide { .. }
                | OperationKind::WrappingIntegerRemainder { .. }
                | OperationKind::SaturatingIntegerDivide { .. }
                | OperationKind::SaturatingIntegerRemainder { .. }
                | OperationKind::WrappingIntegerAdd { .. }
                | OperationKind::SaturatingIntegerAdd { .. }
                | OperationKind::WrappingIntegerSubtract { .. }
                | OperationKind::SaturatingIntegerSubtract { .. }
                | OperationKind::WrappingIntegerMultiply { .. }
                | OperationKind::SaturatingIntegerMultiply { .. }
                | OperationKind::TrappingInteger { .. }
                | OperationKind::AtomicAccess { .. }
                | OperationKind::AtomicFence { .. } => {}
            }
            if !operation.kind.claim_transfers().is_empty() {
                return true;
            }
            if let Some(callee) = operation.kind.direct_callee() {
                let Some(slot) = ordinals.get(callee) else {
                    return true;
                };
                if callee_has_claims[slot] {
                    return true;
                }
            }
        }
        match &block.terminator {
            Terminator::ReturnStructural {
                edge,
                returned_claims,
                ..
            } => {
                if !returned_claims.is_empty() {
                    return true;
                }
                return_edges.push(*edge);
            }
            Terminator::InvokeNoNormal {
                callee,
                claim_transfers,
                ..
            } => {
                if !claim_transfers.is_empty() {
                    return true;
                }
                let Some(slot) = ordinals.get(*callee) else {
                    return true;
                };
                if callee_has_claims[slot] {
                    return true;
                }
            }
            Terminator::EliminateEmpty { .. }
            | Terminator::ExternalCompletion { .. }
            | Terminator::Jump { .. }
            | Terminator::Conditional { .. }
            | Terminator::StructuralCase { .. }
            | Terminator::Return { .. }
            | Terminator::ReturnUnit { .. }
            | Terminator::Crash { .. }
            | Terminator::PrivilegeExit { .. } => {}
        }
        for (_, actions) in block.terminator.cleanup_rosters() {
            if actions
                .iter()
                .any(|action| matches!(action, TerminalAffineCleanupAction::InvokeOwned(_)))
            {
                return true;
            }
        }
    }
    if result_ops.len() >= 2 {
        result_ops.sort_unstable();
        if result_ops.windows(2).any(|pair| pair[0] == pair[1]) {
            return true;
        }
    }
    if return_edges.len() >= 2 {
        return_edges.sort_unstable();
        if return_edges.windows(2).any(|pair| pair[0] == pair[1]) {
            return true;
        }
    }
    false
}

/// Publish every machine and callable header claim contract before storage
/// planning, then return the conservative per-machine claim-walk roster so
/// `expand_displaced_stores` and `storage_plan` can fuse `claims::Mode::Publish`
/// into their ownership walks against the exact final headers.
pub(crate) fn publish_headers(
    diagnostic: MachineId,
    module: &mut TerminalModule,
    finished_slots: &[bool],
) -> Checked<(Option<Vec<bool>>, Vec<bool>)> {
    let type_flags = type_needs_claims(&module.types.structural_types);
    let mut headers: Vec<(MachineId, &mut MachineContract)> = module
        .execution
        .declaration_contracts
        .iter_mut()
        .map(|contract| (diagnostic, contract))
        .chain(
            module
                .machines
                .iter_mut()
                .enumerate()
                .filter(|(slot, _)| !finished_slots.get(*slot).copied().unwrap_or(false))
                .map(|(_, machine)| (machine.id, &mut machine.contract)),
        )
        .collect();
    publish_header_claims(
        &mut headers,
        &module.types.structural_types,
        &module.types.structural_domains,
        &module.identities,
    )?;
    terminal_semantics::plain_affine::publish_callable_claims(
        &mut module.execution.callables.contracts,
        &module.types.structural_types,
    )
    .map_err(|error| preparation_error(diagnostic, error, None))?;
    let needs_walk =
        compute_needs_walk_with_flags(module, type_flags.as_deref(), finished_slots, &[]);
    Ok((type_flags, needs_walk))
}

/// Prepare the same guarded paths as plain_affine::publish_contract_claims
/// once per owned type. Each contract numbers its claims in parameter order.
/// Keep lookup failures with their type until the first header that needs it.
fn publish_header_claims(
    headers: &mut [(MachineId, &mut MachineContract)],
    types: &[StructuralTypeDeclaration],
    domains: &[StructuralDomainDeclaration],
    identities: &terminal_psi::TerminalIdentityTable,
) -> Checked<()> {
    use terminal_semantics::content_transformations::entry_claims::publish_declared_entry_contents;
    use terminal_semantics::owned_structure::{ClaimTypes, claim_catalogue};
    let Some(&(first, _)) = headers.first() else {
        return Ok(());
    };
    let malformed = |machine, detail| {
        preparation_error(
            machine,
            terminal_semantics::plain_affine::Error::Malformed { detail, site: None },
            None,
        )
    };
    let mut paths: Vec<_> = types.iter().map(|row| (row.id, None)).collect();
    if !paths.is_sorted_by_key(|row| row.0) {
        paths.sort_unstable_by_key(|row| row.0);
    }
    if paths.windows(2).any(|pair| pair[0].0 == pair[1].0) {
        return Err(malformed(
            first,
            "claim catalogue repeats a structural type",
        ));
    }
    let catalogue = ClaimTypes::new(types).map_err(|detail| malformed(first, detail))?;
    for (_, contract) in headers.iter() {
        for formal in &contract.structural_parameters {
            if formal.access == StructuralAccess::Owned
                && let Ok(slot) = paths.binary_search_by_key(&formal.structural_type, |row| row.0)
            {
                let _ = paths[slot].1.get_or_insert_with(|| {
                    claim_catalogue(&catalogue, formal.structural_type, usize::MAX)
                });
            }
        }
    }
    let parallel = worker_budget::current_workers() > 1 && headers.len() > 1;
    let outcomes =
        crate::lower::machine_order::map_ordered(parallel, headers, |(machine, contract)| {
            let mut entries = Vec::new();
            let mut next = 1u64;
            for formal in &contract.structural_parameters {
                if formal.access != StructuralAccess::Owned {
                    continue;
                }
                let slot = paths
                    .binary_search_by_key(&formal.structural_type, |row| row.0)
                    .map_err(|_| {
                        malformed(*machine, "claim catalogue names an absent structural type")
                    })?;
                let owned_paths = paths[slot]
                    .1
                    .as_ref()
                    .ok_or_else(|| malformed(*machine, "owned parameter has no claim catalogue"))?
                    .as_ref()
                    .map_err(|&detail| malformed(*machine, detail))?;
                for path in owned_paths {
                    let claim = ClaimId::new(next)
                        .ok_or_else(|| malformed(*machine, "claim identity overflows"))?;
                    next = next
                        .checked_add(1)
                        .ok_or_else(|| malformed(*machine, "claim identity overflows"))?;
                    entries.push(EntryClaim {
                        claim,
                        input: formal.place,
                        path: (path.clone()).into(),
                    });
                }
            }
            contract.entry_claims = entries;
            publish_declared_entry_contents(types, domains, identities, contract).map_err(
                |detail| Refusal {
                    reason: RefusalReason::ForeignIdentity,
                    site: terminal_check_tables::RefusalSite::Machine(*machine, Construct::Machine),
                    source_span: None,
                    detail: detail.into(),
                    obligation: None,
                },
            )
        });
    outcomes.into_iter().collect()
}

fn compute_needs_walk_with_flags(
    module: &TerminalModule,
    type_flags: Option<&[bool]>,
    finished_slots: &[bool],
    claims_installed: &[bool],
) -> Vec<bool> {
    let machine_ordinals = MachineOrdinals::new(module);
    match (type_flags, &machine_ordinals) {
        (Some(flags), Some(ordinals)) => {
            let mut stable_accessor_boundaries: Vec<semantic_vocabulary::BoundaryMachineId> =
                module
                    .access
                    .access_view_plans
                    .iter()
                    .flat_map(|plan| {
                        plan.fields.iter().flat_map(|field| {
                            field.operations.iter().map(|operation| operation.boundary)
                        })
                    })
                    .collect();
            if stable_accessor_boundaries.len() > 1 {
                stable_accessor_boundaries.sort_unstable();
                stable_accessor_boundaries.dedup();
            }
            let callee_has_claims: Vec<bool> = module
                .machines
                .iter()
                .map(|machine| {
                    !machine.contract.entry_claims.is_empty()
                        || matches!(
                            &machine.contract.result,
                            terminal_psi::TerminalMachineResult::Structural(result)
                                if type_flag(flags, result.structural_type)
                        )
                })
                .collect();
            module
                .machines
                .iter()
                .enumerate()
                .map(|(slot, machine)| {
                    if finished_slots.get(slot).copied().unwrap_or(false)
                        || claims_installed.get(slot).copied().unwrap_or(false)
                    {
                        return false;
                    }
                    machine_needs_claim_walk(
                        machine,
                        flags,
                        &stable_accessor_boundaries,
                        ordinals,
                        &callee_has_claims,
                    )
                })
                .collect()
        }
        _ => vec![true; module.machines.len()],
    }
}

pub(crate) struct ClaimPublishInputs<'a> {
    pub origins: ClaimOrigins<'a>,
    pub nominal_calls: &'a [terminal_psi::generic_calls::NominalCallType],
    pub finished_slots: &'a [bool],
}

fn install_claim_wave(
    module: &mut TerminalModule,
    origins: &ClaimOrigins<'_>,
    plans: impl Iterator<Item = (usize, Result<ClaimsPlan, ClaimError>)>,
) -> Checked<crate::lower::machine_order::DirtySlots> {
    let mut receipt_changes = Vec::new();
    for (slot, result) in plans {
        let machine = &mut module.machines[slot];
        let machine_id = machine.id;
        let plan = match result {
            Ok(plan) => plan,
            // Stage 06 reports unavailable storage at the ownership obligation.
            Err(ClaimError::Unavailable(_)) => continue,
            Err(error) => return Err(preparation_error(machine_id, error, Some(origins))),
        };
        if plan.entry_claims != machine.contract.entry_claims {
            return Err(crate::publication::identity(
                machine.id,
                "claim walk disagrees with the published entry claims",
            ));
        }
        if plan
            .install(machine)
            .map_err(|error| preparation_error(machine_id, error, Some(origins)))?
        {
            receipt_changes.push(slot);
        }
    }
    // Receipts can change a provider's write effect. The next wave, or
    // write-frame inference after the last wave, must invalidate summaries
    // of transitive callers as well as the edited machine's descriptor row.
    Ok(crate::lower::machine_order::DirtySlots {
        summary_changed: receipt_changes.into(),
        ..Default::default()
    })
}

/// Returns the carried analyses with the slots they have not seen edited yet:
/// the machines whose completion receipts changed here, and `dirty` when no
/// walk consumed it.
pub(crate) fn publish(
    diagnostic: MachineId,
    inputs: ClaimPublishInputs<'_>,
    module: &mut TerminalModule,
    carried: Option<terminal_semantics::ReusableModuleAnalyses>,
    mut dirty: crate::lower::machine_order::DirtySlots,
    prepublished_headers: Option<Option<Vec<bool>>>,
    claims_installed: &[bool],
) -> Checked<(
    Option<terminal_semantics::ReusableModuleAnalyses>,
    crate::lower::machine_order::DirtySlots,
)> {
    let ClaimPublishInputs {
        origins,
        nominal_calls,
        finished_slots,
    } = inputs;
    let type_flags = match prepublished_headers {
        Some(flags) => flags,
        None => publish_headers(diagnostic, module, finished_slots)?.0,
    };
    let needs_walk = compute_needs_walk_with_flags(
        module,
        type_flags.as_deref(),
        finished_slots,
        claims_installed,
    );
    // Every caller sees the published contract above. The claim bindings and
    // transfers are local, but completion receipts can affect later walks.
    let missing_slots: Vec<usize> = needs_walk
        .iter()
        .enumerate()
        .filter_map(|(slot, &needed)| {
            let already_finished = finished_slots.get(slot).copied().unwrap_or(false);
            let already_installed = claims_installed.get(slot).copied().unwrap_or(false);
            (needed && !already_finished && !already_installed).then_some(slot)
        })
        .collect();
    let mut carried_out = carried;
    let evict_between_waves = module.machines.len() > crate::KEEP_WARM_STORAGE_MACHINES;
    let claim_wave = if evict_between_waves {
        crate::MACHINE_WAVE
    } else {
        crate::ANALYSIS_WAVE
    };
    for wave_slots in missing_slots.chunks(claim_wave) {
        let (computed, returned_carried): (
            Vec<_>,
            Option<terminal_semantics::ReusableModuleAnalyses>,
        ) = {
            let mut walks = crate::lower::machine_order::ModuleWalks::from_reusable_split(
                module,
                nominal_calls,
                carried_out.take(),
                &dirty.local_only,
                &dirty.summary_changed,
            );
            let plan = |&slot: &usize| walks.affine(module.machines[slot].id)?.plan_claims();
            let out = crate::lower::machine_order::map_ordered(
                worker_budget::current_workers() > 1 && wave_slots.len() > 1,
                wave_slots,
                plan,
            );
            if evict_between_waves {
                walks.evict_storage_wave();
            }
            (out, walks.into_reusable())
        };
        carried_out = returned_carried;
        dirty = install_claim_wave(module, &origins, wave_slots.iter().copied().zip(computed))?;
    }
    if !terminal_semantics::content_transformations::boundary_calls::has_declared_conservation(
        module,
    ) {
        return Ok((carried_out, dirty));
    }
    for ordinal in 0..module.machines.len() {
        let caller = &module.machines[ordinal];
        let mut rows = Vec::new();
        for operation in caller.operations() {
            // An affine value may carry a declared mathematical law without owning
            // any resource claim. That case still lowers for declaration checking.
            // Stage 06 independently requires evidence at each actual invocation.
            if !matches!(&operation.kind, terminal_psi::OperationKind::BoundaryCall { completion_receipts, .. } if !completion_receipts.is_empty())
                || !operation
                    .result
                    .as_structural()
                    .is_some_and(|result| !result.claims.is_empty())
            {
                continue;
            }
            rows.extend(
                terminal_semantics::content_transformations::boundary_calls::compositions(
                    module, caller, operation,
                )
                .map_err(|detail| Refusal {
                    reason: RefusalReason::Unsupported,
                    site: terminal_check_tables::RefusalSite::Machine(
                        caller.id,
                        Construct::Operation(operation.id),
                    ),
                    source_span: None,
                    detail: detail.into(),
                    obligation: None,
                })?,
            );
        }
        rows.sort_unstable();
        module.machines[ordinal]
            .content_partition_compositions
            .extend(rows);
    }
    Ok((carried_out, dirty))
}

#[cfg(test)]
mod tests {
    use super::*;
    use arena::NumericId;
    use semantic_vocabulary::{BlockId, EdgeId, OperationId};
    use terminal_psi::{
        Block, MachineContract, Operation, OperationResult, StructuralFieldDeclaration,
        StructuralMultiplicity, StructuralRecordStorage, StructuralTypeDeclaration,
        TerminalMachine,
    };

    fn id<T: NumericId>(raw: u64) -> T {
        T::new(raw).unwrap()
    }

    #[test]
    fn claim_refusals_locate_the_walk_before_falling_back_to_its_declaration() {
        use crate::{SourceOrigin, Unpositioned};
        use source_text::{SourceId, SourceSpan, Span};
        use terminal_semantics::plain_affine::{Error, Site};

        let source = SourceId(2);
        let declared = SourceSpan::new(source, Span::new(1, 8));
        let branch = SourceSpan::new(source, Span::new(10, 15));
        let call = SourceSpan::new(source, Span::new(30, 34));
        let mut body = MachineSources::default();
        let edge = body.edges.push(SourceOrigin::Authored(branch).into());
        let operation = body.operations.push(SourceOrigin::Authored(call).into());
        let synthetic = body
            .edges
            .push(SourceOrigin::Unpositioned(Unpositioned::SpanAbsent).into());
        let mut sources = terminal_check_tables::CheckingRows::default();
        let machine = sources.push(body);
        let mut names = terminal_check_tables::CheckingRows::default();
        names.push(MachineNames {
            declared: Some(declared),
            ..Default::default()
        });
        let origins = ClaimOrigins {
            sources: &sources,
            names: &names,
        };

        for (site, expected) in [
            (Some(Site::Edge(edge)), branch),
            (Some(Site::Operation(operation)), call),
            (Some(Site::Edge(synthetic)), declared),
            (None, declared),
        ] {
            let error = || Error::Unsupported {
                detail: "claim disagreement",
                site,
            };
            let refusal = preparation_error(machine, error(), Some(&origins));
            assert_eq!(refusal.source_span, Some(expected));
            // Module contracts use a diagnostic id which need not own the contract.
            assert_eq!(preparation_error(machine, error(), None).source_span, None);
        }
    }

    fn unit_machine(machine_id: u64, operations: Vec<Operation>) -> TerminalMachine {
        let mut block = Block::plain(
            id::<BlockId>(1),
            Vec::new(),
            Terminator::ReturnUnit {
                edge: id::<EdgeId>(1),
                cleanup_actions: Vec::new().into(),
            },
        );
        block.operations = operations.into();
        TerminalMachine {
            call_formations: Default::default(),
            assembly_target_requirement: Default::default(),
            assembly_verbatim: false,
            id: id::<MachineId>(machine_id),
            attachment: None,
            ranked_scc: None,
            structural_places: Default::default(),
            block_entry_claims: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry: id::<BlockId>(1),
            blocks: vec![block].into(),
            contract: MachineContract::empty(id(machine_id)),
        }
    }

    #[test]
    fn callers_receive_the_same_claims_before_and_after_the_callee() {
        use terminal_psi::{
            BoundaryParameterKind, StructuralAccess, StructuralArgument,
            StructuralParameterDeclaration, StructuralPlaceDeclaration,
        };
        let mut module = TerminalModule::declarations();
        module.types.structural_types.push(structural_type(
            1,
            StructuralMultiplicity::Affine,
            true,
            false,
            true,
            StructuralTypeShape::Opaque,
        ));
        let call = |callee| {
            Operation::unsuspended(
                id::<OperationId>(1),
                OperationResult::Unit,
                OperationKind::CallUnit {
                    callee: id(callee),
                    arguments: Vec::new().into(),
                    erased_arguments: Vec::new().into(),
                    erased_proof_arguments: Vec::new().into(),
                    structural_arguments: vec![StructuralArgument {
                        place: id(1),
                        path: Vec::new().into(),
                        access: StructuralAccess::Owned,
                    }]
                    .into(),
                    claim_transfers: Vec::new().into(),
                    requirement_obligations: Vec::new().into(),
                    crash_continuations: Vec::new().into(),
                },
            )
        };
        module.machines = vec![
            unit_machine(1, vec![call(2)]),
            unit_machine(2, vec![call(3)]),
            unit_machine(3, vec![call(1)]),
        ];
        for machine in &mut module.machines {
            machine
                .contract
                .parameter_order
                .push(BoundaryParameterKind::Structural);
            machine
                .contract
                .structural_parameters
                .push(StructuralParameterDeclaration {
                    place: id(1),
                    position: 0,
                    structural_type: id(1),
                    access: StructuralAccess::Owned,
                    multiplicity: StructuralMultiplicity::Affine,
                    qualifications: Vec::new().into(),
                    projected_qualifications: Vec::new().into(),
                    additional_input_qualifications: Vec::new().into(),
                });
            machine.structural_places.push(StructuralPlaceDeclaration {
                id: id(1),
                kind: semantic_vocabulary::StructuralPlaceKind::Parameter { position: 0 },
            });
        }
        let run = |module: &mut TerminalModule| {
            publish(
                id(1),
                ClaimPublishInputs {
                    origins: ClaimOrigins {
                        sources: &terminal_check_tables::CheckingRows::default(),
                        names: &terminal_check_tables::CheckingRows::default(),
                    },
                    nominal_calls: &[],
                    finished_slots: &[],
                },
                module,
                None,
                crate::lower::machine_order::DirtySlots::default(),
                None,
                &[],
            )
            .unwrap();
        };
        let mut sequential = module.clone();
        run(&mut sequential);
        run(&mut module);
        assert_eq!(module, sequential);
        for machine in &module.machines {
            let transfers = machine.blocks[0].operations[0].kind.claim_transfers();
            assert_eq!(transfers.len(), 1);
            assert_eq!(transfers[0].claim, machine.contract.entry_claims[0].claim);
        }
        run(&mut module);
        assert_eq!(module, sequential);
    }

    fn structural_type(
        raw_id: u64,
        multiplicity: StructuralMultiplicity,
        no_code_affine_cleanup: bool,
        descriptor_cleanup: bool,
        owns_linear_claim: bool,
        shape: StructuralTypeShape,
    ) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: terminal_psi::TerminalIdentityIndex::default(),
            quotient_carrier: None,
            id: id(raw_id),
            identity: terminal_psi::TerminalIdentityIndex::default(),
            owns_linear_claim,
            multiplicity,
            no_code_affine_cleanup,
            descriptor_cleanup,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape,
            scalar_restriction: None,
            requires: Vec::new(),
        }
    }

    #[test]
    fn shared_header_paths_match_independent_publication_and_refuse_the_first_bad_owner() {
        let mut module = TerminalModule::declarations();
        let types = [
            structural_type(
                9,
                StructuralMultiplicity::Linear,
                false,
                false,
                true,
                StructuralTypeShape::Opaque,
            ),
            structural_type(
                3,
                StructuralMultiplicity::Linear,
                false,
                false,
                false,
                StructuralTypeShape::Record {
                    fields: vec![StructuralFieldDeclaration {
                        declaration_identity: Default::default(),
                        inline_carrier: None,
                        id: id(8),
                        identity: Default::default(),
                        field_type: StructuralFieldType::Structural(id(9)),
                        relevance: language_core::BindingRelevance::Relevant,
                        storage: None,
                    }],
                    storage: StructuralRecordStorage::Packed,
                },
            ),
        ];
        module.types.structural_types.extend(types);
        for owner in 1..=4 {
            let mut machine = unit_machine(owner, Vec::new());
            for (position, raw) in [3, 9, 3].into_iter().enumerate() {
                machine.contract.structural_parameters.push(
                    terminal_psi::StructuralParameterDeclaration {
                        place: id(position as u64 + 1),
                        position: position as u32,
                        structural_type: id(raw),
                        access: StructuralAccess::Owned,
                        multiplicity: StructuralMultiplicity::Linear,
                        qualifications: Vec::new().into(),
                        projected_qualifications: Vec::new().into(),
                        additional_input_qualifications: Vec::new().into(),
                    },
                );
            }
            module.machines.push(machine);
        }
        let mut expected = module.machines[0].contract.clone();
        terminal_semantics::plain_affine::publish_contract_claims(
            &mut expected,
            &module.types.structural_types,
        )
        .unwrap();
        assert_eq!(expected.entry_claims.len(), 3);
        let workers = worker_budget::ExecutionBudget::with_workers(3).unwrap();
        workers
            .run(|| publish_headers(id(1), &mut module, &[]))
            .unwrap();
        for machine in &module.machines {
            assert_eq!(machine.contract.entry_claims, expected.entry_claims);
        }
        for machine in &mut module.machines[1..] {
            machine.contract.structural_parameters[1].structural_type = id(99);
        }
        let refused = workers
            .run(|| publish_headers(id(1), &mut module, &[]))
            .unwrap_err();
        assert_eq!(
            refused.site,
            terminal_check_tables::RefusalSite::Machine(id(2), Construct::Machine)
        );
        assert_eq!(refused.reason, RefusalReason::ForeignIdentity);
    }

    #[test]
    fn machine_needs_claim_walk_distinguishes_claim_free_from_claim_bearing_machines() {
        use semantic_vocabulary::StructuralFieldId;
        let plain_type = structural_type(
            1,
            StructuralMultiplicity::Unrestricted,
            true,
            true,
            false,
            StructuralTypeShape::Record {
                fields: Vec::new(),
                storage: StructuralRecordStorage::Packed,
            },
        );
        let claimed_leaf = structural_type(
            2,
            StructuralMultiplicity::Linear,
            false,
            false,
            true,
            StructuralTypeShape::Opaque,
        );
        let wrapper = structural_type(
            3,
            StructuralMultiplicity::Linear,
            false,
            false,
            false,
            StructuralTypeShape::Record {
                fields: vec![StructuralFieldDeclaration {
                    declaration_identity: terminal_psi::TerminalIdentityIndex::default(),
                    inline_carrier: None,
                    id: id::<StructuralFieldId>(1),
                    identity: terminal_psi::TerminalIdentityIndex::default(),
                    field_type: StructuralFieldType::Structural(id(2)),
                    relevance: language_core::BindingRelevance::Relevant,
                    storage: None,
                }],
                storage: StructuralRecordStorage::Packed,
            },
        );
        let flags = type_needs_claims(&[plain_type, claimed_leaf, wrapper]).expect("dense types");
        assert_eq!(flags, vec![false, true, true]);

        let plain = unit_machine(1, Vec::new());
        let mut claiming = unit_machine(2, Vec::new());
        claiming
            .contract
            .entry_claims
            .push(terminal_psi::EntryClaim {
                claim: id(1),
                input: id(1),
                path: Vec::new().into(),
            });
        let call_claiming = Operation::unsuspended(
            id::<OperationId>(1),
            OperationResult::Unit,
            OperationKind::Call {
                callee: id(2),
                arguments: Vec::new().into(),
                erased_arguments: Vec::new().into(),
                erased_proof_arguments: Vec::new().into(),
                requirement_obligations: Vec::new().into(),
                crash_continuations: Vec::new().into(),
            },
        );
        let caller = unit_machine(3, vec![call_claiming]);
        let ordinals = MachineOrdinals::Dense(3);
        let callee_has_claims = vec![false, true, false];

        assert!(!machine_needs_claim_walk(
            &plain,
            &flags,
            &[],
            &ordinals,
            &callee_has_claims
        ));
        assert!(machine_needs_claim_walk(
            &claiming,
            &flags,
            &[],
            &ordinals,
            &callee_has_claims
        ));
        assert!(machine_needs_claim_walk(
            &caller,
            &flags,
            &[],
            &ordinals,
            &callee_has_claims
        ));
    }

    fn boundary_call(structural_arguments: Vec<terminal_psi::StructuralArgument>) -> Operation {
        Operation::unsuspended(
            id::<OperationId>(1),
            OperationResult::Unit,
            OperationKind::BoundaryCall {
                boundary: id(1),
                arguments: Vec::new().into(),
                structural_arguments: structural_arguments.into(),
                requirement_obligations: Vec::new().into(),
                completion_receipts: Vec::new().into(),
            },
        )
    }

    #[test]
    fn changed_boundary_receipts_invalidate_caller_summaries() {
        let mut module = TerminalModule::declarations();
        let call = boundary_call(vec![terminal_psi::StructuralArgument::whole(
            id(1),
            StructuralAccess::Owned,
        )]);
        module.machines = vec![unit_machine(1, Vec::new()), unit_machine(2, vec![call])];
        let mut plan = ClaimsPlan::default();
        plan.record_completion_receipts(
            semantic_vocabulary::InvocationSite::Operation(id(1)),
            vec![terminal_psi::CompletionReceipt {
                claim: id(1),
                argument_index: 0,
                path: Vec::new().into(),
            }],
        );
        let mut install = |plan| {
            install_claim_wave(
                &mut module,
                &ClaimOrigins {
                    sources: &terminal_check_tables::CheckingRows::default(),
                    names: &terminal_check_tables::CheckingRows::default(),
                },
                std::iter::once((1, Ok(plan))),
            )
            .unwrap()
        };
        let added = install(plan.clone());
        assert_eq!(added.summary_changed.as_ref(), &[1]);
        assert!(added.local_only.is_empty());
        assert!(install(plan).is_empty());
        let removed = install(ClaimsPlan::default());
        assert_eq!(removed.summary_changed.as_ref(), &[1]);
        assert!(removed.local_only.is_empty());
    }

    #[test]
    fn boundary_call_skips_claim_walk_only_without_claim_types_or_stable_accessors() {
        let machine = unit_machine(1, vec![boundary_call(Vec::new())]);
        let flags = vec![false];
        let ordinals = MachineOrdinals::Dense(1);
        let callee_has_claims = vec![false];

        assert!(!machine_needs_claim_walk(
            &machine,
            &flags,
            &[],
            &ordinals,
            &callee_has_claims
        ));
        assert!(!machine_needs_claim_walk(
            &machine,
            &flags,
            &[id(2)],
            &ordinals,
            &callee_has_claims
        ));
        assert!(machine_needs_claim_walk(
            &machine,
            &flags,
            &[id(1)],
            &ordinals,
            &callee_has_claims
        ));
    }

    #[test]
    fn dense_claim_ids_need_no_table_and_duplicates_disable_filtering() {
        let mut module = TerminalModule::declarations();
        module.machines = vec![unit_machine(1, Vec::new()), unit_machine(2, Vec::new())];
        let ordinals = MachineOrdinals::new(&module).unwrap();
        assert!(matches!(ordinals, MachineOrdinals::Dense(2)));
        assert_eq!(ordinals.get(id(1)), Some(0));
        assert_eq!(ordinals.get(id(2)), Some(1));
        assert_eq!(ordinals.get(id(3)), None);
        assert_eq!(ordinals.get(id(u64::MAX)), None);

        module.machines.push(unit_machine(1, Vec::new()));
        let ordinals = MachineOrdinals::new(&module);
        assert!(ordinals.is_none());
    }
}
