use super::{FactTransportAuditReport, FactTransportViolation, sort_if_needed};
use legalized_operations::LegalizedOperationPlan;
use operation_evidence::value_ranges::ProvedValueRanges;
use selected_instructions::SelectedInstructionPlan;
use semantic_vocabulary::{BlockId, MachineId, ObligationId, OperationId, ScalarType, ValueId};
use terminal_codec::ObligationEvidenceSeal;
use terminal_psi::{
    ElementViewRegion, Operation, OperationKind, ReferenceStorageView, StructuralPathSegment,
    TerminalModule,
};

// The production audit owns both rosters. Normalize them in place and keep
// substitution diagnostics ahead of missing obligations, even in strict mode.
pub(super) fn audit_owned_provenance(
    mut sorted_upstream: Vec<(MachineId, ObligationId)>,
    mut sorted_downstream: Vec<(MachineId, ObligationId)>,
    require_all_present: bool,
) -> FactTransportAuditReport {
    let mut report = FactTransportAuditReport::default();
    sort_if_needed(&mut sorted_upstream);
    sorted_upstream.dedup();
    sort_if_needed(&mut sorted_downstream);
    sorted_downstream.dedup();

    let mut remaining = sorted_upstream.as_slice();
    for &(machine, obligation) in &sorted_downstream {
        let key = (machine, obligation);
        while remaining.first().is_some_and(|candidate| *candidate < key) {
            remaining = &remaining[1..];
        }
        if remaining.first() == Some(&key) {
            report.provenance_obligations_retained += 1;
            remaining = &remaining[1..];
        } else {
            report.provenance_obligations_substituted += 1;
            report
                .violations
                .push(FactTransportViolation::SilentSubstitution {
                    stage_boundary: "stage04_to_stage06_provenance",
                    machine,
                    detail: format!(
                        "SelectedInstructionProvenance carries unbacked obligation {obligation:?}"
                    )
                    .into(),
                });
        }
    }
    report.provenance_obligations_absent =
        sorted_upstream.len() - report.provenance_obligations_retained;
    report.provenance_obligations_in =
        sorted_upstream.len() + report.provenance_obligations_substituted;

    if require_all_present && report.provenance_obligations_absent != 0 {
        for (machine, obligation) in sorted_upstream {
            if sorted_downstream
                .binary_search(&(machine, obligation))
                .is_err()
            {
                report
                    .violations
                    .push(FactTransportViolation::UnexplainedLoss {
                        stage_boundary: "stage04_to_stage06_provenance",
                        machine,
                        detail: format!(
                            "required obligation {obligation:?} missing from SelectedInstructionProvenance"
                        )
                        .into(),
                    });
            }
        }
    }

    report
}

pub(super) fn collect_selected_provenance_obligations(
    selected_plan: &SelectedInstructionPlan,
) -> Vec<(MachineId, ObligationId)> {
    let mut provenance = Vec::new();
    for function in selected_plan.functions.iter() {
        let source_machine = selected_plan.contracts.original_machine(function.machine);
        for block in &function.blocks {
            for instruction in &block.instructions {
                for &obligation in instruction.provenance.obligations_slice() {
                    provenance.push((source_machine, obligation));
                }
                for &(inlined_machine, obligation) in instruction.provenance.inlined_obligations() {
                    provenance.push((inlined_machine, obligation));
                }
            }
            for &(inlined_machine, obligation) in
                selected_instructions::terminator_instruction(&block.terminator)
                    .provenance
                    .inlined_obligations()
            {
                provenance.push((inlined_machine, obligation));
            }
        }
    }
    provenance
}

fn collect_operation_obligations(
    machine_id: MachineId,
    operation: &Operation,
    value_types: Option<&terminal_semantics::SortedValueTypes>,
    obligations: &mut Vec<(MachineId, ObligationId)>,
) {
    if let Some(resolved_types) = value_types
        && let Ok(Some((obligation_id, _))) =
            terminal_semantics::operation_safety_goal(operation, resolved_types)
    {
        obligations.push((machine_id, obligation_id));
    }
    for projection in operation.kind.structural_projections() {
        for (_, obligation_id) in projection
            .path
            .iter()
            .filter_map(StructuralPathSegment::runtime_index)
        {
            obligations.push((machine_id, obligation_id));
        }
    }
    match &operation.kind {
        OperationKind::EstablishReference {
            storage:
                Some(ReferenceStorageView {
                    window_end: Some((_, obligation_id)),
                    ..
                }),
            ..
        }
        | OperationKind::EstablishElementView {
            region:
                ElementViewRegion::WholeRepresentation {
                    obligation: obligation_id,
                    ..
                }
                | ElementViewRegion::RepresentationBytes {
                    obligation: obligation_id,
                    ..
                },
            ..
        }
        | OperationKind::WriteOnlyPrimitiveStore {
            range_obligation: Some(obligation_id),
            ..
        }
        | OperationKind::EstablishPrimitiveLocal {
            range_obligation: Some(obligation_id),
            ..
        }
        | OperationKind::AtomicAccess {
            resident_obligation: Some(obligation_id),
            ..
        } => {
            obligations.push((machine_id, *obligation_id));
        }
        OperationKind::EstablishRecord { fields, .. }
        | OperationKind::EstablishStructuralCase { fields, .. } => {
            for field in fields {
                if let Some(obligation_id) = field.value.range_obligation() {
                    obligations.push((machine_id, obligation_id));
                }
            }
        }
        OperationKind::EstablishScalarCase { fields, .. } => {
            for field in fields {
                if let Some(obligation_id) = field.range_obligation {
                    obligations.push((machine_id, obligation_id));
                }
            }
        }
        OperationKind::EstablishReference {
            storage:
                None
                | Some(ReferenceStorageView {
                    window_end: None, ..
                }),
            ..
        }
        | OperationKind::EstablishElementView {
            region: ElementViewRegion::WholeCollection,
            ..
        }
        | OperationKind::WriteOnlyPrimitiveStore {
            range_obligation: None,
            ..
        }
        | OperationKind::EstablishPrimitiveLocal {
            range_obligation: None,
            ..
        }
        | OperationKind::AtomicAccess {
            resident_obligation: None,
            ..
        }
        | OperationKind::CpuSupports { .. }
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
        | OperationKind::ReleaseReference { .. }
        | OperationKind::EstablishScalarArray { .. }
        | OperationKind::EstablishActivationClaim { .. }
        | OperationKind::ReleaseActivationClaim { .. }
        | OperationKind::SplitActivationClaim { .. }
        | OperationKind::MergeActivationClaim { .. }
        | OperationKind::EstablishStructuralArray { .. }
        | OperationKind::EstablishZeroedStructural { .. }
        | OperationKind::EstablishStructuralLocal { .. }
        | OperationKind::PrimitiveScalarRead { .. }
        | OperationKind::StructuralByteSequenceFieldLength { .. }
        | OperationKind::StructuralByteSequenceFieldByteStore { .. }
        | OperationKind::ByteSequenceStore { .. }
        | OperationKind::StructuralByteSequenceFieldStore { .. }
        | OperationKind::StructuralByteViewFieldStore { .. }
        | OperationKind::StructuralByteSequenceFieldRead { .. }
        | OperationKind::StructuralScalarFieldStore { .. }
        | OperationKind::MoveStructuralField { .. }
        | OperationKind::StoreStructuralField { .. }
        | OperationKind::StructuralCaseMembership { .. }
        | OperationKind::MoveStructuralValue { .. }
        | OperationKind::DecomposeStructuralValue { .. }
        | OperationKind::TransformContent { .. }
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
        | OperationKind::EstablishMutableElementView { .. }
        | OperationKind::ElementViewLength { .. }
        | OperationKind::ElementViewRead { .. }
        | OperationKind::ElementViewSubslice { .. }
        | OperationKind::ElementViewFixedArray { .. }
        | OperationKind::ElementViewWrite { .. }
        | OperationKind::EstablishTrivialAffineLocal { .. }
        | OperationKind::SelectMachine { .. }
        | OperationKind::CallMachine { .. }
        | OperationKind::Call { .. }
        | OperationKind::CallUnit { .. }
        | OperationKind::CallStructuralScalar { .. }
        | OperationKind::CallStructural { .. }
        | OperationKind::CallStructuralWithScalarArguments { .. }
        | OperationKind::BoundaryCall { .. }
        | OperationKind::PortWrite { .. }
        | OperationKind::RegisterAccess { .. }
        | OperationKind::IntegerConstant { .. }
        | OperationKind::BooleanConstant { .. }
        | OperationKind::IeeeFloatConstant { .. }
        | OperationKind::FloatResultPolicy { .. }
        | OperationKind::IeeeFloatCompare { .. }
        | OperationKind::ScalarRepresentationView { .. }
        | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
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
        | OperationKind::ScalarSelect { .. }
        | OperationKind::ScalarClassify { .. }
        | OperationKind::ScalarDeclassify { .. }
        | OperationKind::ReclassifyStorage { .. }
        | OperationKind::AtomicFence { .. } => {}
    }
}

fn push_path_runtime_index_obligations(
    machine_id: MachineId,
    path: &[StructuralPathSegment],
    obligations: &mut Vec<(MachineId, ObligationId)>,
) {
    for (_, obligation_id) in path.iter().filter_map(StructuralPathSegment::runtime_index) {
        obligations.push((machine_id, obligation_id));
    }
}

fn collect_inlined_terminator_edge_obligations(
    machine_id: MachineId,
    terminator: &terminal_psi::Terminator,
    inlined_edges: &[(MachineId, semantic_vocabulary::EdgeId)],
    obligations: &mut Vec<(MachineId, ObligationId)>,
) {
    let edge_inlined = |edge| inlined_edges.binary_search(&(machine_id, edge)).is_ok();
    for (edge, arguments) in terminator.successor_storage_transfers() {
        if edge_inlined(edge) {
            for argument in arguments {
                push_path_runtime_index_obligations(machine_id, &argument.path, obligations);
            }
        }
    }
    for (edge, actions) in terminator.cleanup_rosters() {
        if edge_inlined(edge) {
            for action in actions {
                push_path_runtime_index_obligations(machine_id, action.path(), obligations);
            }
        }
    }
    match terminator {
        terminal_psi::Terminator::InvokeNoNormal {
            edge,
            structural_arguments,
            ..
        }
        | terminal_psi::Terminator::ExternalCompletion {
            edge,
            structural_arguments,
            ..
        } => {
            if edge_inlined(*edge) {
                for argument in structural_arguments {
                    push_path_runtime_index_obligations(machine_id, &argument.path, obligations);
                }
            }
        }
        terminal_psi::Terminator::EliminateEmpty { edge, path, .. } => {
            if edge_inlined(*edge) {
                push_path_runtime_index_obligations(machine_id, path, obligations);
            }
        }
        terminal_psi::Terminator::StructuralCase { path, cases, .. } => {
            if cases.iter().any(|case| edge_inlined(case.edge)) {
                push_path_runtime_index_obligations(machine_id, path, obligations);
            }
        }
        terminal_psi::Terminator::PrivilegeExit {
            edge,
            restored_registers: Some(argument),
            ..
        } => {
            if edge_inlined(*edge) {
                push_path_runtime_index_obligations(machine_id, &argument.path, obligations);
            }
        }
        terminal_psi::Terminator::Jump { .. }
        | terminal_psi::Terminator::Conditional { .. }
        | terminal_psi::Terminator::Return { .. }
        | terminal_psi::Terminator::ReturnUnit { .. }
        | terminal_psi::Terminator::ReturnStructural { .. }
        | terminal_psi::Terminator::Crash { .. }
        | terminal_psi::Terminator::PrivilegeExit {
            restored_registers: None,
            ..
        } => {}
    }
}

pub(super) fn collect_module_obligations(
    terminal_module: &TerminalModule,
    legalized_plan: &LegalizedOperationPlan,
    lowered_machines: &[MachineId],
    upstream_token_obligations: &[(MachineId, ObligationId)],
    backed_non_exact_obligations: &[(MachineId, ObligationId)],
    abstract_ranges: &ProvedValueRanges,
    stage00_evidence_seals: Option<&[ObligationEvidenceSeal]>,
) -> Vec<(MachineId, ObligationId)> {
    let mut obligations = Vec::new();
    obligations.extend_from_slice(upstream_token_obligations);
    obligations.extend_from_slice(backed_non_exact_obligations);

    // Callees fully inlined at Stage 00 and pruned from `legalized_plan` are
    // absent from `lowered_machines`, yet their surviving inlined operations
    // legitimately carry `(origin_machine, origin_obligation)` provenance.
    let mut inlined_operations: Vec<(MachineId, OperationId)> = Vec::new();
    let mut inlined_edges: Vec<(MachineId, semantic_vocabulary::EdgeId)> = Vec::new();
    let mut inlined_blocks: Vec<(MachineId, BlockId)> = Vec::new();
    let mut inlined_obligations: Vec<(MachineId, ObligationId)> = Vec::new();
    for slab in &legalized_plan.scalar_slabs {
        let function = slab.header();
        if lowered_machines.binary_search(&function.machine).is_err() {
            continue;
        }
        let Some(origins) = legalized_plan.inlined_origins_for(function.machine) else {
            continue;
        };
        for row in origins.operations() {
            if lowered_machines.binary_search(&row.origin_machine).is_err() {
                inlined_operations.push((row.origin_machine, row.origin_operation));
            }
        }
        for row in origins.edges() {
            if lowered_machines.binary_search(&row.origin_machine).is_err() {
                inlined_edges.push((row.origin_machine, row.origin_edge));
            }
        }
        for row in origins.blocks() {
            if lowered_machines.binary_search(&row.origin_machine).is_err() {
                inlined_blocks.push((row.origin_machine, row.origin_block));
            }
        }
        for row in origins.obligations() {
            if lowered_machines.binary_search(&row.origin_machine).is_err() {
                inlined_obligations.push((row.origin_machine, row.origin_obligation));
            }
        }
    }
    sort_if_needed(&mut inlined_operations);
    inlined_operations.dedup();
    sort_if_needed(&mut inlined_edges);
    inlined_edges.dedup();
    sort_if_needed(&mut inlined_blocks);
    inlined_blocks.dedup();
    sort_if_needed(&mut inlined_obligations);
    inlined_obligations.dedup();

    if let Some(seals) = stage00_evidence_seals {
        for seal in seals {
            if lowered_machines.binary_search(&seal.machine).is_ok()
                || inlined_obligations
                    .binary_search(&(seal.machine, seal.obligation))
                    .is_ok()
            {
                obligations.push((seal.machine, seal.obligation));
            }
        }
    }
    for (machine_slot, machine_header) in terminal_module.machines.iter().enumerate() {
        let is_lowered = lowered_machines.binary_search(&machine_header.id).is_ok();
        let has_inlined = !is_lowered
            && (inlined_operations
                .binary_search_by_key(&machine_header.id, |&(m, _)| m)
                .is_ok()
                || inlined_edges
                    .binary_search_by_key(&machine_header.id, |&(m, _)| m)
                    .is_ok()
                || inlined_blocks
                    .binary_search_by_key(&machine_header.id, |&(m, _)| m)
                    .is_ok()
                || inlined_obligations
                    .binary_search_by_key(&machine_header.id, |&(m, _)| m)
                    .is_ok());
        if !is_lowered && !has_inlined {
            continue;
        }
        let materialized_machine =
            terminal_module
                .machine_body(machine_slot)
                .map(|(slab, span)| {
                    let mut hydrated = machine_header.clone();
                    hydrated.blocks = slab.materialize_blocks(span).into();
                    hydrated
                });
        let machine = materialized_machine.as_ref().unwrap_or(machine_header);
        let scalar_types: Vec<(ValueId, ScalarType)> = machine
            .scalar_values()
            .map(|declaration| (declaration.id, declaration.scalar_type))
            .collect();
        let value_types = terminal_semantics::SortedValueTypes::new(scalar_types);
        if is_lowered {
            for sealed in abstract_ranges.sealed_index_orders(machine.id) {
                obligations.push((machine.id, sealed.obligation));
            }
            for ensures_clause in &machine.contract.ensures {
                obligations.push((machine.id, ensures_clause.obligation));
            }
            for invocation in machine.module_invocations() {
                for &obligation_id in invocation.inputs.requirement_obligations {
                    obligations.push((machine.id, obligation_id));
                }
            }
            for invocation in machine.boundary_invocations() {
                for &obligation_id in invocation.requirement_obligations {
                    obligations.push((machine.id, obligation_id));
                }
            }
            for invocation in machine.callable_invocations() {
                for &obligation_id in invocation.inputs.requirement_obligations {
                    obligations.push((machine.id, obligation_id));
                }
            }
            for block in &machine.blocks {
                for projection in block.terminator.storage_uses() {
                    for (_, obligation_id) in projection
                        .path
                        .iter()
                        .filter_map(StructuralPathSegment::runtime_index)
                    {
                        obligations.push((machine.id, obligation_id));
                    }
                }
            }
            for operation in machine.operations() {
                collect_operation_obligations(
                    machine.id,
                    operation,
                    value_types.as_ref(),
                    &mut obligations,
                );
            }
        } else {
            for block in &machine.blocks {
                if inlined_blocks
                    .binary_search(&(machine.id, block.id))
                    .is_ok()
                {
                    for projection in block.terminator.storage_uses() {
                        push_path_runtime_index_obligations(
                            machine.id,
                            projection.path,
                            &mut obligations,
                        );
                    }
                } else {
                    collect_inlined_terminator_edge_obligations(
                        machine.id,
                        &block.terminator,
                        &inlined_edges,
                        &mut obligations,
                    );
                }
            }
            for operation in machine.operations() {
                if inlined_operations
                    .binary_search(&(machine.id, operation.id))
                    .is_ok()
                {
                    collect_operation_obligations(
                        machine.id,
                        operation,
                        value_types.as_ref(),
                        &mut obligations,
                    );
                }
            }
            let site_inlined = |site: semantic_vocabulary::InvocationSite| match site {
                semantic_vocabulary::InvocationSite::Operation(op_id) => inlined_operations
                    .binary_search(&(machine.id, op_id))
                    .is_ok(),
                semantic_vocabulary::InvocationSite::InvokeNoNormal(edge_id)
                | semantic_vocabulary::InvocationSite::ExternalCompletion(edge_id)
                | semantic_vocabulary::InvocationSite::Cleanup { edge: edge_id, .. } => {
                    inlined_edges.binary_search(&(machine.id, edge_id)).is_ok()
                }
            };
            for invocation in machine.module_invocations() {
                if site_inlined(invocation.site) {
                    for &obligation_id in invocation.inputs.requirement_obligations {
                        obligations.push((machine.id, obligation_id));
                    }
                }
            }
            for invocation in machine.boundary_invocations() {
                if site_inlined(invocation.site) {
                    for &obligation_id in invocation.requirement_obligations {
                        obligations.push((machine.id, obligation_id));
                    }
                }
            }
            for invocation in machine.callable_invocations() {
                if site_inlined(invocation.site) {
                    for &obligation_id in invocation.inputs.requirement_obligations {
                        obligations.push((machine.id, obligation_id));
                    }
                }
            }
            if inlined_obligations
                .binary_search_by_key(&machine.id, |&(m, _)| m)
                .is_ok()
            {
                let mut machine_obligations = Vec::new();
                for sealed in abstract_ranges.sealed_index_orders(machine.id) {
                    machine_obligations.push((machine.id, sealed.obligation));
                }
                for ensures_clause in &machine.contract.ensures {
                    machine_obligations.push((machine.id, ensures_clause.obligation));
                }
                for invocation in machine.module_invocations() {
                    for &obligation_id in invocation.inputs.requirement_obligations {
                        machine_obligations.push((machine.id, obligation_id));
                    }
                }
                for invocation in machine.boundary_invocations() {
                    for &obligation_id in invocation.requirement_obligations {
                        machine_obligations.push((machine.id, obligation_id));
                    }
                }
                for invocation in machine.callable_invocations() {
                    for &obligation_id in invocation.inputs.requirement_obligations {
                        machine_obligations.push((machine.id, obligation_id));
                    }
                }
                for block in &machine.blocks {
                    for projection in block.terminator.storage_uses() {
                        for (_, obligation_id) in projection
                            .path
                            .iter()
                            .filter_map(StructuralPathSegment::runtime_index)
                        {
                            machine_obligations.push((machine.id, obligation_id));
                        }
                    }
                }
                for operation in machine.operations() {
                    collect_operation_obligations(
                        machine.id,
                        operation,
                        value_types.as_ref(),
                        &mut machine_obligations,
                    );
                }
                sort_if_needed(&mut machine_obligations);
                for &pair in &inlined_obligations {
                    if pair.0 == machine.id && machine_obligations.binary_search(&pair).is_ok() {
                        obligations.push(pair);
                    }
                }
            }
        }
    }
    obligations
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{EdgeId, PlaceId};
    use terminal_psi::{StructuralAccess, StructuralArgument, SuccessorEdge, Terminator};

    #[test]
    fn inlined_terminator_edge_obligations_collects_only_inlined_edges() {
        let machine = MachineId::new(5).unwrap();
        let inlined_edge = EdgeId::new(1).unwrap();
        let uninlined_edge = EdgeId::new(2).unwrap();
        let target = BlockId::new(2).unwrap();
        let place = PlaceId::new(1).unwrap();
        let index = ValueId::new(1).unwrap();
        let inlined_obligation = ObligationId::new(1).unwrap();
        let uninlined_obligation = ObligationId::new(2).unwrap();

        let jump = Terminator::Jump {
            edge: inlined_edge,
            target,
            arguments: Vec::new().into(),
            erased_arguments: Vec::new().into(),
            erased_proof_arguments: Vec::new().into(),
            structural_arguments: vec![StructuralArgument {
                place,
                path: vec![StructuralPathSegment::RuntimeIndex {
                    index,
                    obligation: inlined_obligation,
                }]
                .into(),
                access: StructuralAccess::MutableBorrow,
            }]
            .into(),
            cleanup_actions: Vec::new().into(),
        };
        let mut jump_obligations = Vec::new();
        collect_inlined_terminator_edge_obligations(
            machine,
            &jump,
            &[(machine, inlined_edge)],
            &mut jump_obligations,
        );
        assert_eq!(jump_obligations, vec![(machine, inlined_obligation)]);

        let conditional = Terminator::Conditional {
            condition: index,
            when_true: SuccessorEdge {
                edge: inlined_edge,
                target,
                arguments: Vec::new().into(),
                erased_arguments: Vec::new().into(),
                erased_proof_arguments: Vec::new().into(),
                structural_arguments: vec![StructuralArgument {
                    place,
                    path: vec![StructuralPathSegment::RuntimeIndex {
                        index,
                        obligation: inlined_obligation,
                    }]
                    .into(),
                    access: StructuralAccess::MutableBorrow,
                }]
                .into(),
                cleanup_actions: Vec::new().into(),
            }
            .into(),
            when_false: SuccessorEdge {
                edge: uninlined_edge,
                target,
                arguments: Vec::new().into(),
                erased_arguments: Vec::new().into(),
                erased_proof_arguments: Vec::new().into(),
                structural_arguments: vec![StructuralArgument {
                    place,
                    path: vec![StructuralPathSegment::RuntimeIndex {
                        index,
                        obligation: uninlined_obligation,
                    }]
                    .into(),
                    access: StructuralAccess::MutableBorrow,
                }]
                .into(),
                cleanup_actions: Vec::new().into(),
            }
            .into(),
        };
        let mut cond_obligations = Vec::new();
        collect_inlined_terminator_edge_obligations(
            machine,
            &conditional,
            &[(machine, inlined_edge)],
            &mut cond_obligations,
        );
        assert_eq!(cond_obligations, vec![(machine, inlined_obligation)]);
    }
}
