// Validates per-machine structural foundations: parameter order, places, entry claims, loan
// completions, operation-result bindings, normal returns, privilege exits, and affine discards.

use super::super::{
    has_structural_type, is_owned_cleanup_operation_result, require_known_services,
    structural_place_type, validate_operation_foundation, validate_provider_attachment_foundation,
    validate_structural_parameters,
};
use crate::codec_error::{CodecError, malformed};
use crate::semantic_module::structural_result_wire;
use semantic_vocabulary::StructuralPlaceKind;
use terminal_psi::Block;
#[cfg(test)]
use terminal_psi::TerminalModule;
use terminal_psi::{
    ByteSequenceCarrier, StructuralAccess, StructuralMultiplicity, StructuralPathSegment,
    StructuralTypeShape, TerminalAffineCleanupAction, TerminalMachine, Terminator,
    call_structural_argument_variants,
};
use terminal_semantics::{StructuralDeclarations, runtime_structural_path_tip};

pub(crate) fn machine_transfer_query_count(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    machine: &TerminalMachine,
) -> usize {
    machine
        .operations()
        .filter(|operation| {
            terminal_semantics::descriptor_results::transfer_needs_payload_history(
                analyses, machine, operation,
            )
        })
        .count()
}

pub(crate) fn machine_needs_view_membership_analysis(machine: &TerminalMachine) -> bool {
    machine.operations().any(|operation| {
        matches!(
            &operation.kind,
            terminal_psi::OperationKind::EstablishElementView { .. }
                | terminal_psi::OperationKind::EstablishMutableElementView { .. }
                | terminal_psi::OperationKind::ElementViewSubslice { .. }
        ) && operation
            .result
            .structural()
            .is_some_and(|result| !result.projected_qualifications.is_empty())
    })
}

fn flush_deferred_membership_tests(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    deferred_entries: &mut Vec<(
        terminal_semantics::descriptor_lifetimes::DescriptorPosition,
        terminal_semantics::MembershipTest,
    )>,
    storage: Option<(
        &terminal_semantics::DescriptorRows<'_>,
        &mut terminal_semantics::descriptor_results::DescriptorAnalysis<'_>,
    )>,
) -> Result<(), CodecError> {
    if deferred_entries.is_empty() {
        return Ok(());
    }
    let module = analyses.module();
    let entries = std::mem::take(deferred_entries);
    let (positions, tests): (Vec<_>, Vec<_>) = entries.into_iter().unzip();
    let outcome = match storage {
        Some((rows, analysis)) => terminal_semantics::test_memberships_in_storage(
            analyses, machine.id, &tests, rows, analysis,
        ),
        None => terminal_semantics::test_memberships_in(analyses, machine.id, &tests),
    };
    let fail_at = |position: terminal_semantics::descriptor_lifetimes::DescriptorPosition| {
        let block = position.0;
        let operation = machine
            .blocks
            .iter()
            .find(|candidate| candidate.id == block)
            .and_then(|candidate| candidate.operations.get(position.1 as usize))
            .expect("deferred transfer position exists");
        super::super::operation_foundation_error(
            module,
            machine,
            block,
            operation,
            CodecError::MalformedStructuralFoundation(
                "value transfer cannot establish unsupplied routed prerequisites",
            ),
        )
    };
    let proved = match outcome {
        Ok(proved) => proved,
        Err(_) => return Err(fail_at(positions[0])),
    };
    for (position, ok) in positions.into_iter().zip(proved) {
        if !ok {
            return Err(fail_at(position));
        }
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn validate_machine_operations(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    scalar_index: &terminal_semantics::MachineScalarIndex<'_>,
    op_claims: &std::cell::OnceCell<Vec<semantic_vocabulary::ClaimId>>,
    canonical_ids: bool,
    transfer_query_count: usize,
    mut transfer: Option<(
        &terminal_semantics::DescriptorRows<'_>,
        &mut terminal_semantics::descriptor_results::DescriptorAnalysis<'_>,
    )>,
    mut views: Option<&mut terminal_semantics::descriptor_results::DescriptorAnalysis<'_>>,
    reference_memberships: &terminal_semantics::ReferenceResultMemberships<'_, '_>,
) -> Result<(), CodecError> {
    let module = analyses.module();
    let mut history = if transfer_query_count > 0 {
        transfer.as_ref().map(|(rows, _)| {
            let mut history =
                terminal_semantics::descriptor_results::PayloadMembershipHistory::new_with_analyses(
                    analyses,
                    rows.view(),
                    machine,
                    canonical_ids,
                );
            history.set_prefer_whole_machine(transfer_query_count >= 2);
            if transfer_query_count >= 2 {
                let mut query_positions = Vec::with_capacity(transfer_query_count);
                for block in &machine.blocks {
                    for (op_index, operation) in block.operations.iter().enumerate() {
                        if let Ok(ordinal) = u32::try_from(op_index)
                            && terminal_semantics::descriptor_results::transfer_needs_payload_history(
                                analyses, machine, operation,
                            )
                        {
                            query_positions.push((block.id, ordinal));
                        }
                    }
                }
                history.set_query_positions(query_positions);
            }
            history
        })
    } else {
        None
    };
    let mut deferred_routed: Vec<(
        terminal_semantics::descriptor_lifetimes::DescriptorPosition,
        terminal_semantics::MembershipTest,
    )> = Vec::new();
    let mut op_routed_scratch: Vec<terminal_semantics::MembershipTest> = Vec::new();
    for block in &machine.blocks {
        let mut previous = None;
        for (op_index, operation) in block.operations.iter().enumerate() {
            let position = u32::try_from(op_index)
                .ok()
                .map(|ordinal| (block.id, ordinal));
            op_routed_scratch.clear();
            let view_ctx = position.zip(views.as_deref_mut());
            let transfer_ctx = match (position, transfer.as_mut(), history.as_mut()) {
                (Some(pos), Some((_, analysis)), Some(history)) => {
                    Some((pos, &mut **analysis, history))
                }
                _ => None,
            };
            let result = validate_operation_foundation(
                analyses,
                machine,
                operation,
                previous,
                scalar_index,
                op_claims,
                canonical_ids,
                transfer_ctx,
                view_ctx,
                reference_memberships,
                Some(&mut op_routed_scratch),
            );
            if let Some(pos) = position {
                for test in op_routed_scratch.drain(..) {
                    deferred_routed.push((pos, test));
                }
            }
            if let Err(error) = result {
                if !deferred_routed.is_empty() {
                    let storage = transfer
                        .as_mut()
                        .map(|(rows, analysis)| (*rows, &mut **analysis));
                    flush_deferred_membership_tests(
                        analyses,
                        machine,
                        &mut deferred_routed,
                        storage,
                    )?;
                }
                return Err(super::super::operation_foundation_error(
                    module, machine, block.id, operation, error,
                ));
            }
            previous = Some(operation);
        }
    }
    drop(history);
    if !deferred_routed.is_empty() {
        let storage = transfer
            .as_mut()
            .map(|(rows, analysis)| (*rows, &mut **analysis));
        flush_deferred_membership_tests(analyses, machine, &mut deferred_routed, storage)?;
    }
    Ok(())
}

pub(crate) fn validate_machine(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    inhabitation: &terminal_semantics::inhabitation::Inhabitation,
    transfer_query_count: usize,
    shared_transfer: Option<(
        &terminal_semantics::DescriptorRows<'_>,
        &mut terminal_semantics::descriptor_results::DescriptorAnalysis<'_>,
    )>,
    shared_views: Option<(
        &terminal_semantics::DescriptorRows<'_>,
        &mut terminal_semantics::descriptor_results::DescriptorAnalysis<'_>,
    )>,
    reference_memberships: &terminal_semantics::ReferenceResultMemberships<'_, '_>,
) -> Result<(), CodecError> {
    let module = analyses.module();
    if let Err(reason) = machine.validate_parameter_order() {
        return malformed(reason);
    }
    if machine
        .declaration
        .as_ref()
        .and_then(|declaration| declaration.specialization.as_ref())
        .is_some_and(|specialization| {
            !module
                .identities
                .text(specialization.template_callable)
                .is_some_and(|text| !text.is_empty())
                || !module
                    .identities
                    .text(specialization.template_semantic_declaration)
                    .is_some_and(|text| !text.is_empty())
        })
    {
        return malformed("machine specialization lost its exact template callable");
    }
    if machine
        .attachment
        .is_some_and(|attachment| !has_structural_type(module, attachment))
    {
        return malformed("machine has an unknown attachment type");
    }
    let scalar_index = terminal_semantics::MachineScalarIndex::new(machine);
    let op_claims = std::cell::OnceCell::new();
    validate_structural_parameters(analyses, &machine.structural_parameters)?;
    super::super::call_foundations::validate_outcome_subjects(analyses, machine)?;
    super::super::scalar_observations::machine(analyses, machine, &scalar_index)?;
    structural_result_wire::validate_reference_sources(analyses, machine)?;
    for block in &machine.blocks {
        validate_block_parameters(analyses, machine, block)?;
    }
    validate_block_parameter_places(machine)?;
    validate_provider_attachment_foundation(module, machine)?;
    require_known_services(module, &machine.published_service_ceiling)?;
    require_known_services(module, &machine.published_synchronous_entries)?;
    validate_parameter_places(machine)?;
    let canonical_ids = machine_has_canonical_ids(machine);
    validate_entry_claims(analyses, machine)?;
    validate_loan_completions(analyses, machine)?;
    let needs_transfer_analysis = transfer_query_count > 0;
    let needs_view_analysis = machine_needs_view_membership_analysis(machine);
    match (shared_transfer, shared_views) {
        (Some((t_rows, t_analysis)), Some((_, v_analysis))) => {
            validate_machine_operations(
                analyses,
                machine,
                &scalar_index,
                &op_claims,
                canonical_ids,
                transfer_query_count,
                Some((t_rows, &mut *t_analysis)),
                Some(&mut *v_analysis),
                reference_memberships,
            )?;
            if needs_transfer_analysis {
                t_analysis.release_storage_snapshots_if_over(65_536);
            }
            if needs_view_analysis {
                v_analysis.release_storage_snapshots_if_over(65_536);
            }
        }
        (Some((t_rows, t_analysis)), None) => {
            let owned_v_rows = needs_view_analysis.then(|| {
                analyses
                    .descriptor_closure(
                        terminal_semantics::descriptor_results::DescriptorSlotKind::Views,
                        [machine.id],
                    )
                    .unwrap_or(terminal_semantics::DescriptorRows::Owned(Vec::new()))
            });
            let mut owned_v_analysis = owned_v_rows.as_ref().map(|rows| {
                analyses.analysis(
                    terminal_semantics::descriptor_results::DescriptorSlotKind::Views,
                    rows,
                )
            });
            validate_machine_operations(
                analyses,
                machine,
                &scalar_index,
                &op_claims,
                canonical_ids,
                transfer_query_count,
                Some((t_rows, &mut *t_analysis)),
                owned_v_analysis.as_mut(),
                reference_memberships,
            )?;
            if needs_transfer_analysis {
                t_analysis.release_storage_snapshots_if_over(65_536);
            }
        }
        (None, Some((_, v_analysis))) => {
            let owned_t_rows = if needs_transfer_analysis {
                analyses
                    .descriptor_closure(
                        terminal_semantics::descriptor_results::DescriptorSlotKind::BorrowedStorage,
                        [machine.id],
                    )
                    .ok()
            } else {
                None
            };
            let mut owned_t_analysis = owned_t_rows.as_ref().map(|rows| {
                analyses.analysis(
                    terminal_semantics::descriptor_results::DescriptorSlotKind::BorrowedStorage,
                    rows,
                )
            });
            let transfer = owned_t_rows.as_ref().zip(owned_t_analysis.as_mut());
            validate_machine_operations(
                analyses,
                machine,
                &scalar_index,
                &op_claims,
                canonical_ids,
                transfer_query_count,
                transfer,
                Some(&mut *v_analysis),
                reference_memberships,
            )?;
            if needs_view_analysis {
                v_analysis.release_storage_snapshots_if_over(65_536);
            }
        }
        (None, None) => {
            let owned_t_rows = if needs_transfer_analysis {
                analyses
                    .descriptor_closure(
                        terminal_semantics::descriptor_results::DescriptorSlotKind::BorrowedStorage,
                        [machine.id],
                    )
                    .ok()
            } else {
                None
            };
            let mut owned_t_analysis = owned_t_rows.as_ref().map(|rows| {
                analyses.analysis(
                    terminal_semantics::descriptor_results::DescriptorSlotKind::BorrowedStorage,
                    rows,
                )
            });
            let owned_v_rows = needs_view_analysis.then(|| {
                analyses
                    .descriptor_closure(
                        terminal_semantics::descriptor_results::DescriptorSlotKind::Views,
                        [machine.id],
                    )
                    .unwrap_or(terminal_semantics::DescriptorRows::Owned(Vec::new()))
            });
            let mut owned_v_analysis = owned_v_rows.as_ref().map(|rows| {
                analyses.analysis(
                    terminal_semantics::descriptor_results::DescriptorSlotKind::Views,
                    rows,
                )
            });
            let transfer = owned_t_rows.as_ref().zip(owned_t_analysis.as_mut());
            validate_machine_operations(
                analyses,
                machine,
                &scalar_index,
                &op_claims,
                canonical_ids,
                transfer_query_count,
                transfer,
                owned_v_analysis.as_mut(),
                reference_memberships,
            )?;
        }
    }
    for invocation in machine.module_invocations() {
        super::super::call_foundations::validate_module_invocation_entry(
            analyses,
            machine,
            invocation.inputs,
            &scalar_index,
            &op_claims,
            canonical_ids,
        )?;
    }
    validate_operation_result_places(machine)?;

    let return_sources = validate_normal_return_shapes(machine, inhabitation)?;
    return_sources
        .validate_whole_discards(|ty| analyses.types().find_declaration(ty))
        .map_err(CodecError::MalformedStructuralFoundation)?;
    for block in &machine.blocks {
        crate::block_wire::assembly_exit::validate(module, machine, block, &scalar_index)?;
        super::super::call_foundations::validate_external_completion(
            analyses,
            &scalar_index,
            block,
            inhabitation,
            canonical_ids,
        )?;
        super::super::call_foundations::validate_no_normal_invocation(
            module,
            block,
            inhabitation,
            &scalar_index,
            &return_sources,
        )?;
        validate_privilege_exit(analyses, machine, &scalar_index, block, canonical_ids)?;
        validate_partial_affine_discards(analyses, machine, block, canonical_ids)?;
    }
    Ok(())
}

fn validate_privilege_exit(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    scalar_index: &terminal_semantics::MachineScalarIndex,
    block: &terminal_psi::Block,
    canonical_ids: bool,
) -> Result<(), CodecError> {
    let module = analyses.module();
    use terminal_semantics::ValueTypes;
    let Terminator::PrivilegeExit {
        machine_control,
        interrupt_control,
        kind,
        operands,
        restored_registers,
        ..
    } = &block.terminator
    else {
        return Ok(());
    };
    if !super::super::has_service(module, *machine_control)
        || !super::super::has_service(module, *interrupt_control)
    {
        return malformed(
            "privilege-exit terminator requires declared MachineControl and InterruptControl services",
        );
    }
    if operands.len() != kind.input_count() {
        return malformed("privilege-exit terminator operand count disagrees with its kind");
    }
    let u64_ty = semantic_vocabulary::ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
            .expect("u64 is a valid carrier"),
    );
    for operand in operands {
        if scalar_index.value_type(*operand) != Some(u64_ty) {
            return malformed("privilege-exit terminator operands must be u64 scalars");
        }
    }
    match (kind.restores_register_block(), restored_registers) {
        (false, None) => {}
        (true, Some(source)) => {
            if !matches!(
                source.access,
                terminal_psi::StructuralAccess::SharedBorrow
                    | terminal_psi::StructuralAccess::MutableBorrow
            ) {
                return malformed(
                    "full-context privilege-exit register block requires a readable borrow",
                );
            }
            super::storage_foundations::validate_hardware_array_loan(
                analyses,
                machine,
                source,
                false,
                64,
                15,
                canonical_ids,
            )?;
        }
        (true, None) => {
            return malformed(
                "full-context privilege-exit terminator requires a borrowed [u64; 15] register block",
            );
        }
        (false, Some(_)) => {
            return malformed(
                "ordinary privilege-exit terminator must not carry a register-block borrow",
            );
        }
    }
    Ok(())
}

fn validate_normal_return_shapes<'machine>(
    machine: &'machine TerminalMachine,
    inhabitation: &terminal_semantics::inhabitation::Inhabitation,
) -> Result<terminal_semantics::normal_completion::ReturnSources<'machine>, CodecError> {
    let sources = terminal_semantics::normal_completion::ReturnSources::new(machine)
        .map_err(CodecError::MalformedStructuralFoundation)?;
    for block in &machine.blocks {
        sources
            .validate_return(&machine.result, &block.terminator, inhabitation)
            .map_err(CodecError::MalformedStructuralFoundation)?;
    }
    Ok(sources)
}

fn validate_block_parameters(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    block: &Block,
) -> Result<(), CodecError> {
    if block.structural_parameters.is_empty() {
        return Ok(());
    }
    validate_structural_parameters(analyses, &block.structural_parameters)?;
    if block.id == machine.entry {
        return malformed("entry block cannot declare structural parameters");
    }
    for (position, parameter) in block.structural_parameters.iter().enumerate() {
        if parameter.position as usize != position {
            return malformed("structural block parameters require dense positions");
        }
        let expected_kind = StructuralPlaceKind::BlockParameter {
            block: block.id,
            position: parameter.position,
        };
        if !machine
            .structural_place(parameter.place)
            .is_some_and(|place| place.kind == expected_kind)
        {
            return malformed("structural block parameter place disagrees with its declaration");
        }
    }
    Ok(())
}

fn validate_block_parameter_places(machine: &TerminalMachine) -> Result<(), CodecError> {
    for place in &machine.structural_places {
        if let StructuralPlaceKind::BlockParameter { block, position } = place.kind {
            let parameter = machine
                .block(&block)
                .and_then(|candidate| candidate.structural_parameters.get(position as usize));
            if !parameter.is_some_and(|parameter| parameter.place == place.id) {
                return malformed("structural block place has no matching parameter");
            }
        }
    }
    Ok(())
}

fn validate_parameter_places(machine: &TerminalMachine) -> Result<(), CodecError> {
    for parameter in &machine.structural_parameters {
        let Some(place) = machine.structural_place(parameter.place) else {
            return malformed("structural parameter has no declared structural place");
        };
        if place.kind
            != (StructuralPlaceKind::Parameter {
                position: parameter.position,
            })
        {
            return malformed("structural parameter place kind disagrees with its signature");
        }
    }
    Ok(())
}

fn validate_entry_claims(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    machine: &TerminalMachine,
) -> Result<(), CodecError> {
    let types = analyses.types();
    for claim in &machine.entry_claims {
        let Some(parameter) = machine.signature_structural_parameter(claim.input) else {
            return malformed("entry claim is not bound to a structural parameter");
        };
        if parameter.multiplicity == StructuralMultiplicity::Unrestricted {
            return malformed("entry claim cannot bind an unrestricted parameter");
        }
        super::super::validate_structural_path_in(
            analyses,
            parameter.structural_type,
            &claim.path,
        )?;
    }
    for (index, claim) in machine.block_entry_claims.iter().enumerate() {
        let Some(parameter) = machine
            .block_structural_parameters()
            .find(|parameter| parameter.place == claim.input)
        else {
            return malformed("block entry claim is not bound to a block parameter");
        };
        if parameter.access != StructuralAccess::Owned
            || parameter.multiplicity == StructuralMultiplicity::Unrestricted
        {
            return malformed("block entry claim requires an owned affine or linear parameter");
        }
        super::super::validate_structural_path_in(
            analyses,
            parameter.structural_type,
            &claim.path,
        )?;
        terminal_semantics::static_projection_tip(types, parameter.structural_type, &claim.path)
            .ok_or(CodecError::MalformedStructuralFoundation(
                "block entry claim path is not static owned storage",
            ))?;
        if machine.block_entry_claims.len() <= 16 {
            for previous in &machine.block_entry_claims[..index] {
                if previous.input != claim.input {
                    continue;
                }
                if previous.path.starts_with(&claim.path) || claim.path.starts_with(&previous.path)
                {
                    return malformed("block entry claims overlap a parameter path");
                }
            }
        }
    }
    if machine.block_entry_claims.len() > 16 {
        let mut entries: Vec<(
            semantic_vocabulary::PlaceId,
            &[terminal_psi::StructuralPathSegment],
        )> = machine
            .block_entry_claims
            .iter()
            .map(|claim| (claim.input, claim.path.as_slice()))
            .collect();
        entries.sort_unstable();
        if entries
            .windows(2)
            .any(|pair| pair[0].0 == pair[1].0 && pair[1].1.starts_with(pair[0].1))
        {
            return malformed("block entry claims overlap a parameter path");
        }
    }
    Ok(())
}

fn validate_loan_completions(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    machine: &TerminalMachine,
) -> Result<(), CodecError> {
    for completion in &machine.loan_completions {
        let operation = machine.operation(completion.operation).ok_or(
            CodecError::MalformedStructuralFoundation("loan completion has no call operation"),
        )?;
        if !matches!(
            &operation.kind,
            call_structural_argument_variants!(_arguments)
        ) {
            return malformed("loan completion is not a structural call");
        }
        let root = structural_place_type(machine, completion.place).ok_or(
            CodecError::MalformedStructuralFoundation("loan completion has no owned home"),
        )?;
        if machine
            .structural_parameter(completion.place)
            .is_some_and(|parameter| parameter.access != StructuralAccess::Owned)
        {
            return malformed("loan completion cannot own borrowed ingress");
        }
        validate_owned_completion_path(analyses, root, &completion.path)?;
        for claim in &completion.claims {
            if !claim.path.starts_with(&completion.path) {
                return malformed("loan completion claim lies outside its returned region");
            }
            validate_owned_completion_path(analyses, root, &claim.path)?;
        }
    }
    Ok(())
}

fn validate_owned_completion_path(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    root: semantic_vocabulary::StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Result<(), CodecError> {
    let mut has_fixed_index = false;
    for segment in path {
        match segment {
            StructuralPathSegment::Case(_) | StructuralPathSegment::Field(_) => {}
            StructuralPathSegment::FixedIndex(_) => has_fixed_index = true,
            StructuralPathSegment::AllElements
            | StructuralPathSegment::FixedRange { .. }
            | StructuralPathSegment::RuntimeIndex { .. }
            | StructuralPathSegment::RepresentationView { .. }
            | StructuralPathSegment::Referent => {
                return malformed("loan completion path must retain a static owned subtree");
            }
        }
    }
    if has_fixed_index {
        for (position, segment) in path.iter().enumerate() {
            if !matches!(segment, StructuralPathSegment::FixedIndex(_)) {
                continue;
            }
            let parent = runtime_structural_path_tip(analyses.types(), root, &path[..position]);
            if !parent.is_some_and(|declaration| {
                matches!(
                    declaration.shape,
                    StructuralTypeShape::FixedArray { .. }
                        | StructuralTypeShape::ByteSequence(
                            ByteSequenceCarrier::BoundedOwned { .. }
                        )
                )
            }) {
                return malformed("loan completion index must select inline owned storage");
            }
        }
    }
    super::super::validate_structural_path_in(analyses, root, path)?;
    Ok(())
}

fn validate_operation_result_places(machine: &TerminalMachine) -> Result<(), CodecError> {
    if !machine
        .structural_places
        .iter()
        .any(|place| matches!(place.kind, StructuralPlaceKind::OperationResult { .. }))
    {
        return Ok(());
    }
    let mut operations: Vec<_> = machine
        .operations()
        .map(|operation| (operation.id, operation))
        .collect();
    if !operations.is_sorted_by_key(|(id, _)| *id) {
        operations.sort_unstable_by_key(|(id, _)| *id);
    }
    for place in &machine.structural_places {
        let StructuralPlaceKind::OperationResult {
            producer,
            structural_type,
        } = place.kind
        else {
            continue;
        };
        // Operation IDs are usually dense and 1-based; probe `producer - 1` directly (and
        // verify it is the first occurrence) before falling back to binary search.
        let index = if let Some(&(first_id, _)) = operations.first() {
            let last_index = operations.len() - 1;
            if producer < first_id || producer > operations[last_index].0 {
                operations.len()
            } else if producer == first_id {
                0
            } else if last_index == 1 {
                1
            } else if let Some(slot) = producer
                .get()
                .checked_sub(1)
                .and_then(|slot| usize::try_from(slot).ok())
                && operations.get(slot).is_some_and(|&(id, _)| id == producer)
                && (slot == 0 || operations[slot - 1].0 != producer)
            {
                slot
            } else {
                1 + operations[1..].partition_point(|(id, _)| *id < producer)
            }
        } else {
            0
        };
        let Some((found_id, operation)) = operations.get(index) else {
            return malformed("structural operation-result place has no producer");
        };
        if *found_id != producer {
            return malformed("structural operation-result place has no producer");
        }
        if operations
            .get(index + 1)
            .is_some_and(|(next_id, _)| *next_id == producer)
        {
            return malformed("structural operation-result place has duplicate producers");
        }
        let Some(result) = operation.result.structural() else {
            return malformed(
                "structural operation-result place producer has no structural result",
            );
        };
        if result.place != place.id || result.structural_type != structural_type {
            return malformed("structural operation-result place disagrees with its producer");
        }
    }
    Ok(())
}

fn machine_has_canonical_ids(machine: &TerminalMachine) -> bool {
    if !machine
        .structural_places
        .windows(2)
        .all(|pair| pair[0].id < pair[1].id)
        || !machine
            .blocks
            .windows(2)
            .all(|pair| pair[0].id < pair[1].id)
    {
        return false;
    }
    let mut previous_operation: Option<semantic_vocabulary::OperationId> = None;
    for block in &machine.blocks {
        for operation in &block.operations {
            if previous_operation.is_some_and(|previous| previous >= operation.id) {
                return false;
            }
            previous_operation = Some(operation.id);
        }
    }
    true
}

fn validate_partial_affine_discard_actions(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    actions: &[TerminalAffineCleanupAction],
    canonical_ids: bool,
) -> Result<(), CodecError> {
    if actions.is_empty() {
        return Ok(());
    }
    for action in actions {
        let TerminalAffineCleanupAction::DiscardResidual(discard) = action else {
            continue;
        };
        let root_type =
            if let Some(parameter) = machine.signature_structural_parameter(discard.place) {
                if !matches!(
                    parameter.multiplicity,
                    StructuralMultiplicity::Affine | StructuralMultiplicity::Linear
                ) || parameter.access != StructuralAccess::Owned
                {
                    return malformed("affine region cleanup does not name an owned custody root");
                }
                Some(parameter.structural_type)
            } else if is_owned_cleanup_operation_result(machine, discard.place, canonical_ids) {
                structural_place_type(machine, discard.place)
            } else {
                let block_parameter = machine.structural_place(discard.place).and_then(
                    |declaration| match declaration.kind {
                        StructuralPlaceKind::BlockParameter { block, position } => machine
                            .block(&block)?
                            .structural_parameters
                            .get(position as usize)
                            .filter(|parameter| {
                                parameter.place == discard.place && parameter.position == position
                            }),
                        StructuralPlaceKind::Parameter { .. }
                        | StructuralPlaceKind::Result
                        | StructuralPlaceKind::OperationResult { .. }
                        | StructuralPlaceKind::ByteSequenceLiteral { .. }
                        | StructuralPlaceKind::ProviderAttachment { .. }
                        | StructuralPlaceKind::TrivialAffineLocal { .. } => None,
                    },
                );
                let Some(parameter) = block_parameter else {
                    return malformed("affine region cleanup does not name an owned custody root");
                };
                if !matches!(
                    parameter.multiplicity,
                    StructuralMultiplicity::Affine | StructuralMultiplicity::Linear
                ) || parameter.access != StructuralAccess::Owned
                {
                    return malformed("affine region cleanup does not name an owned custody root");
                }
                Some(parameter.structural_type)
            };
        if actions.iter().any(|candidate| {
            matches!(candidate, TerminalAffineCleanupAction::DiscardRoot(place) if *place == discard.place)
        }) {
            return malformed("affine region cleanup overlaps a whole-root discard");
        }
        let Some(root_type) = root_type else {
            return malformed("partial affine cleanup has no exact structural root type");
        };
        if super::super::validate_structural_path_in(analyses, root_type, &discard.path)?
            != discard.structural_type
        {
            return malformed("partial affine cleanup leaf type does not match its path");
        }
    }
    Ok(())
}

fn validate_partial_affine_discards(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    block: &Block,
    canonical_ids: bool,
) -> Result<(), CodecError> {
    match &block.terminator {
        Terminator::Jump {
            cleanup_actions, ..
        }
        | Terminator::Return {
            cleanup_actions, ..
        }
        | Terminator::ReturnUnit {
            cleanup_actions, ..
        }
        | Terminator::ReturnStructural {
            cleanup_actions, ..
        } => validate_partial_affine_discard_actions(
            analyses,
            machine,
            cleanup_actions,
            canonical_ids,
        ),
        Terminator::Conditional {
            when_true,
            when_false,
            ..
        } => {
            validate_partial_affine_discard_actions(
                analyses,
                machine,
                &when_true.cleanup_actions,
                canonical_ids,
            )?;
            validate_partial_affine_discard_actions(
                analyses,
                machine,
                &when_false.cleanup_actions,
                canonical_ids,
            )
        }
        Terminator::StructuralCase { cases, .. } => {
            for edge in cases {
                validate_partial_affine_discard_actions(
                    analyses,
                    machine,
                    &edge.cleanup_actions,
                    canonical_ids,
                )?;
            }
            Ok(())
        }
        Terminator::EliminateEmpty { .. }
        | Terminator::InvokeNoNormal { .. }
        | Terminator::ExternalCompletion { .. }
        | Terminator::Crash { .. }
        | Terminator::PrivilegeExit { .. } => Ok(()),
    }
}

#[cfg(test)]
mod normal_return_shape_tests {
    use super::*;
    use semantic_vocabulary::{
        EdgeId, IntegerSign, IntegerType, MachineId, PlaceId, Proposition, ScalarType,
        StructuralTypeId, ValueId,
    };
    use terminal_psi::{
        StructuralParameterDeclaration, StructuralPlaceDeclaration, StructuralRecordStorage,
        StructuralResultDeclaration, StructuralTypeDeclaration, TerminalIdentityIndex,
        TerminalMachineResult, ValueDeclaration,
    };
    use terminal_semantics::inhabitation::{Inhabitation, TerminalContracts};

    fn scalar(raw: u64, scalar_type: ScalarType) -> ValueDeclaration {
        ValueDeclaration {
            id: ValueId::new(raw).unwrap(),
            scalar_type,
            qualifications: Default::default(),
        }
    }

    fn record(raw: u64, empty: bool) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id: StructuralTypeId::new(raw).unwrap(),
            identity: TerminalIdentityIndex::ABSENT,
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::Record {
                fields: Vec::new(),
                storage: StructuralRecordStorage::Packed,
            },
            scalar_restriction: None,
            requires: if empty {
                vec![Proposition::Falsehood]
            } else {
                Vec::new()
            },
        }
    }

    fn machine() -> TerminalMachine {
        crate::semantic_module::entry_tests::unit_machine(MachineId::new(1).unwrap())
    }

    fn return_record(machine: &mut TerminalMachine, structural_type: StructuralTypeId) {
        let place = PlaceId::new(1).unwrap();
        machine
            .structural_parameters
            .push(StructuralParameterDeclaration {
                place,
                position: 0,
                structural_type,
                access: StructuralAccess::Owned,
                multiplicity: StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
                additional_input_qualifications: Vec::new(),
            });
        machine.structural_places.push(StructuralPlaceDeclaration {
            id: place,
            kind: StructuralPlaceKind::Parameter { position: 0 },
        });
        machine.blocks[0].terminator = Terminator::ReturnStructural {
            edge: EdgeId::new(1).unwrap(),
            source: place,
            returned_claims: Vec::new(),
            cleanup_actions: Vec::new(),
        };
    }

    fn structural_result(structural_type: StructuralTypeId) -> TerminalMachineResult {
        TerminalMachineResult::Structural(StructuralResultDeclaration {
            place: PlaceId::new(2).unwrap(),
            structural_type,
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
            reference_sources: Vec::new(),
        })
    }

    #[test]
    fn normal_returns_match_actual_unit_and_scalar_sources() {
        let query = Inhabitation::prepare(&TerminalContracts::new([])).unwrap();
        let mut machine = machine();
        validate_normal_return_shapes(&machine, &query).unwrap();
        machine.result = TerminalMachineResult::Scalar(scalar(2, ScalarType::Boolean));
        assert!(validate_normal_return_shapes(&machine, &query).is_err());
        machine.parameters.push(scalar(1, ScalarType::Boolean));
        machine.blocks[0].terminator = Terminator::Return {
            edge: EdgeId::new(1).unwrap(),
            value: ValueId::new(1).unwrap(),
            cleanup_actions: Vec::new(),
        };
        validate_normal_return_shapes(&machine, &query).unwrap();
        machine.result = TerminalMachineResult::Unit;
        assert!(validate_normal_return_shapes(&machine, &query).is_err());
        machine.result = TerminalMachineResult::Scalar(scalar(
            2,
            ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap()),
        ));
        assert!(validate_normal_return_shapes(&machine, &query).is_err());
        machine.parameters.clear();
        machine.result = TerminalMachineResult::Scalar(scalar(1, ScalarType::Boolean));
        // Neither the result placeholder nor an erased proof input is an
        // executable scalar, even when its identity and type agree.
        assert!(validate_normal_return_shapes(&machine, &query).is_err());
        machine
            .erased_scalar_formals
            .push(scalar(1, ScalarType::Boolean));
        assert!(validate_normal_return_shapes(&machine, &query).is_err());
    }

    #[test]
    fn only_the_actual_owned_empty_source_can_cross_return_kinds() {
        let types = [record(1, true), record(2, false)];
        let query = Inhabitation::prepare(&TerminalContracts::new(&types)).unwrap();
        let mut machine = machine();
        return_record(&mut machine, types[0].id);
        for result in [
            TerminalMachineResult::Unit,
            TerminalMachineResult::Scalar(scalar(1, ScalarType::Boolean)),
            structural_result(types[1].id),
        ] {
            machine.result = result;
            validate_normal_return_shapes(&machine, &query).unwrap();
        }
        machine.structural_parameters[0].access = StructuralAccess::SharedBorrow;
        assert!(validate_normal_return_shapes(&machine, &query).is_err());
        machine.structural_parameters[0].access = StructuralAccess::Owned;
        machine.result = TerminalMachineResult::Scalar(scalar(1, ScalarType::Boolean));
        machine.structural_parameters[0].structural_type = types[1].id;
        // An unrelated empty declaration grants no authority to return
        // this inhabited record under a scalar result header.
        assert!(validate_normal_return_shapes(&machine, &query).is_err());
        machine.structural_parameters[0].structural_type = types[0].id;
        machine.structural_places.clear();
        assert!(validate_normal_return_shapes(&machine, &query).is_err());
    }

    #[test]
    fn ordinary_structural_returns_require_the_declared_carrier() {
        let types = [record(1, false), record(2, false)];
        let query = Inhabitation::prepare(&TerminalContracts::new(&types)).unwrap();
        let mut machine = machine();
        return_record(&mut machine, types[0].id);
        machine.result = structural_result(types[0].id);
        validate_normal_return_shapes(&machine, &query).unwrap();
        machine.result = structural_result(types[1].id);
        assert!(validate_normal_return_shapes(&machine, &query).is_err());
        machine.structural_places[0].kind = StructuralPlaceKind::Result;
        assert!(validate_normal_return_shapes(&machine, &query).is_err());
    }

    #[test]
    fn rejects_malformed_partial_affine_discard_on_return_terminators() {
        let mut module = TerminalModule::declarations();
        let record_type = record(1, false);
        module.types.structural_types.push(record_type.clone());
        let shared_place = PlaceId::new(1).unwrap();
        let bad_discard = vec![TerminalAffineCleanupAction::DiscardResidual(
            terminal_psi::StructuralAffineDiscard {
                place: shared_place,
                path: Vec::new(),
                structural_type: record_type.id,
            },
        )];
        let mut machine = machine();
        machine
            .structural_parameters
            .push(StructuralParameterDeclaration {
                place: shared_place,
                position: 0,
                structural_type: record_type.id,
                multiplicity: StructuralMultiplicity::Affine,
                access: StructuralAccess::SharedBorrow,
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
                additional_input_qualifications: Vec::new(),
            });
        let analyses = terminal_semantics::ModuleAnalyses::new(&module).unwrap();
        for terminator in [
            Terminator::ReturnUnit {
                edge: EdgeId::new(1).unwrap(),
                cleanup_actions: bad_discard.clone(),
            },
            Terminator::Return {
                edge: EdgeId::new(1).unwrap(),
                value: ValueId::new(1).unwrap(),
                cleanup_actions: bad_discard.clone(),
            },
            Terminator::ReturnStructural {
                edge: EdgeId::new(1).unwrap(),
                source: shared_place,
                returned_claims: Vec::new(),
                cleanup_actions: bad_discard,
            },
        ] {
            machine.blocks[0].terminator = terminator;
            assert_eq!(
                validate_partial_affine_discards(&analyses, &machine, &machine.blocks[0], false),
                malformed("affine region cleanup does not name an owned custody root")
            );
        }
    }
}
