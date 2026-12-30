// Checked machine declarations, operational envelopes, acyclic private
// termination fixed-point, transitive service reach, and callback plans.

use super::*;

pub(super) fn publish_envelopes_and_reach(
    context: &mut SideTableContext<'_>,
    projected_record_invocations: &[(
        MachineId,
        Checked<Vec<terminal_psi::TerminalCallableInvocation>>,
    )],
    written_callback_binders: &[(MachineId, std::sync::Arc<[u32]>)],
    signatures: &arena::IdTable<MachineId, crate::body::Signature>,
    activation_steps: &[(semantic_vocabulary::BoundaryMachineId, MachineId)],
    elaboration: &mut Elaboration,
) -> Checked<(
    arena::IdTable<MachineId, Option<terminal_psi::TerminalMachineEnvelope>>,
    std::collections::VecDeque<CallbackPlan>,
)> {
    // Populate per-machine checked declarations and operational envelopes so Stage 06
    // (`effects/ceilings.rs` and `psi/semantics/invocations/callable_envelopes.rs`)
    // verifies every lowered machine's operational contract.
    // Derive termination for private machines whose CFG is acyclic and whose
    // direct callees all terminate (least fixed point, matching legacy `envelopes.rs`).
    let mut planned_conformance_items: arena::FlatFnvMap<(u32, u32), ()> = arena::FlatFnvMap::new();
    for candidate in &context.machine_plans {
        if let Some(conf_item) = candidate.source.conformance() {
            planned_conformance_items.insert((conf_item.arena_index(), conf_item.generation()), ());
        }
    }
    // Fuse CFG acyclicity, direct-call checking, direct callee extraction,
    // inferred service collection, open-conformance checking, invocation
    // extraction, and initial progress-premise lowering into one parallel pass
    // over `signatures` + `elaboration.module.machines`.
    let machine_count = elaboration.module.machines.len();
    let signature_count = signatures.len();
    let mut inferred_service_machines = arena::IdSet::new();
    for plan in &context.machine_plans {
        if matches!(plan.source, self::context::MachineSource::Item(_))
            && let Some(decl) = context.machine_decl(plan.source)
            && !decl.bodyless
            && !decl.boundary
            && decl.service_reaches.is_empty()
            && decl.service_reach_keyword_source_spans.is_empty()
        {
            inferred_service_machines.insert(plan.machine_id);
        }
    }
    struct FusedEnvelopeScan {
        machine_id: MachineId,
        machine_slot: Option<usize>,
        initial_terminates: bool,
        private_terminating_candidate: bool,
        direct_callees: Vec<MachineId>,
        inferred_services: Vec<semantic_vocabulary::ServiceId>,
        invocations: Vec<terminal_psi::TerminalCallableInvocation>,
        needs_authored_invocations: bool,
        infer_entries: bool,
        infer_parameters: bool,
        suspends: bool,
        blocks: bool,
        initial_premises: Option<Vec<terminal_psi::TerminalCallableTerminationPremise>>,
    }
    let context_ref: &SideTableContext<'_> = &*context;
    let scan_one_signature = |sig_slot: usize| -> Checked<FusedEnvelopeScan> {
        let context = context_ref;
        let machine_id = MachineId::new(sig_slot as u64 + 1).expect("dense signature identity");
        let signature = signatures
            .get(machine_id)
            .expect("signature slot within IdTable bounds");
        let machine_slot = elaboration.module.machine_position(machine_id);
        let machine_row = machine_slot.map(|slot| &elaboration.module.machines[slot]);
        let initial_terminates = machine_row.is_some_and(|machine| {
            machine.contract.termination == semantic_vocabulary::Termination::Terminates
        });
        let suspends = machine_row.map_or_else(
            || signature.operational.suspension.unwrap_or(false),
            |machine| machine.published_may_suspend,
        );
        let blocks = machine_row.map_or_else(
            || signature.operational.blocking.unwrap_or(false),
            |machine| machine.published_may_block,
        );
        let initial_premises = if initial_terminates {
            let contract = &machine_row
                .ok_or_else(|| {
                    Unserved::Machine("missing termination contract").at_machine(machine_id)
                })?
                .contract;
            Some(
                terminal_semantics::callable_envelopes::contract_progress_premises(
                    &contract.parameter_order,
                    &contract.structural_parameters,
                    &contract.termination_premises,
                )
                .map_err(|detail| Unserved::Contract(detail).at_machine(machine_id))?,
            )
        } else {
            None
        };
        let mut invocations = Vec::new();
        let mut needs_authored_invocations = false;
        let mut infer_entries = false;
        let mut infer_parameters = false;
        let mut eligible_private_decl = false;
        if let Some(plan) = context.machine_plan(machine_id)
            && let Some(machine_decl) = context.machine_decl(plan.source)
        {
            eligible_private_decl = !initial_terminates
                && !machine_decl.is_public
                && !machine_decl.bodyless
                && !machine_decl.boundary
                && machine_decl.terminates_guarantee;
            if !machine_decl.service_reach_keyword_source_spans.is_empty() {
                let open_conformance = context
                    .syntax
                    .items
                    .type_parameters(machine_decl.type_parameters)
                    .iter()
                    .enumerate()
                    .any(|(ordinal, param)| {
                        let syntax_trees::item::TypeParameterKind::Const { type_reference } =
                            param.kind
                        else {
                            return false;
                        };
                        if !type_reference.is_valid() {
                            return false;
                        }
                        let Some(owner) = context
                            .resolved
                            .type_symbol(context.dense_index, type_reference)
                        else {
                            return false;
                        };
                        let Some(trait_handle) = context.item_for_symbol(owner.raw()) else {
                            return false;
                        };
                        let syntax_trees::item::Item::Trait(trait_def) =
                            context.syntax.items.item(trait_handle)
                        else {
                            return false;
                        };
                        if trait_def.machines.is_empty()
                            && trait_def.parents.is_empty()
                            && trait_def.refines.is_none()
                        {
                            return false;
                        }
                        let Some(&argument) = context.plan_type_args(plan).get(ordinal) else {
                            return true;
                        };
                        if context.static_machine_source(argument).is_some() {
                            return false;
                        }
                        let Some(item) = context.service_implementation(argument, type_reference)
                        else {
                            return true;
                        };
                        let syntax_trees::item::Item::Conformance(record) =
                            context.syntax.root_item(item)
                        else {
                            return true;
                        };
                        let conf_symbol = context
                            .resolved
                            .item_symbol(context.dense_index, item)
                            .map(symbol_resolved_trees::side_table::SymbolId::raw);
                        let has_planned_member = planned_conformance_items
                            .contains_key((item.arena_index(), item.generation()))
                            || conf_symbol.is_some_and(|conf_sym| {
                                context
                                    .syntax
                                    .items
                                    .conformance_members(record.members)
                                    .iter()
                                    .enumerate()
                                    .any(|(ord, member)| {
                                        matches!(
                                            member,
                                            syntax_trees::item::ConformanceMember::Selection { .. }
                                        ) && context
                                            .resolved
                                            .conformance_member_symbol(conf_sym, ord)
                                            .and_then(|ms| context.resolved.selected_machine(ms))
                                            .is_some()
                                    })
                            });
                        !record.type_parameters.is_empty()
                            || !context.conformance_satisfies_trait(item, owner)
                            || !has_planned_member
                    });
                if open_conformance {
                    return Err(Unserved::Contract(
                        "open conformance evidence service reach under finite generic ceiling",
                    )
                    .at_machine(machine_id));
                }
            }
            infer_entries = machine_decl.invokes.is_empty() && !machine_decl.bodyless;
            infer_parameters = infer_entries
                && !machine_decl.boundary
                && matches!(plan.source, self::context::MachineSource::Item(_));
            if !machine_decl.invokes.is_empty() {
                needs_authored_invocations = true;
            } else if infer_parameters
                && signature
                    .parameters
                    .iter()
                    .any(|ty| matches!(ty, crate::ValueType::Record(..)))
                && let Ok(position) =
                    projected_record_invocations.binary_search_by_key(&machine_id, |(id, _)| *id)
            {
                match &projected_record_invocations[position].1 {
                    Ok(projected) => invocations.extend(projected.iter().cloned()),
                    Err(error) => return Err(error.clone()),
                }
            }
        }
        let need_service_callees = inferred_service_machines.contains(machine_id);
        let mut private_terminating_candidate = false;
        let mut direct_callees = Vec::new();
        let mut inferred_services = Vec::new();
        if let Some(machine) = machine_row {
            let need_inferred_services = machine.declared_service_reach.is_none();
            let need_body_scan =
                eligible_private_decl || need_service_callees || need_inferred_services;
            if eligible_private_decl && !need_inferred_services && machine.blocks.len() <= 1 {
                if machine_cfg_is_acyclic(machine) && machine_has_only_direct_calls(machine) {
                    private_terminating_candidate = true;
                    direct_callees.extend(machine_direct_callees(machine));
                    if direct_callees.len() > 1 {
                        direct_callees.sort_unstable();
                        direct_callees.dedup();
                    }
                } else if need_service_callees {
                    direct_callees.extend(machine_direct_callees(machine));
                    if direct_callees.len() > 1 {
                        direct_callees.sort_unstable();
                        direct_callees.dedup();
                    }
                }
            } else if need_body_scan {
                let mut only_direct_calls = true;
                for block in &machine.blocks {
                    if matches!(
                        block.terminator,
                        terminal_psi::Terminator::ExternalCompletion { .. }
                    ) {
                        only_direct_calls = false;
                    }
                    if let terminal_psi::Terminator::InvokeNoNormal { callee, .. } =
                        &block.terminator
                        && (eligible_private_decl || need_service_callees)
                    {
                        direct_callees.push(*callee);
                    }
                    if need_inferred_services
                        && let terminal_psi::Terminator::PrivilegeExit {
                            machine_control,
                            interrupt_control,
                            ..
                        } = &block.terminator
                    {
                        inferred_services.push(*machine_control);
                        inferred_services.push(*interrupt_control);
                    }
                    for operation in &block.operations {
                        if eligible_private_decl || need_service_callees {
                            if matches!(
                                operation.kind,
                                terminal_psi::OperationKind::BoundaryCall { .. }
                                    | terminal_psi::OperationKind::CallMachine { .. }
                            ) {
                                only_direct_calls = false;
                            }
                            if let Some(callee) = operation.kind.direct_callee() {
                                direct_callees.push(callee);
                            }
                        }
                        if need_inferred_services {
                            match operation.kind {
                                terminal_psi::OperationKind::PortWrite { service, .. }
                                | terminal_psi::OperationKind::GlobalDescriptorTable {
                                    service,
                                    ..
                                } => inferred_services.push(service),
                                terminal_psi::OperationKind::RegisterAccess {
                                    service: Some(service),
                                    ..
                                } => inferred_services.push(service),
                                terminal_psi::OperationKind::CpuSupports { .. }
                                | terminal_psi::OperationKind::ActivateTaskRegister { .. }
                                | terminal_psi::OperationKind::PackedIntegerUnary { .. }
                                | terminal_psi::OperationKind::PackedIntegerBinary { .. }
                                | terminal_psi::OperationKind::PackedIntegerTernary { .. }
                                | terminal_psi::OperationKind::PackedFloatUnary { .. }
                                | terminal_psi::OperationKind::PackedFloatBinary { .. }
                                | terminal_psi::OperationKind::PackedFloatTernary { .. }
                                | terminal_psi::OperationKind::ReadTaskRegister { .. }
                                | terminal_psi::OperationKind::ReloadSegmentDescriptors { .. }
                                | terminal_psi::OperationKind::ReadSegmentSelector { .. }
                                | terminal_psi::OperationKind::ReadScalarApplication { .. }
                                | terminal_psi::OperationKind::EstablishNativeCodeLayout { .. }
                                | terminal_psi::OperationKind::MachineAddress { .. }
                                | terminal_psi::OperationKind::BorrowAt { .. }
                                | terminal_psi::OperationKind::UpgradeMutability { .. }
                                | terminal_psi::OperationKind::StorageAddress { .. }
                                | terminal_psi::OperationKind::StorageAlignment { .. }
                                | terminal_psi::OperationKind::FixedArrayLength { .. }
                                | terminal_psi::OperationKind::FxState { .. }
                                | terminal_psi::OperationKind::EstablishAccessReference { .. }
                                | terminal_psi::OperationKind::EstablishReference { .. }
                                | terminal_psi::OperationKind::ReleaseReference { .. }
                                | terminal_psi::OperationKind::EstablishScalarArray { .. }
                                | terminal_psi::OperationKind::EstablishActivationClaim { .. }
                                | terminal_psi::OperationKind::ReleaseActivationClaim { .. }
                                | terminal_psi::OperationKind::SplitActivationClaim { .. }
                                | terminal_psi::OperationKind::MergeActivationClaim { .. }
                                | terminal_psi::OperationKind::EstablishStructuralArray { .. }
                                | terminal_psi::OperationKind::EstablishZeroedStructural { .. }
                                | terminal_psi::OperationKind::EstablishStructuralLocal { .. }
                                | terminal_psi::OperationKind::EstablishPrimitiveLocal { .. }
                                | terminal_psi::OperationKind::PrimitiveScalarRead { .. }
                                | terminal_psi::OperationKind::StructuralByteSequenceFieldLength { .. }
                                | terminal_psi::OperationKind::StructuralByteSequenceFieldByteStore { .. }
                                | terminal_psi::OperationKind::WriteOnlyPrimitiveStore { .. }
                                | terminal_psi::OperationKind::ByteSequenceStore { .. }
                                | terminal_psi::OperationKind::StructuralByteSequenceFieldStore { .. }
                                | terminal_psi::OperationKind::StructuralByteViewFieldStore { .. }
                                | terminal_psi::OperationKind::StructuralByteSequenceFieldRead { .. }
                                | terminal_psi::OperationKind::StructuralScalarFieldStore { .. }
                                | terminal_psi::OperationKind::MoveStructuralField { .. }
                                | terminal_psi::OperationKind::StoreStructuralField { .. }
                                | terminal_psi::OperationKind::EstablishScalarCase { .. }
                                | terminal_psi::OperationKind::EstablishStructuralCase { .. }
                                | terminal_psi::OperationKind::StructuralCaseMembership { .. }
                                | terminal_psi::OperationKind::MoveStructuralValue { .. }
                                | terminal_psi::OperationKind::DecomposeStructuralValue { .. }
                                | terminal_psi::OperationKind::TransformContent { .. }
                                | terminal_psi::OperationKind::StructuralLeafCopy { .. }
                                | terminal_psi::OperationKind::StructuralCaseLeafCopy { .. }
                                | terminal_psi::OperationKind::EstablishByteSequenceConcatenation { .. }
                                | terminal_psi::OperationKind::EstablishByteSequenceLiteral { .. }
                                | terminal_psi::OperationKind::ByteSequenceLength { .. }
                                | terminal_psi::OperationKind::ByteSequenceRead { .. }
                                | terminal_psi::OperationKind::ByteSequenceWrite { .. }
                                | terminal_psi::OperationKind::ByteSequenceSubslice { .. }
                                | terminal_psi::OperationKind::ByteSequencePredicate { .. }
                                | terminal_psi::OperationKind::ByteSequenceEqual { .. }
                                | terminal_psi::OperationKind::EstablishElementView { .. }
                                | terminal_psi::OperationKind::EstablishMutableElementView { .. }
                                | terminal_psi::OperationKind::ElementViewLength { .. }
                                | terminal_psi::OperationKind::ElementViewRead { .. }
                                | terminal_psi::OperationKind::ElementViewSubslice { .. }
                                | terminal_psi::OperationKind::ElementViewFixedArray { .. }
                                | terminal_psi::OperationKind::ElementViewWrite { .. }
                                | terminal_psi::OperationKind::EstablishTrivialAffineLocal { .. }
                                | terminal_psi::OperationKind::EstablishRecord { .. }
                                | terminal_psi::OperationKind::SelectMachine { .. }
                                | terminal_psi::OperationKind::CallMachine { .. }
                                | terminal_psi::OperationKind::Call { .. }
                                | terminal_psi::OperationKind::CallUnit { .. }
                                | terminal_psi::OperationKind::CallStructuralScalar { .. }
                                | terminal_psi::OperationKind::CallStructural { .. }
                                | terminal_psi::OperationKind::CallStructuralWithScalarArguments { .. }
                                | terminal_psi::OperationKind::BoundaryCall { .. }
                                | terminal_psi::OperationKind::RegisterAccess { .. }
                                | terminal_psi::OperationKind::IntegerConstant { .. }
                                | terminal_psi::OperationKind::BooleanConstant { .. }
                                | terminal_psi::OperationKind::IeeeFloatConstant { .. }
                                | terminal_psi::OperationKind::FloatResultPolicy { .. }
                                | terminal_psi::OperationKind::IeeeFloatCompare { .. }
                                | terminal_psi::OperationKind::ScalarRepresentationView { .. }
                                | terminal_psi::OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                                | terminal_psi::OperationKind::BooleanStructuralField { .. }
                                | terminal_psi::OperationKind::ScalarStructuralField { .. }
                                | terminal_psi::OperationKind::BooleanNot { .. }
                                | terminal_psi::OperationKind::BooleanEqual { .. }
                                | terminal_psi::OperationKind::IntegerEqual { .. }
                                | terminal_psi::OperationKind::IntegerLessThan { .. }
                                | terminal_psi::OperationKind::IntegerLessOrEqual { .. }
                                | terminal_psi::OperationKind::IntegerBitwiseNot { .. }
                                | terminal_psi::OperationKind::IntegerBitOp { .. }
                                | terminal_psi::OperationKind::IntegerWiden { .. }
                                | terminal_psi::OperationKind::IntegerExactCast { .. }
                                | terminal_psi::OperationKind::IntegerBitwiseAnd { .. }
                                | terminal_psi::OperationKind::IntegerBitwiseOr { .. }
                                | terminal_psi::OperationKind::IntegerBitwiseXor { .. }
                                | terminal_psi::OperationKind::WrappingIntegerShiftLeft { .. }
                                | terminal_psi::OperationKind::WrappingIntegerShiftRight { .. }
                                | terminal_psi::OperationKind::ExactIntegerShiftLeft { .. }
                                | terminal_psi::OperationKind::ExactIntegerShiftRight { .. }
                                | terminal_psi::OperationKind::ExactIntegerAdd { .. }
                                | terminal_psi::OperationKind::ExactIntegerSubtract { .. }
                                | terminal_psi::OperationKind::ExactIntegerMultiply { .. }
                                | terminal_psi::OperationKind::ExactIntegerDivide { .. }
                                | terminal_psi::OperationKind::ExactIntegerRemainder { .. }
                                | terminal_psi::OperationKind::WrappingIntegerDivide { .. }
                                | terminal_psi::OperationKind::WrappingIntegerRemainder { .. }
                                | terminal_psi::OperationKind::SaturatingIntegerDivide { .. }
                                | terminal_psi::OperationKind::SaturatingIntegerRemainder { .. }
                                | terminal_psi::OperationKind::WrappingIntegerAdd { .. }
                                | terminal_psi::OperationKind::SaturatingIntegerAdd { .. }
                                | terminal_psi::OperationKind::WrappingIntegerSubtract { .. }
                                | terminal_psi::OperationKind::SaturatingIntegerSubtract { .. }
                                | terminal_psi::OperationKind::WrappingIntegerMultiply { .. }
                                | terminal_psi::OperationKind::SaturatingIntegerMultiply { .. }
                                | terminal_psi::OperationKind::TrappingInteger { .. }
                                | terminal_psi::OperationKind::AtomicAccess { .. }
                                | terminal_psi::OperationKind::AtomicFence { .. } => {}
                            }
                        }
                    }
                }
                if eligible_private_decl
                    && only_direct_calls
                    && machine_cfg_is_acyclic_linear(machine)
                {
                    private_terminating_candidate = true;
                }
                if direct_callees.len() > 1 {
                    direct_callees.sort_unstable();
                    direct_callees.dedup();
                }
                if inferred_services.len() > 1 {
                    inferred_services.sort_unstable();
                    inferred_services.dedup();
                }
            }
        }
        if invocations.len() > 1 {
            invocations.sort_unstable();
            invocations.dedup();
        }
        Ok(FusedEnvelopeScan {
            machine_id,
            machine_slot,
            initial_terminates,
            private_terminating_candidate,
            direct_callees,
            inferred_services,
            invocations,
            needs_authored_invocations,
            infer_entries,
            infer_parameters,
            suspends,
            blocks,
            initial_premises,
        })
    };
    let parallel_scan = signature_count >= 128 && worker_budget::current_workers() > 1;
    let scanned_results: Vec<Checked<FusedEnvelopeScan>> = if parallel_scan {
        use worker_budget::prelude::*;
        (0..signature_count)
            .into_par_iter()
            .map(scan_one_signature)
            .collect()
    } else {
        (0..signature_count).map(scan_one_signature).collect()
    };
    let mut scans = Vec::with_capacity(signature_count);
    for result in scanned_results {
        let mut scan = result?;
        if scan.needs_authored_invocations
            && let Some(plan) = context.machine_plan(scan.machine_id).copied()
            && let Some(machine_decl) = context.machine_decl(plan.source)
        {
            let signature = signatures
                .get(scan.machine_id)
                .expect("signature present for authored invokes scan");
            let parameters = context
                .machine_state(plan.source, plan.state_index)
                .map(|state| state.parameters);
            let invokes = machine_decl.invokes;
            let entries = parameters
                .and_then(|parameters| context.authored_invocations(invokes, parameters))
                .ok_or_else(|| {
                    Unserved::Contract("synchronous service invocation entry in invokes clause")
                        .at_machine(scan.machine_id)
                })?;
            scan.invocations
                .extend(context.parameter_invocations(&signature.parameters, entries.parameters));
            scan.invocations.extend(
                entries
                    .services
                    .into_iter()
                    .map(terminal_psi::TerminalCallableInvocation::Service),
            );
            if scan.invocations.len() > 1 {
                scan.invocations.sort_unstable();
                scan.invocations.dedup();
            }
        }
        scans.push(scan);
    }

    let mut derived_terminates = arena::IdSet::new();
    let mut private_flags = vec![false; machine_count];
    let mut slot_scan_index = vec![usize::MAX; machine_count];
    for (scan_idx, scan) in scans.iter().enumerate() {
        if scan.initial_terminates {
            derived_terminates.insert(scan.machine_id);
        }
        if let Some(slot) = scan.machine_slot {
            slot_scan_index[slot] = scan_idx;
            if scan.private_terminating_candidate {
                private_flags[slot] = true;
            }
        }
    }
    let mut remaining_deps = vec![0u32; machine_count];
    let mut reverse_counts = vec![0u32; machine_count];
    let mut dep_edges: Vec<(u32, u32)> = Vec::new();
    let mut seen_dep = arena::EpochMarks::new(machine_count);
    for slot in 0..machine_count {
        if !private_flags[slot] {
            continue;
        }
        let scan_idx = slot_scan_index[slot];
        if scan_idx == usize::MAX {
            continue;
        }
        let machine_id = elaboration.module.machines[slot].id;
        seen_dep.clear();
        let mut self_call = false;
        let mut missing = 0u32;
        for &callee_id in &scans[scan_idx].direct_callees {
            if callee_id == machine_id {
                self_call = true;
                break;
            }
            if derived_terminates.contains(callee_id) {
                continue;
            }
            let Some(callee_slot) = elaboration.module.machine_position(callee_id) else {
                self_call = true;
                break;
            };
            if !private_flags[callee_slot] {
                self_call = true;
                break;
            }
            if seen_dep.mark(callee_slot as u32) {
                missing += 1;
                reverse_counts[callee_slot] += 1;
                dep_edges.push((callee_slot as u32, slot as u32));
            }
        }
        if self_call {
            private_flags[slot] = false;
            remaining_deps[slot] = u32::MAX;
        } else {
            remaining_deps[slot] = missing;
        }
    }
    let mut reverse_offsets = vec![0u32; machine_count + 1];
    for slot in 0..machine_count {
        reverse_offsets[slot + 1] = reverse_offsets[slot] + reverse_counts[slot];
    }
    let mut reverse_edges = vec![0u32; reverse_offsets[machine_count] as usize];
    let mut write_cursor = reverse_offsets[..machine_count].to_vec();
    for (callee_slot, caller_slot) in dep_edges {
        let cursor = write_cursor[callee_slot as usize] as usize;
        write_cursor[callee_slot as usize] += 1;
        reverse_edges[cursor] = caller_slot;
    }
    let mut term_worklist: Vec<usize> = (0..machine_count)
        .filter(|&slot| private_flags[slot] && remaining_deps[slot] == 0)
        .collect();
    while let Some(slot) = term_worklist.pop() {
        let id = elaboration.module.machines[slot].id;
        if derived_terminates.contains(id) {
            continue;
        }
        derived_terminates.insert(id);
        let start = reverse_offsets[slot] as usize;
        let end = reverse_offsets[slot + 1] as usize;
        for &caller_slot_u32 in &reverse_edges[start..end] {
            let caller_slot = caller_slot_u32 as usize;
            if private_flags[caller_slot]
                && remaining_deps[caller_slot] > 0
                && remaining_deps[caller_slot] != u32::MAX
            {
                remaining_deps[caller_slot] -= 1;
                if remaining_deps[caller_slot] == 0 {
                    term_worklist.push(caller_slot);
                }
            }
        }
    }

    let mut machine_envelopes = arena::IdTable::<MachineId, _>::default();
    let mut derived_invokes_machines = arena::IdSet::new();
    let mut inferred_callable_parameters = arena::IdSet::new();
    for scan in &mut scans {
        let machine_id = scan.machine_id;
        if scan.infer_entries {
            derived_invokes_machines.insert(machine_id);
        }
        if scan.infer_parameters {
            inferred_callable_parameters.insert(machine_id);
        }
        let termination = if derived_terminates.contains(machine_id) {
            let premises = match scan.initial_premises.take() {
                Some(premises) => premises,
                None => {
                    let contract = &scan
                        .machine_slot
                        .map(|slot| &elaboration.module.machines[slot])
                        .ok_or_else(|| {
                            Unserved::Machine("missing termination contract").at_machine(machine_id)
                        })?
                        .contract;
                    terminal_semantics::callable_envelopes::contract_progress_premises(
                        &contract.parameter_order,
                        &contract.structural_parameters,
                        &contract.termination_premises,
                    )
                    .map_err(|detail| Unserved::Contract(detail).at_machine(machine_id))?
                }
            };
            terminal_psi::TerminalCallableTermination::Terminates { premises }
        } else {
            terminal_psi::TerminalCallableTermination::NotGuaranteed
        };
        let mut service_reach = scan
            .machine_slot
            .map(|slot| &mut elaboration.module.machines[slot])
            .map(|machine| {
                for invocation in &scan.invocations {
                    if let terminal_psi::TerminalCallableInvocation::Service(service_id) =
                        invocation
                    {
                        // Synchronous re-entry grants no authority to use the service.
                        machine.published_synchronous_entries.push(*service_id);
                    }
                }
                if let Some(ref declared) = machine.declared_service_reach {
                    machine.published_service_ceiling = declared.clone();
                } else {
                    machine
                        .published_service_ceiling
                        .extend(scan.inferred_services.iter().copied());
                }
                if machine.published_synchronous_entries.len() > 1 {
                    machine.published_synchronous_entries.sort_unstable();
                    machine.published_synchronous_entries.dedup();
                }
                if machine.published_service_ceiling.len() > 1 {
                    machine.published_service_ceiling.sort_unstable();
                    machine.published_service_ceiling.dedup();
                }
                if let Some(declared_reach) = machine.declared_service_reach.as_mut()
                    && declared_reach.len() > 1
                {
                    declared_reach.sort_unstable();
                    declared_reach.dedup();
                }
                machine.published_service_ceiling.clone()
            })
            .unwrap_or_default();
        if service_reach.len() > 1 {
            service_reach.sort_unstable();
            service_reach.dedup();
        }
        let invocations = std::mem::take(&mut scan.invocations);
        let stored = machine_envelopes.push(Some(terminal_psi::TerminalMachineEnvelope {
            machine: machine_id,
            envelope: terminal_psi::TerminalCallableEnvelope {
                service_reach,
                invocations,
                suspends: scan.suspends,
                blocks: scan.blocks,
                termination,
            },
        }));
        if stored != machine_id {
            return Err(Unserved::Machine("machine envelope order").at_machine(machine_id));
        }
    }
    // Checked bodies infer transitive service reach even when exported.
    // Keep explicit invocation contracts independent of inferred reach.
    if !inferred_service_machines.is_empty() {
        // Resolve reverse call edges (callee -> callers) once from the fused
        // `direct_callees` scan and propagate in a worklist.
        let mut reverse_counts = vec![0u32; machine_count];
        let mut dep_edges: Vec<(u32, u32)> = Vec::new();
        let mut seen_callee = arena::EpochMarks::new(machine_count);
        for (caller, machine) in elaboration.module.machines.iter().enumerate() {
            if !inferred_service_machines.contains(machine.id) {
                continue;
            }
            let scan_idx = slot_scan_index[caller];
            if scan_idx == usize::MAX {
                continue;
            }
            seen_callee.clear();
            for &callee in &scans[scan_idx].direct_callees {
                if let Some(target) = elaboration.module.machine_position(callee)
                    && target != caller
                    && seen_callee.mark(target as u32)
                {
                    reverse_counts[target] += 1;
                    dep_edges.push((target as u32, caller as u32));
                }
            }
        }
        let mut reverse_offsets = vec![0u32; machine_count + 1];
        for slot in 0..machine_count {
            reverse_offsets[slot + 1] = reverse_offsets[slot] + reverse_counts[slot];
        }
        let mut reverse_edges = vec![0u32; reverse_offsets[machine_count] as usize];
        let mut write_cursor = reverse_offsets[..machine_count].to_vec();
        for (callee_slot, caller_slot) in dep_edges {
            let cursor = write_cursor[callee_slot as usize] as usize;
            write_cursor[callee_slot as usize] += 1;
            reverse_edges[cursor] = caller_slot;
        }
        let mut queued = vec![false; machine_count];
        let mut worklist = Vec::new();
        for (slot, machine) in elaboration.module.machines.iter().enumerate() {
            if (!machine.published_service_ceiling.is_empty()
                || !machine.published_synchronous_entries.is_empty())
                && reverse_offsets[slot] < reverse_offsets[slot + 1]
            {
                queued[slot] = true;
                worklist.push(slot);
            }
        }
        while let Some(target) = worklist.pop() {
            queued[target] = false;
            let start = reverse_offsets[target] as usize;
            let end = reverse_offsets[target + 1] as usize;
            for &source_u32 in &reverse_edges[start..end] {
                let source = source_u32 as usize;
                let [caller, callee] = elaboration
                    .module
                    .machines
                    .get_disjoint_mut([source, target])
                    .expect("distinct catalog slots for non-self calls");
                let callee_reach = &callee.published_service_ceiling;
                let callee_sync = &callee.published_synchronous_entries;
                if callee_reach.is_empty() && callee_sync.is_empty() {
                    continue;
                }
                let prev_reach = caller.published_service_ceiling.len();
                let prev_sync = caller.published_synchronous_entries.len();
                for service_id in callee_reach {
                    if !caller.published_service_ceiling.contains(service_id) {
                        caller.published_service_ceiling.push(*service_id);
                    }
                }
                if caller.declared_synchronous_entries.is_none() {
                    for service_id in callee_sync {
                        if !caller.published_synchronous_entries.contains(service_id) {
                            caller.published_synchronous_entries.push(*service_id);
                        }
                    }
                }
                if caller.published_service_ceiling.len() != prev_reach
                    || caller.published_synchronous_entries.len() != prev_sync
                {
                    if caller.published_service_ceiling.len() != prev_reach {
                        caller.published_service_ceiling.sort_unstable();
                    }
                    if caller.published_synchronous_entries.len() != prev_sync {
                        caller.published_synchronous_entries.sort_unstable();
                    }
                    if !queued[source] && reverse_offsets[source] < reverse_offsets[source + 1] {
                        queued[source] = true;
                        worklist.push(source);
                    }
                }
            }
        }
        for (_, env_slot) in machine_envelopes.iter_mut() {
            let Some(env) = env_slot.as_mut() else {
                continue;
            };
            if !inferred_service_machines.contains(env.machine) {
                continue;
            }
            if let Some(machine) = elaboration.module.machine(env.machine) {
                env.envelope.service_reach = machine.published_service_ceiling.clone();
                for &service_id in &machine.published_synchronous_entries {
                    let entry = terminal_psi::TerminalCallableInvocation::Service(service_id);
                    if !env.envelope.invocations.contains(&entry) {
                        env.envelope.invocations.push(entry);
                    }
                }
                env.envelope.invocations.sort_unstable();
                env.envelope.invocations.dedup();
            }
        }
    }

    // Propagate authored `reaches` ceilings on boundary requirements (e.g.
    // `boundary trait Mark { machine read() -> u64 reaches Mark; }`) onto their
    // published `BoundaryMachineDeclaration` so Stage 06 enforces caller ceilings.
    let mut activation_worker_by_step: arena::FlatFnvMap<u64, usize> = arena::FlatFnvMap::new();
    for &(step, worker) in activation_steps {
        if activation_worker_by_step.get(step.get()).is_none() {
            let position = elaboration
                .module
                .machine_position(worker)
                .expect("activation publication resolved the selected body");
            activation_worker_by_step.insert(step.get(), position);
        }
    }
    let mut boundary_machine_slot: arena::FlatFnvMap<u64, usize> = arena::FlatFnvMap::new();
    for (slot, entry) in elaboration
        .module
        .interfaces
        .boundary_machines
        .iter()
        .enumerate()
    {
        if boundary_machine_slot.get(entry.id.get()).is_none() {
            boundary_machine_slot.insert(entry.id.get(), slot);
        }
    }
    let mut boundary_env_slot: arena::FlatFnvMap<u64, usize> = arena::FlatFnvMap::new();
    for (slot, entry) in elaboration
        .module
        .execution
        .callables
        .boundary_envelopes
        .iter()
        .enumerate()
    {
        if let Some(entry) = entry.as_ref()
            && boundary_env_slot.get(entry.boundary.get()).is_none()
        {
            boundary_env_slot.insert(entry.boundary.get(), slot);
        }
    }
    let mut updated_boundary_reach = false;
    for (boundary_id, boundary_source) in context.boundaries.rows.iter() {
        // A sealed step executes exactly its specialization's worker. Publish
        // those effects on the step, never on the non-executing preparation.
        let worker = activation_worker_by_step
            .get(boundary_id.get())
            .map(|&index| &elaboration.module.machines[index]);
        let reaches = match (&boundary_source.signature.reaches, worker) {
            (_, Some(body)) => body.published_service_ceiling.as_slice(),
            (crate::body::Ceiling::Authored(services), None) => services.as_slice(),
            (crate::body::Ceiling::Inferred, None) => &[],
        };
        if !reaches.is_empty()
            && let Some(&bm_slot) = boundary_machine_slot.get(boundary_id.get())
        {
            let published = &mut elaboration.module.interfaces.boundary_machines[bm_slot];
            for &service_id in reaches {
                if !published.service_reach_is_installation_bound
                    && !published.fixed_service_reach.contains(&service_id)
                {
                    published.fixed_service_reach.push(service_id);
                    updated_boundary_reach = true;
                }
                if !published.published_service_ceiling.contains(&service_id) {
                    published.published_service_ceiling.push(service_id);
                    updated_boundary_reach = true;
                }
            }
            published.fixed_service_reach.sort_unstable();
            published.published_service_ceiling.sort_unstable();
            if let Some(&env_slot) = boundary_env_slot.get(boundary_id.get())
                && let Some(boundary_env) =
                    elaboration.module.execution.callables.boundary_envelopes[env_slot].as_mut()
            {
                boundary_env.envelope.service_reach = published.published_service_ceiling.clone();
            }
        }
        let invokes = match (&boundary_source.signature.invokes, worker) {
            (_, Some(body)) => body.published_synchronous_entries.as_slice(),
            (crate::body::Ceiling::Authored(entries), None) => entries.as_slice(),
            (crate::body::Ceiling::Inferred, None) => &[],
        };
        if !invokes.is_empty()
            && let Some(&bm_slot) = boundary_machine_slot.get(boundary_id.get())
        {
            let published = &mut elaboration.module.interfaces.boundary_machines[bm_slot];
            for &service_id in invokes {
                if !published
                    .published_synchronous_entries
                    .contains(&service_id)
                {
                    published.published_synchronous_entries.push(service_id);
                }
            }
            published.published_synchronous_entries.sort_unstable();
            if let Some(&env_slot) = boundary_env_slot.get(boundary_id.get())
                && let Some(boundary_env) =
                    elaboration.module.execution.callables.boundary_envelopes[env_slot].as_mut()
            {
                for &service_id in &published.published_synchronous_entries {
                    let invocation = terminal_psi::TerminalCallableInvocation::Service(service_id);
                    if !boundary_env.envelope.invocations.contains(&invocation) {
                        boundary_env.envelope.invocations.push(invocation);
                    }
                }
                boundary_env.envelope.invocations.sort_unstable();
                boundary_env.envelope.invocations.dedup();
            }
        }
    }
    let callback_plans =
        prepare_callback_plans(context, written_callback_binders, &mut elaboration.module);
    if updated_boundary_reach || !derived_invokes_machines.is_empty() {
        propagate_boundary_services(
            &mut elaboration.module,
            updated_boundary_reach,
            &derived_invokes_machines,
        );
    }
    if updated_boundary_reach {
        for machine in &elaboration.module.machines {
            if machine.declared_service_reach.is_none()
                && let Some(Some(entry)) = machine_envelopes.get_mut(machine.id)
            {
                entry.envelope.service_reach = machine.published_service_ceiling.clone();
            }
        }
    }
    if !derived_invokes_machines.is_empty() {
        for machine in &elaboration.module.machines {
            if derived_invokes_machines.contains(machine.id)
                && !machine.published_synchronous_entries.is_empty()
                && let Some(Some(entry)) = machine_envelopes.get_mut(machine.id)
            {
                for &service_id in &machine.published_synchronous_entries {
                    let inv = terminal_psi::TerminalCallableInvocation::Service(service_id);
                    if !entry.envelope.invocations.contains(&inv) {
                        entry.envelope.invocations.push(inv);
                    }
                }
                entry.envelope.invocations.sort_unstable();
                entry.envelope.invocations.dedup();
            }
        }

        // Follow callable parameters through block arguments and direct calls.
        // Public and private bodies publish the same inferred invocation row.
        let mut machine_param_origins: Vec<(
            MachineId,
            Vec<(semantic_vocabulary::ValueId, Vec<u32>)>,
        )> = Vec::new();
        for machine in &elaboration.module.machines {
            if !inferred_callable_parameters.contains(machine.id)
                || !machine.contract.parameters.iter().any(|parameter| {
                    matches!(
                        parameter.scalar_type,
                        semantic_vocabulary::ScalarType::Callable(_)
                    )
                })
            {
                continue;
            }
            let scalar_coords: Vec<u32> = if machine.contract.parameter_order.is_empty() {
                (0..machine.contract.parameters.len() as u32).collect()
            } else {
                machine
                    .contract
                    .parameter_order
                    .iter()
                    .enumerate()
                    .filter_map(|(coord, kind)| {
                        matches!(kind, terminal_psi::BoundaryParameterKind::Scalar)
                            .then_some(coord as u32)
                    })
                    .collect()
            };
            let mut origins: Vec<(semantic_vocabulary::ValueId, Vec<u32>)> = Vec::new();
            for (param, &coord) in machine.contract.parameters.iter().zip(scalar_coords.iter()) {
                if matches!(
                    param.scalar_type,
                    semantic_vocabulary::ScalarType::Callable(_)
                ) {
                    origins.push((param.id, vec![coord]));
                }
            }
            let mut flow_changed = true;
            while flow_changed {
                flow_changed = false;
                for block in &machine.blocks {
                    let mut succs: Vec<(
                        semantic_vocabulary::BlockId,
                        &[semantic_vocabulary::ValueId],
                    )> = Vec::new();
                    match &block.terminator {
                        terminal_psi::Terminator::Jump {
                            target, arguments, ..
                        } => succs.push((*target, arguments.as_slice())),
                        terminal_psi::Terminator::Conditional {
                            when_true,
                            when_false,
                            ..
                        } => {
                            succs.push((when_true.target, when_true.arguments.as_slice()));
                            succs.push((when_false.target, when_false.arguments.as_slice()));
                        }
                        terminal_psi::Terminator::EliminateEmpty { .. }
                        | terminal_psi::Terminator::InvokeNoNormal { .. }
                        | terminal_psi::Terminator::ExternalCompletion { .. }
                        | terminal_psi::Terminator::StructuralCase { .. }
                        | terminal_psi::Terminator::Return { .. }
                        | terminal_psi::Terminator::ReturnUnit { .. }
                        | terminal_psi::Terminator::ReturnStructural { .. }
                        | terminal_psi::Terminator::Crash { .. }
                        | terminal_psi::Terminator::PrivilegeExit { .. } => {}
                    }
                    for (target_id, edge_arguments) in succs {
                        let Some(target_block) = machine.block(&target_id) else {
                            continue;
                        };
                        for (&arg_val, target_param) in
                            edge_arguments.iter().zip(target_block.parameters.iter())
                        {
                            let Some(src_coords) = origins
                                .iter()
                                .find(|(value_id, _)| *value_id == arg_val)
                                .map(|(_, coords)| coords.clone())
                            else {
                                continue;
                            };
                            if let Some((_, dst_coords)) = origins
                                .iter_mut()
                                .find(|(value_id, _)| *value_id == target_param.id)
                            {
                                for coord in src_coords {
                                    if !dst_coords.contains(&coord) {
                                        dst_coords.push(coord);
                                        flow_changed = true;
                                    }
                                }
                            } else {
                                origins.push((target_param.id, src_coords));
                                flow_changed = true;
                            }
                        }
                    }
                }
            }
            machine_param_origins.push((machine.id, origins));
        }

        let mut parameter_inv_changed = !machine_param_origins.is_empty();
        while parameter_inv_changed {
            parameter_inv_changed = false;
            let snapshot_envelopes = machine_envelopes.map(|_, entry| {
                entry
                    .as_ref()
                    .into_iter()
                    .flat_map(|entry| &entry.envelope.invocations)
                    .filter_map(|inv| match inv {
                        terminal_psi::TerminalCallableInvocation::Parameter(coord) => Some(*coord),
                        _ => None,
                    })
                    .collect::<Vec<_>>()
            });
            for (machine_id, origins) in &machine_param_origins {
                let Some(machine) = elaboration.module.machine(*machine_id) else {
                    continue;
                };
                let mut added_coords: Vec<u32> = Vec::new();
                let mut record_val = |value_id: semantic_vocabulary::ValueId| {
                    if let Some((_, coords)) = origins.iter().find(|(id, _)| *id == value_id) {
                        for &coord in coords {
                            if !added_coords.contains(&coord) {
                                added_coords.push(coord);
                            }
                        }
                    }
                };
                for block in &machine.blocks {
                    for operation in &block.operations {
                        match &operation.kind {
                            terminal_psi::OperationKind::CallMachine { callee, .. } => {
                                record_val(*callee);
                            }
                            terminal_psi::OperationKind::Call {
                                callee, arguments, ..
                            }
                            | terminal_psi::OperationKind::CallUnit {
                                callee, arguments, ..
                            }
                            | terminal_psi::OperationKind::CallStructuralScalar {
                                callee,
                                arguments,
                                ..
                            }
                            | terminal_psi::OperationKind::CallStructuralWithScalarArguments {
                                callee,
                                arguments,
                                ..
                            } => {
                                if let Some(callee_coords) = snapshot_envelopes.get(*callee)
                                    && !callee_coords.is_empty()
                                    && let Some(callee_machine) =
                                        elaboration.module.machine(*callee)
                                {
                                    for &callee_coord in callee_coords {
                                        let scalar_pos = callee_machine
                                            .contract
                                            .parameter_order
                                            .iter()
                                            .take(callee_coord as usize)
                                            .filter(|kind| {
                                                matches!(
                                                    kind,
                                                    terminal_psi::BoundaryParameterKind::Scalar
                                                )
                                            })
                                            .count();
                                        if let Some(&arg_val) = arguments.get(scalar_pos) {
                                            record_val(arg_val);
                                        }
                                    }
                                }
                            }
                            terminal_psi::OperationKind::CpuSupports { .. }
                            | terminal_psi::OperationKind::ActivateTaskRegister { .. }
                            | terminal_psi::OperationKind::PackedIntegerUnary { .. }
                            | terminal_psi::OperationKind::PackedIntegerBinary { .. }
                            | terminal_psi::OperationKind::PackedIntegerTernary { .. }
                            | terminal_psi::OperationKind::PackedFloatUnary { .. }
                            | terminal_psi::OperationKind::PackedFloatBinary { .. }
                            | terminal_psi::OperationKind::PackedFloatTernary { .. }
                            | terminal_psi::OperationKind::ReadTaskRegister { .. }
                            | terminal_psi::OperationKind::ReloadSegmentDescriptors { .. }
                            | terminal_psi::OperationKind::ReadSegmentSelector { .. }
                            | terminal_psi::OperationKind::ReadScalarApplication { .. }
                            | terminal_psi::OperationKind::EstablishNativeCodeLayout { .. }
                            | terminal_psi::OperationKind::MachineAddress { .. }
                            | terminal_psi::OperationKind::BorrowAt { .. }
                            | terminal_psi::OperationKind::UpgradeMutability { .. }
                            | terminal_psi::OperationKind::StorageAddress { .. }
                            | terminal_psi::OperationKind::StorageAlignment { .. }
                            | terminal_psi::OperationKind::FixedArrayLength { .. }
                            | terminal_psi::OperationKind::GlobalDescriptorTable { .. }
                            | terminal_psi::OperationKind::FxState { .. }
                            | terminal_psi::OperationKind::EstablishAccessReference { .. }
                            | terminal_psi::OperationKind::EstablishReference { .. }
                            | terminal_psi::OperationKind::ReleaseReference { .. }
                            | terminal_psi::OperationKind::EstablishScalarArray { .. }
                            | terminal_psi::OperationKind::EstablishActivationClaim { .. }
                            | terminal_psi::OperationKind::ReleaseActivationClaim { .. }
                            | terminal_psi::OperationKind::SplitActivationClaim { .. }
                            | terminal_psi::OperationKind::MergeActivationClaim { .. }
                            | terminal_psi::OperationKind::EstablishStructuralArray { .. }
                            | terminal_psi::OperationKind::EstablishZeroedStructural { .. }
                            | terminal_psi::OperationKind::EstablishStructuralLocal { .. }
                            | terminal_psi::OperationKind::EstablishPrimitiveLocal { .. }
                            | terminal_psi::OperationKind::PrimitiveScalarRead { .. }
                            | terminal_psi::OperationKind::StructuralByteSequenceFieldLength {
                                ..
                            }
                            | terminal_psi::OperationKind::StructuralByteSequenceFieldByteStore {
                                ..
                            }
                            | terminal_psi::OperationKind::WriteOnlyPrimitiveStore { .. }
                            | terminal_psi::OperationKind::ByteSequenceStore { .. }
                            | terminal_psi::OperationKind::StructuralByteSequenceFieldStore {
                                ..
                            }
                            | terminal_psi::OperationKind::StructuralByteViewFieldStore {
                                ..
                            }
                            | terminal_psi::OperationKind::StructuralByteSequenceFieldRead {
                                ..
                            }
                            | terminal_psi::OperationKind::StructuralScalarFieldStore { .. }
                            | terminal_psi::OperationKind::MoveStructuralField { .. }
                            | terminal_psi::OperationKind::StoreStructuralField { .. }
                            | terminal_psi::OperationKind::EstablishScalarCase { .. }
                            | terminal_psi::OperationKind::EstablishStructuralCase { .. }
                            | terminal_psi::OperationKind::StructuralCaseMembership { .. }
                            | terminal_psi::OperationKind::MoveStructuralValue { .. }
                            | terminal_psi::OperationKind::DecomposeStructuralValue { .. }
                            | terminal_psi::OperationKind::TransformContent { .. }
                            | terminal_psi::OperationKind::StructuralLeafCopy { .. }
                            | terminal_psi::OperationKind::StructuralCaseLeafCopy { .. }
                            | terminal_psi::OperationKind::EstablishByteSequenceConcatenation {
                                ..
                            }
                            | terminal_psi::OperationKind::EstablishByteSequenceLiteral {
                                ..
                            }
                            | terminal_psi::OperationKind::ByteSequenceLength { .. }
                            | terminal_psi::OperationKind::ByteSequenceRead { .. }
                            | terminal_psi::OperationKind::ByteSequenceWrite { .. }
                            | terminal_psi::OperationKind::ByteSequenceSubslice { .. }
                            | terminal_psi::OperationKind::ByteSequencePredicate { .. }
                            | terminal_psi::OperationKind::ByteSequenceEqual { .. }
                            | terminal_psi::OperationKind::EstablishElementView { .. }
                            | terminal_psi::OperationKind::EstablishMutableElementView { .. }
                            | terminal_psi::OperationKind::ElementViewLength { .. }
                            | terminal_psi::OperationKind::ElementViewRead { .. }
                            | terminal_psi::OperationKind::ElementViewSubslice { .. }
                            | terminal_psi::OperationKind::ElementViewFixedArray { .. }
                            | terminal_psi::OperationKind::ElementViewWrite { .. }
                            | terminal_psi::OperationKind::EstablishTrivialAffineLocal { .. }
                            | terminal_psi::OperationKind::EstablishRecord { .. }
                            | terminal_psi::OperationKind::SelectMachine { .. }
                            | terminal_psi::OperationKind::CallStructural { .. }
                            | terminal_psi::OperationKind::BoundaryCall { .. }
                            | terminal_psi::OperationKind::PortWrite { .. }
                            | terminal_psi::OperationKind::RegisterAccess { .. }
                            | terminal_psi::OperationKind::IntegerConstant { .. }
                            | terminal_psi::OperationKind::BooleanConstant { .. }
                            | terminal_psi::OperationKind::IeeeFloatConstant { .. }
                            | terminal_psi::OperationKind::FloatResultPolicy { .. }
                            | terminal_psi::OperationKind::IeeeFloatCompare { .. }
                            | terminal_psi::OperationKind::ScalarRepresentationView { .. }
                            | terminal_psi::OperationKind::NearestIeeeFloatFusedMultiplyAdd {
                                ..
                            }
                            | terminal_psi::OperationKind::BooleanStructuralField { .. }
                            | terminal_psi::OperationKind::ScalarStructuralField { .. }
                            | terminal_psi::OperationKind::BooleanNot { .. }
                            | terminal_psi::OperationKind::BooleanEqual { .. }
                            | terminal_psi::OperationKind::IntegerEqual { .. }
                            | terminal_psi::OperationKind::IntegerLessThan { .. }
                            | terminal_psi::OperationKind::IntegerLessOrEqual { .. }
                            | terminal_psi::OperationKind::IntegerBitwiseNot { .. }
                            | terminal_psi::OperationKind::IntegerBitOp { .. }
                            | terminal_psi::OperationKind::IntegerWiden { .. }
                            | terminal_psi::OperationKind::IntegerExactCast { .. }
                            | terminal_psi::OperationKind::IntegerBitwiseAnd { .. }
                            | terminal_psi::OperationKind::IntegerBitwiseOr { .. }
                            | terminal_psi::OperationKind::IntegerBitwiseXor { .. }
                            | terminal_psi::OperationKind::WrappingIntegerShiftLeft { .. }
                            | terminal_psi::OperationKind::WrappingIntegerShiftRight { .. }
                            | terminal_psi::OperationKind::ExactIntegerShiftLeft { .. }
                            | terminal_psi::OperationKind::ExactIntegerShiftRight { .. }
                            | terminal_psi::OperationKind::ExactIntegerAdd { .. }
                            | terminal_psi::OperationKind::ExactIntegerSubtract { .. }
                            | terminal_psi::OperationKind::ExactIntegerMultiply { .. }
                            | terminal_psi::OperationKind::ExactIntegerDivide { .. }
                            | terminal_psi::OperationKind::ExactIntegerRemainder { .. }
                            | terminal_psi::OperationKind::WrappingIntegerDivide { .. }
                            | terminal_psi::OperationKind::WrappingIntegerRemainder { .. }
                            | terminal_psi::OperationKind::SaturatingIntegerDivide { .. }
                            | terminal_psi::OperationKind::SaturatingIntegerRemainder { .. }
                            | terminal_psi::OperationKind::WrappingIntegerAdd { .. }
                            | terminal_psi::OperationKind::SaturatingIntegerAdd { .. }
                            | terminal_psi::OperationKind::WrappingIntegerSubtract { .. }
                            | terminal_psi::OperationKind::SaturatingIntegerSubtract { .. }
                            | terminal_psi::OperationKind::WrappingIntegerMultiply { .. }
                            | terminal_psi::OperationKind::SaturatingIntegerMultiply { .. }
                            | terminal_psi::OperationKind::TrappingInteger { .. }
                            | terminal_psi::OperationKind::AtomicAccess { .. }
                            | terminal_psi::OperationKind::AtomicFence { .. } => {}
                        }
                    }
                }
                if !added_coords.is_empty()
                    && let Some(Some(entry)) = machine_envelopes.get_mut(machine.id)
                {
                    let before = entry.envelope.invocations.len();
                    for coord in added_coords {
                        let inv = terminal_psi::TerminalCallableInvocation::Parameter(coord);
                        if !entry.envelope.invocations.contains(&inv) {
                            entry.envelope.invocations.push(inv);
                        }
                    }
                    if entry.envelope.invocations.len() != before {
                        entry.envelope.invocations.sort_unstable();
                        entry.envelope.invocations.dedup();
                        parameter_inv_changed = true;
                    }
                }
            }
        }
    }

    Ok((machine_envelopes, callback_plans))
}

/// Linear-time O(B + E) iterative DFS acyclicity check over `machine.blocks`,
/// using O(1) dense block-ID slot lookup before falling back to linear scan
/// if block IDs are non-contiguous.
fn machine_cfg_is_acyclic_linear(machine: &terminal_psi::TerminalMachine) -> bool {
    let block_count = machine.blocks.len();
    if block_count == 0 {
        return true;
    }
    let block_slot = |target_id: semantic_vocabulary::BlockId| -> Option<usize> {
        let direct = usize::try_from(target_id.get() - 1).ok()?;
        if machine
            .blocks
            .get(direct)
            .is_some_and(|block| block.id == target_id)
        {
            return Some(direct);
        }
        machine
            .blocks
            .iter()
            .position(|block| block.id == target_id)
    };
    let mut state = vec![0u8; block_count]; // 0 = unvisited, 1 = visiting, 2 = done
    let mut stack: Vec<(usize, usize)> = Vec::new();
    for start in 0..block_count {
        if state[start] != 0 {
            continue;
        }
        state[start] = 1;
        stack.push((start, 0));
        while let Some((block_index, edge_cursor)) = stack.last_mut() {
            let current_block = *block_index;
            let cursor = *edge_cursor;
            let next_target = match &machine.blocks[current_block].terminator {
                terminal_psi::Terminator::Jump { target, .. } => (cursor == 0).then_some(*target),
                terminal_psi::Terminator::Conditional {
                    when_true,
                    when_false,
                    ..
                } => match cursor {
                    0 => Some(when_true.target),
                    1 => Some(when_false.target),
                    _ => None,
                },
                terminal_psi::Terminator::StructuralCase { cases, .. } => {
                    cases.get(cursor).map(|arm| arm.target)
                }
                terminal_psi::Terminator::Return { .. }
                | terminal_psi::Terminator::ReturnUnit { .. }
                | terminal_psi::Terminator::ReturnStructural { .. }
                | terminal_psi::Terminator::Crash { .. }
                | terminal_psi::Terminator::InvokeNoNormal { .. }
                | terminal_psi::Terminator::ExternalCompletion { .. }
                | terminal_psi::Terminator::EliminateEmpty { .. }
                | terminal_psi::Terminator::PrivilegeExit { .. } => None,
            };
            if let Some(target_id) = next_target {
                *edge_cursor += 1;
                if let Some(target_index) = block_slot(target_id) {
                    if state[target_index] == 1 {
                        return false;
                    }
                    if state[target_index] == 0 {
                        state[target_index] = 1;
                        stack.push((target_index, 0));
                    }
                }
            } else {
                state[current_block] = 2;
                stack.pop();
            }
        }
    }
    true
}
