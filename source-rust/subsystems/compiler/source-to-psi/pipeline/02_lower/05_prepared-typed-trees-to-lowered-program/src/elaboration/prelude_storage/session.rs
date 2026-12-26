// Finished prelude storage session preparation, frozen-tail capture, and recording.

use super::*;

impl FinishedPreludeSession {
    pub(crate) fn prepare(
        elaboration: &mut Elaboration,
        sources: Option<&SourceMap>,
        ledger: &FinishedPreludeStorageLedger,
    ) -> Option<Self> {
        let source_map = sources?;
        if !storage_closure_is_eligible(elaboration) {
            return None;
        }
        let prelude_source_mask = compute_prelude_source_mask(elaboration, source_map);
        let module = &elaboration.module;
        let machine_count = module.machines.len();
        if machine_count <= 1 || prelude_source_mask.len() != machine_count {
            return None;
        }
        for (slot, machine) in module.machines.iter().enumerate() {
            if usize::try_from(machine.id.get() - 1).ok() != Some(slot) {
                return None;
            }
        }

        let mut closed_prelude = vec![false; machine_count];
        for slot in 1..machine_count {
            let machine = &module.machines[slot];
            if prelude_source_mask[slot]
                && !machine.blocks.is_empty()
                && machine.contract.closed_reach_application.is_none()
                && machine.callable_invocations().next().is_none()
                && !machine
                    .operations()
                    .any(|operation| operation.static_reach_binding.is_some())
                && !machine.blocks.iter().any(|block| {
                    matches!(
                        block.terminator,
                        terminal_psi::Terminator::InvokeNoNormal {
                            static_reach_binding: Some(_),
                            ..
                        }
                    )
                })
            {
                closed_prelude[slot] = true;
            }
        }
        loop {
            let mut changed = false;
            for slot in 1..machine_count {
                if !closed_prelude[slot] {
                    continue;
                }
                let machine = &module.machines[slot];
                let all_callees_closed = machine.module_invocations().all(|invocation| {
                    usize::try_from(invocation.inputs.callee.get() - 1)
                        .ok()
                        .is_some_and(|callee_slot| {
                            callee_slot < machine_count && closed_prelude[callee_slot]
                        })
                });
                if !all_callees_closed {
                    closed_prelude[slot] = false;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }

        if !closed_prelude.iter().any(|&flag| flag) {
            return None;
        }

        let mut candidate_hits: Vec<Option<Arc<FinishedPreludeEntry>>> = vec![None; machine_count];
        let mut sub_slots_by_slot: Vec<Vec<usize>> = vec![Vec::new(); machine_count];
        let mut candidate_misses: Vec<PendingFinishedRecord> = Vec::new();
        let mut verified_envs: Vec<usize> = Vec::new();
        let mut captured_env: Option<Arc<NormalizedPreludeModuleEnv>> = None;

        for slot in 1..machine_count {
            if !closed_prelude[slot] {
                continue;
            }
            let machine = &elaboration.module.machines[slot];
            let Some(tables) = elaboration.tables.machines.get(machine.id) else {
                continue;
            };
            let Some(machine_sources) = elaboration.sources.get(machine.id) else {
                continue;
            };

            let mut sub_slots: Vec<usize> = vec![slot];
            let mut work_index = 0;
            while work_index < sub_slots.len() {
                let current_slot = sub_slots[work_index];
                work_index += 1;
                for invocation in elaboration.module.machines[current_slot].module_invocations() {
                    if let Ok(callee_slot) = usize::try_from(invocation.inputs.callee.get() - 1)
                        && !sub_slots.contains(&callee_slot)
                    {
                        sub_slots.push(callee_slot);
                    }
                }
            }
            sub_slots.sort_unstable();
            let sub_machine_ids: Vec<MachineId> = sub_slots
                .iter()
                .map(|&sub_slot| elaboration.module.machines[sub_slot].id)
                .collect();

            let Some((referenced_boundary_ids, referenced_type_ids)) =
                collect_referenced_ids(&elaboration.module, &sub_slots)
            else {
                continue;
            };
            let fingerprint = compute_live_fingerprint(
                machine.id,
                &elaboration.module,
                tables,
                &sub_slots,
                &referenced_boundary_ids,
                &referenced_type_ids,
            );
            if let Some(entry) = ledger.lookup_live(
                fingerprint,
                machine.id,
                elaboration,
                tables,
                machine_sources,
                &sub_slots,
                &sub_machine_ids,
                &referenced_boundary_ids,
                &referenced_type_ids,
                &mut verified_envs,
            ) {
                sub_slots_by_slot[slot] = sub_slots;
                candidate_hits[slot] = Some(entry);
            } else {
                let module_env = Arc::clone(captured_env.get_or_insert_with(|| {
                    ledger
                        .intern_module_env(NormalizedPreludeModuleEnv::capture(&elaboration.module))
                }));
                if let Some(key) = FinishedPreludeKey::capture(
                    fingerprint,
                    machine.id,
                    module_env,
                    elaboration,
                    tables,
                    machine_sources,
                    &sub_slots,
                    &sub_machine_ids,
                    &referenced_boundary_ids,
                    &referenced_type_ids,
                ) {
                    candidate_misses.push(PendingFinishedRecord {
                        slot,
                        machine_id: machine.id,
                        key,
                    });
                }
            }
        }

        // Only splice a hit slot when every slot in its closed sub-DAG also hit,
        // keeping every spliced sub-DAG 100% self-consistent.
        let mut finished_slots = vec![false; machine_count];
        let mut spliced_data_requires_origins = Vec::new();
        let mut spliced_contract_updates = Vec::new();
        let mut seeded_semantics = Vec::new();

        for slot in 1..machine_count {
            let Some(entry) = candidate_hits[slot].as_ref() else {
                continue;
            };
            if !sub_slots_by_slot[slot]
                .iter()
                .all(|&sub_slot| candidate_hits[sub_slot].is_some())
            {
                continue;
            }
            let live_pre = &elaboration.module.machines[slot];
            let machine_id = live_pre.id;
            if let (Some(live_decl), Some(post_decl)) = (
                live_pre.declaration.as_ref(),
                entry.machine.declaration.as_ref(),
            ) && live_decl.contract != post_decl.contract
            {
                spliced_contract_updates.push((
                    (live_decl.semantic_declaration, live_decl.contract),
                    post_decl.contract,
                ));
            }
            elaboration.module.machines[slot] = entry.machine.clone();
            if let Some(live_tables) = elaboration.tables.machines.get_mut(machine_id) {
                *live_tables = entry.tables.clone();
            }
            if let Some(live_sources) = elaboration.sources.get_mut(machine_id) {
                *live_sources = entry.sources.clone();
            }
            spliced_data_requires_origins.extend_from_slice(&entry.data_requires_origins);
            if let Some(semantics) = &entry.semantics {
                seeded_semantics.push((slot, semantics.clone()));
            }
            finished_slots[slot] = true;
        }

        if !finished_slots.iter().any(|&done| done) && candidate_misses.is_empty() {
            return None;
        }

        Some(Self {
            finished_slots,
            spliced_data_requires_origins,
            spliced_contract_updates,
            seeded_semantics,
            pending_records: candidate_misses,
        })
    }

    pub(crate) fn try_capture_frozen_tail(
        elaboration: &Elaboration,
        sources: Option<&SourceMap>,
        retained_analyses: Option<&mut terminal_semantics::ReusableModuleAnalyses>,
        first_machine_id: MachineId,
        last_machine_id: MachineId,
        pre_identities: TerminalIdentityTable,
        added_identities: Vec<Arc<str>>,
    ) -> Option<FrozenTailElaboration> {
        let source_map = sources?;
        if !storage_closure_is_eligible(elaboration) {
            return None;
        }
        if !elaboration
            .module
            .execution
            .suspension_call_sites
            .is_empty()
            || !elaboration
                .module
                .execution
                .suspension_call_plans
                .is_empty()
        {
            return None;
        }
        let prelude_source_mask = compute_prelude_source_mask(elaboration, source_map);
        let module = &elaboration.module;
        let machine_count = module.machines.len();
        let first_slot = usize::try_from(first_machine_id.get().checked_sub(1)?).ok()?;
        let last_slot = usize::try_from(last_machine_id.get().checked_sub(1)?).ok()?;
        if first_slot == 0 || last_slot < first_slot || last_slot >= machine_count {
            return None;
        }
        for slot in first_slot..=last_slot {
            let machine = &module.machines[slot];
            if usize::try_from(machine.id.get() - 1).ok() != Some(slot)
                || !prelude_source_mask[slot]
                || machine.blocks.is_empty()
                || machine.contract.closed_reach_application.is_some()
                || machine.callable_invocations().next().is_some()
                || machine.operations().any(|operation| {
                    operation.static_reach_binding.is_some()
                        || operation.suspension_crossing.is_some()
                })
                || machine.blocks.iter().any(|block| {
                    matches!(
                        block.terminator,
                        terminal_psi::Terminator::InvokeNoNormal {
                            static_reach_binding: Some(_),
                            ..
                        }
                    )
                })
            {
                return None;
            }
            for invocation in machine.module_invocations() {
                let callee_slot =
                    usize::try_from(invocation.inputs.callee.get().checked_sub(1)?).ok()?;
                if callee_slot < first_slot || callee_slot > last_slot {
                    return None;
                }
            }
        }
        let mut retained = retained_analyses;
        let mut entries = Vec::with_capacity(last_slot - first_slot + 1);
        for (slot, machine) in module
            .machines
            .iter()
            .enumerate()
            .take(last_slot + 1)
            .skip(first_slot)
        {
            let tables = elaboration.tables.machines.get(machine.id)?;
            let machine_sources = elaboration.sources.get(machine.id)?;
            let data_requires_origins: Arc<[(MachineId, OperationId, u32, u32)]> = elaboration
                .data_requires_origins
                .iter()
                .copied()
                .filter(|&(machine_id, _, _, _)| machine_id == machine.id)
                .collect();
            let semantics = retained
                .as_deref_mut()
                .and_then(|analyses| analyses.take_borrowed_storage_semantics(slot, machine.id));
            entries.push(FinishedPreludeEntry {
                machine: machine.clone(),
                tables: tables.clone(),
                sources: machine_sources.clone(),
                data_requires_origins,
                semantics,
            });
        }
        Some(FrozenTailElaboration {
            first_machine_id,
            last_machine_id,
            pre_identities,
            added_identities: added_identities.into(),
            entries: entries.into(),
        })
    }

    pub(crate) fn has_pending_records(&self) -> bool {
        !self.pending_records.is_empty()
    }

    pub(crate) fn finish_and_record(
        self,
        elaboration: &Elaboration,
        mut retained_analyses: Option<&mut terminal_semantics::ReusableModuleAnalyses>,
        ledger: &FinishedPreludeStorageLedger,
    ) {
        if self.pending_records.is_empty() {
            return;
        }
        if !elaboration
            .module
            .execution
            .suspension_call_sites
            .is_empty()
            || !elaboration
                .module
                .execution
                .suspension_call_plans
                .is_empty()
        {
            return;
        }
        for pending in self.pending_records {
            let Some(machine) = elaboration.module.machines.get(pending.slot) else {
                continue;
            };
            if machine.id != pending.machine_id {
                continue;
            }
            if machine
                .operations()
                .any(|operation| operation.suspension_crossing.is_some())
            {
                continue;
            }
            let Some(tables) = elaboration.tables.machines.get(pending.machine_id) else {
                continue;
            };
            let Some(sources) = elaboration.sources.get(pending.machine_id) else {
                continue;
            };
            let data_requires_origins: Arc<[(MachineId, OperationId, u32, u32)]> = elaboration
                .data_requires_origins
                .iter()
                .copied()
                .filter(|&(machine_id, _, _, _)| machine_id == pending.machine_id)
                .collect();
            let semantics = retained_analyses.as_deref_mut().and_then(|analyses| {
                analyses.take_borrowed_storage_semantics(pending.slot, pending.machine_id)
            });
            ledger.insert(
                pending.key,
                FinishedPreludeEntry {
                    machine: machine.clone(),
                    tables: tables.clone(),
                    sources: sources.clone(),
                    data_requires_origins,
                    semantics,
                },
            );
        }
    }
}

pub(super) fn storage_closure_is_eligible(elaboration: &Elaboration) -> bool {
    if !elaboration.external_provider_candidates.is_empty()
        || !elaboration.static_schemas.is_empty()
        || !elaboration.static_reach_parameters.is_empty()
        || !elaboration.generic_callable_declarations.is_empty()
    {
        return false;
    }
    let module = &elaboration.module;
    let interfaces = &module.interfaces;
    if !interfaces.calling_signatures.is_empty()
        || !interfaces.calling_abi_signatures.is_empty()
        || !interfaces.calling_policy_requests.is_empty()
        || !interfaces.service_schemas.is_empty()
        || !interfaces.provider_selections.is_empty()
        || !interfaces.provider_exports.is_empty()
        || !interfaces.external_providers.is_empty()
        || !interfaces.provider_candidates.is_empty()
        || !interfaces.provider_instance_requirements.is_empty()
        || !interfaces.boundary_application_candidates.is_empty()
        || !interfaces.callback_applications.is_empty()
        || !interfaces.installed_interrupt_registrations.is_empty()
        || !interfaces.boundary_application_demands.is_empty()
    {
        return false;
    }
    if interfaces.boundary_machines.iter().any(|boundary| {
        matches!(
            boundary
                .declaration
                .as_ref()
                .map(|checked| checked.execution),
            Some(terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                language_core::sealed_intrinsics::ActivationOperation::Prepare
            ))
        )
    }) {
        return false;
    }
    let execution = &module.execution;
    if !execution.callables.contracts.is_empty()
        || !execution.callables.descriptors.is_empty()
        || !execution.callables.declaration_envelopes.is_empty()
        || execution.packages != Default::default()
        || !execution.declaration_contracts.is_empty()
        || !execution.suspension_call_sites.is_empty()
        || !execution.suspension_call_plans.is_empty()
        || !execution.task_activation_demands.is_empty()
    {
        return false;
    }
    let types = &module.types;
    types.mathematical_carriers.is_empty()
        && types.identity_formations == Default::default()
        && types.quotients == Default::default()
}

pub(super) fn compute_prelude_source_mask(
    elaboration: &Elaboration,
    files: &SourceMap,
) -> Vec<bool> {
    elaboration
        .module
        .machines
        .iter()
        .enumerate()
        .map(|(slot, machine)| {
            if slot == 0 {
                return false;
            }
            let mut saw_span = false;
            if let Some(names) = elaboration.names.get(machine.id)
                && let Some(span) = names.declared
            {
                saw_span = true;
                if !files
                    .get(span.source_id)
                    .is_some_and(|file| file.origin.is_toolchain())
                {
                    return false;
                }
            }
            if let Some(sources) = elaboration.sources.get(machine.id) {
                for (_, origin) in sources.operations.iter() {
                    if let Some(span) = origin.span() {
                        saw_span = true;
                        if !files
                            .get(span.source_id)
                            .is_some_and(|file| file.origin.is_toolchain())
                        {
                            return false;
                        }
                    }
                }
                for (_, origin) in sources.edges.iter() {
                    if let Some(span) = origin.span() {
                        saw_span = true;
                        if !files
                            .get(span.source_id)
                            .is_some_and(|file| file.origin.is_toolchain())
                        {
                            return false;
                        }
                    }
                }
            }
            saw_span
        })
        .collect()
}
