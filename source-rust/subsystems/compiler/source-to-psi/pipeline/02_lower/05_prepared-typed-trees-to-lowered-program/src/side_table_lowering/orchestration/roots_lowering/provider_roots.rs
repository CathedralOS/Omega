// Final provider selection attachment, lowered roots assembly, native callback
// conformance queueing, and closed-reach specialization publication.

use super::*;

pub(super) struct ProviderRootsConfig<'a> {
    pub(super) sources: Option<&'a source_symbol_table::source_inputs::SourceMap>,
    pub(super) target: SideTableTarget<'a>,
    pub(super) prepared_provider_selections: &'a [PreparedProviderSelection],
    pub(super) publication: terminal_codec::TerminalPublication,
    pub(super) entry: MachineId,
    pub(super) has_prelude_snapshot: bool,
    pub(super) frozen_tail_hit: Option<std::sync::Arc<prelude_declarations::FrozenPreludeTail>>,
}

pub(super) type TailCapture = (
    Option<prelude_declarations::PendingTailPlanRecord>,
    Vec<crate::MachineNames>,
    Vec<SideTableCallSite>,
    Option<(
        terminal_psi::TerminalIdentityTable,
        Vec<std::sync::Arc<str>>,
    )>,
);

pub(super) fn prepare_provider_roots(
    config: ProviderRootsConfig<'_>,
    mut detached: context::DetachedSideTableContext,
    pre_roots: pre_extract::PreExtractedProviderRoots,
    post_storage_sources: post_storage::PreExtractedPostStorageSources,
    mut elaboration: Elaboration,
    mathematics: MathematicalSignature,
    callback_plans: std::collections::VecDeque<CallbackPlan>,
    wasm_members: Vec<wasm_providers::Member>,
    collected_calls: Vec<SideTableCallSite>,
    scratch_stats: SideTableScratchStats,
    tail_capture: TailCapture,
) -> Checked<LoweredSideTableBodies> {
    let ProviderRootsConfig {
        sources,
        target,
        prepared_provider_selections,
        publication,
        entry,
        has_prelude_snapshot,
        frozen_tail_hit,
    } = config;
    let (
        mut pending_tail_plan,
        captured_tail_names,
        captured_tail_calls,
        mut captured_tail_identities,
    ) = tail_capture;

    if let Some(files) = sources {
        elaboration.boundary_files = pre_roots
            .boundary_sources
            .iter()
            .filter_map(|&(boundary, source)| {
                let file = files.get(source)?;
                if file.origin.is_toolchain() {
                    return None;
                }
                Some((boundary, file.logical_filename().ok()?.into_boxed_str()))
            })
            .collect();
    }

    let mut roots = SideTableLoweredRoots {
        service_aliases: detached.service_aliases.clone(),
        private_helpers: pre_roots.private_helpers,
        service_owners: detached
            .service_keys
            .iter()
            .map(|key| match key {
                context::ServiceKey::Declaration(owner)
                | context::ServiceKey::Applied(owner, _) => Some(*owner),
                context::ServiceKey::Unresolved(_) | context::ServiceKey::Intrinsic(_) => None,
            })
            .collect(),
        indexed_helpers: pre_roots.indexed_helpers,
        erased_private_machines: std::mem::take(&mut detached.erased_private_machines),
        specializations: Vec::new(),
        machines: pre_roots.extra_root_machines,
        policy_machines: pre_roots.policy_machines,
        machine_sources: pre_roots.machine_sources,
        boundary_sources: pre_roots.boundary_sources,
        specialized_boundary_operands: pre_roots.specialized_boundary_operands,
        native_callbacks: pre_roots.native_callbacks,
        specialized_boundary_methods: detached.specialized_boundary_methods.clone(),
    };
    let frozen_tail_commit = pending_tail_plan.take().and_then(|pending| {
        if !has_prelude_snapshot {
            return None;
        }
        let (pre_id, added_id) = captured_tail_identities.take()?;
        if captured_tail_names.len()
            != (pending.last_machine_id.get() - pending.first_machine_id.get() + 1) as usize
        {
            return None;
        }
        Some((
            pending,
            captured_tail_names,
            captured_tail_calls,
            pre_id,
            added_id,
        ))
    });
    let (policy_selections, native_boundaries) = prepare_provider_contracts(
        entry,
        &mut elaboration,
        PreparedProviderInputs {
            selections: prepared_provider_selections,
            conformance_members: &pre_roots.conformance_members,
            lowered_requirements: &detached.lowered_requirements,
            native_services: target.native_services,
            roots: &roots,
        },
    )?;
    let post_storage = assemble_post_storage(
        post_storage_sources,
        &callback_plans,
        wasm_members,
        std::mem::take(&mut detached.callback_dependencies),
        policy_selections,
        native_boundaries,
    );
    roots.specializations = detached.spec_to_machine;
    let lowered_requirements = detached.lowered_requirements;
    Ok(LoweredSideTableBodies {
        entry,
        has_entry_specialization: pre_roots.has_entry_specialization,
        publication,
        elaboration,
        mathematics,
        extra_roots: roots,
        requirements: lowered_requirements,
        calls: collected_calls,
        scratch_stats,
        post_storage,
        frozen_tail_hit,
        frozen_tail_commit,
    })
}

pub(in crate::side_table_lowering) fn finish_provider_roots(
    bodies: LoweredSideTableBodies,
    request: SideTableFinishRequest<'_>,
) -> Checked<SideTableLoweredOutput> {
    let LoweredSideTableBodies {
        entry,
        has_entry_specialization,
        publication,
        mut elaboration,
        mathematics,
        extra_roots,
        requirements,
        calls,
        scratch_stats,
        post_storage,
        frozen_tail_hit,
        frozen_tail_commit,
    } = bodies;
    let SideTableFinishRequest {
        sources,
        prepared_provider_selections,
        prelude_reuse,
    } = request;

    let capture_tail =
        frozen_tail_commit
            .as_ref()
            .map(|(pending, _, _, pre_identities, added_identities)| {
                crate::elaboration::TailStorageCapture {
                    first_machine_id: pending.first_machine_id,
                    last_machine_id: pending.last_machine_id,
                    pre_identities,
                    added_identities,
                }
            });
    let captured_elab = crate::elaboration::finish_side_table_storage(
        entry,
        &mut elaboration,
        crate::elaboration::FinishSideTableStorageOptions {
            sources,
            prelude_ledger: prelude_reuse.finished_storage,
            frozen_tail: frozen_tail_hit
                .as_ref()
                .map(|tail| tail.elaboration.as_ref()),
            capture_tail,
        },
    )?;
    if let (Some(snapshot), Some((pending, tail_names, tail_calls, _, _)), Some(frozen_elab)) = (
        prelude_reuse.declarations,
        frozen_tail_commit,
        captured_elab,
    ) {
        snapshot.record_tail_plan(
            pending,
            tail_names,
            tail_calls,
            std::sync::Arc::new(frozen_elab),
        );
    }
    if !extra_roots.policy_machines.is_empty() {
        populate_side_table_proof_scope(
            &mut elaboration,
            semantic_vocabulary::compiler_evaluation::DeclarationCustody::Missing,
            sources.map(|files| (&extra_roots, files)),
        );
    }
    apply_post_storage(
        entry,
        &mut elaboration,
        prepared_provider_selections,
        post_storage,
    )?;
    elaboration.private_helpers = extra_roots
        .private_helpers
        .iter()
        .copied()
        .filter(|machine| *machine != entry || !has_entry_specialization)
        .collect();
    if publication == terminal_codec::TerminalPublication::Invocation
        && let Some(files) = sources
    {
        populate_side_table_proof_scope(
            &mut elaboration,
            semantic_vocabulary::compiler_evaluation::DeclarationCustody::UnownedUser,
            Some((&extra_roots, files)),
        );
    }
    Ok(SideTableLoweredOutput {
        elaboration,
        mathematics,
        extra_roots,
        requirements,
        calls,
        scratch_stats,
    })
}
