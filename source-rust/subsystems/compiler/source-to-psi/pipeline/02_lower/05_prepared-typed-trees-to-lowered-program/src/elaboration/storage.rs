// Runs post-lowering ownership walks, sum disposal expansion, displaced-store
// expansion, cleanup-roster convergence, and final claim, write-frame, and
// suspension-crossing publication on a lowered Terminal Psi module.

use crate::{
    Elaboration, MachineNames, MachineSources, lower, publication, references, sum_disposal,
};
use arena::IdTable;
use semantic_vocabulary::MachineId;
use terminal_check_tables::{Checked, Construct, Refusal, RefusalReason};

/// `further` receives every machine whose storage plan is refused as not
/// supported after the first, which is the refusal returned; the plan of
/// each later machine is still made, so one compilation names them all.
#[allow(clippy::too_many_arguments)]
pub(super) fn finish_storage(
    diagnostic: MachineId,
    elaboration: &mut Elaboration,
    further: &mut Vec<Refusal>,
    carried: Option<terminal_semantics::ReusableModuleAnalyses>,
    finished_slots: &[bool],
    spliced_origins: &[(MachineId, semantic_vocabulary::OperationId, u32, u32)],
    spliced_contract_updates: &[((terminal_psi::TerminalIdentityIndex, [u8; 32]), [u8; 32])],
    keep_retained_analyses: bool,
    parallel: bool,
) -> Checked<Option<terminal_semantics::ReusableModuleAnalyses>> {
    elaboration.with_provisional_provider_candidates(|elaboration| {
        finish_storage_inner(
            diagnostic,
            elaboration,
            further,
            carried,
            finished_slots,
            spliced_origins,
            spliced_contract_updates,
            keep_retained_analyses,
            parallel,
        )
    })
}

#[allow(clippy::too_many_arguments)]
fn finish_storage_inner(
    diagnostic: MachineId,
    elaboration: &mut Elaboration,
    further: &mut Vec<Refusal>,
    carried: Option<terminal_semantics::ReusableModuleAnalyses>,
    finished_slots: &[bool],
    spliced_origins: &[(MachineId, semantic_vocabulary::OperationId, u32, u32)],
    spliced_contract_updates: &[((terminal_psi::TerminalIdentityIndex, [u8; 32]), [u8; 32])],
    keep_retained_analyses: bool,
    parallel: bool,
) -> Checked<Option<terminal_semantics::ReusableModuleAnalyses>> {
    let mut unsupported: Vec<Refusal> = Vec::new();
    let names = &elaboration.names;
    let module = &mut elaboration.module;
    let tables = &mut elaboration.tables;
    let sources = &mut elaboration.sources;
    let has_finished = finished_slots.iter().any(|&done| done);
    let unfinished_slots: Vec<usize> = if has_finished {
        (0..module.machines.len())
            .filter(|&slot| !finished_slots.get(slot).copied().unwrap_or(false))
            .collect()
    } else {
        Vec::new()
    };
    let unfinished_machine_ids: Vec<MachineId> = if has_finished {
        unfinished_slots
            .iter()
            .map(|&slot| module.machines[slot].id)
            .collect()
    } else {
        Vec::new()
    };
    let mut finished_machine_ids = arena::IdSet::<MachineId>::new();
    if has_finished {
        for (slot, machine) in module.machines.iter().enumerate() {
            if finished_slots.get(slot).copied().unwrap_or(false) {
                finished_machine_ids.insert(machine.id);
            }
        }
    }
    let (carried, dirty) = sum_disposal::expand_unmatched_sums(
        module,
        &elaboration.nominal_calls,
        tables,
        sources,
        carried,
        Vec::new(),
        has_finished.then_some(unfinished_slots.as_slice()),
        parallel,
    )?;
    let (carried, ends_dirty) = references::ends::install(
        module,
        &elaboration.nominal_calls,
        tables,
        sources,
        further,
        carried,
        &dirty,
        if has_finished {
            references::ends::ReferenceEndScope::Only(&unfinished_machine_ids)
        } else {
            references::ends::ReferenceEndScope::All
        },
        parallel,
    )?;
    // `default_obligations::install` flushes `ends_dirty` into `carried`
    // without editing `module`, so downstream passes receive a warm bundle.
    let (carried, data_requires_origins) = references::default_obligations::install(
        module,
        &elaboration.nominal_calls,
        &elaboration.data_type_requires_origins,
        tables,
        sources,
        carried,
        &ends_dirty,
        finished_slots,
        spliced_origins,
        parallel,
    )?;
    elaboration.data_requires_origins = data_requires_origins;
    let (carried, displaced_dirty) = expand_displaced_stores(
        module,
        &elaboration.nominal_calls,
        tables,
        sources,
        carried,
        &[],
        finished_slots,
        parallel,
    )?;
    let mut summary_changed_machines: Vec<MachineId> = displaced_dirty
        .iter()
        .map(|&slot| module.machines[slot].id)
        .collect();
    let (carried, dirty) = if !displaced_dirty.is_empty() {
        sum_disposal::expand_unmatched_sums(
            module,
            &elaboration.nominal_calls,
            tables,
            sources,
            carried,
            displaced_dirty,
            None,
            parallel,
        )?
    } else if !ends_dirty.is_empty() {
        sum_disposal::expand_unmatched_sums(
            module,
            &elaboration.nominal_calls,
            tables,
            sources,
            carried,
            Vec::new(),
            Some(&ends_dirty),
            parallel,
        )?
    } else {
        (carried, Vec::new())
    };
    summary_changed_machines.extend(dirty.iter().map(|&slot| module.machines[slot].id));
    let mut carried = carried;
    let mut dirty = dirty;
    // Installing edge cleanup actions (`DiscardRoot`, `RetireHome`,
    // `InvokeOwned`) kills the discarded carriers in `descriptor_results`
    // (`attach_successor_cleanup_definitions`), which can expose parent
    // descriptors whose last surviving child was carried by that edge.
    // Re-install any newly exposed dead stored references and refresh storage
    // plans until the cleanup rosters and reference-end dispositions converge.
    // @Robustness: `MAX_STORAGE_CONVERGENCE_ROUNDS = 16` bounds the fixpoint
    // loop so a pathological cleanup/reference-end cycle cannot spin forever.
    const MAX_STORAGE_CONVERGENCE_ROUNDS: usize = 16;
    // Precompute once whether each machine can ever hold borrowed storage and
    // whether the module tracks native addresses (`BorrowAt`). A machine with
    // no borrowed storage cannot expose a newly dead stored reference when
    // non-invoking `DiscardRoot`/`RetireHome` rosters are installed, and when
    // the module also has no native-address tracking its descriptor rows and
    // summaries are empty and invariant across those local roster edits.
    let module_tracks_native_addresses = module.machines.iter().any(|body| {
        body.operations()
            .any(|operation| matches!(operation.kind, terminal_psi::OperationKind::BorrowAt { .. }))
    });
    let type_has_borrowed_storage: Vec<bool> = {
        let type_index = terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
            &module.types.structural_types,
        );
        module
            .types
            .structural_types
            .iter()
            .map(|decl| type_index.has_borrowed_storage(decl.id))
            .collect()
    };
    let structural_types_dense = module
        .types
        .structural_types
        .iter()
        .enumerate()
        .all(|(slot, decl)| usize::try_from(decl.id.get() - 1).ok() == Some(slot));
    let type_id_has_borrowed = |ty: semantic_vocabulary::StructuralTypeId| -> bool {
        if !structural_types_dense {
            return true;
        }
        usize::try_from(ty.get() - 1)
            .ok()
            .and_then(|slot| type_has_borrowed_storage.get(slot).copied())
            .unwrap_or(true)
    };
    let machine_has_borrowed_storage: IdTable<MachineId, bool> = {
        let mut table = IdTable::default();
        for machine in &module.machines {
            let has_borrowed = machine
                .structural_parameters
                .iter()
                .map(|parameter| parameter.structural_type)
                .chain(machine.blocks.iter().flat_map(|block| {
                    block
                        .structural_parameters
                        .iter()
                        .map(|parameter| parameter.structural_type)
                        .chain(block.operations.iter().filter_map(|operation| {
                            operation
                                .result
                                .structural()
                                .map(|result| result.structural_type)
                        }))
                }))
                .any(type_id_has_borrowed);
            table.push(has_borrowed);
        }
        table
    };
    // A successful plan that did not alter any caller-visible summary has no
    // further local work unless follow-up reference-end installation edits the
    // machine or one of its graph inputs changes. Keep only its read set so
    // wave ordering and within-round invalidation still see every edge.
    let mut settled: IdTable<MachineId, Option<Vec<MachineId>>> = if has_finished {
        let mut table = IdTable::default();
        for (slot, _) in module.machines.iter().enumerate() {
            table.push(
                finished_slots
                    .get(slot)
                    .copied()
                    .unwrap_or(false)
                    .then(Vec::new),
            );
        }
        table
    } else {
        IdTable::default()
    };
    for _ in 0..MAX_STORAGE_CONVERGENCE_ROUNDS {
        let mut rosters_changed_machines: Vec<MachineId> = Vec::new();
        let mut unchanged = if parallel || has_finished {
            sources.map(|_, _| None)
        } else {
            IdTable::default()
        };
        let (next_carried, next_dirty) = {
            let sources = &*sources;
            lower::machine_order::plan_then_apply_speculative_outcomes(
                lower::machine_order::MachineOrderPass {
                    module,
                    nominal_calls: &elaboration.nominal_calls,
                    parallel,
                    carried,
                    dirty: &dirty,
                },
                |machine| {
                    let graphed_machines = settled.get_mut(machine)?.take()?;
                    Some(Ok(Ok(terminal_semantics::plain_affine::Plan {
                        graphed_machines,
                        ..Default::default()
                    })))
                },
                |walks, machine| storage_plan(walks, machine, names, sources),
                |plan| match plan {
                    Ok(Ok(plan)) => Some(plan.graphed_machines.as_slice()),
                    _ => None,
                },
                |machine, plan| {
                    if has_finished && finished_machine_ids.contains(machine.id) {
                        if let Some(reads) = unchanged.get_mut(machine.id) {
                            *reads = Some(Vec::new());
                        }
                        return Ok(lower::machine_order::ApplyOutcome::Unchanged);
                    }
                    match plan? {
                        Ok(plan) => {
                            let (mut outcome, changed_rosters) = install_storage_plan_outcome(
                                machine,
                                &plan,
                                module_tracks_native_addresses,
                                &type_id_has_borrowed,
                            )?;
                            let has_borrowed =
                                machine_has_borrowed_storage.get(machine.id) != Some(&false);
                            if outcome == lower::machine_order::ApplyOutcome::AffectsCallers {
                                summary_changed_machines.push(machine.id);
                            } else if changed_rosters {
                                if has_borrowed {
                                    rosters_changed_machines.push(machine.id);
                                } else if !module_tracks_native_addresses
                                    && outcome == lower::machine_order::ApplyOutcome::LocalOnly
                                {
                                    outcome = lower::machine_order::ApplyOutcome::AnalysisInvariant;
                                }
                            }
                            if outcome != lower::machine_order::ApplyOutcome::AffectsCallers
                                && let Some(reads) = unchanged.get_mut(machine.id)
                            {
                                *reads = Some(plan.graphed_machines);
                            }
                            Ok(outcome)
                        }
                        // An unsupported walk is reported beside the first one and
                        // the next machine is planned; any other refusal ends the loop.
                        Err(refused) if refused.reason == RefusalReason::Unsupported => {
                            unsupported.push(refused);
                            Ok(lower::machine_order::ApplyOutcome::Unchanged)
                        }
                        Err(refused) => Err(refused),
                    }
                },
            )?
        };
        carried = next_carried;
        dirty = next_dirty;
        if !unsupported.is_empty() {
            // Before reporting a storage-planning unsupported fallback (such as
            // component cleanup on an opened qualified root), check whether the
            // lowered module already violates a structural qualification or access
            // policy rule so an illegal access is reported as a Violation rather
            // than masked as `not supported yet`.
            if let Err(error) =
                terminal_semantics::structural_qualifications::validate_shape(module)
                && let Some(violation) = error.violation
            {
                use terminal_semantics::structural_qualifications::QualificationViolation;
                let (machine, concerns, source_span) = match violation {
                    QualificationViolation::Operation { machine, operation } => (
                        machine,
                        Construct::Operation(operation),
                        sources
                            .get(machine)
                            .and_then(|source| source.operations.get(operation))
                            .and_then(|origin| origin.span()),
                    ),
                    QualificationViolation::Block { machine, block } => {
                        (machine, Construct::Block(block), None)
                    }
                    QualificationViolation::Establishment(denied)
                    | QualificationViolation::FreshContent(denied) => (
                        denied.machine,
                        Construct::Edge(denied.edge),
                        sources
                            .get(denied.machine)
                            .and_then(|source| source.edges.get(denied.edge))
                            .and_then(|origin| origin.span()),
                    ),
                    QualificationViolation::Conservation { machine, .. } => {
                        (machine, Construct::Machine, None)
                    }
                };
                return Err(Refusal {
                    reason: RefusalReason::Violation,
                    site: terminal_check_tables::RefusalSite::Machine(machine, concerns),
                    source_span,
                    detail: error.detail.to_owned(),
                    obligation: None,
                });
            }
            let first = unsupported.remove(0);
            further.append(&mut unsupported);
            return Err(first);
        }
        if rosters_changed_machines.is_empty() && summary_changed_machines.is_empty() {
            break;
        }
        // Non-invoking `DiscardRoot` / `RetireHome` roster edits only change
        // local edge definitions in the edited machine; `InvokeOwned` cleanup
        // actions, displaced stores, and unmatched-sum expansions can affect
        // callers as well, so re-scan their reverse-caller closure too.
        let (next_carried, follow_up_ends_dirty) = references::ends::install(
            module,
            &elaboration.nominal_calls,
            tables,
            sources,
            further,
            carried,
            &dirty,
            references::ends::ReferenceEndScope::Affected {
                local_only: &rosters_changed_machines,
                summary_changed: &summary_changed_machines,
            },
            parallel,
        )?;
        carried = next_carried;
        dirty.clear();
        if follow_up_ends_dirty.is_empty() {
            break;
        }
        // Expansion is restricted to the machines with new reference ends.
        // Treat all of them as changed, even if a walk consumes their dirty slots.
        let mut invalidated = arena::IdSet::new();
        for machine in summary_changed_machines.drain(..).chain(
            follow_up_ends_dirty
                .iter()
                .map(|&slot| module.machines[slot].id),
        ) {
            invalidated.insert(machine);
        }
        for (machine, reads) in unchanged.iter_mut() {
            if invalidated.contains(machine)
                || reads.as_ref().is_some_and(|dependencies| {
                    dependencies.iter().any(|id| invalidated.contains(*id))
                })
            {
                *reads = None;
            }
        }
        settled = unchanged;
        let (next_carried, next_dirty) = sum_disposal::expand_unmatched_sums(
            module,
            &elaboration.nominal_calls,
            tables,
            sources,
            carried,
            follow_up_ends_dirty.clone(),
            Some(&follow_up_ends_dirty),
            parallel,
        )?;
        summary_changed_machines.extend(next_dirty.iter().map(|&slot| module.machines[slot].id));
        carried = next_carried;
        dirty = next_dirty;
    }
    let carried = publication::claims::publish(
        diagnostic,
        publication::claims::ClaimOrigins { sources, names },
        module,
        &elaboration.nominal_calls,
        carried,
        &dirty,
        finished_slots,
        parallel,
    )?;
    // Reuse already-built module analyses for write-frame inference, then
    // overlap dropping the retained analyses with suspension crossings and
    // unoptimized behavior capture on large parallel modules.
    let retained_analyses = lower::publish_write_frames(
        module,
        tables,
        &elaboration.static_reach_parameters,
        &mut elaboration.generic_callable_declarations,
        carried,
        &dirty,
        finished_slots,
        spliced_contract_updates,
    )?;
    let finish_tail = |module: &mut terminal_psi::TerminalModule| -> Checked<()> {
        lower::suspension::publish_crossings(module).map_err(|detail| Refusal {
            reason: RefusalReason::Unsupported,
            site: terminal_check_tables::RefusalSite::Machine(diagnostic, Construct::Machine),
            source_span: None,
            detail: detail.to_owned(),
            obligation: None,
        })?;
        let capture = terminal_psi::UnoptimizedMachineBehavior::capture;
        module.execution.unoptimized_behavior = if parallel && module.machines.len() >= 32 {
            use worker_budget::prelude::*;
            module.machines.par_iter().map(capture).collect()
        } else {
            module.machines.iter().map(capture).collect()
        };
        Ok(())
    };
    let returned_analyses = if keep_retained_analyses {
        retained_analyses
    } else {
        if parallel && let Some(reusable) = retained_analyses {
            let _ = std::thread::Builder::new()
                .name(String::from("psi-drop-analyses"))
                .spawn(move || drop(reusable));
        } else {
            drop(retained_analyses);
        }
        None
    };
    finish_tail(module)?;
    Ok(returned_analyses)
}

/// The storage plan of `machine`: `Ok(Err(_))` when its ownership walk
/// refuses, which `finish_storage` may report beside other refusals, and
/// `Err(_)` when the stores it plans cannot be validated, which ends storage.
fn storage_plan(
    walks: &lower::machine_order::ModuleWalks<'_>,
    machine: &terminal_psi::TerminalMachine,
    names: &IdTable<MachineId, MachineNames>,
    sources: &IdTable<MachineId, MachineSources>,
) -> Checked<Checked<terminal_semantics::plain_affine::Plan>> {
    let module = walks.module();
    let walks = walks.affine(machine.id);
    let plan = walks.and_then(|walks| walks.plan()).map_err(|error| {
        let refusal = lower::machine_order::WalkRefusal::new(&error);
        let origin = refusal.origin(sources.get(machine.id));
        let operation = match refusal.concerns {
            Construct::Operation(at) => machine
                .operations()
                .find(|operation| operation.id == at)
                .map(|operation| {
                    terminal_semantics::OperationSemanticTag::for_operation(&operation.kind).name()
                }),
            Construct::Edge(_) => Some("control-flow edge"),
            _ => None,
        };
        // A linear value lost on an edge with no written position (the
        // end of a body) is reported where the value was made: the call
        // whose result `_ =` drops, or the construction a local holds.
        let source_span = origin.and_then(|origin| origin.span()).or_else(|| {
            let terminal_semantics::plain_affine::Error::Unconsumed { place, .. } = error else {
                return None;
            };
            let (producer, _) = machine
                .structural_place(place)?
                .kind
                .as_operation_result()?;
            sources.get(machine.id)?.operations.get(producer)?.span()
        });
        let detail = refusal.detail;
        terminal_check_tables::Refusal {
            reason: refusal.reason,
            site: terminal_check_tables::RefusalSite::Machine(machine.id, refusal.concerns),
            source_span,
            detail: {
                let detail = match operation {
                    Some(operation) => format!("while checking {operation}: {detail}"),
                    None => detail.to_owned(),
                };
                match names.get(machine.id) {
                    Some(name) => {
                        format!("while checking storage in `{}`: {detail}", name.machine)
                    }
                    None => detail,
                }
            },
            obligation: None,
        }
    });
    let plan = match plan {
        Ok(plan) => plan,
        Err(refused) => return Ok(Err(refused)),
    };
    terminal_semantics::validate_structural_store_values(
        machine,
        &module.types.structural_types,
        &plan.stores,
    )
    .map_err(|error| match error {
        terminal_semantics::StructuralStoreValueError::SourceDeclaration(place) => Refusal {
            reason: RefusalReason::ForeignIdentity,
            site: terminal_check_tables::RefusalSite::Machine(machine.id, Construct::Machine),
            source_span: None,
            detail: format!("replacement input {place:?} has no unique source declaration"),
            obligation: None,
        },
        terminal_semantics::StructuralStoreValueError::CannotDiscard {
            operation,
            multiplicity,
        } => {
            let linear = multiplicity == terminal_psi::StructuralMultiplicity::Linear;
            Refusal {
                reason: if linear { RefusalReason::Violation } else { RefusalReason::Unsupported },
                site: terminal_check_tables::RefusalSite::Machine(machine.id, Construct::Operation(operation)),
                source_span: sources.get(machine.id)
                    .and_then(|source| source.operations.get(operation))
                    .and_then(|origin| origin.span()),
                detail: if linear {
                    terminal_semantics::plain_affine::Error::linear_replacement_message()
                } else {
                    "replacement input does not have the checked discardability required by this store"
                }.into(),
                obligation: None,
            }
        },
    })?;
    Ok(Ok(plan))
}

fn install_storage_plan_outcome(
    machine: &mut terminal_psi::TerminalMachine,
    plan: &terminal_semantics::plain_affine::Plan,
    module_tracks_native_addresses: bool,
    type_id_has_borrowed: &impl Fn(semantic_vocabulary::StructuralTypeId) -> bool,
) -> Checked<(lower::machine_order::ApplyOutcome, bool)> {
    let (any_changed, successor_borrowed_rosters_changed, invoke_owned_changed) =
        install_storage_plan_detail(
            machine,
            plan,
            module_tracks_native_addresses,
            type_id_has_borrowed,
        )?;
    // `StoreStructuralField::disposition`, non-`InvokeOwned` cleanup actions on
    // non-successor exit/return/crash edges, and non-`InvokeOwned` cleanup
    // actions on successor edges whose discarded roots cannot carry borrowed
    // storage (when the module tracks no native addresses) cannot alter any
    // borrowed-storage descriptor slot, call fence, or reference-end candidate.
    // Those edits commit back to `module.machines` while leaving
    // `ModuleAnalyses` warm and require no follow-up reference-end re-scan.
    let outcome = if invoke_owned_changed {
        lower::machine_order::ApplyOutcome::AffectsCallers
    } else if successor_borrowed_rosters_changed {
        lower::machine_order::ApplyOutcome::LocalOnly
    } else if any_changed {
        lower::machine_order::ApplyOutcome::AnalysisInvariant
    } else {
        lower::machine_order::ApplyOutcome::Unchanged
    };
    Ok((outcome, successor_borrowed_rosters_changed))
}

/// Returns `(any_changed, successor_borrowed_rosters_changed, invoke_owned_changed)`.
/// Only `InvokeOwned` cleanup actions (and any roster edit on an edge that
/// already holds an `InvokeOwned`, which could shift its action ordinal) are
/// read by `adapt_cleanup_rosters` and `CallFences`; only successor-edge
/// rosters whose discarded root can carry borrowed storage (or any successor
/// edit when native addresses are tracked) can expose new reference-end
/// candidates or alter borrowed-storage descriptor dataflow.
fn install_storage_plan_detail(
    machine: &mut terminal_psi::TerminalMachine,
    plan: &terminal_semantics::plain_affine::Plan,
    module_tracks_native_addresses: bool,
    type_id_has_borrowed: &impl Fn(semantic_vocabulary::StructuralTypeId) -> bool,
) -> Checked<(bool, bool, bool)> {
    let has_scheduled_roots = plan.scheduled_roots != arena::IdSet::new();
    if plan.stores.is_empty() && plan.cleanup.is_empty() && !has_scheduled_roots {
        return Ok((false, false, false));
    }
    let place_borrowed_flags: Vec<(semantic_vocabulary::PlaceId, bool)> =
        if module_tracks_native_addresses {
            Vec::new()
        } else {
            machine
                .structural_places
                .iter()
                .map(|decl| {
                    (
                        decl.id,
                        machine
                            .structural_place_type(decl.id)
                            .is_none_or(type_id_has_borrowed),
                    )
                })
                .collect()
        };
    let place_has_borrowed = |place: semantic_vocabulary::PlaceId| -> bool {
        if module_tracks_native_addresses {
            return true;
        }
        usize::try_from(place.get() - 1)
            .ok()
            .and_then(|slot| place_borrowed_flags.get(slot))
            .filter(|&&(id, _)| id == place)
            .or_else(|| place_borrowed_flags.iter().find(|&&(id, _)| id == place))
            .is_none_or(|&(_, flag)| flag)
    };
    // Receiving storage may be intact or exactly vacated by a preceding
    // move. Install the mode reconstructed from the final ownership
    // frontier; source syntax alone cannot distinguish them. The checker
    // independently reconstructs these modes and the disposal schedule.
    let update_stores = !plan.stores.is_empty();
    let update_rosters = has_scheduled_roots || !plan.cleanup.is_empty();
    let mut stores_changed = false;
    let mut rosters_changed = false;
    let mut successor_borrowed_rosters_changed = false;
    let mut invoke_owned_changed = false;
    for block in &mut machine.blocks {
        if update_stores {
            for operation in &mut block.operations {
                if let terminal_psi::OperationKind::StoreStructuralField { disposition, .. } =
                    &mut operation.kind
                    && let Ok(position) = plan
                        .stores
                        .binary_search_by_key(&operation.id, |(operation, _)| *operation)
                    && *disposition != plan.stores[position].1
                {
                    *disposition = plan.stores[position].1;
                    stores_changed = true;
                }
            }
        }
        if update_rosters {
            let successor_edges: Vec<semantic_vocabulary::EdgeId> = block
                .terminator
                .successor_edge_iter()
                .map(|(edge, _)| edge)
                .collect();
            for (edge, actions) in block.terminator.cleanup_rosters_mut() {
                let scheduled = plan
                    .cleanup
                    .binary_search_by_key(&edge, |(edge, _)| *edge)
                    .map_or(&[][..], |position| plan.cleanup[position].1.as_slice());
                if !actions.is_empty() && cleanup_already_installed(actions, scheduled, plan) {
                    continue;
                }
                let is_successor_edge = successor_edges.contains(&edge);
                let had_invoke_owned = actions.iter().any(|action| {
                    matches!(
                        action,
                        terminal_psi::TerminalAffineCleanupAction::InvokeOwned(_)
                    )
                });
                let mut edge_changed = false;
                let mut edge_borrowed_changed = false;
                if has_scheduled_roots && !actions.is_empty() {
                    let before = actions.len();
                    actions.retain(|action| {
                        if plan.scheduled_roots.contains(action.place()) {
                            if is_successor_edge
                                && !edge_borrowed_changed
                                && place_has_borrowed(action.place())
                            {
                                edge_borrowed_changed = true;
                            }
                            false
                        } else {
                            true
                        }
                    });
                    if actions.len() != before {
                        edge_changed = true;
                    }
                }
                if !scheduled.is_empty() {
                    for action in scheduled {
                        if matches!(
                            action,
                            terminal_psi::TerminalAffineCleanupAction::InvokeOwned(_)
                        ) {
                            invoke_owned_changed = true;
                        } else if is_successor_edge
                            && !edge_borrowed_changed
                            && place_has_borrowed(action.place())
                        {
                            edge_borrowed_changed = true;
                        }
                    }
                    actions.extend(scheduled.iter().cloned());
                    edge_changed = true;
                }
                if edge_changed {
                    rosters_changed = true;
                    if had_invoke_owned {
                        invoke_owned_changed = true;
                    }
                    if edge_borrowed_changed {
                        successor_borrowed_rosters_changed = true;
                    }
                }
            }
        }
    }
    Ok((
        stores_changed || rosters_changed,
        successor_borrowed_rosters_changed,
        invoke_owned_changed,
    ))
}

/// Expand occupied structural replacements through `@mutable` storage whose
/// displaced value requires cleanup (such as a sum holding a `dropped by`
/// linear payload) into `MoveStructuralField` + `StoreStructuralField(Vacant)`.
///
/// `terminal-psi/ownership.md#borrowed-storage-restoration`: whole-value
/// assignment displacing an obligation through an exclusive loan is the same
/// window rooted at the loan itself: the move vacates the storage, the store
/// reseats it, and the displaced affine/droppable value owes ordinary disposal
/// on the following edge (where `sum_disposal::expand_unmatched_sums` expands
/// runtime-selected sum cleanup). Un-droppable linear values are not expanded
/// so `validate_structural_store_values` still rejects them.
#[allow(clippy::too_many_arguments)]
fn expand_displaced_stores(
    module: &mut terminal_psi::TerminalModule,
    nominal_calls: &[terminal_psi::generic_calls::NominalCallType],
    tables: &mut terminal_check_tables::CheckTables,
    sources: &mut IdTable<MachineId, MachineSources>,
    carried: Option<terminal_semantics::ReusableModuleAnalyses>,
    dirty_in: &[usize],
    finished_slots: &[bool],
    parallel: bool,
) -> Checked<(
    Option<terminal_semantics::ReusableModuleAnalyses>,
    Vec<usize>,
)> {
    use semantic_vocabulary::{OperationId, PlaceId, StructuralFieldId, StructuralPlaceKind};
    use terminal_check_tables::ProgramPoint;
    use terminal_check_tables::bindings::{PlaceOrigin, PlaceRow};
    use terminal_psi::{
        Operation, OperationKind, OperationResult, StructuralAccess, StructuralArgument,
        StructuralMultiplicity, StructuralOperationResult, StructuralPathSegment,
        StructuralPlaceDeclaration, StructuralStoreDisposition,
    };

    let has_non_discardable_type = module
        .types
        .structural_types
        .iter()
        .any(|ty| !ty.no_code_affine_cleanup && !ty.descriptor_cleanup);
    if !has_non_discardable_type {
        return Ok((carried, Vec::new()));
    }

    type Displacement = (
        OperationId,
        PlaceId,
        Vec<StructuralPathSegment>,
        Option<StructuralFieldId>,
        semantic_vocabulary::StructuralTypeId,
        StructuralMultiplicity,
        bool,
    );

    // Every condition except whether the store actually overwrites an occupied
    // slot (`ReplaceDiscardable`) is static. Filter each machine's stores up
    // front so machines whose stores are all discardable or local never run an
    // ownership walk here.
    let type_index = terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
        &module.types.structural_types,
    );
    let mut candidate_machines: Vec<(usize, Vec<Displacement>)> = Vec::new();
    for (machine_index, machine) in module.machines.iter().enumerate() {
        if finished_slots.get(machine_index).copied().unwrap_or(false) {
            continue;
        }
        let mut candidates = Vec::new();
        for op in machine.operations() {
            let OperationKind::StoreStructuralField {
                destination,
                path,
                field,
                value,
                ..
            } = &op.kind
            else {
                continue;
            };
            let crosses_referent = path.contains(&StructuralPathSegment::Referent);
            let is_mutable_borrow_param = !crosses_referent
                && machine
                    .structural_parameters
                    .iter()
                    .chain(machine.block_structural_parameters())
                    .any(|parameter| {
                        parameter.place == *destination
                            && parameter.access == StructuralAccess::MutableBorrow
                    });
            let borrowed_window = is_mutable_borrow_param || crosses_referent;
            if terminal_semantics::structural_store_value_admitted(
                machine,
                &type_index,
                StructuralStoreDisposition::ReplaceDiscardable,
                value.place,
            ) {
                continue;
            }
            let Some((structural_type, multiplicity)) = machine
                .structural_parameters
                .iter()
                .chain(machine.block_structural_parameters())
                .find(|parameter| parameter.place == value.place)
                .map(|parameter| (parameter.structural_type, parameter.multiplicity))
                .or_else(|| {
                    machine.operations().find_map(|operation| {
                        operation
                            .result
                            .structural()
                            .filter(|result| result.place == value.place)
                            .map(|result| (result.structural_type, result.multiplicity))
                    })
                })
            else {
                continue;
            };
            let Some(declaration) = module
                .types
                .structural_types
                .get(structural_type.get().saturating_sub(1) as usize)
                .filter(|decl| decl.id == structural_type)
            else {
                continue;
            };
            if multiplicity == StructuralMultiplicity::Linear
                && declaration.nominal_cleanup.is_none()
            {
                continue;
            }
            candidates.push((
                op.id,
                *destination,
                path.clone(),
                *field,
                structural_type,
                multiplicity,
                borrowed_window,
            ));
        }
        if !candidates.is_empty() {
            candidate_machines.push((machine_index, candidates));
        }
    }
    if candidate_machines.is_empty() {
        return Ok((carried, Vec::new()));
    }

    let (per_machine, carried) = {
        let walks = lower::machine_order::ModuleWalks::from_reusable(
            module,
            nominal_calls,
            carried,
            dirty_in,
        );
        let filter_machine =
            |(machine_index, candidates): (usize, Vec<Displacement>)| -> Option<(usize, Vec<Displacement>)> {
                let machine = &module.machines[machine_index];
                let Ok(plan) = walks.affine(machine.id).and_then(|walks| walks.plan()) else {
                    return None;
                };
                let displacements: Vec<Displacement> = candidates
                    .into_iter()
                    .filter(|(op_id, ..)| {
                        plan.stores
                            .binary_search_by_key(op_id, |(id, _)| *id)
                            .ok()
                            .is_some_and(|pos| {
                                plan.stores[pos].1
                                    == StructuralStoreDisposition::ReplaceDiscardable
                            })
                    })
                    .collect();
                (!displacements.is_empty()).then_some((machine_index, displacements))
            };
        let per_machine: Vec<(usize, Vec<Displacement>)> =
            if parallel && candidate_machines.len() >= 2 && worker_budget::current_workers() > 1 {
                use worker_budget::prelude::*;
                let mut found: Vec<_> = candidate_machines
                    .into_par_iter()
                    .with_max_len(1)
                    .filter_map(filter_machine)
                    .collect();
                if found.len() > 1 && !found.is_sorted_by_key(|(machine_index, _)| *machine_index) {
                    found.sort_unstable_by_key(|(machine_index, _)| *machine_index);
                }
                found
            } else {
                candidate_machines
                    .into_iter()
                    .filter_map(filter_machine)
                    .collect()
            };
        (per_machine, walks.into_reusable())
    };

    let mut dirty = Vec::new();
    for (machine_index, mut displacements) in per_machine {
        if displacements.len() > 1 && !displacements.is_sorted_by_key(|(op_id, ..)| *op_id) {
            displacements.sort_unstable_by_key(|(op_id, ..)| *op_id);
        }
        let machine = &mut module.machines[machine_index];
        let owner = machine.id;
        let Some(machine_tables) = tables.machines.get_mut(owner) else {
            continue;
        };
        let Some(machine_sources) = sources.get_mut(owner) else {
            continue;
        };
        let mut relocated = Vec::new();
        for block in &mut machine.blocks {
            let block_hits = block
                .operations
                .iter()
                .filter(|operation| {
                    displacements
                        .binary_search_by_key(&operation.id, |(op_id, ..)| *op_id)
                        .is_ok()
                })
                .count();
            if block_hits == 0 {
                continue;
            }
            let mut before = ProgramPoint::BlockEntry(block.id);
            let old = std::mem::take(&mut block.operations);
            let mut operations = Vec::with_capacity(old.len() + block_hits);
            for operation in old {
                if let Ok(position) =
                    displacements.binary_search_by_key(&operation.id, |(op_id, ..)| *op_id)
                {
                    let (
                        _,
                        destination,
                        ref path,
                        field,
                        structural_type,
                        multiplicity,
                        borrowed_window,
                    ) = displacements[position];
                    let origin = machine_sources
                        .operations
                        .get(operation.id)
                        .copied()
                        .unwrap_or(terminal_check_tables::program::SourceOrigin::Unpositioned(
                            terminal_check_tables::program::Unpositioned::ReferenceLastUse,
                        ));
                    let move_op_id = machine_sources.operations.push(origin);
                    let next_place = u64::try_from(machine.structural_places.len() + 1)
                        .ok()
                        .and_then(PlaceId::new)
                        .ok_or_else(|| Refusal {
                            reason: RefusalReason::Unsupported,
                            site: terminal_check_tables::RefusalSite::Machine(
                                owner,
                                Construct::Operation(operation.id),
                            ),
                            source_span: origin.span(),
                            detail: "displaced replacement place identity overflows".into(),
                            obligation: None,
                        })?;
                    machine.structural_places.push(StructuralPlaceDeclaration {
                        id: next_place,
                        kind: StructuralPlaceKind::OperationResult {
                            producer: move_op_id,
                            structural_type,
                        },
                    });
                    let exact = machine_tables.places.push(PlaceRow {
                        origin: PlaceOrigin::Root(next_place),
                        children: terminal_check_tables::bindings::Children::Empty,
                    });
                    let pushed_root = machine_tables.roots.push(exact);
                    debug_assert_eq!(pushed_root, next_place);
                    operations.push(Operation::unsuspended(
                        move_op_id,
                        OperationResult::Structural(Box::new(StructuralOperationResult {
                            place: next_place,
                            structural_type,
                            multiplicity,
                            qualifications: Vec::new(),
                            projected_qualifications: Vec::new(),
                            additional_input_qualifications: Vec::new(),
                            qualification_establishments: Vec::new(),
                            claims: Vec::new(),
                        })),
                        if borrowed_window {
                            OperationKind::MoveStructuralField {
                                source: destination,
                                path: path.clone(),
                                field,
                            }
                        } else {
                            let mut source_path = path.clone();
                            if let Some(field_id) = field {
                                let identity =
                                    module.types.structural_types.iter().find_map(|decl| {
                                        decl.shape
                                            .fields()
                                            .find(|item| item.id == field_id)
                                            .map(|item| item.identity)
                                    });
                                if let Some(identity) = identity {
                                    source_path.push(StructuralPathSegment::Field(identity));
                                }
                            }
                            OperationKind::MoveStructuralValue {
                                source: StructuralArgument {
                                    place: destination,
                                    path: source_path,
                                    access: StructuralAccess::Owned,
                                },
                            }
                        },
                    ));
                    relocated.push((before, ProgramPoint::AfterOperation(move_op_id)));
                }
                before = ProgramPoint::AfterOperation(operation.id);
                operations.push(operation);
            }
            block.operations = operations;
        }
        if !relocated.is_empty() {
            if relocated.len() > 1 && !relocated.is_sorted_by_key(|(before, _)| *before) {
                relocated.sort_unstable_by_key(|(before, _)| *before);
            }
            for (_, row) in machine_tables.obligations.iter_mut() {
                if row.kind.precedes_execution()
                    && let Ok(position) =
                        relocated.binary_search_by_key(&row.created_at, |(before, _)| *before)
                {
                    row.created_at = relocated[position].1;
                }
            }
            for (_, contract) in machine_tables.collection_contracts.iter_mut() {
                if let Ok(position) =
                    relocated.binary_search_by_key(&contract.point, |(before, _)| *before)
                {
                    contract.point = relocated[position].1;
                }
            }
            dirty.push(machine_index);
        }
    }
    Ok((carried, dirty))
}

// Installation retains unscheduled actions in order, then appends the plan.
// An identical suffix alone is insufficient: each of its actions must also
// be removed by retain, and no earlier action may be removed.
fn cleanup_already_installed(
    actions: &[terminal_psi::TerminalAffineCleanupAction],
    scheduled: &[terminal_psi::TerminalAffineCleanupAction],
    plan: &terminal_semantics::plain_affine::Plan,
) -> bool {
    let Some(prefix) = actions.strip_suffix(scheduled) else {
        return false;
    };
    prefix
        .iter()
        .all(|action| !plan.scheduled_roots.contains(action.place()))
        && scheduled
            .iter()
            .all(|action| plan.scheduled_roots.contains(action.place()))
}

#[cfg(test)]
mod cleanup_tests {
    use super::*;
    use terminal_psi::TerminalAffineCleanupAction::{DiscardRoot, RetireHome};

    #[test]
    fn cleanup_requires_exact_order_and_removal_set() {
        let first = semantic_vocabulary::PlaceId::new(1).unwrap();
        let second = semantic_vocabulary::PlaceId::new(2).unwrap();
        let mut plan = terminal_semantics::plain_affine::Plan::default();
        plan.scheduled_roots.insert(second);
        let actions = [DiscardRoot(first), RetireHome(second)];
        assert!(cleanup_already_installed(&actions, &actions[1..], &plan));
        assert!(!cleanup_already_installed(&actions, &actions, &plan));
        assert!(!cleanup_already_installed(&actions, &[], &plan));
        plan.scheduled_roots.insert(first);
        assert!(!cleanup_already_installed(&actions, &actions[1..], &plan));
        assert!(!cleanup_already_installed(
            &actions,
            &[RetireHome(second), DiscardRoot(first)],
            &plan
        ));
        assert!(cleanup_already_installed(&actions, &actions, &plan));
    }
}
