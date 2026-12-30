// Runs post-lowering ownership walks, sum disposal expansion, displaced-store
// expansion, cleanup-roster convergence, and final claim, write-frame, and
// suspension-crossing publication on a lowered Terminal Psi module.

use crate::{
    Elaboration, MachineNames, MachineSources, lower, publication, references, sum_disposal,
};
use arena::IdTable;
use semantic_vocabulary::MachineId;
use terminal_check_tables::{Checked, Construct, Refusal, RefusalReason};

type Displacement = (
    semantic_vocabulary::OperationId,
    semantic_vocabulary::StructuralTypeId,
    terminal_psi::StructuralMultiplicity,
    bool,
);

type SumExpansion = (
    semantic_vocabulary::EdgeId,
    semantic_vocabulary::PlaceId,
    Box<[terminal_psi::StructuralPathSegment]>,
    semantic_vocabulary::StructuralTypeId,
);

enum StorageStepPlan {
    Ready {
        plan: terminal_semantics::plain_affine::Plan,
        precomputed_dead_successor_ok: Option<bool>,
    },
    ExpandSum(SumExpansion),
    ExpandDisplaced(Box<[Displacement]>),
    Refused(Refusal),
}

#[derive(Clone, Copy)]
pub(super) struct StorageFinishOptions<'a> {
    pub finished_slots: &'a [bool],
    pub spliced_origins: &'a [(MachineId, semantic_vocabulary::OperationId, u32, u32)],
    pub spliced_contract_updates:
        &'a [((terminal_psi::TerminalIdentityIndex, [u8; 32]), [u8; 32])],
    pub keep_retained_analyses: bool,
    pub parallel: bool,
}

/// `further` receives every machine whose storage plan is refused as not
/// supported after the first, which is the refusal returned; the plan of
/// each later machine is still made, so one compilation names them all.
pub(super) fn finish_storage(
    diagnostic: MachineId,
    elaboration: &mut Elaboration,
    further: &mut Vec<Refusal>,
    carried: Option<terminal_semantics::ReusableModuleAnalyses>,
    options: StorageFinishOptions<'_>,
) -> Checked<Option<terminal_semantics::ReusableModuleAnalyses>> {
    elaboration.with_provisional_provider_candidates(|elaboration| {
        finish_storage_inner(diagnostic, elaboration, further, carried, options)
    })
}

fn finish_storage_inner(
    diagnostic: MachineId,
    elaboration: &mut Elaboration,
    further: &mut Vec<Refusal>,
    carried: Option<terminal_semantics::ReusableModuleAnalyses>,
    options: StorageFinishOptions<'_>,
) -> Checked<Option<terminal_semantics::ReusableModuleAnalyses>> {
    let StorageFinishOptions {
        finished_slots,
        spliced_origins,
        spliced_contract_updates,
        keep_retained_analyses,
        parallel,
    } = options;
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
    // Edits below change bodies and contracts but never the type catalogue.
    let case_cleanup = sum_disposal::CaseCleanup::new(&module.types.structural_types)?;
    // Run `default_obligations::install` before `ends::install` while
    // `ModuleAnalyses` is still warm from `results::publish`; it edits no
    // machine body and `ObligationKind::DataDomain::precedes_execution()` is
    // true, so `ends::install`'s `relocate_machine_points` carries every
    // created point forward past inserted `ReleaseReference` operations.
    let (carried, data_requires_origins) = references::default_obligations::install(
        module,
        &elaboration.nominal_calls,
        &elaboration.data_type_requires_origins,
        tables,
        sources,
        carried,
        references::default_obligations::DefaultObligationReuse {
            dirty: &[],
            finished_slots,
            spliced_origins,
            parallel,
        },
    )?;
    elaboration.data_requires_origins = data_requires_origins;
    let (carried, ends_dirty, ends_sum_dirty) = references::ends::install(
        module,
        &elaboration.nominal_calls,
        tables,
        sources,
        further,
        carried,
        references::ends::ReferenceEndPass {
            case_cleanup: &case_cleanup,
            local_only_dirty: &[],
            summary_changed_dirty: &[],
            scope: if has_finished {
                references::ends::ReferenceEndScope::Only(&unfinished_machine_ids)
            } else {
                references::ends::ReferenceEndScope::All
            },
            parallel,
        },
    )?;
    // Publish header claim contracts and compute conservative claim-walk flags
    // before storage planning so `storage_plan` fuses `claims::Mode::Publish`,
    // unmatched-sum detection, and displaced-store detection into one walk.
    publication::claims::publish_headers(diagnostic, module, finished_slots)?;
    let type_id_is_disposable_param: Vec<bool> = module
        .types
        .structural_types
        .iter()
        .map(|decl| {
            matches!(decl.shape, terminal_psi::StructuralTypeShape::TypeParameter)
                && decl.multiplicity != terminal_psi::StructuralMultiplicity::Linear
        })
        .collect();
    let module_has_disposable_type_parameter = type_id_is_disposable_param.iter().any(|&flag| flag);
    let analyses = match carried {
        Some(bundle) => terminal_semantics::ModuleAnalyses::from_reusable_split(
            module,
            bundle,
            &ends_dirty,
            &ends_sum_dirty,
        ),
        None => terminal_semantics::ModuleAnalyses::new_for_storage(module, parallel),
    }
    .map_err(|error| references::results::graph_unavailable(module, error))?;
    let tiles = analyses.tiles();
    let claim_needs_walk: Vec<_> = (0..module.machines.len())
        .map(|slot| tiles.get(slot).expect("storage tile").claims_work())
        .collect();
    let (type_has_borrowed_storage, displaced_candidates) = collect_displaced_store_candidates(
        module,
        finished_slots,
        tiles,
        analyses.types(),
        parallel,
    );
    let mut summary_changed_machines: Vec<MachineId> = Vec::new();
    let mut dirty = lower::machine_order::DirtySlots::default();
    // Installing edge cleanup actions (`DiscardRoot`, `RetireHome`,
    // `InvokeOwned`) kills the discarded carriers in `descriptor_results`
    // (`attach_successor_cleanup_definitions`), which can expose parent
    // descriptors whose last surviving child was carried by that edge.
    // Re-install any newly exposed dead stored references and refresh storage
    // plans until the cleanup rosters and reference-end dispositions converge.
    // Precompute once whether each machine can ever hold borrowed storage and
    // whether the module tracks native addresses (`BorrowAt`). A machine with
    // no borrowed storage cannot expose a newly dead stored reference when
    // non-invoking `DiscardRoot`/`RetireHome` rosters are installed, and when
    // the module also has no native-address tracking its descriptor rows and
    // summaries are empty and invariant across those local roster edits.
    let module_tracks_native_addresses = (0..module.machines.len())
        .any(|slot| tiles.get(slot).expect("storage tile").has_native_address());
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
            .and_then(|slot| type_has_borrowed_storage.get(slot))
            != Some(&false)
    };
    let type_id_is_disposable = |ty: semantic_vocabulary::StructuralTypeId| -> bool {
        if !module_has_disposable_type_parameter {
            return false;
        }
        if !structural_types_dense {
            return true;
        }
        usize::try_from(ty.get() - 1)
            .ok()
            .and_then(|slot| type_id_is_disposable_param.get(slot))
            != Some(&false)
    };
    let machine_has_borrowed_storage: IdTable<MachineId, bool> = {
        let mut table = IdTable::default();
        for slot in 0..module.machines.len() {
            table.push(
                !structural_types_dense
                    || tiles
                        .get(slot)
                        .expect("storage tile")
                        .has_borrowed_storage(),
            );
        }
        table
    };
    // A successful plan that did not alter any caller-visible summary has no
    // further local work unless follow-up reference-end installation edits the
    // machine or one of its graph inputs changes. Keep only its read set so
    // wave ordering and within-round invalidation still see every edge.
    // Precompute machines whose bodies cannot introduce any fresh non-literal
    // borrowed descriptor from outside their own arguments (no boundary calls,
    // no callable invocations, no `BorrowAt` / `EstablishAccessReference`, and
    // transitively only calling other pure machines). Used to prove when a
    // discarded local on a successor edge carries zero local/parameter lender
    // references and therefore cannot expose a new parent reference end.
    let pure_literal_or_input_machines =
        compute_pure_literal_or_input_machines(module, tiles, parallel);
    let plain_cleanups = plain_cleanup_targets(module, &type_id_has_borrowed);
    let mut carried = Some(analyses.into_reusable());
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
    let mut claims_installed: Vec<bool> = vec![false; module.machines.len()];
    let mut claims_touching_walk: Vec<usize> = Vec::new();
    for (slot, machine) in module.machines.iter().enumerate() {
        if machine.id.get() != slot as u64 + 1 {
            return Err(Refusal::at(
                RefusalReason::ForeignIdentity,
                terminal_check_tables::RefusalSite::Machine(machine.id, Construct::Machine),
                "storage machines are not dense",
            ));
        }
    }
    let mut expanded_sum_cases: Vec<
        Vec<(
            semantic_vocabulary::EdgeId,
            semantic_vocabulary::PlaceId,
            Vec<terminal_psi::StructuralPathSegment>,
        )>,
    > = Vec::new();
    let mut unexpandable_sum_slots: Vec<bool> = vec![false; module.machines.len()];
    let mut displaced_expanded: Vec<bool> = vec![false; module.machines.len()];
    // Storage planning changes operations and rosters, never the machine catalogue.
    let slot_of = |machine: MachineId| (machine.get() - 1) as usize;
    let mut dirty_local_is_cleanup_only = false;
    // Continue when storage planning expanded an unmatched sum / displaced
    // store, or when `ends::install` added a release at a newly exposed last
    // use. A release kills that live descriptor and creates no new one.
    loop {
        let mut local_invocation = false;
        let mut rosters_changed_machines: Vec<MachineId> = Vec::new();
        let mut pending_sum_expansions: Vec<(usize, SumExpansion)> = Vec::new();
        let mut pending_displaced_expansions: Vec<(usize, Box<[Displacement]>)> = Vec::new();
        let mut unchanged = sources.map(|_, _| None);
        let already_installed_claims: Vec<bool> = claims_installed.clone();
        let wants_claims = |slot: usize| {
            claim_needs_walk.get(slot).copied().unwrap_or(false) && !already_installed_claims[slot]
        };
        let (next_carried, next_dirty) = {
            let sources = &*sources;
            let case_cleanup_ref = &case_cleanup;
            let displaced_candidates_ref = &displaced_candidates;
            let displaced_expanded_ref = &displaced_expanded;
            let unexpandable_sum_slots_ref = &unexpandable_sum_slots;
            lower::machine_order::plan_then_apply_speculative_outcomes(
                lower::machine_order::MachineOrderPass {
                    module,
                    nominal_calls: &elaboration.nominal_calls,
                    parallel,
                    carried,
                    local_only_dirty: &dirty.local_only,
                    summary_changed_dirty: &dirty.summary_changed,
                    apply_local_is_cleanup_only: plain_cleanups.is_empty(),
                },
                |machine, _| {
                    let graphed_machines = settled.get_mut(machine.id).and_then(Option::take)?;
                    Some(Ok(StorageStepPlan::Ready {
                        plan: terminal_semantics::plain_affine::Plan {
                            graphed_machines,
                            ..Default::default()
                        },
                        precomputed_dead_successor_ok: None,
                    }))
                },
                |walks, machine| {
                    let slot = slot_of(machine.id);
                    let candidates = if displaced_expanded_ref[slot] {
                        &[][..]
                    } else {
                        displaced_candidates_ref[slot].as_slice()
                    };
                    storage_plan(
                        walks,
                        machine,
                        names,
                        sources,
                        wants_claims(slot),
                        !unexpandable_sum_slots_ref[slot]
                            && case_cleanup_ref.machine_may_need_cleanup(machine),
                        candidates,
                        module_tracks_native_addresses,
                        &type_id_has_borrowed,
                        &pure_literal_or_input_machines,
                    )
                },
                |plan| match plan {
                    Ok(StorageStepPlan::Ready { plan, .. }) => {
                        Some(plan.graphed_machines.as_slice())
                    }
                    _ => None,
                },
                |machine, plan| {
                    if has_finished && finished_machine_ids.contains(machine.id) {
                        if let Some(reads) = unchanged.get_mut(machine.id) {
                            *reads = Some(Vec::new());
                        }
                        return Ok(lower::machine_order::ApplyOutcome::Unchanged);
                    }
                    let slot = slot_of(machine.id);
                    match plan? {
                        StorageStepPlan::Ready {
                            mut plan,
                            precomputed_dead_successor_ok,
                        } => {
                            let plan_has_rosters = !plan.cleanup.is_empty()
                                || plan.scheduled_roots != arena::IdSet::new();
                            let machine_tracks_native_addresses = plan_has_rosters
                                && module_tracks_native_addresses
                                && machine.operations().any(|operation| {
                                    matches!(
                                        operation.kind,
                                        terminal_psi::OperationKind::BorrowAt { .. }
                                            | terminal_psi::OperationKind::StorageAddress { .. }
                                            | terminal_psi::OperationKind::UpgradeMutability { .. }
                                    )
                                });
                            let allow_dead_successor_invariant =
                                !keep_retained_analyses || machine.id.get() == 1;
                            let has_borrowed =
                                machine_has_borrowed_storage.get(machine.id) != Some(&false);
                            let planned_claims = plan.claims.take();
                            let (
                                mut outcome,
                                needs_reference_end_rescan,
                                claim_roster_changed,
                                plain_call_changed,
                            ) = install_storage_plan_outcome(
                                machine,
                                &plan,
                                precomputed_dead_successor_ok,
                                machine_tracks_native_addresses,
                                allow_dead_successor_invariant,
                                module_has_disposable_type_parameter,
                                &type_id_has_borrowed,
                                &type_id_is_disposable,
                                &pure_literal_or_input_machines,
                                if has_borrowed || machine_tracks_native_addresses {
                                    &[]
                                } else {
                                    &plain_cleanups
                                },
                            )?;
                            if claim_roster_changed {
                                claims_installed[slot] = false;
                            } else if let Some(claims) = planned_claims {
                                // Install claims whose boundary calls keep their exact existing
                                // completion receipts directly into the machine and drop
                                // `ClaimsPlan` immediately. Only machines whose boundary receipts
                                // would change defer to `claims::publish`, because changed
                                // receipts feed borrowed-storage descriptor rows of speculative
                                // callers.
                                let changes_boundary_receipts =
                                    machine.operations().any(|operation| {
                                        let terminal_psi::OperationKind::BoundaryCall {
                                            completion_receipts,
                                            ..
                                        } = &operation.kind
                                        else {
                                            return false;
                                        };
                                        let planned = claims
                                            .completion_receipts_at(
                                                semantic_vocabulary::InvocationSite::Operation(
                                                    operation.id,
                                                ),
                                            )
                                            .unwrap_or(&[]);
                                        completion_receipts.as_slice() != planned
                                    });
                                if !changes_boundary_receipts {
                                    if claims.entry_claims != machine.contract.entry_claims {
                                        return Err(crate::publication::identity(
                                            machine.id,
                                            "claim walk disagrees with the published entry claims",
                                        ));
                                    }
                                    let origins =
                                        publication::claims::ClaimOrigins { sources, names };
                                    let receipts_changed =
                                        claims.install(machine).map_err(|error| {
                                            publication::claims::preparation_error(
                                                machine.id,
                                                error,
                                                Some(&origins),
                                            )
                                        })?;
                                    if receipts_changed {
                                        return Err(crate::publication::identity(
                                            machine.id,
                                            "inline claim installation unexpectedly altered boundary receipts",
                                        ));
                                    }
                                    claims_installed[slot] = true;
                                    let touches_walk = !machine.block_entry_claims.is_empty()
                                        || machine.operations().any(|operation| {
                                            operation
                                                .result
                                                .as_structural()
                                                .is_some_and(|result| !result.claims.is_empty())
                                        });
                                    if touches_walk {
                                        claims_touching_walk.push(slot);
                                    }
                                }
                            }

                            if outcome == lower::machine_order::ApplyOutcome::AffectsCallers {
                                summary_changed_machines.push(machine.id);
                            } else if plain_call_changed {
                                local_invocation = true;
                            } else if needs_reference_end_rescan {
                                if has_borrowed {
                                    rosters_changed_machines.push(machine.id);
                                } else if !machine_tracks_native_addresses
                                    && outcome == lower::machine_order::ApplyOutcome::LocalOnly
                                {
                                    outcome = lower::machine_order::ApplyOutcome::AnalysisInvariant;
                                }
                            } else if !has_borrowed
                                && !machine_tracks_native_addresses
                                && outcome == lower::machine_order::ApplyOutcome::LocalOnly
                            {
                                outcome = lower::machine_order::ApplyOutcome::AnalysisInvariant;
                            }
                            if outcome != lower::machine_order::ApplyOutcome::AffectsCallers
                                && let Some(reads) = unchanged.get_mut(machine.id)
                            {
                                *reads = Some(plan.graphed_machines);
                            }
                            Ok(outcome)
                        }
                        StorageStepPlan::ExpandSum(missing) => {
                            pending_sum_expansions.push((slot, missing));
                            Ok(lower::machine_order::ApplyOutcome::Unchanged)
                        }
                        StorageStepPlan::ExpandDisplaced(displacements) => {
                            pending_displaced_expansions.push((slot, displacements));
                            Ok(lower::machine_order::ApplyOutcome::Unchanged)
                        }
                        // An unsupported walk is reported beside the first one and
                        // the next machine is planned; any other refusal ends the loop.
                        StorageStepPlan::Refused(refused)
                            if refused.reason == RefusalReason::Unsupported =>
                        {
                            unsupported.push(refused);
                            Ok(lower::machine_order::ApplyOutcome::Unchanged)
                        }
                        StorageStepPlan::Refused(refused) => Err(refused),
                    }
                },
            )?
        };
        carried = next_carried;
        dirty = next_dirty;
        if !pending_displaced_expansions.is_empty() || !pending_sum_expansions.is_empty() {
            // Apply structural store-displacement and unmatched-sum expansions
            // discovered during this walk and re-run only the affected machines
            // (and their callers) on the next round.
            unsupported.clear();
            let mut expanded_summary_slots: Vec<usize> = Vec::new();
            let mut rewalk_only_slots: Vec<usize> = Vec::new();
            if pending_displaced_expansions.len() > 1
                && !pending_displaced_expansions.is_sorted_by_key(|&(slot, _)| slot)
            {
                pending_displaced_expansions.sort_unstable_by_key(|&(slot, _)| slot);
            }
            for (slot, displacements) in pending_displaced_expansions {
                let changed = apply_displaced_stores_for_machine(
                    &module.types.structural_types,
                    &mut module.machines[slot],
                    tables,
                    sources,
                    displacements.into_vec(),
                )?;
                displaced_expanded[slot] = true;
                claims_installed[slot] = false;
                if changed {
                    expanded_summary_slots.push(slot);
                    summary_changed_machines.push(module.machines[slot].id);
                } else {
                    rewalk_only_slots.push(slot);
                }
            }
            if pending_sum_expansions.len() > 1
                && !pending_sum_expansions.is_sorted_by_key(|&(slot, _)| slot)
            {
                pending_sum_expansions.sort_unstable_by_key(|&(slot, _)| slot);
            }
            for (slot, (edge, place, path, structural_type)) in pending_sum_expansions {
                let machine_id = module.machines[slot].id;
                if expanded_sum_cases.is_empty() {
                    expanded_sum_cases.resize_with(module.machines.len(), Vec::new);
                }
                let path_vec = path.into_vec();
                let key = (edge, place, path_vec.clone());
                if expanded_sum_cases[slot].contains(&key) {
                    return Err(crate::publication::identity(
                        machine_id,
                        "sum disposal did not establish the dispatched case",
                    ));
                }
                let expanded = match (
                    tables.machines.get_mut(machine_id),
                    sources.get_mut(machine_id),
                ) {
                    (Some(machine_tables), Some(machine_sources)) => {
                        sum_disposal::expand_missing_case(
                            &case_cleanup,
                            &module.types.structural_types,
                            &mut module.machines[slot],
                            machine_tables,
                            machine_sources,
                            edge,
                            place,
                            path_vec,
                            structural_type,
                        )?
                    }
                    (None, _) | (_, None) => {
                        return Err(crate::publication::identity(
                            machine_id,
                            "sum disposal needs machine tables and sources",
                        ));
                    }
                };
                claims_installed[slot] = false;
                if expanded {
                    expanded_sum_cases[slot].push(key);
                    expanded_summary_slots.push(slot);
                    summary_changed_machines.push(machine_id);
                } else {
                    unexpandable_sum_slots[slot] = true;
                    rewalk_only_slots.push(slot);
                }
            }
            let mut summary_invalidated = arena::IdSet::new();
            for &slot in &expanded_summary_slots {
                summary_invalidated.insert(module.machines[slot].id);
            }
            let mut local_invalidated = summary_invalidated.clone();
            for &slot in &rewalk_only_slots {
                local_invalidated.insert(module.machines[slot].id);
            }
            let has_summary_invalidated = !expanded_summary_slots.is_empty();
            for (machine, reads) in unchanged.iter_mut() {
                if local_invalidated.contains(machine)
                    || (has_summary_invalidated
                        && reads.as_ref().is_some_and(|dependencies| {
                            dependencies
                                .iter()
                                .any(|id| summary_invalidated.contains(*id))
                        }))
                {
                    *reads = None;
                }
            }
            claims_touching_walk.retain(|&slot| {
                let machine_id = module.machines[slot].id;
                let still_settled = unchanged.get(machine_id).is_some_and(Option::is_some);
                if still_settled {
                    return true;
                }
                let machine = &mut module.machines[slot];
                machine.block_entry_claims.clear();
                for block in &mut machine.blocks {
                    for operation in &mut block.operations {
                        if let Some(result) = operation.result.structural_mut() {
                            result.claims.clear();
                        }
                    }
                }
                claims_installed[slot] = false;
                false
            });
            settled = unchanged;
            let mut combined_summary = dirty.summary_changed.to_vec();
            combined_summary.extend(expanded_summary_slots);
            dirty = lower::machine_order::DirtySlots {
                local_only: dirty.local_only,
                summary_changed: combined_summary.into(),
            };
            continue;
        }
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
                    detail: Box::from(error.detail),
                    obligation: None,
                });
            }
            if unsupported.len() > 1 {
                unsupported.sort_by_key(|refused| {
                    refused
                        .site
                        .in_machine()
                        .map_or(u64::MAX, |(machine_id, _)| machine_id.get())
                });
            }
            let first = unsupported.remove(0);
            further.append(&mut unsupported);
            return Err(first);
        }
        // The cleanup-only patch updates edge definitions but skips call
        // tiles and fences. Refresh local invocation rows before either
        // reference ends or write frames can take that shortcut.
        if local_invocation && dirty.summary_changed.is_empty() && !dirty.local_only.is_empty() {
            carried = lower::machine_order::ModuleWalks::from_reusable_split(
                module,
                &elaboration.nominal_calls,
                carried,
                &dirty.local_only,
                &[],
            )
            .into_reusable();
            dirty.clear();
        }
        if rosters_changed_machines.is_empty() && summary_changed_machines.is_empty() {
            dirty_local_is_cleanup_only = true;
            break;
        }
        // Non-invoking `DiscardRoot` / `RetireHome` roster edits only change
        // local edge definitions in the edited machine; `InvokeOwned` cleanup
        // actions, displaced stores, and unmatched-sum expansions can affect
        // callers as well, so re-scan their reverse-caller closure too.
        let (next_carried, follow_up_ends_dirty, follow_up_sum_dirty) = references::ends::install(
            module,
            &elaboration.nominal_calls,
            tables,
            sources,
            further,
            carried,
            references::ends::ReferenceEndPass {
                case_cleanup: &case_cleanup,
                local_only_dirty: &dirty.local_only,
                summary_changed_dirty: &dirty.summary_changed,
                scope: references::ends::ReferenceEndScope::Affected {
                    local_only: &rosters_changed_machines,
                    summary_changed: &summary_changed_machines,
                },
                parallel,
            },
        )?;
        carried = next_carried;
        dirty.clear();
        if follow_up_ends_dirty.is_empty() && follow_up_sum_dirty.is_empty() {
            break;
        }
        // Compute which machines remain settled before clearing inline claims.
        // `follow_up_ends_dirty` only inserted local `ReleaseReference` ops on
        // already-dead descriptors and changed no caller-visible summaries, so
        // only the edited machines themselves need re-walking (whereas
        // `summary_changed_machines` and `follow_up_sum_dirty` also invalidate
        // dependent callers).
        let mut local_invalidated = arena::IdSet::new();
        let mut summary_invalidated = arena::IdSet::new();
        for machine in summary_changed_machines.drain(..) {
            local_invalidated.insert(machine);
            summary_invalidated.insert(machine);
        }
        for &slot in &follow_up_sum_dirty {
            let machine = module.machines[slot].id;
            local_invalidated.insert(machine);
            summary_invalidated.insert(machine);
        }
        for &slot in &follow_up_ends_dirty {
            local_invalidated.insert(module.machines[slot].id);
        }
        let has_summary_invalidated = summary_invalidated != arena::IdSet::new();
        for (machine, reads) in unchanged.iter_mut() {
            if local_invalidated.contains(machine)
                || (has_summary_invalidated
                    && reads.as_ref().is_some_and(|dependencies| {
                        dependencies
                            .iter()
                            .any(|id| summary_invalidated.contains(*id))
                    }))
            {
                *reads = None;
            }
        }
        for &slot in &follow_up_ends_dirty {
            claims_installed[slot] = false;
        }
        for &slot in &follow_up_sum_dirty {
            claims_installed[slot] = false;
        }
        claims_touching_walk.retain(|&slot| {
            let machine_id = module.machines[slot].id;
            let still_settled = unchanged.get(machine_id).is_some_and(Option::is_some);
            if still_settled {
                return true;
            }
            let machine = &mut module.machines[slot];
            machine.block_entry_claims.clear();
            for block in &mut machine.blocks {
                for operation in &mut block.operations {
                    if let Some(result) = operation.result.structural_mut() {
                        result.claims.clear();
                    }
                }
            }
            claims_installed[slot] = false;
            false
        });
        settled = unchanged;
        drop(local_invalidated);
        drop(summary_invalidated);
        dirty = lower::machine_order::DirtySlots {
            local_only: follow_up_ends_dirty.into(),
            summary_changed: follow_up_sum_dirty.into(),
        };
    }
    drop(settled);
    let (carried, dirty) = publication::claims::publish(
        diagnostic,
        publication::claims::ClaimPublishInputs {
            origins: publication::claims::ClaimOrigins { sources, names },
            nominal_calls: &elaboration.nominal_calls,
            finished_slots,
        },
        module,
        carried,
        dirty,
        true,
        &claims_installed,
    )?;
    // Reuse the module analyses for write-frame inference.
    let retained_analyses = lower::publish_write_frames(
        module,
        tables,
        &elaboration.static_reach_parameters,
        &mut elaboration.generic_callable_declarations,
        carried,
        lower::WriteFrameDirty {
            local_only: &dirty.local_only,
            summary_changed: &dirty.summary_changed,
            cleanup_only_local: dirty_local_is_cleanup_only,
            finished_slots,
            spliced_contract_updates,
        },
    )?;
    let finish_tail = |module: &mut terminal_psi::TerminalModule| -> Checked<()> {
        lower::suspension::publish_crossings(module).map_err(|detail| Refusal {
            reason: RefusalReason::Unsupported,
            site: terminal_check_tables::RefusalSite::Machine(diagnostic, Construct::Machine),
            source_span: None,
            detail: Box::from(detail),
            obligation: None,
        })?;
        let capture = terminal_psi::UnoptimizedMachineBehavior::capture;
        module.execution.unoptimized_behavior =
            lower::machine_order::map_ordered(parallel, &module.machines, capture);
        Ok(())
    };
    let returned_analyses = if keep_retained_analyses {
        retained_analyses
    } else {
        drop(retained_analyses);
        None
    };
    finish_tail(module)?;
    Ok(returned_analyses)
}

/// The storage plan of `machine`: `Ok(Err(_))` when its ownership walk
/// refuses, which `finish_storage` may report beside other refusals, and
/// `Err(_)` when the stores it plans cannot be validated, which ends storage.
#[allow(clippy::too_many_arguments)]
fn storage_plan(
    walks: &lower::machine_order::ModuleWalks<'_>,
    machine: &terminal_psi::TerminalMachine,
    names: &terminal_check_tables::CheckingRows<MachineId, MachineNames>,
    sources: &terminal_check_tables::CheckingRows<MachineId, MachineSources>,
    with_claims: bool,
    allow_sum_expansion: bool,
    displaced_candidates: &[Displacement],
    module_tracks_native_addresses: bool,
    type_id_has_borrowed: &(impl Fn(semantic_vocabulary::StructuralTypeId) -> bool + Sync),
    pure_literal_or_input_machines: &arena::IdSet<MachineId>,
) -> Checked<StorageStepPlan> {
    let module = walks.module();
    let walks = walks.affine(machine.id);
    let plan = walks.and_then(|walks| walks.plan_for_publication(with_claims));
    let plan = match plan {
        Ok(plan) => plan,
        Err(terminal_semantics::plain_affine::Error::MissingActiveCase {
            place,
            path,
            structural_type,
            site: Some(terminal_semantics::plain_affine::Site::Edge(edge)),
        }) if allow_sum_expansion => {
            return Ok(StorageStepPlan::ExpandSum((
                edge,
                place,
                path.into_boxed_slice(),
                structural_type,
            )));
        }
        Err(error) => {
            let refusal = lower::machine_order::WalkRefusal::new(&error);
            let origin = refusal.origin(sources.get(machine.id));
            let operation = match refusal.concerns {
                Construct::Operation(at) => machine
                    .operations()
                    .find(|operation| operation.id == at)
                    .map(|operation| {
                        terminal_semantics::OperationSemanticTag::for_operation(&operation.kind)
                            .name()
                    }),
                Construct::Edge(_) => Some("control-flow edge"),
                _ => None,
            };
            // A linear value lost on an edge with no written position (the
            // end of a body) is reported where the value was made: the call
            // whose result `_ =` drops, or the construction a local holds.
            let source_span = origin.and_then(|origin| origin.span()).or_else(|| {
                let terminal_semantics::plain_affine::Error::Unconsumed { place, .. } = error
                else {
                    return None;
                };
                let (producer, _) = machine
                    .structural_place(place)?
                    .kind
                    .as_operation_result()?;
                sources.get(machine.id)?.operations.get(producer)?.span()
            });
            let detail = refusal.detail;
            return Ok(StorageStepPlan::Refused(terminal_check_tables::Refusal {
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
                    .into_boxed_str()
                },
                obligation: None,
            }));
        }
    };
    if !displaced_candidates.is_empty() {
        let matching: Vec<Displacement> = displaced_candidates
            .iter()
            .copied()
            .filter(|(operation, ..)| {
                plan.stores
                    .binary_search_by_key(operation, |(id, _)| *id)
                    .is_ok_and(|position| {
                        plan.stores[position].1
                            == terminal_psi::StructuralStoreDisposition::ReplaceDiscardable
                    })
            })
            .collect();
        if !matching.is_empty() {
            return Ok(StorageStepPlan::ExpandDisplaced(
                matching.into_boxed_slice(),
            ));
        }
    }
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
            detail: format!("replacement input {place:?} has no unique source declaration")
                .into_boxed_str(),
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
    let precomputed_dead_successor_ok = precompute_dead_successor_ok(
        machine,
        &plan,
        module_tracks_native_addresses,
        type_id_has_borrowed,
        pure_literal_or_input_machines,
    );
    Ok(StorageStepPlan::Ready {
        plan,
        precomputed_dead_successor_ok,
    })
}

/// Evaluates the read-only dead-successor taint and reachability check inside
/// the parallel storage-planning worker so coordinator installation becomes an
/// O(edits) in-place patcher.
fn precompute_dead_successor_ok(
    machine: &terminal_psi::TerminalMachine,
    plan: &terminal_semantics::plain_affine::Plan,
    module_tracks_native_addresses: bool,
    type_id_has_borrowed: &impl Fn(semantic_vocabulary::StructuralTypeId) -> bool,
    pure_literal_or_input_machines: &arena::IdSet<MachineId>,
) -> Option<bool> {
    let has_scheduled_roots = plan.scheduled_roots != arena::IdSet::new();
    let update_rosters = has_scheduled_roots || !plan.cleanup.is_empty();
    if !update_rosters {
        return Some(true);
    }
    let machine_tracks_native_addresses = module_tracks_native_addresses
        && machine.operations().any(|operation| {
            matches!(
                operation.kind,
                terminal_psi::OperationKind::BorrowAt { .. }
                    | terminal_psi::OperationKind::StorageAddress { .. }
                    | terminal_psi::OperationKind::UpgradeMutability { .. }
            )
        });
    if machine_tracks_native_addresses {
        return None;
    }
    let place_borrowed_flags: Vec<(semantic_vocabulary::PlaceId, bool)> = machine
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
        .collect();
    let place_has_borrowed = |place: semantic_vocabulary::PlaceId| -> bool {
        usize::try_from(place.get() - 1)
            .ok()
            .and_then(|slot| place_borrowed_flags.get(slot))
            .filter(|&&(id, _)| id == place)
            .or_else(|| place_borrowed_flags.iter().find(|&&(id, _)| id == place))
            .is_none_or(|&(_, flag)| flag)
    };
    let mut successor_borrowed_candidates: Vec<(
        semantic_vocabulary::BlockId,
        semantic_vocabulary::PlaceId,
    )> = Vec::new();
    let mut successor_edges: Vec<(semantic_vocabulary::EdgeId, semantic_vocabulary::BlockId)> =
        Vec::new();
    let mut edge_borrowed_places: Vec<semantic_vocabulary::PlaceId> = Vec::new();
    for block in &machine.blocks {
        successor_edges.clear();
        successor_edges.extend(block.terminator.successor_edge_iter());
        for (edge, actions) in block.terminator.cleanup_rosters() {
            let scheduled = plan
                .cleanup
                .binary_search_by_key(&edge, |(edge, _)| *edge)
                .map_or(&[][..], |position| plan.cleanup[position].1.as_slice());
            if !actions.is_empty() && cleanup_already_installed(actions, scheduled, plan) {
                continue;
            }
            let successor_target = successor_edges
                .iter()
                .find_map(|&(succ_edge, target)| (succ_edge == edge).then_some(target));
            let had_invoke_owned = actions.iter().any(|action| {
                matches!(
                    action,
                    terminal_psi::TerminalAffineCleanupAction::InvokeOwned(_)
                )
            });
            let mut edge_changed = false;
            edge_borrowed_places.clear();
            if has_scheduled_roots && !actions.is_empty() {
                for action in actions {
                    if plan.scheduled_roots.contains(action.place()) {
                        edge_changed = true;
                        if successor_target.is_some() && place_has_borrowed(action.place()) {
                            edge_borrowed_places.push(action.place());
                        }
                    }
                }
            }
            if !scheduled.is_empty() {
                for action in scheduled {
                    if matches!(
                        action,
                        terminal_psi::TerminalAffineCleanupAction::InvokeOwned(_)
                    ) {
                        return Some(true);
                    }
                    if successor_target.is_some() && place_has_borrowed(action.place()) {
                        edge_borrowed_places.push(action.place());
                    }
                }
                edge_changed = true;
            }
            if edge_changed {
                if had_invoke_owned {
                    return Some(true);
                }
                if let Some(target) = successor_target {
                    for &place in &edge_borrowed_places {
                        successor_borrowed_candidates.push((target, place));
                    }
                }
            }
        }
    }
    if successor_borrowed_candidates.is_empty() {
        return Some(true);
    }
    Some(
        successor_cleanup_places_all_dead_after_target_reason_with_plan(
            machine,
            Some(plan),
            &successor_borrowed_candidates,
            &place_has_borrowed,
            pure_literal_or_input_machines,
        ) == 0,
    )
}

type PlainCleanup = (semantic_vocabulary::StructuralTypeId, MachineId);

/// A single decomposition of a scalar record followed by a unit return
/// cannot write through an argument, call out, or schedule nested cleanup.
/// Inspect only selected consumers. Tile flags alone cannot prove this for
/// bodyless machines or rule out service instructions.
fn plain_cleanup_targets(
    module: &terminal_psi::TerminalModule,
    has_borrowed: &impl Fn(semantic_vocabulary::StructuralTypeId) -> bool,
) -> Vec<PlainCleanup> {
    use terminal_psi::{
        OperationKind, StructuralFieldType, StructuralRecordStorage, StructuralTypeShape,
        Terminator,
    };
    let mut targets = Vec::new();
    for declaration in &module.types.structural_types {
        let Some(selection) = &declaration.nominal_cleanup else {
            continue;
        };
        let Some(id) = selection.cleanup_machine else {
            continue;
        };
        let Some(target) = module.machine(id) else {
            continue;
        };
        let [parameter] = target.structural_parameters.as_slice() else {
            continue;
        };
        let [block] = target.blocks.as_slice() else {
            continue;
        };
        let [operation] = block.operations.as_slice() else {
            continue;
        };
        let OperationKind::DecomposeStructuralValue { subject } = &operation.kind else {
            continue;
        };
        let StructuralTypeShape::Record {
            fields,
            storage: StructuralRecordStorage::Packed,
        } = &declaration.shape
        else {
            continue;
        };
        if !fields.iter().all(|field| {
            field.inline_carrier.is_none()
                && !field.relevance.is_erased()
                && matches!(
                    field.field_type,
                    StructuralFieldType::Scalar(
                        semantic_vocabulary::ScalarType::Integer(_)
                            | semantic_vocabulary::ScalarType::BooleanBits(_)
                            | semantic_vocabulary::ScalarType::IeeeFloat(_)
                    )
                )
        }) || declaration.descriptor_cleanup
            || declaration.has_erased_lifetimes
            || declaration.owns_linear_claim
            || declaration.quotient_carrier.is_some()
            || declaration.scalar_restriction.is_some()
            || has_borrowed(declaration.id)
            || !selection.authorized_consumers.contains(&id)
            || !target.erased_scalar_formals.is_empty()
            || !target.erased_proof_formals.is_empty()
            || !target.call_formations.is_empty()
            || !target.block_entry_claims.is_empty()
            || !target.content_identity_reshuffles.is_empty()
            || !target.content_partition_compositions.is_empty()
            || target.assembly_verbatim
            || target.ranked_scc.is_some()
            || target.entry != block.id
            || block.assembly_exit.is_some()
            || !block.parameters.is_empty()
            || !block.erased_scalar_formals.is_empty()
            || !block.erased_proof_formals.is_empty()
            || !block.structural_parameters.is_empty()
            || target.structural_places.len() != 1
            || target.structural_place_type(parameter.place) != Some(declaration.id)
            || !matches!(&block.terminator, Terminator::ReturnUnit { cleanup_actions, .. } if cleanup_actions.is_empty())
            || operation.result != terminal_psi::OperationResult::Unit
            || operation.required_contract.is_some()
            || operation.static_reach_binding.is_some()
            || operation.suspension_crossing.is_some()
            || subject.place != parameter.place
            || !subject.path.is_empty()
            || !target.entry_claims.is_empty()
            || !target.content_entry_claims.is_empty()
            || !target.loan_completions.is_empty()
            || !target.published_service_ceiling.is_empty()
            || !target.published_synchronous_entries.is_empty()
            || target
                .declared_service_reach
                .as_ref()
                .is_some_and(|reach| !reach.is_empty())
            || target
                .declared_synchronous_entries
                .as_ref()
                .is_some_and(|entries| !entries.is_empty())
            || target.published_may_suspend
            || target.published_may_block
            || !target.crash_routes.is_empty()
            || target
                .published_writes
                .as_ref()
                .is_some_and(|writes| !writes.is_empty())
        {
            continue;
        }
        let invocation = terminal_psi::OwnedCleanupInvocation {
            subject: subject.clone(),
            structural_type: declaration.id,
            cleanup_machine: id,
            claim_transfers: Vec::new(),
            requirement_obligations: Vec::new(),
        };
        if terminal_semantics::nominal_cleanup::validate_owned_cleanup_target(
            declaration,
            target,
            &invocation,
        )
        .is_ok()
        {
            targets.push((declaration.id, id));
        }
    }
    targets
}

fn only_plain_invocations(
    machine: &terminal_psi::TerminalMachine,
    plan: &terminal_semantics::plain_affine::Plan,
    targets: &[PlainCleanup],
) -> bool {
    if targets.is_empty() {
        return false;
    }
    let mut found = false;
    for (_, actions) in &plan.cleanup {
        for action in actions {
            if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(call) = action {
                if call.cleanup_machine == machine.id
                    || !call.subject.path.is_empty()
                    || call.subject.access != terminal_psi::StructuralAccess::Owned
                    || !call.claim_transfers.is_empty()
                    || !call.requirement_obligations.is_empty()
                    || machine.structural_place_type(call.subject.place)
                        != Some(call.structural_type)
                    || targets
                        .binary_search(&(call.structural_type, call.cleanup_machine))
                        .is_err()
                {
                    return false;
                }
                found = true;
            }
        }
    }
    // Removing or renumbering an existing invocation stays conservative.
    found
        && machine.blocks.iter().all(|block| {
            block.terminator.cleanup_rosters().all(|(_, actions)| {
                actions
                    .iter()
                    .all(|action| action.invoked_machine().is_none())
            })
        })
}

#[allow(clippy::too_many_arguments)]
fn install_storage_plan_outcome(
    machine: &mut terminal_psi::TerminalMachine,
    plan: &terminal_semantics::plain_affine::Plan,
    precomputed_dead_successor_ok: Option<bool>,
    module_tracks_native_addresses: bool,
    allow_dead_successor_invariant: bool,
    module_has_disposable_type_parameter: bool,
    type_id_has_borrowed: &impl Fn(semantic_vocabulary::StructuralTypeId) -> bool,
    type_id_is_disposable: &impl Fn(semantic_vocabulary::StructuralTypeId) -> bool,
    pure_literal_or_input_machines: &arena::IdSet<MachineId>,
    plain_cleanups: &[PlainCleanup],
) -> Checked<(lower::machine_order::ApplyOutcome, bool, bool, bool)> {
    let plain_invocations = only_plain_invocations(machine, plan, plain_cleanups);
    let (
        any_changed,
        successor_borrowed_rosters_changed_for_analyses,
        needs_reference_end_rescan,
        invoke_owned_changed,
        claim_roster_changed,
    ) = install_storage_plan_detail(
        machine,
        plan,
        precomputed_dead_successor_ok,
        module_tracks_native_addresses,
        allow_dead_successor_invariant,
        module_has_disposable_type_parameter,
        type_id_has_borrowed,
        type_id_is_disposable,
        pure_literal_or_input_machines,
    )?;
    // `StoreStructuralField::disposition`, non-`InvokeOwned` cleanup actions on
    // non-successor exit/return/crash edges, and non-`InvokeOwned` cleanup
    // actions on successor edges whose discarded roots cannot carry borrowed
    // storage (when the module tracks no native addresses) cannot alter any
    // borrowed-storage descriptor slot, call fence, or reference-end candidate.
    // Those edits commit back to `module.machines` while leaving
    // `ModuleAnalyses` warm and require no follow-up reference-end re-scan.
    // Keep claim publication and local call rows dirty even for a plain
    // invocation. Only the reverse-caller closure can be skipped.
    let outcome = if invoke_owned_changed && plain_invocations {
        lower::machine_order::ApplyOutcome::LocalOnly
    } else if invoke_owned_changed {
        lower::machine_order::ApplyOutcome::AffectsCallers
    } else if successor_borrowed_rosters_changed_for_analyses {
        lower::machine_order::ApplyOutcome::LocalOnly
    } else if any_changed {
        lower::machine_order::ApplyOutcome::AnalysisInvariant
    } else {
        lower::machine_order::ApplyOutcome::Unchanged
    };
    Ok((
        outcome,
        needs_reference_end_rescan,
        claim_roster_changed,
        invoke_owned_changed && plain_invocations,
    ))
}

/// Returns `(any_changed, successor_borrowed_rosters_changed, invoke_owned_changed)`.
/// Only `InvokeOwned` cleanup actions (and any roster edit on an edge that
/// already holds an `InvokeOwned`, which could shift its action ordinal) are
/// read by `adapt_cleanup_rosters` and `CallFences`; only successor-edge
/// rosters whose discarded root can carry borrowed storage (or any successor
/// edit when native addresses are tracked) can expose new reference-end
/// candidates or alter borrowed-storage descriptor dataflow.
fn compute_pure_literal_or_input_machines(
    module: &terminal_psi::TerminalModule,
    tiles: &terminal_semantics::module_analyses::ModuleSummaryTable,
    parallel: bool,
) -> arena::IdSet<MachineId> {
    let count = module.machines.len();
    let mut ineligible = lower::machine_order::map_ordered(parallel, 0..count, |slot| {
        let row = tiles.get(slot).expect("storage tile");
        module.machines[slot].blocks.is_empty()
            || row.has_native_address()
            || row.has_terminal_call()
            || row.has_boundary()
            || row.has_dynamic_call()
            || row.unresolved_call
    });
    let mut reverse_edges = Vec::new();
    for (slot, &excluded) in ineligible.iter().enumerate() {
        if !excluded && tiles.get(slot).expect("storage tile").invocation_blocks != 0 {
            reverse_edges.extend(
                tiles
                    .callees(slot)
                    .iter()
                    .map(|&callee| (callee, slot as u32)),
            );
        }
    }
    if terminal_semantics::dependents::mark_dependents(&reverse_edges, &mut ineligible).is_err() {
        ineligible.fill(true);
    }
    let mut pure = arena::IdSet::new();
    for (slot, machine) in module.machines.iter().enumerate() {
        if !ineligible[slot] {
            pure.insert(machine.id);
        }
    }
    pure
}

/// Returns `true` when every `(target, place)` successor-edge cleanup action is
/// provably invisible to `descriptor_results` and `reference_ends`:
/// 1. `place` is not a machine structural parameter and is never syntactically
///    referenced in any block reachable from `target`; AND
/// 2. Forward taint proves `place` cannot hold any reference derived from a
///    local or parameter lender (only scalars, non-borrowing values, or static
///    `ByteSequenceLiteral`s), so killing `place` on the edge cannot expose a
///    newly dead parent descriptor.
fn successor_cleanup_places_all_dead_after_target_reason_with_plan(
    machine: &terminal_psi::TerminalMachine,
    pending_plan: Option<&terminal_semantics::plain_affine::Plan>,
    candidates: &[(semantic_vocabulary::BlockId, semantic_vocabulary::PlaceId)],
    place_has_borrowed: &impl Fn(semantic_vocabulary::PlaceId) -> bool,
    pure_literal_or_input_machines: &arena::IdSet<MachineId>,
) -> u8 {
    if candidates.is_empty() {
        return 0;
    }
    for &(_, place) in candidates {
        if machine
            .structural_parameters
            .iter()
            .any(|param| param.place == place)
        {
            return 1;
        }
    }
    let block_count = machine.blocks.len();
    let block_slot = |block_id: semantic_vocabulary::BlockId| -> Option<usize> {
        let candidate = usize::try_from(block_id.get() - 1).ok();
        if let Some(slot) = candidate
            && machine
                .blocks
                .get(slot)
                .is_some_and(|block| block.id == block_id)
        {
            return Some(slot);
        }
        machine.blocks.iter().position(|block| block.id == block_id)
    };
    let storage_use_root =
        |usage: &terminal_psi::StructuralStorageUse| -> Option<semantic_vocabulary::PlaceId> {
            match usage {
                terminal_psi::StructuralStorageUse::Place(place)
                | terminal_psi::StructuralStorageUse::Canonical { root: place, .. }
                | terminal_psi::StructuralStorageUse::ObservedField { root: place, .. } => {
                    Some(*place)
                }
                terminal_psi::StructuralStorageUse::Projection(projection) => Some(projection.root),
                terminal_psi::StructuralStorageUse::Element { descriptor, .. } => {
                    Some(descriptor.root)
                }
                terminal_psi::StructuralStorageUse::Type(_) => None,
            }
        };
    fn for_each_successor_args(
        terminator: &terminal_psi::Terminator,
        mut visit: impl FnMut(semantic_vocabulary::BlockId, &[terminal_psi::StructuralArgument]),
    ) {
        match terminator {
            terminal_psi::Terminator::Jump {
                target,
                structural_arguments,
                ..
            } => visit(*target, structural_arguments),
            terminal_psi::Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => {
                visit(when_true.target, &when_true.structural_arguments);
                visit(when_false.target, &when_false.structural_arguments);
            }
            terminal_psi::Terminator::StructuralCase { cases, .. } => {
                for arm in cases {
                    visit(arm.target, &arm.structural_arguments);
                }
            }
            terminal_psi::Terminator::EliminateEmpty { .. }
            | terminal_psi::Terminator::InvokeNoNormal { .. }
            | terminal_psi::Terminator::ExternalCompletion { .. }
            | terminal_psi::Terminator::Return { .. }
            | terminal_psi::Terminator::ReturnUnit { .. }
            | terminal_psi::Terminator::ReturnStructural { .. }
            | terminal_psi::Terminator::Crash { .. }
            | terminal_psi::Terminator::PrivilegeExit { .. } => {}
        }
    }

    // Part 1: Forward monotone taint of places that MAY carry a non-literal
    // borrowed descriptor (anything derived from a borrowed parameter, local
    // borrow/view formation, boundary/callable call, impure machine call, or
    // mutable write from a tainted source).
    let mut borrow_params = arena::IdSet::<semantic_vocabulary::PlaceId>::new();
    let mut tainted = arena::IdSet::<semantic_vocabulary::PlaceId>::new();
    for param in &machine.structural_parameters {
        if param.access == terminal_psi::StructuralAccess::Owned {
            if place_has_borrowed(param.place) {
                tainted.insert(param.place);
            }
        } else {
            borrow_params.insert(param.place);
        }
    }
    loop {
        let mut changed = false;
        let mut missing_target = false;
        for block in &machine.blocks {
            for operation in &block.operations {
                let op_args = operation.kind.structural_arguments();
                let is_call = operation.declared_invocation().is_some()
                    || operation.kind.callable_invocation().is_some();
                let is_pure_call = is_call
                    && operation.kind.callable_invocation().is_none()
                    && operation.declared_invocation().is_some_and(|call| {
                        matches!(
                            call.callee,
                            terminal_psi::TargetMachineCallable::Machine(callee)
                                if pure_literal_or_input_machines.contains(callee)
                        )
                    });
                let untainted_borrowed_result = operation.result.as_structural().filter(|result| {
                    place_has_borrowed(result.place) && !tainted.contains(result.place)
                });
                let has_writable_untainted_borrowed_arg = op_args.iter().any(|arg| {
                    matches!(arg.access, terminal_psi::exclusive_borrow_pair_pattern!())
                        && place_has_borrowed(arg.place)
                        && !tainted.contains(arg.place)
                });
                let needs_input_taint =
                    has_writable_untainted_borrowed_arg || untainted_borrowed_result.is_some();
                let mut any_input_tainted = false;
                if needs_input_taint {
                    any_input_tainted = op_args.iter().any(|arg| {
                        tainted.contains(arg.place)
                            || (is_pure_call
                                && arg.access != terminal_psi::StructuralAccess::Owned
                                && !borrow_params.contains(arg.place))
                    });
                    if !any_input_tainted {
                        operation.kind.visit_storage_uses_with_arguments(
                            |_| true,
                            |usage, _| {
                                any_input_tainted |= storage_use_root(&usage)
                                    .is_some_and(|root| tainted.contains(root));
                            },
                        );
                    }
                }

                if let terminal_psi::OperationKind::StoreStructuralField {
                    destination, value, ..
                } = &operation.kind
                    && tainted.contains(value.place)
                    && place_has_borrowed(*destination)
                    && tainted.insert(*destination)
                {
                    changed = true;
                }
                if has_writable_untainted_borrowed_arg
                    && (any_input_tainted || (is_call && !is_pure_call))
                {
                    for arg in op_args {
                        if matches!(arg.access, terminal_psi::exclusive_borrow_pair_pattern!())
                            && place_has_borrowed(arg.place)
                            && tainted.insert(arg.place)
                        {
                            changed = true;
                        }
                    }
                }

                if let Some(result) = untainted_borrowed_result {
                    let propagates_only_inputs = matches!(
                        operation.kind,
                        terminal_psi::OperationKind::EstablishRecord { .. }
                            | terminal_psi::OperationKind::EstablishStructuralCase { .. }
                            | terminal_psi::OperationKind::EstablishStructuralArray { .. }
                            | terminal_psi::OperationKind::EstablishZeroedStructural {}
                            | terminal_psi::OperationKind::EstablishStructuralLocal {}
                            | terminal_psi::OperationKind::EstablishTrivialAffineLocal { .. }
                            | terminal_psi::OperationKind::EstablishByteSequenceLiteral { .. }
                            | terminal_psi::OperationKind::MoveStructuralValue { .. }
                            | terminal_psi::OperationKind::MoveStructuralField { .. }
                            | terminal_psi::OperationKind::DecomposeStructuralValue { .. }
                            | terminal_psi::OperationKind::StructuralLeafCopy { .. }
                            | terminal_psi::OperationKind::StructuralCaseLeafCopy { .. }
                    ) || is_pure_call;
                    if (!propagates_only_inputs || any_input_tainted)
                        && tainted.insert(result.place)
                    {
                        changed = true;
                    }
                }
            }
            for_each_successor_args(&block.terminator, |target, structural_arguments| {
                let Some(target_slot) = block_slot(target) else {
                    missing_target = true;
                    return;
                };
                let target_params = &machine.blocks[target_slot].structural_parameters;
                for (parameter, argument) in target_params.iter().zip(structural_arguments.iter()) {
                    if tainted.contains(argument.place)
                        && place_has_borrowed(parameter.place)
                        && tainted.insert(parameter.place)
                    {
                        changed = true;
                    }
                }
            });
            if missing_target {
                return 2;
            }
        }
        if !changed {
            break;
        }
    }
    for &(_, place) in candidates {
        if tainted.contains(place) {
            return 2;
        }
    }

    // Part 2: Verify every candidate `(target, place)` is syntactically dead
    // across all blocks reachable from `target`.
    let mut sorted = candidates.to_vec();
    sorted.sort_unstable();
    sorted.dedup();
    let mut reachable_marks = arena::EpochMarks::new(block_count);
    let mut block_stack = Vec::new();
    let mut cursor = 0usize;
    while cursor < sorted.len() {
        let target = sorted[cursor].0;
        let group_start = cursor;
        while cursor < sorted.len() && sorted[cursor].0 == target {
            cursor += 1;
        }
        let Some(start_slot) = block_slot(target) else {
            return 3;
        };
        reachable_marks.clear();
        block_stack.clear();
        reachable_marks.mark(start_slot as u32);
        block_stack.push(start_slot);
        while let Some(slot) = block_stack.pop() {
            for (_, succ) in machine.blocks[slot].terminator.successor_edge_iter() {
                let Some(succ_slot) = block_slot(succ) else {
                    return 3;
                };
                if reachable_marks.mark(succ_slot as u32) {
                    block_stack.push(succ_slot);
                }
            }
        }
        let mut group_places = arena::IdSet::<semantic_vocabulary::PlaceId>::new();
        for &(_, place) in &sorted[group_start..cursor] {
            group_places.insert(place);
        }
        for (slot, block) in machine.blocks.iter().enumerate().take(block_count) {
            if !reachable_marks.is_marked(slot as u32) {
                continue;
            }
            for parameter in &block.structural_parameters {
                if group_places.contains(parameter.place) {
                    return 3;
                }
            }
            for operation in &block.operations {
                if let Some(result) = operation.result.as_structural()
                    && group_places.contains(result.place)
                {
                    return 3;
                }
                for argument in operation.kind.structural_arguments() {
                    if group_places.contains(argument.place) {
                        return 3;
                    }
                }
                let mut uses_group = false;
                operation.kind.visit_storage_uses_with_arguments(
                    |_| true,
                    |usage, _| {
                        uses_group |= storage_use_root(&usage)
                            .is_some_and(|root| group_places.contains(root));
                    },
                );
                if uses_group {
                    return 3;
                }
                if let terminal_psi::OperationKind::StoreStructuralField { destination, .. } =
                    &operation.kind
                    && group_places.contains(*destination)
                {
                    return 3;
                }
            }
            let mut mentioned = false;
            for_each_successor_args(&block.terminator, |_, structural_arguments| {
                if structural_arguments
                    .iter()
                    .any(|arg| group_places.contains(arg.place))
                {
                    mentioned = true;
                }
            });
            if mentioned {
                return 3;
            }
            if let terminal_psi::Terminator::ReturnStructural { source, .. } = &block.terminator
                && group_places.contains(*source)
            {
                return 3;
            }
            if let terminal_psi::Terminator::InvokeNoNormal {
                structural_arguments,
                ..
            } = &block.terminator
                && structural_arguments
                    .iter()
                    .any(|arg| group_places.contains(arg.place))
            {
                return 3;
            }
            for (edge, actions) in block.terminator.cleanup_rosters() {
                if let Some(plan) = pending_plan {
                    let scheduled = plan
                        .cleanup
                        .binary_search_by_key(&edge, |(edge, _)| *edge)
                        .map_or(&[][..], |position| plan.cleanup[position].1.as_slice());
                    if !actions.is_empty() && cleanup_already_installed(actions, scheduled, plan) {
                        if actions
                            .iter()
                            .any(|action| group_places.contains(action.place()))
                        {
                            return 3;
                        }
                    } else {
                        let has_scheduled_roots = plan.scheduled_roots != arena::IdSet::new();
                        if actions.iter().any(|action| {
                            (!has_scheduled_roots || !plan.scheduled_roots.contains(action.place()))
                                && group_places.contains(action.place())
                        }) || scheduled
                            .iter()
                            .any(|action| group_places.contains(action.place()))
                        {
                            return 3;
                        }
                    }
                } else if actions
                    .iter()
                    .any(|action| group_places.contains(action.place()))
                {
                    return 3;
                }
            }
        }
    }
    0
}

#[cfg(test)]
fn successor_cleanup_places_all_dead_after_target(
    machine: &terminal_psi::TerminalMachine,
    candidates: &[(semantic_vocabulary::BlockId, semantic_vocabulary::PlaceId)],
    place_has_borrowed: &impl Fn(semantic_vocabulary::PlaceId) -> bool,
    pure_literal_or_input_machines: &arena::IdSet<MachineId>,
) -> bool {
    successor_cleanup_places_all_dead_after_target_reason_with_plan(
        machine,
        None,
        candidates,
        place_has_borrowed,
        pure_literal_or_input_machines,
    ) == 0
}

#[allow(clippy::too_many_arguments)]
fn install_storage_plan_detail(
    machine: &mut terminal_psi::TerminalMachine,
    plan: &terminal_semantics::plain_affine::Plan,
    precomputed_dead_successor_ok: Option<bool>,
    module_tracks_native_addresses: bool,
    allow_dead_successor_invariant: bool,
    module_has_disposable_type_parameter: bool,
    type_id_has_borrowed: &impl Fn(semantic_vocabulary::StructuralTypeId) -> bool,
    type_id_is_disposable: &impl Fn(semantic_vocabulary::StructuralTypeId) -> bool,
    pure_literal_or_input_machines: &arena::IdSet<MachineId>,
) -> Checked<(bool, bool, bool, bool, bool)> {
    let has_scheduled_roots = plan.scheduled_roots != arena::IdSet::new();
    let update_stores = !plan.stores.is_empty();
    let update_rosters = has_scheduled_roots || !plan.cleanup.is_empty();
    if !update_stores && !update_rosters {
        return Ok((false, false, false, false, false));
    }
    let place_borrowed_flags: Vec<(semantic_vocabulary::PlaceId, bool)> =
        if !update_rosters || module_tracks_native_addresses {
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
    let disposable_param_places: Vec<(semantic_vocabulary::PlaceId, bool)> =
        if !update_rosters || !module_has_disposable_type_parameter {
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
                            .is_none_or(type_id_is_disposable),
                    )
                })
                .collect()
        };
    let place_is_disposable_param = |place: semantic_vocabulary::PlaceId| -> bool {
        if !module_has_disposable_type_parameter {
            return false;
        }
        usize::try_from(place.get() - 1)
            .ok()
            .and_then(|slot| disposable_param_places.get(slot))
            .filter(|&&(id, _)| id == place)
            .or_else(|| disposable_param_places.iter().find(|&&(id, _)| id == place))
            .is_none_or(|&(_, flag)| flag)
    };
    // Receiving storage may be intact or exactly vacated by a preceding
    // move. Install the mode reconstructed from the final ownership
    // frontier; source syntax alone cannot distinguish them. The checker
    // independently reconstructs these modes and the disposal schedule.
    let mut stores_changed = false;
    let mut rosters_changed = false;
    let mut successor_borrowed_candidates: Vec<(
        semantic_vocabulary::BlockId,
        semantic_vocabulary::PlaceId,
    )> = Vec::new();
    let mut successor_borrowed_rosters_changed = false;
    let mut invoke_owned_changed = false;
    let mut disposable_param_cleanup_changed = false;
    let mut successor_edges: Vec<(semantic_vocabulary::EdgeId, semantic_vocabulary::BlockId)> =
        Vec::new();
    let mut edge_borrowed_places: Vec<semantic_vocabulary::PlaceId> = Vec::new();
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
            successor_edges.clear();
            successor_edges.extend(block.terminator.successor_edge_iter());
            for (edge, actions) in block.terminator.cleanup_rosters_mut() {
                let scheduled = plan
                    .cleanup
                    .binary_search_by_key(&edge, |(edge, _)| *edge)
                    .map_or(&[][..], |position| plan.cleanup[position].1.as_slice());
                if !actions.is_empty() && cleanup_already_installed(actions, scheduled, plan) {
                    continue;
                }
                let successor_target = successor_edges
                    .iter()
                    .find_map(|&(succ_edge, target)| (succ_edge == edge).then_some(target));
                let had_invoke_owned = actions.iter().any(|action| {
                    matches!(
                        action,
                        terminal_psi::TerminalAffineCleanupAction::InvokeOwned(_)
                    )
                });
                let mut edge_changed = false;
                edge_borrowed_places.clear();
                if has_scheduled_roots && !actions.is_empty() {
                    let before = actions.len();
                    actions.retain(|action| {
                        if plan.scheduled_roots.contains(action.place()) {
                            if matches!(
                                action,
                                terminal_psi::TerminalAffineCleanupAction::DiscardRoot(_)
                                    | terminal_psi::TerminalAffineCleanupAction::DiscardResidual(_)
                            ) && place_is_disposable_param(action.place())
                            {
                                disposable_param_cleanup_changed = true;
                            }
                            if successor_target.is_some() && place_has_borrowed(action.place()) {
                                edge_borrowed_places.push(action.place());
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
                        } else {
                            if matches!(
                                action,
                                terminal_psi::TerminalAffineCleanupAction::DiscardRoot(_)
                                    | terminal_psi::TerminalAffineCleanupAction::DiscardResidual(_)
                            ) && place_is_disposable_param(action.place())
                            {
                                disposable_param_cleanup_changed = true;
                            }
                            if successor_target.is_some() && place_has_borrowed(action.place()) {
                                edge_borrowed_places.push(action.place());
                            }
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
                    if let Some(target) = successor_target
                        && !edge_borrowed_places.is_empty()
                    {
                        if module_tracks_native_addresses {
                            successor_borrowed_rosters_changed = true;
                        } else {
                            for &place in &edge_borrowed_places {
                                successor_borrowed_candidates.push((target, place));
                            }
                        }
                    }
                }
            }
        }
    }
    let has_dead_or_live_successor_candidates = !successor_borrowed_candidates.is_empty();
    let needs_reference_end_rescan = if successor_borrowed_rosters_changed {
        true
    } else if !invoke_owned_changed && has_dead_or_live_successor_candidates {
        match precomputed_dead_successor_ok {
            Some(all_dead) => !all_dead,
            None => {
                successor_cleanup_places_all_dead_after_target_reason_with_plan(
                    machine,
                    None,
                    &successor_borrowed_candidates,
                    &place_has_borrowed,
                    pure_literal_or_input_machines,
                ) != 0
            }
        }
    } else {
        false
    };
    let successor_borrowed_rosters_changed_for_analyses = needs_reference_end_rescan
        || (has_dead_or_live_successor_candidates && !allow_dead_successor_invariant);
    Ok((
        stores_changed || rosters_changed,
        successor_borrowed_rosters_changed_for_analyses,
        needs_reference_end_rescan,
        invoke_owned_changed,
        invoke_owned_changed || disposable_param_cleanup_changed,
    ))
}

/// Statically collect per-machine structural store candidates whose displaced
/// value requires cleanup (so only stores that actually receive
/// `ReplaceDiscardable` during storage planning trigger move+store expansion).
fn collect_displaced_store_candidates(
    module: &terminal_psi::TerminalModule,
    finished_slots: &[bool],
    tiles: &terminal_semantics::module_analyses::ModuleSummaryTable,
    type_index: &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
    parallel: bool,
) -> (Vec<bool>, Vec<Vec<Displacement>>) {
    use terminal_psi::{
        OperationKind, StructuralAccess, StructuralMultiplicity, StructuralPathSegment,
        StructuralStoreDisposition,
    };

    let has_non_discardable_type = module
        .types
        .structural_types
        .iter()
        .any(|ty| !ty.no_code_affine_cleanup && !ty.descriptor_cleanup);
    let type_has_borrowed_storage: Vec<bool> = module
        .types
        .structural_types
        .iter()
        .map(|decl| type_index.has_borrowed_storage(decl.id))
        .collect();
    let candidates_by_slot =
        lower::machine_order::map_ordered(parallel, 0..module.machines.len(), |machine_index| {
            let row = tiles.get(machine_index).expect("storage tile");
            if !has_non_discardable_type
                || finished_slots.get(machine_index).copied().unwrap_or(false)
                || !row.sum_or_displaced()
                || row.store_blocks == 0
            {
                return Vec::new();
            }
            let machine = &module.machines[machine_index];
            let mut place_info: Vec<
                Option<(
                    semantic_vocabulary::StructuralTypeId,
                    StructuralMultiplicity,
                )>,
            > = Vec::new();
            let mut mutable_borrow_parameters = arena::EpochMarks::new(0);
            let place_count = machine.structural_places.len();
            place_info.clear();
            place_info.resize(place_count, None);
            mutable_borrow_parameters.clear_and_resize(place_count);
            for parameter in machine
                .structural_parameters
                .iter()
                .chain(machine.block_structural_parameters())
            {
                if let Some(slot) = usize::try_from(parameter.place.get() - 1)
                    .ok()
                    .filter(|&slot| slot < place_count)
                {
                    place_info[slot] = Some((parameter.structural_type, parameter.multiplicity));
                    if parameter.access == StructuralAccess::MutableBorrow {
                        mutable_borrow_parameters.mark(slot as u32);
                    }
                }
            }
            for operation in machine.operations() {
                if let Some(result) = operation.result.structural()
                    && let Some(slot) = usize::try_from(result.place.get() - 1)
                        .ok()
                        .filter(|&slot| slot < place_count)
                {
                    place_info[slot] = Some((result.structural_type, result.multiplicity));
                }
            }
            let mut candidates = Vec::new();
            for operation in machine.operations() {
                let OperationKind::StoreStructuralField {
                    destination,
                    path,
                    value,
                    ..
                } = &operation.kind
                else {
                    continue;
                };
                let crosses_referent = path.contains(&StructuralPathSegment::Referent);
                let is_mutable_borrow_parameter = !crosses_referent
                    && usize::try_from(destination.get() - 1)
                        .ok()
                        .is_some_and(|slot| mutable_borrow_parameters.is_marked(slot as u32));
                let borrowed_window = is_mutable_borrow_parameter || crosses_referent;
                if terminal_semantics::structural_store_value_admitted(
                    machine,
                    type_index,
                    StructuralStoreDisposition::ReplaceDiscardable,
                    value.place,
                ) {
                    continue;
                }
                let Some((structural_type, multiplicity)) = usize::try_from(value.place.get() - 1)
                    .ok()
                    .and_then(|slot| place_info.get(slot).copied().flatten())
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
                candidates.push((operation.id, structural_type, multiplicity, borrowed_window));
            }
            candidates
        });
    (type_has_borrowed_storage, candidates_by_slot)
}

/// Expand occupied structural replacements through `@mutable` storage whose
/// displaced value requires cleanup (such as a sum holding a `dropped by`
/// linear payload) into `MoveStructuralField` + `StoreStructuralField(Vacant)`.
fn apply_displaced_stores_for_machine(
    structural_types: &[terminal_psi::StructuralTypeDeclaration],
    machine: &mut terminal_psi::TerminalMachine,
    tables: &mut terminal_check_tables::CheckTables,
    sources: &mut terminal_check_tables::CheckingRows<MachineId, MachineSources>,
    mut displacements: Vec<Displacement>,
) -> Checked<bool> {
    use semantic_vocabulary::{PlaceId, StructuralPlaceKind};
    use terminal_check_tables::ProgramPoint;
    use terminal_check_tables::bindings::{PlaceOrigin, PlaceRow};
    use terminal_psi::{
        Operation, OperationKind, OperationResult, StructuralAccess, StructuralArgument,
        StructuralOperationResult, StructuralPathSegment, StructuralPlaceDeclaration,
    };

    if displacements.len() > 1 && !displacements.is_sorted_by_key(|(op_id, ..)| *op_id) {
        displacements.sort_unstable_by_key(|(op_id, ..)| *op_id);
    }
    let owner = machine.id;
    let Some(machine_tables) = tables.machines.get_mut(owner) else {
        return Ok(false);
    };
    let Some(machine_sources) = sources.get_mut(owner) else {
        return Ok(false);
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
                let (_, structural_type, multiplicity, borrowed_window) = displacements[position];
                // The original store remains available here. Only copy
                // its path when emitting the additional move.
                let OperationKind::StoreStructuralField {
                    destination,
                    path,
                    field,
                    ..
                } = &operation.kind
                else {
                    return Err(crate::publication::identity(
                        owner,
                        "displaced operation is not a structural store",
                    ));
                };
                let (destination, field) = (*destination, *field);
                let origin = machine_sources.operations.get(operation.id).unwrap_or(
                    terminal_check_tables::program::SourceOrigin::Unpositioned(
                        terminal_check_tables::program::Unpositioned::ReferenceLastUse,
                    ),
                );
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
                    OperationResult::Structural(terminal_psi::SlabItem::new(
                        StructuralOperationResult {
                            place: next_place,
                            structural_type,
                            multiplicity,
                            qualifications: terminal_psi::ThinList::new(),
                            projected_qualifications: terminal_psi::ThinList::new(),
                            additional_input_qualifications: terminal_psi::ThinList::new(),
                            qualification_establishments: terminal_psi::ThinList::new(),
                            claims: terminal_psi::ThinList::new(),
                        },
                    )),
                    if borrowed_window {
                        OperationKind::MoveStructuralField {
                            source: destination,
                            path: path.clone(),
                            field,
                        }
                    } else {
                        let mut source_path = path.clone();
                        if let Some(field_id) = field {
                            let identity = structural_types.iter().find_map(|decl| {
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
                                path: (source_path).into(),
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
        block.operations = operations.into();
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
        machine_tables.places.compact();
        Ok(true)
    } else {
        Ok(false)
    }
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
    fn owned_cleanup_preserves_ir_and_claim_work_and_only_plain_calls_stay_local() {
        use lower::machine_order::ApplyOutcome;
        use semantic_vocabulary::{
            BlockId, ContractId, EdgeId, OperationId, PlaceId, StructuralPlaceKind,
            StructuralTypeId,
        };
        use terminal_psi::{
            Block, MachineContract, Operation, OperationKind, OperationResult, StructuralAccess,
            StructuralArgument, StructuralMultiplicity, StructuralParameterDeclaration,
            StructuralPlaceDeclaration, TerminalMachine, Terminator,
        };
        let place = PlaceId::new(1).unwrap();
        let structural_type = StructuralTypeId::new(1).unwrap();
        let entry = BlockId::new(1).unwrap();
        let edge = EdgeId::new(1).unwrap();
        let cleanup_machine = MachineId::new(2).unwrap();
        let subject = StructuralArgument::whole(place, StructuralAccess::Owned);
        let identity = terminal_psi::TerminalIdentityIndex(1);
        let mut module = terminal_psi::TerminalModule::declarations();
        module
            .types
            .structural_types
            .push(terminal_psi::StructuralTypeDeclaration {
                declaration_identity: identity,
                identity,
                id: structural_type,
                quotient_carrier: None,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Affine,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: Some(terminal_psi::NominalCleanupSelection {
                    declaration: terminal_psi::NominalDeclarationIdentity::new(identity),
                    cleanup_machine: Some(cleanup_machine),
                    authorized_consumers: vec![cleanup_machine],
                }),
                shape: terminal_psi::StructuralTypeShape::Record {
                    fields: vec![],
                    storage: terminal_psi::StructuralRecordStorage::Packed,
                },
                scalar_restriction: None,
                requires: vec![],
            });
        let mut contract = MachineContract::empty(ContractId::new(1).unwrap());
        contract
            .structural_parameters
            .push(StructuralParameterDeclaration {
                position: 0,
                place,
                structural_type,
                multiplicity: StructuralMultiplicity::Affine,
                access: StructuralAccess::Owned,
                qualifications: Default::default(),
                projected_qualifications: Default::default(),
                additional_input_qualifications: Default::default(),
            });
        let caller = TerminalMachine {
            call_formations: Default::default(),
            assembly_target_requirement: Default::default(),
            assembly_verbatim: false,
            id: MachineId::new(1).unwrap(),
            attachment: None,
            ranked_scc: None,
            structural_places: vec![StructuralPlaceDeclaration {
                id: place,
                kind: StructuralPlaceKind::Parameter { position: 0 },
            }]
            .into(),
            block_entry_claims: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry,
            blocks: vec![Block::plain(
                entry,
                vec![],
                Terminator::ReturnUnit {
                    edge,
                    cleanup_actions: Default::default(),
                },
            )]
            .into(),
            contract,
        };
        let mut target = caller.clone();
        target.id = cleanup_machine;
        target.blocks[0].operations.push(Operation {
            id: OperationId::new(1).unwrap(),
            kind: OperationKind::DecomposeStructuralValue {
                subject: subject.clone(),
            },
            result: OperationResult::Unit,
            required_contract: None,
            static_reach_binding: None,
            suspension_crossing: None,
        });
        module.machines.extend([caller.clone(), target]);
        let mut plan = terminal_semantics::plain_affine::Plan::default();
        plan.scheduled_roots.insert(place);
        plan.cleanup.push((
            edge,
            vec![terminal_psi::TerminalAffineCleanupAction::InvokeOwned(
                terminal_psi::OwnedCleanupInvocation {
                    subject: subject.clone(),
                    structural_type,
                    cleanup_machine,
                    claim_transfers: vec![],
                    requirement_obligations: vec![],
                },
            )],
        ));
        let install = |targets: &[PlainCleanup], expected| {
            let mut machine = caller.clone();
            let (outcome, rescan, claims, local_call) = install_storage_plan_outcome(
                &mut machine,
                &plan,
                None,
                false,
                true,
                false,
                &|_| false,
                &|_| false,
                &arena::IdSet::new(),
                targets,
            )
            .unwrap();
            assert!(outcome == expected);
            assert!(claims && !rescan);
            assert_eq!(local_call, expected == ApplyOutcome::LocalOnly);
            assert_eq!(
                machine.blocks[0]
                    .terminator
                    .cleanup_rosters()
                    .next()
                    .unwrap()
                    .1,
                plan.cleanup[0].1
            );
            machine
        };
        let conservative = install(&[], ApplyOutcome::AffectsCallers);
        assert_eq!(
            install(
                &plain_cleanup_targets(&module, &|_| false),
                ApplyOutcome::LocalOnly
            ),
            conservative
        );
        install(
            &plain_cleanup_targets(&module, &|_| true),
            ApplyOutcome::AffectsCallers,
        );
        module.types.structural_types[0].descriptor_cleanup = true;
        install(
            &plain_cleanup_targets(&module, &|_| false),
            ApplyOutcome::AffectsCallers,
        );
        module.types.structural_types[0].descriptor_cleanup = false;
        module.machines[1].blocks[0].operations[0].kind =
            OperationKind::StorageAddress { source: subject };
        install(
            &plain_cleanup_targets(&module, &|_| false),
            ApplyOutcome::AffectsCallers,
        );
        module.machines[1].blocks.clear();
        install(
            &plain_cleanup_targets(&module, &|_| false),
            ApplyOutcome::AffectsCallers,
        );
    }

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

    #[test]
    fn successor_cleanup_deadness_and_taint_enforces_positive_and_negative_twins() {
        use semantic_vocabulary::{
            BlockId, ContractId, EdgeId, MachineId, OperationId, PlaceId, StructuralFieldId,
            StructuralPlaceKind, StructuralTypeId,
        };
        use terminal_psi::{
            Block, MachineContract, Operation, OperationKind, OperationResult, StructuralAccess,
            StructuralArgument, StructuralMultiplicity, StructuralOperationResult,
            StructuralParameterDeclaration, StructuralPlaceDeclaration, TerminalMachine,
            Terminator,
        };

        let block_1 = BlockId::new(1).unwrap();
        let block_2 = BlockId::new(2).unwrap();
        let edge_1 = EdgeId::new(1).unwrap();
        let edge_2 = EdgeId::new(2).unwrap();
        let p_param = PlaceId::new(1).unwrap();
        let p_lit = PlaceId::new(2).unwrap();
        let p_rec = PlaceId::new(3).unwrap();
        let p_ref = PlaceId::new(4).unwrap();
        let ty_borr = StructuralTypeId::new(1).unwrap();
        let op1 = OperationId::new(1).unwrap();
        let op2 = OperationId::new(2).unwrap();
        let op3 = OperationId::new(3).unwrap();

        let make_res = |place| {
            OperationResult::Structural(terminal_psi::SlabItem::new(StructuralOperationResult {
                place,
                structural_type: ty_borr,
                multiplicity: StructuralMultiplicity::Affine,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                claims: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
                qualification_establishments: Vec::new().into(),
            }))
        };
        let make_op = |id, kind, result| Operation {
            id,
            kind,
            result,
            required_contract: None,
            static_reach_binding: None,
            suspension_crossing: None,
        };

        let mut contract = MachineContract::empty(ContractId::new(1).unwrap());
        contract
            .structural_parameters
            .push(StructuralParameterDeclaration {
                position: 0,
                place: p_param,
                structural_type: ty_borr,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access: StructuralAccess::MutableBorrow,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
            });

        let mut machine = TerminalMachine {
            call_formations: Default::default(),
            assembly_target_requirement: Default::default(),
            assembly_verbatim: false,
            id: MachineId::new(1).unwrap(),
            attachment: None,
            ranked_scc: None,
            structural_places: vec![
                StructuralPlaceDeclaration {
                    id: p_param,
                    kind: StructuralPlaceKind::Parameter { position: 0 },
                },
                StructuralPlaceDeclaration {
                    id: p_lit,
                    kind: StructuralPlaceKind::OperationResult {
                        producer: op1,
                        structural_type: ty_borr,
                    },
                },
                StructuralPlaceDeclaration {
                    id: p_rec,
                    kind: StructuralPlaceKind::OperationResult {
                        producer: op2,
                        structural_type: ty_borr,
                    },
                },
                StructuralPlaceDeclaration {
                    id: p_ref,
                    kind: StructuralPlaceKind::OperationResult {
                        producer: op3,
                        structural_type: ty_borr,
                    },
                },
            ]
            .into(),
            block_entry_claims: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry: block_1,
            blocks: vec![
                Block {
                    id: block_1,
                    parameters: Default::default(),
                    erased_scalar_formals: Vec::new().into(),
                    erased_proof_formals: Vec::new().into(),
                    structural_parameters: Default::default(),
                    assembly_exit: None,
                    operations: vec![
                        make_op(
                            op1,
                            OperationKind::EstablishByteSequenceLiteral {
                                destination: p_lit,
                                bytes: b"hello".to_vec(),
                                qualifications: Vec::new(),
                            },
                            make_res(p_lit),
                        ),
                        make_op(
                            op2,
                            OperationKind::EstablishRecord {
                                fields: vec![terminal_psi::RecordFieldInitializer {
                                    field: StructuralFieldId::new(1).unwrap(),
                                    value: terminal_psi::RecordFieldValue::Structural(
                                        StructuralArgument {
                                            place: p_lit,
                                            path: Vec::new().into(),
                                            access: StructuralAccess::Owned,
                                        },
                                    ),
                                }],
                            },
                            make_res(p_rec),
                        ),
                        make_op(
                            op3,
                            OperationKind::EstablishReference {
                                source: StructuralArgument {
                                    place: p_param,
                                    path: Vec::new().into(),
                                    access: StructuralAccess::SharedBorrow,
                                },
                                storage: None,
                            },
                            make_res(p_ref),
                        ),
                    ]
                    .into(),
                    terminator: Terminator::Jump {
                        edge: edge_1,
                        target: block_2,
                        arguments: Vec::new().into(),
                        erased_arguments: Vec::new().into(),
                        erased_proof_arguments: Vec::new().into(),
                        structural_arguments: Vec::new().into(),
                        cleanup_actions: Vec::new().into(),
                    },
                },
                Block {
                    id: block_2,
                    parameters: Default::default(),
                    erased_scalar_formals: Vec::new().into(),
                    erased_proof_formals: Vec::new().into(),
                    structural_parameters: Default::default(),
                    assembly_exit: None,
                    operations: Default::default(),
                    terminator: Terminator::ReturnUnit {
                        edge: edge_2,
                        cleanup_actions: Vec::new().into(),
                    },
                },
            ]
            .into(),
            contract,
        };

        let always_borrowed = |_: PlaceId| true;
        let pure_machines = arena::IdSet::new();

        // Positive: dead literal-backed record `p_rec` is untainted and unused after `block_2`.
        assert!(successor_cleanup_places_all_dead_after_target(
            &machine,
            &[(block_2, p_rec)],
            &always_borrowed,
            &pure_machines,
        ));
        // Negative 1: machine parameter `p_param` fails closed.
        assert!(!successor_cleanup_places_all_dead_after_target(
            &machine,
            &[(block_2, p_param)],
            &always_borrowed,
            &pure_machines,
        ));
        // Negative 2: dead reference `p_ref` derived from `p_param` is tainted and fails closed.
        assert!(!successor_cleanup_places_all_dead_after_target(
            &machine,
            &[(block_2, p_ref)],
            &always_borrowed,
            &pure_machines,
        ));
        // Negative 3: `p_rec` still referenced in `block_2` fails closed.
        machine.blocks[1].terminator = Terminator::ReturnStructural {
            edge: edge_2,
            source: p_rec,
            returned_claims: Vec::new(),
            cleanup_actions: Vec::new().into(),
        };
        assert!(!successor_cleanup_places_all_dead_after_target(
            &machine,
            &[(block_2, p_rec)],
            &always_borrowed,
            &pure_machines,
        ));
    }
}
