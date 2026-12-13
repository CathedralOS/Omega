//! Ownership walks, store-disposition planning, sum disposal expansion, and
//! final storage claim publication on a lowered Terminal Psi module.

use crate::{
    Elaboration, MachineNames, MachineSources, lower, publication, references, sum_disposal,
};
use arena::IdTable;
use semantic_vocabulary::MachineId;
use terminal_check_tables::{Checked, Construct, Refusal, RefusalReason};

/// `further` receives every machine whose storage plan is refused as not
/// supported after the first, which is the refusal returned; the plan of
/// each later machine is still made, so one compilation names them all.
pub(super) fn finish_storage(
    diagnostic: MachineId,
    elaboration: &mut Elaboration,
    further: &mut Vec<Refusal>,
    carried: Option<terminal_semantics::ReusableModuleAnalyses>,
    parallel: bool,
) -> Checked<()> {
    elaboration.with_provisional_provider_candidates(|elaboration| {
        finish_storage_inner(diagnostic, elaboration, further, carried, parallel)
    })
}

fn finish_storage_inner(
    diagnostic: MachineId,
    elaboration: &mut Elaboration,
    further: &mut Vec<Refusal>,
    carried: Option<terminal_semantics::ReusableModuleAnalyses>,
    parallel: bool,
) -> Checked<()> {
    let mut unsupported: Vec<Refusal> = Vec::new();
    let names = &elaboration.names;
    let module = &mut elaboration.module;
    let tables = &mut elaboration.tables;
    let sources = &mut elaboration.sources;
    let (carried, dirty) = sum_disposal::expand_unmatched_sums(
        module,
        &elaboration.nominal_calls,
        tables,
        sources,
        carried,
        Vec::new(),
        None,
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
        references::ends::ReferenceEndScope::All,
        parallel,
    )?;
    // `default_obligations::install` flushes `ends_dirty` into `carried`
    // without editing `module`, so downstream passes receive a warm bundle.
    let carried = references::default_obligations::install(
        module,
        &elaboration.nominal_calls,
        tables,
        sources,
        carried,
        &ends_dirty,
        parallel,
    )?;
    let (carried, displaced_dirty) = expand_displaced_stores(
        module,
        &elaboration.nominal_calls,
        tables,
        sources,
        carried,
        &[],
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
    const MAX_STORAGE_CONVERGENCE_ROUNDS: usize = 16;
    for _ in 0..MAX_STORAGE_CONVERGENCE_ROUNDS {
        let mut rosters_changed_machines: Vec<MachineId> = Vec::new();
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
                |walks, machine| storage_plan(walks, machine, names, sources),
                |plan| match plan {
                    Ok(Ok(plan)) => Some(plan.graphed_machines.as_slice()),
                    _ => None,
                },
                |machine, plan| match plan? {
                    Ok(plan) => {
                        let (outcome, changed_rosters) =
                            install_storage_plan_outcome(machine, &plan)?;
                        if outcome == lower::machine_order::ApplyOutcome::AffectsCallers {
                            summary_changed_machines.push(machine.id);
                        } else if changed_rosters {
                            rosters_changed_machines.push(machine.id);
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
        summary_changed_machines.clear();
        carried = next_carried;
        dirty.clear();
        if follow_up_ends_dirty.is_empty() {
            break;
        }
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
    publication::claims::publish(
        diagnostic,
        module,
        &elaboration.nominal_calls,
        carried,
        &dirty,
        parallel,
    )?;
    // Publish inferred write frames after claim publication so Stage 05 and
    // Stage 06 (`validate_write_frames`) classify the exact same boundary calls
    // and completion receipts.
    lower::publish_write_frames(
        module,
        tables,
        &elaboration.static_reach_parameters,
        &mut elaboration.generic_callable_declarations,
    )?;
    // This is the emitted behavior before proving or publication. Keeping its
    // inventory here lets product consumers retain the exact judged module.
    module.execution.unoptimized_behavior = module
        .machines
        .iter()
        .map(terminal_psi::UnoptimizedMachineBehavior::capture)
        .collect();
    Ok(())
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

/// Install the store dispositions and cleanup `plan` reconstructed.
/// Returns `Ok(true)` iff any edge cleanup roster was mutated; store
/// dispositions (`StoreStructuralField::disposition`) are never read by
/// descriptor replay and cannot change another machine's plan.
#[cfg(test)]
pub(crate) fn install_storage_plan(
    machine: &mut terminal_psi::TerminalMachine,
    plan: &terminal_semantics::plain_affine::Plan,
) -> Checked<bool> {
    let (_, rosters_changed, _) = install_storage_plan_detail(machine, plan)?;
    Ok(rosters_changed)
}

fn install_storage_plan_outcome(
    machine: &mut terminal_psi::TerminalMachine,
    plan: &terminal_semantics::plain_affine::Plan,
) -> Checked<(lower::machine_order::ApplyOutcome, bool)> {
    let (any_changed, rosters_changed, invoke_owned_changed) =
        install_storage_plan_detail(machine, plan)?;
    // `StoreStructuralField::disposition` is never read by `ModuleAnalyses`
    // (descriptor rows, callee summaries, call fences, or reference ends), so
    // disposition-only edits commit back to `module.machines` while leaving
    // cached analyses warm.
    let outcome = if invoke_owned_changed {
        lower::machine_order::ApplyOutcome::AffectsCallers
    } else if rosters_changed {
        lower::machine_order::ApplyOutcome::LocalOnly
    } else if any_changed {
        lower::machine_order::ApplyOutcome::AnalysisInvariant
    } else {
        lower::machine_order::ApplyOutcome::Unchanged
    };
    Ok((outcome, rosters_changed))
}

/// Returns `(any_changed, rosters_changed, invoke_owned_changed)`.
/// Only `InvokeOwned` cleanup actions are read by descriptor replay
/// (`adapt_cleanup_rosters`) and call fences (`CallFences`); store dispositions
/// and non-invoking `DiscardRoot` / `RetireHome` actions are local-only.
fn install_storage_plan_detail(
    machine: &mut terminal_psi::TerminalMachine,
    plan: &terminal_semantics::plain_affine::Plan,
) -> Checked<(bool, bool, bool)> {
    let has_scheduled_roots = plan.scheduled_roots != arena::IdSet::new();
    if plan.stores.is_empty() && plan.cleanup.is_empty() && !has_scheduled_roots {
        return Ok((false, false, false));
    }
    // Receiving storage may be intact or exactly vacated by a preceding
    // move. Install the mode reconstructed from the final ownership
    // frontier; source syntax alone cannot distinguish them. The checker
    // independently reconstructs these modes and the disposal schedule.
    let update_stores = !plan.stores.is_empty();
    let update_rosters = has_scheduled_roots || !plan.cleanup.is_empty();
    let mut stores_changed = false;
    let mut rosters_changed = false;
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
            for (edge, actions) in block.terminator.cleanup_rosters_mut() {
                if has_scheduled_roots && !actions.is_empty() {
                    let before = actions.len();
                    actions.retain(|action| {
                        if plan.scheduled_roots.contains(action.place()) {
                            if matches!(
                                action,
                                terminal_psi::TerminalAffineCleanupAction::InvokeOwned(_)
                            ) {
                                invoke_owned_changed = true;
                            }
                            false
                        } else {
                            true
                        }
                    });
                    if actions.len() != before {
                        rosters_changed = true;
                    }
                }
                if let Ok(position) = plan.cleanup.binary_search_by_key(&edge, |(edge, _)| *edge)
                    && !plan.cleanup[position].1.is_empty()
                {
                    if !invoke_owned_changed
                        && plan.cleanup[position].1.iter().any(|action| {
                            matches!(
                                action,
                                terminal_psi::TerminalAffineCleanupAction::InvokeOwned(_)
                            )
                        })
                    {
                        invoke_owned_changed = true;
                    }
                    actions.extend(plan.cleanup[position].1.iter().cloned());
                    rosters_changed = true;
                }
            }
        }
    }
    Ok((
        stores_changed || rosters_changed,
        rosters_changed,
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
    parallel: bool,
) -> Checked<(
    Option<terminal_semantics::ReusableModuleAnalyses>,
    Vec<usize>,
)> {
    use semantic_vocabulary::{OperationId, PlaceId, StructuralFieldId, StructuralPlaceKind};
    use terminal_check_tables::ProgramPoint;
    use terminal_check_tables::bindings::{PlaceOrigin, PlaceRow};
    use terminal_psi::{
        Operation, OperationKind, OperationResult, StructuralAccess, StructuralMultiplicity,
        StructuralOperationResult, StructuralPathSegment, StructuralPlaceDeclaration,
        StructuralStoreDisposition,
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
    );

    // Every condition except whether the store actually overwrites an occupied
    // slot (`ReplaceDiscardable`) is static. Filter each machine's stores up
    // front so machines whose stores are all discardable or local never run an
    // ownership walk here.
    let mut candidate_machines: Vec<(usize, Vec<Displacement>)> = Vec::new();
    for (machine_index, machine) in module.machines.iter().enumerate() {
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
            if !is_mutable_borrow_param && !crosses_referent {
                continue;
            }
            if terminal_semantics::structural_store_value_admitted(
                machine,
                module.types.structural_types.iter(),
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
                    let (_, destination, ref path, field, structural_type, multiplicity) =
                        displacements[position];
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
                        OperationKind::MoveStructuralField {
                            source: destination,
                            path: path.clone(),
                            field,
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::CrashCeiling;
    use crate::body::{Body, Signature, Termination};
    use semantic_vocabulary::{MachineId, PlaceId, StructuralTypeId};
    use terminal_psi::{OwnedCleanupInvocation, StructuralArgument, TerminalAffineCleanupAction};

    fn minimal_machine_with_cleanup(
        actions: Vec<TerminalAffineCleanupAction>,
    ) -> (terminal_psi::TerminalMachine, semantic_vocabulary::EdgeId) {
        let entry = MachineId::new(1).unwrap();
        let mut bodies = IdTable::default();
        bodies.push(Body {
            assembly_target_requirement: Default::default(),
            slots: Vec::new(),
            statements: Vec::new(),
        });
        let mut signatures = IdTable::default();
        signatures.push(Signature {
            operational: Default::default(),
            parameters: Vec::new(),
            erased: Vec::new(),
            borrowed: Vec::new(),
            result: None,
            requires: Vec::new(),
            ensures: Vec::new(),
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            termination_premises: Vec::new(),
            content_ensures: Vec::new(),
            reaches: crate::Ceiling::Inferred,
            invokes: crate::Ceiling::Inferred,
            crashes: CrashCeiling::Authored(Vec::new()),
            termination: Termination::Silent,
            ranking: None,
        });
        let mut machine =
            super::super::program::lower_bodies(entry, &bodies, &signatures, &IdTable::default())
                .unwrap()
                .module
                .machines
                .pop()
                .unwrap();
        let (edge_id, roster) = machine.blocks[0]
            .terminator
            .cleanup_rosters_mut()
            .next()
            .unwrap();
        *roster = actions;
        (machine, edge_id)
    }

    #[test]
    fn install_storage_plan_fused_retain_tracks_invoke_owned_and_local_only() {
        let place_discard = PlaceId::new(1).unwrap();
        let place_invoke = PlaceId::new(2).unwrap();
        let place_keep = PlaceId::new(3).unwrap();

        // Removing a non-invoking DiscardRoot action yields LocalOnly.
        let (mut machine, _) = minimal_machine_with_cleanup(vec![
            TerminalAffineCleanupAction::DiscardRoot(place_discard),
            TerminalAffineCleanupAction::DiscardRoot(place_keep),
        ]);
        let mut scheduled = arena::IdSet::new();
        scheduled.insert(place_discard);
        let plan = terminal_semantics::plain_affine::Plan {
            affine_roots: arena::IdSet::new(),
            scheduled_roots: scheduled,
            copyable_owned_roots: arena::IdSet::new(),
            cleanup: Vec::new(),
            stores: Vec::new(),
            unavailable: Vec::new(),
            reference_ends: Vec::new(),
            borrowed_header_ends: Vec::new(),
            claims: None,
            graphed_machines: Vec::new(),
        };
        let (outcome, rosters_changed) = install_storage_plan_outcome(&mut machine, &plan).unwrap();
        assert!(outcome == lower::machine_order::ApplyOutcome::LocalOnly);
        assert!(rosters_changed);

        // Removing an InvokeOwned action via the fused retain loop yields AffectsCallers.
        let (mut machine_invoke, edge_id) = minimal_machine_with_cleanup(vec![
            TerminalAffineCleanupAction::InvokeOwned(OwnedCleanupInvocation {
                subject: StructuralArgument {
                    place: place_invoke,
                    path: Vec::new(),
                    access: terminal_psi::StructuralAccess::Owned,
                },
                structural_type: StructuralTypeId::new(1).unwrap(),
                cleanup_machine: MachineId::new(2).unwrap(),
                claim_transfers: Vec::new(),
                requirement_obligations: Vec::new(),
            }),
            TerminalAffineCleanupAction::DiscardRoot(place_keep),
        ]);
        let mut scheduled_invoke = arena::IdSet::new();
        scheduled_invoke.insert(place_invoke);
        let plan_invoke = terminal_semantics::plain_affine::Plan {
            affine_roots: arena::IdSet::new(),
            scheduled_roots: scheduled_invoke,
            copyable_owned_roots: arena::IdSet::new(),
            cleanup: vec![(
                edge_id,
                vec![TerminalAffineCleanupAction::DiscardRoot(place_discard)],
            )],
            stores: Vec::new(),
            unavailable: Vec::new(),
            reference_ends: Vec::new(),
            borrowed_header_ends: Vec::new(),
            claims: None,
            graphed_machines: Vec::new(),
        };
        let (outcome, rosters_changed) =
            install_storage_plan_outcome(&mut machine_invoke, &plan_invoke).unwrap();
        assert!(outcome == lower::machine_order::ApplyOutcome::AffectsCallers);
        assert!(rosters_changed);
    }
}
