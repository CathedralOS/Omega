// Support for `references`: turns the descriptor lifetime frontier into
// explicit `ReleaseReference` operations and relocates preceding obligations
// and collection contracts past the inserted releases.

use super::{identity, identity_at};
use crate::lower::machine_order::{ModuleWalks, WalkRefusal};
use crate::{SourceOrigin, Unpositioned};
#[cfg(test)]
use arena::IdTable;
use semantic_vocabulary::{CanonicalStructuralPathSegment, MachineId};
use terminal_check_tables::bindings::{self, Segment};
use terminal_check_tables::program::MachineSources;
use terminal_check_tables::{
    CheckTables, Checked, Construct, ProgramPoint, Refusal, RefusalReason,
};
use terminal_psi::{Operation, OperationKind, OperationResult, TerminalModule};
use terminal_semantics::plain_affine::Error;

fn planning_refusal(machine: MachineId, error: Error, sources: Option<&MachineSources>) -> Refusal {
    let refusal = WalkRefusal::new(&error);
    Refusal {
        source_span: refusal
            .origin(sources)
            .and_then(terminal_check_tables::program::SourceOrigin::authored_span),
        reason: refusal.reason,
        site: terminal_check_tables::RefusalSite::Machine(machine, refusal.concerns),
        detail: Box::from(refusal.detail),
        obligation: None,
    }
}

fn candidates_refusal(
    error: terminal_semantics::reference_ends::Error,
    sources: &terminal_check_tables::CheckingRows<MachineId, MachineSources>,
) -> Refusal {
    let machine_sources = sources.get(error.machine);
    let source_span = machine_sources.and_then(|sources| {
        error
            .edge
            .and_then(|edge| sources.edges.get(edge)?.authored_span())
            .or_else(|| {
                error
                    .operation
                    .and_then(|operation| sources.operations.get(operation)?.authored_span())
            })
            .or_else(|| {
                error
                    .block
                    .and_then(|block| sources.blocks.get(block)?.authored_span())
            })
    });
    let concerns = error
        .edge
        .map(Construct::Edge)
        .or_else(|| error.operation.map(Construct::Operation))
        .or_else(|| error.block.map(Construct::Block))
        .unwrap_or(Construct::Machine);
    let reason = if error.kind.is_analysis_limit() {
        RefusalReason::Unsupported
    } else {
        RefusalReason::ForeignIdentity
    };
    Refusal {
        source_span,
        reason,
        site: terminal_check_tables::RefusalSite::Machine(error.machine, concerns),
        detail: error.detail.as_ref().into(),
        obligation: None,
    }
}

type SumExpansion = (
    semantic_vocabulary::EdgeId,
    semantic_vocabulary::PlaceId,
    Box<[terminal_psi::StructuralPathSegment]>,
    semantic_vocabulary::StructuralTypeId,
);

struct PlannedReferenceEnd {
    end: terminal_semantics::plain_affine::ReferenceEnd,
    canonical_path: Option<Vec<CanonicalStructuralPathSegment>>,
}

enum MachineEndPlan {
    Empty,
    Ends(Box<[PlannedReferenceEnd]>),
    ExpandSum(SumExpansion),
    Refused(Refusal),
}

/// Plan the reference ends of one machine against the module of `walks`.
fn plan_machine_reference_ends(
    walks: &ModuleWalks<'_>,
    machine: &terminal_psi::TerminalMachine,
    candidates: Option<&terminal_semantics::reference_ends::Candidates>,
    history: Option<&terminal_semantics::reference_ends::ReferenceHistory<'_>>,
    sources: &terminal_check_tables::CheckingRows<MachineId, MachineSources>,
    allow_sum_expansion: bool,
) -> Checked<MachineEndPlan> {
    let owner = machine.id;
    let candidates =
        candidates.ok_or_else(|| identity(owner, "reference disposition lost its machine"))?;
    if candidates.is_empty() {
        return Ok(MachineEndPlan::Empty);
    }
    let plan = walks.affine(owner).and_then(|walks| {
        walks
            .with_reference_history(history)
            .plan_reference_ends(candidates)
    });
    // Installation needs only the ordered ends. Release ownership, cleanup
    // and graph rows here, before other machines finish planning.
    match plan {
        Ok(plan) => {
            let types = walks.types();
            let declared_types = &walks.module().types.structural_types;
            let planned_ends: Vec<PlannedReferenceEnd> = plan
                .reference_ends
                .into_iter()
                .map(|end| {
                    let canonical_path = match types {
                        Some(type_index) => terminal_semantics::canonical_inline_region(
                            type_index,
                            end.structural_type,
                            &end.source.path,
                        ),
                        None => terminal_semantics::canonical_inline_region(
                            declared_types.iter(),
                            end.structural_type,
                            &end.source.path,
                        ),
                    };
                    PlannedReferenceEnd {
                        end,
                        canonical_path,
                    }
                })
                .collect();
            Ok(MachineEndPlan::Ends(planned_ends.into_boxed_slice()))
        }
        Err(Error::MissingActiveCase {
            place,
            path,
            structural_type,
            site: Some(terminal_semantics::plain_affine::Site::Edge(edge)),
        }) if allow_sum_expansion => Ok(MachineEndPlan::ExpandSum((
            edge,
            place,
            path.into_boxed_slice(),
            structural_type,
        ))),
        Err(error) => Ok(MachineEndPlan::Refused(planning_refusal(
            owner,
            error,
            sources.get(owner),
        ))),
    }
}

/// Scope of machines to re-scan for reference-end candidates.
pub(crate) enum ReferenceEndScope<'a> {
    /// Scan every machine in the module (used on the initial pass).
    All,
    /// Scan only the listed machines (used when closed prelude machines are already finished).
    Only(&'a [MachineId]),
    /// Re-scan only machines affected by local roster edits (`local_only`) or
    /// summary-affecting edits (`summary_changed`) and their transitive callers.
    Affected {
        local_only: &'a [MachineId], // Mutated locally without changing callee summaries.
        summary_changed: &'a [MachineId], // Summary changed; requires re-scanning transitive callers.
    },
}

/// Pass configuration for [`install`].
pub(crate) struct ReferenceEndPass<'a> {
    pub case_cleanup: &'a crate::sum_disposal::CaseCleanup,
    pub local_only_dirty: &'a [usize],
    pub summary_changed_dirty: &'a [usize],
    pub scope: ReferenceEndScope<'a>,
    pub parallel: bool,
}

/// A machine whose reference ends cannot be planned yet is refused on its
/// own: the first such refusal is returned once every machine was tried,
/// and each later one is put in `further`.
///
/// Unmatched sum disposal edges discovered during reference-end planning are
/// expanded via [`crate::sum_disposal::expand_missing_case`] before failing so
/// that valid machines with both reference ends and unmatched sums succeed and
/// linear payloads inside unmatched sums report linear unconsumed violations
/// rather than `MissingActiveCase`.
pub(crate) fn install(
    module: &mut TerminalModule,
    nominal_calls: &[terminal_psi::generic_calls::NominalCallType],
    tables: &mut CheckTables,
    sources: &mut terminal_check_tables::CheckingRows<MachineId, MachineSources>,
    further: &mut Vec<terminal_check_tables::Refusal>,
    mut carried: Option<terminal_semantics::ReusableModuleAnalyses>,
    pass: ReferenceEndPass<'_>,
) -> Checked<(
    Option<terminal_semantics::ReusableModuleAnalyses>,
    Vec<usize>,
    Vec<usize>,
)> {
    let ReferenceEndPass {
        case_cleanup,
        local_only_dirty,
        summary_changed_dirty,
        scope,
        parallel,
    } = pass;
    let mut unsupported: Vec<terminal_check_tables::Refusal> = Vec::new();
    let mut hard_refusals: Vec<(usize, terminal_check_tables::Refusal)> = Vec::new();
    let mut all_local_dirty: Vec<usize> = Vec::new();
    let mut all_summary_dirty: Vec<usize> = Vec::new();
    let mut expanded_sum_cases: Vec<
        Vec<(
            semantic_vocabulary::EdgeId,
            semantic_vocabulary::PlaceId,
            Vec<terminal_psi::StructuralPathSegment>,
        )>,
    > = Vec::new();
    let mut unexpandable_sum_slots: Vec<bool> = Vec::new();
    let mut override_slots: Option<Vec<usize>> = None;
    let mut round_local_dirty: Vec<usize> = Vec::new();
    let mut round_summary_dirty: Vec<usize> = Vec::new();
    let mut relocated = Vec::new();

    // Reference-end installation only inserts `ReleaseReference` operations at
    // already-dead local descriptor positions; it never alters any callee's
    // call fence, signature, or borrowed-storage descriptor summary. Plan every
    // active machine against the warm `ModuleWalks` round that just produced
    // `candidates`. Only local edits and unmatched sums can require another
    // round. Return all mutated slots for subsequent passes.
    loop {
        let is_initial_round = override_slots.is_none();
        let (planned_machines, next_carried) = {
            let module = &*module;
            let sources_ref = &*sources;
            let unexpandable_ref = &unexpandable_sum_slots;
            let mut walks = if is_initial_round {
                match scope {
                    ReferenceEndScope::Affected {
                        summary_changed: [],
                        ..
                    } if summary_changed_dirty.is_empty() => {
                        ModuleWalks::from_reusable_cleanup_only(
                            module,
                            nominal_calls,
                            carried.take(),
                            local_only_dirty,
                        )
                    }
                    ReferenceEndScope::All
                    | ReferenceEndScope::Only(_)
                    | ReferenceEndScope::Affected { .. } => ModuleWalks::from_reusable_split(
                        module,
                        nominal_calls,
                        carried.take(),
                        local_only_dirty,
                        summary_changed_dirty,
                    ),
                }
            } else {
                ModuleWalks::from_reusable_split(
                    module,
                    nominal_calls,
                    carried.take(),
                    &round_local_dirty,
                    &round_summary_dirty,
                )
            };
            let only_machines = if let Some(slots) = &override_slots {
                Some(
                    slots
                        .iter()
                        .map(|&machine_slot| module.machines[machine_slot].id)
                        .collect(),
                )
            } else {
                match scope {
                    ReferenceEndScope::All => None,
                    ReferenceEndScope::Only(machines) => Some(machines.to_vec()),
                    ReferenceEndScope::Affected {
                        local_only,
                        summary_changed,
                    } => walks.reference_end_affected_machines(local_only, summary_changed),
                }
            };
            let mut target_slots: Vec<usize> = if let Some(slots) = override_slots.take() {
                slots
            } else {
                match &only_machines {
                    Some(machines) => {
                        let mut set = arena::IdSet::new();
                        for &machine in machines {
                            set.insert(machine);
                        }
                        module
                            .machines
                            .iter()
                            .enumerate()
                            .filter_map(|(slot, machine)| set.contains(machine.id).then_some(slot))
                            .collect()
                    }
                    None => (0..module.machines.len()).collect(),
                }
            };
            if let Some(tiles) = walks.tiles()
                && tiles.get(0).is_some()
                && (0..module.machines.len()).all(|slot| {
                    tiles
                        .get(slot)
                        .is_some_and(|summary| !summary.has_dynamic_call())
                })
            {
                target_slots.retain(|&slot| {
                    !tiles.get(slot).is_some_and(
                        terminal_semantics::module_analyses::MachineSummary::is_pure_scalar_tile,
                    )
                });
            }
            if target_slots.is_empty() {
                carried = walks.into_reusable();
                break;
            }
            let waves = if target_slots.len() > crate::ANALYSIS_WAVE {
                walks.waves(&target_slots, crate::ANALYSIS_WAVE)
            } else {
                vec![target_slots]
            };
            let default_tiles = Default::default();
            let mut evictor = terminal_semantics::module_analyses::WaveSlotEvictor::from_waves(
                module,
                walks.tiles().unwrap_or(&default_tiles),
                &waves,
            );
            let mut planned_all = Vec::new();
            for wave_slots in &waves {
                let planned = walks.plan_reference_wave(
                    wave_slots,
                    parallel,
                    |index, candidates, history| {
                        let machine = &module.machines[index];
                        let allow_sum_expansion =
                            !unexpandable_ref.get(index).copied().unwrap_or(false)
                                && case_cleanup.machine_may_need_cleanup(machine);
                        (
                            index,
                            plan_machine_reference_ends(
                                &walks,
                                machine,
                                candidates,
                                history,
                                sources_ref,
                                allow_sum_expansion,
                            ),
                        )
                    },
                );
                match planned {
                    Ok(plans) => planned_all.extend(plans),
                    Err(error) => {
                        // Candidate errors precede planning refusals. Preserve
                        // the lowest machine ID even across dependency waves.
                        let earlier: Vec<_> = waves
                            .iter()
                            .flatten()
                            .map(|&slot| module.machines[slot].id)
                            .filter(|&id| id < error.machine)
                            .collect();
                        if !earlier.is_empty()
                            && let Err(first) = walks.reference_end_candidates_for(Some(&earlier))
                        {
                            return Err(candidates_refusal(first, sources_ref));
                        }
                        return Err(candidates_refusal(error, sources_ref));
                    }
                }
                walks.finish_storage_wave(&mut evictor, wave_slots);
            }
            if planned_all.len() > 1 && !planned_all.is_sorted_by_key(|(index, _)| *index) {
                planned_all.sort_unstable_by_key(|(index, _)| *index);
            }
            (planned_all, walks.into_reusable())
        };
        carried = next_carried;
        round_local_dirty.clear();
        round_summary_dirty.clear();

        // Every inserted operation has the same source origin. Retain only
        // counts until the ordered installation has checked all end positions.
        let mut pending_sources = Vec::new();
        let mut pending_sum_expansions: Vec<(usize, SumExpansion)> = Vec::new();
        {
            let sources_ref = &*sources;
            for (index, planned) in planned_machines {
                let machine = &mut module.machines[index];
                let owner = machine.id;
                let ends = match planned? {
                    MachineEndPlan::Empty => continue,
                    MachineEndPlan::Ends(ends) => ends,
                    MachineEndPlan::ExpandSum(missing) => {
                        pending_sum_expansions.push((index, missing));
                        continue;
                    }
                    MachineEndPlan::Refused(refused)
                        if refused.reason == RefusalReason::Unsupported =>
                    {
                        unsupported.push(refused);
                        continue;
                    }
                    MachineEndPlan::Refused(refused) => {
                        if pending_sum_expansions.is_empty() {
                            return Err(refused);
                        }
                        hard_refusals.push((index, refused));
                        continue;
                    }
                };
                let source = sources_ref.get(owner).ok_or_else(|| {
                    identity(
                        owner,
                        "reference disposition lost its source correspondence",
                    )
                })?;
                let machine_tables = tables.machines.get_mut(owner).ok_or_else(|| {
                    identity(owner, "reference disposition lost its storage tables")
                })?;
                if ends.is_empty() {
                    continue;
                }
                let expected_new = ends.len();
                let mut ends = ends.into_vec().into_iter();
                relocated.clear();
                for block in &mut machine.blocks {
                    // `ends` is ordered by block; skip blocks with no pending reference ends
                    // without taking or reallocating `block.operations`.
                    let added = ends
                        .as_slice()
                        .iter()
                        .take_while(|planned| planned.end.at.0 == block.id)
                        .count();
                    if added == 0 {
                        continue;
                    }
                    let mut before = ProgramPoint::BlockEntry(block.id);
                    let old = std::mem::take(&mut block.operations);
                    let mut operations = Vec::with_capacity(old.len() + added);
                    let count = old.len();
                    let mut old = old.into_iter();
                    for position in 0..=count {
                        let at = (
                            block.id,
                            u32::try_from(position).map_err(|_| {
                                identity_at(
                                    owner,
                                    Construct::Block(block.id),
                                    "reference end position overflows",
                                )
                            })?,
                        );
                        let mut revised_before = before;
                        while ends
                            .as_slice()
                            .first()
                            .is_some_and(|planned| planned.end.at == at)
                        {
                            let PlannedReferenceEnd {
                                end,
                                canonical_path,
                            } = ends.next().expect("peeked reference end");
                            let argument = end.source;
                            let id = semantic_vocabulary::OperationId::new(
                                u64::try_from(
                                    source.operations.len() + (expected_new - ends.len()),
                                )
                                .expect("operation identity fits u64"),
                            )
                            .expect("nonzero operation identity");
                            let path = canonical_path.ok_or_else(|| {
                                identity_at(
                                    owner,
                                    Construct::Operation(id),
                                    "reference end has no exact owned path",
                                )
                            })?;
                            // Intern the released region like every other
                            // region an operation names, so the place table the
                            // checker receives covers it. The path walk also
                            // refuses a release that crosses borrowed storage.
                            let mut place =
                                *machine_tables.roots.get(argument.place).ok_or_else(|| {
                                    identity_at(
                                        owner,
                                        Construct::Operation(id),
                                        "reference end lost its exact root",
                                    )
                                })?;
                            for segment in path {
                                let segment = match segment {
                                    CanonicalStructuralPathSegment::Field(field) => {
                                        Segment::Field(field)
                                    }
                                    CanonicalStructuralPathSegment::FixedIndex(index) => {
                                        Segment::FixedIndex(index)
                                    }
                                    CanonicalStructuralPathSegment::Case(case) => {
                                        Segment::Case(case)
                                    }
                                    CanonicalStructuralPathSegment::Referent => {
                                        return Err(identity_at(
                                            owner,
                                            Construct::Operation(id),
                                            "reference end crosses borrowed storage",
                                        ));
                                    }
                                };
                                place = bindings::intern_projection(
                                    owner,
                                    &mut machine_tables.places,
                                    place,
                                    segment,
                                )?;
                            }
                            operations.push(Operation::unsuspended(
                                id,
                                OperationResult::Unit,
                                OperationKind::ReleaseReference {
                                    source: argument.place,
                                    path: (argument.path).to_vec(),
                                },
                            ));
                            revised_before = ProgramPoint::AfterOperation(id);
                        }
                        if revised_before != before {
                            relocated.push((before, revised_before));
                        }
                        let Some(operation) = old.next() else {
                            break;
                        };
                        before = ProgramPoint::AfterOperation(operation.id);
                        operations.push(operation);
                    }
                    block.operations = operations.into();
                }
                relocate_machine_points(machine_tables, &mut relocated);
                machine_tables.places.compact();
                if ends.next().is_some() {
                    return Err(identity(
                        owner,
                        "reference end has no owning operation boundary",
                    ));
                }
                pending_sources.push((owner, expected_new));
                round_local_dirty.push(index);
                all_local_dirty.push(index);
            }
        }
        for (owner, count) in pending_sources {
            let source = sources.get_mut(owner).ok_or_else(|| {
                identity(
                    owner,
                    "reference disposition lost its source correspondence",
                )
            })?;
            for _ in 0..count {
                source
                    .operations
                    .push(SourceOrigin::Unpositioned(Unpositioned::ReferenceLastUse).into());
            }
        }
        // A reborrow can keep its parent live across a loop until the
        // child's release cuts that path. This can expose a parent end on
        // a different exit, even when no edge cleanup changes. Re-plan
        // edited bodies until no new release consumes an available leaf.
        // Every cycle has a non-increasing edge, so forward-only graphs
        // need no extra walk. A non-topological order can only add a walk.
        let mut rewalk_slots = Vec::new();
        for &slot in &round_local_dirty {
            if module.machines[slot].blocks.iter().any(|block| {
                block
                    .terminator
                    .successor_target_iter()
                    .any(|target| target <= block.id)
            }) {
                rewalk_slots.push(slot);
            }
        }
        if pending_sum_expansions.is_empty() && rewalk_slots.is_empty() {
            break;
        }
        if pending_sum_expansions.len() > 1
            && !pending_sum_expansions.is_sorted_by_key(|&(slot, _)| slot)
        {
            pending_sum_expansions.sort_unstable_by_key(|&(slot, _)| slot);
        }
        rewalk_slots.reserve(pending_sum_expansions.len());
        for (machine_slot, (edge, place, path, structural_type)) in pending_sum_expansions {
            let machine_id = module.machines[machine_slot].id;
            if expanded_sum_cases.is_empty() {
                expanded_sum_cases.resize_with(module.machines.len(), Vec::new);
            }
            let path_vec = path.into_vec();
            let expansion_key = (edge, place, path_vec.clone());
            if expanded_sum_cases[machine_slot].contains(&expansion_key) {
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
                    crate::sum_disposal::expand_missing_case(
                        case_cleanup,
                        &module.types.structural_types,
                        &mut module.machines[machine_slot],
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
            if expanded {
                expanded_sum_cases[machine_slot].push(expansion_key);
                round_summary_dirty.push(machine_slot);
                all_summary_dirty.push(machine_slot);
            } else {
                if unexpandable_sum_slots.is_empty() {
                    unexpandable_sum_slots.resize(module.machines.len(), false);
                }
                unexpandable_sum_slots[machine_slot] = true;
            }
            rewalk_slots.push(machine_slot);
        }
        if !rewalk_slots.is_sorted() {
            rewalk_slots.sort_unstable();
        }
        override_slots = Some(rewalk_slots);
    }

    if !hard_refusals.is_empty() {
        hard_refusals.sort_by_key(|(slot, _)| *slot);
        return Err(hard_refusals.remove(0).1);
    }
    if !unsupported.is_empty() {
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
    if all_local_dirty.len() > 1 {
        all_local_dirty.sort_unstable();
        all_local_dirty.dedup();
    }
    if all_summary_dirty.len() > 1 {
        all_summary_dirty.sort_unstable();
        all_summary_dirty.dedup();
    }
    Ok((carried, all_local_dirty, all_summary_dirty))
}

fn relocate_machine_points(
    machine_tables: &mut terminal_check_tables::MachineTables,
    relocated: &mut [(ProgramPoint, ProgramPoint)],
) {
    if relocated.is_empty() {
        return;
    }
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
        if let Ok(position) = relocated.binary_search_by_key(&contract.point, |(before, _)| *before)
        {
            contract.point = relocated[position].1;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use terminal_semantics::plain_affine::Site;

    #[test]
    fn planning_refusals_use_the_exact_authored_operation_or_edge() {
        let machine = MachineId::new(1).unwrap();
        let source = source_text::SourceId(2);
        let operation_span = source_text::SourceSpan::new(source, source_text::Span::new(10, 13));
        let edge_span = source_text::SourceSpan::new(source, source_text::Span::new(20, 25));
        let mut sources = MachineSources::default();
        let operation = sources
            .operations
            .push(SourceOrigin::Authored(operation_span).into());
        let edge = sources.edges.push(SourceOrigin::Authored(edge_span).into());
        let synthetic = sources
            .operations
            .push(SourceOrigin::Unpositioned(Unpositioned::ReferenceLastUse).into());

        for (site, expected) in [
            (Some(Site::Operation(operation)), Some(operation_span)),
            (Some(Site::Edge(edge)), Some(edge_span)),
            (Some(Site::Operation(synthetic)), None),
            (None, None),
        ] {
            let refusal = planning_refusal(
                machine,
                Error::Unsupported {
                    detail: "last-use reference disposition needs an established active case",
                    site,
                },
                Some(&sources),
            );
            assert_eq!(refusal.source_span, expected);
        }
    }

    #[test]
    fn candidates_refusals_use_edge_operation_and_block_spans_in_order() {
        let machine = MachineId::new(1).unwrap();
        let source = source_text::SourceId(2);
        let edge_span = source_text::SourceSpan::new(source, source_text::Span::new(10, 14));
        let op_span = source_text::SourceSpan::new(source, source_text::Span::new(20, 26));
        let block_span = source_text::SourceSpan::new(source, source_text::Span::new(30, 35));
        let mut machine_sources = MachineSources::default();
        let edge = machine_sources
            .edges
            .push(SourceOrigin::Authored(edge_span).into());
        let synthetic_edge = machine_sources
            .edges
            .push(SourceOrigin::Unpositioned(Unpositioned::ReferenceLastUse).into());
        let operation = machine_sources
            .operations
            .push(SourceOrigin::Authored(op_span).into());
        let block = machine_sources
            .blocks
            .push(SourceOrigin::Authored(block_span).into());
        let all_sources = terminal_check_tables::CheckingRows::from(
            IdTable::from_rows([(machine, machine_sources)]).unwrap(),
        );

        let from_edge = candidates_refusal(
            terminal_semantics::reference_ends::Error {
                kind: terminal_semantics::reference_ends::ErrorKind::CyclicAncestry,
                machine,
                operation: Some(operation),
                edge: Some(edge),
                block: Some(block),
                detail: "cyclic".into(),
            },
            &all_sources,
        );
        assert_eq!(from_edge.source_span, Some(edge_span));
        assert_eq!(
            from_edge.site,
            terminal_check_tables::RefusalSite::Machine(machine, Construct::Edge(edge))
        );

        let from_fallback_op = candidates_refusal(
            terminal_semantics::reference_ends::Error {
                kind: terminal_semantics::reference_ends::ErrorKind::CyclicAncestry,
                machine,
                operation: Some(operation),
                edge: Some(synthetic_edge),
                block: Some(block),
                detail: "cyclic".into(),
            },
            &all_sources,
        );
        assert_eq!(from_fallback_op.source_span, Some(op_span));

        let from_operation = candidates_refusal(
            terminal_semantics::reference_ends::Error {
                kind: terminal_semantics::reference_ends::ErrorKind::CyclicAncestry,
                machine,
                operation: Some(operation),
                edge: None,
                block: Some(block),
                detail: "cyclic".into(),
            },
            &all_sources,
        );
        assert_eq!(from_operation.source_span, Some(op_span));
        assert_eq!(
            from_operation.site,
            terminal_check_tables::RefusalSite::Machine(machine, Construct::Operation(operation))
        );

        let from_block = candidates_refusal(
            terminal_semantics::reference_ends::Error {
                kind: terminal_semantics::reference_ends::ErrorKind::CyclicAncestry,
                machine,
                operation: None,
                edge: None,
                block: Some(block),
                detail: "cyclic".into(),
            },
            &all_sources,
        );
        assert_eq!(from_block.source_span, Some(block_span));
        assert_eq!(
            from_block.site,
            terminal_check_tables::RefusalSite::Machine(machine, Construct::Block(block))
        );
    }

    #[test]
    fn missing_machine_candidates_refuses_as_foreign_identity() {
        let machine_id = MachineId::new(1).unwrap();
        let mut module = TerminalModule::for_entry(machine_id);
        module
            .machines
            .push(super::super::empty_machine(machine_id));
        let walks = ModuleWalks::from_reusable_split(&module, &[], None, &[], &[]);
        let candidates = IdTable::default();
        let sources = terminal_check_tables::CheckingRows::default();
        let error = match plan_machine_reference_ends(
            &walks,
            &module.machines[0],
            candidates.get(machine_id),
            None,
            &sources,
            false,
        ) {
            Ok(_) => panic!("missing machine candidates must be refused"),
            Err(error) => error,
        };
        assert_eq!(error.reason, RefusalReason::ForeignIdentity);
        assert_eq!(
            error.detail.as_ref(),
            "reference disposition lost its machine"
        );
    }

    #[test]
    fn candidates_refusal_separates_ir_defects_from_analysis_limits() {
        let machine = MachineId::new(1).unwrap();
        let sources = terminal_check_tables::CheckingRows::default();
        let defect = candidates_refusal(
            terminal_semantics::reference_ends::Error {
                kind: terminal_semantics::reference_ends::ErrorKind::InvalidIdentity,
                machine,
                block: None,
                operation: None,
                edge: None,
                detail: "reference disposition lost its root type".into(),
            },
            &sources,
        );
        assert_eq!(defect.reason, RefusalReason::ForeignIdentity);

        let limit = candidates_refusal(
            terminal_semantics::reference_ends::Error {
                kind: terminal_semantics::reference_ends::ErrorKind::CyclicAncestry,
                machine,
                block: None,
                operation: None,
                edge: None,
                detail: "analysis limit".into(),
            },
            &sources,
        );
        assert_eq!(limit.reason, RefusalReason::Unsupported);
    }

    #[test]
    fn relocate_machine_points_updates_preceding_obligations_in_place() {
        use semantic_vocabulary::{BlockId, OperationId};
        use terminal_check_tables::MachineTables;
        use terminal_check_tables::obligations::{ObligationKind, ObligationRow};

        let block_1 = BlockId::new(1).unwrap();
        let op1 = OperationId::new(1).unwrap();
        let op2 = OperationId::new(2).unwrap();
        let op3 = OperationId::new(3).unwrap();
        let op4 = OperationId::new(4).unwrap();

        let mut tables = MachineTables::default();
        let ob_moved = tables.obligations.push(ObligationRow {
            kind: ObligationKind::DataDomain {
                operation: op1,
                clause: 0,
            },
            created_at: ProgramPoint::BlockEntry(block_1),
        });
        let ob_after = tables.obligations.push(ObligationRow {
            kind: ObligationKind::DataDomain {
                operation: op2,
                clause: 0,
            },
            created_at: ProgramPoint::AfterOperation(op1),
        });
        let ob_untouched = tables.obligations.push(ObligationRow {
            kind: ObligationKind::DataDomain {
                operation: op3,
                clause: 0,
            },
            created_at: ProgramPoint::AfterOperation(op2),
        });

        // Deliberately unsorted relocation pairs to exercise sort + binary search.
        let mut relocated = vec![
            (
                ProgramPoint::AfterOperation(op1),
                ProgramPoint::AfterOperation(op4),
            ),
            (
                ProgramPoint::BlockEntry(block_1),
                ProgramPoint::AfterOperation(op3),
            ),
        ];
        relocate_machine_points(&mut tables, &mut relocated);
        assert_eq!(
            tables.obligations.get(ob_moved).unwrap().created_at,
            ProgramPoint::AfterOperation(op3)
        );
        assert_eq!(
            tables.obligations.get(ob_after).unwrap().created_at,
            ProgramPoint::AfterOperation(op4)
        );
        assert_eq!(
            tables.obligations.get(ob_untouched).unwrap().created_at,
            ProgramPoint::AfterOperation(op2)
        );
    }
}
