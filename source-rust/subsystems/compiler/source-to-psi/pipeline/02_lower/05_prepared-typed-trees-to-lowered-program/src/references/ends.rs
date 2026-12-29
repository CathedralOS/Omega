// Support for `references`: turns the descriptor lifetime frontier into
// explicit `ReleaseReference` operations and relocates preceding obligations
// and collection contracts past the inserted releases.

use super::{identity, identity_at};
use crate::lower::machine_order::{ModuleWalks, WalkRefusal};
use crate::{SourceOrigin, Unpositioned};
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

/// Plan the reference ends of one machine against the module of `walks`.
fn plan_machine_reference_ends(
    walks: &ModuleWalks<'_>,
    machine: &terminal_psi::TerminalMachine,
    candidates: &IdTable<MachineId, terminal_semantics::reference_ends::Candidates>,
    sources: &terminal_check_tables::CheckingRows<MachineId, MachineSources>,
) -> Checked<Option<Vec<terminal_semantics::plain_affine::ReferenceEnd>>> {
    let owner = machine.id;
    let candidates = candidates
        .get(owner)
        .ok_or_else(|| identity(owner, "reference disposition lost its machine"))?;
    if candidates.is_empty() {
        return Ok(None);
    }
    let plan = walks
        .affine(owner)
        .and_then(|walks| walks.plan_reference_ends(candidates))
        .map_err(|error| planning_refusal(owner, error, sources.get(owner)))?;
    // Installation needs only the ordered ends. Release ownership, cleanup
    // and graph rows here, before other machines finish planning.
    Ok(Some(plan.reference_ends))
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

/// A machine whose reference ends cannot be planned yet is refused on its
/// own: the first such refusal is returned once every machine was tried,
/// and each later one is put in `further`.
pub(crate) fn install(
    module: &mut TerminalModule,
    nominal_calls: &[terminal_psi::generic_calls::NominalCallType],
    tables: &mut CheckTables,
    sources: &mut terminal_check_tables::CheckingRows<MachineId, MachineSources>,
    further: &mut Vec<terminal_check_tables::Refusal>,
    carried: Option<terminal_semantics::ReusableModuleAnalyses>,
    local_only_dirty: &[usize],
    summary_changed_dirty: &[usize],
    scope: ReferenceEndScope<'_>,
    parallel: bool,
) -> Checked<(
    Option<terminal_semantics::ReusableModuleAnalyses>,
    Vec<usize>,
)> {
    let mut unsupported: Vec<terminal_check_tables::Refusal> = Vec::new();
    let sources_ref = &*sources;
    // Reference-end installation only inserts `ReleaseReference` operations at
    // already-dead local descriptor positions; it never alters any callee's
    // call fence, signature, or borrowed-storage descriptor summary. Plan every
    // active machine in one parallel pass against the warm `ModuleWalks` round
    // that just produced `candidates`, then apply in machine order and return
    // the mutated slots as `dirty` for subsequent passes.
    let (planned_machines, carried) = {
        let module = &*module;
        let mut walks = match scope {
            ReferenceEndScope::Affected {
                summary_changed: [],
                ..
            } if summary_changed_dirty.is_empty() => ModuleWalks::from_reusable_cleanup_only(
                module,
                nominal_calls,
                carried,
                local_only_dirty,
            ),
            ReferenceEndScope::All
            | ReferenceEndScope::Only(_)
            | ReferenceEndScope::Affected { .. } => ModuleWalks::from_reusable_split(
                module,
                nominal_calls,
                carried,
                local_only_dirty,
                summary_changed_dirty,
            ),
        };
        let only_machines = match scope {
            ReferenceEndScope::All => None,
            ReferenceEndScope::Only(machines) => Some(machines.to_vec()),
            ReferenceEndScope::Affected {
                local_only,
                summary_changed,
            } => walks.reference_end_affected_machines(local_only, summary_changed),
        };
        let target_slots: Vec<usize> = match &only_machines {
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
        };
        if target_slots.is_empty() {
            return Ok((walks.into_reusable(), Vec::new()));
        }
        let evict_between_waves = module.machines.len() > crate::KEEP_WARM_STORAGE_MACHINES;
        let use_slot_evictor = !evict_between_waves && target_slots.len() > crate::ANALYSIS_WAVE;
        let waves = if !evict_between_waves && !use_slot_evictor {
            vec![target_slots.clone()]
        } else {
            terminal_semantics::borrowed_storage::bottom_up_slot_waves(
                module,
                &target_slots,
                crate::ANALYSIS_WAVE,
            )
        };
        let mut slot_evictor = use_slot_evictor
            .then(|| crate::lower::machine_order::SlotEvictor::new(module, &target_slots));
        let mut planned_all = Vec::new();
        for wave_slots in waves {
            let candidates = if !evict_between_waves && !use_slot_evictor && only_machines.is_none()
            {
                walks
                    .reference_end_candidates_for(None)
                    .map_err(|error| candidates_refusal(error, sources_ref))?
            } else {
                let mut wave_ids: Vec<MachineId> = wave_slots
                    .iter()
                    .map(|&slot| module.machines[slot].id)
                    .collect();
                if wave_ids.len() > 1 && !wave_ids.is_sorted() {
                    wave_ids.sort_unstable();
                }
                match walks.reference_end_candidates_for(Some(&wave_ids)) {
                    Ok(candidates) => candidates,
                    Err(error) => {
                        // Preserve lowest-ID error reporting across waves.
                        let earlier: Vec<MachineId> = target_slots
                            .iter()
                            .map(|&slot| module.machines[slot].id)
                            .filter(|&id| id < error.machine)
                            .collect();
                        if !earlier.is_empty()
                            && let Err(earlier_error) =
                                walks.reference_end_candidates_for(Some(&earlier))
                        {
                            return Err(candidates_refusal(earlier_error, sources_ref));
                        }
                        return Err(candidates_refusal(error, sources_ref));
                    }
                }
            };
            let active: Vec<usize> = wave_slots
                .iter()
                .copied()
                .filter(|&slot| {
                    candidates
                        .get(module.machines[slot].id)
                        .is_none_or(|candidate_list| !candidate_list.is_empty())
                })
                .collect();
            if !active.is_empty() {
                let wave_planned =
                    crate::lower::machine_order::map_ordered(parallel, active, |index| {
                        (
                            index,
                            plan_machine_reference_ends(
                                &walks,
                                &module.machines[index],
                                &candidates,
                                sources_ref,
                            ),
                        )
                    });
                planned_all.extend(wave_planned);
            }
            if evict_between_waves {
                walks.evict_storage_wave();
            } else if let Some(evictor) = slot_evictor.as_mut() {
                let mut reusable = walks.into_reusable();
                if let Some(reusable_inner) = reusable.as_mut() {
                    evictor.finish_wave(&wave_slots, reusable_inner);
                }
                walks = ModuleWalks::from_reusable_split(module, nominal_calls, reusable, &[], &[]);
            }
        }
        if planned_all.len() > 1 && !planned_all.is_sorted_by_key(|(index, _)| *index) {
            planned_all.sort_unstable_by_key(|(index, _)| *index);
        }
        (planned_all, walks.into_reusable())
    };
    // Every inserted operation has the same source origin. Retain only
    // counts until the ordered installation has checked all end positions.
    let mut pending_sources = Vec::new();
    let mut dirty = Vec::new();
    // Planning has released its module borrow. Only operations change during
    // installation, so all release paths can share one declaration index.
    let structural_types = std::cell::OnceCell::new();
    let mut relocated = Vec::new();
    for (index, planned) in planned_machines {
        let machine = &mut module.machines[index];
        let owner = machine.id;
        let ends = match planned {
            Ok(Some(ends)) => ends,
            Ok(None) => continue,
            Err(refused) if refused.reason == RefusalReason::Unsupported => {
                unsupported.push(refused);
                continue;
            }
            Err(refused) => return Err(refused),
        };
        let source = sources_ref.get(owner).ok_or_else(|| {
            identity(
                owner,
                "reference disposition lost its source correspondence",
            )
        })?;
        let machine_tables = tables
            .machines
            .get_mut(owner)
            .ok_or_else(|| identity(owner, "reference disposition lost its storage tables"))?;
        if ends.is_empty() {
            continue;
        }
        let expected_new = ends.len();
        let mut ends = ends.into_iter();
        relocated.clear();
        for block in &mut machine.blocks {
            // `ends` is ordered by block; skip blocks with no pending reference ends
            // without taking or reallocating `block.operations`.
            let added = ends
                .as_slice()
                .iter()
                .take_while(|end| end.at.0 == block.id)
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
                while ends.as_slice().first().is_some_and(|end| end.at == at) {
                    let end = ends.next().expect("peeked reference end");
                    let argument = end.source;
                    let id = semantic_vocabulary::OperationId::new(
                        u64::try_from(source.operations.len() + (expected_new - ends.len()))
                            .expect("operation identity fits u64"),
                    )
                    .expect("nonzero operation identity");
                    let path = terminal_semantics::canonical_inline_region(
                        structural_types.get_or_init(|| {
                            terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
                                &module.types.structural_types,
                            )
                        }),
                        end.structural_type,
                        &argument.path,
                    )
                    .ok_or_else(|| {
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
                    let mut place = *machine_tables.roots.get(argument.place).ok_or_else(|| {
                        identity_at(
                            owner,
                            Construct::Operation(id),
                            "reference end lost its exact root",
                        )
                    })?;
                    for segment in path {
                        let segment = match segment {
                            CanonicalStructuralPathSegment::Field(field) => Segment::Field(field),
                            CanonicalStructuralPathSegment::FixedIndex(index) => {
                                Segment::FixedIndex(index)
                            }
                            CanonicalStructuralPathSegment::Case(case) => Segment::Case(case),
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
        dirty.push(index);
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
    if !unsupported.is_empty() {
        let first = unsupported.remove(0);
        further.append(&mut unsupported);
        return Err(first);
    }
    Ok((carried, dirty))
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
        let error =
            match plan_machine_reference_ends(&walks, &module.machines[0], &candidates, &sources) {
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
