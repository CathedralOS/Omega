// Expands edges that dispose an unmatched sum or mixed value into explicit
// `Terminator::StructuralCase` dispatches so each arm establishes its active
// case before component cleanup runs (`ownership.md`: "only the active sum payload").

use crate::elaboration::plan_ledger::PlanLedger;
use crate::lower::machine_order::ModuleWalks;
use arena::IdTable;
use semantic_vocabulary::{BlockId, EdgeId, MachineId, PlaceId, StructuralTypeId};
use terminal_check_tables::edges::{Destination, EdgeRow};
use terminal_check_tables::program::MachineSources;
use terminal_check_tables::{CheckTables, Checked, MachineTables};
use terminal_psi::{
    Block, StructuralCaseSuccessorEdge, StructuralPathSegment, StructuralTypeDeclaration,
    StructuralTypeShape, TerminalMachine, TerminalModule, TerminalRankedScc, Terminator,
};
use terminal_semantics::ReusableModuleAnalyses;
use terminal_semantics::plain_affine::{Error, Plan, Site};

/// Lookup and transitive cleanup flags for the frozen structural catalogue.
/// Source order usually gives direct slots. Sparse identities use a sorted
/// permutation of the same rows, so the dependency walk and dispatch agree.
pub(crate) struct CaseCleanup {
    sparse: Box<[(StructuralTypeId, u32)]>,
    required: Box<[bool]>,
}

impl CaseCleanup {
    fn slot(&self, identity: StructuralTypeId) -> Option<usize> {
        if self.sparse.is_empty() {
            let slot = usize::try_from(identity.get() - 1).ok()?;
            return (slot < self.required.len()).then_some(slot);
        }
        let index = self
            .sparse
            .binary_search_by_key(&identity, |&(key, _)| key)
            .ok()?;
        Some(self.sparse[index].1 as usize)
    }

    pub(crate) fn new(types: &[StructuralTypeDeclaration]) -> Checked<Self> {
        let invalid = |detail| {
            terminal_check_tables::Refusal::at(
                terminal_check_tables::RefusalReason::ForeignIdentity,
                terminal_check_tables::RefusalSite::Program,
                detail,
            )
        };
        let count = u32::try_from(types.len())
            .map_err(|_| invalid("case cleanup has too many structural declarations"))?;
        let mut sparse = Vec::new();
        if types
            .iter()
            .enumerate()
            .any(|(slot, declaration)| declaration.id.get() != slot as u64 + 1)
        {
            sparse.extend(
                (0..count)
                    .zip(types)
                    .map(|(slot, declaration)| (declaration.id, slot)),
            );
            sparse.sort_unstable();
            if sparse.windows(2).any(|pair| pair[0].0 == pair[1].0) {
                return Err(invalid(
                    "case cleanup requires unique structural type identities",
                ));
            }
        }
        let mut index = Self {
            sparse: sparse.into_boxed_slice(),
            required: types
                .iter()
                .map(|declaration| {
                    matches!(
                        declaration.shape,
                        StructuralTypeShape::Sum { .. }
                            | StructuralTypeShape::Mixed { .. }
                            | StructuralTypeShape::TargetSum { .. }
                    ) && declaration.nominal_cleanup.is_none()
                        && (!declaration.no_code_affine_cleanup || !declaration.descriptor_cleanup)
                })
                .collect(),
        };
        if !index.required.iter().any(|&flag| flag) {
            return Ok(index);
        }
        let mut reverse_edges = Vec::new();
        for (parent, declaration) in (0..count).zip(types) {
            if index.required[parent as usize] {
                continue;
            }
            let mut include = |child| -> Checked<()> {
                let slot = index
                    .slot(child)
                    .ok_or_else(|| invalid("case cleanup names an absent structural field type"))?;
                reverse_edges.push((slot as u32, parent));
                Ok(())
            };
            for (_, field) in declaration.shape.fields_with_case() {
                if !field.relevance.is_erased()
                    && let terminal_psi::StructuralFieldType::Structural(child) = field.field_type
                {
                    include(child)?;
                }
            }
            if let StructuralTypeShape::FixedArray { element, .. } = declaration.shape {
                include(element)?;
            }
        }
        terminal_semantics::dependents::mark_dependents(&reverse_edges, &mut index.required)
            .map_err(|_| invalid("invalid structural dependencies for case cleanup"))?;
        Ok(index)
    }

    fn machine_may_need_cleanup(&self, machine: &TerminalMachine) -> bool {
        machine.structural_places.iter().any(|place| {
            // Only skip a walk when the declared type rules out case cleanup.
            // Unknown places still need the source-located ownership diagnostic.
            machine
                .structural_place_type(place.id)
                .and_then(|identity| self.slot(identity))
                .is_none_or(|slot| self.required[slot])
        })
    }
}

/// Mutable module/tables/sources view shared across post-lowering storage walks.
pub(crate) struct StorageModuleMut<'a> {
    pub parallel: bool,
    pub case_cleanup: &'a CaseCleanup,
    pub module: &'a mut TerminalModule,
    pub nominal_calls: &'a [terminal_psi::generic_calls::NominalCallType],
    pub tables: &'a mut CheckTables,
    pub sources: &'a mut IdTable<MachineId, MachineSources>,
}

/// Expand every edge whose affine disposal needs an active sum case.
/// When `only_machines` is `Some`, only machines whose slot index is listed are
/// inspected (used for the post-displacement pass when only a known subset of
/// machines changed).
///
/// A machine whose walk succeeds has no edge to expand, so `ledger` keeps that
/// plan for the later storage passes and lets this pass skip machines that
/// already hold one. `with_claims` names the slots whose plan must also carry
/// claim rows; an empty slice asks for none.
pub(crate) fn expand_unmatched_sums(
    state: &mut StorageModuleMut<'_>,
    mut carried: Option<ReusableModuleAnalyses>,
    mut dirty: Vec<usize>,
    only_machines: Option<&[usize]>,
    ledger: &mut PlanLedger,
    with_claims: &[bool],
) -> Checked<(Option<ReusableModuleAnalyses>, Vec<usize>)> {
    let StorageModuleMut {
        parallel,
        case_cleanup,
        module,
        nominal_calls,
        tables,
        sources,
    } = state;
    if only_machines.is_some_and(<[usize]>::is_empty) {
        return Ok((carried, dirty));
    }
    if !case_cleanup.required.iter().any(|&flag| flag) {
        return Ok((carried, dirty));
    }
    let machine_count = module.machines.len();
    let eligible = |slot: usize| {
        !ledger.holds(slot) && case_cleanup.machine_may_need_cleanup(&module.machines[slot])
    };
    let mut pending: Vec<usize> = match only_machines {
        Some(allowed) => {
            let mut slots = allowed.to_vec();
            slots.sort_unstable();
            slots.dedup();
            if slots.last().is_some_and(|slot| *slot >= machine_count) {
                return Err(terminal_check_tables::Refusal::at(
                    terminal_check_tables::RefusalReason::ForeignIdentity,
                    terminal_check_tables::RefusalSite::Program,
                    "sum disposal names an absent machine slot",
                ));
            }
            slots.retain(|&slot| eligible(slot));
            slots
        }
        None => (0..machine_count).filter(|&slot| eligible(slot)).collect(),
    };
    let mut expanded_cases = Vec::new();
    // A round walks every pending machine against one shared bundle, then
    // expands the edge each refused walk named. Only the expanded machines are
    // walked again. An expansion adds a case dispatch inside its own machine
    // and changes no caller-visible summary, so machines of one round do not
    // depend on each other's expansions.
    const SUM_DISPOSAL_WAVE: usize = 512;
    while !pending.is_empty() {
        let mut missing = Vec::new();
        let waves = terminal_semantics::borrowed_storage::bottom_up_slot_waves(
            module,
            &pending,
            SUM_DISPOSAL_WAVE,
        );
        for wave_slots in waves {
            let (wave_missing, next_carried) = {
                let module = &*module;
                let walks =
                    ModuleWalks::from_reusable(module, nominal_calls, carried.take(), &dirty);
                let plans =
                    crate::lower::machine_order::map_ordered(*parallel, &wave_slots, |&slot| {
                        let wants_claims = with_claims.get(slot).copied().unwrap_or(false);
                        disposal_plan(&walks, module.machines[slot].id, wants_claims)
                    });
                let mut wave_missing = Vec::new();
                for (&slot, plan) in wave_slots.iter().zip(plans) {
                    match plan {
                        DisposalPlan::Complete(plan) => ledger.deposit(slot, plan),
                        DisposalPlan::MissingCase(case) => wave_missing.push((slot, case)),
                        // Roster planning reports these failures with source locations.
                        DisposalPlan::Refused => continue,
                    }
                }
                (wave_missing, walks.into_reusable())
            };
            carried = next_carried;
            dirty.clear();
            missing.extend(wave_missing);
        }
        if missing.len() > 1 && !missing.is_sorted_by_key(|(slot, _)| *slot) {
            missing.sort_unstable_by_key(|(slot, _)| *slot);
        }
        for (slot, (edge, place, path, structural_type)) in missing {
            let machine_id = module.machines[slot].id;
            // An expansion preserves its original edge. Asking for that same
            // place and path again means the dispatch failed to establish its case.
            if expanded_cases.is_empty() {
                expanded_cases.resize_with(machine_count, Vec::new);
            }
            let key = (edge, place, path.clone());
            if expanded_cases[slot].contains(&key) {
                return Err(crate::publication::identity(
                    machine_id,
                    "sum disposal did not establish the dispatched case",
                ));
            }
            let type_slot = case_cleanup.slot(structural_type).ok_or_else(|| {
                crate::publication::identity(
                    machine_id,
                    "sum disposal names an absent structural type",
                )
            })?;
            let expanded = match (
                tables.machines.get_mut(machine_id),
                sources.get_mut(machine_id),
            ) {
                (Some(machine_tables), Some(machine_sources)) => expand_edge(
                    &module.types.structural_types[type_slot],
                    &mut module.machines[slot],
                    machine_tables,
                    machine_sources,
                    edge,
                    place,
                    path,
                ),
                (None, _) | (_, None) => {
                    return Err(crate::publication::identity(
                        machine_id,
                        "sum disposal needs machine tables and sources",
                    ));
                }
            };
            // Only a changed edge invalidates its machine. Unhandled edges keep
            // their missing-case error for the source-located roster walk.
            if expanded {
                expanded_cases[slot].push(key);
                dirty.push(slot);
            }
        }
        ledger.withdraw(module, &dirty);
        pending.clone_from(&dirty);
    }
    Ok((carried, dirty))
}

/// An edge whose disposal needs an active sum case, with the place, path
/// and sum type it disposes.
type MissingCase = (
    EdgeId,
    PlaceId,
    Vec<StructuralPathSegment>,
    StructuralTypeId,
);

/// What the ownership walk of one machine says about its sum disposals.
enum DisposalPlan {
    Complete(Box<Plan>), // The walk succeeded, so no edge needs an active case.
    MissingCase(MissingCase),
    Refused, // Refused for another reason, which storage planning reports later.
}

fn disposal_plan(walks: &ModuleWalks<'_>, machine: MachineId, with_claims: bool) -> DisposalPlan {
    let plan = walks.affine(machine).and_then(|walks| {
        if with_claims {
            walks.plan_with_claims()
        } else {
            walks.plan()
        }
    });
    match plan {
        Ok(plan) => DisposalPlan::Complete(Box::new(plan)),
        Err(Error::MissingActiveCase {
            place,
            path,
            structural_type,
            site: Some(Site::Edge(edge)),
        }) => DisposalPlan::MissingCase((edge, place, path, structural_type)),
        Err(
            Error::MissingActiveCase {
                site: None | Some(Site::Operation(_)),
                ..
            }
            | Error::Unavailable(_)
            | Error::LinearReplacement(_)
            | Error::Unconsumed { .. }
            | Error::Malformed { .. }
            | Error::Unsupported { .. }
            | Error::Violation { .. },
        ) => DisposalPlan::Refused,
    }
}

fn expand_edge(
    declaration: &StructuralTypeDeclaration,
    machine: &mut TerminalMachine,
    tables: &mut MachineTables,
    sources: &mut MachineSources,
    edge: EdgeId,
    place: PlaceId,
    path: Vec<StructuralPathSegment>,
) -> bool {
    let cases = declaration.shape.cases();
    if cases.is_empty() {
        return false;
    }
    let Some(block_index) = machine.blocks.iter().position(|block| {
        block
            .terminator
            .cleanup_rosters()
            .into_iter()
            .any(|(candidate, _)| candidate == edge)
    }) else {
        return false;
    };
    let block_id = machine.blocks[block_index].id;
    let Some(origin) = sources
        .edges
        .get(edge)
        .copied()
        .or_else(|| sources.blocks.get(block_id).copied())
    else {
        return false;
    };

    let mint_block = |machine: &mut TerminalMachine,
                      sources: &mut MachineSources,
                      terminator: Terminator|
     -> Option<BlockId> {
        let next = u64::try_from(machine.blocks.len() + 1).ok()?;
        let id = BlockId::new(next)?;
        let pushed = sources.blocks.push(origin);
        debug_assert_eq!(pushed, id);
        machine.blocks.push(Block {
            assembly_exit: None,
            id,
            parameters: Default::default(),
            erased_scalar_formals: Vec::new(),
            erased_proof_formals: Vec::new(),
            structural_parameters: Default::default(),
            operations: Default::default(),
            terminator,
        });
        Some(id)
    };
    let mint_edge = |tables: &mut MachineTables,
                     sources: &mut MachineSources,
                     source: BlockId,
                     destination: Destination|
     -> EdgeId {
        let id = tables.edges.push(EdgeRow {
            source,
            destination,
            dispositions: Vec::new(),
        });
        let pushed = sources.edges.push(origin);
        debug_assert_eq!(pushed, id);
        id
    };

    match &machine.blocks[block_index].terminator {
        Terminator::ReturnUnit {
            edge: terminator_edge,
            ..
        }
        | Terminator::Return {
            edge: terminator_edge,
            ..
        }
        | Terminator::ReturnStructural {
            edge: terminator_edge,
            ..
        }
        | Terminator::Jump {
            edge: terminator_edge,
            ..
        } if *terminator_edge == edge => {
            let original = std::mem::replace(
                &mut machine.blocks[block_index].terminator,
                Terminator::ReturnUnit {
                    edge,
                    cleanup_actions: Vec::new(),
                },
            );
            let Some(cont_block) = mint_block(machine, sources, original) else {
                return false;
            };
            if let Some(row) = tables.edges.get_mut(edge) {
                row.source = cont_block;
            }
            update_ranked_scc(machine, edge, cont_block, &[cont_block]);
            let case_edges = cases
                .iter()
                .map(|case| StructuralCaseSuccessorEdge {
                    edge: mint_edge(tables, sources, block_id, Destination::Block(cont_block)),
                    target: cont_block,
                    case: case.id,
                    payload_fields: Vec::new(),
                    structural_arguments: Vec::new(),
                    cleanup_actions: Vec::new(),
                })
                .collect();
            machine.blocks[block_index].terminator = Terminator::StructuralCase {
                source: place,
                path,
                cases: case_edges,
            };
            true
        }
        Terminator::Conditional {
            when_true,
            when_false,
            ..
        } if when_true.edge == edge || when_false.edge == edge => {
            let is_true = when_true.edge == edge;
            let (orig_target, orig_args, orig_erased, orig_proof, orig_structural, orig_cleanup) = {
                let Terminator::Conditional {
                    when_true,
                    when_false,
                    ..
                } = &mut machine.blocks[block_index].terminator
                else {
                    unreachable!()
                };
                let branch = if is_true { when_true } else { when_false };
                (
                    branch.target,
                    std::mem::take(&mut branch.arguments),
                    std::mem::take(&mut branch.erased_arguments),
                    std::mem::take(&mut branch.erased_proof_arguments),
                    std::mem::take(&mut branch.structural_arguments),
                    std::mem::take(&mut branch.cleanup_actions),
                )
            };
            let Some(cont_block) = mint_block(
                machine,
                sources,
                Terminator::Jump {
                    edge,
                    target: orig_target,
                    arguments: orig_args,
                    erased_arguments: orig_erased,
                    erased_proof_arguments: orig_proof,
                    structural_arguments: orig_structural,
                    cleanup_actions: orig_cleanup,
                },
            ) else {
                return false;
            };
            if let Some(row) = tables.edges.get_mut(edge) {
                row.source = cont_block;
            }
            let Some(dispatch_block) = mint_block(
                machine,
                sources,
                Terminator::ReturnUnit {
                    edge,
                    cleanup_actions: Vec::new(),
                },
            ) else {
                return false;
            };
            let case_edges = cases
                .iter()
                .map(|case| StructuralCaseSuccessorEdge {
                    edge: mint_edge(
                        tables,
                        sources,
                        dispatch_block,
                        Destination::Block(cont_block),
                    ),
                    target: cont_block,
                    case: case.id,
                    payload_fields: Vec::new(),
                    structural_arguments: Vec::new(),
                    cleanup_actions: Vec::new(),
                })
                .collect();
            machine.blocks[(dispatch_block.get() - 1) as usize].terminator =
                Terminator::StructuralCase {
                    source: place,
                    path,
                    cases: case_edges,
                };
            let to_dispatch = mint_edge(
                tables,
                sources,
                block_id,
                Destination::Block(dispatch_block),
            );
            let Terminator::Conditional {
                when_true,
                when_false,
                ..
            } = &mut machine.blocks[block_index].terminator
            else {
                unreachable!()
            };
            let branch = if is_true { when_true } else { when_false };
            branch.edge = to_dispatch;
            branch.target = dispatch_block;
            update_ranked_scc(machine, edge, cont_block, &[dispatch_block, cont_block]);
            true
        }
        Terminator::StructuralCase {
            cases: existing_cases,
            ..
        } => {
            let Some(arm_index) = existing_cases.iter().position(|arm| arm.edge == edge) else {
                return false;
            };
            if !existing_cases[arm_index].payload_fields.is_empty()
                || !existing_cases[arm_index].structural_arguments.is_empty()
            {
                return false;
            }
            let orig_target = existing_cases[arm_index].target;
            let Some(dispatch_block) = mint_block(
                machine,
                sources,
                Terminator::ReturnUnit {
                    edge,
                    cleanup_actions: Vec::new(),
                },
            ) else {
                return false;
            };
            let case_edges = cases
                .iter()
                .map(|case| StructuralCaseSuccessorEdge {
                    edge: mint_edge(
                        tables,
                        sources,
                        dispatch_block,
                        Destination::Block(orig_target),
                    ),
                    target: orig_target,
                    case: case.id,
                    payload_fields: Vec::new(),
                    structural_arguments: Vec::new(),
                    cleanup_actions: Vec::new(),
                })
                .collect();
            machine.blocks[(dispatch_block.get() - 1) as usize].terminator =
                Terminator::StructuralCase {
                    source: place,
                    path,
                    cases: case_edges,
                };
            let Terminator::StructuralCase {
                cases: existing_cases,
                ..
            } = &mut machine.blocks[block_index].terminator
            else {
                unreachable!()
            };
            existing_cases[arm_index].target = dispatch_block;
            if let Some(row) = tables.edges.get_mut(edge) {
                row.destination = Destination::Block(dispatch_block);
            }
            update_ranked_scc(machine, edge, block_id, &[dispatch_block]);
            true
        }
        Terminator::EliminateEmpty { .. }
        | Terminator::InvokeNoNormal { .. }
        | Terminator::ExternalCompletion { .. }
        | Terminator::Jump { .. }
        | Terminator::Conditional { .. }
        | Terminator::Return { .. }
        | Terminator::ReturnUnit { .. }
        | Terminator::ReturnStructural { .. }
        | Terminator::Crash { .. }
        | Terminator::PrivilegeExit { .. } => false,
    }
}

fn update_ranked_scc(
    machine: &mut TerminalMachine,
    edge: EdgeId,
    new_source: BlockId,
    _added_blocks: &[BlockId],
) {
    match &mut machine.ranked_scc {
        Some(TerminalRankedScc::Natural(cycles)) => {
            for cycle in cycles {
                for cycle_edge in &mut cycle.edges {
                    if cycle_edge.edge == edge {
                        cycle_edge.source = new_source;
                    }
                }
            }
        }
        Some(TerminalRankedScc::SynchronizationRetry(cycles)) => {
            for cycle in cycles {
                for cycle_edge in &mut cycle.edges {
                    if cycle_edge.edge == edge {
                        cycle_edge.source = new_source;
                    }
                }
            }
        }
        None => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use arena::NumericId;
    use semantic_vocabulary::{StructuralCaseId, StructuralFieldId, StructuralPlaceKind};
    use terminal_psi::{
        MachineContract, StructuralCaseDeclaration, StructuralFieldDeclaration,
        StructuralFieldType, StructuralMultiplicity, StructuralPlaceDeclaration,
        StructuralRecordStorage,
    };

    fn id<T: NumericId>(raw: u64) -> T {
        T::new(raw).unwrap()
    }

    fn structural_type(
        raw_id: u64,
        multiplicity: StructuralMultiplicity,
        no_code_affine_cleanup: bool,
        descriptor_cleanup: bool,
        shape: StructuralTypeShape,
    ) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: terminal_psi::TerminalIdentityIndex::default(),
            quotient_carrier: None,
            id: id(raw_id),
            identity: terminal_psi::TerminalIdentityIndex::default(),
            owns_linear_claim: false,
            multiplicity,
            no_code_affine_cleanup,
            descriptor_cleanup,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape,
            scalar_restriction: None,
            requires: Vec::new(),
        }
    }

    #[test]
    fn type_contains_case_cleanup_propagates_through_inline_records_and_skips_plain_types() {
        let plain_record = structural_type(
            1,
            StructuralMultiplicity::Unrestricted,
            true,
            true,
            StructuralTypeShape::Record {
                fields: Vec::new(),
                storage: StructuralRecordStorage::Packed,
            },
        );
        let cleanup_sum = structural_type(
            2,
            StructuralMultiplicity::Affine,
            false,
            false,
            StructuralTypeShape::Sum {
                cases: vec![StructuralCaseDeclaration {
                    declaration_identity: terminal_psi::TerminalIdentityIndex::default(),
                    id: id::<StructuralCaseId>(1),
                    identity: terminal_psi::TerminalIdentityIndex::default(),
                    fields: Vec::new(),
                }],
            },
        );
        let wrapper_record = structural_type(
            3,
            StructuralMultiplicity::Affine,
            false,
            false,
            StructuralTypeShape::Record {
                fields: vec![StructuralFieldDeclaration {
                    declaration_identity: terminal_psi::TerminalIdentityIndex::default(),
                    inline_carrier: None,
                    id: id::<StructuralFieldId>(1),
                    identity: terminal_psi::TerminalIdentityIndex::default(),
                    field_type: StructuralFieldType::Structural(id(2)),
                    relevance: language_core::BindingRelevance::Relevant,
                    storage: None,
                }],
                storage: StructuralRecordStorage::Packed,
            },
        );
        let flags = CaseCleanup::new(&[plain_record, cleanup_sum, wrapper_record])
            .expect("dense structural types");
        assert_eq!(&*flags.required, &[false, true, true]);

        let mut plain_machine = TerminalMachine {
            call_formations: Default::default(),
            assembly_target_requirement: Default::default(),
            id: id(1),
            attachment: None,
            ranked_scc: None,
            structural_places: vec![StructuralPlaceDeclaration {
                id: id(1),
                kind: StructuralPlaceKind::OperationResult {
                    producer: id(1),
                    structural_type: id(1),
                },
            }]
            .into(),
            block_entry_claims: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry: id(1),
            blocks: Default::default(),
            contract: MachineContract::empty(id(1)),
        };
        assert!(!flags.machine_may_need_cleanup(&plain_machine));

        plain_machine
            .structural_places
            .push(StructuralPlaceDeclaration {
                id: id(2),
                kind: StructuralPlaceKind::OperationResult {
                    producer: id(2),
                    structural_type: id(3),
                },
            });
        assert!(flags.machine_may_need_cleanup(&plain_machine));
    }

    #[test]
    fn type_contains_case_cleanup_flags_target_sum_and_wrappers() {
        let plain_target_sum = structural_type(
            1,
            StructuralMultiplicity::Unrestricted,
            true,
            true,
            StructuralTypeShape::TargetSum {
                storage: terminal_psi::StructuralSumStorage::Target(
                    terminal_psi::LayoutApplicationId(1),
                ),
                fields: Vec::new(),
                cases: vec![StructuralCaseDeclaration {
                    declaration_identity: terminal_psi::TerminalIdentityIndex::default(),
                    id: id::<StructuralCaseId>(1),
                    identity: terminal_psi::TerminalIdentityIndex::default(),
                    fields: Vec::new(),
                }],
            },
        );
        let cleanup_target_sum = structural_type(
            2,
            StructuralMultiplicity::Affine,
            false,
            false,
            StructuralTypeShape::TargetSum {
                storage: terminal_psi::StructuralSumStorage::Target(
                    terminal_psi::LayoutApplicationId(1),
                ),
                fields: Vec::new(),
                cases: vec![StructuralCaseDeclaration {
                    declaration_identity: terminal_psi::TerminalIdentityIndex::default(),
                    id: id::<StructuralCaseId>(1),
                    identity: terminal_psi::TerminalIdentityIndex::default(),
                    fields: Vec::new(),
                }],
            },
        );
        let wrapper_record = structural_type(
            3,
            StructuralMultiplicity::Affine,
            false,
            false,
            StructuralTypeShape::Record {
                fields: vec![StructuralFieldDeclaration {
                    declaration_identity: terminal_psi::TerminalIdentityIndex::default(),
                    inline_carrier: None,
                    id: id::<StructuralFieldId>(1),
                    identity: terminal_psi::TerminalIdentityIndex::default(),
                    field_type: StructuralFieldType::Structural(id(2)),
                    relevance: language_core::BindingRelevance::Relevant,
                    storage: None,
                }],
                storage: StructuralRecordStorage::Packed,
            },
        );
        let flags = CaseCleanup::new(&[plain_target_sum, cleanup_target_sum, wrapper_record])
            .expect("dense structural types");
        assert_eq!(&*flags.required, &[false, true, true]);
    }

    #[test]
    fn case_cleanup_refuses_duplicate_type_even_at_its_dense_slot() {
        let duplicate = || {
            structural_type(
                1,
                StructuralMultiplicity::Affine,
                false,
                false,
                StructuralTypeShape::Opaque,
            )
        };
        let result = CaseCleanup::new(&[duplicate(), duplicate()]);
        assert!(matches!(
            result,
            Err(terminal_check_tables::Refusal {
                reason: terminal_check_tables::RefusalReason::ForeignIdentity,
                ..
            })
        ));
    }

    #[test]
    fn expand_edge_handles_target_sum_and_sparse_type_tables() {
        let target_sum_id = id::<StructuralTypeId>(10);
        let target_sum = structural_type(
            10,
            StructuralMultiplicity::Affine,
            false,
            false,
            StructuralTypeShape::TargetSum {
                storage: terminal_psi::StructuralSumStorage::Target(
                    terminal_psi::LayoutApplicationId(1),
                ),
                fields: Vec::new(),
                cases: vec![
                    StructuralCaseDeclaration {
                        declaration_identity: terminal_psi::TerminalIdentityIndex::default(),
                        id: id::<StructuralCaseId>(1),
                        identity: terminal_psi::TerminalIdentityIndex::default(),
                        fields: Vec::new(),
                    },
                    StructuralCaseDeclaration {
                        declaration_identity: terminal_psi::TerminalIdentityIndex::default(),
                        id: id::<StructuralCaseId>(2),
                        identity: terminal_psi::TerminalIdentityIndex::default(),
                        fields: Vec::new(),
                    },
                ],
            },
        );
        let sparse_types = [target_sum];

        let make_fixture = || {
            let block_id = id::<BlockId>(1);
            let mut tables = MachineTables::default();
            let edge_id = tables.edges.push(EdgeRow {
                source: block_id,
                destination: Destination::Return,
                dispositions: Vec::new(),
            });
            let origin = terminal_check_tables::program::SourceOrigin::Unpositioned(
                terminal_check_tables::program::Unpositioned::MachineEntry,
            );
            let mut sources = MachineSources::default();
            sources.blocks.push(origin);
            sources.edges.push(origin);
            let machine = TerminalMachine {
                call_formations: Default::default(),
                assembly_target_requirement: Default::default(),
                id: id(1),
                attachment: None,
                ranked_scc: None,
                structural_places: Default::default(),
                block_entry_claims: Default::default(),
                loan_completions: Default::default(),
                content_identity_reshuffles: Default::default(),
                content_partition_compositions: Default::default(),
                entry: block_id,
                blocks: vec![Block {
                    assembly_exit: None,
                    id: block_id,
                    parameters: Default::default(),
                    erased_scalar_formals: Vec::new(),
                    erased_proof_formals: Vec::new(),
                    structural_parameters: Default::default(),
                    operations: Default::default(),
                    terminator: Terminator::ReturnUnit {
                        edge: edge_id,
                        cleanup_actions: Vec::new(),
                    },
                }]
                .into(),
                contract: MachineContract::empty(id(1)),
            };
            (machine, tables, sources, edge_id)
        };

        let cleanup = CaseCleanup::new(&sparse_types).expect("unique sparse type");
        assert_eq!(cleanup.slot(id(1)), None);
        let slot = cleanup.slot(target_sum_id).expect("registered target sum");
        assert!(cleanup.required[slot]);

        let (mut machine, mut tables, mut sources, edge) = make_fixture();
        assert!(expand_edge(
            &sparse_types[slot],
            &mut machine,
            &mut tables,
            &mut sources,
            edge,
            id(1),
            Vec::new(),
        ));
        match &machine.blocks[0].terminator {
            Terminator::StructuralCase { cases, .. } => assert_eq!(cases.len(), 2),
            other => panic!("expected StructuralCase, got {other:?}"),
        }
    }
}
