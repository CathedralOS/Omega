// Expands edges that dispose an unmatched sum or mixed value into explicit
// `Terminator::StructuralCase` dispatches so each arm establishes its active
// case before component cleanup runs (`ownership.md`: "only the active sum payload").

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
use terminal_semantics::plain_affine::{Error, Site};

// @Robustness: cap per-machine expansions so a malformed cyclic graph cannot spin.
const MAX_EXPANSIONS_PER_MACHINE: usize = 64;

/// Compute, for each densely-indexed structural type, whether it is (or
/// transitively contains inline) a `Sum` or `Mixed` type without nominal
/// cleanup that requires component cleanup. Returns `None` when structural
/// types are not densely indexed so callers fall back conservatively.
fn type_contains_case_cleanup(types: &[StructuralTypeDeclaration]) -> Option<Vec<bool>> {
    if types
        .iter()
        .enumerate()
        .any(|(slot, decl)| decl.id.get() as usize != slot + 1)
    {
        return None;
    }
    let mut contains: Vec<bool> = types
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
        .collect();
    if !contains.iter().any(|&flag| flag) {
        return Some(contains);
    }
    let type_count = types.len();
    let mut reverse_edges: Vec<(usize, usize)> = Vec::new();
    for (parent_slot, declaration) in types.iter().enumerate() {
        if contains[parent_slot] {
            continue;
        }
        let mut hit_missing_child = false;
        let edge_start = reverse_edges.len();
        for (_, field) in declaration.shape.fields_with_case() {
            if !field.relevance.is_erased()
                && let terminal_psi::StructuralFieldType::Structural(child) = field.field_type
            {
                let child_slot = (child.get() as usize).wrapping_sub(1);
                if child_slot < type_count {
                    reverse_edges.push((child_slot, parent_slot));
                } else {
                    hit_missing_child = true;
                    break;
                }
            }
        }
        if !hit_missing_child
            && let StructuralTypeShape::FixedArray { element, .. } = declaration.shape
        {
            let child_slot = (element.get() as usize).wrapping_sub(1);
            if child_slot < type_count {
                reverse_edges.push((child_slot, parent_slot));
            } else {
                hit_missing_child = true;
            }
        }
        if hit_missing_child {
            reverse_edges.truncate(edge_start);
            contains[parent_slot] = true;
        }
    }
    propagate_reverse_type_flags_bfs(type_count, &reverse_edges, &mut contains);
    Some(contains)
}

fn propagate_reverse_type_flags_bfs(
    type_count: usize,
    child_to_parent_edges: &[(usize, usize)],
    flags: &mut [bool],
) {
    if type_count == 0 || child_to_parent_edges.is_empty() {
        return;
    }
    let mut parent_counts = vec![0usize; type_count];
    for &(child_slot, _) in child_to_parent_edges {
        parent_counts[child_slot] += 1;
    }
    let mut parent_offsets = Vec::with_capacity(type_count + 1);
    let mut running_offset = 0usize;
    for &count in &parent_counts {
        parent_offsets.push(running_offset);
        running_offset += count;
    }
    parent_offsets.push(running_offset);
    let mut parent_targets = vec![0usize; running_offset];
    let mut write_cursors = parent_offsets[..type_count].to_vec();
    for &(child_slot, parent_slot) in child_to_parent_edges {
        let cursor = write_cursors[child_slot];
        parent_targets[cursor] = parent_slot;
        write_cursors[child_slot] = cursor + 1;
    }

    let mut worklist: Vec<usize> = flags
        .iter()
        .enumerate()
        .filter_map(|(slot, &flagged)| flagged.then_some(slot))
        .collect();
    let mut head_index = 0usize;
    while head_index < worklist.len() {
        let child_slot = worklist[head_index];
        head_index += 1;
        for &parent_slot in
            &parent_targets[parent_offsets[child_slot]..parent_offsets[child_slot + 1]]
        {
            if !flags[parent_slot] {
                flags[parent_slot] = true;
                worklist.push(parent_slot);
            }
        }
    }
}

fn machine_may_need_case_cleanup(machine: &TerminalMachine, type_has: Option<&[bool]>) -> bool {
    if machine.structural_places.is_empty() {
        return false;
    }
    let Some(type_has) = type_has else {
        return true;
    };
    machine.structural_places.iter().any(|place| {
        let Some(ty) = machine.structural_place_type(place.id) else {
            return true;
        };
        type_has
            .get((ty.get() as usize).wrapping_sub(1))
            .copied()
            .unwrap_or(true)
    })
}

/// Expand every edge whose affine disposal needs an active sum case.
/// When `only_machines` is `Some`, only machines whose slot index is listed are
/// inspected (used for the post-displacement pass when only a known subset of
/// machines changed).
pub(crate) fn expand_unmatched_sums(
    module: &mut TerminalModule,
    nominal_calls: &[terminal_psi::generic_calls::NominalCallType],
    tables: &mut CheckTables,
    sources: &mut IdTable<MachineId, MachineSources>,
    mut carried: Option<ReusableModuleAnalyses>,
    mut dirty: Vec<usize>,
    only_machines: Option<&[usize]>,
    parallel: bool,
) -> Checked<(Option<ReusableModuleAnalyses>, Vec<usize>)> {
    if only_machines.is_some_and(<[usize]>::is_empty) {
        return Ok((carried, dirty));
    }
    let type_has = type_contains_case_cleanup(&module.types.structural_types);
    if let Some(flags) = &type_has
        && !flags.iter().any(|&flag| flag)
    {
        return Ok((carried, dirty));
    }
    let machine_count = module.machines.len();
    let mut eligible = vec![false; machine_count];
    let mut any_eligible = false;
    match only_machines {
        Some(allowed) => {
            for &slot in allowed {
                if slot < machine_count
                    && !eligible[slot]
                    && machine_may_need_case_cleanup(&module.machines[slot], type_has.as_deref())
                {
                    eligible[slot] = true;
                    any_eligible = true;
                }
            }
        }
        None => {
            for (slot, machine) in module.machines.iter().enumerate() {
                if machine_may_need_case_cleanup(machine, type_has.as_deref()) {
                    eligible[slot] = true;
                    any_eligible = true;
                }
            }
        }
    }
    if !any_eligible {
        return Ok((carried, dirty));
    }
    // Machines are walked in order, each up to `MAX_EXPANSIONS_PER_MACHINE`
    // times, until a walk finds no edge to expand. Walks over the unchanged
    // module share one `ModuleWalks` round (reusing unchanged descriptor rows
    // across rounds); when parallel, candidate machines scan in parallel and
    // the earliest machine needing expansion is expanded first.
    let mut machine_index = 0;
    let mut walks_of_machine = 0;
    while machine_index < machine_count {
        while machine_index < machine_count && !eligible[machine_index] {
            machine_index += 1;
            walks_of_machine = 0;
        }
        if machine_index >= machine_count {
            break;
        }
        let (found, next_carried) = {
            let module = &*module;
            let walks = ModuleWalks::from_reusable(module, nominal_calls, carried.take(), &dirty);
            let found = if parallel && walks_of_machine == 0 && machine_count - machine_index >= 2 {
                use worker_budget::prelude::*;
                let candidates: Vec<usize> = (machine_index..machine_count)
                    .filter(|&index| eligible[index])
                    .collect();
                if candidates.len() >= 2 {
                    candidates
                        .into_par_iter()
                        .with_max_len(1)
                        .filter_map(|index| {
                            missing_active_case(&walks, module.machines[index].id)
                                .map(|missing| (index, missing))
                        })
                        .find_first(|_| true)
                } else {
                    candidates.into_iter().find_map(|index| {
                        missing_active_case(&walks, module.machines[index].id)
                            .map(|missing| (index, missing))
                    })
                }
            } else {
                let mut found = None;
                let mut idx = machine_index;
                let mut count = walks_of_machine;
                while idx < machine_count {
                    let machine = &module.machines[idx];
                    if eligible[idx]
                        && count < MAX_EXPANSIONS_PER_MACHINE
                        && let Some(missing) = missing_active_case(&walks, machine.id)
                    {
                        found = Some((idx, missing));
                        break;
                    }
                    idx += 1;
                    count = 0;
                }
                found
            };
            (found, walks.into_reusable())
        };
        carried = next_carried;
        dirty.clear();
        let Some((found_index, (edge, place, path, structural_type))) = found else {
            break;
        };
        if found_index != machine_index {
            machine_index = found_index;
            walks_of_machine = 1;
        } else {
            walks_of_machine += 1;
        }
        let machine_id = module.machines[machine_index].id;
        let expanded = match (
            tables.machines.get_mut(machine_id),
            sources.get_mut(machine_id),
        ) {
            (Some(machine_tables), Some(machine_sources)) => expand_edge(
                &module.types.structural_types,
                &mut module.machines[machine_index],
                machine_tables,
                machine_sources,
                edge,
                place,
                path,
                structural_type,
            ),
            _ => false,
        };
        if expanded {
            dirty.push(machine_index);
        } else {
            machine_index += 1;
            walks_of_machine = 0;
        }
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

/// The edge of `machine` whose disposal needs an active sum case, or `None`
/// when its ownership walk finds no such edge (or refuses for any other
/// reason, which planning reports later).
fn missing_active_case(walks: &ModuleWalks<'_>, machine: MachineId) -> Option<MissingCase> {
    match walks.affine(machine).and_then(|walks| walks.plan()) {
        Err(Error::MissingActiveCase {
            place,
            path,
            structural_type,
            site: Some(Site::Edge(edge)),
        }) => Some((edge, place, path, structural_type)),
        _ => None,
    }
}

fn expand_edge(
    types: &[StructuralTypeDeclaration],
    machine: &mut TerminalMachine,
    tables: &mut MachineTables,
    sources: &mut MachineSources,
    edge: EdgeId,
    place: PlaceId,
    path: Vec<StructuralPathSegment>,
    structural_type: StructuralTypeId,
) -> bool {
    let declaration = types
        .get(structural_type.get().saturating_sub(1) as usize)
        .filter(|decl| decl.id == structural_type)
        .or_else(|| {
            let mut matches = types.iter().filter(|decl| decl.id == structural_type);
            let found = matches.next()?;
            matches.next().is_none().then_some(found)
        });
    let Some(declaration) = declaration else {
        return false;
    };
    let cases = match &declaration.shape {
        StructuralTypeShape::Sum { cases }
        | StructuralTypeShape::Mixed { cases, .. }
        | StructuralTypeShape::TargetSum { cases, .. }
            if !cases.is_empty() =>
        {
            cases.as_slice()
        }
        _ => return false,
    };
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
            parameters: Vec::new(),
            erased_scalar_formals: Vec::new(),
            erased_proof_formals: Vec::new(),
            structural_parameters: Vec::new(),
            operations: Vec::new(),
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
        Terminator::ReturnUnit { edge: e, .. }
        | Terminator::Return { edge: e, .. }
        | Terminator::ReturnStructural { edge: e, .. }
        | Terminator::Jump { edge: e, .. }
            if *e == edge =>
        {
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
        _ => false,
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
        let flags = type_contains_case_cleanup(&[plain_record, cleanup_sum, wrapper_record])
            .expect("dense structural types");
        assert_eq!(flags, vec![false, true, true]);

        let mut plain_machine = TerminalMachine {
            call_formations: Vec::new(),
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
            }],
            block_entry_claims: Vec::new(),
            loan_completions: Vec::new(),
            content_identity_reshuffles: Vec::new(),
            content_partition_compositions: Vec::new(),
            entry: id(1),
            blocks: Vec::new(),
            contract: MachineContract::empty(id(1)),
        };
        assert!(!machine_may_need_case_cleanup(&plain_machine, Some(&flags)));

        plain_machine
            .structural_places
            .push(StructuralPlaceDeclaration {
                id: id(2),
                kind: StructuralPlaceKind::OperationResult {
                    producer: id(2),
                    structural_type: id(3),
                },
            });
        assert!(machine_may_need_case_cleanup(&plain_machine, Some(&flags)));
    }

    #[test]
    fn reverse_type_flags_bfs_propagates_chains_cycles_and_preserves_clean_types() {
        // Reverse-ordered chain: 4 (seed) <- 3 <- 2 <- 1 <- 0; clean island 5 <-> 6.
        let edges = [(4, 3), (3, 2), (2, 1), (1, 0), (5, 6), (6, 5)];
        let mut flags = [false, false, false, false, true, false, false];
        propagate_reverse_type_flags_bfs(7, &edges, &mut flags);
        assert_eq!(flags, [true, true, true, true, true, false, false]);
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
        let flags =
            type_contains_case_cleanup(&[plain_target_sum, cleanup_target_sum, wrapper_record])
                .expect("dense structural types");
        assert_eq!(flags, vec![false, true, true]);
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
                call_formations: Vec::new(),
                assembly_target_requirement: Default::default(),
                id: id(1),
                attachment: None,
                ranked_scc: None,
                structural_places: Vec::new(),
                block_entry_claims: Vec::new(),
                loan_completions: Vec::new(),
                content_identity_reshuffles: Vec::new(),
                content_partition_compositions: Vec::new(),
                entry: block_id,
                blocks: vec![Block {
                    assembly_exit: None,
                    id: block_id,
                    parameters: Vec::new(),
                    erased_scalar_formals: Vec::new(),
                    erased_proof_formals: Vec::new(),
                    structural_parameters: Vec::new(),
                    operations: Vec::new(),
                    terminator: Terminator::ReturnUnit {
                        edge: edge_id,
                        cleanup_actions: Vec::new(),
                    },
                }],
                contract: MachineContract::empty(id(1)),
            };
            (machine, tables, sources, edge_id)
        };

        // Negative: querying missing ID 1 must NOT silently index slot 0 (which holds ID 10).
        let (mut m_miss, mut t_miss, mut s_miss, e_miss) = make_fixture();
        assert!(!expand_edge(
            &sparse_types,
            &mut m_miss,
            &mut t_miss,
            &mut s_miss,
            e_miss,
            id(1),
            Vec::new(),
            id(1),
        ));

        // Positive: sparse TargetSum ID 10 resolves and expands into a 2-arm StructuralCase.
        let (mut m_hit, mut t_hit, mut s_hit, e_hit) = make_fixture();
        assert!(expand_edge(
            &sparse_types,
            &mut m_hit,
            &mut t_hit,
            &mut s_hit,
            e_hit,
            id(1),
            Vec::new(),
            target_sum_id,
        ));
        match &m_hit.blocks[0].terminator {
            Terminator::StructuralCase { cases, .. } => assert_eq!(cases.len(), 2),
            other => panic!("expected StructuralCase, got {other:?}"),
        }
    }
}
