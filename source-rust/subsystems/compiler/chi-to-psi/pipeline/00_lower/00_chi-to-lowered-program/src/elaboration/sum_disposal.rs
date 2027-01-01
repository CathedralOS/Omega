// Expands edges that dispose an unmatched sum or mixed value into explicit
// `Terminator::StructuralCase` dispatches so each arm establishes its active
// case before component cleanup runs (`ownership.md`: "only the active sum payload").

use semantic_vocabulary::{BlockId, EdgeId, PlaceId, StructuralTypeId};
use terminal_check_tables::edges::{Destination, EdgeRow};
use terminal_check_tables::program::MachineSources;
use terminal_check_tables::{Checked, MachineTables};
use terminal_psi::{
    Block, StructuralCaseSuccessorEdge, StructuralPathSegment, StructuralTypeDeclaration,
    StructuralTypeShape, TerminalMachine, TerminalRankedScc, Terminator,
};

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

    pub(crate) fn machine_may_need_cleanup(&self, machine: &TerminalMachine) -> bool {
        machine.structural_places.iter().any(|place| {
            // Only skip a walk when the declared type rules out case cleanup.
            // Unknown places still need the source-located ownership diagnostic.
            if let Some(slot) = machine
                .structural_place_type(place.id)
                .and_then(|identity| self.slot(identity))
            {
                self.required[slot]
            } else {
                true
            }
        })
    }
}

/// Expands one unmatched sum disposal edge on `machine`, returning `true` when
/// the edge was rewritten into an explicit `Terminator::StructuralCase` dispatch.
pub(crate) fn expand_missing_case(
    case_cleanup: &CaseCleanup,
    structural_types: &[StructuralTypeDeclaration],
    machine: &mut TerminalMachine,
    machine_tables: &mut MachineTables,
    machine_sources: &mut MachineSources,
    edge: EdgeId,
    place: PlaceId,
    path: Vec<StructuralPathSegment>,
    structural_type: StructuralTypeId,
) -> Checked<bool> {
    let type_slot = case_cleanup.slot(structural_type).ok_or_else(|| {
        crate::publication::identity(machine.id, "sum disposal names an absent structural type")
    })?;
    Ok(expand_edge(
        &structural_types[type_slot],
        machine,
        machine_tables,
        machine_sources,
        edge,
        place,
        path,
    ))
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
        .or_else(|| sources.blocks.get(block_id))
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
            erased_scalar_formals: terminal_psi::ThinList::new(),
            erased_proof_formals: terminal_psi::ThinList::new(),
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
            dispositions: Default::default(),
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
        } if *terminator_edge == edge => {
            let original = std::mem::replace(
                &mut machine.blocks[block_index].terminator,
                Terminator::ReturnUnit {
                    edge,
                    cleanup_actions: terminal_psi::ThinList::new(),
                },
            );
            let original_destination = tables
                .edges
                .get(edge)
                .map_or(Destination::Return, |row| row.destination);
            // Collect edge-keyed return obligations before minting sibling return edges so
            // multi-case lexical-cleanup sums preserve one established case per return arm.
            let return_obligations: Vec<(
                terminal_check_tables::obligations::ObligationRow,
                terminal_check_tables::program::SourceOrigin,
            )> = if cases.len() > 1 {
                tables
                    .obligations
                    .iter()
                    .filter_map(|(obligation_id, row)| {
                        let matches_exit = matches!(
                            row.kind,
                            terminal_check_tables::obligations::ObligationKind::NormalGuarantee {
                                exit,
                                ..
                            } if exit == edge
                        ) || matches!(
                            row.kind,
                            terminal_check_tables::obligations::ObligationKind::TheoremRequirement {
                                edge: requirement_edge,
                                ..
                            } if requirement_edge == edge
                        );
                        matches_exit.then(|| {
                            let obligation_origin =
                                sources.obligations.get(obligation_id).unwrap_or(origin);
                            (*row, obligation_origin)
                        })
                    })
                    .collect()
            } else {
                Vec::new()
            };
            let mut case_edges = Vec::with_capacity(cases.len());
            for (case_ordinal, case) in cases.iter().enumerate() {
                let arm_block = if case_ordinal == 0 {
                    let Some(first_block) = mint_block(machine, sources, original.clone()) else {
                        machine.blocks[block_index].terminator = original;
                        return false;
                    };
                    if let Some(row) = tables.edges.get_mut(edge) {
                        row.source = first_block;
                    }
                    first_block
                } else {
                    let Some(next_block_id) = u64::try_from(machine.blocks.len() + 1)
                        .ok()
                        .and_then(BlockId::new)
                    else {
                        machine.blocks[block_index].terminator = original;
                        return false;
                    };
                    let arm_return_edge =
                        mint_edge(tables, sources, next_block_id, original_destination);
                    let mut arm_terminator = original.clone();
                    match &mut arm_terminator {
                        Terminator::ReturnUnit {
                            edge: term_edge, ..
                        }
                        | Terminator::Return {
                            edge: term_edge, ..
                        }
                        | Terminator::ReturnStructural {
                            edge: term_edge, ..
                        } => {
                            *term_edge = arm_return_edge;
                        }
                        _ => unreachable!(),
                    }
                    let Some(minted_block) = mint_block(machine, sources, arm_terminator) else {
                        machine.blocks[block_index].terminator = original;
                        return false;
                    };
                    debug_assert_eq!(minted_block, next_block_id);
                    for (template_row, obligation_origin) in &return_obligations {
                        let cloned_kind = match template_row.kind {
                            terminal_check_tables::obligations::ObligationKind::NormalGuarantee {
                                clause,
                                published,
                                ..
                            } => terminal_check_tables::obligations::ObligationKind::NormalGuarantee {
                                exit: arm_return_edge,
                                clause,
                                published,
                            },
                            terminal_check_tables::obligations::ObligationKind::TheoremRequirement {
                                clause,
                                ..
                            } => terminal_check_tables::obligations::ObligationKind::TheoremRequirement {
                                edge: arm_return_edge,
                                clause,
                            },
                            other => other,
                        };
                        let pushed_obligation = tables.obligations.push(
                            terminal_check_tables::obligations::ObligationRow {
                                kind: cloned_kind,
                                created_at: terminal_check_tables::ProgramPoint::Edge(
                                    arm_return_edge,
                                ),
                            },
                        );
                        let pushed_origin = sources.obligations.push(*obligation_origin);
                        debug_assert_eq!(pushed_origin, pushed_obligation);
                    }
                    minted_block
                };
                case_edges.push(StructuralCaseSuccessorEdge {
                    edge: mint_edge(tables, sources, block_id, Destination::Block(arm_block)),
                    target: arm_block,
                    case: case.id,
                    payload_fields: Vec::new(),
                    structural_arguments: Vec::new(),
                    cleanup_actions: terminal_psi::ThinList::new(),
                });
            }
            machine.blocks[block_index].terminator = Terminator::StructuralCase {
                source: place,
                path,
                cases: case_edges,
            };
            true
        }
        Terminator::Jump {
            edge: terminator_edge,
            ..
        } if *terminator_edge == edge => {
            let original = std::mem::replace(
                &mut machine.blocks[block_index].terminator,
                Terminator::ReturnUnit {
                    edge,
                    cleanup_actions: terminal_psi::ThinList::new(),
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
                    cleanup_actions: terminal_psi::ThinList::new(),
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
                    cleanup_actions: terminal_psi::ThinList::new(),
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
                    cleanup_actions: terminal_psi::ThinList::new(),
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
                    cleanup_actions: terminal_psi::ThinList::new(),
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
                    cleanup_actions: terminal_psi::ThinList::new(),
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
            assembly_verbatim: false,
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
                dispositions: Default::default(),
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
                assembly_verbatim: false,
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
                    erased_scalar_formals: Vec::new().into(),
                    erased_proof_formals: Vec::new().into(),
                    structural_parameters: Default::default(),
                    operations: Default::default(),
                    terminator: Terminator::ReturnUnit {
                        edge: edge_id,
                        cleanup_actions: Vec::new().into(),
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
