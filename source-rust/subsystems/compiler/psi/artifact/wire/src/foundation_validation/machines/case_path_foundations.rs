// Validates that `ReleaseReference` and `EliminateEmpty` sites traversing sum cases have
// their enclosing cases established and observe readable, available storage.

use super::super::*;
use terminal_semantics::DescriptorRows;
use terminal_semantics::descriptor_lifetimes::{DescriptorPosition, descriptor_location};
use terminal_semantics::descriptor_results::{
    DescriptorAnalysis, DescriptorCasePredicate, DescriptorSlotKind,
};
use terminal_semantics::inhabitation::{Inhabitation, Status, TerminalContracts};

fn has_case_segment(segments: &[StructuralPathSegment]) -> bool {
    segments
        .iter()
        .any(|step| matches!(step, StructuralPathSegment::Case(_)))
}

fn case_release(operation: &Operation) -> Option<(PlaceId, &[StructuralPathSegment])> {
    let OperationKind::ReleaseReference { source, path } = &operation.kind else {
        return None;
    };
    has_case_segment(path).then_some((*source, path))
}

fn cases_established_with_root(
    analysis: &mut DescriptorAnalysis<'_>,
    module: &TerminalModule,
    machine: &TerminalMachine,
    position: DescriptorPosition,
    source: PlaceId,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> bool {
    path.iter().enumerate().all(|(ordinal, segment)| {
        let StructuralPathSegment::Case(case) = segment else {
            return true;
        };
        descriptor_location(
            &module.types.structural_types,
            source,
            root,
            &path[..ordinal],
            None,
        )
        .is_some_and(|subject| {
            analysis.case_is_established(
                machine.id,
                position,
                &DescriptorCasePredicate {
                    subject: subject.into(),
                    case: *case,
                },
            )
        })
    })
}

fn cases_established(
    analysis: &mut DescriptorAnalysis<'_>,
    module: &TerminalModule,
    machine: &TerminalMachine,
    position: DescriptorPosition,
    source: PlaceId,
    path: &[StructuralPathSegment],
) -> bool {
    let Some(root) = structural_place_type(machine, source) else {
        return false;
    };
    cases_established_with_root(analysis, module, machine, position, source, root, path)
}

pub(in crate::foundation_validation) fn validate(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    contracts: &TerminalContracts<'_>,
    inhabitation: &Inhabitation,
) -> Result<(), CodecError> {
    let module = analyses.module();
    let mut machines = Vec::new();
    let mut needs_descriptor_analysis = false;
    for machine in &module.machines {
        let mut has_eliminate_empty = false;
        let mut machine_needs_descriptors = false;
        for block in &machine.blocks {
            if let Terminator::EliminateEmpty { path, .. } = &block.terminator {
                has_eliminate_empty = true;
                if !machine_needs_descriptors && has_case_segment(path) {
                    machine_needs_descriptors = true;
                }
            }
            if !machine_needs_descriptors
                && block
                    .operations
                    .iter()
                    .any(|operation| case_release(operation).is_some())
            {
                machine_needs_descriptors = true;
            }
        }
        if has_eliminate_empty || machine_needs_descriptors {
            needs_descriptor_analysis |= machine_needs_descriptors;
            machines.push((machine, has_eliminate_empty));
        }
    }
    if machines.is_empty() {
        return Ok(());
    }
    // A closure with an incomplete row gets an empty analysis, which
    // establishes no enclosing case. Skip building the descriptor closure
    // altogether when no operation or empty-elimination path traverses a case.
    let rows = needs_descriptor_analysis.then(|| {
        analyses
            .descriptor_closure(
                DescriptorSlotKind::Views,
                machines.iter().map(|(machine, _)| machine.id),
            )
            .unwrap_or(DescriptorRows::Owned(Vec::new()))
    });
    let mut analysis = rows
        .as_ref()
        .map(|rows| analyses.analysis(DescriptorSlotKind::Views, rows));
    // The same module-aware walk stage 06 judges with: a call made while
    // borrowed storage is vacant is judged by its callee in this module.
    for (machine, has_eliminate_empty) in machines {
        for block in &machine.blocks {
            for (ordinal, operation) in block.operations.iter().enumerate() {
                let Some((source, path)) = case_release(operation) else {
                    continue;
                };
                let position = (
                    block.id,
                    u32::try_from(ordinal).map_err(|_| {
                        CodecError::MalformedStructuralFoundation(
                            "reference release operation ordinal exceeds u32",
                        )
                    })?,
                );
                let Some(analysis) = analysis.as_mut() else {
                    unreachable!("case release always triggers descriptor analysis");
                };
                if !cases_established(analysis, module, machine, position, source, path) {
                    return Err(super::super::operation_foundation_error(
                        module,
                        machine,
                        block.id,
                        operation,
                        CodecError::MalformedStructuralFoundation(
                            "reference release has no current selected case at its source path",
                        ),
                    ));
                }
            }
            let Terminator::EliminateEmpty { source, path, .. } = &block.terminator else {
                continue;
            };
            let root = structural_place_type(machine, *source).ok_or(
                CodecError::MalformedStructuralFoundation(
                    "empty elimination has no actual source place",
                ),
            )?;
            if machine
                .structural_parameters
                .iter()
                .chain(machine.block_structural_parameters())
                .any(|parameter| {
                    parameter.place == *source
                        && parameter.access == StructuralAccess::WriteOnlyBorrow
                })
            {
                return malformed("empty elimination cannot read write-only storage");
            }
            if inhabitation.declared_path_status(contracts, root, path) != Status::ProvedEmpty {
                return malformed("empty elimination path has no proved empty declared domain");
            }
            let position = (
                block.id,
                u32::try_from(block.operations.len()).map_err(|_| {
                    CodecError::MalformedStructuralFoundation(
                        "empty elimination operation ordinal exceeds u32",
                    )
                })?,
            );
            if has_case_segment(path) {
                let Some(analysis) = analysis.as_mut() else {
                    unreachable!("case-path empty elimination always triggers descriptor analysis");
                };
                if !cases_established_with_root(
                    analysis, module, machine, position, *source, root, path,
                ) {
                    return malformed(
                        "empty elimination has no current selected case at its source path",
                    );
                }
            }
        }
        let availability = analyses
            .affine(machine.id)
            .and_then(|walk| walk.verify())
            .map_err(|_| {
                CodecError::MalformedStructuralFoundation(
                    "case-path operation has no complete value-availability judgment",
                )
            })?;
        if !availability.unavailable.is_empty() {
            return malformed(if has_eliminate_empty {
                "empty elimination observes unavailable storage"
            } else {
                "reference release observes unavailable storage"
            });
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{
        EdgeId, MachineId, PlaceId, Proposition, StructuralPlaceKind, StructuralTypeId,
    };
    use terminal_psi::{
        BoundaryParameterKind, StructuralMultiplicity, StructuralParameterDeclaration,
        StructuralPlaceDeclaration, StructuralRecordStorage, StructuralTypeDeclaration,
        TerminalIdentityIndex,
    };

    fn module() -> TerminalModule {
        let mut module = TerminalModule::declarations();
        let structural_type_id = StructuralTypeId::new(1).unwrap();
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                id: structural_type_id,
                identity: TerminalIdentityIndex::ABSENT,
                quotient_carrier: None,
                owns_linear_claim: false,
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: true,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Record {
                    fields: Vec::new(),
                    storage: StructuralRecordStorage::Packed,
                },
                scalar_restriction: None,
                requires: vec![Proposition::Falsehood],
            });
        let mut machine =
            crate::semantic_module::entry_tests::unit_machine(MachineId::new(1).unwrap());
        let place = PlaceId::new(1).unwrap();
        machine.structural_places.push(StructuralPlaceDeclaration {
            id: place,
            kind: StructuralPlaceKind::Parameter { position: 0 },
        });
        machine
            .structural_parameters
            .push(StructuralParameterDeclaration {
                place,
                position: 0,
                structural_type: structural_type_id,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access: StructuralAccess::Owned,
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
                additional_input_qualifications: Vec::new(),
            });
        machine
            .parameter_order
            .push(BoundaryParameterKind::Structural);
        machine.blocks[0].terminator = Terminator::EliminateEmpty {
            edge: EdgeId::new(1).unwrap(),
            source: place,
            path: Vec::new(),
        };
        module.machines.push(machine);
        module
    }

    fn admitted(module: &TerminalModule) -> Result<(), CodecError> {
        let contracts = TerminalContracts::new(&module.types.structural_types);
        let query = Inhabitation::prepare(&contracts).unwrap();
        let analyses = terminal_semantics::ModuleAnalyses::new(module).unwrap();
        validate(&analyses, &contracts, &query)
    }

    #[test]
    fn actual_owned_or_borrowed_empty_parameter_is_observed_without_transfer() {
        let mut module = module();
        admitted(&module).unwrap();
        module.machines[0].structural_parameters[0].access = StructuralAccess::SharedBorrow;
        admitted(&module).unwrap();
        module.machines[0].structural_parameters[0].access = StructuralAccess::WriteOnlyBorrow;
        assert!(admitted(&module).is_err());
    }

    fn result(place: PlaceId) -> terminal_psi::OperationResult {
        terminal_psi::OperationResult::Structural(std::sync::Arc::new(
            terminal_psi::StructuralOperationResult {
                place,
                structural_type: StructuralTypeId::new(1).unwrap(),
                multiplicity: StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
                additional_input_qualifications: Vec::new(),
                qualification_establishments: Vec::new(),
                claims: Vec::new(),
            },
        ))
    }

    #[test]
    fn a_copy_preserves_value_availability_without_affine_cleanup() {
        let mut module = module();
        let machine = &mut module.machines[0];
        let place = PlaceId::new(2).unwrap();
        let operation = semantic_vocabulary::OperationId::new(1).unwrap();
        machine.structural_places.push(StructuralPlaceDeclaration {
            id: place,
            kind: StructuralPlaceKind::OperationResult {
                producer: operation,
                structural_type: StructuralTypeId::new(1).unwrap(),
            },
        });
        machine.blocks[0]
            .operations
            .push(terminal_psi::Operation::unsuspended(
                operation,
                result(place),
                terminal_psi::OperationKind::MoveStructuralValue {
                    source: terminal_psi::StructuralArgument::whole(
                        PlaceId::new(1).unwrap(),
                        StructuralAccess::Owned,
                    ),
                },
            ));
        admitted(&module).unwrap();
        let availability = terminal_semantics::plain_affine::verify(
            &module.machines[0],
            &module.types.structural_types,
        )
        .unwrap();
        assert!(
            module.machines[0]
                .structural_places
                .iter()
                .all(|place| { !availability.affine_roots.contains(place.id) })
        );
        assert!(availability.cleanup.is_empty());
        assert!(availability.unavailable.is_empty());
    }

    #[test]
    fn zero_leaf_storage_is_not_an_initialized_empty_value() {
        let mut module = module();
        let machine = &mut module.machines[0];
        machine.structural_parameters.clear();
        machine.parameter_order.clear();
        let operation = semantic_vocabulary::OperationId::new(1).unwrap();
        machine.structural_places[0].kind = StructuralPlaceKind::OperationResult {
            producer: operation,
            structural_type: StructuralTypeId::new(1).unwrap(),
        };
        machine.blocks[0]
            .operations
            .push(terminal_psi::Operation::unsuspended(
                operation,
                result(PlaceId::new(1).unwrap()),
                terminal_psi::OperationKind::EstablishStructuralLocal {},
            ));
        assert_eq!(
            admitted(&module),
            malformed("empty elimination observes unavailable storage")
        );
    }

    fn case_dispatch() -> TerminalModule {
        use semantic_vocabulary::{BlockId, StructuralCaseId, StructuralFieldId};
        use terminal_psi::{
            StructuralCaseDeclaration, StructuralCaseSuccessorEdge, StructuralFieldDeclaration,
            StructuralFieldType,
        };
        let mut module = module();
        let mut sum = module.types.structural_types[0].clone();
        sum.id = StructuralTypeId::new(2).unwrap();
        sum.requires.clear();
        sum.shape = StructuralTypeShape::Sum {
            cases: vec![
                StructuralCaseDeclaration {
                    declaration_identity: Default::default(),
                    id: StructuralCaseId::new(1).unwrap(),
                    identity: TerminalIdentityIndex(1),
                    fields: Vec::new(),
                },
                StructuralCaseDeclaration {
                    declaration_identity: Default::default(),
                    id: StructuralCaseId::new(2).unwrap(),
                    identity: TerminalIdentityIndex(2),
                    fields: vec![StructuralFieldDeclaration {
                        declaration_identity: Default::default(),
                        id: StructuralFieldId::new(1).unwrap(),
                        identity: TerminalIdentityIndex(3),
                        relevance: Default::default(),
                        field_type: StructuralFieldType::Structural(
                            StructuralTypeId::new(1).unwrap(),
                        ),
                        inline_carrier: None,
                        storage: None,
                    }],
                },
            ],
        };
        module.types.structural_types.push(sum);
        let machine = &mut module.machines[0];
        machine.structural_parameters[0].structural_type = StructuralTypeId::new(2).unwrap();
        let mut normal = machine.blocks[0].clone();
        normal.id = BlockId::new(2).unwrap();
        normal.terminator = Terminator::ReturnUnit {
            edge: EdgeId::new(3).unwrap(),
            cleanup_actions: Vec::new(),
        };
        let mut excluded = machine.blocks[0].clone();
        excluded.id = BlockId::new(3).unwrap();
        excluded.terminator = Terminator::EliminateEmpty {
            edge: EdgeId::new(4).unwrap(),
            source: PlaceId::new(1).unwrap(),
            path: vec![StructuralPathSegment::Case(
                StructuralCaseId::new(2).unwrap(),
            )],
        };
        machine.blocks[0].terminator = Terminator::StructuralCase {
            source: PlaceId::new(1).unwrap(),
            path: Vec::new(),
            cases: (1..=2)
                .map(|case| StructuralCaseSuccessorEdge {
                    edge: EdgeId::new(case).unwrap(),
                    target: BlockId::new(case + 1).unwrap(),
                    case: StructuralCaseId::new(case).unwrap(),
                    payload_fields: Vec::new(),
                    structural_arguments: Vec::new(),
                    cleanup_actions: Vec::new(),
                })
                .collect(),
        };
        machine.blocks.extend([normal, excluded]);
        module
    }

    #[test]
    fn descriptor_release_requires_its_own_selected_case_and_owned_root() {
        let mut module = case_dispatch();
        let source = PlaceId::new(1).unwrap();
        let descriptor = &mut module.types.structural_types[0];
        descriptor.requires.clear();
        descriptor.shape = StructuralTypeShape::Reference {
            referent: StructuralTypeId::new(2).unwrap(),
            access: StructuralAccess::SharedBorrow,
        };
        let release = Operation::unsuspended(
            semantic_vocabulary::OperationId::new(1).unwrap(),
            OperationResult::Unit,
            OperationKind::ReleaseReference {
                source,
                path: vec![
                    StructuralPathSegment::Case(
                        semantic_vocabulary::StructuralCaseId::new(2).unwrap(),
                    ),
                    StructuralPathSegment::Field(TerminalIdentityIndex(3)),
                ],
            },
        );
        // The empty arm retires the carrier immediately; the other arm
        // keeps it until its descriptor has been released.
        let retire = terminal_psi::TerminalAffineCleanupAction::RetireHome(source);
        let Terminator::StructuralCase { cases, .. } = &mut module.machines[0].blocks[0].terminator
        else {
            unreachable!()
        };
        cases[0].cleanup_actions.push(retire.clone());
        let block = &mut module.machines[0].blocks[2];
        block.terminator = Terminator::ReturnUnit {
            edge: EdgeId::new(4).unwrap(),
            cleanup_actions: vec![retire],
        };
        block.operations.push(release.clone());
        let analyses = terminal_semantics::ModuleAnalyses::new(&module).unwrap();
        storage_foundations::validate_release_reference(&analyses, &module.machines[0], &release)
            .unwrap();
        admitted(&module).unwrap();

        let mut duplicate = release.clone();
        duplicate.id = semantic_vocabulary::OperationId::new(2).unwrap();
        module.machines[0].blocks[2].operations.push(duplicate);
        assert_eq!(
            admitted(&module),
            malformed("reference release observes unavailable storage")
        );

        let machine = &mut module.machines[0];
        machine.blocks[2].operations.clear();
        machine.blocks[1].operations.push(release.clone());
        assert!(matches!(
            admitted(&module),
            Err(CodecError::MalformedOperationFoundation {
                reason: "reference release has no current selected case at its source path",
                ..
            })
        ));

        module.machines[0].structural_parameters[0].access = StructuralAccess::SharedBorrow;
        let analyses = terminal_semantics::ModuleAnalyses::new(&module).unwrap();
        assert!(
            storage_foundations::validate_release_reference(
                &analyses,
                &module.machines[0],
                &release
            )
            .is_err()
        );
    }

    #[test]
    fn empty_payload_needs_its_actual_selected_case_on_every_arrival() {
        let mut module = case_dispatch();
        admitted(&module).unwrap();
        let Terminator::StructuralCase { cases, .. } = &mut module.machines[0].blocks[0].terminator
        else {
            unreachable!()
        };
        cases[0].target = BlockId::new(3).unwrap();
        cases[1].target = BlockId::new(2).unwrap();
        assert_eq!(
            admitted(&module),
            malformed("empty elimination has no current selected case at its source path")
        );
    }

    #[test]
    fn unknown_domain_foreign_place_and_result_placeholder_do_not_eliminate() {
        let mut module = module();
        module.types.structural_types[0].requires.clear();
        assert!(admitted(&module).is_err());
        module.types.structural_types[0]
            .requires
            .push(Proposition::Falsehood);
        let Terminator::EliminateEmpty { source, .. } =
            &mut module.machines[0].blocks[0].terminator
        else {
            unreachable!()
        };
        *source = PlaceId::new(2).unwrap();
        assert!(admitted(&module).is_err());
        module.machines[0].structural_places[0].kind = StructuralPlaceKind::Result;
        module.machines[0].structural_parameters.clear();
        assert!(admitted(&module).is_err());
    }
}
