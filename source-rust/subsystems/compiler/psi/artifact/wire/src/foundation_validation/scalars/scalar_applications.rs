use crate::codec_error::{CodecError, malformed};
use semantic_vocabulary::{IntegerCarrier, IntegerSign, ScalarType};
use terminal_psi::{
    LayoutMeasurement, ScalarApplication, ScalarConditionSubject, ScalarRangeCondition,
    ScalarRangeObservation, TargetMachineCallable, TerminalModule,
};

pub(crate) fn validate(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
) -> Result<(), CodecError> {
    let module = analyses.module();
    super::super::proof_scope::validate(
        &module.scalars.scalar_applications.proof_scope,
        &module.identities,
    )?;
    let scope = &module.scalars.scalar_applications.proof_scope;
    for (_, row) in scope.callables.iter() {
        let terminal_psi::ProofCallableAssociation::Callable {
            declaration,
            callable,
        } = row
        else {
            return malformed("proof scope callable association is absent");
        };
        let emitted = match callable {
            TargetMachineCallable::Machine(body) => module
                .machine(*body)
                .ok_or(CodecError::MalformedStructuralFoundation(
                    "proof scope names an absent emitted body",
                ))?
                .declaration
                .as_ref(),
            TargetMachineCallable::Boundary(boundary) => {
                let boundary = module.boundary_machine(*boundary).ok_or(
                    CodecError::MalformedStructuralFoundation(
                        "proof scope names an absent emitted boundary",
                    ),
                )?;
                if boundary.declaration.is_none()
                    && boundary.kind == terminal_psi::BoundaryRequirementKind::Operator
                {
                    validate_operator_association(
                        module,
                        boundary,
                        scope.declaration(*declaration),
                    )?;
                }
                boundary.declaration.as_ref().map(|row| &row.source)
            }
        };
        if let Some(emitted) = emitted
            && !matches!(scope.declaration(*declaration), Some(terminal_psi::ProofScopeDeclaration::Callable(retained)) if retained == emitted)
        {
            return malformed("proof scope callable differs from its emitted declaration");
        }
    }
    for declaration in &module.types.structural_types {
        if let terminal_psi::StructuralTypeShape::FixedArray {
            length: terminal_psi::ArrayExtent::Application(application),
            ..
        } = declaration.shape
        {
            let scalar_type = module
                .scalars
                .scalar_applications
                .declaration(application)
                .and_then(|declaration| declaration.scalar_type());
            if !matches!(scalar_type, Some(ScalarType::Integer(_))) {
                return malformed("array extent application has no integer result carrier");
            }
        }
    }
    for application in module.scalars.scalar_applications.declarations() {
        match *application {
            ScalarApplication::Missing => {
                return malformed("scalar application catalog contains the absent sentinel");
            }
            ScalarApplication::LayoutObservation {
                subject,
                semantics_version,
                scalar_type,
                ..
            } => {
                if module.structural_type(subject).is_none() {
                    return malformed("layout observation has no structural subject declaration");
                }
                if semantics_version != LayoutMeasurement::SEMANTICS_VERSION {
                    return malformed("layout observation semantics version is unsupported");
                }
                if !matches!(scalar_type, ScalarType::Integer(integer)
                    if integer.carrier() == IntegerCarrier::Fixed
                        && integer.sign() == IntegerSign::Unsigned
                        && integer.bits() == Some(64))
                {
                    return malformed("layout observation result is not the byte-count carrier");
                }
            }
            ScalarApplication::Evaluate { entry, scalar_type } => {
                let signature_matches = match entry {
                    TargetMachineCallable::Machine(machine) => {
                        module.machine(machine).is_some_and(|machine| {
                            machine.parameters.is_empty()
                                && machine.structural_parameters.is_empty()
                                && machine
                                    .result
                                    .scalar_ref()
                                    .is_some_and(|result| result.scalar_type == scalar_type)
                        })
                    }
                    TargetMachineCallable::Boundary(boundary) => {
                        module.boundary_machine(boundary).is_some_and(|boundary| {
                            boundary.scalar_parameters.is_empty()
                                && boundary.structural_parameters.is_empty()
                                && boundary.result.scalar() == Some(scalar_type)
                        })
                    }
                };
                if !signature_matches {
                    return malformed("scalar application entry has a different closed signature");
                }
            }
        }
    }
    let conditions = &module.scalars.scalar_applications.conditions;
    for condition in conditions.completions() {
        let terminal_psi::ScalarCompletionCondition::Complete {
            subject,
            application,
        } = condition
        else {
            return malformed("scalar completion is absent");
        };
        validate_subject(module, subject)?;
        if !matches!(
            module.scalars.scalar_applications.declaration(*application),
            Some(ScalarApplication::Evaluate { .. } | ScalarApplication::LayoutObservation { .. })
        ) {
            return malformed("scalar completion has no defined application");
        }
    }
    for condition in conditions.ranges() {
        let ScalarRangeCondition::Range { subject, .. } = condition else {
            return malformed("scalar condition is absent");
        };
        validate_subject(module, subject)?;
        conditions
            .steps(condition)
            .map_err(CodecError::MalformedStructuralFoundation)?;
    }
    for condition in conditions.predicates() {
        validate_subject(module, &condition.subject)?;
    }
    let pending = scope
        .pending_evaluation_conditions
        .iter()
        .map(|(_, owner)| *owner)
        .collect::<std::collections::BTreeSet<_>>();
    for machine in &module.machines {
        for (_, expected) in terminal_semantics::layout_call_conditions_in(analyses, machine)
            .map_err(CodecError::MalformedStructuralFoundation)?
        {
            let ScalarConditionSubject::Declaration(owner) = expected.subject else {
                return malformed("layout call condition has no exact declaration owner");
            };
            if !pending.contains(&owner)
                || conditions
                    .predicates()
                    .iter()
                    .filter(|condition| **condition == expected)
                    .count()
                    != 1
            {
                return malformed(
                    "layout call requirement lost its exact pending target condition",
                );
            }
        }
        for expected in terminal_semantics::array_extent_literal_conditions_in(analyses, machine)
            .map_err(CodecError::MalformedStructuralFoundation)?
        {
            let ScalarConditionSubject::Declaration(owner) = expected.subject else {
                return malformed("array extent literal condition has no exact declaration owner");
            };
            if !pending.contains(&owner) || !conditions.predicates().contains(&expected) {
                return malformed("array literal lost its exact pending target extent condition");
            }
        }
        if !module.scalars.scalar_applications.declarations().is_empty() {
            let types = terminal_semantics::SortedValueTypes::new(
                super::super::proof_values(machine)
                    .map(|value| (value.id, value.scalar_type))
                    .collect(),
            )
            .ok_or(CodecError::MalformedStructuralFoundation(
                "target arithmetic has repeated scalar values",
            ))?;
            for expected in terminal_semantics::target_scalar_ranges_in(analyses, machine, &types)
                .map_err(CodecError::MalformedStructuralFoundation)?
            {
                if !pending.contains(&expected.owner)
                    || !conditions
                        .ranges()
                        .iter()
                        .any(|condition| expected.matches(conditions, condition))
                {
                    return malformed(if expected.return_edge.is_some() {
                        "normal return lost its exact pending target range"
                    } else {
                        "arithmetic operation lost its exact pending target range"
                    });
                }
            }
        }
    }
    for observation in conditions.observations() {
        match observation {
            ScalarRangeObservation::Missing => {
                return malformed("scalar condition contains an absent observation");
            }
            ScalarRangeObservation::Literal(_) => {}
            ScalarRangeObservation::Application(application) => {
                if !module
                    .scalars
                    .scalar_applications
                    .declaration(*application)
                    .and_then(|application| application.scalar_type())
                    .is_some_and(|scalar_type| scalar_type.as_integer().is_some())
                {
                    return malformed("scalar bound observation has no integer application");
                }
            }
            ScalarRangeObservation::EntryResult {
                application,
                machine,
                result,
                scalar_type,
            } => {
                let Some(ScalarApplication::Evaluate {
                    entry: TargetMachineCallable::Machine(entry),
                    ..
                }) = module.scalars.scalar_applications.declaration(*application)
                else {
                    return malformed("scalar bound result has no ordinary evaluation entry");
                };
                if entry != machine || scalar_type.as_integer().is_none() {
                    return malformed(
                        "scalar bound result differs from its exact entry or carrier",
                    );
                }
                let found = module.machine(*machine).and_then(|machine| {
                    machine
                        .operations()
                        .filter_map(|operation| operation.result.as_scalar())
                        .find(|value| value.id == *result)
                });
                if !found.is_some_and(|value| value.scalar_type == *scalar_type) {
                    return malformed(
                        "scalar bound result has no exact integer-producing occurrence",
                    );
                }
            }
        }
    }
    Ok(())
}

fn validate_operator_association(
    module: &TerminalModule,
    boundary: &terminal_psi::BoundaryMachineDeclaration,
    declaration: Option<&terminal_psi::ProofScopeDeclaration>,
) -> Result<(), CodecError> {
    let Some(terminal_psi::ProofScopeDeclaration::Operator(requirement)) = declaration else {
        return malformed("proof scope operator has no exact requirement declaration");
    };
    if requirement.declaration() != &boundary.owner
        || module.identities.text(boundary.identity) != Some(requirement.overload())
    {
        return malformed("proof scope operator differs from its emitted requirement");
    }
    for operation in module.operations() {
        if !matches!(operation.kind, terminal_psi::OperationKind::BoundaryCall { boundary: called, .. } if called == boundary.id)
        {
            continue;
        }
        if let Some(demand) = module
            .interfaces
            .boundary_application_demands
            .iter()
            .find(|demand| demand.terminal_operation() == operation.id)
            && demand.requirement() != requirement
        {
            return malformed("proof scope operator differs from its application demand");
        }
    }
    Ok(())
}

fn validate_subject(
    module: &TerminalModule,
    subject: &ScalarConditionSubject,
) -> Result<(), CodecError> {
    let has_subject = match subject {
        ScalarConditionSubject::Module => true,
        ScalarConditionSubject::Declaration(declaration) => module
            .scalars
            .scalar_applications
            .proof_scope
            .declaration(*declaration)
            .is_some(),
        ScalarConditionSubject::Application(application) => module
            .scalars
            .scalar_applications
            .declaration(*application)
            .is_some(),
    };
    if !has_subject {
        return malformed("scalar condition lost its exact subject");
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::semantic_module::entry_tests::{identity_table, unit_machine};
    use semantic_vocabulary::MachineId;
    use terminal_psi::{
        ProofCallableAssociation, ProofDeclarationId, ProofScopeDeclaration, TerminalIdentityIndex,
    };

    /// Ingress validates against one shared bundle per module.
    fn validate(module: &TerminalModule) -> Result<(), CodecError> {
        super::validate(&terminal_semantics::ModuleAnalyses::new(module).unwrap())
    }

    #[test]
    fn ground_layout_call_replays_its_exact_pending_condition() {
        use semantic_vocabulary::{
            IntegerType, IntegerValue, ObligationId, OperationId, Proposition, ScalarTerm, ValueId,
        };
        use terminal_psi::{Operation, OperationKind, OperationResult, ValueDeclaration};

        let caller = MachineId::new(1).unwrap();
        let callee = MachineId::new(2).unwrap();
        let evaluator = MachineId::new(3).unwrap();
        let mut module = TerminalModule::for_entry(caller);
        module.identities = identity_table(5);
        for (position, id) in [(1, caller), (2, callee)] {
            let mut body = unit_machine(id);
            let declaration = body.declaration.as_mut().unwrap();
            declaration.semantic_declaration = TerminalIdentityIndex(3);
            declaration.callable = TerminalIdentityIndex(4);
            declaration.result_type = TerminalIdentityIndex(5);
            module
                .scalars
                .scalar_applications
                .proof_scope
                .declarations
                .insert(ProofScopeDeclaration::Callable(declaration.clone()));
            module
                .scalars
                .scalar_applications
                .proof_scope
                .callables
                .insert(ProofCallableAssociation::Callable {
                    declaration: ProofDeclarationId(position),
                    callable: TargetMachineCallable::Machine(id),
                });
            module.machines.push(body);
        }
        let integer = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let scalar_type = ScalarType::Integer(integer);
        let mut body = unit_machine(evaluator);
        body.contract.result = terminal_psi::TerminalMachineResult::Scalar(ValueDeclaration {
            id: ValueId::new(1).unwrap(),
            scalar_type,
            qualifications: semantic_vocabulary::ScalarQualificationSetId::ZERO,
        });
        module.machines.push(body);
        let application = module
            .scalars
            .scalar_applications
            .insert(ScalarApplication::Evaluate {
                entry: TargetMachineCallable::Machine(evaluator),
                scalar_type,
            })
            .unwrap();
        let at_least = |minimum| {
            Proposition::LessOrEqual(
                ScalarTerm::integer(integer, IntegerValue::Unsigned(minimum)).unwrap(),
                ScalarTerm::Application {
                    application,
                    scalar_type,
                },
            )
        };
        module.machines[1].contract.requires.push(at_least(8));
        module.machines[0].blocks[0]
            .operations
            .push(Operation::unsuspended(
                OperationId::new(1).unwrap(),
                OperationResult::Unit,
                OperationKind::CallUnit {
                    callee,
                    arguments: Vec::new(),
                    erased_arguments: Vec::new(),
                    erased_proof_arguments: Vec::new(),
                    structural_arguments: Vec::new(),
                    claim_transfers: Vec::new(),
                    requirement_obligations: vec![ObligationId::new(1).unwrap()],
                    crash_continuations: Vec::new(),
                },
            ));

        let refusal = |module: &TerminalModule| {
            assert!(matches!(
                validate(module),
                Err(CodecError::MalformedStructuralFoundation(
                    "layout call requirement lost its exact pending target condition"
                ))
            ));
        };
        refusal(&module);
        let [(_, condition)] =
            terminal_semantics::layout_call_conditions(&module, &module.machines[0])
                .unwrap()
                .try_into()
                .unwrap();
        module
            .scalars
            .scalar_applications
            .conditions
            .insert_predicate(condition);
        refusal(&module);
        module
            .scalars
            .scalar_applications
            .proof_scope
            .pending_evaluation_conditions
            .insert(ProofDeclarationId(1));
        validate(&module).unwrap();
        module.machines[1].contract.requires[0] = at_least(17);
        refusal(&module);
    }

    fn target_arithmetic_module() -> (
        TerminalModule,
        terminal_semantics::SortedValueTypes,
        ProofDeclarationId,
    ) {
        use semantic_vocabulary::{IntegerType, IntegerValue, ObligationId, OperationId, ValueId};
        use terminal_psi::{Operation, OperationKind, OperationResult, ValueDeclaration};

        let caller = MachineId::new(1).unwrap();
        let evaluator = MachineId::new(2).unwrap();
        let mut module = TerminalModule::for_entry(caller);
        module.identities = identity_table(5);
        let mut body = unit_machine(caller);
        let declaration = body.declaration.as_mut().unwrap();
        declaration.semantic_declaration = TerminalIdentityIndex(3);
        declaration.callable = TerminalIdentityIndex(4);
        declaration.result_type = TerminalIdentityIndex(5);
        let owner = ProofDeclarationId(1);
        let scope = &mut module.scalars.scalar_applications.proof_scope;
        scope
            .declarations
            .insert(ProofScopeDeclaration::Callable(declaration.clone()));
        scope.callables.insert(ProofCallableAssociation::Callable {
            declaration: owner,
            callable: TargetMachineCallable::Machine(caller),
        });
        let scalar_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let value = |raw| ValueDeclaration {
            id: ValueId::new(raw).unwrap(),
            scalar_type,
            qualifications: semantic_vocabulary::ScalarQualificationSetId::ZERO,
        };
        let mut evaluation = unit_machine(evaluator);
        evaluation.contract.result = terminal_psi::TerminalMachineResult::Scalar(value(1));
        let application = module
            .scalars
            .scalar_applications
            .insert(ScalarApplication::Evaluate {
                entry: TargetMachineCallable::Machine(evaluator),
                scalar_type,
            })
            .unwrap();
        let operation = |raw, kind| {
            Operation::unsuspended(
                OperationId::new(raw).unwrap(),
                OperationResult::Scalar(value(raw + 1)),
                kind,
            )
        };
        body.blocks[0].operations = vec![
            operation(1, OperationKind::ReadScalarApplication { application }),
            operation(
                2,
                OperationKind::IntegerConstant {
                    value: IntegerValue::Unsigned(5),
                },
            ),
            operation(
                3,
                OperationKind::ExactIntegerSubtract {
                    left: value(2).id,
                    right: value(3).id,
                    obligation: ObligationId::new(1).unwrap(),
                },
            ),
        ];
        module.machines.extend([body, evaluation]);
        let types = terminal_semantics::SortedValueTypes::new(
            (2..=4).map(|raw| (value(raw).id, scalar_type)).collect(),
        )
        .unwrap();
        (module, types, owner)
    }

    #[test]
    fn ground_target_arithmetic_replays_its_exact_range() {
        use semantic_vocabulary::IntegerValue;
        use terminal_psi::OperationKind;

        let (mut module, types, owner) = target_arithmetic_module();
        let refusal = |module: &TerminalModule| {
            assert!(matches!(
                validate(module),
                Err(CodecError::MalformedStructuralFoundation(
                    "arithmetic operation lost its exact pending target range"
                )),
            ))
        };
        refusal(&module);
        let [range]: [terminal_semantics::TargetScalarRange; 1] =
            terminal_semantics::target_scalar_ranges(&module, &module.machines[0], &types)
                .unwrap()
                .try_into()
                .unwrap();
        range
            .retain(&mut module.scalars.scalar_applications.conditions)
            .unwrap();
        refusal(&module);
        module
            .scalars
            .scalar_applications
            .proof_scope
            .pending_evaluation_conditions
            .insert(owner);
        validate(&module).unwrap();
        module.machines[0].blocks[0].operations[1].kind = OperationKind::IntegerConstant {
            value: IntegerValue::Unsigned(6),
        };
        refusal(&module);
    }

    #[test]
    fn a_return_requires_its_own_target_result_condition() {
        use semantic_vocabulary::{
            EdgeId, IntegerValue, ObligationId, Proposition, ScalarConditionRole, ScalarTerm,
            ValueId,
        };
        use terminal_psi::{ContractClause, ScalarConditions, TerminalMachineResult, Terminator};

        let (mut module, types, owner) = target_arithmetic_module();
        let result = *module.machines[1].result.scalar().unwrap();
        let bound = |minimum| {
            Proposition::LessOrEqual(
                ScalarTerm::integer(
                    result.scalar_type.as_integer().unwrap(),
                    IntegerValue::Unsigned(minimum),
                )
                .unwrap(),
                ScalarTerm::value(result.id, result.scalar_type),
            )
        };
        let body = &mut module.machines[0];
        body.contract.result = TerminalMachineResult::Scalar(result);
        body.contract.ensures.push(ContractClause {
            obligation: ObligationId::new(2).unwrap(),
            proposition: bound(5),
        });
        body.blocks[0].terminator = Terminator::Return {
            edge: EdgeId::new(1).unwrap(),
            value: ValueId::new(2).unwrap(),
            cleanup_actions: Vec::new(),
        };
        let [arithmetic, returned]: [_; 2] =
            terminal_semantics::target_scalar_ranges(&module, &module.machines[0], &types)
                .unwrap()
                .try_into()
                .unwrap();
        assert!(arithmetic.return_edge.is_none());
        assert_eq!(returned.return_edge, Some(EdgeId::new(1).unwrap()));
        let application = &mut module.scalars.scalar_applications;
        application
            .proof_scope
            .pending_evaluation_conditions
            .insert(owner);
        arithmetic.retain(&mut application.conditions).unwrap();
        let refused = |module: &TerminalModule| {
            assert!(matches!(
                validate(module),
                Err(CodecError::MalformedStructuralFoundation(
                    "normal return lost its exact pending target range"
                ))
            ));
        };
        refused(&module);

        let mut captured = ScalarConditions::default();
        returned.retain(&mut captured).unwrap();
        let condition = &captured.ranges()[0];
        let ScalarRangeCondition::Range {
            subject,
            requirement,
            ..
        } = condition
        else {
            unreachable!()
        };
        module
            .scalars
            .scalar_applications
            .conditions
            .retain_range(
                *subject,
                ScalarConditionRole::Prerequisite,
                requirement.clone(),
                captured.steps(condition).unwrap().to_vec(),
            )
            .unwrap();
        refused(&module);

        returned
            .retain(&mut module.scalars.scalar_applications.conditions)
            .unwrap();
        validate(&module).unwrap();
        module.machines[0].contract.ensures[0].proposition = bound(6);
        refused(&module);
    }

    #[test]
    fn proof_scope_refuses_swapped_same_nominal_callable_descriptions() {
        let first = MachineId::new(1).unwrap();
        let second = MachineId::new(2).unwrap();
        let mut module = TerminalModule::for_entry(first);
        module.identities = identity_table(10);
        for (position, machine) in [(1, first), (2, second)] {
            let mut body = unit_machine(machine);
            let declaration = body.declaration.as_mut().unwrap();
            declaration.semantic_declaration = TerminalIdentityIndex(3);
            declaration.callable = TerminalIdentityIndex(4);
            declaration.result_type = TerminalIdentityIndex(5);
            declaration.specialization = Some(terminal_psi::CheckedMachineSpecialization {
                template_entry: declaration.state.clone(),
                template: declaration.machine.clone(),
                template_callable: declaration.callable,
                template_semantic_declaration: declaration.semantic_declaration,
                commitment: [position as u8; 32],
                capture: None,
            });
            module
                .scalars
                .scalar_applications
                .proof_scope
                .declarations
                .insert(ProofScopeDeclaration::Callable(declaration.clone()));
            module
                .scalars
                .scalar_applications
                .proof_scope
                .callables
                .insert(ProofCallableAssociation::Callable {
                    declaration: ProofDeclarationId(position),
                    callable: TargetMachineCallable::Machine(machine),
                });
            module.machines.push(body);
        }
        validate(&module).unwrap();
        module
            .scalars
            .scalar_applications
            .proof_scope
            .callables
            .for_each_mut(|_, row| {
                if let ProofCallableAssociation::Callable { declaration, .. } = row {
                    declaration.0 = 3 - declaration.0;
                }
            });
        assert!(matches!(
            validate(&module),
            Err(CodecError::MalformedStructuralFoundation(
                "proof scope callable differs from its emitted declaration"
            ))
        ));
    }

    #[test]
    fn proof_scope_refuses_swapped_operator_associations_without_machine_descriptions() {
        let mut module = TerminalModule::for_entry(MachineId::new(1).unwrap());
        let mut identities = terminal_psi::TerminalIdentityTableBuilder::default();
        let overload = identities.intern("operator::choose(u64,u64)->u64");
        let owner =
            terminal_psi::NominalDeclarationIdentity::new(identities.intern("package::choose"));
        let other_owner =
            terminal_psi::NominalDeclarationIdentity::new(identities.intern("other::choose"));
        module.identities = identities.build();
        let boundary = terminal_psi::BoundaryMachineDeclaration {
            id: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
            declaration: None,
            numeric_intrinsic: None,
            role: terminal_psi::BoundaryDeclarationRole::Callable,
            kind: terminal_psi::BoundaryRequirementKind::Operator,
            completion: terminal_psi::BoundaryCompletion::NormalReturn,
            unconditional_termination: false,
            identity: overload,
            owner: owner.clone(),
            attachment: None,
            parameter_order: Vec::new(),
            scalar_parameters: Vec::new(),
            crash_routes: Vec::new(),
            structural_parameters: Vec::new(),
            result: terminal_psi::BoundaryMachineResult::Unit,
            requires: Vec::new(),
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            normal_qualifications: Vec::new(),
            scalar_domain_requirements: Vec::new(),
            scalar_requires: Vec::new(),
            scalar_ensures: Vec::new(),
            result_reference_regions: Vec::new(),
            result_lifetimes: None,
            reference_outputs: Vec::new(),
            program_local_root_introductions: Vec::new(),
            content_guarantees: Vec::new(),
            fixed_service_reach: Vec::new(),
            service_reach_is_installation_bound: false,
            owning_service: None,
            published_synchronous_entries: Vec::new(),
            published_service_ceiling: Vec::new(),
        };
        module.interfaces.boundary_machines.push(boundary);
        let description = |owner, overload: &str| {
            ProofScopeDeclaration::Operator(
                terminal_psi::BoundaryOperatorRequirement::new(owner, overload.into(), None)
                    .unwrap(),
            )
        };
        let scope = &mut module.scalars.scalar_applications.proof_scope;
        for row in [
            description(owner.clone(), "operator::choose(u64,u64)->u64"),
            description(other_owner, "operator::choose(u64,u64)->u64"),
            description(owner, "operator::choose(u32,u32)->u32"),
            ProofScopeDeclaration::Nominal(overload),
        ] {
            scope.declarations.insert(row);
        }
        let association = scope.callables.insert(ProofCallableAssociation::Callable {
            declaration: ProofDeclarationId(1),
            callable: TargetMachineCallable::Boundary(module.interfaces.boundary_machines[0].id),
        });
        validate(&module).unwrap();
        for owner in 2..=4 {
            let ProofCallableAssociation::Callable { declaration, .. } = module
                .scalars
                .scalar_applications
                .proof_scope
                .callables
                .get_mut(association)
            else {
                unreachable!()
            };
            *declaration = ProofDeclarationId(owner);
            assert!(
                validate(&module).is_err(),
                "wrong owner/overload or nominal fallback {owner}"
            );
        }
    }
}
