// Validates the scalar-application catalog, proof-scope callable/operator associations, and
// pending target-evaluation conditions for layout calls, array extents, and arithmetic ranges.

use crate::codec_error::{CodecError, malformed};
use semantic_vocabulary::{IntegerCarrier, IntegerSign, ScalarType};
use terminal_psi::{
    LayoutMeasurement, ScalarApplication, ScalarConditionSubject, ScalarRangeCondition,
    ScalarRangeObservation, TargetMachineCallable, TerminalModule,
};

pub(crate) fn validate(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    sealed: &[(
        semantic_vocabulary::MachineId,
        semantic_vocabulary::ObligationId,
    )],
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
        let scope_declaration = scope.declaration(*declaration);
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
                    validate_operator_association(module, boundary, scope_declaration)?;
                }
                boundary.declaration.as_ref().map(|row| &row.source)
            }
        };
        if let Some(emitted) = emitted
            && !matches!(scope_declaration, Some(terminal_psi::ProofScopeDeclaration::Callable(retained)) if retained == emitted)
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
    let mut pending: Vec<_> = if module.machines.is_empty() {
        Vec::new()
    } else {
        scope
            .pending_evaluation_conditions
            .iter()
            .map(|(_, owner)| *owner)
            .collect()
    };
    if pending.len() > 1 && !pending.windows(2).all(|pair| pair[0] < pair[1]) {
        if !pending.is_sorted() {
            pending.sort_unstable();
        }
        pending.dedup();
    }
    let has_scalar_app_decls = !module.scalars.scalar_applications.declarations().is_empty();
    for machine in &module.machines {
        for (_, expected) in terminal_semantics::layout_call_conditions_in(analyses, machine)
            .map_err(CodecError::MalformedStructuralFoundation)?
        {
            let ScalarConditionSubject::Declaration(owner) = expected.subject else {
                return malformed("layout call condition has no exact declaration owner");
            };
            let mut matched = 0usize;
            if contains_sorted_pending(&pending, owner) {
                for condition in conditions.predicates() {
                    if *condition == expected {
                        matched += 1;
                        if matched > 1 {
                            break;
                        }
                    }
                }
            }
            if matched != 1 {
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
            if !contains_sorted_pending(&pending, owner)
                || !conditions.predicates().contains(&expected)
            {
                return malformed("array literal lost its exact pending target extent condition");
            }
        }
        if has_scalar_app_decls {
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
                // Stage 06 only retains a target range when ordinary
                // operation safety did not discharge this obligation.
                if sealed
                    .binary_search(&(machine.id, expected.obligation))
                    .is_ok()
                {
                    continue;
                }
                if !contains_sorted_pending(&pending, expected.owner)
                    || !conditions
                        .ranges()
                        .iter()
                        .any(|condition| expected.matches(conditions, condition))
                {
                    return malformed("arithmetic operation lost its exact pending target range");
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

fn contains_sorted_pending<T: Copy + Ord>(values: &[T], target: T) -> bool {
    crate::sorted_lookup::contains_sorted(values, &target)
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
    let demands = &module.interfaces.boundary_application_demands;
    if demands.is_empty() {
        return Ok(());
    }
    let demands_sorted = demands
        .windows(2)
        .all(|pair| pair[0].terminal_operation() < pair[1].terminal_operation());
    for operation in module.operations() {
        if !matches!(operation.kind, terminal_psi::OperationKind::BoundaryCall { boundary: called, .. } if called == boundary.id)
        {
            continue;
        }
        let demand = if demands_sorted {
            crate::sorted_lookup::find_index_by_key(demands, &operation.id, |demand| {
                demand.terminal_operation()
            })
            .map(|index| &demands[index])
        } else {
            demands
                .iter()
                .find(|demand| demand.terminal_operation() == operation.id)
        };
        if let Some(demand) = demand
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
    use crate::semantic_module::entry_tests::{
        identity_table, plain_boundary_machine, plain_value, u64_type, unit_machine,
    };
    use semantic_vocabulary::MachineId;
    use terminal_psi::{
        ProofCallableAssociation, ProofDeclarationId, ProofScopeDeclaration, TerminalIdentityIndex,
    };

    /// Ingress validates against one shared bundle per module.
    fn validate(module: &TerminalModule) -> Result<(), CodecError> {
        super::validate(
            &terminal_semantics::ModuleAnalyses::new(module).unwrap(),
            &[],
        )
    }

    fn register_scoped_machine(
        module: &mut TerminalModule,
        declaration_id: u32,
        machine_id: MachineId,
        specialization_seed: Option<u8>,
    ) -> &mut terminal_psi::TerminalMachine {
        let mut body = unit_machine(machine_id);
        let declaration = body.declaration.as_mut().unwrap();
        declaration.semantic_declaration = TerminalIdentityIndex(3);
        declaration.callable = TerminalIdentityIndex(4);
        declaration.result_type = TerminalIdentityIndex(5);
        if let Some(seed) = specialization_seed {
            declaration.specialization = Some(terminal_psi::CheckedMachineSpecialization {
                template_entry: declaration.state.clone(),
                template: declaration.machine.clone(),
                template_callable: declaration.callable,
                template_semantic_declaration: declaration.semantic_declaration,
                commitment: [seed; 32],
                capture: None,
            });
        }
        let scope = &mut module.scalars.scalar_applications.proof_scope;
        scope
            .declarations
            .insert(ProofScopeDeclaration::Callable(declaration.clone()));
        scope.callables.insert(ProofCallableAssociation::Callable {
            declaration: ProofDeclarationId(declaration_id),
            callable: TargetMachineCallable::Machine(machine_id),
        });
        module.machines.push(body);
        module.machines.last_mut().unwrap()
    }

    #[test]
    fn ground_layout_call_replays_its_exact_pending_condition() {
        use semantic_vocabulary::{
            IntegerType, IntegerValue, ObligationId, OperationId, Proposition, ScalarTerm,
        };
        use terminal_psi::{Operation, OperationKind, OperationResult};

        let caller = MachineId::new(1).unwrap();
        let callee = MachineId::new(2).unwrap();
        let evaluator = MachineId::new(3).unwrap();
        let mut module = TerminalModule::for_entry(caller);
        module.identities = identity_table(5);
        for (position, id) in [(1, caller), (2, callee)] {
            register_scoped_machine(&mut module, position, id, None);
        }
        let integer = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let scalar_type = ScalarType::Integer(integer);
        let mut body = unit_machine(evaluator);
        body.contract.result =
            terminal_psi::TerminalMachineResult::Scalar(plain_value(1, scalar_type));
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
                    arguments: Vec::new().into(),
                    erased_arguments: Vec::new().into(),
                    erased_proof_arguments: Vec::new().into(),
                    structural_arguments: Vec::new().into(),
                    claim_transfers: Vec::new().into(),
                    requirement_obligations: vec![ObligationId::new(1).unwrap()].into(),
                    crash_continuations: Vec::new().into(),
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

    #[test]
    fn ground_target_arithmetic_replays_its_exact_range() {
        use semantic_vocabulary::{IntegerValue, ObligationId, OperationId};
        use terminal_psi::{Operation, OperationKind, OperationResult};

        let caller = MachineId::new(1).unwrap();
        let evaluator = MachineId::new(2).unwrap();
        let mut module = TerminalModule::for_entry(caller);
        module.identities = identity_table(5);
        let owner = ProofDeclarationId(1);
        register_scoped_machine(&mut module, owner.0, caller, None);
        let scalar_type = u64_type();
        let value = |raw| plain_value(raw, scalar_type);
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
        module.machines[0].blocks[0].operations = vec![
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
        ]
        .into();
        module.machines.push(evaluation);
        let refusal = |module: &TerminalModule| {
            assert!(matches!(
                validate(module),
                Err(CodecError::MalformedStructuralFoundation(
                    "arithmetic operation lost its exact pending target range"
                )),
            ))
        };
        refusal(&module);
        let analyses = terminal_semantics::ModuleAnalyses::new(&module).unwrap();
        let obligation = ObligationId::new(1).unwrap();
        super::validate(&analyses, &[(caller, obligation)]).unwrap();
        for wrong in [
            (evaluator, obligation),
            (caller, ObligationId::new(2).unwrap()),
        ] {
            assert!(super::validate(&analyses, &[wrong]).is_err());
        }
        let types = terminal_semantics::SortedValueTypes::new(
            (2..=4).map(|raw| (value(raw).id, scalar_type)).collect(),
        )
        .unwrap();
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
    fn proof_scope_refuses_swapped_same_nominal_callable_descriptions() {
        let first = MachineId::new(1).unwrap();
        let second = MachineId::new(2).unwrap();
        let mut module = TerminalModule::for_entry(first);
        module.identities = identity_table(10);
        for (position, machine) in [(1, first), (2, second)] {
            register_scoped_machine(&mut module, position, machine, Some(position as u8));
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
        let mut boundary = plain_boundary_machine(1, overload.0);
        boundary.kind = terminal_psi::BoundaryRequirementKind::Operator;
        boundary.owner = owner.clone();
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
