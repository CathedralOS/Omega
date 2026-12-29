// Validates canonical membership rosters, contract/boundary headers, and independent domain predicate retention, and seeds machine entry facts.

use super::*;

pub(super) fn boundary_binding(
    machine: Option<MachineId>,
    boundary: &terminal_psi::BoundaryMachineDeclaration,
) -> Judged<SubjectBinding> {
    Ok(match &boundary.result {
        terminal_psi::BoundaryMachineResult::Unit => SubjectBinding::Unit,
        terminal_psi::BoundaryMachineResult::Scalar(value) => {
            let formal = boundary
                .scalar_contract_result()
                .map(|result| result.id)
                .ok_or_else(|| {
                    unavailable(machine, "boundary membership result identity overflow")
                })?;
            SubjectBinding::Scalar {
                formal,
                carrier: value.scalar_type,
                actual: formal,
            }
        }
        terminal_psi::BoundaryMachineResult::Structural(value) => {
            let formal = boundary
                .structural_contract_result()
                .map(|(place, _)| place)
                .ok_or_else(|| {
                    unavailable(
                        machine,
                        "boundary membership result place identity overflow",
                    )
                })?;
            SubjectBinding::Structural {
                formal,
                carrier: value.structural_type,
                actual: DescriptorLocation::whole(formal),
            }
        }
    })
}

pub(super) fn validate_roster(
    machine: Option<MachineId>,
    rows: &[RuntimeDomainMembership],
) -> Judged<()> {
    if rows.windows(2).any(|pair| pair[0] >= pair[1]) {
        return Err(unavailable(
            machine,
            "routed membership roster is not canonical",
        ));
    }
    Ok(())
}

pub(super) fn validate_boundary_headers(
    module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
) -> Judged<()> {
    let diagnostic = None;
    for boundary in &module.interfaces.boundary_machines {
        if boundary.membership_requires.is_empty() && boundary.membership_ensures.is_empty() {
            continue;
        }
        let values = if !boundary.membership_requires.is_empty() {
            let values = boundary
                .scalar_contract_parameters()
                .ok_or_else(|| unavailable(None, "input membership lost its boundary formals"))?;
            inputs::validate_header(
                module,
                type_index,
                &values,
                &boundary.structural_parameters,
                &boundary.membership_requires,
                &boundary.scalar_requires,
            )?;
            Some(values)
        } else {
            None
        };
        if boundary.membership_ensures.is_empty() {
            continue;
        }
        let values = match values {
            Some(values) => values,
            None => boundary
                .scalar_contract_parameters()
                .ok_or_else(|| unavailable(None, "normal membership lost its boundary formals"))?,
        };
        NormalSubjects {
            values: &values,
            places: &boundary.structural_parameters,
            result: boundary_binding(diagnostic, boundary)?,
        }
        .validate(
            module,
            type_index,
            diagnostic,
            &boundary.membership_ensures,
            boundary.scalar_ensures.iter(),
        )?;
    }
    Ok(())
}

/// A routed domain retains each predicate as an ordinary clause on the same subject.
pub(super) fn validate_predicates<'a>(
    module: &TerminalModule,
    machine: Option<MachineId>,
    binding: &SubjectBinding,
    memberships: &[RuntimeDomainMembership],
    clauses: impl Clone + Iterator<Item = &'a semantic_vocabulary::Proposition>,
) -> Judged<()> {
    for row in memberships {
        let promised = match row {
            RuntimeDomainMembership::Scalar { domain, .. } => Domain::Scalar(*domain),
            RuntimeDomainMembership::Structural { domain, .. } => Domain::Structural(*domain),
        };
        let required = required_domains(module, promised).ok_or_else(|| {
            unavailable(
                machine,
                "membership contract lost its complete domain requirements",
            )
        })?;
        for domain in required {
            let predicate = match (row, domain) {
                (RuntimeDomainMembership::Scalar { subject, .. }, Domain::Scalar(domain)) => {
                    let domain = crate::scalar_qualifications::scalar_domain(module, domain)
                        .ok_or_else(|| {
                            unavailable(machine, "membership contract lost its scalar domain")
                        })?;
                    domain
                        .predicate
                        .as_ref()
                        .map(|predicate| {
                            crate::substitution::substitute_proposition_values_with(
                                &predicate.proposition,
                                &|id| (id == predicate.subject).then_some(subject),
                            )
                        })
                        .transpose()
                        .map_err(|detail| unavailable(machine, detail))?
                }
                (
                    RuntimeDomainMembership::Structural { root, path, .. },
                    Domain::Structural(domain),
                ) => {
                    let domain = module.structural_domain(domain).ok_or_else(|| {
                        unavailable(machine, "membership contract lost its structural domain")
                    })?;
                    let replacement = (*root, path.clone());
                    let SubjectBinding::Structural { carrier, .. } = binding else {
                        return Err(unavailable(
                            machine,
                            "structural predicate has no subject carrier",
                        ));
                    };
                    domain
                        .predicate
                        .as_ref()
                        .map(|predicate| {
                            crate::substitution::substitute_result_place(
                                module,
                                *carrier,
                                &predicate.proposition,
                                predicate.subject,
                                &replacement,
                            )
                        })
                        .transpose()
                        .map_err(|detail| unavailable(machine, detail))?
                }
                _ => {
                    return Err(unavailable(
                        machine,
                        "membership contract changes its domain carrier role",
                    ));
                }
            };
            if let Some(predicate) = predicate
                && !crate::scalar_qualifications::retains_predicate(&predicate, clauses.clone())
                && !retains_predicate_via_clause_equalities(&predicate, clauses.clone())
            {
                return Err(unavailable(
                    machine,
                    "routed membership lost its independent domain predicate",
                ));
            }
        }
    }
    Ok(())
}

// A lowered boundary contract may express a field predicate through an
// equivalent scalar parameter or local paired with exact equality conjuncts
// (`value == result.field` and `P(value)`). Substitute only those proven
// value-to-field equalities from the same clause set; never invent premises.
fn collects_value_field_equalities<'a>(
    clause: &'a semantic_vocabulary::Proposition,
    out: &mut Vec<(ValueId, &'a ScalarTerm)>,
) {
    match clause {
        semantic_vocabulary::Proposition::Conjunction(parts) => {
            for part in parts {
                collects_value_field_equalities(part, out);
            }
        }
        semantic_vocabulary::Proposition::Equal(left, right) => match (left, right) {
            (ScalarTerm::Value { id, .. }, field @ ScalarTerm::IntegerField { .. })
            | (field @ ScalarTerm::IntegerField { .. }, ScalarTerm::Value { id, .. })
            | (ScalarTerm::Value { id, .. }, field @ ScalarTerm::BooleanField { .. })
            | (field @ ScalarTerm::BooleanField { .. }, ScalarTerm::Value { id, .. })
            | (ScalarTerm::Value { id, .. }, field @ ScalarTerm::IeeeFloatField { .. })
            | (field @ ScalarTerm::IeeeFloatField { .. }, ScalarTerm::Value { id, .. })
                if !out.iter().any(|(existing, _)| existing == id) =>
            {
                out.push((*id, field));
            }
            (
                ScalarTerm::DeclarationApplication { .. }
                | ScalarTerm::Application { .. }
                | ScalarTerm::StructuralRead { .. }
                | ScalarTerm::IeeeFloatLiteral(..)
                | ScalarTerm::Value { .. }
                | ScalarTerm::BooleanField { .. }
                | ScalarTerm::IntegerField { .. }
                | ScalarTerm::IeeeFloatField { .. }
                | ScalarTerm::ViewExtent { .. }
                | ScalarTerm::Boolean(..)
                | ScalarTerm::BooleanNot { .. }
                | ScalarTerm::BooleanEqual { .. }
                | ScalarTerm::IntegerEqual { .. }
                | ScalarTerm::IntegerLessThan { .. }
                | ScalarTerm::IntegerLessOrEqual { .. }
                | ScalarTerm::IntegerBitwiseAnd { .. }
                | ScalarTerm::IntegerBitwiseNot { .. }
                | ScalarTerm::IntegerWiden { .. }
                | ScalarTerm::IntegerExactCast { .. }
                | ScalarTerm::IntegerBitwiseOr { .. }
                | ScalarTerm::IntegerBitwiseXor { .. }
                | ScalarTerm::WrappingIntegerShiftLeft { .. }
                | ScalarTerm::WrappingIntegerShiftRight { .. }
                | ScalarTerm::ExactIntegerShiftLeft { .. }
                | ScalarTerm::ExactIntegerShiftRight { .. }
                | ScalarTerm::ExactIntegerAdd { .. }
                | ScalarTerm::ExactIntegerSubtract { .. }
                | ScalarTerm::ExactIntegerMultiply { .. }
                | ScalarTerm::ExactIntegerDivide { .. }
                | ScalarTerm::ExactIntegerRemainder { .. }
                | ScalarTerm::WrappingIntegerDivide { .. }
                | ScalarTerm::WrappingIntegerRemainder { .. }
                | ScalarTerm::SaturatingIntegerDivide { .. }
                | ScalarTerm::SaturatingIntegerRemainder { .. }
                | ScalarTerm::Integer { .. }
                | ScalarTerm::WrappingIntegerAdd { .. }
                | ScalarTerm::SaturatingIntegerAdd { .. }
                | ScalarTerm::WrappingIntegerSubtract { .. }
                | ScalarTerm::SaturatingIntegerSubtract { .. }
                | ScalarTerm::WrappingIntegerMultiply { .. }
                | ScalarTerm::SaturatingIntegerMultiply { .. }
                | ScalarTerm::ByteSequencePredicate { .. }
                | ScalarTerm::WideInteger { .. }
                | ScalarTerm::IeeeFloatBits { .. },
                ScalarTerm::DeclarationApplication { .. }
                | ScalarTerm::Application { .. }
                | ScalarTerm::StructuralRead { .. }
                | ScalarTerm::IeeeFloatLiteral(..)
                | ScalarTerm::Value { .. }
                | ScalarTerm::BooleanField { .. }
                | ScalarTerm::IntegerField { .. }
                | ScalarTerm::IeeeFloatField { .. }
                | ScalarTerm::ViewExtent { .. }
                | ScalarTerm::Boolean(..)
                | ScalarTerm::BooleanNot { .. }
                | ScalarTerm::BooleanEqual { .. }
                | ScalarTerm::IntegerEqual { .. }
                | ScalarTerm::IntegerLessThan { .. }
                | ScalarTerm::IntegerLessOrEqual { .. }
                | ScalarTerm::IntegerBitwiseAnd { .. }
                | ScalarTerm::IntegerBitwiseNot { .. }
                | ScalarTerm::IntegerWiden { .. }
                | ScalarTerm::IntegerExactCast { .. }
                | ScalarTerm::IntegerBitwiseOr { .. }
                | ScalarTerm::IntegerBitwiseXor { .. }
                | ScalarTerm::WrappingIntegerShiftLeft { .. }
                | ScalarTerm::WrappingIntegerShiftRight { .. }
                | ScalarTerm::ExactIntegerShiftLeft { .. }
                | ScalarTerm::ExactIntegerShiftRight { .. }
                | ScalarTerm::ExactIntegerAdd { .. }
                | ScalarTerm::ExactIntegerSubtract { .. }
                | ScalarTerm::ExactIntegerMultiply { .. }
                | ScalarTerm::ExactIntegerDivide { .. }
                | ScalarTerm::ExactIntegerRemainder { .. }
                | ScalarTerm::WrappingIntegerDivide { .. }
                | ScalarTerm::WrappingIntegerRemainder { .. }
                | ScalarTerm::SaturatingIntegerDivide { .. }
                | ScalarTerm::SaturatingIntegerRemainder { .. }
                | ScalarTerm::Integer { .. }
                | ScalarTerm::WrappingIntegerAdd { .. }
                | ScalarTerm::SaturatingIntegerAdd { .. }
                | ScalarTerm::WrappingIntegerSubtract { .. }
                | ScalarTerm::SaturatingIntegerSubtract { .. }
                | ScalarTerm::WrappingIntegerMultiply { .. }
                | ScalarTerm::SaturatingIntegerMultiply { .. }
                | ScalarTerm::ByteSequencePredicate { .. }
                | ScalarTerm::WideInteger { .. }
                | ScalarTerm::IeeeFloatBits { .. },
            ) => {}
        },
        semantic_vocabulary::Proposition::Truth
        | semantic_vocabulary::Proposition::Falsehood
        | semantic_vocabulary::Proposition::Atom(_)
        | semantic_vocabulary::Proposition::CpuSupports(_)
        | semantic_vocabulary::Proposition::LessThan(..)
        | semantic_vocabulary::Proposition::LessOrEqual(..)
        | semantic_vocabulary::Proposition::IntegerMathEqual(..)
        | semantic_vocabulary::Proposition::IntegerMathLessThan(..)
        | semantic_vocabulary::Proposition::IntegerMathLessOrEqual(..)
        | semantic_vocabulary::Proposition::IeeeFloatComparison { .. }
        | semantic_vocabulary::Proposition::ScalarIeeeFloatComparison { .. }
        | semantic_vocabulary::Proposition::StructuralCaseMembership { .. }
        | semantic_vocabulary::Proposition::Disjunction(_)
        | semantic_vocabulary::Proposition::Implication { .. }
        | semantic_vocabulary::Proposition::ContentConservation(_)
        | semantic_vocabulary::Proposition::FloatIntegerConversion(_)
        | semantic_vocabulary::Proposition::IeeeFloatIntegerExact { .. }
        | semantic_vocabulary::Proposition::IntegerIeeeFloatExact { .. }
        | semantic_vocabulary::Proposition::DeclarationIdentity(_)
        | semantic_vocabulary::Proposition::IsMere(_)
        | semantic_vocabulary::Proposition::Squash(_)
        | semantic_vocabulary::Proposition::Boxed(_)
        | semantic_vocabulary::Proposition::Universal { .. }
        | semantic_vocabulary::Proposition::PortWritten { .. }
        | semantic_vocabulary::Proposition::ModelSpecificWritten { .. } => {}
    }
}

pub(super) fn retains_predicate_via_clause_equalities<'a>(
    predicate: &semantic_vocabulary::Proposition,
    clauses: impl Clone + Iterator<Item = &'a semantic_vocabulary::Proposition>,
) -> bool {
    let mut equalities: Vec<(ValueId, &'a ScalarTerm)> = Vec::new();
    for clause in clauses.clone() {
        collects_value_field_equalities(clause, &mut equalities);
    }
    if equalities.is_empty() {
        return false;
    }
    let substituted: Vec<semantic_vocabulary::Proposition> = clauses
        .filter_map(|clause| {
            crate::substitution::substitute_proposition_values_with(clause, &|id| {
                equalities
                    .iter()
                    .find(|(candidate, _)| *candidate == id)
                    .map(|(_, field)| *field)
            })
            .ok()
        })
        .collect();
    crate::scalar_qualifications::retains_predicate(predicate, substituted.iter())
}

pub(super) fn validate_headers(
    module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
) -> Judged<()> {
    validate_boundary_headers(module, type_index)?;
    let machines = module
        .machines
        .iter()
        .map(|machine| (Some(machine.id), &machine.contract, &machine.result));
    let callable = module
        .execution
        .callables
        .contracts
        .iter()
        .map(|contract| (None, &contract.proof, &contract.proof_result));
    let declarations = module
        .execution
        .declaration_contracts
        .iter()
        .map(|contract| {
            (
                contract
                    .selected_application
                    .as_ref()
                    .map(|selection| selection.realization),
                contract,
                &contract.result,
            )
        });
    for (machine, contract, result) in machines.chain(callable).chain(declarations) {
        inputs::validate_contract(module, type_index, contract)?;
        NormalSubjects {
            values: &contract.parameters,
            places: &contract.structural_parameters,
            result: result_binding(result),
        }
        .validate(
            module,
            type_index,
            machine,
            &contract.membership_ensures,
            contract.ensures.iter().map(|clause| &clause.proposition),
        )?;
    }
    Ok(())
}

pub(super) fn seed_entry(
    module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
    machine: &TerminalMachine,
) -> Judged<Vec<Fact>> {
    let mut entry = scalar_declarations(module, &machine.parameters)?;
    entry.extend(parameter_declarations(
        type_index,
        machine.id,
        &machine.structural_parameters,
    )?);
    Ok(entry)
}

pub(super) fn transport_scalar_bindings(
    state: &Facts,
    bindings: &[(ValueId, ScalarTerm)],
) -> Vec<(Fact, Dependencies)> {
    let min_domain = Domain::Scalar(ScalarDomainId::new(1).expect("domain IDs start at one"));
    let mut transported = Vec::new();
    for (destination, source) in bindings {
        let ScalarTerm::Value { id, .. } = source else {
            continue;
        };
        let first = Fact {
            subject: Subject::Value(*id),
            domain: min_domain,
        };
        for (fact, dependencies) in state
            .range_from(&first)
            .iter()
            .take_while(|(fact, _)| fact.subject == Subject::Value(*id))
        {
            transported.push((
                Fact {
                    subject: Subject::Value(*destination),
                    domain: fact.domain,
                },
                dependencies.clone(),
            ));
        }
    }
    transported
}
