use crate::source_state::TypedTrees;
use crate::source_state::declarations::operator::type_matching::closed_const_identity_from_type_reference;
use crate::source_state::type_identity::TypeIdentityQualification;
use crate::source_state::types::TypeReferenceHandle;
use language_core::operator_spelling::OperatorSpelling;
use symbols::SymbolHandle;

pub fn trait_operator_matches_application(
    program: &TypedTrees,
    trait_definition: &crate::source_state::trait_definition::TraitDefinition,
    requirement: &crate::source_state::signature::StateSignature,
    application: &crate::source_state::ClosedConformanceApplication,
    operand_types: &[Option<TypeReferenceHandle>],
) -> bool {
    if program.state_signature_parameters(requirement).len() != operand_types.len()
        || operand_types.iter().all(Option::is_none)
    {
        return false;
    }
    let Some(bindings) = trait_operator_operand_bindings(
        program,
        &crate::source_state::trait_definition::AppliedTraitScope::abstract_scope(trait_definition),
        requirement,
        operand_types,
    ) else {
        return false;
    };

    if application.trait_definition != trait_definition.symbol || bindings.types.is_empty() {
        return true;
    }
    let binding_identity = |symbol| {
        bindings.types.iter().find_map(|(bound, actual)| {
            (*bound == symbol).then(|| program.normalized_type_identity_text(*actual))
        })
    };
    program
        .trait_type_parameters(trait_definition)
        .iter()
        .zip(&application.trait_arguments)
        .all(|(parameter, expected)| {
            binding_identity(parameter.symbol).is_none_or(|actual| actual == *expected)
        })
}

const STACK_OPERAND_CAPACITY: usize = 4;

pub fn trait_operator_operand_bindings(
    program: &TypedTrees,
    scope: &crate::source_state::trait_definition::AppliedTraitScope<'_>,
    requirement: &crate::source_state::signature::StateSignature,
    operand_types: &[Option<TypeReferenceHandle>],
) -> Option<super::OperatorOperandBindings> {
    let parameters = program.state_signature_parameters(requirement);
    if parameters.len() != operand_types.len() || operand_types.iter().all(Option::is_none) {
        return None;
    }

    let trait_params = program.trait_type_parameters(scope.declaration);
    let req_params = program.state_signature_type_parameters(requirement);
    let combined_params;
    let type_parameters = if trait_params.is_empty() {
        req_params
    } else if req_params.is_empty() {
        trait_params
    } else {
        combined_params = trait_params
            .iter()
            .chain(req_params.iter())
            .cloned()
            .collect::<Vec<_>>();
        (&combined_params).into()
    };

    let indexed = matches!(
        requirement.spelling,
        Some(OperatorSpelling::Index | OperatorSpelling::Range)
    );
    let shift_partner_landing = matches!(
        requirement.spelling,
        Some(OperatorSpelling::ShiftLeft | OperatorSpelling::ShiftRight)
    );
    if operand_types.len() <= STACK_OPERAND_CAPACITY {
        let mut operands = [super::OperandType::Unknown; STACK_OPERAND_CAPACITY];
        for (slot, reference) in operands.iter_mut().zip(operand_types.iter().copied()) {
            *slot = super::OperandType::from_reference(reference);
        }
        super::spellings::operand_bindings_for_signature(
            program,
            parameters,
            type_parameters,
            &operands[..operand_types.len()],
            indexed,
            shift_partner_landing,
            Some(scope),
        )
    } else {
        let operands = operand_types
            .iter()
            .copied()
            .map(super::OperandType::from_reference)
            .collect::<Vec<_>>();
        super::spellings::operand_bindings_for_signature(
            program,
            parameters,
            type_parameters,
            &operands,
            indexed,
            shift_partner_landing,
            Some(scope),
        )
    }
}

#[derive(Clone)]
pub struct BoundTraitOperatorMeaning<'program> {
    pub binder: SymbolHandle,
    pub requirement: &'program crate::source_state::signature::StateSignature,
    application: crate::source_state::trait_definition::AppliedTraitScope<'program>,
    operands: super::OperatorOperandBindings,
}

impl BoundTraitOperatorMeaning<'_> {
    pub fn call_arguments(
        &self,
        program: &TypedTrees,
    ) -> Option<Vec<super::ClosedOperatorApplicationArgument>> {
        super::applications::closed_operand_arguments(
            program,
            program.state_signature_type_parameters(self.requirement),
            &self.operands.types,
            &self.operands.constants,
        )
    }

    pub fn result_type(&self, program: &TypedTrees) -> Option<TypeReferenceHandle> {
        program
            .applied_callable_signature(&self.application, self.requirement.symbol)
            .or_else(|| {
                self.application
                    .keeps_declared_signatures(program)
                    .then_some(self.requirement)
            })
            .map(|signature| signature.return_type)
    }
}

pub fn bound_trait_operator_meanings<'program>(
    program: &'program TypedTrees,
    machine_symbol: SymbolHandle,
    spelling: OperatorSpelling,
    operand_types: &[Option<TypeReferenceHandle>],
) -> Vec<BoundTraitOperatorMeaning<'program>> {
    use crate::source_state::trait_definition::{AppliedTraitScope, TraitApplicationArguments};
    if operand_types.iter().all(Option::is_none) {
        return Vec::new();
    }
    let Some(machine) = program.machine_by_own_or_state_symbol(machine_symbol) else {
        return Vec::new();
    };
    if machine.conformance_bounds.is_empty() && machine.type_parameters.is_empty() {
        return Vec::new();
    }
    let bound_scopes = machine.conformance_bounds.iter().filter_map(|bound| {
        let declaration = program.trait_definition_by_symbol(bound.trait_symbol)?;
        let scope = AppliedTraitScope::new(
            program,
            declaration,
            TraitApplicationArguments {
                lexical_owner: machine.symbol,
                enclosing_data_applications: &[],
                arguments: &bound.arguments,
                lifetimes: &bound.lifetime_arguments,
            },
        )?;
        Some((bound.binder, scope))
    });
    let const_scopes = program
        .machine_type_parameters(machine)
        .iter()
        .filter_map(|parameter| {
            let crate::source_state::data::TypeParameterKind::Const { type_reference } =
                parameter.kind
            else {
                return None;
            };
            Some((
                parameter.symbol,
                program.static_record_schema(type_reference, machine.symbol)?,
            ))
        });
    let mut meanings = Vec::new();
    for (binder, scope) in bound_scopes.chain(const_scopes) {
        visit_trait_operator_meanings(
            program,
            &scope,
            spelling,
            operand_types,
            &mut |scope, requirement, operands| {
                if !meanings
                    .iter()
                    .any(|known: &BoundTraitOperatorMeaning<'_>| {
                        known.binder == binder
                            && known.requirement.symbol == requirement.symbol
                            && known.application.same_application(program, scope)
                    })
                {
                    meanings.push(BoundTraitOperatorMeaning {
                        binder,
                        requirement,
                        application: scope.clone(),
                        operands,
                    });
                }
                true
            },
        );
    }
    meanings
}

pub fn trait_scope_operator_meaning_exists(
    program: &TypedTrees,
    trait_definition: &crate::source_state::trait_definition::TraitDefinition,
    spelling: OperatorSpelling,
    operand_types: &[Option<TypeReferenceHandle>],
) -> bool {
    if operand_types.iter().all(Option::is_none) {
        return false;
    }
    let mut found = false;
    visit_trait_operator_meanings(
        program,
        &crate::source_state::trait_definition::AppliedTraitScope::abstract_scope(trait_definition),
        spelling,
        operand_types,
        &mut |_, _, _| {
            found = true;
            false
        },
    );
    found
}

fn visit_trait_operator_meanings<'program>(
    program: &'program TypedTrees,
    scope: &crate::source_state::trait_definition::AppliedTraitScope<'program>,
    spelling: OperatorSpelling,
    operand_types: &[Option<TypeReferenceHandle>],
    visit: &mut impl FnMut(
        &crate::source_state::trait_definition::AppliedTraitScope<'program>,
        &'program crate::source_state::signature::StateSignature,
        super::OperatorOperandBindings,
    ) -> bool,
) {
    let _ = scope.try_visit(program, &mut |scope| {
        let trait_definition = scope.declaration;
        for requirement in program.trait_machine_signatures(trait_definition) {
            if requirement.spelling != Some(spelling) {
                continue;
            }
            let Some(bindings) =
                trait_operator_operand_bindings(program, scope, requirement, operand_types)
            else {
                continue;
            };
            let matches = (bindings.constants.is_empty() && bindings.types.is_empty())
                || program
                    .trait_type_parameters(trait_definition)
                    .iter()
                    .all(|parameter| {
                        if let Some(binding) = bindings
                            .constants
                            .iter()
                            .find(|binding| binding.symbol == parameter.symbol)
                        {
                            let crate::source_state::data::TypeParameterKind::Const {
                                type_reference,
                            } = parameter.kind
                            else {
                                return false;
                            };
                            let supplied = scope.parameter_argument(program, parameter.symbol);
                            return program.contains_type_reference(supplied)
                                && closed_const_identity_from_type_reference(
                                    program,
                                    supplied,
                                    type_reference,
                                )
                                .is_some_and(|expected| expected == binding.value);
                        }
                        bindings
                            .types
                            .iter()
                            .find(|(binder, _)| *binder == parameter.symbol)
                            .is_none_or(|(_, actual)| {
                                program.normalized_type_identity(*actual)
                                    == scope.parameter_identity(
                                        program,
                                        parameter.symbol,
                                        TypeIdentityQualification::Ordinary,
                                    )
                            })
                    });
            if !matches {
                continue;
            }
            if !visit(scope, requirement, bindings) {
                return Err("stop");
            }
        }
        Ok(())
    });
}

#[derive(Debug, Clone, Copy)]
pub struct SelectedTraitOperatorMeaning<'program> {
    pub trait_definition: &'program crate::source_state::trait_definition::TraitDefinition,
    pub requirement: &'program crate::source_state::signature::StateSignature,
    pub application: &'program crate::source_state::ClosedConformanceApplication,
    pub row: &'program crate::source_state::ClosedConformanceRowIdentity,
}

pub fn selected_trait_operator_meanings<'program>(
    program: &'program TypedTrees,
    machine_symbol: SymbolHandle,
    spelling: OperatorSpelling,
    operand_types: &[Option<TypeReferenceHandle>],
) -> Vec<SelectedTraitOperatorMeaning<'program>> {
    if operand_types.iter().all(Option::is_none) {
        return Vec::new();
    }
    let Some(specialization) = program.machine_specialization(machine_symbol) else {
        return Vec::new();
    };

    specialization
        .conformance_applications
        .iter()
        .flat_map(|application| {
            application.rows.iter().filter_map(move |row| {
                let trait_definition = program.trait_definition_by_symbol(row.declaring_trait)?;
                let requirement =
                    program.trait_machine_signature_by_symbol(trait_definition, row.requirement)?;
                (requirement.spelling == Some(spelling)
                    && trait_operator_matches_application(
                        program,
                        trait_definition,
                        requirement,
                        application,
                        operand_types,
                    ))
                .then_some(SelectedTraitOperatorMeaning {
                    trait_definition,
                    requirement,
                    application,
                    row,
                })
            })
        })
        .collect()
}

pub fn selected_trait_operator_meaning_exists(
    program: &TypedTrees,
    machine_symbol: SymbolHandle,
    spelling: OperatorSpelling,
    operand_types: &[Option<TypeReferenceHandle>],
) -> bool {
    if operand_types.iter().all(Option::is_none) {
        return false;
    }
    let Some(specialization) = program.machine_specialization(machine_symbol) else {
        return false;
    };

    specialization
        .conformance_applications
        .iter()
        .any(|application| {
            application.rows.iter().any(|row| {
                let Some(trait_definition) =
                    program.trait_definition_by_symbol(row.declaring_trait)
                else {
                    return false;
                };
                let Some(requirement) =
                    program.trait_machine_signature_by_symbol(trait_definition, row.requirement)
                else {
                    return false;
                };
                requirement.spelling == Some(spelling)
                    && trait_operator_matches_application(
                        program,
                        trait_definition,
                        requirement,
                        application,
                        operand_types,
                    )
            })
        })
}

pub(crate) fn abstract_requirement_may_have_operator_bound(
    program: &TypedTrees,
    owner: SymbolHandle,
    spelling: OperatorSpelling,
) -> bool {
    if !owner.is_valid() {
        return false;
    }
    let parent = program.symbols.get(owner).parent;
    let Some(declaration) = program.trait_definition_by_symbol(parent) else {
        return parent.is_valid() && program.symbols.get(parent).kind == symbols::SymbolKind::Trait;
    };
    let signatures = program.trait_machine_signatures(declaration);
    // A refinement's own clause (`trait Same = Base { machine same ensures
    // ... }`) is a member of the refining trait as surely as a declared one.
    let refined_member = declaration
        .refinement_clauses
        .iter()
        .any(|clause| clause.signature.symbol == owner);
    if signatures.len() != declaration.machines.len()
        || !(refined_member || signatures.iter().any(|signature| signature.symbol == owner))
    {
        return true;
    }
    if declaration.conformance_bounds.is_empty()
        && declaration.requires.is_empty()
        && declaration.refines.is_none()
    {
        return false;
    }
    let mut pending = vec![(declaration.symbol, false)];
    let mut visited = Vec::new();
    while let Some((symbol, through_bound)) = pending.pop() {
        if visited.contains(&(symbol, through_bound)) {
            continue;
        }
        visited.push((symbol, through_bound));
        let Some(declaration) = program.trait_definition_by_symbol(symbol) else {
            return true;
        };
        let requirements = program.trait_requirements(declaration);
        let signatures = program.trait_machine_signatures(declaration);
        if requirements.len() != declaration.requires.len()
            || signatures.len() != declaration.machines.len()
        {
            return true;
        }
        if through_bound
            && signatures
                .iter()
                .any(|requirement| requirement.spelling == Some(spelling))
        {
            return true;
        }
        pending.extend(
            declaration
                .conformance_bounds
                .iter()
                .map(|bound| (bound.trait_symbol, true)),
        );
        pending.extend(
            requirements
                .iter()
                .chain(declaration.refines.iter())
                .map(|parent| (parent.symbol, through_bound)),
        );
    }
    false
}

/// A token-bearing requirement of a non-generic boundary trait names the
/// operator slot its Build-selected provider supplies (expressions.md,
/// "Executable supply"). Like a named call `Trait::member(...)`, the operator
/// selects the requirement itself; provider planning binds the realization.
pub fn boundary_trait_operator_requirements<'program>(
    program: &'program TypedTrees,
    spelling: OperatorSpelling,
    operand_types: &[Option<TypeReferenceHandle>],
    use_site: source_text::SourceSpan,
) -> Vec<&'program crate::source_state::signature::StateSignature> {
    use crate::source_state::trait_definition::AppliedTraitScope;
    if operand_types.iter().all(Option::is_none) {
        return Vec::new();
    }
    let mut results = Vec::new();
    for declaration in program.traits().iter() {
        if !declaration.is_boundary || !declaration.type_parameters.is_empty() {
            continue;
        }
        let mut checked_visibility = false;
        let mut abstract_scope = None;
        for requirement in program.trait_machine_signatures(declaration) {
            if requirement.spelling != Some(spelling)
                || !requirement.type_parameters.is_empty()
                || program.state_signature_parameters(requirement).len() != operand_types.len()
            {
                continue;
            }
            if !checked_visibility {
                if !boundary_trait_visible(program, declaration, use_site) {
                    break;
                }
                checked_visibility = true;
            }
            let scope = abstract_scope
                .get_or_insert_with(|| AppliedTraitScope::abstract_scope(declaration));
            if trait_operator_operand_bindings(program, scope, requirement, operand_types).is_some()
            {
                results.push(requirement);
            }
        }
    }
    results
}

fn boundary_trait_visible(
    program: &TypedTrees,
    declaration: &crate::source_state::trait_definition::TraitDefinition,
    use_site: source_text::SourceSpan,
) -> bool {
    (declaration.is_public
        || program
            .symbols
            .symbol_provenance_source_span(declaration.symbol)
            .is_none_or(|provenance| program.symbols.same_source_package(use_site, provenance)))
        && program
            .symbols
            .source_reference_can_see_symbol(use_site, declaration.symbol)
}
