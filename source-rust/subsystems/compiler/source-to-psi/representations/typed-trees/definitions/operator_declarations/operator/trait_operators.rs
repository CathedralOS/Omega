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
    let Some(bindings) = trait_operator_operand_bindings(
        program,
        &crate::source_state::trait_definition::AppliedTraitScope::abstract_scope(trait_definition),
        requirement,
        operand_types,
    ) else {
        return false;
    };

    let binding_identity = |symbol| {
        bindings.types.iter().find_map(|(bound, actual)| {
            (*bound == symbol).then(|| program.normalized_type_identity_text(*actual))
        })
    };
    application.trait_definition != trait_definition.symbol
        || program
            .trait_type_parameters(trait_definition)
            .iter()
            .zip(&application.trait_arguments)
            .all(|(parameter, expected)| {
                binding_identity(parameter.symbol).is_none_or(|actual| actual == *expected)
            })
}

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

    let type_parameters = program
        .trait_type_parameters(scope.declaration)
        .iter()
        .chain(program.state_signature_type_parameters(requirement))
        .cloned()
        .collect::<Vec<_>>();
    let operands = operand_types
        .iter()
        .copied()
        .map(super::OperandType::from_reference)
        .collect::<Vec<_>>();
    let indexed = matches!(
        requirement.spelling,
        Some(OperatorSpelling::Index | OperatorSpelling::Range)
    );
    let shift_partner_landing = matches!(
        requirement.spelling,
        Some(OperatorSpelling::ShiftLeft | OperatorSpelling::ShiftRight)
    );
    super::spellings::operand_bindings_for_signature(
        program,
        parameters,
        (&type_parameters).into(),
        &operands,
        indexed,
        shift_partner_landing,
        Some(scope),
    )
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
    let mut found = false;
    visit_trait_operator_meanings(
        program,
        &crate::source_state::trait_definition::AppliedTraitScope::abstract_scope(trait_definition),
        spelling,
        operand_types,
        &mut |_, _, _| found = true,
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
    ),
) {
    scope.visit(program, &mut |scope| {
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
            let matches = program
                .trait_type_parameters(trait_definition)
                .iter()
                .all(|parameter| {
                    if let Some(binding) = bindings
                        .constants
                        .iter()
                        .find(|binding| binding.symbol == parameter.symbol)
                    {
                        let crate::source_state::data::TypeParameterKind::Const { type_reference } =
                            parameter.kind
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
            visit(scope, requirement, bindings);
        }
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
    program
        .traits()
        .iter()
        .filter(|declaration| {
            declaration.is_boundary
                && program.trait_type_parameters(declaration).is_empty()
                && program
                    .trait_machine_signatures(declaration)
                    .iter()
                    .any(|requirement| {
                        requirement.spelling == Some(spelling)
                            && program
                                .state_signature_type_parameters(requirement)
                                .is_empty()
                    })
                && boundary_trait_visible(program, declaration, use_site)
        })
        .flat_map(|declaration| {
            program
                .trait_machine_signatures(declaration)
                .iter()
                .filter(move |requirement| {
                    requirement.spelling == Some(spelling)
                        && program
                            .state_signature_type_parameters(requirement)
                            .is_empty()
                        && trait_operator_operand_bindings(
                            program,
                            &AppliedTraitScope::abstract_scope(declaration),
                            requirement,
                            operand_types,
                        )
                        .is_some()
                })
        })
        .collect()
}

fn boundary_trait_visible(
    program: &TypedTrees,
    declaration: &crate::source_state::trait_definition::TraitDefinition,
    use_site: source_text::SourceSpan,
) -> bool {
    let provenance = program
        .symbols
        .symbol_provenance_source_span(declaration.symbol);
    (declaration.is_public
        || provenance
            .is_none_or(|provenance| program.symbols.same_source_package(use_site, provenance)))
        && program
            .symbols
            .source_reference_can_see_symbol(use_site, declaration.symbol)
}
