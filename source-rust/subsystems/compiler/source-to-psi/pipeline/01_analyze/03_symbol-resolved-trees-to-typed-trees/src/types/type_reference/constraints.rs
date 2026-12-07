use super::generic_origins::GenericOriginIndex;
use crate::declaration_selection::AuthoredDeclarationSelectionExposure;
use crate::source_resolved as resolved;
use crate::source_resolved::SymbolResolvedTrees;
use crate::source_state as typed;
use crate::tables::{type_constraints, type_references};
use arena::HandleSpan;
use diagnostics::Diagnostic;

pub(crate) fn lower_type_constraint_node_span_from_table(
    source_trees: &SymbolResolvedTrees,
    origins: Option<&GenericOriginIndex>,
    typed_trees: &mut typed::TypedTrees,
    constraints: HandleSpan<resolved::types::TypeConstraintNode>,
    exposure: Option<AuthoredDeclarationSelectionExposure>,
) -> Result<HandleSpan<typed::types::TypeConstraintNode>, Diagnostic> {
    if constraints.is_empty() {
        return Ok(HandleSpan::empty());
    }
    let source_constraints = type_references(source_trees).constraints(constraints);
    let mut lowered = Vec::with_capacity(source_constraints.len());

    for constraint in source_constraints {
        let constraint = match constraint {
            resolved::types::TypeConstraintNode::Named(name) => {
                typed::types::TypeConstraintNode::Named(crate::lowerer::name::lower_name(name))
            }
            resolved::types::TypeConstraintNode::Domain(domain) => {
                let arguments = type_references(source_trees)
                    .type_reference_handles(domain.arguments)
                    .iter()
                    .map(|argument| {
                        super::table::lower_type_reference_handle_from_table_with_context(
                            source_trees,
                            origins,
                            typed_trees,
                            *argument,
                            exposure,
                        )
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                lower_domain_constraint_node(&domain.name, arguments, exposure)
            }

            resolved::types::TypeConstraintNode::ArithmeticDomain(domain) => {
                typed::types::TypeConstraintNode::ArithmeticDomain(*domain)
            }
        };
        lowered.push(constraint);
    }

    Ok(typed_trees.type_reference_table.insert_constraints(lowered))
}

pub(super) fn lower_type_constraint_node_span_with_origins(
    source_trees: &SymbolResolvedTrees,
    origins: Option<&GenericOriginIndex>,
    typed_trees: &mut typed::TypedTrees,
    constraints: HandleSpan<resolved::types::TypeConstraint>,
    exposure: impl Into<Option<AuthoredDeclarationSelectionExposure>>,
) -> Result<HandleSpan<typed::types::TypeConstraintNode>, Diagnostic> {
    if constraints.is_empty() {
        return Ok(HandleSpan::empty());
    }
    let exposure = exposure.into();
    let source_constraints = type_constraints(source_trees).span_or_empty(constraints);
    let mut lowered = Vec::with_capacity(source_constraints.len());

    for constraint in source_constraints {
        lowered.push(lower_type_constraint_node_with_context(
            source_trees,
            origins,
            typed_trees,
            constraint,
            exposure,
        )?);
    }

    Ok(typed_trees.type_reference_table.insert_constraints(lowered))
}

fn lower_domain_constraint_node(
    domain_name: &resolved::name::DiagnosticName,
    arguments: Vec<typed::types::TypeReferenceHandle>,
    exposure: Option<AuthoredDeclarationSelectionExposure>,
) -> typed::types::TypeConstraintNode {
    let name = crate::lowerer::name::lower_name(domain_name);
    typed::types::TypeConstraintNode::Domain(typed::types::DomainConstraint {
        subject: classify_domain_constraint_subject(name.as_str(), arguments.len()),
        name,
        arguments,
        source_selection: domain_name.is_source_backed().then(|| {
            typed::types::DomainConstraintSource {
                source_span: domain_name.source_span(),
                authored_exposure: exposure,
            }
        }),
        ..Default::default()
    })
}

fn lower_type_constraint_node_with_context(
    source_trees: &SymbolResolvedTrees,
    origins: Option<&GenericOriginIndex>,
    typed_trees: &mut typed::TypedTrees,
    constraint: &resolved::types::TypeConstraint,
    exposure: Option<AuthoredDeclarationSelectionExposure>,
) -> Result<typed::types::TypeConstraintNode, Diagnostic> {
    match constraint {
        resolved::types::TypeConstraint::Named(name) => Ok(
            typed::types::TypeConstraintNode::Named(crate::lowerer::name::lower_name(name)),
        ),
        resolved::types::TypeConstraint::Domain(domain) => {
            let arguments = source_trees
                .tables
                .declarations
                .child_type_references
                .span_or_empty(domain.arguments)
                .iter()
                .map(|argument| {
                    crate::types::type_reference::lower_type_reference_into_trees_with_origins(
                        source_trees,
                        origins,
                        typed_trees,
                        argument,
                        exposure,
                    )
                })
                .collect::<Result<Vec<_>, _>>()?;
            Ok(lower_domain_constraint_node(
                &domain.name,
                arguments,
                exposure,
            ))
        }

        resolved::types::TypeConstraint::ArithmeticDomain(domain) => {
            Ok(typed::types::TypeConstraintNode::ArithmeticDomain(*domain))
        }
    }
}

pub(crate) fn classify_domain_constraint_subject(
    name: &str,
    argument_count: usize,
) -> typed::types::DomainConstraintSubject {
    use typed::types::{DomainConstraintSubject, OmegaLayoutGrammar, ValueDomain};

    if argument_count == 0
        && let Some(domain) = ValueDomain::from_name(name)
    {
        return DomainConstraintSubject::Value(domain);
    }
    if name == "OmegaLayout" && argument_count == 1 {
        return DomainConstraintSubject::OmegaLayout {
            grammar: OmegaLayoutGrammar::Derived,
        };
    }
    DomainConstraintSubject::Declared
}
