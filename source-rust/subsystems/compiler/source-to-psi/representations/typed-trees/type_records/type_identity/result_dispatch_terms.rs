use crate::source_state::TypedTrees;
use crate::source_state::type_system::type_identity::NormalizedDomainTerm;
use crate::source_state::type_system::type_identity::constraint_identity::{
    normalized_compiler_domain_identity, normalized_declared_domain_identity,
};
use crate::source_state::type_system::type_identity::identity_context::TypeIdentityContext;
use crate::source_state::types::{
    DomainConstraint, DomainConstraintSubject, TypeConstraintNode, TypeReferenceHandle,
    TypeReferenceNode,
};
use symbols::SymbolHandle;

pub(crate) fn collect_result_dispatch_terms(
    program: &TypedTrees,
    mut type_reference: TypeReferenceHandle,
    terms: &mut Vec<NormalizedDomainTerm>,
    alias_stack: &mut Vec<SymbolHandle>,
) {
    while type_reference.is_valid() {
        match program.type_reference_table.type_reference(type_reference) {
            TypeReferenceNode::Reference { referee, .. } => {
                type_reference = *referee;
            }
            TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => {
                let base_type = *base_type;
                let constraints = *constraints;
                collect_result_dispatch_terms(program, base_type, terms, alias_stack);
                let default_context = TypeIdentityContext::default();
                for constraint in program.type_reference_table.constraints(constraints) {
                    match constraint {
                        TypeConstraintNode::ArithmeticDomain(domain) => {
                            terms.push(NormalizedDomainTerm::Arithmetic(domain.name().to_owned()))
                        }
                        TypeConstraintNode::Domain(domain) => {
                            if domain.subject == DomainConstraintSubject::Declared {
                                collect_declared_result_dispatch_terms(
                                    program,
                                    domain,
                                    terms,
                                    alias_stack,
                                );
                            } else {
                                terms.push(NormalizedDomainTerm::Compiler(
                                    normalized_compiler_domain_identity(
                                        program,
                                        domain,
                                        &default_context,
                                    ),
                                ));
                            }
                        }
                        TypeConstraintNode::Named(_) => {}
                    }
                }
                return;
            }
            TypeReferenceNode::FixedArray { .. }
            | TypeReferenceNode::Slice { .. }
            | TypeReferenceNode::Generic { .. }
            | TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::Callable { .. }
            | TypeReferenceNode::Named { .. }
            | TypeReferenceNode::Unit => return,
        }
    }
}

fn collect_declared_result_dispatch_terms(
    program: &TypedTrees,
    constraint: &DomainConstraint,
    terms: &mut Vec<NormalizedDomainTerm>,
    alias_stack: &mut Vec<SymbolHandle>,
) {
    let definition = constraint
        .symbol
        .is_valid()
        .then(|| program.domain_definition(constraint.symbol));
    if let Some(Some(definition)) = definition {
        if alias_stack.contains(&definition.symbol) {
            return;
        }
        if let Some(alias) = definition.alias.as_ref() {
            alias_stack.push(definition.symbol);
            for constituent in &alias.constituents {
                let Some(constituent_definition) =
                    program.domain_definition(constituent.domain_symbol)
                else {
                    continue;
                };
                let identity = if constituent_definition.type_parameters.is_empty() {
                    constituent_definition.semantic_id
                } else {
                    constituent.semantic_domain
                };
                let constituent_constraint = constituent_definition.applied_constraint(
                    constituent_definition.name.clone(),
                    Vec::new(),
                    identity,
                );
                collect_declared_result_dispatch_terms(
                    program,
                    &constituent_constraint,
                    terms,
                    alias_stack,
                );
            }
            alias_stack.pop();
            return;
        }
        if let Some(parent) = crate::source_state::domain::refinement_parent(program, definition)
            && let Some(parent_definition) = program.domain_definition(parent.domain_symbol)
        {
            alias_stack.push(definition.symbol);
            let parent_identity = if parent.semantic_domain.is_valid() {
                parent.semantic_domain
            } else {
                parent_definition.semantic_id
            };
            let parent_constraint = parent_definition.applied_constraint(
                parent_definition.name.clone(),
                Vec::new(),
                parent_identity,
            );
            collect_declared_result_dispatch_terms(program, &parent_constraint, terms, alias_stack);
            alias_stack.pop();
        }
    }

    // Named predicate domains, indexed applications, core policies, routed
    // domains, access-policy domains, and empty tags all participate in the
    // normalized result-dispatch key (domains.md, "Result-domain overloads").
    terms.push(NormalizedDomainTerm::Declared(
        normalized_declared_domain_identity(program, constraint, &TypeIdentityContext::default()),
    ));
}
