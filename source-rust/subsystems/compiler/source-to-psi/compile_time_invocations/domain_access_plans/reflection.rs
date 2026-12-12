//! Bind the policy's argument and returned issuers to the domain's actual typed source.

use crate::compile_time_invocations::BuildTimeValue;
use crate::source_state::TypedTrees;
use crate::source_state::expression::{ExpressionHandle, ExpressionNode};
use crate::source_state::references::StaticArgumentCall;
use language_core::core_vocabulary::{CoreVocabulary, ReflectionDeclaration};
use schema_reflection::{CallableDescription, SemanticSchemaGraph};
use source_declarations::DomainEstablishmentRoute;
use symbols::SymbolHandle;

/// The data the core reflection vocabulary names `which`.
pub(super) fn core_reflection_data(
    typed: &TypedTrees,
    which: ReflectionDeclaration,
) -> Option<SymbolHandle> {
    typed
        .data_definitions()
        .iter()
        .find(|data| typed.core_vocabulary(data.symbol) == Some(CoreVocabulary::Reflection(which)))
        .map(|data| data.symbol)
}

/// The canonical record identity of the core `TypeSchema` declaration.
pub(super) fn type_schema_identity(
    typed: &TypedTrees,
    schema_type: SymbolHandle,
) -> Option<String> {
    typed
        .normalized_nominal_type_identity(schema_type)
        .and_then(|identity| typed.type_identity_text(identity))
        .filter(|identity| !identity.is_empty())
}

/// The `TypeSchema` of the domain's subject, asked for by the domain's
/// author: the same graph `reflect::schema::<Subject>()` returns there.
pub(super) fn subject_schema(
    typed: &TypedTrees,
    definition: &crate::source_state::domain::DomainDefinition,
    schema_identity: Option<&str>,
) -> Result<(SemanticSchemaGraph, BuildTimeValue, Vec<u8>), String> {
    let subject = typed
        .data_application_definition(definition.target_type)
        .map(|data| data.symbol)
        .map_or_else(
            || {
                crate::source_state::reflection::construction::schema_subject_symbol(
                    typed,
                    definition.target_type,
                )
            },
            Ok,
        )?;
    let graph =
        crate::source_state::reflection::construction::construct_semantic_schema_graph_for_type(
            typed,
            definition.target_type,
            crate::source_state::reflection::construction::SchemaQuery::Authored(definition.symbol),
        )?;
    let revision =
        crate::source_state::reflection::construction::schema_subject_revision(typed, subject)?;
    // Ordinary result snapshots use the canonical record identity, not its
    // short source name. Construct the input with that same identity so the
    // complete returned value can be compared without discarding its type.
    let schema_identity = schema_identity
        .ok_or("internal compiler error: core TypeSchema is missing its record identity")?;
    let schema = BuildTimeValue::Struct {
        type_name: schema_identity.to_owned(),
        fields: vec![(
            "storage".to_owned(),
            BuildTimeValue::Text(graph.runtime_image()),
        )],
    };
    Ok((graph, schema, revision))
}

/// One description a `reflect::callable(..)` query of this program returns,
/// with the route it names.
pub(super) struct Description {
    scope: Option<source_provenance::DependencyScope>,
    route: DomainEstablishmentRoute,
    callable: CallableDescription,
}

pub(super) fn symbol_dependency_scope(
    typed: &TypedTrees,
    symbol: SymbolHandle,
) -> Option<source_provenance::DependencyScope> {
    typed
        .symbols
        .symbol_provenance_source_span(symbol)
        .and_then(|span| typed.symbols.source_file(span))
        .map(|file| file.dependency_scope)
}

/// Scans `typed.expression_table` starting at `start_arena_index` and collects
/// expression handles calling any symbol in `callable_targets`, returning the
/// discovered sites and the next arena index to scan in subsequent rounds.
pub(super) fn collect_callable_sites_from(
    typed: &TypedTrees,
    callable_targets: &[SymbolHandle],
    start_arena_index: usize,
) -> (Vec<ExpressionHandle>, usize) {
    if callable_targets.is_empty() {
        return (Vec::new(), start_arena_index);
    }
    let mut sites = Vec::new();
    let mut next_index = start_arena_index;
    for (expression, node) in typed
        .expression_table
        .iter_expressions_from(start_arena_index)
    {
        next_index = next_index.max(expression.arena_index() as usize + 1);
        if let ExpressionNode::Call(call) = node
            && callable_targets.contains(&call.target_symbol)
        {
            sites.push(expression);
        }
    }
    (sites, next_index)
}

fn describe_callable_site(
    typed: &TypedTrees,
    expression: ExpressionHandle,
) -> Result<Option<Description>, String> {
    let Some(call) = typed.expression_table.call_node(expression) else {
        return Ok(None);
    };
    // Read the query as Psi 05 does (`read/reflection.rs`,
    // `declaration_query`): one declaration path as its only argument,
    // described for the call's lexical author.
    if call.authored_machine_application.is_valid()
        && !typed
            .expression_table
            .static_machine_application_is_valid(call.authored_machine_application)
    {
        return Ok(None);
    }
    let [operand] = typed.expression_table.expression_handles(call.arguments) else {
        return Ok(None);
    };
    let Ok(selected) = typed.declaration_operand_from_expression(*operand) else {
        return Ok(None);
    };
    let owner = StaticArgumentCall::Expression(expression, call).lexical_owner(typed);
    let in_scope = typed
        .symbols
        .symbol_provenance_source_span(owner)
        .is_some_and(|author| {
            selected.symbol.is_valid()
                && typed
                    .symbols
                    .source_reference_may_select_symbol(author, selected.symbol)
        });
    if !in_scope {
        return Ok(None);
    }
    // A query Psi 05 would refuse produces no description either.
    let Ok((requirement, identities)) =
        crate::source_state::reflection::construction::callable_description_identity(
            typed, &selected, owner,
        )
    else {
        return Ok(None);
    };
    let route = if requirement {
        let (owner, _) = typed
            .trait_machine_signature(selected.symbol)
            .ok_or("a requirement description lost its trait")?;
        if owner.is_boundary {
            DomainEstablishmentRoute::BoundaryRequirement {
                boundary_trait: owner.symbol,
                requirement: selected.symbol,
            }
        } else {
            DomainEstablishmentRoute::CheckedRequirement {
                trait_definition: owner.symbol,
                requirement: selected.symbol,
            }
        }
    } else {
        let machine = typed
            .machine_by_symbol(selected.symbol)
            .or_else(|| typed.machine_holding_state(selected.symbol))
            .ok_or("a machine description lost its declaration")?;
        DomainEstablishmentRoute::ExactMachine {
            machine: machine.symbol,
        }
    };
    Ok(Some(Description {
        scope: symbol_dependency_scope(typed, selected.symbol),
        route,
        callable: (requirement, identities),
    }))
}

/// Builds descriptions solely for pre-indexed `reflect::callable` expression sites.
pub(super) fn callable_descriptions_for_sites(
    typed: &TypedTrees,
    sites: &[ExpressionHandle],
) -> Result<Vec<Description>, String> {
    let mut descriptions = Vec::with_capacity(sites.len());
    for &expression in sites {
        if let Some(description) = describe_callable_site(typed, expression)? {
            descriptions.push(description);
        }
    }
    Ok(descriptions)
}

/// Every callable description the program's checked `reflect::callable`
/// queries produce. A plan's route is accepted only as one of these: the
/// bytes alone grant nothing (`reflect.omg`, `CallableInfo`).
#[cfg(test)]
#[allow(dead_code)]
pub(super) fn callable_descriptions(typed: &TypedTrees) -> Result<Vec<Description>, String> {
    let callable_targets = super::super::reflect_callable_targets(typed);
    let (sites, _) = collect_callable_sites_from(typed, &callable_targets, 0);
    callable_descriptions_for_sites(typed, &sites)
}

/// The declaration a returned `CallableInfo` names, matched on every byte
/// it carries within the domain's dependency scope (Build vs Product).
pub(super) fn authenticated_route(
    descriptions: &[Description],
    domain_scope: Option<source_provenance::DependencyScope>,
    route: &CallableDescription,
) -> Result<DomainEstablishmentRoute, String> {
    let mut routes = descriptions
        .iter()
        .filter(|description| {
            (domain_scope.is_none()
                || description.scope.is_none()
                || description.scope == domain_scope)
                && &description.callable == route
        })
        .map(|description| description.route);
    let route = routes
        .next()
        .ok_or("a plan route names no callable this program describes")?;
    if routes.any(|other| other != route) {
        return Err("a plan route names more than one declaration".into());
    }
    Ok(route)
}

#[cfg(test)]
mod tests {
    use super::{Description, authenticated_route};
    use schema_reflection::CallableDescription;
    use source_declarations::DomainEstablishmentRoute;
    use source_provenance::DependencyScope;
    use symbols::SymbolHandle;

    fn sample_callable() -> CallableDescription {
        (
            false,
            [
                b"omega::core::device::reserve".to_vec(),
                b"reserve()".to_vec(),
                b"rev-1".to_vec(),
            ],
        )
    }

    fn machine_route(index: u32) -> DomainEstablishmentRoute {
        DomainEstablishmentRoute::ExactMachine {
            machine: SymbolHandle::from_parts(index, 1),
        }
    }

    #[test]
    fn authenticated_route_disambiguates_identical_callables_across_build_and_product_scopes() {
        let callable = sample_callable();
        let build_route = machine_route(1);
        let product_route = machine_route(2);
        let descriptions = [
            Description {
                scope: Some(DependencyScope::Build),
                route: build_route,
                callable: callable.clone(),
            },
            Description {
                scope: Some(DependencyScope::Product),
                route: product_route,
                callable: callable.clone(),
            },
        ];

        assert_eq!(
            authenticated_route(&descriptions, Some(DependencyScope::Build), &callable),
            Ok(build_route)
        );
        assert_eq!(
            authenticated_route(&descriptions, Some(DependencyScope::Product), &callable),
            Ok(product_route)
        );
    }

    #[test]
    fn authenticated_route_rejects_same_scope_ambiguity_and_cross_scope_mismatch() {
        let callable = sample_callable();
        let first_product = machine_route(10);
        let second_product = machine_route(11);
        let build_only = machine_route(12);

        // Negative twin 1: two distinct declarations in the same DependencyScope must refuse.
        let same_scope_ambiguous = [
            Description {
                scope: Some(DependencyScope::Product),
                route: first_product,
                callable: callable.clone(),
            },
            Description {
                scope: Some(DependencyScope::Product),
                route: second_product,
                callable: callable.clone(),
            },
        ];
        assert_eq!(
            authenticated_route(
                &same_scope_ambiguous,
                Some(DependencyScope::Product),
                &callable
            ),
            Err("a plan route names more than one declaration".to_owned())
        );

        // Negative twin 2: a Product domain must not authenticate a Build-only declaration.
        let build_only_descriptions = [Description {
            scope: Some(DependencyScope::Build),
            route: build_only,
            callable: callable.clone(),
        }];
        assert_eq!(
            authenticated_route(
                &build_only_descriptions,
                Some(DependencyScope::Product),
                &callable
            ),
            Err("a plan route names no callable this program describes".to_owned())
        );

        // Negative twin 3: an unscoped query still refuses distinct Build + Product declarations.
        let mixed_scopes = [
            Description {
                scope: Some(DependencyScope::Build),
                route: build_only,
                callable: callable.clone(),
            },
            Description {
                scope: Some(DependencyScope::Product),
                route: first_product,
                callable: callable.clone(),
            },
        ];
        assert_eq!(
            authenticated_route(&mixed_scopes, None, &callable),
            Err("a plan route names more than one declaration".to_owned())
        );
    }
}
