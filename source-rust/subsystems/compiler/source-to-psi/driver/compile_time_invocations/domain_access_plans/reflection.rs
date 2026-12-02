//! Bind the policy's argument and returned issuers to the domain's actual typed source.

use crate::compile_time_invocations::BuildTimeValue;
use crate::source_state::TypedTrees;
use crate::source_state::expression::ExpressionNode;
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

/// The `TypeSchema` of the domain's subject, asked for by the domain's
/// author: the same graph `reflect::schema::<Subject>()` returns there.
pub(super) fn subject_schema(
    typed: &TypedTrees,
    definition: &crate::source_state::domain::DomainDefinition,
    schema_type: SymbolHandle,
) -> Result<(SemanticSchemaGraph, BuildTimeValue, Vec<u8>), String> {
    let (subject, graph) = if !typed.data_application_is_closed(definition.target_type)
        && let Some(data) = typed.data_application_definition(definition.target_type)
    {
        let graph =
            crate::source_state::reflection::construction::construct_semantic_schema_graph_for_type(
                typed,
                definition.target_type,
                crate::source_state::reflection::construction::SchemaQuery::Authored(
                    definition.symbol,
                ),
            )?;
        (data.symbol, graph)
    } else {
        let subject = crate::source_state::reflection::construction::schema_subject_symbol(
            typed,
            definition.target_type,
        )?;
        let authority = crate::source_state::reflection::construction::schema_query_authority(
            typed,
            definition.symbol,
            subject,
        )?;
        let graph =
            crate::source_state::reflection::construction::construct_semantic_schema_graph_for_type(
                typed,
                definition.target_type,
                authority,
            )?;
        (subject, graph)
    };
    let revision =
        crate::source_state::reflection::construction::schema_subject_revision(typed, subject)?;
    // Ordinary result snapshots use the canonical record identity, not its
    // short source name. Construct the input with that same identity so the
    // complete returned value can be compared without discarding its type.
    let schema_identity = typed
        .normalized_nominal_type_identity(schema_type)
        .and_then(|identity| typed.type_identity_text(identity))
        .filter(|identity| !identity.is_empty())
        .ok_or("the core TypeSchema has no canonical record identity")?;
    let schema = BuildTimeValue::Struct {
        type_name: schema_identity,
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
    owner: SymbolHandle,
    route: DomainEstablishmentRoute,
    callable: CallableDescription,
}

/// Every callable description the program's checked `reflect::callable`
/// queries produce. A plan's route is accepted only as one of these: the
/// bytes alone grant nothing (`reflect.omg`, `CallableInfo`).
pub(super) fn callable_descriptions(typed: &TypedTrees) -> Result<Vec<Description>, String> {
    let mut descriptions: Vec<Description> = Vec::new();
    for (expression, node) in typed.expression_table.iter_expressions() {
        let ExpressionNode::Call(call) = node else {
            continue;
        };
        let query = typed
            .machine_by_symbol(call.target_symbol)
            .or_else(|| typed.machine_holding_state(call.target_symbol));
        if !query.is_some_and(|query| {
            typed.core_vocabulary(query.symbol)
                == Some(CoreVocabulary::Reflection(ReflectionDeclaration::Callable))
        }) {
            continue;
        }
        // Read the query as Psi 05 does (`read/reflection.rs`,
        // `declaration_query`): one declaration path as its only argument,
        // described for the call's lexical author.
        if call.authored_machine_application.is_valid()
            && !typed
                .expression_table
                .static_machine_application_is_valid(call.authored_machine_application)
        {
            continue;
        }
        let [operand] = typed.expression_table.expression_handles(call.arguments) else {
            continue;
        };
        let Ok(selected) = typed.declaration_operand_from_expression(*operand) else {
            continue;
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
        // A query Psi 05 would refuse produces no description either.
        let Ok((requirement, identities)) =
            crate::source_state::reflection::construction::callable_description_identity(
                typed, &selected, owner,
            )
        else {
            continue;
        };
        if !in_scope {
            continue;
        }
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
        descriptions.push(Description {
            owner,
            route,
            callable: (requirement, identities),
        });
    }
    Ok(descriptions)
}

/// The declaration a returned `CallableInfo` names, matched on every byte
/// it carries. When the same toolchain source is admitted in separate scopes
/// (such as Build and Application), narrow matching descriptions to the
/// declaration visible to the requesting domain or its access policy.
pub(super) fn authenticated_route(
    typed: &TypedTrees,
    domain: SymbolHandle,
    plan_machine: SymbolHandle,
    descriptions: &[Description],
    target: &CallableDescription,
) -> Result<DomainEstablishmentRoute, String> {
    let matches: Vec<&Description> = descriptions
        .iter()
        .filter(|description| &description.callable == target)
        .collect();
    if matches.is_empty() {
        return Err("a plan route names no callable this program describes".into());
    }
    let unique = |candidates: &[&Description]| -> Option<DomainEstablishmentRoute> {
        let first = candidates.first()?.route;
        candidates.iter().all(|c| c.route == first).then_some(first)
    };
    if let Some(route) = unique(&matches) {
        return Ok(route);
    }
    let owned: Vec<&Description> = matches
        .iter()
        .copied()
        .filter(|description| description.owner == domain || description.owner == plan_machine)
        .collect();
    if let Some(route) = unique(&owned) {
        return Ok(route);
    }
    let visible_to = |author: SymbolHandle| -> Vec<&Description> {
        let Some(span) = typed.symbols.symbol_provenance_source_span(author) else {
            return Vec::new();
        };
        matches
            .iter()
            .copied()
            .filter(|description| {
                let target_symbol = match description.route {
                    DomainEstablishmentRoute::BoundaryRequirement { requirement, .. }
                    | DomainEstablishmentRoute::CheckedRequirement { requirement, .. } => {
                        requirement
                    }
                    DomainEstablishmentRoute::ExactMachine { machine } => machine,
                };
                typed
                    .symbols
                    .source_reference_may_select_symbol(span, target_symbol)
            })
            .collect()
    };
    if let Some(route) = unique(&visible_to(domain)).or_else(|| unique(&visible_to(plan_machine))) {
        return Ok(route);
    }
    Err("a plan route names more than one declaration".into())
}
