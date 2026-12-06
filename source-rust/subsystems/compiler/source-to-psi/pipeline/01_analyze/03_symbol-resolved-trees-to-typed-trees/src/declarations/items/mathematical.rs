use crate::expressions::expression::lower_expression_handle;
use crate::lowerer::Lowerer;
use crate::lowerer::name::lower_name;
use crate::signatures::type_parameters::lower_type_parameters;
use crate::source_resolved as resolved;
use crate::source_state as typed;
use crate::tables::{expression_table_mut, resolved_expressions};
use crate::types::type_reference::lower_type_reference_into_table;
use diagnostics::Diagnostic;

pub(crate) fn lower_mathematical_definition(
    lowerer: &mut Lowerer,
    definition: &resolved::mathematical::MathematicalDefinition,
) -> Result<typed::mathematical::MathematicalDefinition, Diagnostic> {
    let mut typed_definition = typed::mathematical::MathematicalDefinition {
        symbol: definition.symbol,
        application: None,
        name: lower_name(&definition.name),
        is_public: definition.is_public,
        binders: lower_type_parameters(lowerer, definition.binders)?,
        parameters: Default::default(),
        result: lower_mathematical_type(lowerer, definition.result)?,
        body: match &definition.body {
            resolved::mathematical::MathematicalBody::Assumption => {
                typed::mathematical::MathematicalBody::Assumption
            }
            // A definition keeps its selected arithmetic policy, like a
            // contract. The lowered-form checker proves totality under
            // the definition's own inputs.
            resolved::mathematical::MathematicalBody::Definition(term) => {
                typed::mathematical::MathematicalBody::Definition(
                    lowerer.admitting_contract_policy_operators(|lowerer| {
                        lower_expression_handle(lowerer, *term)
                    })?,
                )
            }
            resolved::mathematical::MathematicalBody::DependentArrow { binders, body } => {
                let mut arrow_binders = Vec::new();
                for binder in lowerer
                    .source_trees
                    .tables
                    .declarations
                    .mathematical_parameters
                    .span_or_empty(*binders)
                {
                    let ty = lower_mathematical_type(lowerer, binder.ty)?;
                    arrow_binders.push(typed::mathematical::MathematicalParameter {
                        symbol: binder.symbol,
                        name: lower_name(&binder.name),
                        relevance: binder.relevance,
                        ty,
                    });
                }
                let binders = lowerer
                    .typed_trees
                    .mathematical_parameters
                    .insert_many(arrow_binders);
                let body = lowerer.admitting_contract_policy_operators(|lowerer| {
                    lower_expression_handle(lowerer, *body)
                })?;
                typed::mathematical::MathematicalBody::DependentArrow { binders, body }
            }
        },
    };

    for parameter in lowerer
        .source_trees
        .tables
        .declarations
        .mathematical_parameters
        .span_or_empty(definition.parameters)
    {
        let ty = lower_mathematical_type(lowerer, parameter.ty)?;
        lowerer.typed_trees.push_mathematical_parameter(
            &mut typed_definition,
            typed::mathematical::MathematicalParameter {
                symbol: parameter.symbol,
                name: lower_name(&parameter.name),
                relevance: parameter.relevance,
                ty,
            },
        );
    }

    Ok(typed_definition)
}

pub(crate) fn lower_mathematical_type(
    lowerer: &mut Lowerer,
    handle: resolved::mathematical::MathematicalTypeHandle,
) -> Result<typed::mathematical::MathematicalTypeHandle, Diagnostic> {
    let ty = match lowerer
        .source_trees
        .tables
        .declarations
        .mathematical_types
        .get(handle)
    {
        resolved::mathematical::MathematicalType::Ordinary(type_reference) => {
            typed::mathematical::MathematicalType::Ordinary(lower_type_reference_into_table(
                lowerer,
                type_reference,
            )?)
        }
        resolved::mathematical::MathematicalType::Arrow {
            binder,
            domain,
            codomain,
        } => typed::mathematical::MathematicalType::Arrow {
            binder: binder.as_ref().map(|(_, symbol)| *symbol),
            domain: lower_mathematical_type(lowerer, *domain)?,
            codomain: lower_mathematical_type(lowerer, *codomain)?,
        },
        resolved::mathematical::MathematicalType::Application { callee, arguments } => {
            let arguments = resolved_expressions(lowerer.source_trees)
                .expression_handles(*arguments)
                .iter()
                .copied()
                .map(|argument| lower_expression_handle(lowerer, argument))
                .collect::<Result<Vec<_>, Diagnostic>>()?;
            typed::mathematical::MathematicalType::Application {
                callee: lower_mathematical_type(lowerer, *callee)?,
                arguments: expression_table_mut(&mut lowerer.typed_trees)
                    .insert_expression_handles(arguments),
            }
        }
    };
    Ok(lowerer.typed_trees.insert_mathematical_type(ty))
}
