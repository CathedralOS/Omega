/*
    Mathematical `let`/`boundary let` declarations: binders, the ordinary
    telescope, the dependent result type, and the transparent or
    named-assumption body.

    These declarations live on `SyntaxTreeRoots::mathematical_definitions`,
    outside the `Item` grammar, so they lower through their own entry point
    after `lower_items`. The binder kinds stay the authored `Type`/`Const`/
    `Value` carriers — a `u: core::Level` binder reads as a universe level only
    once its carrier resolves, which is the typed-tree elaboration leg's
    classification to make, not this stage's.
*/

use crate::lowering::data::lower_type_parameters;
use crate::lowering::expression::expression_table;
use crate::lowering::expression::lower_expression_into_table;
use crate::lowering::lowerer::Lowerer;
use crate::lowering::name::lower_name;
use crate::lowering::type_reference::lower_type_reference_handle;
use crate::source_resolved::mathematical::{
    MathematicalBody, MathematicalDefinition, MathematicalParameter, MathematicalType,
    MathematicalTypeHandle,
};
use crate::tables::syntax_expressions;
use diagnostics::Diagnostic;
use symbols::SymbolHandle;
use syntax_trees::{self as syntax, SyntaxTrees};

/*
    Translate every parsed mathematical declaration into the resolved carrier,
    in authored order, after the ordinary root items. Symbols stay invalid
    here; `names::assign` allocates them like every other declaration kind.
*/
pub(crate) fn lower_mathematical_definitions(
    lowerer: &mut Lowerer,
    syntax: &SyntaxTrees,
) -> Result<(), Vec<Diagnostic>> {
    let handles = syntax.root_mathematical_definition_handles();
    if handles.is_empty() {
        return Ok(());
    }
    for handle in handles {
        let inputs = crate::lowering::type_inputs::TypeInputScope::new(lowerer);
        let owner = crate::names::runtime_callable_scopes::CallableScopeOwner::Mathematical(
            lowerer.symbol_resolved_trees.mathematical_definitions.len(),
        );
        let definition = lowerer
            .with_runtime_callable_scope(owner, |lowerer| {
                lower_mathematical_definition(
                    lowerer,
                    syntax,
                    syntax.root_mathematical_definition(*handle),
                )
            })
            .map_err(|diagnostic| vec![diagnostic])?;
        lowerer
            .symbol_resolved_trees
            .roots
            .mathematical_definitions
            .push(definition);
        inputs.finish(lowerer, SymbolHandle::invalid());
    }
    Ok(())
}

fn lower_mathematical_parameters(
    lowerer: &mut Lowerer,
    syntax: &SyntaxTrees,
    source: arena::HandleSpan<syntax::item::MathematicalParameterHandle>,
) -> Result<arena::HandleSpan<MathematicalParameter>, Diagnostic> {
    let handles = syntax.items.mathematical_parameters(source);
    if handles.is_empty() {
        return Ok(arena::HandleSpan::empty());
    }
    let mut parameters = Vec::with_capacity(handles.len());
    for handle in handles {
        let parameter = syntax.items.mathematical_parameter(*handle);
        parameters.push(MathematicalParameter {
            symbol: SymbolHandle::invalid(),
            name: lower_name(syntax, &parameter.name),
            relevance: parameter.relevance,
            ty: lower_mathematical_type(lowerer, syntax, parameter.ty)?,
        });
    }
    Ok(lowerer
        .symbol_resolved_trees
        .tables
        .declarations
        .mathematical_parameters
        .insert_many(parameters))
}

fn lower_mathematical_definition(
    lowerer: &mut Lowerer,
    syntax: &SyntaxTrees,
    definition: &syntax::item::MathematicalDefinition,
) -> Result<MathematicalDefinition, Diagnostic> {
    let binders = lower_type_parameters(lowerer, syntax, definition.type_parameters)?;
    let parameters = lower_mathematical_parameters(lowerer, syntax, definition.parameters)?;
    let result = lower_mathematical_type(lowerer, syntax, definition.result)?;

    let body = match definition.body {
        syntax::item::MathematicalDefinitionBody::Definition(term) => {
            use crate::declaration_selection::AuthoredDeclarationSelectionExposure as Exposure;
            let exposure = if definition.is_public {
                Exposure::PublicInterface
            } else {
                Exposure::PrivateImplementation
            };
            MathematicalBody::Definition(
                lowerer.with_authored_expression_exposure(exposure, |lowerer| {
                    lower_expression_into_table(lowerer, syntax, term)
                })?,
            )
        }
        syntax::item::MathematicalDefinitionBody::DependentArrow { binders, body } => {
            use crate::declaration_selection::AuthoredDeclarationSelectionExposure as Exposure;
            let arrow_binders = lower_mathematical_parameters(lowerer, syntax, binders)?;
            let exposure = if definition.is_public {
                Exposure::PublicInterface
            } else {
                Exposure::PrivateImplementation
            };
            let body = lowerer.with_authored_expression_exposure(exposure, |lowerer| {
                lower_expression_into_table(lowerer, syntax, body)
            })?;
            MathematicalBody::DependentArrow {
                binders: arrow_binders,
                body,
            }
        }
        syntax::item::MathematicalDefinitionBody::Assumption => MathematicalBody::Assumption,
    };

    Ok(MathematicalDefinition {
        symbol: SymbolHandle::invalid(),
        name: lower_name(syntax, &definition.name),
        is_public: definition.is_public,
        binders,
        parameters,
        result,
        body,
    })
}

/*
    Lower the declaration-local mathematical type grammar. Ordinary references
    reuse the shared type lowering; arrows and value-argument applications are
    the proof-surface-only forms.
*/
pub(crate) fn lower_mathematical_type(
    lowerer: &mut Lowerer,
    syntax: &SyntaxTrees,
    handle: syntax::item::MathematicalTypeHandle,
) -> Result<MathematicalTypeHandle, Diagnostic> {
    let node = match syntax.items.mathematical_type(handle) {
        syntax::item::MathematicalTypeNode::Ordinary(type_reference) => MathematicalType::Ordinary(
            lower_type_reference_handle(lowerer, syntax, *type_reference)?,
        ),
        syntax::item::MathematicalTypeNode::Arrow {
            binder,
            domain,
            codomain,
        } => MathematicalType::Arrow {
            binder: binder
                .as_ref()
                .map(|value| (lower_name(syntax, value), SymbolHandle::invalid())),
            domain: lower_mathematical_type(lowerer, syntax, *domain)?,
            codomain: lower_mathematical_type(lowerer, syntax, *codomain)?,
        },
        syntax::item::MathematicalTypeNode::Application { callee, arguments } => {
            let source_arguments = syntax_expressions(syntax).expression_handles(*arguments);
            let arguments = if source_arguments.is_empty() {
                arena::HandleSpan::empty()
            } else {
                let mut lowered = Vec::with_capacity(source_arguments.len());
                for argument in source_arguments {
                    lowered.push(lower_expression_into_table(lowerer, syntax, *argument)?);
                }
                expression_table(lowerer).insert_expression_handles(lowered)
            };
            MathematicalType::Application {
                callee: lower_mathematical_type(lowerer, syntax, *callee)?,
                arguments,
            }
        }
    };
    Ok(lowerer
        .symbol_resolved_trees
        .tables
        .declarations
        .mathematical_types
        .insert(node))
}
