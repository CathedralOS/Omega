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

use crate::resolution::lowering::data::lower_type_parameters;
use crate::resolution::lowering::expression::expression_table;
use crate::resolution::lowering::expression::lower_expression_into_table;
use crate::resolution::lowering::lowerer::Lowerer;
use crate::resolution::lowering::name::lower_name;
use crate::resolution::lowering::type_reference::lower_type_reference_handle;
use crate::resolution::tables::syntax_expressions;
use crate::source_resolved::mathematical::{
    MathematicalBody, MathematicalDefinition, MathematicalParameter, MathematicalType,
    MathematicalTypeHandle,
};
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
    for handle in syntax.root_mathematical_definition_handles() {
        let inputs = crate::resolution::lowering::type_inputs::TypeInputScope::new(lowerer);
        let owner =
            crate::resolution::names::runtime_callable_scopes::CallableScopeOwner::Mathematical(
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

fn lower_mathematical_definition(
    lowerer: &mut Lowerer,
    syntax: &SyntaxTrees,
    definition: &syntax::item::MathematicalDefinition,
) -> Result<MathematicalDefinition, Diagnostic> {
    let binders = lower_type_parameters(lowerer, syntax, definition.type_parameters)?;

    let mut parameters = Vec::new();
    for handle in syntax.items.mathematical_parameters(definition.parameters) {
        let parameter = syntax.items.mathematical_parameter(*handle);
        parameters.push(MathematicalParameter {
            symbol: SymbolHandle::invalid(),
            name: lower_name(syntax, &parameter.name),
            relevance: parameter.relevance,
            ty: lower_mathematical_type(lowerer, syntax, parameter.ty)?,
        });
    }
    let parameters = lowerer
        .symbol_resolved_trees
        .tables
        .declarations
        .mathematical_parameters
        .insert_many(parameters);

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
            let mut arrow_binders = Vec::new();
            for handle in syntax.items.mathematical_parameters(binders) {
                let parameter = syntax.items.mathematical_parameter(*handle);
                arrow_binders.push(MathematicalParameter {
                    symbol: SymbolHandle::invalid(),
                    name: lower_name(syntax, &parameter.name),
                    relevance: parameter.relevance,
                    ty: lower_mathematical_type(lowerer, syntax, parameter.ty)?,
                });
            }
            let arrow_binders = lowerer
                .symbol_resolved_trees
                .tables
                .declarations
                .mathematical_parameters
                .insert_many(arrow_binders);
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
fn lower_mathematical_type(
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
            let arguments = syntax_expressions(syntax)
                .expression_handles(*arguments)
                .iter()
                .map(|argument| lower_expression_into_table(lowerer, syntax, *argument))
                .collect::<Result<Vec<_>, Diagnostic>>()?;
            MathematicalType::Application {
                callee: lower_mathematical_type(lowerer, syntax, *callee)?,
                arguments: expression_table(lowerer).insert_expression_handles(arguments),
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
