//! Source inputs used to prepare constants and computed type arguments.
use arena::Handle;
use diagnostics::{Diagnostic, PreparationRefusalKind};
use symbols::SymbolHandle;
use typed_trees::source_state::{
    TypedTrees, constant::ConstDeclaration, expression::ExpressionHandle,
    types::TypeReferenceHandle,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PreparedValue {
    Constant(SymbolHandle),
    StaticArgument {
        owner: SymbolHandle,
        site: TypeReferenceHandle,
        expression: ExpressionHandle,
        carrier: TypeReferenceHandle,
    },
}

/// Whether a value still waits for the deployment that will evaluate it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TargetInputs {
    /// Preparation settled this value without waiting for a deployment.
    None,
    /// The initializer or extent remains open until its deployment supplies the inputs.
    Deferred,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValueInputs {
    source: u64,
    pub value: PreparedValue,
    /// Named constant inputs of the prepared computation, including called source.
    pub constants: Vec<SymbolHandle>,
    pub targets: TargetInputs,
}

impl ValueInputs {
    pub fn new(
        program: &TypedTrees,
        value: PreparedValue,
        constants: Vec<SymbolHandle>,
        targets: TargetInputs,
    ) -> Self {
        Self {
            source: program.identity.get(),
            value,
            constants,
            targets,
        }
    }
}

pub(super) fn constant_inputs(
    program: &TypedTrees,
    values: &[ValueInputs],
) -> Result<Vec<Handle<ConstDeclaration>>, Vec<Diagnostic>> {
    if values.is_empty() {
        return Ok(Vec::new());
    }
    let mut wanted = Vec::with_capacity(values.len());
    for row in values {
        if row.source != program.identity.get() {
            return Err(vec![
                Diagnostic::error("prepared value inputs belong to another source program")
                    .with_refusal_kind(PreparationRefusalKind::ForeignPreparedValueInputs),
            ]);
        }
        match row.value {
            PreparedValue::Constant(symbol) => wanted.push(symbol),
            PreparedValue::StaticArgument {
                owner,
                site,
                expression,
                carrier,
            } => {
                if !program.symbols.symbols().nodes().is_valid(owner)
                    || !program.type_reference_table.contains_type_reference(site)
                    || !program.expression_table.expression_is_valid(expression)
                    || !program
                        .type_reference_table
                        .contains_type_reference(carrier)
                {
                    return Err(vec![
                        Diagnostic::error(
                            "prepared static argument lost its declaration, expression or carrier",
                        )
                        .with_refusal_kind(PreparationRefusalKind::InvalidPreparedStaticArgument),
                    ]);
                }
                if row.targets == TargetInputs::Deferred {
                    let recipe = program.constant_recipe_for_const_application(site);
                    let contexts = program.constant_recipes.is_valid(recipe).then(|| {
                        program
                            .constant_expression_contexts
                            .span_or_empty(program.constant_recipes.get(recipe).contexts)
                    });
                    if !matches!(contexts.and_then(|contexts| contexts.as_array::<1>()),
                        Some([context]) if context.owner == owner && context.result_type == carrier &&
                            context.evaluation_expression == expression)
                    {
                        return Err(vec![
                            Diagnostic::error(
                                "deferred static argument lost its original evaluation context",
                            )
                            .with_refusal_kind(
                                PreparationRefusalKind::InvalidPreparedStaticArgument,
                            ),
                        ]);
                    }
                }
            }
        }
        wanted.extend_from_slice(&row.constants);
    }
    if wanted.is_empty() {
        return Ok(Vec::new());
    }
    let key = |symbol: &SymbolHandle| (symbol.arena_index(), symbol.generation());
    if wanted.len() == 1 {
        let target = key(&wanted[0]);
        for handle in program.roots.const_declarations.handles() {
            if key(&program.tables.const_declarations.get(handle).symbol) == target {
                return Ok(vec![handle]);
            }
        }
        return Err(vec![
            Diagnostic::error("source preparation lost a demanded constant declaration")
                .with_refusal_kind(PreparationRefusalKind::MissingDemandedConstant),
        ]);
    }
    wanted.sort_unstable_by_key(key);
    wanted.dedup();
    let mut found = vec![None; wanted.len()];
    let mut remaining = wanted.len();
    for handle in program.roots.const_declarations.handles() {
        let decl_key = key(&program.tables.const_declarations.get(handle).symbol);
        if let Ok(slot) = wanted.binary_search_by_key(&decl_key, key)
            && found[slot].is_none()
        {
            found[slot] = Some(handle);
            remaining -= 1;
            if remaining == 0 {
                break;
            }
        }
    }
    if remaining != 0 {
        return Err(vec![
            Diagnostic::error("source preparation lost a demanded constant declaration")
                .with_refusal_kind(PreparationRefusalKind::MissingDemandedConstant),
        ]);
    }
    Ok(found
        .into_iter()
        .map(|handle| handle.expect("remaining == 0 guarantees all slots populated"))
        .collect())
}
