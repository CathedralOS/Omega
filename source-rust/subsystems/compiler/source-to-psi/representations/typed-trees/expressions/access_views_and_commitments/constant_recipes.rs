use crate::source_state::expression::ExpressionHandle;
use crate::source_state::name::Identifier;
use crate::source_state::types::{FixedArrayLength, TypeReferenceHandle, TypeReferenceNode};
use arena::Handle;
use bignum::BigInt;
use symbols::SymbolHandle;

pub(crate) mod evaluation_entries {
    use crate::source_state::TypedTrees;
    use crate::source_state::expression::ExpressionHandle;
    use crate::source_state::types::TypeReferenceHandle;
    use symbols::SymbolHandle;

    #[derive(Clone, Copy)]
    pub struct ConstantEvaluationEntry {
        pub owner: SymbolHandle,
        pub source_expression: ExpressionHandle,
        pub evaluation_expression: ExpressionHandle,
        pub result_type: TypeReferenceHandle,
        pub entry: SymbolHandle,
    }

    impl TypedTrees {
        pub fn constant_evaluation_entry(
            &self,
            entry: SymbolHandle,
        ) -> Option<ConstantEvaluationEntry> {
            if !entry.is_valid() {
                return None;
            }
            if let Some(declaration) = self.const_declaration_for_evaluation_entry(entry) {
                return Some(ConstantEvaluationEntry {
                    owner: declaration.symbol,
                    source_expression: declaration.materialized_initializer,
                    evaluation_expression: declaration.evaluation_expression,
                    result_type: declaration.declared_type,
                    entry,
                });
            }
            self.constant_recipes.iter().find_map(|(_, recipe)| {
                let source_expression = recipe.position.expression();
                if !source_expression.is_valid() {
                    return None;
                };
                self.constant_expression_contexts
                    .span_or_empty(recipe.contexts)
                    .iter()
                    .find(|context| context.evaluation_entry == entry)
                    .map(|context| ConstantEvaluationEntry {
                        owner: context.owner,
                        source_expression,
                        evaluation_expression: context.evaluation_expression,
                        result_type: context.result_type,
                        entry,
                    })
            })
        }
    }
}
pub use evaluation_entries::ConstantEvaluationEntry;

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub enum RetainedConstantPosition {
    #[default]
    None,
    ArrayLength(TypeReferenceHandle),

    ContractExpression(ExpressionHandle),
    ConstApplication {
        site: TypeReferenceHandle,
        root: ExpressionHandle,
    },
}

impl RetainedConstantPosition {
    pub fn expression(&self) -> ExpressionHandle {
        match *self {
            Self::ContractExpression(expression)
            | Self::ConstApplication {
                root: expression, ..
            } => expression,
            Self::None | Self::ArrayLength(_) => ExpressionHandle::invalid(),
        }
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct RetainedConstantRecipe {
    pub position: RetainedConstantPosition,
    pub contexts: arena::HandleSpan<ConstantExpressionContext>,
    pub invocations: arena::HandleSpan<ExpressionHandle>,
    pub machine: SymbolHandle,
    pub name: Identifier,
    pub source_span: source_text::SourceSpan,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub struct ConstantExpressionContext {
    pub owner: SymbolHandle,
    pub result_type: TypeReferenceHandle,
    pub evaluation_entry: SymbolHandle,
    pub evaluation_expression: ExpressionHandle,
}

impl ConstantExpressionContext {
    pub const fn new(owner: SymbolHandle, result_type: TypeReferenceHandle) -> Self {
        Self {
            owner,
            result_type,
            evaluation_entry: SymbolHandle::invalid(),
            evaluation_expression: ExpressionHandle::invalid(),
        }
    }

    pub fn same_scope(&self, other: &Self) -> bool {
        self.owner == other.owner && self.result_type == other.result_type
    }
}

pub type ConstantRecipeHandle = Handle<RetainedConstantRecipe>;

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct ConstantRecipeDependencyReceipt {
    pub requirement: SymbolHandle,
    pub plan_identity: [u8; 32],
    pub target_scope: String,
    pub provider_declaration: SymbolHandle,
    pub provider_machine: SymbolHandle,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct ClosedConstantRecipe {
    pub recipe: ConstantRecipeHandle,
    pub value: BigInt,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct ConstantRecipeClosure {
    pub target_scope: String,
    pub values: Vec<ClosedConstantRecipe>,
    pub receipts: Vec<ConstantRecipeDependencyReceipt>,
}

impl ConstantRecipeClosure {
    pub fn is_empty(&self) -> bool {
        self.values.is_empty()
    }

    pub fn value(&self, recipe: ConstantRecipeHandle) -> Option<&BigInt> {
        self.values
            .iter()
            .find(|closed| closed.recipe == recipe)
            .map(|closed| &closed.value)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, record_storage::Record)]
pub enum DeclaredArrayExtent {
    Literal(u64),
    Recipe(ConstantRecipeHandle),
}

impl DeclaredArrayExtent {
    pub fn literal(self) -> Option<u64> {
        match self {
            Self::Literal(length) => Some(length),
            Self::Recipe(_) => None,
        }
    }

    pub fn closed(self, program: &crate::source_state::TypedTrees) -> Option<u64> {
        match self {
            Self::Literal(length) => Some(length),
            Self::Recipe(recipe) => program
                .closed_constant_recipe_value(recipe)
                .and_then(BigInt::to_u64),
        }
    }
}

impl crate::source_state::TypedTrees {
    pub fn declared_array_extent(
        &self,
        type_reference: TypeReferenceHandle,
    ) -> Option<DeclaredArrayExtent> {
        let TypeReferenceNode::FixedArray { length, .. } =
            self.type_reference_table.type_reference(type_reference)
        else {
            return None;
        };
        match length {
            FixedArrayLength::Literal(length) => u64::try_from(*length)
                .ok()
                .map(DeclaredArrayExtent::Literal),
            FixedArrayLength::ConstParameter { symbol, .. } => self
                .named_constant_extent(*symbol)
                .map(DeclaredArrayExtent::Literal),
            FixedArrayLength::Expression(argument) => self.declared_constant_extent(*argument),
            FixedArrayLength::ConstCall { .. } => {
                let recipe = self.constant_recipe_for_array_length(type_reference);
                recipe
                    .is_valid()
                    .then_some(DeclaredArrayExtent::Recipe(recipe))
            }
        }
    }

    /// Read a named extent from the selected constant's evaluated value.
    ///
    /// `None` when `symbol` is not a constant (a const parameter of a
    /// generic declaration is bound by its application instead), when the
    /// constant has no evaluated value, or when that value is not an
    /// integer an array length can hold.
    fn named_constant_extent(&self, symbol: SymbolHandle) -> Option<u64> {
        if !self.symbols.symbols().nodes().is_valid(symbol)
            || self.symbols.get(symbol).kind != symbols::SymbolKind::Const
        {
            return None;
        }
        let encoding = self
            .const_declaration_by_symbol(symbol)?
            .evaluated_value
            .as_ref()?
            .encoding()?;
        match application_identity::const_value::decode_declaration_value(encoding)? {
            application_identity::const_value::DecodedCanonicalConstValue::Integer {
                value,
                ..
            } => value
                .to_u64()
                .filter(|value| usize::try_from(*value).is_ok()),
            _ => None,
        }
    }

    pub fn declared_constant_extent(
        &self,
        argument: TypeReferenceHandle,
    ) -> Option<DeclaredArrayExtent> {
        let literal = match self.type_reference_table.type_reference(argument) {
            TypeReferenceNode::Named { name, .. } => name.as_str().parse::<u64>().ok(),
            TypeReferenceNode::ConstExpression(expression) => self
                .expression_table
                .constant_integer_value(*expression)
                .and_then(|value| u64::try_from(value).ok()),
            _ => None,
        };
        if let Some(value) = literal {
            return Some(DeclaredArrayExtent::Literal(value));
        }
        let recipe = self.constant_recipe_for_const_application(argument);
        recipe
            .is_valid()
            .then_some(DeclaredArrayExtent::Recipe(recipe))
    }

    pub fn constant_recipe_for_array_length(
        &self,
        type_reference: TypeReferenceHandle,
    ) -> ConstantRecipeHandle {
        self.constant_recipes
            .iter()
            .find(|(_, recipe)| {
                recipe.position == RetainedConstantPosition::ArrayLength(type_reference)
            })
            .map(|(handle, _)| handle)
            .unwrap_or_default()
    }

    pub fn constant_recipe_for_contract_expression(
        &self,
        expression: ExpressionHandle,
    ) -> ConstantRecipeHandle {
        self.constant_recipes
            .iter()
            .find(|(_, recipe)| {
                recipe.position == RetainedConstantPosition::ContractExpression(expression)
            })
            .map(|(handle, _)| handle)
            .unwrap_or_default()
    }

    pub fn constant_recipe_for_const_application(
        &self,
        site: TypeReferenceHandle,
    ) -> ConstantRecipeHandle {
        self.constant_recipes
            .iter()
            .find(|(_, recipe)| {
                matches!(
                    recipe.position,
                    RetainedConstantPosition::ConstApplication { site: candidate, .. }
                        if candidate == site
                )
            })
            .map(|(handle, _)| handle)
            .unwrap_or_default()
    }

    pub fn closed_constant_recipe_value(&self, recipe: ConstantRecipeHandle) -> Option<&BigInt> {
        if !recipe.is_valid() {
            return None;
        }
        self.constant_recipe_closure.value(recipe)
    }

    pub fn closed_fixed_array_length(&self, type_reference: TypeReferenceHandle) -> Option<usize> {
        usize::try_from(self.declared_array_extent(type_reference)?.closed(self)?).ok()
    }
}

pub fn retain_constant_recipes(
    program: &mut crate::source_state::TypedTrees,
    recipes: impl IntoIterator<Item = RetainedConstantRecipe>,
) {
    for recipe in recipes {
        let retained = program
            .constant_recipes
            .iter()
            .find(|(_, retained)| retained.position == recipe.position)
            .map(|(handle, _)| handle);
        if let Some(handle) = retained {
            let retained_contexts = program.constant_recipes.get(handle).contexts;
            let existing = program
                .constant_expression_contexts
                .span_or_empty(retained_contexts);
            let incoming = program
                .constant_expression_contexts
                .span_or_empty(recipe.contexts);
            let has_new_scope = incoming
                .iter()
                .any(|context| !existing.iter().any(|retained| retained.same_scope(context)));
            if has_new_scope {
                let mut contexts = Vec::with_capacity(existing.len() + incoming.len());
                contexts.extend(existing.iter().copied());
                for context in incoming {
                    if !contexts.iter().any(|retained| retained.same_scope(context)) {
                        contexts.push(*context);
                    }
                }
                program.constant_recipes.get_mut(handle).contexts =
                    program.constant_expression_contexts.insert_many(contexts);
            }
        } else {
            program.constant_recipes.insert(recipe);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn constant_expression_contexts_preserve_all_owners_and_carriers() {
        let mut program = crate::source_state::TypedTrees::default();
        let expression = ExpressionHandle::from_parts(17, 1);
        let first = ConstantExpressionContext {
            owner: SymbolHandle::from_parts(23, 1),
            result_type: TypeReferenceHandle::from_parts(31, 1),
            ..Default::default()
        };
        let second = ConstantExpressionContext {
            owner: SymbolHandle::from_parts(29, 1),
            result_type: TypeReferenceHandle::from_parts(37, 1),
            ..Default::default()
        };
        let rebound = ConstantExpressionContext {
            result_type: TypeReferenceHandle::from_parts(41, 1),
            ..first
        };
        for context in [first, second, first, rebound] {
            let recipe = RetainedConstantRecipe {
                position: RetainedConstantPosition::ContractExpression(expression),
                contexts: program.constant_expression_contexts.insert_many([context]),
                ..Default::default()
            };
            retain_constant_recipes(&mut program, [recipe]);
        }
        assert_eq!(program.constant_recipes.len(), 1);
        let recipe = program.constant_recipe_for_contract_expression(expression);
        let contexts = program
            .constant_expression_contexts
            .span_or_empty(program.constant_recipes.get(recipe).contexts);
        assert_eq!(contexts.to_vec(), vec![first, second, rebound]);
    }
}
