use crate::source_state::data::TypeParameter;
use crate::source_state::expression::ExpressionHandle;
use crate::source_state::name::Identifier;
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use arena::{Handle, HandleSpan};
use symbols::{FixedCoreDeclaration, SymbolHandle};

impl crate::source_state::TypedTrees {
    /// Only the imported foundation sorts can bind a mathematical type.
    pub fn mathematical_sort_argument(
        &self,
        reference: TypeReferenceHandle,
    ) -> Option<(FixedCoreDeclaration, &TypeReferenceNode)> {
        let types = &self.type_reference_table;
        if !types.contains_type_reference(reference) {
            return None;
        }
        let TypeReferenceNode::Generic {
            base_symbol,
            arguments,
            lifetime_arguments,
            ..
        } = types.type_reference(reference)
        else {
            return None;
        };
        let sort = self.symbols.universe_sort_for_symbol(*base_symbol)?;
        if !lifetime_arguments.is_empty() {
            return None;
        }
        let [argument] = types.type_reference_handles(*arguments) else {
            return None;
        };
        types
            .contains_type_reference(*argument)
            .then(|| (sort, types.type_reference(*argument)))
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct MathematicalDefinition {
    pub symbol: SymbolHandle,
    pub name: Identifier,
    pub is_public: bool,
    pub binders: HandleSpan<TypeParameter>,
    pub parameters: HandleSpan<MathematicalParameter>,
    pub result: MathematicalTypeHandle,
    pub body: MathematicalBody,
    /// The exact template and type arguments retained by preparation.
    pub application: Option<MathematicalDefinitionApplication>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct MathematicalDefinitionApplication {
    pub template: SymbolHandle,
    pub arguments: Box<[TypeReferenceHandle]>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct MathematicalParameter {
    pub symbol: SymbolHandle,
    pub name: Identifier,
    pub relevance: language_core::BindingRelevance,
    pub ty: MathematicalTypeHandle,
}

pub type MathematicalTypeHandle = Handle<MathematicalType>;

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub enum MathematicalType {
    Ordinary(TypeReferenceHandle),
    Arrow {
        binder: Option<SymbolHandle>,
        domain: MathematicalTypeHandle,
        codomain: MathematicalTypeHandle,
    },
    Application {
        callee: MathematicalTypeHandle,
        arguments: HandleSpan<ExpressionHandle>,
    },
}

impl Default for MathematicalType {
    fn default() -> Self {
        Self::Ordinary(TypeReferenceHandle::invalid())
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub enum MathematicalBody {
    #[default]
    Assumption,
    Definition(ExpressionHandle),
    DependentArrow {
        binders: HandleSpan<MathematicalParameter>,
        body: ExpressionHandle,
    },
}
