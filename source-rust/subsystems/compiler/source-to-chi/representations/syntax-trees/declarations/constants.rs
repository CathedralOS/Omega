// Syntax nodes for parsed `const` declarations.

use crate::item::*;
use std::ops::Deref;

#[derive(
    Debug,
    Clone,
    Default,
    syntax_trees_derive::SyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct ConstSyntax {
    pub scope: Identifier,
    pub name: Identifier,
    pub is_public: bool,
    pub type_reference: TypeReferenceHandle,
    pub initializer: ExpressionHandle,
}

/// A parsed `const` declaration stored inside frozen `SyntaxTrees`.
#[derive(
    Debug,
    Clone,
    Default,
    syntax_trees_derive::SyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct ConstDefinition {
    pub declaration: ConstSyntax,
}

impl From<ConstSyntax> for ConstDefinition {
    fn from(declaration: ConstSyntax) -> Self {
        Self { declaration }
    }
}

impl Deref for ConstDefinition {
    type Target = ConstSyntax;

    fn deref(&self) -> &Self::Target {
        &self.declaration
    }
}

impl ConstDefinition {
    /// Returns the authored initializer expression handle.
    pub fn value(&self) -> ExpressionHandle {
        self.declaration.initializer
    }
}
