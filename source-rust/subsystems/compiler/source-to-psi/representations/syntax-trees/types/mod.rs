// `TypeReferenceTable` owns all syntactic type references for a syntax forest: the
// `TypeReferenceNode` arena, flat handle-span slices for generic arguments and domain
// constraints, and declaration-preparation provenance in `preparation.rs`. We estimate
// initial arena capacities from source byte length (~1 type node per 60 bytes, ~1 handle
// element per 160 bytes) to avoid repeated page growth while parsing, and expose
// `TypeReferenceFrontier` watermarks so generic substitution can scan only the nodes it
// freshly inserted rather than walking the entire forest.

// Scope boundary: this module stores syntactic type references only — names, paths,
// lifetimes, and constant expressions stay unresolved here. `StaticSelection` and
// `ConstructorCarrier` intentionally preserve authored path structure until namespace
// resolution assigns kinds and strips trailing case names; canonical interned types live
// in `typed-trees`.

// Provenance: preparation-time origin tracking lives in `preparation.rs`; watermark
// isolation tests live in `tests.rs`.

use crate::expression::ExpressionHandle;
use crate::identifier::Identifier;
mod preparation;
use crate::paged_roster::paged_roster;
use arena::{Handle, HandleSpan, PagedArenaFrontier};
pub use preparation::{
    ConstArgumentNormalization, ConstArgumentOrigin, TypeAliasApplicationOrigin,
};
use preparation::{TypePreparation, TypePreparationAppendCheckpoint};

pub type TypeReferenceHandle = Handle<TypeReferenceNode>;
pub type TypeReferenceFrontier = PagedArenaFrontier<TypeReferenceNode>;

paged_roster! {
    pub struct TypeReferenceTable => pub(crate) TypeReferenceTableAppendCheckpoint {
        arena type_references: TypeReferenceNode,
        arena type_reference_handles: TypeReferenceHandle,
        arena constraints: DomainConstraint,
        roster preparation: TypePreparation => TypePreparationAppendCheckpoint,
    }
}

impl TypeReferenceTable {
    pub fn new() -> Self {
        Self::new_with_generation(1)
    }

    pub(crate) fn reserve_for_source_bytes(&mut self, source_bytes: usize) {
        self.type_references.reserve(source_bytes / 60);
        self.type_reference_handles.reserve(source_bytes / 160);
    }

    #[inline]
    pub fn insert(&mut self, type_reference: TypeReferenceNode) -> TypeReferenceHandle {
        self.type_references.insert(type_reference)
    }

    pub fn node_count(&self) -> TypeReferenceFrontier {
        self.type_references.frontier()
    }

    pub fn named_nodes_from(
        &self,
        watermark: TypeReferenceFrontier,
        context: &impl crate::SyntaxTextContext,
    ) -> Vec<(TypeReferenceHandle, String)> {
        self.type_references
            .iter()
            .filter(|(handle, _)| watermark.contains(*handle))
            .filter_map(|(handle, node)| match node {
                TypeReferenceNode::Named(name) => Some((handle, name.as_str(context).to_string())),
                TypeReferenceNode::Reference { .. }
                | TypeReferenceNode::Constrained { .. }
                | TypeReferenceNode::FixedArray { .. }
                | TypeReferenceNode::Slice { .. }
                | TypeReferenceNode::Generic { .. }
                | TypeReferenceNode::StaticSelection(_)
                | TypeReferenceNode::ConstructorCarrier(_)
                | TypeReferenceNode::Callable { .. }
                | TypeReferenceNode::ConstExpression(_)
                | TypeReferenceNode::SomeOpening(_)
                | TypeReferenceNode::Unit => None,
            })
            .collect()
    }

    pub fn const_expression_nodes(&self) -> Vec<(TypeReferenceHandle, ExpressionHandle)> {
        self.type_references
            .iter()
            .filter_map(|(handle, node)| match node {
                TypeReferenceNode::ConstExpression(expression)
                    if !self.is_alias_header_reference(handle) =>
                {
                    Some((handle, *expression))
                }
                TypeReferenceNode::Reference { .. }
                | TypeReferenceNode::Constrained { .. }
                | TypeReferenceNode::FixedArray { .. }
                | TypeReferenceNode::Slice { .. }
                | TypeReferenceNode::Generic { .. }
                | TypeReferenceNode::StaticSelection(_)
                | TypeReferenceNode::ConstructorCarrier(_)
                | TypeReferenceNode::Callable { .. }
                | TypeReferenceNode::ConstExpression(_)
                | TypeReferenceNode::Named(_)
                | TypeReferenceNode::SomeOpening(_)
                | TypeReferenceNode::Unit => None,
            })
            .collect()
    }

    #[inline]
    pub fn insert_named(&mut self, name: Identifier) -> TypeReferenceHandle {
        self.insert(TypeReferenceNode::Named(name))
    }

    #[inline]
    pub fn insert_unit(&mut self) -> TypeReferenceHandle {
        self.insert(TypeReferenceNode::Unit)
    }

    #[inline]
    pub fn insert_reference(
        &mut self,
        referee: TypeReferenceHandle,
        access: language_core::ReferenceAccess,
    ) -> TypeReferenceHandle {
        self.insert(TypeReferenceNode::Reference {
            referee,
            access,
            lifetime: None,
        })
    }

    #[inline]
    pub fn insert_reference_with_lifetime(
        &mut self,
        referee: TypeReferenceHandle,
        access: language_core::ReferenceAccess,
        lifetime: Option<Identifier>,
    ) -> TypeReferenceHandle {
        self.insert(TypeReferenceNode::Reference {
            referee,
            access,
            lifetime,
        })
    }

    #[inline]
    pub fn insert_constrained(
        &mut self,
        base_type: TypeReferenceHandle,
        constraints: HandleSpan<DomainConstraint>,
    ) -> TypeReferenceHandle {
        self.insert(TypeReferenceNode::Constrained {
            base_type,
            constraints,
        })
    }

    #[inline]
    pub fn insert_fixed_array(
        &mut self,
        element_type: TypeReferenceHandle,
        length: impl Into<FixedArrayLength>,
    ) -> TypeReferenceHandle {
        self.insert(TypeReferenceNode::FixedArray {
            element_type,
            length: length.into(),
        })
    }

    #[inline]
    pub fn insert_slice(&mut self, element_type: TypeReferenceHandle) -> TypeReferenceHandle {
        self.insert(TypeReferenceNode::Slice { element_type })
    }

    #[cfg(test)]
    pub fn insert_generic(
        &mut self,
        base_name: Identifier,
        arguments: HandleSpan<TypeReferenceHandle>,
    ) -> TypeReferenceHandle {
        self.insert(TypeReferenceNode::Generic {
            base_name,
            lifetime_arguments: Vec::new(),
            arguments,
        })
    }

    #[inline]
    pub fn insert_type_reference_handles(
        &mut self,
        type_references: impl IntoIterator<Item = TypeReferenceHandle>,
    ) -> HandleSpan<TypeReferenceHandle> {
        self.type_reference_handles.insert_many(type_references)
    }

    #[inline]
    pub fn append_type_reference_handle(
        &mut self,
        type_reference: TypeReferenceHandle,
    ) -> Handle<TypeReferenceHandle> {
        self.type_reference_handles.append(type_reference)
    }

    pub fn insert_constraints(
        &mut self,
        constraints: impl IntoIterator<Item = DomainConstraint>,
    ) -> HandleSpan<DomainConstraint> {
        self.constraints.insert_many(constraints)
    }

    pub fn append_constraint(&mut self, constraint: DomainConstraint) -> Handle<DomainConstraint> {
        self.constraints.append(constraint)
    }

    #[inline]
    pub fn type_reference(&self, handle: TypeReferenceHandle) -> &TypeReferenceNode {
        self.type_references.get(handle)
    }

    // Every type reference node of the forest, in table order.
    pub fn iter_type_references(
        &self,
    ) -> impl Iterator<Item = (TypeReferenceHandle, &TypeReferenceNode)> {
        self.type_references.iter()
    }

    pub fn replace_type_reference(
        &mut self,
        handle: TypeReferenceHandle,
        type_reference: TypeReferenceNode,
    ) {
        *self.type_references.get_mut(handle) = type_reference;
    }

    #[inline]
    pub fn type_reference_handles(
        &self,
        span: HandleSpan<TypeReferenceHandle>,
    ) -> &[TypeReferenceHandle] {
        self.type_reference_handles.span_or_empty(span)
    }

    pub fn constraints(&self, span: HandleSpan<DomainConstraint>) -> &[DomainConstraint] {
        self.constraints.span_or_empty(span)
    }

    pub fn domain_constraints(&self) -> Vec<DomainConstraint> {
        self.constraints
            .iter()
            .map(|(_, constraint)| constraint.clone())
            .collect()
    }

    pub fn type_reference_count(&self) -> usize {
        self.type_references.len()
    }

    pub fn dense_type_reference_index(&self) -> crate::DenseHandleIndex<TypeReferenceNode> {
        crate::DenseHandleIndex::from_arena(&self.type_references)
    }

    pub fn constraint_count(&self) -> usize {
        self.constraints.len()
    }
}

impl Default for TypeReferenceTable {
    fn default() -> Self {
        Self::new()
    }
}

#[derive(
    Debug,
    Clone,
    Default,
    syntax_trees_derive::SyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub enum TypeReferenceNode {
    Reference {
        referee: TypeReferenceHandle,
        access: language_core::ReferenceAccess,
        lifetime: Option<Identifier>, // `None` for elided or anonymous reference lifetimes.
    },
    Constrained {
        base_type: TypeReferenceHandle,
        constraints: HandleSpan<DomainConstraint>,
    },
    FixedArray {
        element_type: TypeReferenceHandle,
        length: FixedArrayLength,
    },
    Slice {
        element_type: TypeReferenceHandle,
    },
    Generic {
        base_name: Identifier,
        lifetime_arguments: Vec<Identifier>,
        arguments: HandleSpan<TypeReferenceHandle>,
    },
    // Preserves which path component owns a static application before namespace resolution
    // classifies the target kind.
    StaticSelection(std::sync::Arc<crate::expression::StaticMachineArgument>),
    /// The nominal type constructed by an applied literal. Resolution selects the
    /// declaration and removes a final case from the written path when present.
    ConstructorCarrier(std::sync::Arc<crate::expression::StaticMachineArgument>),
    Callable {
        signature: crate::item::StateSignatureHandle,
    },
    ConstExpression(ExpressionHandle),
    Named(Identifier),
    /// Names the witness of this parameter or local at a declared `some` slot.
    SomeOpening(Identifier),
    #[default]
    Unit,
}

impl TypeReferenceNode {
    /// The path to a nominal type, retaining each argument at its declaration.
    pub fn nominal_selection(
        &self,
        types: &TypeReferenceTable,
    ) -> Option<crate::expression::StaticMachineArgument> {
        use crate::expression::{StaticMachineArgument, StaticSymbolApplication};
        let (name, application) = match self {
            Self::StaticSelection(path) | Self::ConstructorCarrier(path) => {
                return Some((**path).clone());
            }
            Self::Named(name) => (name, None),
            Self::Generic {
                base_name,
                lifetime_arguments,
                arguments,
            } => (
                base_name,
                Some(std::sync::Arc::new(StaticSymbolApplication {
                    member: Default::default(),
                    lifetime_arguments: lifetime_arguments.as_slice().into(),
                    arguments: types
                        .type_reference_handles(*arguments)
                        .iter()
                        .map(|&reference| StaticMachineArgument {
                            type_reference: reference,
                            ..Default::default()
                        })
                        .collect(),
                })),
            ),
            Self::Reference { .. }
            | Self::Constrained { .. }
            | Self::FixedArray { .. }
            | Self::Slice { .. }
            | Self::Callable { .. }
            | Self::ConstExpression(_)
            | Self::SomeOpening(_)
            | Self::Unit => return None,
        };
        Some(StaticMachineArgument {
            path: std::sync::Arc::from([name.clone()]),
            application,
            ..Default::default()
        })
    }

    pub fn as_named(&self) -> Option<&Identifier> {
        let TypeReferenceNode::Named(named) = self else {
            return None;
        };
        Some(named)
    }
}

#[derive(
    Debug,
    Clone,
    syntax_trees_derive::SyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub enum FixedArrayLength {
    Literal(usize),
    ConstParameter(Identifier),
    ConstCall(Identifier),
    // Stored as a `TypeReferenceHandle` (pointing to `TypeReferenceNode::ConstExpression`)
    // so array lengths participate in type-reference relocation and preparation tracking.
    Expression(TypeReferenceHandle),
}

impl Default for FixedArrayLength {
    fn default() -> Self {
        Self::Literal(0)
    }
}

impl From<usize> for FixedArrayLength {
    fn from(value: usize) -> Self {
        Self::Literal(value)
    }
}

impl FixedArrayLength {
    pub fn same_value(&self, other: &Self, context: &impl crate::SyntaxTextContext) -> bool {
        match (self, other) {
            (Self::Literal(left), Self::Literal(right)) => left == right,
            (Self::ConstParameter(left), Self::ConstParameter(right))
            | (Self::ConstCall(left), Self::ConstCall(right)) => {
                left.as_str(context) == right.as_str(context)
            }
            (Self::Expression(left), Self::Expression(right)) => left == right,
            _ => false,
        }
    }

    pub fn display_name(&self, context: &impl crate::SyntaxTextContext) -> String {
        match self {
            Self::Literal(value) => value.to_string(),
            Self::ConstParameter(name) => name.as_str(context).to_owned(),
            Self::ConstCall(name) => format!("{}()", name.as_str(context)),
            Self::Expression(_) => "<constant expression>".to_owned(),
        }
    }
}

#[derive(
    Debug,
    Clone,
    Default,
    syntax_trees_derive::SyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct DomainConstraint {
    pub name: Identifier,
    pub arguments: HandleSpan<TypeReferenceHandle>,
}

#[cfg(test)]
mod tests;
