use arena::{Handle, HandleSpan, RetainedArena, RetainedArena as Arena};
use std::fmt;
use std::ops::{Deref, DerefMut};
use symbols::SymbolHandle;

use crate::source_resolved::name::DiagnosticName;

pub(crate) mod display;
#[cfg(test)]
pub(crate) mod tests;

pub type TypeReferenceHandle = Handle<TypeReferenceNode>;

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct OperandLifetimeOwner {
    pub declaration: SymbolHandle,
}
pub type OperandLifetimeOwnerHandle = Handle<OperandLifetimeOwner>;

#[derive(Debug, Clone, PartialEq, Eq, Default, record_storage::Record)]
pub struct GenericApplicationOrigin {
    pub instance: Handle<TypeReference>,
    pub application: Handle<TypeReference>,
}

#[derive(Debug, Clone, PartialEq, Eq, Default, record_storage::Record)]
pub struct AliasUseProvenance {
    pub declaration_source: source_text::SourceSpan,
    pub definition_references: Vec<source_text::SourceSpan>,
}

#[derive(Debug, Clone, PartialEq, Eq, Default, record_storage::Record)]
pub enum TypeReference {
    Reference(ReferenceTypeReference),
    Constrained(ConstrainedTypeReference),
    FixedArray(FixedArrayTypeReference),
    Slice(SliceTypeReference),
    Generic(GenericTypeReference),
    ConstExpression(ConstExpressionTypeReference),
    Callable {
        contract: crate::source_resolved::callable_values::RuntimeCallableContractHandle,
        supplied_operand_owner: OperandLifetimeOwnerHandle,
    },
    Named {
        symbol: SymbolHandle,
        name: DiagnosticName,
        supplied_operand_owner: OperandLifetimeOwnerHandle,
    },
    #[default]
    Unit,
    AliasUse {
        expansion: Box<TypeReference>,
        application: Box<TypeReference>,
        provenance: Box<AliasUseProvenance>,
        supplied_operand_owner: OperandLifetimeOwnerHandle,
    },
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct ConstExpressionTypeReference {
    pub expression: crate::source_resolved::expression::ExpressionHandle,
    pub supplied_operand_owner: OperandLifetimeOwnerHandle,
    pub lexical_owner: SymbolHandle,
}

impl ConstExpressionTypeReference {
    pub fn new(expression: crate::source_resolved::expression::ExpressionHandle) -> Self {
        Self {
            expression,
            ..Self::default()
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct ReferenceTypeReference {
    pub storage: ReferenceTypeReferenceStorage,
}

#[derive(Debug, Clone, PartialEq, Eq, Default, record_storage::Record)]
pub struct ReferenceTypeReferenceStorage {
    pub supplied_operand_owner: OperandLifetimeOwnerHandle,
    pub referee: Handle<TypeReference>,
    pub access: language_core::ReferenceAccess,
    pub lifetime: Option<DiagnosticName>,
}

deref_to_storage!(ReferenceTypeReference => ReferenceTypeReferenceStorage);

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct ConstrainedTypeReference {
    pub storage: ConstrainedTypeReferenceStorage,
}

#[derive(Debug, Clone, PartialEq, Eq, Default, record_storage::Record)]
pub struct ConstrainedTypeReferenceStorage {
    pub supplied_operand_owner: OperandLifetimeOwnerHandle,
    pub base_type: Handle<TypeReference>,
    pub constraints: HandleSpan<TypeConstraint>,
}

deref_to_storage!(ConstrainedTypeReference => ConstrainedTypeReferenceStorage);

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct FixedArrayTypeReference {
    pub storage: Box<FixedArrayTypeReferenceStorage>,
}

impl FixedArrayTypeReference {
    pub fn new(storage: FixedArrayTypeReferenceStorage) -> Self {
        Self {
            storage: Box::new(storage),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Default, record_storage::Record)]
pub struct FixedArrayTypeReferenceStorage {
    pub supplied_operand_owner: OperandLifetimeOwnerHandle,
    pub element_type: Handle<TypeReference>,
    pub length: FixedArrayLength,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub enum FixedArrayLength {
    Literal(usize),
    Expression(Handle<TypeReference>),
    ConstParameter {
        symbol: SymbolHandle,
        name: DiagnosticName,
    },
    ConstCall {
        machine: SymbolHandle,
        name: DiagnosticName,
    },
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

impl fmt::Display for FixedArrayLength {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Literal(value) => write!(formatter, "{value}"),
            Self::Expression(_) => formatter.write_str("<constant expression>"),
            Self::ConstParameter { name, .. } => write!(formatter, "{name}"),
            Self::ConstCall { name, .. } => write!(formatter, "{name}()"),
        }
    }
}

deref_to_storage!(FixedArrayTypeReference => FixedArrayTypeReferenceStorage);

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct SliceTypeReference {
    pub storage: SliceTypeReferenceStorage,
}

#[derive(Debug, Clone, PartialEq, Eq, Default, record_storage::Record)]
pub struct SliceTypeReferenceStorage {
    pub supplied_operand_owner: OperandLifetimeOwnerHandle,
    pub element_type: Handle<TypeReference>,
}

deref_to_storage!(SliceTypeReference => SliceTypeReferenceStorage);

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct GenericTypeReference {
    pub storage: Box<GenericTypeReferenceStorage>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct GenericTypeReferenceStorage {
    pub supplied_operand_owner: OperandLifetimeOwnerHandle,
    /* The retained receiving application, independent of shared argument storage. */
    pub receiving_application: ReceivingApplicationHandle,
    pub base_symbol: SymbolHandle,
    pub base_name: DiagnosticName,
    pub lifetime_arguments: Vec<DiagnosticName>,
    pub arguments: HandleSpan<TypeReference>,
    /// Explicit names for hidden slots in this parameter or local's annotation.
    pub openings: HandleSpan<PackageOpening>,
}

#[derive(Default, Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct PackageOpening {
    /// Position in the declaration telescope, including its hidden parameters.
    pub position: u32,
    pub name: DiagnosticName,
    pub symbol: SymbolHandle,
}

deref_to_storage!(GenericTypeReference => GenericTypeReferenceStorage);

impl GenericTypeReference {
    pub fn new(storage: GenericTypeReferenceStorage) -> Self {
        Self {
            storage: Box::new(storage),
        }
    }

    /// Opening a hidden slot contributes no argument to the public type.
    pub fn opens_bare_package(&self) -> bool {
        !self.openings.is_empty() && self.arguments.is_empty() && self.lifetime_arguments.is_empty()
    }
}

pub type ReceivingApplicationHandle = Handle<ReceivingApplication>;

/* Pending declaration custody, not another language type or a selected value. */
#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct ReceivingApplication {
    pub name: DiagnosticName,
    pub selected: SymbolHandle,
    pub arguments: HandleSpan<TypeReference>,
    pub parameters: HandleSpan<crate::source_resolved::data::TypeParameter>,
    pub conflict: Option<ReceivingApplicationConflict>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct ReceivingApplicationConflict {
    pub attempted_declaration: SymbolHandle,
    pub attempted_arguments: HandleSpan<TypeReference>,
}

/* Copying/moving type storage keeps its receiving records under the same owner. */
#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct TypeReferenceArena {
    pub package_openings: RetainedArena<PackageOpening>,
    references: RetainedArena<TypeReference>,
    pub receiving_applications: RetainedArena<ReceivingApplication>,
}

impl TypeReferenceArena {
    /// The package immediately owned or borrowed by this binding. An
    /// opening inside a type argument or an element type does not belong to it.
    pub fn annotation_opening_span<'a>(
        &'a self,
        mut reference: &'a TypeReference,
    ) -> HandleSpan<PackageOpening> {
        loop {
            match reference {
                TypeReference::Generic(generic) => return generic.openings,
                TypeReference::Reference(borrow) => reference = self.get(borrow.referee),
                TypeReference::Constrained(qualified) => reference = self.get(qualified.base_type),
                TypeReference::AliasUse { expansion, .. } => reference = expansion,
                _ => return HandleSpan::empty(),
            }
        }
    }

    pub fn annotation_openings(&self, reference: &TypeReference) -> &[PackageOpening] {
        if self.package_openings.is_empty() {
            return &[];
        }
        self.package_openings
            .span_or_empty(self.annotation_opening_span(reference))
    }
}

impl Deref for TypeReferenceArena {
    type Target = RetainedArena<TypeReference>;
    fn deref(&self) -> &Self::Target {
        &self.references
    }
}

impl DerefMut for TypeReferenceArena {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.references
    }
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct TypeReferenceTable {
    nodes: TypeReferenceNodeStorage,
    spans: TypeReferenceSpanStorage,
    supplied_operand_owners: RetainedArena<SuppliedOperandOwner>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
struct SuppliedOperandOwner {
    reference: TypeReferenceHandle,
    owner: OperandLifetimeOwnerHandle,
    lexical_owner: SymbolHandle,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
struct TypeReferenceNodeStorage {
    type_references: RetainedArena<TypeReferenceNode>,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
struct TypeReferenceSpanStorage {
    type_reference_handles: RetainedArena<TypeReferenceHandle>,
    constraints: RetainedArena<TypeConstraintNode>,
}

impl TypeReferenceTable {
    pub fn new() -> Self {
        Self {
            nodes: TypeReferenceNodeStorage {
                type_references: RetainedArena::new(),
            },
            spans: TypeReferenceSpanStorage {
                type_reference_handles: RetainedArena::new(),
                constraints: RetainedArena::new(),
            },
            supplied_operand_owners: RetainedArena::new(),
        }
    }

    pub fn reserve(&mut self, type_references: usize, constraints: usize) {
        self.nodes.type_references.reserve(type_references);
        self.spans
            .type_reference_handles
            .reserve(type_references / 2);
        self.spans.constraints.reserve(constraints);
    }

    pub fn insert(&mut self, type_reference: TypeReferenceNode) -> TypeReferenceHandle {
        self.nodes.type_references.insert(type_reference)
    }

    fn supplied_operand_owner_row(
        &self,
        reference: TypeReferenceHandle,
    ) -> Option<&SuppliedOperandOwner> {
        if !reference.is_valid() || self.supplied_operand_owners.is_empty() {
            return None;
        }
        let target = reference.arena_index();
        let slot = self
            .supplied_operand_owners
            .partition_point(|row| row.reference.arena_index() < target);
        self.supplied_operand_owners
            .iter_from(slot)
            .next()
            .and_then(|(_, row)| (row.reference == reference).then_some(row))
    }

    pub fn supplied_operand_owner(
        &self,
        reference: TypeReferenceHandle,
    ) -> OperandLifetimeOwnerHandle {
        self.supplied_operand_owner_row(reference)
            .map_or_else(Default::default, |row| row.owner)
    }

    pub fn operand_lexical_owner(&self, reference: TypeReferenceHandle) -> SymbolHandle {
        self.supplied_operand_owner_row(reference)
            .map_or_else(Default::default, |row| row.lexical_owner)
    }

    pub fn insert_type_reference_handles(
        &mut self,
        type_references: impl IntoIterator<Item = TypeReferenceHandle>,
    ) -> HandleSpan<TypeReferenceHandle> {
        self.spans
            .type_reference_handles
            .insert_many(type_references)
    }

    pub fn reserve_type_reference_handles(
        &mut self,
        count: u32,
    ) -> HandleSpan<TypeReferenceHandle> {
        if count == 0 {
            return HandleSpan::empty();
        }
        self.spans.type_reference_handles.insert_many(
            std::iter::repeat_with(TypeReferenceHandle::invalid)
                .take(usize::try_from(count).expect("type reference handle span count overflow")),
        )
    }

    pub fn set_type_reference_handle_at_offset(
        &mut self,
        type_references: HandleSpan<TypeReferenceHandle>,
        offset: u32,
        type_reference: TypeReferenceHandle,
    ) {
        *self
            .spans
            .type_reference_handles
            .get_mut(type_references.handle_at(offset)) = type_reference;
    }

    pub fn insert_constraints(
        &mut self,
        constraints: impl IntoIterator<Item = TypeConstraintNode>,
    ) -> HandleSpan<TypeConstraintNode> {
        self.spans.constraints.insert_many(constraints)
    }

    pub fn reserve_constraints(&mut self, count: u32) -> HandleSpan<TypeConstraintNode> {
        if count == 0 {
            return HandleSpan::empty();
        }
        self.spans.constraints.insert_many(
            std::iter::repeat_with(TypeConstraintNode::default)
                .take(usize::try_from(count).expect("type constraint span count overflow")),
        )
    }

    pub fn set_constraint_at_offset(
        &mut self,
        constraints: HandleSpan<TypeConstraintNode>,
        offset: u32,
        constraint: TypeConstraintNode,
    ) {
        *self
            .spans
            .constraints
            .get_mut(constraints.handle_at(offset)) = constraint;
    }

    fn insert_type_reference_handle_span_from_trees(
        &mut self,
        type_references: &[TypeReference],
        expressions: &mut crate::source_resolved::expression::ExpressionTable,
        source_generic_arguments: &Arena<TypeReference>,
        source_constraints: &Arena<TypeConstraint>,
        source_expressions: crate::source_resolved::expression::ExpressionSource<'_>,
    ) -> HandleSpan<TypeReferenceHandle> {
        if type_references.is_empty() {
            return HandleSpan::empty();
        }
        let span = self.reserve_type_reference_handles(
            type_references
                .len()
                .try_into()
                .expect("type reference handle span count overflow"),
        );

        for (offset, type_reference) in type_references.iter().enumerate() {
            let type_reference = self.insert_tree_from_source(
                type_reference,
                expressions,
                source_generic_arguments,
                source_constraints,
                source_expressions,
            );
            self.set_type_reference_handle_at_offset(
                span,
                offset
                    .try_into()
                    .expect("type reference handle span count overflow"),
                type_reference,
            );
        }

        span
    }

    fn insert_constraint_span_from_tree(
        &mut self,
        constraints: HandleSpan<TypeConstraint>,
        expressions: &mut crate::source_resolved::expression::ExpressionTable,
        source_type_references: &Arena<TypeReference>,
        source_constraints: &Arena<TypeConstraint>,
        source_expressions: crate::source_resolved::expression::ExpressionSource<'_>,
    ) -> HandleSpan<TypeConstraintNode> {
        let source = source_constraints.span_or_empty(constraints);
        if source.is_empty() {
            return HandleSpan::empty();
        }
        let span = self.reserve_constraints(
            source
                .len()
                .try_into()
                .expect("type constraint span count overflow"),
        );

        for (offset, constraint) in source.iter().enumerate() {
            let constraint = TypeConstraintNode::from_tree(
                constraint,
                self,
                expressions,
                source_type_references,
                source_constraints,
                source_expressions,
            );
            self.set_constraint_at_offset(
                span,
                offset
                    .try_into()
                    .expect("type constraint span count overflow"),
                constraint,
            );
        }

        span
    }

    pub fn type_reference(&self, handle: TypeReferenceHandle) -> &TypeReferenceNode {
        self.nodes.type_references.get(handle)
    }

    pub fn type_reference_handles(
        &self,
        span: HandleSpan<TypeReferenceHandle>,
    ) -> &[TypeReferenceHandle] {
        self.spans.type_reference_handles.span_or_empty(span)
    }

    pub fn constraints(&self, span: HandleSpan<TypeConstraintNode>) -> &[TypeConstraintNode] {
        self.spans.constraints.span_or_empty(span)
    }

    pub fn type_reference_count(&self) -> usize {
        self.nodes.type_references.len()
    }

    pub fn insert_tree(
        &mut self,
        type_reference: &TypeReference,
        expressions: &mut crate::source_resolved::expression::ExpressionTable,
        source_generic_arguments: &Arena<TypeReference>,
        source_constraints: &Arena<TypeConstraint>,
        source_expressions: &crate::source_resolved::expression::ExpressionTable,
    ) -> TypeReferenceHandle {
        self.insert_tree_from_source(
            type_reference,
            expressions,
            source_generic_arguments,
            source_constraints,
            crate::source_resolved::expression::ExpressionSource::Table(source_expressions),
        )
    }

    pub(crate) fn insert_tree_from_source(
        &mut self,
        type_reference: &TypeReference,
        expressions: &mut crate::source_resolved::expression::ExpressionTable,
        source_generic_arguments: &Arena<TypeReference>,
        source_constraints: &Arena<TypeConstraint>,
        source_expressions: crate::source_resolved::expression::ExpressionSource<'_>,
    ) -> TypeReferenceHandle {
        let reference = match type_reference {
            TypeReference::Reference(reference) => {
                let referee = self.insert_tree_from_source(
                    source_generic_arguments.get(reference.referee),
                    expressions,
                    source_generic_arguments,
                    source_constraints,
                    source_expressions,
                );
                self.insert(TypeReferenceNode::Reference {
                    referee,
                    access: reference.access,
                    lifetime: reference.lifetime.clone(),
                })
            }
            TypeReference::Constrained(constrained) => {
                let base_type = self.insert_tree_from_source(
                    source_generic_arguments.get(constrained.base_type),
                    expressions,
                    source_generic_arguments,
                    source_constraints,
                    source_expressions,
                );
                let constraints = self.insert_constraint_span_from_tree(
                    constrained.constraints,
                    expressions,
                    source_generic_arguments,
                    source_constraints,
                    source_expressions,
                );
                self.insert(TypeReferenceNode::Constrained {
                    base_type,
                    constraints,
                })
            }
            TypeReference::FixedArray(fixed_array) => {
                let element_type = self.insert_tree_from_source(
                    source_generic_arguments.get(fixed_array.element_type),
                    expressions,
                    source_generic_arguments,
                    source_constraints,
                    source_expressions,
                );
                self.insert(TypeReferenceNode::FixedArray {
                    element_type,
                    length: fixed_array.length.clone(),
                })
            }
            TypeReference::Slice(slice) => {
                let element_type = self.insert_tree_from_source(
                    source_generic_arguments.get(slice.element_type),
                    expressions,
                    source_generic_arguments,
                    source_constraints,
                    source_expressions,
                );
                self.insert(TypeReferenceNode::Slice { element_type })
            }
            TypeReference::Generic(generic) if generic.opens_bare_package() => {
                self.insert(TypeReferenceNode::Named {
                    symbol: generic.base_symbol,
                    name: generic.base_name.clone(),
                })
            }
            TypeReference::Generic(generic) => {
                let arguments = self.insert_type_reference_handle_span_from_trees(
                    source_generic_arguments.span_or_empty(generic.arguments),
                    expressions,
                    source_generic_arguments,
                    source_constraints,
                    source_expressions,
                );
                self.insert(TypeReferenceNode::Generic {
                    base_symbol: generic.base_symbol,
                    base_name: generic.base_name.clone(),
                    lifetime_arguments: generic.lifetime_arguments.clone(),
                    arguments,
                })
            }
            TypeReference::ConstExpression(expression) => {
                let expression = match source_expressions {
                    crate::expression::ExpressionSource::Own => expression.expression,
                    crate::expression::ExpressionSource::Table(_) => {
                        source_expressions.copy_into(expressions, expression.expression)
                    }
                };
                self.insert(TypeReferenceNode::ConstExpression(expression))
            }
            TypeReference::Callable { contract, .. } => self.insert(TypeReferenceNode::Callable {
                contract: *contract,
            }),
            TypeReference::Named { symbol, name, .. } => self.insert(TypeReferenceNode::Named {
                symbol: *symbol,
                name: name.clone(),
            }),
            TypeReference::Unit => self.insert(TypeReferenceNode::Unit),
            TypeReference::AliasUse {
                expansion,
                application,
                provenance,
                ..
            } => {
                let expansion = self.insert_tree_from_source(
                    expansion,
                    expressions,
                    source_generic_arguments,
                    source_constraints,
                    source_expressions,
                );
                let application = self.insert_tree_from_source(
                    application,
                    expressions,
                    source_generic_arguments,
                    source_constraints,
                    source_expressions,
                );
                self.insert(TypeReferenceNode::AliasUse {
                    expansion,
                    application,
                    declaration_source: provenance.declaration_source,
                    definition_references: provenance.definition_references.clone(),
                })
            }
        };
        let owner = type_reference.supplied_operand_owner();
        let lexical_owner = type_reference.operand_lexical_owner();
        if owner.is_valid() || lexical_owner.is_valid() {
            self.supplied_operand_owners.insert(SuppliedOperandOwner {
                reference,
                owner,
                lexical_owner,
            });
        }
        reference
    }
}

impl TypeReference {
    pub fn supplied_operand_owner(&self) -> OperandLifetimeOwnerHandle {
        match self {
            Self::Reference(reference) => reference.supplied_operand_owner,
            Self::Constrained(reference) => reference.supplied_operand_owner,
            Self::FixedArray(reference) => reference.supplied_operand_owner,
            Self::Slice(reference) => reference.supplied_operand_owner,
            Self::Generic(reference) => reference.supplied_operand_owner,
            Self::Named {
                supplied_operand_owner,
                ..
            }
            | Self::Callable {
                supplied_operand_owner,
                ..
            }
            | Self::AliasUse {
                supplied_operand_owner,
                ..
            } => *supplied_operand_owner,
            Self::ConstExpression(expression) => expression.supplied_operand_owner,
            Self::Unit => OperandLifetimeOwnerHandle::invalid(),
        }
    }

    pub fn operand_lexical_owner(&self) -> SymbolHandle {
        let mut current = self;
        while let Self::AliasUse { expansion, .. } = current {
            current = expansion;
        }
        match current {
            Self::ConstExpression(expression) => expression.lexical_owner,
            _ => SymbolHandle::invalid(),
        }
    }

    pub fn retain_supplied_operand_owner(&mut self, owner: OperandLifetimeOwnerHandle) {
        match self {
            Self::Reference(reference) => reference.supplied_operand_owner = owner,
            Self::Constrained(reference) => reference.supplied_operand_owner = owner,
            Self::FixedArray(reference) => reference.supplied_operand_owner = owner,
            Self::Slice(reference) => reference.supplied_operand_owner = owner,
            Self::Generic(reference) => reference.supplied_operand_owner = owner,
            Self::Named {
                supplied_operand_owner,
                ..
            }
            | Self::Callable {
                supplied_operand_owner,
                ..
            }
            | Self::AliasUse {
                supplied_operand_owner,
                ..
            } => *supplied_operand_owner = owner,
            Self::ConstExpression(expression) => expression.supplied_operand_owner = owner,
            Self::Unit => {}
        }
    }
}

impl Default for TypeReferenceTable {
    fn default() -> Self {
        Self::new()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Default, record_storage::Record)]
pub enum TypeReferenceNode {
    Reference {
        referee: TypeReferenceHandle,
        access: language_core::ReferenceAccess,
        lifetime: Option<DiagnosticName>,
    },
    Constrained {
        base_type: TypeReferenceHandle,
        constraints: HandleSpan<TypeConstraintNode>,
    },
    FixedArray {
        element_type: TypeReferenceHandle,
        length: FixedArrayLength,
    },
    Slice {
        element_type: TypeReferenceHandle,
    },
    Generic {
        base_symbol: SymbolHandle,
        base_name: DiagnosticName,
        lifetime_arguments: Vec<DiagnosticName>,
        arguments: HandleSpan<TypeReferenceHandle>,
    },
    ConstExpression(crate::source_resolved::expression::ExpressionHandle),
    Callable {
        contract: crate::source_resolved::callable_values::RuntimeCallableContractHandle,
    },
    Named {
        symbol: SymbolHandle,
        name: DiagnosticName,
    },
    #[default]
    Unit,
    AliasUse {
        expansion: TypeReferenceHandle,
        application: TypeReferenceHandle,
        declaration_source: source_text::SourceSpan,
        definition_references: Vec<source_text::SourceSpan>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub enum TypeConstraint {
    Named(DiagnosticName),

    ArithmeticDomain(numerics::arithmetic::ArithmeticDomain),
    Domain(DomainConstraint),
}

#[derive(Debug, Clone, PartialEq, Eq, Default, record_storage::Record)]
pub struct DomainConstraint {
    pub name: DiagnosticName,
    pub arguments: HandleSpan<TypeReference>,
    pub receiving_application: ReceivingApplicationHandle,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub enum TypeConstraintNode {
    Named(DiagnosticName),

    ArithmeticDomain(numerics::arithmetic::ArithmeticDomain),
    Domain(DomainConstraintNode),
}

#[derive(Debug, Clone, PartialEq, Eq, Default, record_storage::Record)]
pub struct DomainConstraintNode {
    pub name: DiagnosticName,
    pub arguments: HandleSpan<TypeReferenceHandle>,
}

impl TypeConstraintNode {
    fn from_tree(
        constraint: &TypeConstraint,
        type_references: &mut TypeReferenceTable,
        expressions: &mut crate::source_resolved::expression::ExpressionTable,
        source_type_references: &Arena<TypeReference>,
        source_constraints: &Arena<TypeConstraint>,
        source_expressions: crate::source_resolved::expression::ExpressionSource<'_>,
    ) -> Self {
        match constraint {
            TypeConstraint::Named(name) => Self::Named(name.clone()),

            TypeConstraint::ArithmeticDomain(domain) => Self::ArithmeticDomain(*domain),
            TypeConstraint::Domain(domain) => Self::Domain(DomainConstraintNode {
                name: domain.name.clone(),
                arguments: type_references.insert_type_reference_handle_span_from_trees(
                    source_type_references.span_or_empty(domain.arguments),
                    expressions,
                    source_type_references,
                    source_constraints,
                    source_expressions,
                ),
            }),
        }
    }
}

impl Default for TypeConstraintNode {
    fn default() -> Self {
        Self::Named(DiagnosticName::default())
    }
}

impl Default for TypeConstraint {
    fn default() -> Self {
        Self::Named(DiagnosticName::default())
    }
}

pub use symbols::PrimitiveType;

#[cfg(test)]
mod scalar_identity_tests;

impl TypeReference {
    pub fn primitive_type(
        &self,
        symbols: &crate::source_symbols::SymbolTable,
    ) -> Option<PrimitiveType> {
        let mut current = self;
        while let TypeReference::AliasUse { expansion, .. } = current {
            current = expansion;
        }
        match current {
            TypeReference::Named { symbol, .. } => symbols.primitive_type(*symbol),
            TypeReference::AliasUse { .. } => unreachable!("AliasUse peeled above"),
            TypeReference::Reference(_)
            | TypeReference::Constrained(_)
            | TypeReference::FixedArray(_)
            | TypeReference::Slice(_)
            | TypeReference::Generic(_)
            | TypeReference::ConstExpression(_)
            | TypeReference::Callable { .. }
            | TypeReference::Unit => None,
        }
    }
}
