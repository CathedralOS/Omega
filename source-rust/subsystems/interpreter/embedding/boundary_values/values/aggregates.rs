// Aggregate schema planning, leaf-path enumeration, and stored-carrier validation for `TerminalAggregateValue`.

use super::TerminalAggregateValue;
use crate::boundary::errors::{TerminalInterpretError, malformed};
use semantic_vocabulary::{CanonicalStructuralPathSegment as Path, StructuralTypeId};
use terminal_psi::{
    StructuralFieldDeclaration, StructuralFieldType, StructuralRecordStorage,
    StructuralTypeDeclaration, StructuralTypeShape,
};

const IDENTITY_NODE_INLINE_LIMIT: usize = 16;
const EMPTY_SLOT: u32 = u32::MAX;

fn structural_type_id_hash(type_id: StructuralTypeId) -> u64 {
    std::hash::BuildHasher::hash_one(&arena::BuildIndexHasher, type_id)
}

// Maps `StructuralTypeId` to its `AggregatePlan::nodes` index. Scans linearly
// while small (<= 16 types) and switches to a power-of-two open-addressed slot
// table once a schema grows past `IDENTITY_NODE_INLINE_LIMIT`.
#[derive(Default)]
struct IdentityNodeTable {
    entries: Vec<(StructuralTypeId, usize)>,
    slots: Option<std::sync::Arc<[u32]>>, // `EMPTY_SLOT` marks vacant buckets; length is always a power of two.
}

impl IdentityNodeTable {
    fn get(&self, type_id: StructuralTypeId) -> Option<usize> {
        let Some(slots) = self.slots.as_deref() else {
            return self
                .entries
                .iter()
                .find(|(existing_id, _)| *existing_id == type_id)
                .map(|(_, node_index)| *node_index);
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (structural_type_id_hash(type_id) as usize) & slot_mask;
        loop {
            let raw_index = slots[slot_position];
            if raw_index == EMPTY_SLOT {
                return None;
            }
            let entry_index = raw_index as usize;
            if self.entries[entry_index].0 == type_id {
                return Some(self.entries[entry_index].1);
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
    }

    fn rebuild_slots(&mut self, slot_count: usize) {
        let mut slots = vec![EMPTY_SLOT; slot_count];
        let slot_mask = slot_count - 1;
        for (entry_index, (type_id, _)) in self.entries.iter().copied().enumerate() {
            let slot_value = u32::try_from(entry_index).expect("identity node table exceeds u32");
            let mut slot_position = (structural_type_id_hash(type_id) as usize) & slot_mask;
            while slots[slot_position] != EMPTY_SLOT {
                slot_position = (slot_position + 1) & slot_mask;
            }
            slots[slot_position] = slot_value;
        }
        self.slots = Some(std::sync::Arc::from(slots));
    }

    fn insert(&mut self, type_id: StructuralTypeId, node_index: usize) {
        let entry_index = self.entries.len();
        self.entries.push((type_id, node_index));
        if let Some(slots) = self.slots.as_mut().and_then(std::sync::Arc::get_mut) {
            if self.entries.len() * 2 >= slots.len() {
                let next_slot_count = (slots.len() * 2).max(32);
                self.rebuild_slots(next_slot_count);
            } else {
                let slot_value =
                    u32::try_from(entry_index).expect("identity node table exceeds u32");
                let slot_mask = slots.len() - 1;
                let mut slot_position = (structural_type_id_hash(type_id) as usize) & slot_mask;
                while slots[slot_position] != EMPTY_SLOT {
                    slot_position = (slot_position + 1) & slot_mask;
                }
                slots[slot_position] = slot_value;
            }
        } else if self.entries.len() > IDENTITY_NODE_INLINE_LIMIT {
            self.rebuild_slots(64);
        }
    }
}

/// The case result carrier represents a selected case and its payload fields.
pub(crate) fn result_cases(
    shape: &StructuralTypeShape,
) -> Option<&[terminal_psi::StructuralCaseDeclaration]> {
    match shape {
        StructuralTypeShape::Sum { cases } => Some(cases),
        StructuralTypeShape::TargetSum { fields, cases, .. } if fields.is_empty() => Some(cases),
        StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::PrimitiveScalar(_)
        | StructuralTypeShape::ByteSequence(_)
        | StructuralTypeShape::ElementView { .. }
        | StructuralTypeShape::Record { .. }
        | StructuralTypeShape::FixedArray { .. }
        | StructuralTypeShape::Mixed { .. }
        | StructuralTypeShape::TargetSum { .. }
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::TypeParameter => None,
    }
}

enum Element {
    Scalar,
    Structural(usize),
}

enum Shape<'declaration> {
    Scalar(StructuralFieldType),
    Record(Vec<(&'declaration StructuralFieldDeclaration, Element)>),
    Array { element: usize, length: u64 },
    Sum,
}

struct Node<'declaration> {
    shape: Shape<'declaration>,
    count: Option<u64>, // `None` if leaf count overflowed u64; an outer zero-length array still collapses this to `Some(0)`.
    requires_erased_establishment: bool,
}

pub(crate) struct AggregatePlan<'declaration> {
    nodes: Vec<Node<'declaration>>, // Post-order DAG of validated type declarations; `root` is the last node.
    root: usize,
}

enum Visit<'declaration> {
    Node(usize),
    Field(
        &'declaration StructuralFieldDeclaration,
        &'declaration Element,
    ),
    Element {
        node: usize,
        index: u64,
        length: u64,
    },
    Pop,
}

impl<'declaration> AggregatePlan<'declaration> {
    pub(crate) fn is_plain_leaf(field: &StructuralFieldType) -> bool {
        field.scalar_type().is_some()
            || field
                .byte_sequence_carrier()
                .is_some_and(|carrier| carrier.is_shared_readable_view())
    }

    pub(crate) fn new(
        declaration: &'declaration StructuralTypeDeclaration,
        lookup: impl Fn(StructuralTypeId) -> Option<&'declaration StructuralTypeDeclaration>,
    ) -> Result<Self, TerminalInterpretError> {
        Self::build(declaration, lookup, false)
    }

    /// Admission checks all possible cases. Their selected leaves are validated
    /// and written together when the concrete result arrives.
    pub(crate) fn supports_host_result(
        declaration: &'declaration StructuralTypeDeclaration,
        lookup: impl Fn(StructuralTypeId) -> Option<&'declaration StructuralTypeDeclaration>,
    ) -> bool {
        Self::build(declaration, lookup, true).is_ok()
    }

    fn build(
        declaration: &'declaration StructuralTypeDeclaration,
        lookup: impl Fn(StructuralTypeId) -> Option<&'declaration StructuralTypeDeclaration>,
        allow_cases: bool,
    ) -> Result<Self, TerminalInterpretError> {
        if declaration.quotient_carrier.is_some() {
            return Err(malformed());
        }
        match &declaration.shape {
            StructuralTypeShape::PrimitiveScalar(scalar) => {
                let field_type = declaration
                    .scalar_restriction
                    .clone()
                    .unwrap_or(StructuralFieldType::Scalar(*scalar));
                if field_type.scalar_type() != Some(*scalar) {
                    return Err(malformed());
                }
                return Ok(Self {
                    nodes: vec![Node {
                        shape: Shape::Scalar(field_type),
                        count: Some(1),
                        requires_erased_establishment: false,
                    }],
                    root: 0,
                });
            }
            StructuralTypeShape::ByteSequence(carrier) if carrier.is_shared_readable_view() => {
                return Ok(Self {
                    nodes: vec![Node {
                        shape: Shape::Scalar(StructuralFieldType::ByteSequence(*carrier)),
                        count: Some(1),
                        requires_erased_establishment: false,
                    }],
                    root: 0,
                });
            }
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::ElementView { .. }
            | StructuralTypeShape::Record { .. }
            | StructuralTypeShape::FixedArray { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. }
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => {}
        }
        // Iterative post-order build: `active` tracks the current DFS stack so
        // cyclic type graphs are rejected even when hidden behind a zero-length array.
        let mut nodes: Vec<Node<'declaration>> = Vec::new();
        let mut node_index_by_identity = IdentityNodeTable::default();
        let mut active = Vec::new();
        let mut pending = vec![(declaration, false)];
        while let Some((declaration, finish)) = pending.pop() {
            if node_index_by_identity.get(declaration.id).is_some() {
                continue;
            }
            if !finish {
                if declaration.quotient_carrier.is_some() || active.contains(&declaration.id) {
                    return Err(malformed());
                }
                active.push(declaration.id);
                pending.push((declaration, true));
                let mut child = |identity| {
                    if node_index_by_identity.get(identity).is_some() {
                        return Ok(());
                    }
                    let declaration = lookup(identity)
                        .filter(|declaration| declaration.id == identity)
                        .ok_or(malformed())?;
                    pending.push((declaration, false));
                    Ok::<_, TerminalInterpretError>(())
                };
                let mut add_fields = |fields: &[StructuralFieldDeclaration]| {
                    for field in fields
                        .iter()
                        .rev()
                        .filter(|field| !field.relevance.is_erased())
                    {
                        if let StructuralFieldType::Structural(identity) = field.field_type {
                            child(identity)?;
                        } else if !Self::is_plain_leaf(&field.field_type) {
                            return Err(malformed());
                        }
                    }
                    Ok(())
                };
                match &declaration.shape {
                    StructuralTypeShape::PrimitiveScalar(_) => {}
                    StructuralTypeShape::ByteSequence(carrier)
                        if carrier.is_shared_readable_view() => {}
                    StructuralTypeShape::ElementView {
                        element,
                        access: None | Some(terminal_psi::StructuralAccess::SharedBorrow),
                    } => child(*element)?,
                    StructuralTypeShape::Record { fields, storage } => {
                        if matches!(
                            storage,
                            StructuralRecordStorage::AccessView(_)
                                | StructuralRecordStorage::Accessor(_)
                        ) {
                            return Err(malformed());
                        }
                        add_fields(fields)?;
                    }
                    StructuralTypeShape::FixedArray { element, .. } => child(*element)?,
                    shape if allow_cases => {
                        let cases = result_cases(shape).ok_or(malformed())?;
                        for case in cases {
                            if case.fields.iter().any(|field| field.relevance.is_erased()) {
                                return Err(malformed());
                            }
                            add_fields(&case.fields)?;
                        }
                    }
                    StructuralTypeShape::Opaque
                    | StructuralTypeShape::BorrowingOpaque { .. }
                    | StructuralTypeShape::Reference { .. }
                    | StructuralTypeShape::ByteSequence(_)
                    | StructuralTypeShape::ElementView { .. }
                    | StructuralTypeShape::Sum { .. }
                    | StructuralTypeShape::Mixed { .. }
                    | StructuralTypeShape::TargetSum { .. }
                    | StructuralTypeShape::AtomicCell(_)
                    | StructuralTypeShape::TypeParameter => return Err(malformed()),
                }
                continue;
            }
            if active.pop() != Some(declaration.id) {
                return Err(malformed());
            }
            let child = |identity| node_index_by_identity.get(identity).ok_or_else(malformed);
            let (shape, count, requires_erased_establishment) = match &declaration.shape {
                StructuralTypeShape::PrimitiveScalar(scalar) => {
                    let field_type = declaration
                        .scalar_restriction
                        .clone()
                        .unwrap_or(StructuralFieldType::Scalar(*scalar));
                    if field_type.scalar_type() != Some(*scalar) {
                        return Err(malformed());
                    }
                    (Shape::Scalar(field_type), Some(1), false)
                }
                StructuralTypeShape::ByteSequence(carrier) if carrier.is_shared_readable_view() => {
                    (
                        Shape::Scalar(StructuralFieldType::ByteSequence(*carrier)),
                        Some(1),
                        false,
                    )
                }
                StructuralTypeShape::ElementView {
                    access: None | Some(terminal_psi::StructuralAccess::SharedBorrow),
                    ..
                } => (
                    Shape::Scalar(StructuralFieldType::Structural(declaration.id)),
                    Some(1),
                    false,
                ),
                StructuralTypeShape::Record { fields, .. } => {
                    let mut members = Vec::with_capacity(fields.len());
                    let mut count = Some(0_u64);
                    let mut requires_erased = false;
                    for field in fields {
                        if field.relevance.is_erased() {
                            requires_erased = true;
                            continue;
                        }
                        let (element, leaves) = match field.field_type {
                            StructuralFieldType::Structural(identity) => {
                                let node_index = child(identity)?;
                                requires_erased |= nodes[node_index].requires_erased_establishment;
                                (Element::Structural(node_index), nodes[node_index].count)
                            }
                            StructuralFieldType::Scalar(_)
                            | StructuralFieldType::Atomic(_)
                            | StructuralFieldType::AtomicBoundedInteger(_)
                            | StructuralFieldType::BoundedInteger(_)
                            | StructuralFieldType::RefinedScalar(_)
                            | StructuralFieldType::IeeeFloat(_)
                            | StructuralFieldType::ByteSequence(_)
                            | StructuralFieldType::PredicateByteSequence { .. }
                            | StructuralFieldType::Erased { .. } => (Element::Scalar, Some(1)),
                        };
                        count = count
                            .zip(leaves)
                            .and_then(|(count, leaves)| count.checked_add(leaves));
                        members.push((field, element));
                    }
                    (Shape::Record(members), count, requires_erased)
                }
                StructuralTypeShape::FixedArray {
                    element,
                    length: terminal_psi::ArrayExtent::Literal(length),
                } => {
                    let element = child(*element)?;
                    let count = if *length == 0 {
                        Some(0)
                    } else {
                        nodes[element]
                            .count
                            .and_then(|count| count.checked_mul(*length))
                    };
                    (
                        Shape::Array {
                            element,
                            length: *length,
                        },
                        count,
                        *length != 0 && nodes[element].requires_erased_establishment,
                    )
                }
                shape if allow_cases => {
                    let cases = result_cases(shape).ok_or(malformed())?;
                    // A concrete result carries one tag and the fields of its active case.
                    // Bound every case here; materialization checks its exact active leaves.
                    let mut maximum = 1u64;
                    let mut requires_erased = false;
                    for case in cases {
                        let mut count = 1u64;
                        for field in &case.fields {
                            let leaves = match field.field_type {
                                StructuralFieldType::Structural(id) => {
                                    let node = &nodes[child(id)?];
                                    requires_erased |= node.requires_erased_establishment;
                                    node.count.ok_or(malformed())?
                                }
                                StructuralFieldType::Scalar(_)
                                | StructuralFieldType::Atomic(_)
                                | StructuralFieldType::AtomicBoundedInteger(_)
                                | StructuralFieldType::BoundedInteger(_)
                                | StructuralFieldType::RefinedScalar(_)
                                | StructuralFieldType::IeeeFloat(_)
                                | StructuralFieldType::ByteSequence(_)
                                | StructuralFieldType::PredicateByteSequence { .. }
                                | StructuralFieldType::Erased { .. } => 1,
                            };
                            count = count.checked_add(leaves).ok_or(malformed())?;
                        }
                        maximum = maximum.max(count);
                    }
                    (Shape::Sum, Some(maximum), requires_erased)
                }
                StructuralTypeShape::Opaque
                | StructuralTypeShape::BorrowingOpaque { .. }
                | StructuralTypeShape::Reference { .. }
                | StructuralTypeShape::ByteSequence(_)
                | StructuralTypeShape::ElementView { .. }
                | StructuralTypeShape::FixedArray { .. }
                | StructuralTypeShape::Sum { .. }
                | StructuralTypeShape::Mixed { .. }
                | StructuralTypeShape::TargetSum { .. }
                | StructuralTypeShape::AtomicCell(_)
                | StructuralTypeShape::TypeParameter => return Err(malformed()),
            };
            let node_index = nodes.len();
            nodes.push(Node {
                shape,
                count,
                requires_erased_establishment,
            });
            node_index_by_identity.insert(declaration.id, node_index);
        }
        let root = nodes.len().checked_sub(1).ok_or(malformed())?;
        if nodes[root].count.is_none() {
            return Err(malformed());
        }
        Ok(Self { nodes, root })
    }

    pub(crate) fn count(&self) -> Result<usize, TerminalInterpretError> {
        usize::try_from(self.nodes[self.root].count.ok_or(malformed())?).map_err(|_| malformed())
    }

    pub(crate) fn requires_erased_establishment(&self) -> bool {
        self.nodes[self.root].requires_erased_establishment
    }

    pub(crate) fn is_scalar(&self) -> bool {
        self.nodes.iter().all(|node| match &node.shape {
            Shape::Scalar(field) => field.scalar_type().is_some(),
            Shape::Record(fields) => fields.iter().all(|(field, element)| {
                !matches!(element, Element::Scalar) || field.field_type.scalar_type().is_some()
            }),
            Shape::Array { .. } => true,
            Shape::Sum => false,
        })
    }

    pub(crate) fn scalar_fields(
        &self,
        mut scalar: impl FnMut(
            &[Path],
            &StructuralFieldType,
            semantic_vocabulary::ScalarType,
        ) -> Result<(), TerminalInterpretError>,
    ) -> Result<(), TerminalInterpretError> {
        let mut pending = vec![Visit::Node(self.root)];
        let mut path = Vec::new();
        while let Some(visit) = pending.pop() {
            match visit {
                Visit::Node(index) => {
                    let node = &self.nodes[index];
                    // Skip zero-leaf subtrees (empty records or zero-length arrays) so
                    // declarations like `[Empty; u64::MAX]` never iterate over absent storage.
                    if node.count == Some(0) {
                        continue;
                    }
                    match &node.shape {
                        Shape::Scalar(field) => {
                            scalar(&path, field, field.scalar_type().ok_or(malformed())?)?
                        }
                        Shape::Record(fields) => pending.extend(
                            fields
                                .iter()
                                .rev()
                                .map(|(field, element)| Visit::Field(field, element)),
                        ),
                        Shape::Sum => return Err(malformed()),
                        Shape::Array { element, length } => pending.push(Visit::Element {
                            node: *element,
                            index: 0,
                            length: *length,
                        }),
                    }
                }
                Visit::Field(field, element) => {
                    path.push(Path::Field(field.id));
                    pending.push(Visit::Pop);
                    match element {
                        Element::Scalar => {
                            let logical = field.field_type.scalar_type().ok_or(malformed())?;
                            let stored = field
                                .storage
                                .as_ref()
                                .and_then(|storage| storage.stored_scalar())
                                .unwrap_or(logical);
                            scalar(&path, &field.field_type, stored)?;
                        }
                        Element::Structural(index) => pending.push(Visit::Node(*index)),
                    }
                }
                Visit::Element {
                    node,
                    index,
                    length,
                } => {
                    if index < length {
                        pending.push(Visit::Element {
                            node,
                            index: index + 1,
                            length,
                        });
                        path.push(Path::FixedIndex(index));
                        pending.push(Visit::Pop);
                        pending.push(Visit::Node(node));
                    }
                }
                Visit::Pop => {
                    path.pop().ok_or(malformed())?;
                }
            }
        }
        Ok(())
    }
}

fn declared_scalar_fields<'declaration>(
    declaration: &'declaration StructuralTypeDeclaration,
    selected: Option<semantic_vocabulary::StructuralCaseId>,
    count: usize,
    lookup: impl Fn(StructuralTypeId) -> Option<&'declaration StructuralTypeDeclaration>,
    mut visit: impl FnMut(
        &[Path],
        &StructuralFieldType,
        semantic_vocabulary::ScalarType,
    ) -> Result<(), TerminalInterpretError>,
) -> Result<(), TerminalInterpretError> {
    if declaration.quotient_carrier.is_some() {
        return Err(malformed());
    }
    match (&declaration.shape, selected) {
        (
            StructuralTypeShape::Record { .. }
            | StructuralTypeShape::FixedArray { .. }
            | StructuralTypeShape::PrimitiveScalar(_),
            None,
        ) => {
            let plan = AggregatePlan::new(declaration, lookup)?;
            if !plan.is_scalar() || plan.count()? != count {
                return Err(malformed());
            }
            plan.scalar_fields(visit)
        }
        (shape, Some(selected)) => {
            let cases = result_cases(shape).ok_or(malformed())?;
            let case = terminal_psi::find_structural_case(cases, selected).ok_or(malformed())?;
            if case.fields.len() != count {
                return Err(malformed());
            }
            for field in &case.fields {
                if field.relevance.is_erased() {
                    return Err(malformed());
                }
                let scalar = field.field_type.scalar_type().ok_or(malformed())?;
                let stored = field
                    .storage
                    .as_ref()
                    .and_then(|storage| storage.stored_scalar())
                    .unwrap_or(scalar);
                visit(&[Path::Field(field.id)], &field.field_type, stored)?;
            }
            Ok(())
        }
        _ => Err(malformed()),
    }
}

impl TerminalAggregateValue {
    pub(crate) fn set_declared_scalar_storage<'declaration>(
        &mut self,
        declaration: &'declaration StructuralTypeDeclaration,
        lookup: impl Fn(StructuralTypeId) -> Option<&'declaration StructuralTypeDeclaration>,
    ) -> Result<(), TerminalInterpretError> {
        if declaration.id != self.structural_type {
            return Err(malformed());
        }
        let count = self.fields.len();
        let mut fields = self.fields.iter_mut();
        declared_scalar_fields(
            declaration,
            self.result_case,
            count,
            lookup,
            |path, field_type, stored| {
                let field = fields.next().ok_or(malformed())?;
                let crate::TerminalStorageContents::Scalar {
                    value,
                    stored_scalar,
                } = &mut field.contents
                else {
                    return Err(malformed());
                };
                if field.path != path
                    || field_type.scalar_type() != Some(value.scalar_type())
                    || !value.satisfies_field(field_type)
                    || !crate::storage::primitive_storage::scalar_fits_storage(stored, value)
                {
                    return Err(malformed());
                }
                *stored_scalar = stored;
                Ok(())
            },
        )
    }

    pub(crate) fn validate_scalar_against<'declaration>(
        &self,
        declaration: &'declaration StructuralTypeDeclaration,
        lookup: impl Fn(StructuralTypeId) -> Option<&'declaration StructuralTypeDeclaration>,
    ) -> Result<(), TerminalInterpretError> {
        if declaration.id != self.structural_type {
            return Err(malformed());
        }
        let mut fields = self.fields.iter();
        declared_scalar_fields(
            declaration,
            self.result_case,
            self.fields.len(),
            lookup,
            |path, field_type, stored| {
                let field = fields.next().ok_or(malformed())?;
                let crate::TerminalStorageContents::Scalar {
                    value,
                    stored_scalar,
                } = &field.contents
                else {
                    return Err(malformed());
                };
                let stored_scalar = *stored_scalar;
                if field.path != path
                    || stored_scalar != stored
                    || field_type.scalar_type() != Some(value.scalar_type())
                    || !value.satisfies_field(field_type)
                    || !crate::storage::primitive_storage::scalar_fits_storage(stored, value)
                {
                    return Err(malformed());
                }
                Ok(())
            },
        )
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::boundary::values::TerminalScalarValue;
    use semantic_vocabulary::{
        BoundedIntegerType, IntegerSign, IntegerType, IntegerValue, ScalarType, StructuralFieldId,
    };
    use terminal_psi::{BindingRelevance, TerminalIdentityIndex};

    fn identity(value: u32) -> StructuralTypeId {
        StructuralTypeId::new(value.into()).unwrap()
    }

    fn member(value: u32) -> Path {
        Path::Field(StructuralFieldId::new(value.into()).unwrap())
    }

    fn integer(bits: u16, sign: IntegerSign) -> IntegerType {
        IntegerType::new(sign, bits).unwrap()
    }

    fn byte() -> ScalarType {
        ScalarType::Integer(integer(8, IntegerSign::Unsigned))
    }

    fn signed() -> ScalarType {
        ScalarType::Integer(integer(64, IntegerSign::Signed))
    }

    fn byte_value(value: u64) -> TerminalScalarValue {
        TerminalScalarValue::Integer {
            scalar_type: integer(8, IntegerSign::Unsigned),
            value: IntegerValue::Unsigned(value.into()),
        }
    }

    fn signed_value(value: i64) -> TerminalScalarValue {
        TerminalScalarValue::Integer {
            scalar_type: integer(64, IntegerSign::Signed),
            value: IntegerValue::Signed(value.into()),
        }
    }

    fn field(value: u32, field_type: StructuralFieldType) -> StructuralFieldDeclaration {
        StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            inline_carrier: None,
            id: StructuralFieldId::new(value.into()).unwrap(),
            identity: TerminalIdentityIndex(value),
            relevance: BindingRelevance::Relevant,
            field_type,
            storage: None,
        }
    }

    fn declaration(value: u32, shape: StructuralTypeShape) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            requires: Vec::new(),
            quotient_carrier: None,
            id: identity(value),
            identity: TerminalIdentityIndex(value),
            owns_linear_claim: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            shape,
        }
    }

    fn record(value: u32, fields: Vec<StructuralFieldDeclaration>) -> StructuralTypeDeclaration {
        declaration(
            value,
            StructuralTypeShape::Record {
                fields,
                storage: StructuralRecordStorage::Packed,
            },
        )
    }

    fn array(value: u32, element: u32, length: u64) -> StructuralTypeDeclaration {
        declaration(
            value,
            StructuralTypeShape::FixedArray {
                element: identity(element),
                length: length.into(),
            },
        )
    }

    fn publish_aggregate(
        declarations: Vec<StructuralTypeDeclaration>,
        payload: TerminalAggregateValue,
    ) -> crate::engine::execution::TerminalExecution<'static> {
        use std::sync::Arc;
        let mut program = crate::engine::calls::frames::tests::empty_program();
        Arc::get_mut(&mut program)
            .unwrap()
            .fixture_module_mut()
            .types
            .structural_types = declarations;
        let mut execution = crate::engine::execution::TerminalExecution::start_with_program(
            program,
            &[],
            crate::TerminalStructuralInputs::default(),
            None,
            None,
        )
        .unwrap();
        let result = terminal_psi::StructuralOperationResult {
            place: semantic_vocabulary::PlaceId::new(1).unwrap(),
            structural_type: payload.structural_type,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
            additional_input_qualifications: Vec::new(),
            qualification_establishments: Vec::new(),
            claims: Vec::new(),
        };
        let expected = terminal_psi::BoundaryMachineResult::Structural(
            terminal_psi::BoundaryStructuralResultDeclaration {
                structural_type: result.structural_type,
                multiplicity: result.multiplicity,
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
            },
        );
        let mut boundary = crate::boundary::effects::boundary_predicates::tests::idle_boundary();
        boundary.result = expected.clone();
        let operation_result =
            terminal_psi::OperationResult::Structural(std::sync::Arc::new(result));
        execution
            .preflight_boundary_result(&boundary, &operation_result)
            .unwrap();
        execution
            .commit_boundary_result(
                &operation_result,
                &expected,
                crate::TerminalEffectResult::Aggregate(payload),
            )
            .unwrap();
        execution
    }

    struct Fixture {
        declarations: Vec<StructuralTypeDeclaration>,
        payload: TerminalAggregateValue,
    }

    impl Fixture {
        fn mixed_arrays() -> Self {
            let declarations = vec![
                record(
                    1,
                    vec![field(1, StructuralFieldType::Structural(identity(2)))],
                ),
                array(2, 3, 2),
                record(
                    3,
                    vec![
                        field(1, StructuralFieldType::Scalar(signed())),
                        field(2, StructuralFieldType::Structural(identity(4))),
                    ],
                ),
                array(4, 5, 4),
                declaration(5, StructuralTypeShape::PrimitiveScalar(byte())),
            ];
            let mut fields = Vec::new();
            for index in 0..2 {
                fields.push((
                    vec![member(1), Path::FixedIndex(index), member(1)],
                    signed_value(if index == 0 { -23_333_333_333 } else { -1 }),
                ));
                for guard in 0..4 {
                    fields.push((
                        vec![
                            member(1),
                            Path::FixedIndex(index),
                            member(2),
                            Path::FixedIndex(guard),
                        ],
                        byte_value(index * 4 + guard),
                    ));
                }
            }
            Self {
                declarations,
                payload: TerminalAggregateValue::from_scalars(identity(1), None, fields),
            }
        }

        fn lookup(&self, value: StructuralTypeId) -> Option<&StructuralTypeDeclaration> {
            self.declarations.iter().find(|row| row.id == value)
        }

        fn plan(&self) -> Result<AggregatePlan<'_>, TerminalInterpretError> {
            AggregatePlan::new(&self.declarations[0], |value| self.lookup(value))
        }

        fn validate(&self) -> Result<(), TerminalInterpretError> {
            self.payload
                .validate_scalar_against(&self.declarations[0], |value| self.lookup(value))
        }
    }

    #[test]
    fn host_return_checks_every_nested_case_before_entry() {
        let sum = |value, fields| {
            declaration(
                value,
                StructuralTypeShape::Sum {
                    cases: vec![terminal_psi::StructuralCaseDeclaration {
                        declaration_identity: Default::default(),
                        id: semantic_vocabulary::StructuralCaseId::new(1).unwrap(),
                        identity: TerminalIdentityIndex(0),
                        fields,
                    }],
                },
            )
        };
        let payload = |ty| vec![field(1, StructuralFieldType::Structural(identity(ty)))];
        let nested = sum(2, Vec::new());
        let result = sum(1, payload(2));
        assert!(AggregatePlan::supports_host_result(&result, |ty| (ty
            == nested.id)
            .then_some(&nested)));
        for unsupported in [
            sum(2, payload(2)),
            declaration(2, StructuralTypeShape::Opaque),
        ] {
            assert!(!AggregatePlan::supports_host_result(&result, |ty| (ty
                == unsupported.id)
                .then_some(&unsupported)));
        }
    }

    #[test]
    fn authored_case_results_carry_the_selected_payload_only() {
        let case = terminal_psi::StructuralCaseDeclaration {
            declaration_identity: Default::default(),
            id: semantic_vocabulary::StructuralCaseId::new(1).unwrap(),
            identity: TerminalIdentityIndex(0),
            fields: vec![field(1, StructuralFieldType::Scalar(byte()))],
        };
        let sum = |common| {
            declaration(
                1,
                StructuralTypeShape::TargetSum {
                    fields: common,
                    cases: vec![case.clone()],
                    storage: terminal_psi::StructuralSumStorage::Target(
                        terminal_psi::LayoutApplicationId(0),
                    ),
                },
            )
        };
        assert!(AggregatePlan::supports_host_result(&sum(vec![]), |_| None));
        let shared_field = field(2, StructuralFieldType::Scalar(byte()));
        assert!(!AggregatePlan::supports_host_result(
            &sum(vec![shared_field]),
            |_| None
        ));
    }

    #[test]
    fn records_arrays_and_primitives_retain_each_complete_ordered_index_path() {
        let fixture = Fixture::mixed_arrays();
        let plan = fixture.plan().unwrap();
        assert_eq!(plan.count().unwrap(), 10);
        let mut observed = Vec::new();
        plan.scalar_fields(|path, field, _| {
            observed.push((path.to_vec(), field.scalar_type().unwrap()));
            Ok(())
        })
        .unwrap();
        let expected = fixture
            .payload
            .fields
            .iter()
            .map(|field| {
                let crate::TerminalStorageContents::Scalar { value, .. } = &field.contents else {
                    panic!("the fixture supplies scalar fields");
                };
                (field.path.clone(), value.scalar_type())
            })
            .collect::<Vec<_>>();
        assert_eq!(observed, expected);
        assert!(fixture.validate().is_ok());
    }

    #[test]
    fn missing_duplicate_reordered_extra_and_out_of_range_leaves_reject() {
        let mut fixture = Fixture::mixed_arrays();
        fixture.payload.fields.pop();
        assert!(fixture.validate().is_err());

        let mut fixture = Fixture::mixed_arrays();
        fixture.payload.fields[6] = fixture.payload.fields[1].clone();
        assert!(fixture.validate().is_err());

        let mut fixture = Fixture::mixed_arrays();
        fixture.payload.fields.swap(1, 2);
        assert!(fixture.validate().is_err());

        let mut fixture = Fixture::mixed_arrays();
        fixture
            .payload
            .fields
            .push(fixture.payload.fields[0].clone());
        assert!(fixture.validate().is_err());

        let mut fixture = Fixture::mixed_arrays();
        fixture.payload.fields[5].path[1] = Path::FixedIndex(2);
        assert!(fixture.validate().is_err());

        let mut fixture = Fixture::mixed_arrays();
        fixture.payload.fields[4].path[3] = Path::FixedIndex(4);
        assert!(fixture.validate().is_err());

        let mut fixture = Fixture::mixed_arrays();
        fixture.payload.fields[1].contents =
            crate::boundary::values::scalar_contents(signed_value(0));
        assert!(fixture.validate().is_err());
    }

    #[test]
    fn primitive_declaration_restriction_is_enforced_on_every_array_element() {
        let mut fixture = Fixture::mixed_arrays();
        fixture.declarations[4].scalar_restriction =
            Some(StructuralFieldType::BoundedInteger(std::sync::Arc::new(
                BoundedIntegerType::new(
                    integer(8, IntegerSign::Unsigned),
                    IntegerValue::Unsigned(0),
                    IntegerValue::Unsigned(127),
                )
                .unwrap(),
            )));
        assert!(fixture.validate().is_ok());
        fixture.payload.fields[9].contents =
            crate::boundary::values::scalar_contents(byte_value(128));
        assert!(fixture.validate().is_err());
    }

    #[test]
    fn mixed_record_arrays_publish_each_scalar_and_byte_backing() {
        use crate::boundary::values::{StructuralRuntimePlace, StructuralScalarRuntimeField};
        let fixture = Fixture::mixed_arrays();
        let execution = publish_aggregate(fixture.declarations, fixture.payload);
        let root = StructuralRuntimePlace::from(
            execution
                .structural_values
                .get(&semantic_vocabulary::PlaceId::new(1).unwrap())
                .unwrap(),
        );
        for index in 0..2 {
            let mut parent = root.clone();
            parent.path.extend([
                terminal_psi::StructuralPathSegment::Field(TerminalIdentityIndex(1)),
                terminal_psi::StructuralPathSegment::FixedIndex(index),
            ]);
            let scalar = execution
                .structural_scalar_fields
                .get(&StructuralScalarRuntimeField::member(
                    parent.clone(),
                    StructuralFieldId::new(1).unwrap(),
                ))
                .unwrap()
                .read()
                .unwrap();
            assert_eq!(
                scalar,
                signed_value(if index == 0 { -23_333_333_333 } else { -1 })
            );
            parent.path.push(terminal_psi::StructuralPathSegment::Field(
                TerminalIdentityIndex(2),
            ));
            let bytes = execution
                .structural_byte_storage
                .get(&parent)
                .unwrap()
                .read_view()
                .unwrap();
            assert_eq!(bytes.len(), 4);
            for guard in 0..4 {
                assert_eq!(
                    u64::from(bytes.read(guard).unwrap()),
                    index * 4 + guard as u64
                );
            }
        }
    }

    #[test]
    fn multidimensional_scalar_array_keeps_full_paths_and_byte_backing() {
        let declarations = [
            array(1, 2, 2),
            array(2, 3, 2),
            declaration(3, StructuralTypeShape::PrimitiveScalar(byte())),
        ];
        let lookup = |value| declarations.iter().find(|row| row.id == value);
        let plan = AggregatePlan::new(&declarations[0], lookup).unwrap();
        let mut paths = Vec::new();
        plan.scalar_fields(|path, _, _| {
            paths.push(path.to_vec());
            Ok(())
        })
        .unwrap();
        assert_eq!(
            paths,
            vec![
                vec![Path::FixedIndex(0), Path::FixedIndex(0)],
                vec![Path::FixedIndex(0), Path::FixedIndex(1)],
                vec![Path::FixedIndex(1), Path::FixedIndex(0)],
                vec![Path::FixedIndex(1), Path::FixedIndex(1)],
            ]
        );
        let fields = paths
            .into_iter()
            .enumerate()
            .map(|(position, path)| (path, byte_value(position as u64)))
            .collect();
        let execution = publish_aggregate(
            declarations.to_vec(),
            TerminalAggregateValue::from_scalars(identity(1), None, fields),
        );
        let root = crate::boundary::values::StructuralRuntimePlace::from(
            execution
                .structural_values
                .get(&semantic_vocabulary::PlaceId::new(1).unwrap())
                .unwrap(),
        );
        for index in 0..2 {
            let mut home = root.clone();
            home.path
                .push(terminal_psi::StructuralPathSegment::FixedIndex(index));
            let bytes = execution
                .structural_byte_storage
                .get(&home)
                .unwrap()
                .read_view()
                .unwrap();
            assert_eq!(bytes.len(), 2);
            for position in 0..2 {
                assert_eq!(
                    u64::from(bytes.read(position).unwrap()),
                    index * 2 + position as u64
                );
            }
        }
    }

    #[test]
    fn zero_array_dimensions_do_not_hide_missing_cyclic_or_unsupported_elements() {
        let missing = array(1, 99, 0);
        assert!(AggregatePlan::new(&missing, |_| None).is_err());

        let cyclic = array(1, 1, 0);
        assert!(
            AggregatePlan::new(&cyclic, |value| (value == cyclic.id).then_some(&cyclic)).is_err()
        );

        for unsupported in [
            StructuralTypeShape::Reference {
                referent: identity(1),
                access: terminal_psi::StructuralAccess::SharedBorrow,
            },
            StructuralTypeShape::Sum { cases: Vec::new() },
        ] {
            let declarations = [array(1, 2, 0), declaration(2, unsupported)];
            assert!(
                AggregatePlan::new(&declarations[0], |value| declarations
                    .iter()
                    .find(|row| row.id == value))
                .is_err()
            );
        }
    }

    #[test]
    fn repeated_empty_records_publish_without_expanding_absent_storage() {
        let declarations = [array(1, 2, u64::MAX), record(2, Vec::new())];
        let lookup = |value| declarations.iter().find(|row| row.id == value);
        let plan = AggregatePlan::new(&declarations[0], lookup).unwrap();
        assert_eq!(plan.count().unwrap(), 0);
        plan.scalar_fields(|_, _, _| panic!("empty records have no scalar payload"))
            .unwrap();
        let payload = TerminalAggregateValue::from_scalars(identity(1), None, Vec::new());
        assert!(
            payload
                .validate_scalar_against(&declarations[0], lookup)
                .is_ok()
        );
        let execution = publish_aggregate(declarations.to_vec(), payload);
        assert_eq!(
            execution
                .structural_values
                .get(&semantic_vocabulary::PlaceId::new(1).unwrap())
                .unwrap()
                .structural_type,
            identity(1)
        );
    }

    #[test]
    fn outer_zero_suppresses_inner_count_overflow_without_skipping_schema_validation() {
        let mut declarations = [
            array(1, 2, 0),
            array(2, 3, u64::MAX),
            array(3, 4, u64::MAX),
            declaration(4, StructuralTypeShape::PrimitiveScalar(byte())),
        ];
        let plan = AggregatePlan::new(&declarations[0], |value| {
            declarations.iter().find(|row| row.id == value)
        })
        .unwrap();
        assert_eq!(plan.count().unwrap(), 0);
        plan.scalar_fields(|_, _, _| panic!("zero outer dimension creates no scalar instances"))
            .unwrap();
        let execution = publish_aggregate(
            declarations.to_vec(),
            TerminalAggregateValue::from_scalars(identity(1), None, Vec::new()),
        );
        assert_eq!(
            execution
                .structural_values
                .get(&semantic_vocabulary::PlaceId::new(1).unwrap())
                .unwrap()
                .structural_type,
            identity(1)
        );
        assert!(
            AggregatePlan::new(&declarations[1], |value| declarations
                .iter()
                .find(|row| row.id == value))
            .is_err()
        );
        declarations[3].shape = StructuralTypeShape::Reference {
            referent: identity(4),
            access: terminal_psi::StructuralAccess::SharedBorrow,
        };
        assert!(
            AggregatePlan::new(&declarations[0], |value| declarations
                .iter()
                .find(|row| row.id == value))
            .is_err()
        );
    }

    #[test]
    fn identity_node_table_rehashes_past_inline_limit() {
        let mut table = IdentityNodeTable::default();
        for step in (1u32..=36).rev() {
            table.insert(identity(step), (step * 3) as usize);
        }
        assert!(table.slots.is_some());
        for step in 1u32..=36 {
            assert_eq!(table.get(identity(step)), Some((step * 3) as usize));
        }
        assert_eq!(table.get(identity(999)), None);
    }
}
