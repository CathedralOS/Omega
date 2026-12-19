// We derive the complete semantic scalar and reference leaf roster of finite
// record and array storage, validating declarations beneath zero-length arrays
// while enumerating only live leaves.

use super::original_homes::rejection;
use semantic_vocabulary::{
    CanonicalStructuralPathSegment as Path, ScalarType, StructuralFieldId, StructuralTypeId,
};
use terminal_interpreter::TerminalEffectRejection;
use terminal_psi::{
    StructuralFieldType, StructuralRecordStorage, StructuralTypeDeclaration, StructuralTypeShape,
};

pub(super) struct SemanticScalarField {
    pub path: Vec<Path>,
    pub logical: ScalarType,
}

enum Visit {
    Node(usize),
    Field(Path, usize),
    Scalar(Path, ScalarType),
    Element {
        node: usize,
        index: u64,
        length: u64,
    },
    Pop,
}

pub(super) struct SemanticReferenceField {
    pub path: Vec<Path>,
    pub referent: StructuralTypeId,
    pub access: terminal_psi::StructuralAccess,
}

pub(super) struct SemanticFields {
    pub scalars: Vec<SemanticScalarField>,
    pub references: Vec<SemanticReferenceField>,
}

enum Element {
    Scalar(ScalarType),
    Structural(usize),
}

enum Shape {
    Scalar(ScalarType),
    Reference {
        referent: StructuralTypeId,
        access: terminal_psi::StructuralAccess,
    },
    Record(Vec<(StructuralFieldId, Element)>),
    Array {
        element: usize,
        length: u64,
    },
}

struct Node {
    shape: Option<Shape>, // None until children have completed; re-encountering None detects ancestry cycles.
    leaves: Option<u64>,  // Deferred inner overflow so an outer zero array still has zero leaves.
}

impl Node {
    fn shape(&self) -> Result<&Shape, TerminalEffectRejection> {
        self.shape
            .as_ref()
            .ok_or_else(|| rejection("native scalar schema has an incomplete declaration"))
    }

    fn is_empty(&self) -> bool {
        self.leaves == Some(0)
    }
}

struct Schema {
    nodes: Vec<Node>, // Validated type DAG; index 0 is always the root declaration.
    root: usize,
    leaves: usize, // Exact total of scalar + reference leaves expected from instance enumeration.
}

enum SchemaVisit<'declaration> {
    Type(StructuralTypeId),
    Complete(usize, &'declaration StructuralTypeDeclaration),
}

const IDENTITY_NODE_INLINE_LIMIT: usize = 16;

#[inline]
fn splitmix64(mut value: u64) -> u64 {
    value = value.wrapping_add(0x9e37_79b9_7f4a_7c15);
    value = (value ^ (value >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    value = (value ^ (value >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    value ^ (value >> 31)
}

const EMPTY_SLOT: u32 = u32::MAX;

#[derive(Default)]
struct IdentityNodeTable {
    entries: Vec<(StructuralTypeId, usize)>,
    slots: Option<Box<[u32]>>,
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
        let mut slot_position = (splitmix64(type_id.get()) as usize) & slot_mask;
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
        let mut slots = vec![EMPTY_SLOT; slot_count].into_boxed_slice();
        let slot_mask = slot_count - 1;
        for (entry_index, &(type_id, _)) in self.entries.iter().enumerate() {
            let slot_value = u32::try_from(entry_index).expect("identity node table exceeds u32");
            let mut slot_position = (splitmix64(type_id.get()) as usize) & slot_mask;
            while slots[slot_position] != EMPTY_SLOT {
                slot_position = (slot_position + 1) & slot_mask;
            }
            slots[slot_position] = slot_value;
        }
        self.slots = Some(slots);
    }

    fn insert(&mut self, type_id: StructuralTypeId, node_index: usize) {
        let entry_index = self.entries.len();
        self.entries.push((type_id, node_index));
        if let Some(slots) = self.slots.as_deref_mut() {
            if self.entries.len() * 2 >= slots.len() {
                let next_slot_count = (slots.len() * 2).max(32);
                self.rebuild_slots(next_slot_count);
            } else {
                let slot_value =
                    u32::try_from(entry_index).expect("identity node table exceeds u32");
                let slot_mask = slots.len() - 1;
                let mut slot_position = (splitmix64(type_id.get()) as usize) & slot_mask;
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

impl Schema {
    fn derive<'types>(
        declaration_for: impl Fn(StructuralTypeId) -> Option<&'types StructuralTypeDeclaration>,
        structural_type: StructuralTypeId,
    ) -> Result<Self, TerminalEffectRejection> {
        let mut nodes: Vec<Node> = Vec::new();
        let mut node_index_by_identity = IdentityNodeTable::default();
        let mut pending = vec![SchemaVisit::Type(structural_type)];
        while let Some(visit) = pending.pop() {
            match visit {
                SchemaVisit::Type(identity) => {
                    if let Some(existing_node_index) = node_index_by_identity.get(identity) {
                        if nodes[existing_node_index].shape.is_none() {
                            return Err(rejection(
                                "native embedded record has cyclic semantic storage",
                            ));
                        }
                        continue;
                    }
                    let declaration = declaration_for(identity)
                        .filter(|declaration| declaration.id == identity)
                        .ok_or_else(|| {
                            rejection("native embedded record has no semantic declaration")
                        })?;
                    if declaration.quotient_carrier.is_some() {
                        return Err(rejection("native import needs its exact quotient codec"));
                    }
                    let index = nodes.len();
                    nodes.push(Node {
                        shape: None,
                        leaves: None,
                    });
                    node_index_by_identity.insert(identity, index);
                    pending.push(SchemaVisit::Complete(index, declaration));
                    match &declaration.shape {
                        StructuralTypeShape::PrimitiveScalar(_)
                        | StructuralTypeShape::Reference { .. } => {}
                        StructuralTypeShape::Record { fields, storage } => {
                            if matches!(
                                storage,
                                StructuralRecordStorage::AccessView(_)
                                    | StructuralRecordStorage::Accessor(_)
                            ) {
                                return Err(rejection(
                                    "native record codec is not resolved ordinary storage",
                                ));
                            }
                            for field in fields
                                .iter()
                                .rev()
                                .filter(|field| !field.relevance.is_erased())
                            {
                                if let StructuralFieldType::Structural(child) = field.field_type {
                                    pending.push(SchemaVisit::Type(child));
                                } else {
                                    scalar_type(&field.field_type)?;
                                }
                            }
                        }
                        StructuralTypeShape::FixedArray { element, .. } => {
                            pending.push(SchemaVisit::Type(*element));
                        }
                        StructuralTypeShape::Opaque
                        | StructuralTypeShape::BorrowingOpaque { .. }
                        | StructuralTypeShape::ByteSequence(_)
                        | StructuralTypeShape::ElementView { .. }
                        | StructuralTypeShape::Sum { .. }
                        | StructuralTypeShape::Mixed { .. }
                        | StructuralTypeShape::TargetSum { .. }
                        | StructuralTypeShape::AtomicCell(_)
                        | StructuralTypeShape::TypeParameter => {
                            return Err(rejection(
                                "native embedded field needs a supported materialized record codec",
                            ));
                        }
                    }
                }
                SchemaVisit::Complete(index, declaration) => {
                    let child = |identity: StructuralTypeId| {
                        node_index_by_identity
                            .get(identity)
                            .filter(|&node_index| nodes[node_index].shape.is_some())
                            .ok_or_else(|| {
                                rejection("native scalar schema lost a completed child declaration")
                            })
                    };
                    let (shape, leaves) = match &declaration.shape {
                        StructuralTypeShape::PrimitiveScalar(logical) => {
                            (Shape::Scalar(*logical), Some(1))
                        }
                        StructuralTypeShape::Reference { referent, access } => (
                            Shape::Reference {
                                referent: *referent,
                                access: *access,
                            },
                            Some(1),
                        ),
                        StructuralTypeShape::Record { fields, .. } => {
                            let mut members = Vec::with_capacity(fields.len());
                            let mut leaves = Some(0_u64);
                            for field in fields.iter().filter(|field| !field.relevance.is_erased())
                            {
                                let (element, count) = match field.field_type {
                                    StructuralFieldType::Structural(identity) => {
                                        let child = child(identity)?;
                                        (Element::Structural(child), nodes[child].leaves)
                                    }
                                    StructuralFieldType::Scalar(_)
                                    | StructuralFieldType::Atomic(_)
                                    | StructuralFieldType::AtomicBoundedInteger(_)
                                    | StructuralFieldType::BoundedInteger(_)
                                    | StructuralFieldType::RefinedScalar(_)
                                    | StructuralFieldType::IeeeFloat(_)
                                    | StructuralFieldType::ByteSequence(_)
                                    | StructuralFieldType::PredicateByteSequence { .. }
                                    | StructuralFieldType::Erased { .. } => {
                                        (Element::Scalar(scalar_type(&field.field_type)?), Some(1))
                                    }
                                };
                                leaves = leaves
                                    .zip(count)
                                    .and_then(|(sum, count)| sum.checked_add(count));
                                members.push((field.id, element));
                            }
                            (Shape::Record(members), leaves)
                        }
                        StructuralTypeShape::FixedArray {
                            element,
                            length: terminal_psi::ArrayExtent::Literal(length),
                        } => {
                            let element = child(*element)?;
                            let leaves = if *length == 0 {
                                Some(0)
                            } else {
                                nodes[element]
                                    .leaves
                                    .and_then(|count| count.checked_mul(*length))
                            };
                            (
                                Shape::Array {
                                    element,
                                    length: *length,
                                },
                                leaves,
                            )
                        }
                        StructuralTypeShape::Opaque
                        | StructuralTypeShape::BorrowingOpaque { .. }
                        | StructuralTypeShape::ByteSequence(_)
                        | StructuralTypeShape::ElementView { .. }
                        | StructuralTypeShape::FixedArray { .. }
                        | StructuralTypeShape::Sum { .. }
                        | StructuralTypeShape::Mixed { .. }
                        | StructuralTypeShape::TargetSum { .. }
                        | StructuralTypeShape::AtomicCell(_)
                        | StructuralTypeShape::TypeParameter => {
                            return Err(rejection(
                                "native scalar schema contains an unsupported declaration",
                            ));
                        }
                    };
                    nodes[index].shape = Some(shape);
                    nodes[index].leaves = leaves;
                }
            }
        }
        let leaves = nodes
            .first()
            .and_then(|root| root.leaves)
            .and_then(|leaves| usize::try_from(leaves).ok())
            .ok_or_else(|| rejection("native semantic scalar roster exceeds host indexing"))?;
        Ok(Self {
            nodes,
            root: 0,
            leaves,
        })
    }
}

fn scalar_type(field: &StructuralFieldType) -> Result<ScalarType, TerminalEffectRejection> {
    match field {
        StructuralFieldType::Scalar(scalar) => Ok(*scalar),
        StructuralFieldType::BoundedInteger(bounds) => {
            Ok(ScalarType::Integer(bounds.integer_type()))
        }
        StructuralFieldType::RefinedScalar(refinement) => Ok(refinement.carrier()),
        StructuralFieldType::IeeeFloat(format) => Ok(ScalarType::IeeeFloat(*format)),
        StructuralFieldType::Atomic(_)
        | StructuralFieldType::AtomicBoundedInteger(_)
        | StructuralFieldType::ByteSequence(_)
        | StructuralFieldType::PredicateByteSequence { .. }
        | StructuralFieldType::Structural(_)
        | StructuralFieldType::Erased { .. } => Err(rejection(
            "native record field needs its exact non-scalar storage codec",
        )),
    }
}

pub(super) fn fields<'types>(
    declaration_for: impl Fn(StructuralTypeId) -> Option<&'types StructuralTypeDeclaration>,
    structural_type: StructuralTypeId,
) -> Result<SemanticFields, TerminalEffectRejection> {
    let schema = Schema::derive(declaration_for, structural_type)?;
    let mut output = Vec::new();
    let mut references = Vec::new();
    output
        .try_reserve_exact(schema.leaves)
        .map_err(|_| rejection("native semantic scalar roster exceeds available output storage"))?;
    let mut pending = vec![Visit::Node(schema.root)];
    let mut path = Vec::new();
    while let Some(visit) = pending.pop() {
        match visit {
            Visit::Node(index) => {
                let node = &schema.nodes[index];
                if node.is_empty() {
                    continue;
                }
                match node.shape()? {
                    Shape::Scalar(logical) => output.push(SemanticScalarField {
                        path: path.clone(),
                        logical: *logical,
                    }),
                    Shape::Reference { referent, access } => {
                        references.push(SemanticReferenceField {
                            path: path.clone(),
                            referent: *referent,
                            access: *access,
                        })
                    }
                    Shape::Record(fields) => {
                        for (identity, element) in fields.iter().rev() {
                            let segment = Path::Field(*identity);
                            match element {
                                Element::Scalar(logical) => {
                                    pending.push(Visit::Scalar(segment, *logical));
                                }
                                Element::Structural(child) => {
                                    if !schema.nodes[*child].is_empty() {
                                        pending.push(Visit::Field(segment, *child));
                                    }
                                }
                            }
                        }
                    }
                    Shape::Array { element, length } => {
                        pending.push(Visit::Element {
                            node: *element,
                            index: 0,
                            length: *length,
                        });
                    }
                }
            }
            Visit::Field(segment, child) => {
                path.push(segment);
                pending.push(Visit::Pop);
                pending.push(Visit::Node(child));
            }
            Visit::Scalar(segment, logical) => {
                path.push(segment);
                output.push(SemanticScalarField {
                    path: path.clone(),
                    logical,
                });
                path.pop();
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
                path.pop().ok_or_else(|| {
                    rejection("native scalar roster lost its containing semantic path")
                })?;
            }
        }
    }
    if output.len().checked_add(references.len()) != Some(schema.leaves) {
        return Err(rejection(
            "native scalar roster differs from its complete schema",
        ));
    }
    Ok(SemanticFields {
        scalars: output,
        references,
    })
}

#[cfg(test)]
mod identity_node_table_tests {
    use super::*;

    #[test]
    fn identity_node_table_rehashes_past_inline_limit() {
        let mut table = IdentityNodeTable::default();
        for step in (1u64..=36).rev() {
            let type_id = StructuralTypeId::new(step).expect("nonzero type id");
            table.insert(type_id, (step * 5) as usize);
        }
        assert!(table.slots.is_some());
        for step in 1u64..=36 {
            let type_id = StructuralTypeId::new(step).expect("nonzero type id");
            assert_eq!(table.get(type_id), Some((step * 5) as usize));
        }
        assert_eq!(
            table.get(StructuralTypeId::new(999).expect("nonzero type id")),
            None
        );
    }
}
