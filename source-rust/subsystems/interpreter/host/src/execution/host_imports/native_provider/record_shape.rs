// We join an owned aggregate's public ABI graph to its semantic tree and
// storage codec, and match fixed integer-record/array layouts for native imports.

use super::{StorageCodec, rejection, validate_scalar_shape};
use calling_conventions::{BoundarySignatureGeometry, BoundaryValueClass, BoundaryValueShape};
use runtime_abi::NativeBorrowedStorageLayout;
use semantic_vocabulary::{
    CanonicalStructuralPathSegment as Path, IntegerSign, IntegerType, ScalarType, StructuralTypeId,
};
use terminal_interpreter::{TerminalEffectRejection, TerminalProgram};
use terminal_psi::{
    StructuralFieldDeclaration, StructuralFieldType, StructuralRecordStorage,
    StructuralTypeDeclaration, StructuralTypeShape,
};

struct Node {
    leaves: usize,
    kind: NodeKind,
}

enum NodeKind {
    Scalar {
        logical: ScalarType,
        shape: u16,
    },
    Record(Vec<(Path, usize, usize)>),
    Array {
        element: usize,
        length: u64,
        stride: usize,
    },
}

enum SchemaVisit<'declaration> {
    Type(&'declaration StructuralTypeDeclaration, u16),
    Field(&'declaration StructuralFieldDeclaration, u16),
    Record {
        first_child: usize,
        children: Vec<(Path, usize)>,
    },
    Array {
        length: u64,
        stride: usize,
    },
}

const COMPLETED_SHAPE_INLINE_LIMIT: usize = 16;

#[inline]
fn completed_shape_hash(semantic: StructuralTypeId, public: u16) -> u64 {
    let mut value = semantic.get().wrapping_mul(0x9e37_79b9_7f4a_7c15)
        ^ u64::from(public).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    value = (value ^ (value >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    value = (value ^ (value >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    value ^ (value >> 31)
}

const EMPTY_SLOT: u32 = u32::MAX;

#[derive(Default)]
struct CompletedShapeTable {
    entries: Vec<(StructuralTypeId, u16, usize)>,
    slots: Option<Box<[u32]>>,
}

impl CompletedShapeTable {
    fn find_entry(&self, semantic: StructuralTypeId, public: u16) -> Option<usize> {
        let Some(slots) = self.slots.as_deref() else {
            return self
                .entries
                .iter()
                .position(|&(existing_ty, existing_public, _)| {
                    existing_ty == semantic && existing_public == public
                });
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (completed_shape_hash(semantic, public) as usize) & slot_mask;
        loop {
            let raw_index = slots[slot_position];
            if raw_index == EMPTY_SLOT {
                return None;
            }
            let entry_index = raw_index as usize;
            let (existing_ty, existing_public, _) = self.entries[entry_index];
            if existing_ty == semantic && existing_public == public {
                return Some(entry_index);
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
    }

    fn rebuild_slots(&mut self, slot_count: usize) {
        let mut slots = vec![EMPTY_SLOT; slot_count].into_boxed_slice();
        let slot_mask = slot_count - 1;
        for (entry_index, &(semantic, public, _)) in self.entries.iter().enumerate() {
            let slot_value = u32::try_from(entry_index).expect("completed shape table exceeds u32");
            let mut slot_position = (completed_shape_hash(semantic, public) as usize) & slot_mask;
            while slots[slot_position] != EMPTY_SLOT {
                slot_position = (slot_position + 1) & slot_mask;
            }
            slots[slot_position] = slot_value;
        }
        self.slots = Some(slots);
    }

    fn get(&self, semantic: StructuralTypeId, public: u16) -> Option<usize> {
        let entry_index = self.find_entry(semantic, public)?;
        Some(self.entries[entry_index].2)
    }

    fn insert(&mut self, semantic: StructuralTypeId, public: u16, node_index: usize) {
        if let Some(entry_index) = self.find_entry(semantic, public) {
            self.entries[entry_index].2 = node_index;
            return;
        }
        let entry_index = self.entries.len();
        self.entries.push((semantic, public, node_index));
        if let Some(slots) = self.slots.as_deref_mut() {
            if self.entries.len() * 2 >= slots.len() {
                let next_slot_count = (slots.len() * 2).max(32);
                self.rebuild_slots(next_slot_count);
            } else {
                let slot_value =
                    u32::try_from(entry_index).expect("completed shape table exceeds u32");
                let slot_mask = slots.len() - 1;
                let mut slot_position =
                    (completed_shape_hash(semantic, public) as usize) & slot_mask;
                while slots[slot_position] != EMPTY_SLOT {
                    slot_position = (slot_position + 1) & slot_mask;
                }
                slots[slot_position] = slot_value;
            }
        } else if self.entries.len() > COMPLETED_SHAPE_INLINE_LIMIT {
            self.rebuild_slots(64);
        }
    }
}

struct Schema<'input> {
    signature: &'input BoundarySignatureGeometry,
    nodes: Vec<Node>,
    results: Vec<usize>,
    active_types: Vec<StructuralTypeId>, // DFS ancestry for cycle rejection without recursion.
    active_shapes: Vec<u16>,             // Matching public shape ancestry for cycle rejection.
    completed: CompletedShapeTable, // Memoizes validated (semantic, public) pairs; hashes past 16 entries.
}

impl Schema<'_> {
    fn scalar(
        &mut self,
        logical: ScalarType,
        identity: u16,
    ) -> Result<(), TerminalEffectRejection> {
        let public = shape(self.signature, identity)?;
        let expected = if matches!(logical, ScalarType::IeeeFloat(_)) {
            BoundaryValueClass::Float
        } else {
            BoundaryValueClass::Integer
        };
        if public.class != expected {
            return Err(rejection(
                "native value ABI changes a scalar's public class",
            ));
        }
        let index = self.nodes.len();
        self.nodes.push(Node {
            leaves: 1,
            kind: NodeKind::Scalar {
                logical,
                shape: identity,
            },
        });
        self.results.push(index);
        Ok(())
    }

    fn get_completed(&self, semantic: StructuralTypeId, public: u16) -> Option<usize> {
        self.completed.get(semantic, public)
    }

    fn record_completed(&mut self, semantic: StructuralTypeId, public: u16, node_index: usize) {
        self.completed.insert(semantic, public, node_index);
    }

    fn finish(&mut self, node: Node) {
        let index = self.nodes.len();
        self.nodes.push(node);
        self.results.push(index);
        if let (Some(semantic), Some(public)) = (self.active_types.pop(), self.active_shapes.pop())
        {
            self.record_completed(semantic, public, index);
        }
    }
}

pub(in crate::execution::host_imports) fn matches_signed_record_array(
    program: &TerminalProgram,
    layouts: &[NativeBorrowedStorageLayout],
    root: StructuralTypeId,
    records: u64,
    words: usize,
    bits: u16,
    alignment: u16,
) -> bool {
    let Ok(integer) = IntegerType::new(IntegerSign::Signed, bits) else {
        return false;
    };
    if !bits.is_multiple_of(8) || !alignment.is_power_of_two() {
        return false;
    }
    let expected = ScalarType::Integer(integer);
    let Some(array) = program.structural_type(root) else {
        return false;
    };
    let StructuralTypeShape::FixedArray { element, length } = &array.shape else {
        return false;
    };
    if length.literal() != Some(records) {
        return false;
    }
    let Some(record) = program.structural_type(*element) else {
        return false;
    };
    let StructuralTypeShape::Record { fields, .. } = &record.shape else {
        return false;
    };
    let mut relevant_count = 0usize;
    for field in fields.iter().filter(|field| !field.relevance.is_erased()) {
        relevant_count += 1;
        let matches_expected = match &field.field_type {
            StructuralFieldType::Scalar(scalar) => *scalar == expected,
            StructuralFieldType::BoundedInteger(bounds) => {
                ScalarType::Integer(bounds.integer_type()) == expected
            }
            StructuralFieldType::RefinedScalar(refinement) => refinement.carrier() == expected,
            StructuralFieldType::Structural(child) => program.structural_type(*child).is_some_and(
                |child| matches!(&child.shape, StructuralTypeShape::PrimitiveScalar(scalar) if *scalar == expected),
            ),
            StructuralFieldType::Atomic(_) | StructuralFieldType::AtomicBoundedInteger(_) | StructuralFieldType::IeeeFloat(_) | StructuralFieldType::ByteSequence(_) | StructuralFieldType::PredicateByteSequence { .. } | StructuralFieldType::Erased { .. } => false,
        };
        if !matches_expected {
            return false;
        }
    }
    if relevant_count != words {
        return false;
    }
    let Some(count) = usize::try_from(records)
        .ok()
        .and_then(|count| count.checked_mul(words))
    else {
        return false;
    };
    let word_bytes = usize::from(bits / 8);
    let Some(extent) = count.checked_mul(word_bytes) else {
        return false;
    };
    let Ok(codec) = StorageCodec::admit(program, layouts, root) else {
        return false;
    };
    codec.extent == extent
        && codec.alignment >= usize::from(alignment)
        && codec.references.is_empty()
        && codec.fields.len() == count
        && codec.fields.iter().enumerate().all(|(index, field)| {
            field.logical == expected
                && field.stored == expected
                && field.offset == index * word_bytes
        })
}

#[derive(Clone, Copy, Debug)]
pub(in crate::execution::host_imports) enum IntegerRecordField {
    Scalar(IntegerSign, u16),
    Array(IntegerSign, u16, u64),
    ReferenceRecord(
        &'static [IntegerRecordField],
        terminal_psi::StructuralAccess,
    ),
    ReferenceArray(IntegerSign, u16, u64, terminal_psi::StructuralAccess),
}

pub(in crate::execution::host_imports) fn matches_integer_storage(
    program: &TerminalProgram,
    layouts: &[NativeBorrowedStorageLayout],
    root: StructuralTypeId,
    sign: IntegerSign,
    bits: u16,
    length: Option<u64>,
) -> bool {
    let Ok(integer) = IntegerType::new(sign, bits) else {
        return false;
    };
    if !bits.is_multiple_of(8) {
        return false;
    }
    let scalar = ScalarType::Integer(integer);
    let root_shape = program.structural_type(root).map(|row| &row.shape);
    let count = match (length, root_shape) {
        (None, Some(StructuralTypeShape::PrimitiveScalar(value))) if *value == scalar => 1,
        (Some(count), Some(StructuralTypeShape::FixedArray { element, length }))
            if length.literal() == Some(count)
                && matches!(program.structural_type(*element).map(|row| &row.shape),
                Some(StructuralTypeShape::PrimitiveScalar(value)) if *value == scalar) =>
        {
            count
        }
        _ => return false,
    };
    let Ok(count) = usize::try_from(count) else {
        return false;
    };
    let bytes = usize::from(bits / 8);
    let Some(extent) = count.checked_mul(bytes) else {
        return false;
    };
    let Some(declaration) = program.structural_type(root) else {
        return false;
    };
    if declaration.quotient_carrier.is_some() {
        return false;
    }
    let Ok(layout) = super::original_homes::exact_layout(layouts, root) else {
        return false;
    };
    if layout.byte_size as usize != extent
        || usize::from(layout.alignment) < bytes
        || !layout.alignment.is_power_of_two()
        || layout.discriminators().next().is_some()
        || !layout.opaque_regions().is_empty()
    {
        return false;
    }
    // O(1), zero-allocation check against the compact repetition recipe emitted
    // for homogeneous scalars and fixed scalar arrays (e.g. `[u16; 32768]`).
    if let [recipe] = layout.fields()
        && recipe.byte_offset == 0
        && recipe.logical_scalar == scalar
        && recipe.stored_scalar == scalar
    {
        let mut path = layout.field_path(recipe);
        let reps = layout.field_repetitions(recipe);
        if length.is_none() && path.len() == 0 && reps.is_empty() {
            return true;
        }
        if let Some(expected_len) = length
            && path.len() == 1
            && path.next() == Some(Path::FixedIndex(0))
            && let [rep] = reps
            && rep.path_position == 0
            && rep.length == expected_len
            && rep.byte_stride as usize == bytes
        {
            return true;
        }
    }
    // Fallback for unrolled multi-recipe layouts: validate directly without
    // exploding into `StorageCodec` or heap hash maps.
    let Ok(codec) = StorageCodec::admit(program, layouts, root) else {
        return false;
    };
    if codec.extent != extent
        || codec.alignment < bytes
        || !codec.references.is_empty()
        || codec.fields.len() != count
    {
        return false;
    }
    let mut seen = vec![false; count];
    for field in &codec.fields {
        if field.logical != scalar || field.stored != scalar {
            return false;
        }
        let index = if length.is_some() {
            match field.path.as_slice() {
                [Path::FixedIndex(index)] => match usize::try_from(*index) {
                    Ok(index) => index,
                    Err(_) => return false,
                },
                _ => return false,
            }
        } else {
            if !field.path.is_empty() {
                return false;
            }
            0
        };
        if index >= count || field.offset != index * bytes || seen[index] {
            return false;
        }
        seen[index] = true;
    }
    true
}

pub(in crate::execution::host_imports) fn matches_integer_record(
    program: &TerminalProgram,
    layouts: &[NativeBorrowedStorageLayout],
    root: StructuralTypeId,
    expected: &[IntegerRecordField],
) -> bool {
    let Some(StructuralTypeShape::Record { fields, .. }) =
        program.structural_type(root).map(|row| &row.shape)
    else {
        return false;
    };
    if fields
        .iter()
        .filter(|field| !field.relevance.is_erased())
        .count()
        != expected.len()
    {
        return false;
    }
    let Ok(codec) = StorageCodec::admit(program, layouts, root) else {
        return false;
    };
    let mut field_order_by_offset: Vec<(usize, usize)> = codec
        .fields
        .iter()
        .enumerate()
        .map(|(field_index, field)| (field.offset, field_index))
        .collect();
    if !field_order_by_offset.is_sorted_by_key(|&(field_offset, _)| field_offset) {
        field_order_by_offset.sort_unstable_by_key(|&(field_offset, _)| field_offset);
    }
    let mut reference_order_by_offset: Vec<(usize, usize)> = codec
        .references
        .iter()
        .enumerate()
        .map(|(reference_index, reference)| (reference.offset, reference_index))
        .collect();
    if !reference_order_by_offset.is_sorted_by_key(|&(reference_offset, _)| reference_offset) {
        reference_order_by_offset.sort_unstable_by_key(|&(reference_offset, _)| reference_offset);
    }
    let mut offset = 0usize;
    let mut leaves = 0usize;
    let mut alignment = 1usize;
    let mut references = 0usize;
    for &contract in expected {
        if let IntegerRecordField::ReferenceRecord(..) | IntegerRecordField::ReferenceArray(..) =
            contract
        {
            let Some(reference_slot) =
                find_offset_slot(&reference_order_by_offset, references, offset)
            else {
                return false;
            };
            let placement = &codec.references[reference_order_by_offset[reference_slot].1];
            let [Path::Field(identity)] = placement.path.as_slice() else {
                return false;
            };
            let Some(field) = fields
                .iter()
                .find(|field| field.id == *identity && !field.relevance.is_erased())
            else {
                return false;
            };
            let StructuralFieldType::Structural(child) = &field.field_type else {
                return false;
            };
            let Some(StructuralTypeShape::Reference { referent, access }) =
                program.structural_type(*child).map(|row| &row.shape)
            else {
                return false;
            };
            if placement.referent != *referent
                || placement.access != *access
                || !offset.is_multiple_of(8)
                || codec.alignment < 8
            {
                return false;
            }
            let matches = match contract {
                IntegerRecordField::ReferenceRecord(expected, required) => {
                    *access == required
                        && matches_integer_record(program, layouts, *referent, expected)
                }
                IntegerRecordField::ReferenceArray(sign, bits, count, required) => {
                    *access == required
                        && matches_integer_storage(
                            program,
                            layouts,
                            *referent,
                            sign,
                            bits,
                            Some(count),
                        )
                }
                IntegerRecordField::Scalar(..) | IntegerRecordField::Array(..) => false,
            };
            if !matches {
                return false;
            }
            let Some(next) = offset.checked_add(8) else {
                return false;
            };
            offset = next;
            alignment = alignment.max(8);
            references += 1;
            continue;
        }
        let (sign, bits, count) = match contract {
            IntegerRecordField::Scalar(sign, bits) => (sign, bits, 1),
            IntegerRecordField::Array(sign, bits, count) => (sign, bits, count),
            IntegerRecordField::ReferenceRecord(..) | IntegerRecordField::ReferenceArray(..) => {
                return false;
            }
        };
        let Ok(integer) = IntegerType::new(sign, bits) else {
            return false;
        };
        if bits % 8 != 0 || count == 0 {
            return false;
        }
        let scalar = ScalarType::Integer(integer);
        let bytes = usize::from(bits / 8);
        let Some(first_field_slot) = find_offset_slot(&field_order_by_offset, leaves, offset)
        else {
            return false;
        };
        let placement = &codec.fields[field_order_by_offset[first_field_slot].1];
        let Some(Path::Field(identity)) = placement.path.first() else {
            return false;
        };
        let Some(field) = fields
            .iter()
            .find(|field| field.id == *identity && !field.relevance.is_erased())
        else {
            return false;
        };
        let scalar_field = |field_type: &StructuralFieldType| match field_type {
            StructuralFieldType::Scalar(value) => *value == scalar,
            StructuralFieldType::BoundedInteger(bounds) => {
                ScalarType::Integer(bounds.integer_type()) == scalar
            }
            StructuralFieldType::RefinedScalar(refinement) => refinement.carrier() == scalar,
            StructuralFieldType::Structural(child) => {
                matches!(program.structural_type(*child).map(|row| &row.shape),
                Some(StructuralTypeShape::PrimitiveScalar(value)) if *value == scalar)
            }
            StructuralFieldType::Atomic(_)
            | StructuralFieldType::AtomicBoundedInteger(_)
            | StructuralFieldType::IeeeFloat(_)
            | StructuralFieldType::ByteSequence(_)
            | StructuralFieldType::PredicateByteSequence { .. }
            | StructuralFieldType::Erased { .. } => false,
        };
        match contract {
            IntegerRecordField::Scalar(..) if scalar_field(&field.field_type) => {}
            IntegerRecordField::Array(..) => {
                let StructuralFieldType::Structural(child) = &field.field_type else {
                    return false;
                };
                let Some(StructuralTypeShape::FixedArray { element, length }) =
                    program.structural_type(*child).map(|row| &row.shape)
                else {
                    return false;
                };
                if length.literal() != Some(count)
                    || !matches!(program.structural_type(*element).map(|row| &row.shape),
                    Some(StructuralTypeShape::PrimitiveScalar(value)) if *value == scalar)
                {
                    return false;
                }
            }
            IntegerRecordField::Scalar(..)
            | IntegerRecordField::ReferenceRecord(..)
            | IntegerRecordField::ReferenceArray(..) => return false,
        }
        if codec.alignment < bytes {
            return false;
        }
        alignment = alignment.max(bytes);
        let is_array = matches!(contract, IntegerRecordField::Array(..));
        let mut next_slot_hint = first_field_slot;
        for element_index in 0..count {
            let slot_index = if element_index == 0 {
                first_field_slot
            } else {
                let Some(found) = find_offset_slot(&field_order_by_offset, next_slot_hint, offset)
                else {
                    return false;
                };
                found
            };
            next_slot_hint = slot_index + 1;
            let candidate = &codec.fields[field_order_by_offset[slot_index].1];
            let path_matches = if is_array {
                candidate.path.as_slice()
                    == [Path::Field(*identity), Path::FixedIndex(element_index)]
            } else {
                candidate.path.as_slice() == [Path::Field(*identity)]
            };
            if !path_matches || candidate.logical != scalar || candidate.stored != scalar {
                return false;
            }
            let Some(next) = offset.checked_add(bytes) else {
                return false;
            };
            offset = next;
            leaves += 1;
        }
    }
    offset.checked_next_multiple_of(alignment) == Some(codec.extent)
        && codec.fields.len() == leaves
        && codec.references.len() == references
}

fn find_offset_slot(
    entries: &[(usize, usize)],
    hint: usize,
    target_offset: usize,
) -> Option<usize> {
    if let Some(&(hint_offset, _)) = entries.get(hint)
        && hint_offset == target_offset
    {
        return Some(hint);
    }
    let &(first_offset, _) = entries.first()?;
    if target_offset < first_offset {
        return None;
    }
    if target_offset == first_offset {
        return Some(0);
    }
    let last_index = entries.len() - 1;
    if last_index == 0 {
        return None;
    }
    let last_offset = entries[last_index].0;
    if target_offset > last_offset {
        return None;
    }
    if target_offset == last_offset {
        return Some(last_index);
    }
    if last_index <= 1 {
        return None;
    }
    entries[1..last_index]
        .binary_search_by_key(&target_offset, |&(entry_offset, _)| entry_offset)
        .ok()
        .map(|offset| offset + 1)
}

pub(super) fn validate<'declaration>(
    signature: &BoundarySignatureGeometry,
    root: u16,
    codec: &StorageCodec,
    declaration: impl Fn(StructuralTypeId) -> Option<&'declaration StructuralTypeDeclaration>,
) -> Result<(), TerminalEffectRejection> {
    let semantic = declaration(codec.structural_type)
        .filter(|semantic| semantic.id == codec.structural_type)
        .ok_or_else(|| rejection("native value ABI lost its semantic declaration"))?;
    let root_shape = shape(signature, root)?;
    if usize::from(root_shape.byte_size) != codec.extent
        || usize::from(root_shape.alignment) != codec.alignment
    {
        return Err(rejection(
            "native public shape differs from its exact storage codec",
        ));
    }
    let mut schema = Schema {
        signature,
        nodes: Vec::new(),
        results: Vec::new(),
        active_types: Vec::new(),
        active_shapes: Vec::new(),
        completed: CompletedShapeTable::default(),
    };
    let mut pending = vec![SchemaVisit::Type(semantic, root)];
    while let Some(visit) = pending.pop() {
        match visit {
            SchemaVisit::Type(semantic, identity) => {
                if schema.active_types.contains(&semantic.id)
                    || schema.active_shapes.contains(&identity)
                {
                    return Err(rejection("native value ABI has cyclic aggregate storage"));
                }
                if let Some(node_index) = schema.get_completed(semantic.id, identity) {
                    schema.results.push(node_index);
                    continue;
                }
                if semantic.quotient_carrier.is_some()
                    || (semantic.scalar_restriction.is_some()
                        && !matches!(semantic.shape, StructuralTypeShape::PrimitiveScalar(_)))
                {
                    return Err(rejection(
                        "native value ABI needs its exact restricted carrier codec",
                    ));
                }
                let public = shape(signature, identity)?;
                match &semantic.shape {
                    StructuralTypeShape::PrimitiveScalar(logical) => {
                        validate_scalar_shape(*public, *logical)?;
                        schema.scalar(*logical, identity)?;
                        let node_index = schema.nodes.len() - 1;
                        schema.record_completed(semantic.id, identity, node_index);
                    }
                    StructuralTypeShape::Record { fields, storage } => {
                        if matches!(
                            storage,
                            StructuralRecordStorage::AccessView(_)
                                | StructuralRecordStorage::Accessor(_)
                        ) {
                            return Err(rejection(
                                "native value ABI needs resolved ordinary record storage",
                            ));
                        }
                        let BoundaryValueClass::Record {
                            first_field,
                            field_count,
                        } = public.class
                        else {
                            return Err(rejection(
                                "native value ABI changes a record's public class",
                            ));
                        };
                        let first = usize::from(first_field);
                        let end = first.checked_add(usize::from(field_count)).ok_or_else(|| {
                            rejection("native public record field span overflows")
                        })?;
                        let public_fields = signature.fields.get(first..end).ok_or_else(|| {
                            rejection("native public record field span is absent")
                        })?;
                        let relevant = fields
                            .iter()
                            .filter(|field| !field.relevance.is_erased())
                            .collect::<Vec<_>>();
                        if (!fields.is_empty() && relevant.is_empty())
                            || relevant.len() != public_fields.len()
                        {
                            return Err(rejection(
                                "native value ABI changes its complete relevant field roster",
                            ));
                        }
                        let mut intervals = Vec::with_capacity(public_fields.len());
                        let mut children = Vec::with_capacity(public_fields.len());
                        for (field, public_field) in relevant.iter().zip(public_fields) {
                            let child = shape(signature, public_field.shape)?;
                            let start = usize::from(public_field.byte_offset);
                            let end = start
                                .checked_add(usize::from(child.byte_size))
                                .ok_or_else(|| rejection("native public child extent overflows"))?;
                            if end > usize::from(public.byte_size) {
                                return Err(rejection(
                                    "native public child exceeds its record extent",
                                ));
                            }
                            if start < end {
                                intervals.push((start, end));
                            }
                            children.push((Path::Field(field.id), start));
                        }
                        if intervals.len() > 1 {
                            intervals.sort_unstable_by_key(|&(start, _)| start);
                            if intervals.windows(2).any(|pair| pair[0].1 > pair[1].0) {
                                return Err(rejection("native public record children overlap"));
                            }
                        }
                        schema.active_types.push(semantic.id);
                        schema.active_shapes.push(identity);
                        pending.push(SchemaVisit::Record {
                            first_child: schema.results.len(),
                            children,
                        });
                        for (field, public) in relevant.into_iter().zip(public_fields).rev() {
                            pending.push(SchemaVisit::Field(field, public.shape));
                        }
                    }
                    StructuralTypeShape::FixedArray {
                        element,
                        length: terminal_psi::ArrayExtent::Literal(length),
                    } => {
                        let BoundaryValueClass::FixedArray {
                            element: public_element,
                            length: public_length,
                        } = public.class
                        else {
                            return Err(rejection(
                                "native value ABI changes an array's public class",
                            ));
                        };
                        if *length != u64::from(public_length) {
                            return Err(rejection(
                                "native value ABI changes its fixed-array length",
                            ));
                        }
                        let element = declaration(*element)
                            .filter(|row| row.id == *element)
                            .ok_or_else(|| {
                                rejection("native value ABI lost its array element declaration")
                            })?;
                        let element_shape = shape(signature, public_element)?;
                        let stride = usize::from(element_shape.byte_size);
                        if stride.checked_mul(usize::from(public_length))
                            != Some(usize::from(public.byte_size))
                            || public.alignment != element_shape.alignment
                        {
                            return Err(rejection(
                                "native public array extent or alignment changes its element geometry",
                            ));
                        }
                        schema.active_types.push(semantic.id);
                        schema.active_shapes.push(identity);
                        pending.push(SchemaVisit::Array {
                            length: *length,
                            stride,
                        });
                        pending.push(SchemaVisit::Type(element, public_element));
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
                    | StructuralTypeShape::TypeParameter => {
                        return Err(rejection(
                            "native value ABI needs plain scalar or finite record/array storage",
                        ));
                    }
                }
            }
            SchemaVisit::Field(field, identity) => match field.field_type {
                StructuralFieldType::Scalar(logical) => {
                    let stored = field
                        .storage
                        .as_ref()
                        .and_then(|storage| storage.stored_scalar())
                        .unwrap_or(logical);
                    validate_scalar_shape(*shape(signature, identity)?, stored)?;
                    schema.scalar(logical, identity)?;
                }
                StructuralFieldType::IeeeFloat(format) => {
                    let logical = ScalarType::IeeeFloat(format);
                    let stored = field
                        .storage
                        .as_ref()
                        .and_then(|storage| storage.stored_scalar())
                        .unwrap_or(logical);
                    validate_scalar_shape(*shape(signature, identity)?, stored)?;
                    schema.scalar(logical, identity)?;
                }
                StructuralFieldType::Structural(child) => {
                    let child = declaration(child)
                        .filter(|row| row.id == child)
                        .ok_or_else(|| {
                            rejection("native value ABI lost a semantic child declaration")
                        })?;
                    pending.push(SchemaVisit::Type(child, identity));
                }
                StructuralFieldType::Atomic(_)
                | StructuralFieldType::AtomicBoundedInteger(_)
                | StructuralFieldType::BoundedInteger(_)
                | StructuralFieldType::RefinedScalar(_)
                | StructuralFieldType::ByteSequence(_)
                | StructuralFieldType::PredicateByteSequence { .. }
                | StructuralFieldType::Erased { .. } => {
                    return Err(rejection(
                        "native value ABI needs plain scalar or finite record/array fields",
                    ));
                }
            },
            SchemaVisit::Record {
                first_child,
                children,
            } => {
                let child_nodes = schema.results.split_off(first_child);
                if child_nodes.len() != children.len() {
                    return Err(rejection(
                        "native value ABI lost its record schema children",
                    ));
                }
                let leaves = child_nodes
                    .iter()
                    .try_fold(0usize, |sum, child| {
                        sum.checked_add(schema.nodes[*child].leaves)
                    })
                    .ok_or_else(|| rejection("native value ABI scalar roster overflows"))?;
                let children = children
                    .into_iter()
                    .zip(child_nodes)
                    .map(|((path, offset), node)| (path, offset, node))
                    .collect();
                schema.finish(Node {
                    leaves,
                    kind: NodeKind::Record(children),
                });
            }
            SchemaVisit::Array { length, stride } => {
                let element = schema
                    .results
                    .pop()
                    .ok_or_else(|| rejection("native value ABI lost its array element schema"))?;
                let leaves = schema.nodes[element]
                    .leaves
                    .checked_mul(usize::try_from(length).map_err(|_| {
                        rejection("native value ABI array length exceeds host indexing")
                    })?)
                    .ok_or_else(|| rejection("native value ABI scalar roster overflows"))?;
                schema.finish(Node {
                    leaves,
                    kind: NodeKind::Array {
                        element,
                        length,
                        stride,
                    },
                });
            }
        }
    }
    let [root] = schema.results.as_slice() else {
        return Err(rejection("native value ABI has no unique aggregate schema"));
    };
    if schema.nodes[*root].leaves != codec.fields.len() {
        return Err(rejection(
            "native value ABI changes its complete scalar codec roster",
        ));
    }
    validate_instances(signature, &schema.nodes, *root, codec)
}

enum InstanceVisit {
    Node(usize, usize),
    Child(Path, usize, usize),
    Leave,
}

fn validate_instances(
    signature: &BoundarySignatureGeometry,
    nodes: &[Node],
    root: usize,
    codec: &StorageCodec,
) -> Result<(), TerminalEffectRejection> {
    let mut pending = vec![InstanceVisit::Node(root, 0)];
    let mut path = Vec::new();
    let mut leaf = 0;
    while let Some(visit) = pending.pop() {
        match visit {
            InstanceVisit::Node(index, offset) => {
                let node = &nodes[index];
                if node.leaves == 0 {
                    continue;
                }
                match &node.kind {
                    NodeKind::Scalar {
                        logical,
                        shape: identity,
                    } => {
                        let field = codec.fields.get(leaf).ok_or_else(|| {
                            rejection("native value ABI lost a scalar codec field")
                        })?;
                        if field.path != path || field.offset != offset || field.logical != *logical
                        {
                            return Err(rejection(
                                "native value ABI changes a scalar's full path, offset or carrier",
                            ));
                        }
                        validate_scalar_shape(*shape(signature, *identity)?, field.stored)?;
                        leaf += 1;
                    }
                    NodeKind::Record(children) => {
                        for (segment, relative, child) in children.iter().rev() {
                            let offset = offset
                                .checked_add(*relative)
                                .ok_or_else(|| rejection("native public child offset overflows"))?;
                            pending.push(InstanceVisit::Child(*segment, *child, offset));
                        }
                    }
                    NodeKind::Array {
                        element,
                        length,
                        stride,
                    } => {
                        for index in (0..*length).rev() {
                            let offset = usize::try_from(index)
                                .ok()
                                .and_then(|index| index.checked_mul(*stride))
                                .and_then(|relative| offset.checked_add(relative))
                                .ok_or_else(|| {
                                    rejection("native public array element offset overflows")
                                })?;
                            pending.push(InstanceVisit::Child(
                                Path::FixedIndex(index),
                                *element,
                                offset,
                            ));
                        }
                    }
                }
            }
            InstanceVisit::Child(segment, node, offset) => {
                path.push(segment);
                pending.push(InstanceVisit::Leave);
                pending.push(InstanceVisit::Node(node, offset));
            }
            InstanceVisit::Leave => {
                path.pop();
            }
        }
    }
    if leaf != codec.fields.len() {
        return Err(rejection("native value ABI has extra scalar codec fields"));
    }
    Ok(())
}

fn shape(
    signature: &BoundarySignatureGeometry,
    identity: u16,
) -> Result<&BoundaryValueShape, TerminalEffectRejection> {
    let shape = signature
        .shapes
        .get(usize::from(identity))
        .ok_or_else(|| rejection("native public aggregate shape is absent"))?;
    if !shape.alignment.is_power_of_two() {
        return Err(rejection(
            "native public aggregate shape has invalid alignment",
        ));
    }
    Ok(shape)
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod completed_shape_table_tests {
    use super::*;

    #[test]
    fn completed_shape_table_rehashes_and_overwrites_cleanly() {
        let mut table = CompletedShapeTable::default();
        for step in (1u64..=36).rev() {
            let type_id = StructuralTypeId::new(step).expect("nonzero type id");
            let shape_id = (step % 7) as u16;
            table.insert(type_id, shape_id, (step * 4) as usize);
            table.insert(type_id, shape_id, (step * 4 + 1) as usize);
        }
        assert!(table.slots.is_some());
        for step in 1u64..=36 {
            let type_id = StructuralTypeId::new(step).expect("nonzero type id");
            let shape_id = (step % 7) as u16;
            assert_eq!(table.get(type_id, shape_id), Some((step * 4 + 1) as usize));
        }
        assert_eq!(
            table.get(StructuralTypeId::new(999).expect("nonzero type id"), 0),
            None
        );
    }
}
