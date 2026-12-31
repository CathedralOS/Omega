#![deny(clippy::wildcard_enum_match_arm)]
// Maps exposed guest storage and machine addresses into a synthetic 32-bit address space and translates host byte reads and writes back into interpreter storage.

use crate::boundary::effects::{TerminalEffectRejection, TerminalGuestMemory};
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::structural_inputs::byte_arrays::storage::StructuralByteArrayStorage;
use crate::boundary::values::{
    StructuralRuntimePlace, StructuralScalarRuntimeField, TerminalScalarValue,
    TerminalStructuralValue,
};
use crate::engine::custody::fixed_index_step;
use crate::engine::execution::{TerminalExecution, frame_field_mut};
use crate::storage::byte_sequences::ByteSequenceView;
use crate::storage::byte_sequences::storage::ByteSequenceStorage;
use crate::storage::storage_addresses::ScalarStorageAddress;
use semantic_vocabulary::{
    IeeeFloatFormat, IeeeFloatValue, IntegerSign, IntegerValue, MachineId, PlaceId, ScalarType,
    StructuralTypeId,
};
use terminal_psi::{
    ArrayExtent, ByteSequenceCarrier, StructuralFieldDeclaration, StructuralPathSegment,
    StructuralRecordStorage, StructuralTypeDeclaration, StructuralTypeShape,
};

// Disjoint synthetic 32-bit address bands so machine pointers and exposed
// storage spans can never collide with each other or with 0 (unallocated).
const UNALLOCATED_GUEST_MACHINE: u32 = 0;
const GUEST_MACHINE_BASE: u32 = 0x0000_8000;
const GUEST_MACHINE_LIMIT: u32 = 0x000F_FFFF;
const GUEST_STORAGE_BASE: u32 = 0x1000_0000;
const GUEST_STORAGE_LIMIT: u32 = 0x3FFF_FFFF;

#[derive(Clone, Copy)]
struct ScalarArrayTarget<'a> {
    depth: usize,
    expected_machine: MachineId,
    place: PlaceId,
    path: &'a [StructuralPathSegment],
    structural_type: Option<StructuralTypeId>,
    pointer_bytes: u64,
}

#[derive(Clone)]
pub(crate) struct GuestExposedSpan {
    pub(crate) base: u32,
    pub(crate) byte_len: u32,
    pub(crate) frame_depth: usize,
    pub(crate) frame_machine: MachineId,
    pub(crate) referent: Option<TerminalStructuralValue>,
    pub(crate) scalar_array_place: Option<PlaceId>,
    pub(crate) scalar_array_path: Vec<StructuralPathSegment>,
    pub(crate) byte_view: Option<(ByteSequenceView, usize)>,
    pub(crate) structural_type: Option<StructuralTypeId>,
    pub(crate) pointer_bytes: u64,
}

pub(crate) struct GuestAddressTable {
    storage_cursor: u32, // Monotonically advances by 16-byte-aligned span sizes; keeps `spans` sorted by `base`.
    machine_cursor: u32, // Monotonically advances by 8 bytes per distinct machine.
    by_storage: Vec<(ScalarStorageAddress, u32)>, // Sorted by `ScalarStorageAddress` for binary search.
    // 0-based by `machine.get() - 1`; `UNALLOCATED_GUEST_MACHINE` (0) marks unallocated.
    by_machine: Vec<u32>,
    spans: Vec<GuestExposedSpan>, // Appended in strictly increasing `base` order.
}

impl Default for GuestAddressTable {
    fn default() -> Self {
        Self {
            storage_cursor: GUEST_STORAGE_BASE,
            machine_cursor: GUEST_MACHINE_BASE,
            by_storage: Vec::new(),
            by_machine: Vec::new(),
            spans: Vec::new(),
        }
    }
}

impl GuestAddressTable {
    pub(crate) fn alloc_machine(&mut self, machine: MachineId) -> Option<u32> {
        let index = usize::try_from(machine.get() - 1).ok()?;
        if let Some(&existing) = self.by_machine.get(index)
            && existing != UNALLOCATED_GUEST_MACHINE
        {
            return Some(existing);
        }
        let address = self.machine_cursor;
        let next = address
            .checked_add(8)
            .filter(|&next_address| next_address <= GUEST_MACHINE_LIMIT)?;
        self.machine_cursor = next;
        if index >= self.by_machine.len() {
            self.by_machine.resize(index + 1, UNALLOCATED_GUEST_MACHINE);
        }
        self.by_machine[index] = address;
        Some(address)
    }

    pub(crate) fn get_storage(&self, key: &ScalarStorageAddress) -> Option<u32> {
        let first = self.by_storage.first()?;
        match key.cmp(&first.0) {
            std::cmp::Ordering::Less => return None,
            std::cmp::Ordering::Equal => return Some(first.1),
            std::cmp::Ordering::Greater => {}
        }
        let last_index = self.by_storage.len() - 1;
        if last_index == 0 {
            return None;
        }
        let last = &self.by_storage[last_index];
        match key.cmp(&last.0) {
            std::cmp::Ordering::Greater => return None,
            std::cmp::Ordering::Equal => return Some(last.1),
            std::cmp::Ordering::Less => {}
        }
        if last_index <= 1 {
            return None;
        }
        self.by_storage[1..last_index]
            .binary_search_by(|(existing, _)| existing.cmp(key))
            .ok()
            .map(|offset| self.by_storage[offset + 1].1)
    }

    pub(crate) fn insert_storage(
        &mut self,
        key: ScalarStorageAddress,
        mut span: GuestExposedSpan,
    ) -> Option<u32> {
        let insert_at = if let Some((last_key, last_base)) = self.by_storage.last() {
            let last_index = self.by_storage.len() - 1;
            match key.cmp(last_key) {
                std::cmp::Ordering::Greater => self.by_storage.len(),
                std::cmp::Ordering::Equal => return Some(*last_base),
                std::cmp::Ordering::Less => {
                    if last_index == 0 {
                        0
                    } else {
                        match key.cmp(&self.by_storage[0].0) {
                            std::cmp::Ordering::Less => 0,
                            std::cmp::Ordering::Equal => return Some(self.by_storage[0].1),
                            std::cmp::Ordering::Greater => {
                                if last_index <= 1 {
                                    1
                                } else {
                                    match self.by_storage[1..last_index]
                                        .binary_search_by(|(existing, _)| existing.cmp(&key))
                                    {
                                        Ok(offset) => return Some(self.by_storage[offset + 1].1),
                                        Err(offset) => offset + 1,
                                    }
                                }
                            }
                        }
                    }
                }
            }
        } else {
            0
        };
        let base = self.storage_cursor;
        let advance = align_up_u32(span.byte_len.max(16), 16)?;
        let next = base
            .checked_add(advance)
            .filter(|&next_address| next_address <= GUEST_STORAGE_LIMIT)?;
        span.base = base;
        self.storage_cursor = next;
        self.by_storage.insert(insert_at, (key, base));
        self.spans.push(span);
        Some(base)
    }

    // `spans` is strictly sorted by `base` because `storage_cursor` only
    // advances, so `partition_point` locates the unique candidate span in O(log N).
    fn find_span(&self, address: u64, len: usize) -> Option<(usize, usize)> {
        let first = self.spans.first()?;
        let addr = u32::try_from(address).ok()?;
        let len_u32 = u32::try_from(len).ok()?;
        let end = addr.checked_add(len_u32)?;
        if addr < first.base {
            return None;
        }
        let last_index = self.spans.len() - 1;
        let span_index = if addr >= self.spans[last_index].base {
            last_index
        } else if last_index <= 1 {
            0
        } else {
            self.spans[1..last_index].partition_point(|span| span.base <= addr)
        };
        let span = &self.spans[span_index];
        let span_end = span.base.checked_add(span.byte_len)?;
        if end <= span_end {
            Some((span_index, (addr - span.base) as usize))
        } else {
            None
        }
    }
}

const fn align_up_u32(value: u32, align: u32) -> Option<u32> {
    let remainder = value % align;
    if remainder == 0 {
        Some(value)
    } else {
        value.checked_add(align - remainder)
    }
}

const fn align_up_u64(value: u64, align: u64) -> u64 {
    if align <= 1 {
        return value;
    }
    let remainder = value % align;
    if remainder == 0 {
        value
    } else {
        value.saturating_add(align - remainder)
    }
}

fn scalar_size_align_capped(
    scalar: ScalarType,
    pointer_bytes: u64,
    alignment_cap: u64,
) -> (u64, u64) {
    match scalar {
        ScalarType::UnsizedBoolean => (0, 1),
        ScalarType::BooleanBits(width) => {
            let bytes = u64::from(width.bytes());
            (bytes, bytes.next_power_of_two().min(alignment_cap))
        }
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary32) => (4, 4),
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary64) => (8, 8),
        ScalarType::Callable(_) => (pointer_bytes.max(4), pointer_bytes.max(4)),
        ScalarType::Integer(integer) => {
            if integer.is_address() {
                let bytes = match integer.bits() {
                    Some(32) => 4,
                    Some(64) => 8,
                    _ => pointer_bytes.max(4),
                };
                (bytes, bytes)
            } else {
                let bytes = u64::from(integer.bits().unwrap_or(64)).div_ceil(8).max(1);
                let align = if bytes >= alignment_cap {
                    alignment_cap
                } else {
                    bytes.next_power_of_two()
                };
                (bytes, align)
            }
        }
    }
}

fn scalar_size_align(scalar: ScalarType, pointer_bytes: u64) -> (u64, u64) {
    scalar_size_align_capped(scalar, pointer_bytes, 8)
}

fn byte_sequence_size_align(carrier: ByteSequenceCarrier, pointer_bytes: u64) -> (u64, u64) {
    let word = pointer_bytes.max(4);
    match carrier {
        ByteSequenceCarrier::BorrowedView { .. } => (word.saturating_mul(2), word),
        ByteSequenceCarrier::BoundedView { .. } => (word, word),
        ByteSequenceCarrier::BoundedOwned { capacity } => (capacity.saturating_add(word), word),
    }
}

fn field_is_erased(field: &StructuralFieldDeclaration) -> bool {
    field.relevance.is_erased()
        || matches!(
            field.field_type,
            terminal_psi::StructuralFieldType::Erased { .. }
        )
}

fn field_size_align(
    types: &crate::embedding::program::ProgramDeclarations<'_, StructuralTypeDeclaration>,
    field_type: &terminal_psi::StructuralFieldType,
    pointer_bytes: u64,
) -> (u64, u64) {
    if let Some(cell) = field_type.atomic_cell_type() {
        if cell.is_compare_exchange_only() {
            return (16, 16);
        }
        return scalar_size_align_capped(cell.scalar_type(), pointer_bytes, 16);
    }
    if let Some(scalar) = field_type.scalar_type() {
        return scalar_size_align_capped(scalar, pointer_bytes, 16);
    }
    if let Some(carrier) = field_type.byte_sequence_carrier() {
        return byte_sequence_size_align(carrier, pointer_bytes);
    }
    if let Some(nested_type) = field_type.as_structural() {
        return type_size_align(types, nested_type, pointer_bytes);
    }
    (0, 1)
}

pub(crate) fn type_size_align(
    types: &crate::embedding::program::ProgramDeclarations<'_, StructuralTypeDeclaration>,
    structural_type: StructuralTypeId,
    pointer_bytes: u64,
) -> (u64, u64) {
    let Some(decl) = types.get(&structural_type) else {
        return (0, 1);
    };
    match &decl.shape {
        StructuralTypeShape::PrimitiveScalar(scalar) => scalar_size_align(*scalar, pointer_bytes),
        StructuralTypeShape::AtomicCell(cell) => {
            if cell.is_compare_exchange_only() {
                (16, 16)
            } else {
                scalar_size_align(cell.scalar_type(), pointer_bytes)
            }
        }
        StructuralTypeShape::Reference { .. } => (16, 8),
        StructuralTypeShape::ElementView { .. } => (pointer_bytes * 2, pointer_bytes),
        StructuralTypeShape::ByteSequence(carrier) => {
            byte_sequence_size_align(*carrier, pointer_bytes)
        }
        StructuralTypeShape::FixedArray { element, length } => {
            let (elem_size, elem_align) = type_size_align(types, *element, pointer_bytes);
            let count = match length {
                ArrayExtent::Literal(count_value) => *count_value,
                ArrayExtent::Application(_) | ArrayExtent::Parameter { .. } => 0,
            };
            let stride = align_up_u64(elem_size, elem_align.max(1));
            (stride.saturating_mul(count), elem_align.max(1))
        }
        StructuralTypeShape::Record { fields, storage } => {
            if let StructuralRecordStorage::Authored(authored)
            | StructuralRecordStorage::AccessView(authored)
            | StructuralRecordStorage::Accessor(authored) = storage
            {
                let mut max_end = authored.byte_size;
                let mut max_align = authored.byte_alignment.max(1);
                for field in fields {
                    if field_is_erased(field) {
                        continue;
                    }
                    let (field_size, field_align) =
                        field_size_align(types, &field.field_type, pointer_bytes);
                    let field_offset = field
                        .storage
                        .as_ref()
                        .and_then(|storage_spec| storage_spec.byte_offset())
                        .unwrap_or(0);
                    max_end = max_end.max(field_offset.saturating_add(field_size));
                    max_align = max_align.max(field_align);
                }
                return (align_up_u64(max_end, max_align), max_align);
            }
            let mut cursor = 0u64;
            let mut max_align = 1u64;
            for field in fields {
                if field_is_erased(field) {
                    continue;
                }
                let (field_size, field_align) =
                    field_size_align(types, &field.field_type, pointer_bytes);
                let field_align = field_align.max(1);
                cursor = align_up_u64(cursor, field_align).saturating_add(field_size);
                max_align = max_align.max(field_align);
            }
            (align_up_u64(cursor, max_align), max_align)
        }
        StructuralTypeShape::Opaque | StructuralTypeShape::BorrowingOpaque { .. } => {
            (pointer_bytes, pointer_bytes)
        }
        StructuralTypeShape::Sum { .. }
        | StructuralTypeShape::Mixed { .. }
        | StructuralTypeShape::TargetSum { .. }
        | StructuralTypeShape::TypeParameter => (0, 1),
    }
}

fn record_field_offsets(
    types: &crate::embedding::program::ProgramDeclarations<'_, StructuralTypeDeclaration>,
    fields: &[StructuralFieldDeclaration],
    storage: &StructuralRecordStorage,
    pointer_bytes: u64,
) -> Vec<(usize, u64, u64)> {
    let mut offsets = Vec::with_capacity(fields.len());
    if let StructuralRecordStorage::Authored(_)
    | StructuralRecordStorage::AccessView(_)
    | StructuralRecordStorage::Accessor(_) = storage
    {
        for (field_index, field) in fields.iter().enumerate() {
            if field_is_erased(field) {
                continue;
            }
            let (field_size, _) = field_size_align(types, &field.field_type, pointer_bytes);
            let field_offset = field
                .storage
                .as_ref()
                .and_then(|storage_spec| storage_spec.byte_offset())
                .unwrap_or(0);
            offsets.push((field_index, field_offset, field_size));
        }
        return offsets;
    }
    let mut cursor = 0u64;
    for (field_index, field) in fields.iter().enumerate() {
        if field_is_erased(field) {
            continue;
        }
        let (field_size, field_align) = field_size_align(types, &field.field_type, pointer_bytes);
        cursor = align_up_u64(cursor, field_align.max(1));
        offsets.push((field_index, cursor, field_size));
        cursor = cursor.saturating_add(field_size);
    }
    offsets
}

fn zero_scalar_for_type(scalar: ScalarType) -> Result<TerminalScalarValue, TerminalInterpretError> {
    match scalar {
        ScalarType::UnsizedBoolean | ScalarType::Callable(_) => Err(malformed()),
        ScalarType::BooleanBits(width) => Ok(TerminalScalarValue::BooleanBits(false, width)),
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary32) => {
            Ok(TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary32(0)))
        }
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary64) => {
            Ok(TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary64(0)))
        }
        ScalarType::Integer(integer) => Ok(TerminalScalarValue::Integer {
            scalar_type: integer,
            value: match integer.sign() {
                IntegerSign::Signed => IntegerValue::Signed(0),
                IntegerSign::Unsigned => IntegerValue::Unsigned(0),
            },
        }),
    }
}

enum EncodedScalar {
    Inline([u8; 16], usize),
    Heap(Vec<u8>),
}

impl std::ops::Deref for EncodedScalar {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        match self {
            Self::Inline(buffer, len) => &buffer[..*len],
            Self::Heap(buffer) => buffer.as_slice(),
        }
    }
}

impl std::ops::DerefMut for EncodedScalar {
    fn deref_mut(&mut self) -> &mut [u8] {
        match self {
            Self::Inline(buffer, len) => &mut buffer[..*len],
            Self::Heap(buffer) => buffer.as_mut_slice(),
        }
    }
}

fn encode_scalar_bytes(
    scalar: ScalarType,
    value: &TerminalScalarValue,
    pointer_bytes: u64,
) -> EncodedScalar {
    let (scalar_size, _) = scalar_size_align(scalar, pointer_bytes);
    let len = scalar_size as usize;
    let mut encoded = if len <= 16 {
        EncodedScalar::Inline([0u8; 16], len)
    } else {
        EncodedScalar::Heap(vec![0u8; len])
    };
    let output = &mut *encoded;
    match value {
        TerminalScalarValue::BooleanBits(flag, _) if len >= 1 => output[0] = u8::from(*flag),
        TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary32(bits)) if len >= 4 => {
            output[..4].copy_from_slice(&bits.to_le_bytes());
        }
        TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary64(bits)) if len >= 8 => {
            output[..8].copy_from_slice(&bits.to_le_bytes());
        }
        TerminalScalarValue::Integer { value, .. } => {
            let raw: u128 = match value {
                IntegerValue::Unsigned(integer_value) => *integer_value,
                IntegerValue::Signed(integer_value) => *integer_value as u128,
            };
            let le = raw.to_le_bytes();
            let copy_len = len.min(16);
            output[..copy_len].copy_from_slice(&le[..copy_len]);
        }
        TerminalScalarValue::HostAddress { address, .. } => {
            let le = address.to_le_bytes();
            let copy_len = len.min(8);
            output[..copy_len].copy_from_slice(&le[..copy_len]);
        }
        TerminalScalarValue::UnsizedBoolean(_)
        | TerminalScalarValue::BooleanBits(_, _)
        | TerminalScalarValue::IeeeFloat(_)
        | TerminalScalarValue::WideInteger { .. }
        | TerminalScalarValue::Callable { .. }
        | TerminalScalarValue::UndeterminedNaN(_) => {}
    }
    encoded
}

fn decode_scalar_bytes(
    scalar: ScalarType,
    bytes: &[u8],
    pointer_bytes: u64,
) -> Result<TerminalScalarValue, TerminalInterpretError> {
    let (scalar_size, _) = scalar_size_align(scalar, pointer_bytes);
    if bytes.len() < scalar_size as usize {
        return Err(malformed());
    }
    let slice = &bytes[..scalar_size as usize];
    match scalar {
        ScalarType::UnsizedBoolean => Err(malformed()),
        ScalarType::BooleanBits(width) => {
            let (last, prefix) = slice.split_last().ok_or_else(malformed)?;
            let mask = u8::MAX >> ((8 - width.bits() % 8) % 8);
            Ok(TerminalScalarValue::BooleanBits(
                prefix.iter().any(|byte| *byte != 0) || last & mask != 0,
                width,
            ))
        }
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary32) => Ok(TerminalScalarValue::IeeeFloat(
            IeeeFloatValue::Binary32(u32::from_le_bytes(slice.try_into().unwrap())),
        )),
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary64) => Ok(TerminalScalarValue::IeeeFloat(
            IeeeFloatValue::Binary64(u64::from_le_bytes(slice.try_into().unwrap())),
        )),
        ScalarType::Integer(integer) => {
            let bits = integer.bits().unwrap_or((pointer_bytes as u16) * 8);
            if bits == 0 || bits > 128 || slice.len() > 16 {
                return Err(malformed());
            }
            let mut buffer = [0u8; 16];
            buffer[..slice.len()].copy_from_slice(slice);
            let raw_u128 = u128::from_le_bytes(buffer);
            let value = match integer.sign() {
                IntegerSign::Unsigned => {
                    let mask = if bits == 128 {
                        u128::MAX
                    } else {
                        (1u128 << bits) - 1
                    };
                    IntegerValue::Unsigned(raw_u128 & mask)
                }
                IntegerSign::Signed => {
                    let shift = 128u16 - bits;
                    IntegerValue::Signed(((raw_u128 << shift) as i128) >> shift)
                }
            };
            if !integer.admits(value) {
                return Err(malformed());
            }
            Ok(TerminalScalarValue::Integer {
                scalar_type: integer,
                value,
            })
        }
        ScalarType::Callable(_) => Err(malformed()),
    }
}

pub(crate) struct TerminalExecutionGuestMemory<'exec, 'artifact> {
    pub(crate) execution: &'exec mut TerminalExecution<'artifact>,
}

impl TerminalExecution<'_> {
    pub(crate) fn record_exposed_storage_address(
        &mut self,
        key: ScalarStorageAddress,
        source: &terminal_psi::StructuralArgument,
        address_bits: u16,
    ) -> Result<u32, TerminalInterpretError> {
        if let Some(existing) = self.guest_address_table.get_storage(&key) {
            return Ok(existing);
        }
        let pointer_bytes = if address_bits <= 32 { 4 } else { 8 };
        let mut frame_depth = self.call_stack.current();
        let mut scalar_array_choice: Option<(
            usize,
            semantic_vocabulary::PlaceId,
            Vec<StructuralPathSegment>,
            StructuralTypeId,
        )> = if let Some(array) = self.scalar_array_values.get(&source.place) {
            let mut current_type = array.structural_type;
            let types = self.structural_types();
            for segment in &source.path {
                let (elem, _, _) = fixed_index_step(&types, current_type, segment)?;
                current_type = elem;
            }
            Some((
                frame_depth,
                source.place,
                source.path.to_vec(),
                current_type,
            ))
        } else if let Ok(selected) = self.element_collection_storage(source)
            && let Some(home) = selected.home
        {
            let (depth, place, array_ty) = home.storage.scalar_array_frame();
            let mut current_type = array_ty;
            let types = self.structural_types();
            for segment in &home.path {
                let (elem, _, _) = fixed_index_step(&types, current_type, segment)?;
                current_type = elem;
            }
            Some((depth, place, home.path, current_type))
        } else {
            None
        };
        let mut byte_view_choice: Option<(ByteSequenceView, usize)> = None;
        if scalar_array_choice.is_none()
            && let Some(scalar_type) =
                self.live_structural_type(source.place)
                    .ok()
                    .and_then(|root_ty| {
                        terminal_semantics::primitive_read_projection_type(
                            self.structural_types(),
                            root_ty,
                            &source.path,
                        )
                    })
            && let Ok(crate::storage::storage_addresses::LocationEndpoint::Primitive(endpoint)) =
                self.storage_location_endpoint(source, Some(scalar_type))
        {
            match endpoint {
                crate::storage::primitive_storage::PrimitiveStorageEndpoint::OwnedArrayElement {
                    home,
                    index,
                } => {
                    let (depth, place, array_ty) = home.scalar_array_frame();
                    let path = vec![StructuralPathSegment::FixedIndex(
                        u64::try_from(index).map_err(|_| malformed())?,
                    )];
                    let mut current_type = array_ty;
                    let types = self.structural_types();
                    for segment in &path {
                        let (elem, _, _) = fixed_index_step(&types, current_type, segment)?;
                        current_type = elem;
                    }
                    scalar_array_choice = Some((depth, place, path, current_type));
                }
                crate::storage::primitive_storage::PrimitiveStorageEndpoint::ViewByte {
                    bytes,
                    index,
                } => {
                    byte_view_choice = Some((bytes, index));
                }
                crate::storage::primitive_storage::PrimitiveStorageEndpoint::Scalar(_)
                | crate::storage::primitive_storage::PrimitiveStorageEndpoint::ScalarField(_)
                | crate::storage::primitive_storage::PrimitiveStorageEndpoint::ArrayElement {
                    ..
                }
                | crate::storage::primitive_storage::PrimitiveStorageEndpoint::CaseTagByte {
                    ..
                }
                | crate::storage::primitive_storage::PrimitiveStorageEndpoint::RepresentationByte(
                    _,
                )
                | crate::storage::primitive_storage::PrimitiveStorageEndpoint::Projection {
                    ..
                } => {}
            }
        }
        let (referent, scalar_array_place, scalar_array_path, byte_view, structural_type, byte_len) =
            if let Some((depth, place, path, current_type)) = scalar_array_choice {
                frame_depth = depth;
                let types = self.structural_types();
                let (byte_size, _) = type_size_align(&types, current_type, pointer_bytes);
                let byte_len = u32::try_from(byte_size.max(1)).map_err(|_| malformed())?;
                (None, Some(place), path, None, Some(current_type), byte_len)
            } else if let Some((bytes, index)) = byte_view_choice {
                let remaining = bytes.len().checked_sub(index).ok_or_else(malformed)?;
                let byte_len = u32::try_from(remaining.max(1)).map_err(|_| malformed())?;
                (None, None, Vec::new(), Some((bytes, index)), None, byte_len)
            } else {
                let resolved =
                    self.resolve_live_projection(source.place, &source.path, source.access)?;
                let types = self.structural_types();
                let (byte_size, _) =
                    type_size_align(&types, resolved.structural_type, pointer_bytes);
                let byte_len = u32::try_from(byte_size.max(1)).map_err(|_| malformed())?;
                (
                    Some(resolved.clone()),
                    None,
                    Vec::new(),
                    None,
                    Some(resolved.structural_type),
                    byte_len,
                )
            };
        let frame_machine =
            *crate::storage_primitives::frame_fields!(self, frame_depth => current_machine);
        let span = GuestExposedSpan {
            base: 0,
            byte_len,
            frame_depth,
            frame_machine,
            referent,
            scalar_array_place,
            scalar_array_path,
            byte_view,
            structural_type,
            pointer_bytes,
        };
        self.guest_address_table
            .insert_storage(key, span)
            .ok_or(TerminalInterpretError::StructuralIdentityExhausted)
    }

    fn read_exposed_span_bytes(
        &self,
        span_index: usize,
        offset: usize,
        len: usize,
    ) -> Result<Vec<u8>, TerminalInterpretError> {
        let mut output = vec![0u8; len];
        if len == 0 {
            return Ok(output);
        }
        let span = &self.guest_address_table.spans[span_index];
        if let Some(place) = span.scalar_array_place {
            self.read_scalar_array_range(
                ScalarArrayTarget {
                    depth: span.frame_depth,
                    expected_machine: span.frame_machine,
                    place,
                    path: &span.scalar_array_path,
                    structural_type: span.structural_type,
                    pointer_bytes: span.pointer_bytes,
                },
                offset,
                &mut output,
            )?;
            return Ok(output);
        }
        if let Some((ref view, start_index)) = span.byte_view {
            let start = start_index.checked_add(offset).ok_or_else(malformed)?;
            let end = start.checked_add(len).ok_or_else(malformed)?;
            let slice = view.bytes().get(start..end).ok_or_else(malformed)?;
            output.copy_from_slice(slice);
            return Ok(output);
        }
        let referent = span.referent.as_ref().ok_or_else(malformed)?;
        let structural_type = span.structural_type.unwrap_or(referent.structural_type);
        let runtime_place = StructuralRuntimePlace::from(referent);
        self.read_structural_range(
            &runtime_place,
            structural_type,
            span.pointer_bytes,
            0,
            offset,
            &mut output,
        )?;
        Ok(output)
    }

    fn write_exposed_span_bytes(
        &mut self,
        span_index: usize,
        offset: usize,
        bytes: &[u8],
    ) -> Result<(), TerminalInterpretError> {
        if bytes.is_empty() {
            return Ok(());
        }
        let span = self.guest_address_table.spans[span_index].clone();
        if let Some(place) = span.scalar_array_place {
            return self.write_scalar_array_range(
                ScalarArrayTarget {
                    depth: span.frame_depth,
                    expected_machine: span.frame_machine,
                    place,
                    path: &span.scalar_array_path,
                    structural_type: span.structural_type,
                    pointer_bytes: span.pointer_bytes,
                },
                offset,
                bytes,
            );
        }
        if span.byte_view.is_some() {
            return Err(malformed());
        }
        let referent = span.referent.ok_or_else(malformed)?;
        let structural_type = span.structural_type.unwrap_or(referent.structural_type);
        let runtime_place = StructuralRuntimePlace::from(&referent);
        self.write_structural_range(
            &runtime_place,
            structural_type,
            span.pointer_bytes,
            0,
            offset,
            bytes,
        )
    }

    fn scalar_array_base_index_stride(
        &self,
        depth: usize,
        expected_machine: MachineId,
        place: PlaceId,
        path: &[StructuralPathSegment],
        structural_type: Option<StructuralTypeId>,
        pointer_bytes: u64,
    ) -> Result<(usize, usize, ScalarType, usize), TerminalInterpretError> {
        let (machine, scalar_arrays) = crate::storage_primitives::frame_fields!(
            self,
            depth => current_machine, scalar_array_values
        );
        if *machine != expected_machine {
            return Err(malformed());
        }
        let array = scalar_arrays.backing(&place).ok_or_else(malformed)?;
        let mut current_type = array.structural_type;
        let mut total = array.len();
        let mut start = 0usize;
        let types = self.structural_types();
        for segment in path {
            let (elem, index, length) = fixed_index_step(&types, current_type, segment)?;
            let length = usize::try_from(length).map_err(|_| malformed())?;
            let chunk = total / length.max(1);
            let step = usize::try_from(index)
                .ok()
                .and_then(|index_usize| index_usize.checked_mul(chunk))
                .ok_or_else(malformed)?;
            start = start.checked_add(step).ok_or_else(malformed)?;
            total = chunk;
            current_type = elem;
        }
        let leaf_type = structural_type.unwrap_or(current_type);
        let (leaf_scalar, _) = types
            .scalar_array_leaf_shape(leaf_type)
            .ok_or_else(malformed)?;
        let (elem_bytes, _) = scalar_size_align(leaf_scalar, pointer_bytes);
        let elem_size = usize::try_from(elem_bytes)
            .ok()
            .filter(|size| *size > 0)
            .ok_or_else(malformed)?;
        Ok((start, total, leaf_scalar, elem_size))
    }

    fn read_scalar_array_range(
        &self,
        target: ScalarArrayTarget<'_>,
        offset: usize,
        output: &mut [u8],
    ) -> Result<(), TerminalInterpretError> {
        let ScalarArrayTarget {
            depth,
            expected_machine,
            place,
            path,
            structural_type,
            pointer_bytes,
        } = target;
        let (base_index, elem_count, leaf_scalar, elem_size) = self
            .scalar_array_base_index_stride(
                depth,
                expected_machine,
                place,
                path,
                structural_type,
                pointer_bytes,
            )?;
        let array = crate::storage_primitives::frame_fields!(self, depth => scalar_array_values)
            .backing(&place)
            .ok_or_else(malformed)?;
        let cells = array.cells();
        let first_elem = offset / elem_size;
        let end_byte = offset.checked_add(output.len()).ok_or_else(malformed)?;
        let last_elem = end_byte.div_ceil(elem_size).min(elem_count);
        for element_index in first_elem..last_elem {
            let cell_value = cells
                .get(
                    base_index
                        .checked_add(element_index)
                        .ok_or_else(malformed)?,
                )
                .ok_or_else(malformed)?
                .read()?;
            let encoded = encode_scalar_bytes(leaf_scalar, &cell_value, pointer_bytes);
            let elem_byte_start = element_index.checked_mul(elem_size).ok_or_else(malformed)?;
            let elem_byte_end = elem_byte_start
                .checked_add(elem_size)
                .ok_or_else(malformed)?;
            let copy_start = offset.max(elem_byte_start);
            let copy_end = end_byte.min(elem_byte_end);
            if copy_start < copy_end {
                output[copy_start - offset..copy_end - offset].copy_from_slice(
                    &encoded[copy_start - elem_byte_start..copy_end - elem_byte_start],
                );
            }
        }
        Ok(())
    }

    fn write_scalar_array_range(
        &mut self,
        target: ScalarArrayTarget<'_>,
        offset: usize,
        bytes: &[u8],
    ) -> Result<(), TerminalInterpretError> {
        let ScalarArrayTarget {
            depth,
            expected_machine,
            place,
            path,
            structural_type,
            pointer_bytes,
        } = target;
        let (base_index, elem_count, leaf_scalar, elem_size) = self
            .scalar_array_base_index_stride(
                depth,
                expected_machine,
                place,
                path,
                structural_type,
                pointer_bytes,
            )?;
        let storage_identity =
            crate::storage_primitives::frame_fields!(self, depth => scalar_array_values)
                .backing(&place)
                .ok_or_else(malformed)?
                .storage_identity;
        let changed_place = storage_identity.map(|opaque_identity| StructuralRuntimePlace {
            opaque_identity,
            path: path.to_vec(),
        });
        if let Some(changed) = &changed_place {
            self.require_guest_storage_mutation(changed)?;
        }
        let end_byte = offset.checked_add(bytes.len()).ok_or_else(malformed)?;
        let first_elem = offset / elem_size;
        let last_elem = end_byte.div_ceil(elem_size).min(elem_count);
        let array = frame_field_mut!(self, depth, scalar_array_values)
            .backing_mut(&place)
            .ok_or_else(malformed)?;
        for element_index in first_elem..last_elem {
            let elem_byte_start = element_index.checked_mul(elem_size).ok_or_else(malformed)?;
            let elem_byte_end = elem_byte_start
                .checked_add(elem_size)
                .ok_or_else(malformed)?;
            let copy_start = offset.max(elem_byte_start);
            let copy_end = end_byte.min(elem_byte_end);
            if copy_start >= copy_end {
                continue;
            }
            let slot = base_index
                .checked_add(element_index)
                .ok_or_else(malformed)?;
            let current = match array.element(slot)? {
                Some(existing_value) => existing_value,
                None => zero_scalar_for_type(leaf_scalar)?,
            };
            let mut encoded = encode_scalar_bytes(leaf_scalar, &current, pointer_bytes);
            encoded[copy_start - elem_byte_start..copy_end - elem_byte_start]
                .copy_from_slice(&bytes[copy_start - offset..copy_end - offset]);
            let decoded = decode_scalar_bytes(leaf_scalar, &encoded, pointer_bytes)?;
            array.set_element(slot, decoded)?;
        }
        if let Some(changed) = &changed_place {
            self.invalidate_stored_provenance(changed);
        }
        Ok(())
    }

    fn read_structural_range(
        &self,
        place: &StructuralRuntimePlace,
        structural_type: StructuralTypeId,
        pointer_bytes: u64,
        node_offset: usize,
        req_offset: usize,
        output: &mut [u8],
    ) -> Result<(), TerminalInterpretError> {
        let req_end = req_offset.checked_add(output.len()).ok_or_else(malformed)?;
        let types = self.structural_types();
        let Some(decl) = types.get(&structural_type) else {
            return Ok(());
        };
        match &decl.shape {
            StructuralTypeShape::PrimitiveScalar(scalar) => {
                let (entry_size, _) = scalar_size_align(*scalar, pointer_bytes);
                let entry_size = usize::try_from(entry_size).map_err(|_| malformed())?;
                let node_end = node_offset.checked_add(entry_size).ok_or_else(malformed)?;
                let start = req_offset.max(node_offset);
                let end = req_end.min(node_end);
                if start >= end {
                    return Ok(());
                }
                let scalar_value = match self
                    .structural_primitive_storage
                    .get(place)
                    .map(|cell| cell.read())
                    .transpose()?
                {
                    Some(existing_value) => existing_value,
                    None => zero_scalar_for_type(*scalar)?,
                };
                let encoded = encode_scalar_bytes(*scalar, &scalar_value, pointer_bytes);
                output[start - req_offset..end - req_offset]
                    .copy_from_slice(&encoded[start - node_offset..end - node_offset]);
                Ok(())
            }
            StructuralTypeShape::AtomicCell(cell) => {
                let scalar = cell.scalar_type();
                let (entry_size, _) = scalar_size_align(scalar, pointer_bytes);
                let entry_size = usize::try_from(entry_size).map_err(|_| malformed())?;
                let node_end = node_offset.checked_add(entry_size).ok_or_else(malformed)?;
                let start = req_offset.max(node_offset);
                let end = req_end.min(node_end);
                if start >= end {
                    return Ok(());
                }
                let scalar_value = match self
                    .structural_primitive_storage
                    .get(place)
                    .map(|cell| cell.read())
                    .transpose()?
                {
                    Some(existing_value) => existing_value,
                    None => zero_scalar_for_type(scalar)?,
                };
                let encoded = encode_scalar_bytes(scalar, &scalar_value, pointer_bytes);
                output[start - req_offset..end - req_offset]
                    .copy_from_slice(&encoded[start - node_offset..end - node_offset]);
                Ok(())
            }
            StructuralTypeShape::FixedArray { element, length } => {
                let ArrayExtent::Literal(count) = length else {
                    return Ok(());
                };
                if let Some(byte_storage) = self.structural_byte_storage.get(place) {
                    let node_end = node_offset
                        .checked_add(byte_storage.len())
                        .ok_or_else(malformed)?;
                    let start = req_offset.max(node_offset);
                    let end = req_end.min(node_end);
                    for byte_pos in start..end {
                        output[byte_pos - req_offset] =
                            byte_storage.read(byte_pos - node_offset)?;
                    }
                    return Ok(());
                }
                if let Some((_, byte_length)) =
                    self.array_initialization.zero_byte_array(&types, place)?
                {
                    let node_end = node_offset.checked_add(byte_length).ok_or_else(malformed)?;
                    let start = req_offset.max(node_offset);
                    let end = req_end.min(node_end);
                    if start < end {
                        output[start - req_offset..end - req_offset].fill(0);
                    }
                    return Ok(());
                }
                let (elem_size, elem_align) = type_size_align(&types, *element, pointer_bytes);
                let stride = usize::try_from(align_up_u64(elem_size, elem_align.max(1)))
                    .map_err(|_| malformed())?;
                if stride == 0 {
                    return Ok(());
                }
                let count_usize = usize::try_from(*count).map_err(|_| malformed())?;
                let first = req_offset.saturating_sub(node_offset) / stride;
                let last = req_end
                    .saturating_sub(node_offset)
                    .div_ceil(stride)
                    .min(count_usize);
                for element_index in first..last {
                    let mut child_place = place.clone();
                    child_place
                        .path
                        .push(StructuralPathSegment::FixedIndex(element_index as u64));
                    let child_offset = element_index
                        .checked_mul(stride)
                        .and_then(|delta| node_offset.checked_add(delta))
                        .ok_or_else(malformed)?;
                    self.read_structural_range(
                        &child_place,
                        *element,
                        pointer_bytes,
                        child_offset,
                        req_offset,
                        output,
                    )?;
                }
                Ok(())
            }
            StructuralTypeShape::Record { fields, storage } => {
                let layout = record_field_offsets(&types, fields, storage, pointer_bytes);
                for (field_index, relative_offset, entry_size) in layout {
                    let relative_offset =
                        usize::try_from(relative_offset).map_err(|_| malformed())?;
                    let entry_size = usize::try_from(entry_size).map_err(|_| malformed())?;
                    let field_offset = node_offset
                        .checked_add(relative_offset)
                        .ok_or_else(malformed)?;
                    let field_end = field_offset.checked_add(entry_size).ok_or_else(malformed)?;
                    if field_end <= req_offset || field_offset >= req_end {
                        continue;
                    }
                    let field = &fields[field_index];
                    if let Some(scalar) = field.field_type.scalar_type() {
                        let key = StructuralScalarRuntimeField::member(place.clone(), field.id);
                        let scalar_value = match self
                            .structural_scalar_fields
                            .get(&key)
                            .map(|cell| cell.read())
                            .transpose()?
                        {
                            Some(existing_value) => existing_value,
                            None => zero_scalar_for_type(scalar)?,
                        };
                        let encoded = encode_scalar_bytes(scalar, &scalar_value, pointer_bytes);
                        let start = req_offset.max(field_offset);
                        let end = req_end.min(field_end);
                        output[start - req_offset..end - req_offset]
                            .copy_from_slice(&encoded[start - field_offset..end - field_offset]);
                    } else if let Some(child_ty) = field.field_type.as_structural() {
                        let mut child_place = place.clone();
                        child_place
                            .path
                            .push(StructuralPathSegment::Field(field.identity));
                        self.read_structural_range(
                            &child_place,
                            child_ty,
                            pointer_bytes,
                            field_offset,
                            req_offset,
                            output,
                        )?;
                    }
                }
                Ok(())
            }
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::ElementView { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. }
            | StructuralTypeShape::TypeParameter => Ok(()),
        }
    }

    fn write_structural_range(
        &mut self,
        place: &StructuralRuntimePlace,
        structural_type: StructuralTypeId,
        pointer_bytes: u64,
        node_offset: usize,
        req_offset: usize,
        bytes: &[u8],
    ) -> Result<(), TerminalInterpretError> {
        let req_end = req_offset.checked_add(bytes.len()).ok_or_else(malformed)?;
        let declaration = self.structural_types().get(&structural_type).cloned();
        let Some(declaration) = declaration else {
            return Ok(());
        };
        match &declaration.shape {
            StructuralTypeShape::PrimitiveScalar(scalar) => {
                let (entry_size, _) = scalar_size_align(*scalar, pointer_bytes);
                let entry_size = usize::try_from(entry_size).map_err(|_| malformed())?;
                let node_end = node_offset.checked_add(entry_size).ok_or_else(malformed)?;
                let start = req_offset.max(node_offset);
                let end = req_end.min(node_end);
                if start >= end {
                    return Ok(());
                }
                self.require_guest_storage_mutation(place)?;
                let current = match self
                    .structural_primitive_storage
                    .get(place)
                    .map(|cell| cell.read())
                    .transpose()?
                {
                    Some(existing_value) => existing_value,
                    None => zero_scalar_for_type(*scalar)?,
                };
                let mut encoded = encode_scalar_bytes(*scalar, &current, pointer_bytes);
                encoded[start - node_offset..end - node_offset]
                    .copy_from_slice(&bytes[start - req_offset..end - req_offset]);
                let decoded = decode_scalar_bytes(*scalar, &encoded, pointer_bytes)?;
                self.structural_primitive_storage
                    .insert(place.clone(), decoded)?;
                self.invalidate_stored_provenance(place);
                Ok(())
            }
            StructuralTypeShape::AtomicCell(cell) => {
                let scalar = cell.scalar_type();
                let (entry_size, _) = scalar_size_align(scalar, pointer_bytes);
                let entry_size = usize::try_from(entry_size).map_err(|_| malformed())?;
                let node_end = node_offset.checked_add(entry_size).ok_or_else(malformed)?;
                let start = req_offset.max(node_offset);
                let end = req_end.min(node_end);
                if start >= end {
                    return Ok(());
                }
                self.require_guest_storage_mutation(place)?;
                let current = match self
                    .structural_primitive_storage
                    .get(place)
                    .map(|cell| cell.read())
                    .transpose()?
                {
                    Some(existing_value) => existing_value,
                    None => zero_scalar_for_type(scalar)?,
                };
                let mut encoded = encode_scalar_bytes(scalar, &current, pointer_bytes);
                encoded[start - node_offset..end - node_offset]
                    .copy_from_slice(&bytes[start - req_offset..end - req_offset]);
                let decoded = decode_scalar_bytes(scalar, &encoded, pointer_bytes)?;
                self.structural_primitive_storage
                    .insert(place.clone(), decoded)?;
                self.invalidate_stored_provenance(place);
                Ok(())
            }
            StructuralTypeShape::FixedArray { element, length } => {
                let ArrayExtent::Literal(count) = length else {
                    return Ok(());
                };
                if self.structural_byte_storage.contains_key(place) {
                    self.require_guest_storage_mutation(place)?;
                    let byte_storage = self
                        .structural_byte_storage
                        .get_mut(place)
                        .ok_or_else(malformed)?;
                    let node_end = node_offset
                        .checked_add(byte_storage.len())
                        .ok_or_else(malformed)?;
                    let start = req_offset.max(node_offset);
                    let end = req_end.min(node_end);
                    for byte_pos in start..end {
                        byte_storage
                            .replace_byte(byte_pos - node_offset, bytes[byte_pos - req_offset])?;
                    }
                    self.invalidate_stored_provenance(place);
                    return Ok(());
                }
                let is_u8_array = self.structural_types().get(element).is_some_and(|row| {
                    row.scalar_restriction.is_none()
                        && !row.owns_linear_claim
                        && row.requires.is_empty()
                        && matches!(
                            row.shape,
                            StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(carrier))
                                if carrier.bits() == Some(8)
                                    && !carrier.is_address()
                                    && carrier.sign() == IntegerSign::Unsigned
                        )
                });
                if is_u8_array {
                    self.require_guest_storage_mutation(place)?;
                    let len_usize = usize::try_from(*count).map_err(|_| malformed())?;
                    let node_end = node_offset.checked_add(len_usize).ok_or_else(malformed)?;
                    let view = ByteSequenceView::new(ByteSequenceStorage::zeroed(
                        len_usize,
                        self.account.as_ref(),
                    )?);
                    let mut storage = StructuralByteArrayStorage::new(
                        structural_type,
                        view,
                        self.account.as_ref(),
                    );
                    let start = req_offset.max(node_offset);
                    let end = req_end.min(node_end);
                    for byte_pos in start..end {
                        storage
                            .replace_byte(byte_pos - node_offset, bytes[byte_pos - req_offset])?;
                    }
                    self.structural_byte_storage
                        .insert(place.clone(), storage)?;
                    self.invalidate_stored_provenance(place);
                    return Ok(());
                }
                let (elem_size, elem_align) = {
                    let types = self.structural_types();
                    type_size_align(&types, *element, pointer_bytes)
                };
                let stride = usize::try_from(align_up_u64(elem_size, elem_align.max(1)))
                    .map_err(|_| malformed())?;
                if stride == 0 {
                    return Ok(());
                }
                let count_usize = usize::try_from(*count).map_err(|_| malformed())?;
                let first = req_offset.saturating_sub(node_offset) / stride;
                let last = req_end
                    .saturating_sub(node_offset)
                    .div_ceil(stride)
                    .min(count_usize);
                for element_index in first..last {
                    let mut child_place = place.clone();
                    child_place
                        .path
                        .push(StructuralPathSegment::FixedIndex(element_index as u64));
                    let child_offset = element_index
                        .checked_mul(stride)
                        .and_then(|delta| node_offset.checked_add(delta))
                        .ok_or_else(malformed)?;
                    self.write_structural_range(
                        &child_place,
                        *element,
                        pointer_bytes,
                        child_offset,
                        req_offset,
                        bytes,
                    )?;
                }
                Ok(())
            }
            StructuralTypeShape::Record { fields, storage } => {
                let layout = {
                    let types = self.structural_types();
                    record_field_offsets(&types, fields, storage, pointer_bytes)
                };
                for (field_index, relative_offset, entry_size) in layout {
                    let relative_offset =
                        usize::try_from(relative_offset).map_err(|_| malformed())?;
                    let entry_size = usize::try_from(entry_size).map_err(|_| malformed())?;
                    let field_offset = node_offset
                        .checked_add(relative_offset)
                        .ok_or_else(malformed)?;
                    let field_end = field_offset.checked_add(entry_size).ok_or_else(malformed)?;
                    if field_end <= req_offset || field_offset >= req_end {
                        continue;
                    }
                    let field = &fields[field_index];
                    if let Some(scalar) = field.field_type.scalar_type() {
                        self.require_guest_storage_mutation(place)?;
                        let key = StructuralScalarRuntimeField::member(place.clone(), field.id);
                        let current = match self
                            .structural_scalar_fields
                            .get(&key)
                            .map(|cell| cell.read())
                            .transpose()?
                        {
                            Some(existing_value) => existing_value,
                            None => zero_scalar_for_type(scalar)?,
                        };
                        let mut encoded = encode_scalar_bytes(scalar, &current, pointer_bytes);
                        let start = req_offset.max(field_offset);
                        let end = req_end.min(field_end);
                        encoded[start - field_offset..end - field_offset]
                            .copy_from_slice(&bytes[start - req_offset..end - req_offset]);
                        let decoded = decode_scalar_bytes(scalar, &encoded, pointer_bytes)?;
                        self.structural_scalar_fields.insert(key, decoded)?;
                        self.invalidate_stored_provenance(place);
                    } else if let Some(child_ty) = field.field_type.as_structural() {
                        let mut child_place = place.clone();
                        child_place
                            .path
                            .push(StructuralPathSegment::Field(field.identity));
                        self.write_structural_range(
                            &child_place,
                            child_ty,
                            pointer_bytes,
                            field_offset,
                            req_offset,
                            bytes,
                        )?;
                    }
                }
                Ok(())
            }
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::ElementView { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. }
            | StructuralTypeShape::TypeParameter => Ok(()),
        }
    }
}

impl TerminalGuestMemory for TerminalExecutionGuestMemory<'_, '_> {
    fn read_bytes(
        &mut self,
        address: u64,
        length: usize,
    ) -> Result<Option<Vec<u8>>, TerminalEffectRejection> {
        let Some((span_index, offset)) = self
            .execution
            .guest_address_table
            .find_span(address, length)
        else {
            return Ok(None);
        };
        self.execution
            .read_exposed_span_bytes(span_index, offset, length)
            .map(Some)
            .map_err(|error| TerminalEffectRejection::new(error.to_string()))
    }

    fn write_bytes(&mut self, address: u64, bytes: &[u8]) -> Result<bool, TerminalEffectRejection> {
        let Some((span_index, offset)) = self
            .execution
            .guest_address_table
            .find_span(address, bytes.len())
        else {
            return Ok(false);
        };
        self.execution
            .write_exposed_span_bytes(span_index, offset, bytes)
            .map_err(|error| TerminalEffectRejection::new(error.to_string()))?;
        Ok(true)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engine::calls::frames::tests::empty_program;
    use crate::storage::structural_storage::HostStructuralPayload;
    use semantic_vocabulary::IntegerType;
    use std::sync::Arc;
    use terminal_psi::StructuralMultiplicity;

    #[test]
    fn decode_scalar_bytes_rejects_wide_integers_and_decodes_exact_widths() {
        let u32_ty = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        let decoded = decode_scalar_bytes(
            ScalarType::Integer(u32_ty),
            &0x1234_5678_u32.to_le_bytes(),
            8,
        )
        .unwrap();
        assert_eq!(
            decoded,
            TerminalScalarValue::Integer {
                scalar_type: u32_ty,
                value: IntegerValue::Unsigned(0x1234_5678),
            }
        );

        let u256_ty = IntegerType::new(IntegerSign::Unsigned, 256).unwrap();
        assert!(matches!(
            decode_scalar_bytes(ScalarType::Integer(u256_ty), &[0u8; 32], 8),
            Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
        ));
    }

    #[test]
    fn write_structural_range_guards_host_lent_storage_and_invalidates_provenance() {
        let u32_ty = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        let scalar_type = StructuralTypeId::new(1).unwrap();
        let mut program = empty_program();
        let module = Arc::get_mut(&mut program).unwrap().fixture_module_mut();
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                id: scalar_type,
                identity: Default::default(),
                quotient_carrier: None,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: true,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(u32_ty)),
                scalar_restriction: None,
                requires: Vec::new(),
            });
        let mut execution = TerminalExecution::start_with_program(
            program,
            &[],
            crate::TerminalStructuralInputs::default(),
            None,
            None,
        )
        .unwrap();
        let place = StructuralRuntimePlace {
            opaque_identity: 9,
            path: Vec::new(),
        };
        execution
            .structural_primitive_storage
            .insert(
                place.clone(),
                TerminalScalarValue::Integer {
                    scalar_type: u32_ty,
                    value: IntegerValue::Unsigned(7),
                },
            )
            .unwrap();
        execution
            .component_lent_host_atoms
            .insert(place.clone(), ())
            .unwrap();
        assert!(matches!(
            execution.write_structural_range(&place, scalar_type, 8, 0, 0, &42_u32.to_le_bytes()),
            Err(TerminalInterpretError::UnsupportedSemanticVariant(_))
        ));
        assert_eq!(
            execution
                .structural_primitive_storage
                .get(&place)
                .unwrap()
                .read()
                .unwrap(),
            TerminalScalarValue::Integer {
                scalar_type: u32_ty,
                value: IntegerValue::Unsigned(7),
            }
        );

        execution.component_lent_host_atoms.remove(&place);
        execution
            .structural_host_atoms
            .insert(place.clone(), HostStructuralPayload::Opaque(9))
            .unwrap();
        execution
            .write_structural_range(&place, scalar_type, 8, 0, 0, &42_u32.to_le_bytes())
            .unwrap();
        assert_eq!(
            execution
                .structural_primitive_storage
                .get(&place)
                .unwrap()
                .read()
                .unwrap(),
            TerminalScalarValue::Integer {
                scalar_type: u32_ty,
                value: IntegerValue::Unsigned(42),
            }
        );
        assert!(matches!(
            execution.structural_host_atoms.get(&place),
            Some(HostStructuralPayload::Modified)
        ));
    }

    fn make_type_decl(
        id: StructuralTypeId,
        shape: StructuralTypeShape,
    ) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id,
            identity: Default::default(),
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: true,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape,
            scalar_restriction: None,
            requires: Vec::new(),
        }
    }

    fn make_field(
        id: u64,
        relevance: terminal_psi::BindingRelevance,
        field_type: terminal_psi::StructuralFieldType,
        storage: Option<semantic_vocabulary::AuthoredFieldStorage>,
    ) -> StructuralFieldDeclaration {
        StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            inline_carrier: None,
            id: semantic_vocabulary::StructuralFieldId::new(id).unwrap(),
            identity: Default::default(),
            relevance,
            field_type,
            storage,
        }
    }

    #[test]
    fn layout_handles_atomic_128_odd_integers_byte_sequences_and_authored_views() {
        use semantic_vocabulary::{AtomicCellType, AuthoredFieldStorage, AuthoredRecordStorage};
        use terminal_psi::{BindingRelevance, StructuralAccess, StructuralFieldType};

        let u8_ty = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let u24_ty = IntegerType::new(IntegerSign::Unsigned, 24).unwrap();
        let u32_ty = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        let u128_ty = IntegerType::new(IntegerSign::Unsigned, 128).unwrap();

        assert_eq!(scalar_size_align(ScalarType::Integer(u24_ty), 8), (3, 4));

        let atomic_128_id = StructuralTypeId::new(1).unwrap();
        let packed_atomic_rec_id = StructuralTypeId::new(2).unwrap();
        let packed_bytes_rec_id = StructuralTypeId::new(3).unwrap();
        let access_view_rec_id = StructuralTypeId::new(4).unwrap();
        let accessor_rec_id = StructuralTypeId::new(5).unwrap();
        let bounded_owned_id = StructuralTypeId::new(6).unwrap();

        let mut program = empty_program();
        let module = Arc::get_mut(&mut program).unwrap().fixture_module_mut();
        module.types.structural_types.push(make_type_decl(
            atomic_128_id,
            StructuralTypeShape::AtomicCell(AtomicCellType::Integer(u128_ty)),
        ));
        module.types.structural_types.push(make_type_decl(
            packed_atomic_rec_id,
            StructuralTypeShape::Record {
                fields: vec![
                    make_field(
                        1,
                        BindingRelevance::Relevant,
                        StructuralFieldType::Scalar(ScalarType::Integer(u8_ty)),
                        None,
                    ),
                    make_field(
                        2,
                        BindingRelevance::Relevant,
                        StructuralFieldType::Atomic(ScalarType::Integer(u128_ty)),
                        None,
                    ),
                ],
                storage: StructuralRecordStorage::Packed,
            },
        ));
        module.types.structural_types.push(make_type_decl(
            packed_bytes_rec_id,
            StructuralTypeShape::Record {
                fields: vec![
                    make_field(
                        1,
                        BindingRelevance::Relevant,
                        StructuralFieldType::ByteSequence(ByteSequenceCarrier::BorrowedView {
                            access: Some(StructuralAccess::SharedBorrow),
                        }),
                        None,
                    ),
                    make_field(
                        2,
                        BindingRelevance::Relevant,
                        StructuralFieldType::ByteSequence(ByteSequenceCarrier::BoundedView {
                            access: Some(StructuralAccess::SharedBorrow),
                            capacity: 4,
                        }),
                        None,
                    ),
                    make_field(
                        3,
                        BindingRelevance::Relevant,
                        StructuralFieldType::Scalar(ScalarType::Integer(u32_ty)),
                        None,
                    ),
                ],
                storage: StructuralRecordStorage::Packed,
            },
        ));
        let authored_view_fields = vec![
            make_field(
                1,
                BindingRelevance::Relevant,
                StructuralFieldType::Scalar(ScalarType::Integer(u32_ty)),
                Some(AuthoredFieldStorage::Direct { byte_offset: 8 }),
            ),
            make_field(
                2,
                BindingRelevance::Erased,
                StructuralFieldType::Scalar(ScalarType::Integer(u128_ty)),
                Some(AuthoredFieldStorage::Direct { byte_offset: 64 }),
            ),
        ];
        module.types.structural_types.push(make_type_decl(
            access_view_rec_id,
            StructuralTypeShape::Record {
                fields: authored_view_fields.clone(),
                storage: StructuralRecordStorage::AccessView(AuthoredRecordStorage {
                    byte_size: 16,
                    byte_alignment: 8,
                }),
            },
        ));
        module.types.structural_types.push(make_type_decl(
            accessor_rec_id,
            StructuralTypeShape::Record {
                fields: authored_view_fields,
                storage: StructuralRecordStorage::Accessor(AuthoredRecordStorage {
                    byte_size: 16,
                    byte_alignment: 8,
                }),
            },
        ));
        module.types.structural_types.push(make_type_decl(
            bounded_owned_id,
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedOwned { capacity: 12 }),
        ));

        let execution = TerminalExecution::start_with_program(
            program,
            &[],
            crate::TerminalStructuralInputs::default(),
            None,
            None,
        )
        .unwrap();
        let types = execution.structural_types();

        assert_eq!(type_size_align(&types, atomic_128_id, 8), (16, 16));
        assert_eq!(type_size_align(&types, packed_atomic_rec_id, 8), (32, 16));
        let StructuralTypeShape::Record { fields, storage } =
            &types.get(&packed_atomic_rec_id).unwrap().shape
        else {
            unreachable!()
        };
        assert_eq!(
            record_field_offsets(&types, fields, storage, 8),
            vec![(0, 0, 1), (1, 16, 16)]
        );

        assert_eq!(type_size_align(&types, packed_bytes_rec_id, 8), (32, 8));
        let StructuralTypeShape::Record { fields, storage } =
            &types.get(&packed_bytes_rec_id).unwrap().shape
        else {
            unreachable!()
        };
        assert_eq!(
            record_field_offsets(&types, fields, storage, 8),
            vec![(0, 0, 16), (1, 16, 8), (2, 24, 4)]
        );

        assert_eq!(type_size_align(&types, bounded_owned_id, 8), (20, 8));

        for rec_id in [access_view_rec_id, accessor_rec_id] {
            assert_eq!(type_size_align(&types, rec_id, 8), (16, 8));
            let StructuralTypeShape::Record { fields, storage } =
                &types.get(&rec_id).unwrap().shape
            else {
                unreachable!()
            };
            assert_eq!(
                record_field_offsets(&types, fields, storage, 8),
                vec![(0, 8, 4)]
            );
        }
    }

    #[test]
    fn read_structural_range_rejects_arithmetic_overflow() {
        let u32_ty = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        let scalar_type = StructuralTypeId::new(1).unwrap();
        let mut program = empty_program();
        let module = Arc::get_mut(&mut program).unwrap().fixture_module_mut();
        module.types.structural_types.push(make_type_decl(
            scalar_type,
            StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(u32_ty)),
        ));
        let execution = TerminalExecution::start_with_program(
            program,
            &[],
            crate::TerminalStructuralInputs::default(),
            None,
            None,
        )
        .unwrap();
        let place = StructuralRuntimePlace {
            opaque_identity: 1,
            path: Vec::new(),
        };
        let mut out = [0u8; 4];
        assert!(matches!(
            execution.read_structural_range(&place, scalar_type, 8, 0, usize::MAX - 1, &mut out),
            Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
        ));
        assert!(matches!(
            execution.read_structural_range(&place, scalar_type, 8, usize::MAX - 1, 0, &mut out),
            Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
        ));
    }
}
