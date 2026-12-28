// Encodes bounded compiler records with `Arc` deduplication, external-value references, and canonical interner renumbering.

use crate::{Record, RecordError, RecordLimits};
use std::any::TypeId;
use std::borrow::Cow;
use std::hash::{Hash, Hasher};

type SharedValueKey = (TypeId, usize, usize);

const INLINE_SHARED_CAPACITY: usize = 8;
const INITIAL_TABLE_SLOTS: usize = 32;

#[inline]
fn empty_shared_key() -> SharedValueKey {
    (TypeId::of::<()>(), 0, 0)
}

// FxHash-style rotate-xor-multiply mixer; table keys are local pointers and
// `TypeId`s rather than untrusted inputs.
struct SharedKeyHasher(u64);

impl SharedKeyHasher {
    const MIX: u64 = 0x517c_c1b7_2722_0a95;

    #[inline]
    fn mix(&mut self, word: u64) {
        self.0 = (self.0.rotate_left(5) ^ word).wrapping_mul(Self::MIX);
    }
}

impl Hasher for SharedKeyHasher {
    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }

    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        let (chunks, tail) = bytes.as_chunks::<8>();
        for &chunk in chunks {
            self.mix(u64::from_ne_bytes(chunk));
        }
        if !tail.is_empty() {
            let mut last = 0u64;
            for &byte in tail {
                last = (last << 8) | u64::from(byte);
            }
            self.mix(last);
        }
    }

    #[inline]
    fn write_u64(&mut self, value: u64) {
        self.mix(value);
    }

    #[inline]
    fn write_u128(&mut self, value: u128) {
        self.mix(value as u64);
        self.mix((value >> 64) as u64);
    }

    #[inline]
    fn write_usize(&mut self, value: usize) {
        self.mix(value as u64);
    }
}

#[inline]
fn hash_shared_key(key: SharedValueKey) -> usize {
    let mut hasher = SharedKeyHasher(0);
    key.0.hash(&mut hasher);
    hasher.mix(key.1 as u64);
    hasher.mix(key.2 as u64);
    hasher.0 as usize
}

/// Inline-first shared-object table avoiding heap allocation and hashing for
/// small records and `encode_beside`, spilling to a flat open-addressed table
/// past 8 entries (valid shared identities are 1-based; `0` marks an empty slot).
enum SharedValues {
    Inline {
        entries: [(SharedValueKey, u64); INLINE_SHARED_CAPACITY],
        len: usize,
    },
    Table {
        slots: Vec<(SharedValueKey, u64)>,
        len: usize,
    },
}

impl SharedValues {
    #[inline]
    fn new() -> Self {
        Self::Inline {
            entries: [(empty_shared_key(), 0); INLINE_SHARED_CAPACITY],
            len: 0,
        }
    }

    #[inline]
    fn find_slot(slots: &[(SharedValueKey, u64)], key: SharedValueKey) -> (usize, u64) {
        let mask = slots.len() - 1;
        let mut slot_index = hash_shared_key(key) & mask;
        loop {
            let (existing_key, existing_identity) = slots[slot_index];
            if existing_identity == 0 || existing_key == key {
                return (slot_index, existing_identity);
            }
            slot_index = (slot_index + 1) & mask;
        }
    }

    #[inline]
    fn insert_into_slots(slots: &mut [(SharedValueKey, u64)], key: SharedValueKey, identity: u64) {
        let mask = slots.len() - 1;
        let mut slot_index = hash_shared_key(key) & mask;
        while slots[slot_index].1 != 0 {
            slot_index = (slot_index + 1) & mask;
        }
        slots[slot_index] = (key, identity);
    }

    fn grow_table(slots: &mut Vec<(SharedValueKey, u64)>) {
        let new_length = slots.len().saturating_mul(2).max(INITIAL_TABLE_SLOTS);
        let mut grown = vec![(empty_shared_key(), 0); new_length];
        for &(existing_key, existing_identity) in slots.iter() {
            if existing_identity != 0 {
                Self::insert_into_slots(&mut grown, existing_key, existing_identity);
            }
        }
        *slots = grown;
    }

    #[inline]
    fn insert_external(&mut self, key: SharedValueKey) {
        match self {
            Self::Inline { entries, len } if *len < INLINE_SHARED_CAPACITY => {
                entries[*len] = (key, 1);
                *len += 1;
            }
            Self::Inline { .. } => unreachable!("fresh writer always fits external entry inline"),
            Self::Table { slots, len } => {
                // Keep load factor <= 70% without division or floating point.
                if (*len + 1) * 10 > slots.len() * 7 {
                    Self::grow_table(slots);
                }
                let (slot_index, existing_identity) = Self::find_slot(slots, key);
                slots[slot_index] = (key, 1);
                if existing_identity == 0 {
                    *len += 1;
                }
            }
        }
    }

    #[inline]
    fn clear(&mut self) {
        match self {
            Self::Inline { len, .. } => *len = 0,
            Self::Table { slots, len } => {
                if *len != 0 {
                    slots.fill((empty_shared_key(), 0));
                    *len = 0;
                }
            }
        }
    }
}

// We reserve shared object 1 for `external` and write only references to it.
// An invocation can then supply its own source map without changing the
// encoded graph. A second allocation of the same shared type is an error
// because the reader supplies exactly one object of that type.
pub fn encode_beside<T: Record, External: 'static>(
    value: &T,
    external: &std::sync::Arc<External>,
    limits: RecordLimits,
) -> Result<Vec<u8>, RecordError> {
    encode_beside_with(value, external, limits, |_| {})
}

// `encode_beside`, after `configure` prepares the writer (for example, to
// install a renumbering before any interned numbers are written).
pub fn encode_beside_with<T: Record, External: 'static>(
    value: &T,
    external: &std::sync::Arc<External>,
    limits: RecordLimits,
    configure: impl FnOnce(&mut RecordWriter),
) -> Result<Vec<u8>, RecordError> {
    let mut writer = RecordWriter::new(limits);
    let external_address = std::sync::Arc::as_ptr(external).cast::<()>() as usize;
    writer
        .shared_values
        .insert_external((TypeId::of::<External>(), external_address, 0));
    writer.external = Some((TypeId::of::<External>(), external_address));
    configure(&mut writer);
    value.write(&mut writer)?;
    Ok(writer.finish())
}

// `encode`, after `configure` prepares the writer; see `encode_beside_with`.
pub fn encode_with<T: Record>(
    value: &T,
    limits: RecordLimits,
    configure: impl FnOnce(&mut RecordWriter),
) -> Result<Vec<u8>, RecordError> {
    let mut writer = RecordWriter::new(limits);
    configure(&mut writer);
    value.write(&mut writer)?;
    Ok(writer.finish())
}

pub struct RecordWriter {
    bytes: Vec<u8>,
    limits: RecordLimits,
    remaining_elements: usize, // Remaining budget across sequences and shared object definitions.
    remaining_depth: usize,    // Decremented on entering `record(...)` and restored on exit.
    shared_values: SharedValues, // Maps `(TypeId, pointer, length)` to 1-based shared identity.
    external: Option<(TypeId, usize)>, // The one value of its type the reader supplies instead of the bytes.
    renumberings: Vec<Renumbering>,    // Active per-type canonical slot remappings.
}

// The numbers one interning table hands out, written by their place in a
// canonical order instead of the order they were minted in.
//
// A table shared by parallel checking passes mints a number for a text the
// first time any thread asks for it, so the same program gets different
// numbers from one run to the next. Written as minted, equal programs gave
// different bytes and a key over them never matched again. The table's owner
// installs its canonical order (`renumber`) before writing, writes its own
// texts in that order, and writes every number through `renumbered`. The
// numbers then depend only on the table's texts; a reader rebuilds the table
// in that order and needs no change. `owner` names the one table the numbering
// belongs to, so a second table of the same kind in one record is refused
// rather than written under another table's numbering.
#[derive(Clone)]
pub struct Renumbering {
    value_type: TypeId,
    owner: usize, // Address of the owning interning table, used to reject a second table of the same type.
    numbers: std::sync::Arc<[u32]>, // Indexed by minted slot -> canonical number to write.
}

impl RecordWriter {
    pub fn new(limits: RecordLimits) -> Self {
        Self::with_buffer(limits, Vec::new())
    }

    /// Start an independent record using the allocation returned by `finish`.
    /// Only capacity carries over. All budgets and sharing tables start fresh.
    pub fn with_buffer(limits: RecordLimits, mut bytes: Vec<u8>) -> Self {
        bytes.clear();
        Self {
            bytes,
            remaining_elements: limits.elements,
            remaining_depth: limits.depth,
            shared_values: SharedValues::new(),
            external: None,
            renumberings: Vec::new(),
            limits,
        }
    }

    // A writer for one value's bytes on their own, such as a key whose
    // encoding orders a collection. It writes numbers under this writer's
    // renumberings, preserves any external `Arc` binding, and respects the
    // caller's remaining byte, element, and nesting budgets so the order it
    // gives matches what is written without serializing an external payload.
    pub fn scratch(&self) -> Self {
        let mut scratch_limits = self.limits;
        scratch_limits.bytes = self.limits.bytes.saturating_sub(self.bytes.len());
        scratch_limits.elements = self.remaining_elements;
        scratch_limits.depth = self.remaining_depth;
        let mut scratch = Self::new(scratch_limits);
        scratch.renumberings = self.renumberings.clone();
        scratch.external = self.external;
        if let Some((external_type, external_address)) = self.external {
            scratch
                .shared_values
                .insert_external((external_type, external_address, 0));
        }
        scratch
    }

    pub(crate) fn reset_scratch_record(&mut self) {
        self.bytes.clear();
        self.remaining_elements = self.limits.elements;
        self.remaining_depth = self.limits.depth;
        self.shared_values.clear();
        if let Some((external_type, external_address)) = self.external {
            self.shared_values
                .insert_external((external_type, external_address, 0));
        }
    }

    pub(crate) fn encoded_record_bytes(&self) -> &[u8] {
        &self.bytes
    }

    // Writes every number of `T` that `owner` minted as `numbers[slot]`; see
    // `Renumbering`. The last installation for `T` wins.
    pub fn renumber<T: ?Sized + 'static>(
        &mut self,
        owner: *const (),
        numbers: std::sync::Arc<[u32]>,
    ) {
        let value_type = TypeId::of::<T>();
        if let Some(existing) = self
            .renumberings
            .iter_mut()
            .find(|renumbering| renumbering.value_type == value_type)
        {
            existing.owner = owner as usize;
            existing.numbers = numbers;
            return;
        }
        self.renumberings.push(Renumbering {
            value_type,
            owner: owner as usize,
            numbers,
        });
    }

    // Removes the renumbering of `T`, for a value that writes its own numbers
    // under another table and then restores this one via `restore_renumbering`.
    pub fn take_renumbering<T: ?Sized + 'static>(&mut self) -> Option<Renumbering> {
        let position = self
            .renumberings
            .iter()
            .position(|renumbering| renumbering.value_type == TypeId::of::<T>())?;
        Some(self.renumberings.swap_remove(position))
    }

    // Puts back what `take_renumbering::<T>` removed.
    pub fn restore_renumbering<T: ?Sized + 'static>(&mut self, renumbering: Option<Renumbering>) {
        let value_type = TypeId::of::<T>();
        self.renumberings
            .retain(|renumbering| renumbering.value_type != value_type);
        self.renumberings.extend(renumbering);
    }

    // The table whose numbering `T` is written under, if any.
    #[inline]
    pub fn renumbering_owner<T: ?Sized + 'static>(&self) -> Option<(*const (), &[u32])> {
        if self.renumberings.is_empty() {
            return None;
        }
        let value_type = TypeId::of::<T>();
        self.renumberings
            .iter()
            .find(|renumbering| renumbering.value_type == value_type)
            .map(|renumbering| (renumbering.owner as *const (), &*renumbering.numbers))
    }

    // The number to write for `slot` of `T`. A slot the installed numbering
    // does not cover was minted after it was taken, or by another table, and
    // is refused.
    #[inline]
    pub fn renumbered<T: ?Sized + 'static>(&self, slot: usize) -> Result<usize, RecordError> {
        if self.renumberings.is_empty() {
            return Ok(slot);
        }
        match self.renumbering_owner::<T>() {
            None => Ok(slot),
            Some((_, numbers)) => numbers
                .get(slot)
                .map(|number| *number as usize)
                .ok_or_else(|| self.error("an interned number outside its table's renumbering")),
        }
    }

    // Whether any numbers are written renumbered; ordered collections then
    // write in the order of their keys' bytes, not of the minted numbers.
    #[inline]
    pub fn is_renumbering(&self) -> bool {
        !self.renumberings.is_empty()
    }

    #[inline]
    pub fn push(&mut self, byte: u8) -> Result<(), RecordError> {
        if self.bytes.len() >= self.limits.bytes {
            return Err(self.error("encoded byte limit exceeded"));
        }
        self.bytes.push(byte);
        Ok(())
    }

    #[inline]
    pub fn extend(&mut self, bytes: &[u8]) -> Result<(), RecordError> {
        let reserved_bytes = self.reserve_bytes(bytes.len())?;
        reserved_bytes.extend_from_slice(bytes);
        Ok(())
    }

    #[inline]
    pub(crate) fn reserve_bytes(&mut self, byte_count: usize) -> Result<&mut Vec<u8>, RecordError> {
        if self
            .bytes
            .len()
            .checked_add(byte_count)
            .is_none_or(|length| length > self.limits.bytes)
        {
            return Err(self.error("encoded byte limit exceeded"));
        }
        self.bytes.reserve(byte_count);
        Ok(&mut self.bytes)
    }

    #[inline]
    pub fn write_var_u64(&mut self, value: u64) -> Result<(), RecordError> {
        if value < 0x80 {
            return self.push(value as u8);
        }
        if value < 0x4000 {
            return self.extend(&[(value as u8) | 0x80, (value >> 7) as u8]);
        }
        self.write_var_u64_slow(value)
    }

    #[cold]
    fn write_var_u64_slow(&mut self, mut remaining_value: u64) -> Result<(), RecordError> {
        let mut encoded_bytes = [0u8; 10];
        let mut next_byte_index = 0;
        while remaining_value >= 0x80 {
            encoded_bytes[next_byte_index] = (remaining_value as u8) | 0x80;
            remaining_value >>= 7;
            next_byte_index += 1;
        }
        encoded_bytes[next_byte_index] = remaining_value as u8;
        self.extend(&encoded_bytes[..=next_byte_index])
    }

    #[inline]
    pub fn write_var_u32(&mut self, value: u32) -> Result<(), RecordError> {
        self.write_var_u64(u64::from(value))
    }

    pub fn sequence(&mut self, element_count: usize) -> Result<(), RecordError> {
        let encoded_element_count = self.charge_sequence(element_count)?;
        self.write_var_u64(encoded_element_count)
    }

    /// Writes the fixed-width length used by external schemas such as OMGINST1.
    pub fn fixed_u64_sequence(&mut self, element_count: usize) -> Result<(), RecordError> {
        let encoded_element_count = self.charge_sequence(element_count)?;
        self.extend(&encoded_element_count.to_le_bytes())
    }

    fn charge_sequence(&mut self, element_count: usize) -> Result<u64, RecordError> {
        self.remaining_elements = self
            .remaining_elements
            .checked_sub(element_count)
            .ok_or_else(|| self.error("sequence element limit exceeded"))?;
        u64::try_from(element_count)
            .map_err(|_| self.error("sequence length does not fit the record"))
    }

    pub fn finish(self) -> Vec<u8> {
        self.bytes
    }

    pub fn error(&self, reason: impl Into<Cow<'static, str>>) -> RecordError {
        RecordError {
            position: self.bytes.len(),
            reason: reason.into(),
        }
    }

    pub fn record<T>(
        &mut self,
        write: impl FnOnce(&mut Self) -> Result<T, RecordError>,
    ) -> Result<T, RecordError> {
        self.remaining_depth = self
            .remaining_depth
            .checked_sub(1)
            .ok_or_else(|| self.error("record nesting limit exceeded"))?;
        let result = write(self);
        self.remaining_depth += 1;
        result
    }

    pub fn shared_identity<T: ?Sized + 'static>(
        &mut self,
        pointer: *const T,
        length: usize,
    ) -> Result<(u64, bool), RecordError> {
        let value_type = TypeId::of::<T>();
        let shared_value_key = (value_type, pointer.cast::<()>() as usize, length);
        let position = self.bytes.len();
        let make_error = |reason: &'static str| RecordError {
            position,
            reason: Cow::Borrowed(reason),
        };
        match &mut self.shared_values {
            SharedValues::Inline { entries, len } => {
                for &(existing_key, existing_identity) in &entries[..*len] {
                    if existing_key == shared_value_key {
                        return Ok((existing_identity, false));
                    }
                }
                if self
                    .external
                    .is_some_and(|(external, _)| external == value_type)
                {
                    return Err(make_error("a second value of the externally supplied type"));
                }
                self.remaining_elements = self
                    .remaining_elements
                    .checked_sub(1)
                    .ok_or_else(|| make_error("shared object limit exceeded"))?;
                let new_identity = (*len as u64) + 1;
                if *len < INLINE_SHARED_CAPACITY {
                    entries[*len] = (shared_value_key, new_identity);
                    *len += 1;
                } else {
                    let mut slots = vec![(empty_shared_key(), 0); INITIAL_TABLE_SLOTS];
                    for &(existing_key, existing_identity) in &entries[..*len] {
                        SharedValues::insert_into_slots(
                            &mut slots,
                            existing_key,
                            existing_identity,
                        );
                    }
                    SharedValues::insert_into_slots(&mut slots, shared_value_key, new_identity);
                    self.shared_values = SharedValues::Table {
                        slots,
                        len: *len + 1,
                    };
                }
                Ok((new_identity, true))
            }
            SharedValues::Table { slots, len } => {
                let (slot_index, existing_identity) =
                    SharedValues::find_slot(slots, shared_value_key);
                if existing_identity != 0 {
                    return Ok((existing_identity, false));
                }
                if self
                    .external
                    .is_some_and(|(external, _)| external == value_type)
                {
                    return Err(make_error("a second value of the externally supplied type"));
                }
                self.remaining_elements = self
                    .remaining_elements
                    .checked_sub(1)
                    .ok_or_else(|| make_error("shared object limit exceeded"))?;
                let new_identity = u64::try_from(*len)
                    .ok()
                    .and_then(|value| value.checked_add(1))
                    .ok_or_else(|| make_error("shared object identity overflow"))?;
                // Keep load factor <= 70% without division or floating point.
                if (*len + 1) * 10 > slots.len() * 7 {
                    SharedValues::grow_table(slots);
                    SharedValues::insert_into_slots(slots, shared_value_key, new_identity);
                } else {
                    slots[slot_index] = (shared_value_key, new_identity);
                }
                *len += 1;
                Ok((new_identity, true))
            }
        }
    }
}
