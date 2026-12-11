use crate::{Record, RecordError, RecordLimits};
use std::any::TypeId;
use std::borrow::Cow;
use std::collections::HashMap;
use std::collections::hash_map::Entry;
use std::hash::{BuildHasher, Hasher};

type SharedValueKey = (TypeId, usize, usize);

const INLINE_SHARED_CAPACITY: usize = 8;

#[derive(Default)]
struct BuildSharedKeyHasher;

impl BuildHasher for BuildSharedKeyHasher {
    type Hasher = SharedKeyHasher;

    #[inline]
    fn build_hasher(&self) -> Self::Hasher {
        SharedKeyHasher(0)
    }
}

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

/// Inline-first shared-object table avoiding heap allocation and hashing for
/// small records and `encode_beside`, spilling to a fast-hashed map past 8 entries.
enum SharedValues {
    Inline {
        entries: [(SharedValueKey, u64); INLINE_SHARED_CAPACITY],
        len: usize,
    },
    Map(HashMap<SharedValueKey, u64, BuildSharedKeyHasher>),
}

impl SharedValues {
    #[inline]
    fn new() -> Self {
        Self::Inline {
            entries: [((TypeId::of::<()>(), 0, 0), 0); INLINE_SHARED_CAPACITY],
            len: 0,
        }
    }

    #[inline]
    fn insert_external(&mut self, key: SharedValueKey) {
        match self {
            Self::Inline { entries, len } if *len < INLINE_SHARED_CAPACITY => {
                entries[*len] = (key, 1);
                *len += 1;
            }
            Self::Inline { .. } => unreachable!("fresh writer always fits external entry inline"),
            Self::Map(map) => {
                map.insert(key, 1);
            }
        }
    }

    #[inline]
    fn clear(&mut self) {
        match self {
            Self::Inline { len, .. } => *len = 0,
            Self::Map(map) => map.clear(),
        }
    }
}

/*
    We reserve shared object 1 for `external` and write only references to
    it. An invocation can then supply its own source map without changing
    the encoded graph. A second allocation of the same shared type is an
    error because the reader supplies exactly one object of that type.
*/
pub fn encode_beside<T: Record, External: 'static>(
    value: &T,
    external: &std::sync::Arc<External>,
    limits: RecordLimits,
) -> Result<Vec<u8>, RecordError> {
    encode_beside_with(value, external, limits, |_| {})
}

/*
    `encode_beside`, after `configure` prepares the writer, which is how an
    owner installs a `renumber`ing before any of its numbers are written.
*/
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

/*
    `encode`, after `configure` prepares the writer; see `encode_beside_with`.
*/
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
    remaining_elements: usize,
    remaining_depth: usize,
    shared_values: SharedValues,
    external: Option<(TypeId, usize)>, // The one value of its type the reader supplies instead of the bytes.
    renumberings: Vec<Renumbering>,
}

/*
    The numbers one interning table hands out, written by their place in a
    canonical order instead of the order they were minted in.

    A table shared by parallel checking passes mints a number for a text the
    first time any thread asks for it, so the same program gets different
    numbers from one run to the next. Written as minted, equal programs gave
    different bytes and a key over them never matched again. The table's
    owner installs its canonical order (`renumber`) before writing, writes its
    own texts in that order, and writes every number through `renumbered`.
    The numbers then depend only on the table's texts; a reader rebuilds the
    table in that order and needs no change. `owner` names the one table the
    numbering belongs to, so a second table of the same kind in one record is
    refused rather than written under another table's numbering.
*/
#[derive(Clone)]
pub struct Renumbering {
    value_type: TypeId,
    owner: usize,
    numbers: std::sync::Arc<[u32]>,
}

impl RecordWriter {
    pub fn new(limits: RecordLimits) -> Self {
        Self {
            bytes: Vec::new(),
            remaining_elements: limits.elements,
            remaining_depth: limits.depth,
            shared_values: SharedValues::new(),
            external: None,
            renumberings: Vec::new(),
            limits,
        }
    }

    /*
        A writer for one value's bytes on their own, such as a key whose
        encoding orders a collection. It writes numbers under this writer's
        renumberings, so the order it gives is the order of what is written.
    */
    pub fn scratch(&self) -> Self {
        let mut scratch = Self::new(self.limits);
        scratch.renumberings = self.renumberings.clone();
        scratch
    }

    pub(crate) fn reset_scratch_record(&mut self) {
        self.bytes.clear();
        self.remaining_elements = self.limits.elements;
        self.remaining_depth = self.limits.depth;
        self.shared_values.clear();
        self.external = None;
    }

    pub(crate) fn encoded_record_bytes(&self) -> &[u8] {
        &self.bytes
    }

    /*
        Writes every number of `T` that `owner` minted as `numbers[slot]`; see
        `Renumbering`. The last installation for `T` wins.
    */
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

    /*
        Removes the renumbering of `T`, for a value that writes its own
        numbers under another table and then `restore_renumbering`s this one.
    */
    pub fn take_renumbering<T: ?Sized + 'static>(&mut self) -> Option<Renumbering> {
        let position = self
            .renumberings
            .iter()
            .position(|renumbering| renumbering.value_type == TypeId::of::<T>())?;
        Some(self.renumberings.swap_remove(position))
    }

    /* Puts back what `take_renumbering::<T>` removed. */
    pub fn restore_renumbering<T: ?Sized + 'static>(&mut self, renumbering: Option<Renumbering>) {
        let value_type = TypeId::of::<T>();
        self.renumberings
            .retain(|renumbering| renumbering.value_type != value_type);
        self.renumberings.extend(renumbering);
    }

    /* The table whose numbering `T` is written under, if any. */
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

    /*
        The number to write for `slot` of `T`. A slot the installed numbering
        does not cover was minted after it was taken, or by another table, and
        is refused.
    */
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

    /* Whether any numbers are written renumbered; ordered collections then
    write in the order of their keys' bytes, not of the minted numbers. */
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
        let out = self.reserve_bytes(bytes.len())?;
        out.extend_from_slice(bytes);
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
                    let mut map = HashMap::with_capacity_and_hasher(
                        INLINE_SHARED_CAPACITY * 2,
                        BuildSharedKeyHasher,
                    );
                    for &(existing_key, existing_identity) in &entries[..*len] {
                        map.insert(existing_key, existing_identity);
                    }
                    map.insert(shared_value_key, new_identity);
                    self.shared_values = SharedValues::Map(map);
                }
                Ok((new_identity, true))
            }
            SharedValues::Map(map) => {
                let current_len = map.len();
                match map.entry(shared_value_key) {
                    Entry::Occupied(existing) => Ok((*existing.get(), false)),
                    Entry::Vacant(vacant) => {
                        if self
                            .external
                            .is_some_and(|(external, _)| external == value_type)
                        {
                            return Err(make_error(
                                "a second value of the externally supplied type",
                            ));
                        }
                        self.remaining_elements = self
                            .remaining_elements
                            .checked_sub(1)
                            .ok_or_else(|| make_error("shared object limit exceeded"))?;
                        let new_identity = u64::try_from(current_len)
                            .ok()
                            .and_then(|value| value.checked_add(1))
                            .ok_or_else(|| make_error("shared object identity overflow"))?;
                        vacant.insert(new_identity);
                        Ok((new_identity, true))
                    }
                }
            }
        }
    }
}
