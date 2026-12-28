// Decodes bounded compiler records, restoring shared `Arc` identities and remapped storage generations.

use crate::{Record, RecordError, RecordLimits};
use std::any::{Any, TypeId};
use std::borrow::Cow;

/// Several framed records can draw from one allocation and element budget.
/// Each frame gets its own byte and depth limits. We debit the shared budget
/// after decoding the complete frame, including the check for trailing bytes.
pub fn decode_with_budget<T: Record>(
    bytes: &[u8],
    limits: &mut RecordLimits,
) -> Result<T, RecordError> {
    let mut reader = RecordReader::<()>::new(bytes, *limits)?;
    let value = T::read(&mut reader)?;
    let remaining_allocation = reader.remaining_allocation;
    let remaining_elements = reader.remaining_elements;
    reader.finish()?;
    limits.allocation = remaining_allocation;
    limits.elements = remaining_elements;
    Ok(value)
}
pub fn decode_beside<T: Record, External: Send + Sync + 'static>(
    bytes: &[u8],
    external: std::sync::Arc<External>,
    limits: RecordLimits,
) -> Result<T, RecordError> {
    let mut reader = RecordReader::<()>::new(bytes, limits)?;
    // Pre-populate shared identity 1 with the caller-supplied external Arc so
    // back-references resolve without an inline definition in the byte stream,
    // and reject any inline definition of that external type.
    reader.external_type = Some(TypeId::of::<std::sync::Arc<External>>());
    reader.shared_values.push(Some(Box::new(external)));
    let value = T::read(&mut reader)?;
    reader.finish()?;
    Ok(value)
}

struct RemappedGeneration {
    restored: u32,
    payload: Box<dyn Any>,
}

struct GenerationRemappingDomain {
    value_type: TypeId,
    generations: Vec<(u32, RemappedGeneration)>, // Kept sorted by stored generation for binary search without hashing.
}

pub struct RecordReader<'bytes, Context = ()> {
    bytes: &'bytes [u8],
    position: usize, // Next unread byte offset; also reported in `RecordError`.
    remaining_allocation: usize, // Remaining decoded heap byte budget.
    remaining_elements: usize, // Remaining count across sequences, shared objects, and remapped generations.
    remaining_depth: usize,    // Decremented on entering `record(...)` and restored on exit.
    pub context: Context,      // Caller-supplied decode context (defaults to `()`).
    shared_values: Vec<Option<Box<dyn Any>>>, // 1-based identity maps to index `identity - 1`; `None` while decoding payload to reject cycles.
    external_type: Option<TypeId>, // `TypeId` of `Arc<External>` when decoding beside an external object.
    generation_remappings: Vec<GenerationRemappingDomain>, // Registered per remapped domain so ordinary handles skip TypeId hashing.
}

impl<'bytes, Context> RecordReader<'bytes, Context> {
    pub fn with_context(
        bytes: &'bytes [u8],
        limits: RecordLimits,
        context: Context,
    ) -> Result<Self, RecordError> {
        if bytes.len() > limits.bytes {
            return Err(RecordError {
                position: 0,
                reason: "encoded byte limit exceeded".into(),
            });
        }
        Ok(Self {
            bytes,
            position: 0,
            remaining_allocation: limits.allocation,
            remaining_elements: limits.elements,
            remaining_depth: limits.depth,
            context,
            shared_values: Vec::new(),
            external_type: None,
            generation_remappings: Vec::new(),
        })
    }

    #[inline]
    pub fn take_byte(&mut self) -> Result<u8, RecordError> {
        let &byte = self
            .bytes
            .get(self.position)
            .ok_or_else(|| self.error("truncated value"))?;
        self.position += 1;
        Ok(byte)
    }

    #[inline]
    pub fn take(&mut self, byte_count: usize) -> Result<&'bytes [u8], RecordError> {
        let slice_end = self
            .position
            .checked_add(byte_count)
            .ok_or_else(|| self.error("byte length overflow"))?;
        let record_slice = self
            .bytes
            .get(self.position..slice_end)
            .ok_or_else(|| self.error("truncated value"))?;
        self.position = slice_end;
        Ok(record_slice)
    }

    #[inline]
    pub fn allocate(&mut self, bytes: usize) -> Result<(), RecordError> {
        self.remaining_allocation = self
            .remaining_allocation
            .checked_sub(bytes)
            .ok_or_else(|| self.error("decoded allocation limit exceeded"))?;
        Ok(())
    }

    // Canonical unsigned LEB128: 1- and 2-byte values decode inline, while
    // longer values spill to the cold loop where the 10th byte may carry only
    // bit 63. Multi-byte encodings ending in a zero payload byte are rejected.
    #[inline]
    pub fn read_var_u64(&mut self) -> Result<u64, RecordError> {
        let first_byte = self.take_byte()?;
        if first_byte < 0x80 {
            return Ok(u64::from(first_byte));
        }
        let second_byte = self.take_byte()?;
        let low_fourteen_bits = u64::from(first_byte & 0x7f) | (u64::from(second_byte & 0x7f) << 7);
        if second_byte < 0x80 {
            if second_byte == 0 {
                return Err(self.error("non-canonical varint"));
            }
            return Ok(low_fourteen_bits);
        }
        self.read_var_u64_slow(low_fourteen_bits)
    }

    #[cold]
    fn read_var_u64_slow(&mut self, mut decoded_value: u64) -> Result<u64, RecordError> {
        let remaining = &self.bytes[self.position..];
        let mut bit_shift = 14u32;
        for (offset, &encoded_byte) in remaining.iter().enumerate() {
            if bit_shift == 63 {
                self.position += offset + 1;
                if encoded_byte == 0 {
                    return Err(self.error("non-canonical varint"));
                }
                if encoded_byte > 1 {
                    return Err(self.error("varint overflow"));
                }
                return Ok(decoded_value | (u64::from(encoded_byte) << 63));
            }
            decoded_value |= u64::from(encoded_byte & 0x7f) << bit_shift;
            if encoded_byte < 0x80 {
                self.position += offset + 1;
                if encoded_byte == 0 {
                    return Err(self.error("non-canonical varint"));
                }
                return Ok(decoded_value);
            }
            bit_shift += 7;
        }
        self.position = self.bytes.len();
        Err(self.error("truncated value"))
    }

    #[inline]
    pub fn read_var_u32(&mut self) -> Result<u32, RecordError> {
        let value = self.read_var_u64()?;
        u32::try_from(value).map_err(|_| self.error("u32 varint overflow"))
    }

    pub fn sequence<T>(&mut self) -> Result<usize, RecordError> {
        let encoded_element_count = self.read_var_u64()?;
        self.charge_sequence::<T>(encoded_element_count)
    }

    /// Reads the fixed-width length used by external schemas such as OMGINST1.
    pub fn fixed_u64_sequence<T>(&mut self) -> Result<usize, RecordError> {
        let encoded_element_count = u64::read(self)?;
        self.charge_sequence::<T>(encoded_element_count)
    }

    fn charge_sequence<T>(&mut self, encoded_element_count: u64) -> Result<usize, RecordError> {
        let element_count = usize::try_from(encoded_element_count)
            .map_err(|_| self.error("sequence length exceeds this host"))?;
        self.remaining_elements = self
            .remaining_elements
            .checked_sub(element_count)
            .ok_or_else(|| self.error("sequence element limit exceeded"))?;
        let allocation_bytes = std::alloc::Layout::array::<T>(element_count)
            .map_err(|_| self.error("sequence allocation overflow"))?
            .size();
        self.allocate(allocation_bytes)?;
        Ok(element_count)
    }

    pub fn record<T>(
        &mut self,
        read: impl FnOnce(&mut Self) -> Result<T, RecordError>,
    ) -> Result<T, RecordError> {
        self.remaining_depth = self
            .remaining_depth
            .checked_sub(1)
            .ok_or_else(|| self.error("record nesting limit exceeded"))?;
        let result = read(self);
        self.remaining_depth += 1;
        result
    }

    pub fn finish(self) -> Result<(), RecordError> {
        if self.position == self.bytes.len() {
            Ok(())
        } else {
            Err(self.error("trailing bytes"))
        }
    }

    pub fn error(&self, reason: impl Into<Cow<'static, str>>) -> RecordError {
        RecordError {
            position: self.position,
            reason: reason.into(),
        }
    }

    #[inline]
    pub(crate) fn position(&self) -> usize {
        self.position
    }

    #[inline]
    pub(crate) fn remaining_bytes(&self) -> usize {
        self.bytes.len() - self.position
    }

    #[inline]
    pub(crate) fn error_at(
        &self,
        position: usize,
        reason: impl Into<Cow<'static, str>>,
    ) -> RecordError {
        RecordError {
            position,
            reason: reason.into(),
        }
    }

    pub(crate) fn reject_external_definition<T: 'static>(&self) -> Result<(), RecordError> {
        if self.external_type == Some(TypeId::of::<T>()) {
            return Err(self.error("a second value of the externally supplied type"));
        }
        Ok(())
    }

    pub fn begin_shared(&mut self, identity: u64) -> Result<(), RecordError> {
        if identity != self.shared_values.len() as u64 + 1 {
            return Err(self.error("shared object definitions are not in publication order"));
        }
        self.remaining_elements = self
            .remaining_elements
            .checked_sub(1)
            .ok_or_else(|| self.error("shared object limit exceeded"))?;
        self.allocate(std::mem::size_of::<Option<Box<dyn Any>>>())?;
        self.shared_values.push(None);
        Ok(())
    }

    pub fn finish_shared<T: Clone + 'static>(
        &mut self,
        identity: u64,
        value: T,
    ) -> Result<T, RecordError> {
        self.reject_external_definition::<T>()?;
        let shared_value_index = usize::try_from(identity)
            .ok()
            .and_then(|identity| identity.checked_sub(1))
            .ok_or_else(|| self.error("invalid shared object identity"))?;
        if self
            .shared_values
            .get(shared_value_index)
            .is_none_or(Option::is_some)
        {
            return Err(self.error("shared object was not reserved exactly once"));
        }
        self.allocate(std::mem::size_of::<T>())?;
        self.shared_values[shared_value_index] = Some(Box::new(value.clone()));
        Ok(value)
    }

    pub fn shared<T: Clone + 'static>(&self, identity: u64) -> Result<T, RecordError> {
        let shared_value_index = usize::try_from(identity)
            .ok()
            .and_then(|identity| identity.checked_sub(1))
            .ok_or_else(|| self.error("invalid shared object identity"))?;
        self.shared_values
            .get(shared_value_index)
            .and_then(Option::as_ref)
            .and_then(|value| value.downcast_ref::<T>())
            .cloned()
            .ok_or_else(|| self.error("shared object is forward, cyclic, or has another type"))
    }

    pub fn remap_generations<T: 'static>(&mut self) {
        let value_type = TypeId::of::<T>();
        if !self
            .generation_remappings
            .iter()
            .any(|domain| domain.value_type == value_type)
        {
            self.generation_remappings.push(GenerationRemappingDomain {
                value_type,
                generations: Vec::new(),
            });
        }
    }

    pub fn define_generation<T: 'static, Payload: Clone + PartialEq + 'static>(
        &mut self,
        original_generation: u32,
        payload: &Payload,
        allocate: impl FnOnce() -> Result<u32, &'static str>,
    ) -> Result<u32, RecordError> {
        let value_type = TypeId::of::<T>();
        let domain_index = self
            .generation_remappings
            .iter()
            .position(|domain| domain.value_type == value_type);
        let generation_insertion_index = if let Some(domain_index) = domain_index {
            match search_generation(
                &self.generation_remappings[domain_index].generations,
                original_generation,
            ) {
                Ok(generation_index) => {
                    let existing_mapping =
                        &self.generation_remappings[domain_index].generations[generation_index].1;
                    if existing_mapping.payload.downcast_ref::<Payload>() != Some(payload) {
                        return Err(
                            self.error("storage generation names conflicting retained payloads")
                        );
                    }
                    return Ok(existing_mapping.restored);
                }
                Err(generation_index) => Some(generation_index),
            }
        } else {
            None
        };
        self.allocate(
            2 * std::mem::size_of::<(u32, RemappedGeneration)>() + std::mem::size_of::<Payload>(),
        )?;
        self.remaining_elements = self
            .remaining_elements
            .checked_sub(1)
            .ok_or_else(|| self.error("generation correspondence limit exceeded"))?;
        let restored_generation = allocate().map_err(|reason| self.error(reason))?;
        let generation_mapping = (
            original_generation,
            RemappedGeneration {
                restored: restored_generation,
                payload: Box::new(payload.clone()),
            },
        );
        match (domain_index, generation_insertion_index) {
            (Some(domain_index), Some(generation_index)) => {
                self.generation_remappings[domain_index]
                    .generations
                    .insert(generation_index, generation_mapping);
            }
            _ => {
                self.generation_remappings.push(GenerationRemappingDomain {
                    value_type,
                    generations: vec![generation_mapping],
                });
            }
        }
        Ok(restored_generation)
    }

    #[inline]
    pub fn generation<T: 'static>(&self, original_generation: u32) -> Result<u32, RecordError> {
        if self.generation_remappings.is_empty() {
            return Ok(original_generation);
        }
        let value_type = TypeId::of::<T>();
        match self
            .generation_remappings
            .iter()
            .find(|domain| domain.value_type == value_type)
        {
            None => Ok(original_generation),
            Some(domain) => lookup_generation(&domain.generations, original_generation)
                .map(|generation_index| domain.generations[generation_index].1.restored)
                .ok_or_else(|| {
                    self.error("storage generation has no retained payload correspondence")
                }),
        }
    }
}

// Check the first and last entries before binary searching the interior, since
// small domains often hold 1-2 entries or look up the most recently added one.
#[inline]
fn lookup_generation(
    generations: &[(u32, RemappedGeneration)],
    original_generation: u32,
) -> Option<usize> {
    let &(first_generation, _) = generations.first()?;
    match first_generation.cmp(&original_generation) {
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = generations.len() - 1;
    if last_index == 0 {
        return None;
    }
    match generations[last_index].0.cmp(&original_generation) {
        std::cmp::Ordering::Equal => Some(last_index),
        std::cmp::Ordering::Less => None,
        std::cmp::Ordering::Greater => (last_index > 1)
            .then(|| {
                generations[1..last_index]
                    .binary_search_by_key(&original_generation, |&(stored_generation, _)| {
                        stored_generation
                    })
                    .ok()
                    .map(|offset| 1 + offset)
            })
            .flatten(),
    }
}

#[inline]
fn search_generation(
    generations: &[(u32, RemappedGeneration)],
    original_generation: u32,
) -> Result<usize, usize> {
    let Some(&(first_generation, _)) = generations.first() else {
        return Err(0);
    };
    match first_generation.cmp(&original_generation) {
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Greater => return Err(0),
        std::cmp::Ordering::Less => {}
    }
    let last_index = generations.len() - 1;
    if last_index == 0 {
        return Err(1);
    }
    match generations[last_index].0.cmp(&original_generation) {
        std::cmp::Ordering::Equal => Ok(last_index),
        std::cmp::Ordering::Less => Err(generations.len()),
        std::cmp::Ordering::Greater => {
            if last_index == 1 {
                return Err(1);
            }
            match generations[1..last_index]
                .binary_search_by_key(&original_generation, |&(stored_generation, _)| {
                    stored_generation
                }) {
                Ok(offset) => Ok(1 + offset),
                Err(offset) => Err(1 + offset),
            }
        }
    }
}

impl<'bytes, Context: Default> RecordReader<'bytes, Context> {
    pub fn new(bytes: &'bytes [u8], limits: RecordLimits) -> Result<Self, RecordError> {
        Self::with_context(bytes, limits, Context::default())
    }
}
