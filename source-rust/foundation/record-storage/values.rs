// `Record` implementations for standard Rust primitives, collections, shared pointers, and OS paths.

use crate::{Record, RecordError, RecordReader, RecordWriter};
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::hash::{BuildHasher, Hash};
use std::marker::PhantomData;
use std::sync::Arc;

impl Record for u8 {
    #[inline]
    fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> {
        output.push(*self)
    }
    #[inline]
    fn read<Context>(input: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        input.take_byte()
    }
    #[inline]
    fn write_slice(slice: &[Self], output: &mut RecordWriter) -> Result<(), RecordError> {
        output.extend(slice)
    }
    #[inline]
    fn read_vec<Context>(
        length: usize,
        input: &mut RecordReader<'_, Context>,
    ) -> Result<Vec<Self>, RecordError> {
        Ok(input.take(length)?.to_vec())
    }
    #[inline]
    fn read_boxed_slice<Context>(
        length: usize,
        input: &mut RecordReader<'_, Context>,
    ) -> Result<Box<[Self]>, RecordError> {
        Ok(Box::<[u8]>::from(input.take(length)?))
    }
    #[inline]
    fn read_arc_slice<Context>(
        length: usize,
        input: &mut RecordReader<'_, Context>,
    ) -> Result<Arc<[Self]>, RecordError> {
        Ok(Arc::<[u8]>::from(input.take(length)?))
    }
    #[inline]
    fn read_array<Context, const N: usize>(
        input: &mut RecordReader<'_, Context>,
    ) -> Result<[Self; N], RecordError> {
        let mut values = [0u8; N];
        values.copy_from_slice(input.take(N)?);
        Ok(values)
    }
}

impl Record for i8 {
    #[inline]
    fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> {
        output.push(*self as u8)
    }
    #[inline]
    fn read<Context>(input: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        Ok(input.take_byte()? as Self)
    }
    #[inline]
    fn write_slice(slice: &[Self], output: &mut RecordWriter) -> Result<(), RecordError> {
        let reserved_bytes = output.reserve_bytes(slice.len())?;
        reserved_bytes.extend(slice.iter().map(|&value| value as u8));
        Ok(())
    }
    #[inline]
    fn read_vec<Context>(
        length: usize,
        input: &mut RecordReader<'_, Context>,
    ) -> Result<Vec<Self>, RecordError> {
        Ok(input.take(length)?.iter().map(|&byte| byte as i8).collect())
    }
    #[inline]
    fn read_boxed_slice<Context>(
        length: usize,
        input: &mut RecordReader<'_, Context>,
    ) -> Result<Box<[Self]>, RecordError> {
        Ok(input.take(length)?.iter().map(|&byte| byte as i8).collect())
    }
    #[inline]
    fn read_arc_slice<Context>(
        length: usize,
        input: &mut RecordReader<'_, Context>,
    ) -> Result<Arc<[Self]>, RecordError> {
        Ok(Arc::from_iter(
            input.take(length)?.iter().map(|&byte| byte as i8),
        ))
    }
    #[inline]
    fn read_array<Context, const N: usize>(
        input: &mut RecordReader<'_, Context>,
    ) -> Result<[Self; N], RecordError> {
        let raw = input.take(N)?;
        Ok(std::array::from_fn(|index| raw[index] as i8))
    }
}

macro_rules! integer {
    ($($kind:ty),*) => {$ (
        impl Record for $kind {
            #[inline]
            fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> { output.extend(&self.to_le_bytes()) }
            #[inline]
            fn read<Context>(input: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
                let mut bytes = [0u8; std::mem::size_of::<Self>()];
                bytes.copy_from_slice(input.take(std::mem::size_of::<Self>())?);
                Ok(Self::from_le_bytes(bytes))
            }
            #[inline]
            fn write_slice(slice: &[Self], output: &mut RecordWriter) -> Result<(), RecordError> {
                let total_bytes = slice
                    .len()
                    .checked_mul(std::mem::size_of::<Self>())
                    .ok_or_else(|| output.error("encoded byte limit exceeded"))?;
                let reserved_bytes = output.reserve_bytes(total_bytes)?;
                for value in slice {
                    reserved_bytes.extend_from_slice(&value.to_le_bytes());
                }
                Ok(())
            }
            #[inline]
            fn read_vec<Context>(
                length: usize,
                input: &mut RecordReader<'_, Context>,
            ) -> Result<Vec<Self>, RecordError> {
                const WIDTH: usize = std::mem::size_of::<$kind>();
                let total_bytes = length
                    .checked_mul(WIDTH)
                    .ok_or_else(|| input.error("byte length overflow"))?;
                let raw = input.take(total_bytes)?;
                let (chunks, _) = raw.as_chunks::<WIDTH>();
                let mut values = Vec::with_capacity(length);
                values.extend(chunks.iter().map(|chunk| Self::from_le_bytes(*chunk)));
                Ok(values)
            }
            #[inline]
            fn read_boxed_slice<Context>(
                length: usize,
                input: &mut RecordReader<'_, Context>,
            ) -> Result<Box<[Self]>, RecordError> {
                const WIDTH: usize = std::mem::size_of::<$kind>();
                let total_bytes = length
                    .checked_mul(WIDTH)
                    .ok_or_else(|| input.error("byte length overflow"))?;
                let raw = input.take(total_bytes)?;
                let (chunks, _) = raw.as_chunks::<WIDTH>();
                Ok(chunks.iter().map(|chunk| Self::from_le_bytes(*chunk)).collect())
            }
            #[inline]
            fn read_arc_slice<Context>(
                length: usize,
                input: &mut RecordReader<'_, Context>,
            ) -> Result<Arc<[Self]>, RecordError> {
                const WIDTH: usize = std::mem::size_of::<$kind>();
                let total_bytes = length
                    .checked_mul(WIDTH)
                    .ok_or_else(|| input.error("byte length overflow"))?;
                let raw = input.take(total_bytes)?;
                let (chunks, _) = raw.as_chunks::<WIDTH>();
                Ok(Arc::from_iter(
                    chunks.iter().map(|chunk| Self::from_le_bytes(*chunk)),
                ))
            }
            #[inline]
            fn read_array<Context, const N: usize>(
                input: &mut RecordReader<'_, Context>,
            ) -> Result<[Self; N], RecordError> {
                const WIDTH: usize = std::mem::size_of::<$kind>();
                let total_bytes = N
                    .checked_mul(WIDTH)
                    .ok_or_else(|| input.error("byte length overflow"))?;
                let raw = input.take(total_bytes)?;
                let (chunks, _) = raw.as_chunks::<WIDTH>();
                Ok(std::array::from_fn(|index| Self::from_le_bytes(chunks[index])))
            }
        }
    )*};
}
integer!(u16, u32, u64, u128, i16, i32, i64, i128, f32, f64);

impl Record for usize {
    fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> {
        let value = u64::try_from(*self).map_err(|_| output.error("size exceeds record width"))?;
        output.write_var_u64(value)
    }
    fn read<Context>(input: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        usize::try_from(input.read_var_u64()?).map_err(|_| input.error("size exceeds host width"))
    }
}

impl Record for isize {
    fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> {
        i64::try_from(*self)
            .map_err(|_| output.error("signed size exceeds record width"))?
            .write(output)
    }
    fn read<Context>(input: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        isize::try_from(i64::read(input)?)
            .map_err(|_| input.error("signed size exceeds host width"))
    }
}

impl Record for bool {
    #[inline]
    fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> {
        u8::from(*self).write(output)
    }
    #[inline]
    fn read<Context>(input: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        match u8::read(input)? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(input.error("invalid Boolean")),
        }
    }
    #[inline]
    fn write_slice(slice: &[Self], output: &mut RecordWriter) -> Result<(), RecordError> {
        let reserved_bytes = output.reserve_bytes(slice.len())?;
        reserved_bytes.extend(slice.iter().map(|&value| u8::from(value)));
        Ok(())
    }
    // Bulk-validate bytes as 0 or 1, reporting the exact 1-based offset of the
    // first invalid byte so error positions match element-by-element decoding.
    #[inline]
    fn read_vec<Context>(
        length: usize,
        input: &mut RecordReader<'_, Context>,
    ) -> Result<Vec<Self>, RecordError> {
        let start_position = input.position();
        let raw = input.take(length)?;
        if let Some(bad_index) = raw.iter().position(|&byte| byte > 1) {
            return Err(input.error_at(start_position + bad_index + 1, "invalid Boolean"));
        }
        Ok(raw.iter().map(|&byte| byte != 0).collect())
    }
    #[inline]
    fn read_boxed_slice<Context>(
        length: usize,
        input: &mut RecordReader<'_, Context>,
    ) -> Result<Box<[Self]>, RecordError> {
        let start_position = input.position();
        let raw = input.take(length)?;
        if let Some(bad_index) = raw.iter().position(|&byte| byte > 1) {
            return Err(input.error_at(start_position + bad_index + 1, "invalid Boolean"));
        }
        Ok(raw.iter().map(|&byte| byte != 0).collect())
    }
    #[inline]
    fn read_arc_slice<Context>(
        length: usize,
        input: &mut RecordReader<'_, Context>,
    ) -> Result<Arc<[Self]>, RecordError> {
        let start_position = input.position();
        let raw = input.take(length)?;
        if let Some(bad_index) = raw.iter().position(|&byte| byte > 1) {
            return Err(input.error_at(start_position + bad_index + 1, "invalid Boolean"));
        }
        Ok(Arc::from_iter(raw.iter().map(|&byte| byte != 0)))
    }
    #[inline]
    fn read_array<Context, const N: usize>(
        input: &mut RecordReader<'_, Context>,
    ) -> Result<[Self; N], RecordError> {
        let start_position = input.position();
        let raw = input.take(N)?;
        if let Some(bad_index) = raw.iter().position(|&byte| byte > 1) {
            return Err(input.error_at(start_position + bad_index + 1, "invalid Boolean"));
        }
        Ok(std::array::from_fn(|index| raw[index] != 0))
    }
}

impl Record for char {
    fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> {
        (*self as u32).write(output)
    }
    fn read<Context>(input: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        char::from_u32(u32::read(input)?).ok_or_else(|| input.error("invalid Unicode scalar"))
    }
}

impl Record for () {
    fn write(&self, _: &mut RecordWriter) -> Result<(), RecordError> {
        Ok(())
    }
    fn read<Context>(_: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        Ok(())
    }
}

impl<T> Record for PhantomData<T> {
    fn write(&self, _: &mut RecordWriter) -> Result<(), RecordError> {
        Ok(())
    }
    fn read<Context>(_: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        Ok(PhantomData)
    }
}

impl<T: Record> Record for Option<T> {
    fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> {
        output.record(|output| match self {
            None => 0u8.write(output),
            Some(value) => {
                1u8.write(output)?;
                value.write(output)
            }
        })
    }
    fn read<Context>(input: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        input.record(|input| match u8::read(input)? {
            0 => Ok(None),
            1 => T::read(input).map(Some),
            _ => Err(input.error("invalid optional value")),
        })
    }
}

impl<T: Record, E: Record> Record for Result<T, E> {
    fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> {
        output.record(|output| match self {
            Ok(value) => {
                0u8.write(output)?;
                value.write(output)
            }
            Err(error) => {
                1u8.write(output)?;
                error.write(output)
            }
        })
    }
    fn read<Context>(input: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        input.record(|input| match u8::read(input)? {
            0 => T::read(input).map(Ok),
            1 => E::read(input).map(Err),
            _ => Err(input.error("invalid result value")),
        })
    }
}

impl<T: Record> Record for Vec<T> {
    fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> {
        output.record(|output| {
            output.sequence(self.len())?;
            T::write_slice(self, output)
        })
    }
    fn read<Context>(input: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        input.record(|input| {
            let length = input.sequence::<T>()?;
            T::read_vec(length, input)
        })
    }
}

impl<T: Record, const N: usize> Record for [T; N] {
    fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> {
        output.sequence(N)?;
        T::write_slice(self, output)
    }
    fn read<Context>(input: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        let length = input.sequence::<T>()?;
        if length != N {
            return Err(input.error("fixed array has another length"));
        }
        T::read_array(input)
    }
}

impl Record for String {
    fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> {
        output.sequence(self.len())?;
        output.extend(self.as_bytes())
    }
    fn read<Context>(input: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        let length = input.sequence::<u8>()?;
        let text =
            std::str::from_utf8(input.take(length)?).map_err(|_| input.error("invalid UTF-8"))?;
        Ok(text.to_owned())
    }
}

impl Record for Cow<'_, str> {
    fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> {
        output.sequence(self.len())?;
        output.extend(self.as_bytes())
    }
    fn read<Context>(input: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        String::read(input).map(Cow::Owned)
    }
}

impl<T: Record> Record for Box<T> {
    fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> {
        output.record(|output| self.as_ref().write(output))
    }
    fn read<Context>(input: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        input.record(|input| {
            input.allocate(std::mem::size_of::<T>())?;
            T::read(input).map(Box::new)
        })
    }
}

impl<T: Record> Record for Box<[T]> {
    fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> {
        output.record(|output| {
            output.sequence(self.len())?;
            T::write_slice(self, output)
        })
    }
    fn read<Context>(input: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        input.record(|input| {
            let length = input.sequence::<T>()?;
            T::read_boxed_slice(length, input)
        })
    }
}

// Wire layout for shared `Arc` values: 1-based `u64` identity followed by a
// `bool` definition flag (`true` = payload follows, `false` = back-reference).
impl<T: Record + 'static> Record for Arc<T> {
    fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> {
        output.record(|output| {
            let (identity, first) = output.shared_identity(Arc::as_ptr(self), 0)?;
            identity.write(output)?;
            first.write(output)?;
            if first {
                self.as_ref().write(output)?;
            }
            Ok(())
        })
    }
    fn read<Context>(input: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        input.record(|input| {
            let identity = u64::read(input)?;
            if !bool::read(input)? {
                return input.shared::<Self>(identity);
            }
            input.reject_external_definition::<Self>()?;
            input.begin_shared(identity)?;
            let allocation = crate::shared_allocation_bytes(std::alloc::Layout::new::<T>())
                .ok_or_else(|| input.error("shared allocation layout overflow"))?;
            input.allocate(allocation)?;
            let value = Arc::new(T::read(input)?);
            input.finish_shared(identity, value)
        })
    }
}

impl Record for Arc<str> {
    fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> {
        let (identity, first) = output.shared_identity(Arc::as_ptr(self), self.len())?;
        identity.write(output)?;
        first.write(output)?;
        if first {
            output.sequence(self.len())?;
            output.extend(self.as_bytes())?;
        }
        Ok(())
    }
    fn read<Context>(input: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        let identity = u64::read(input)?;
        if !bool::read(input)? {
            return input.shared::<Self>(identity);
        }
        input.reject_external_definition::<Self>()?;
        input.begin_shared(identity)?;
        let length = input.sequence::<u8>()?;
        let text =
            std::str::from_utf8(input.take(length)?).map_err(|_| input.error("invalid UTF-8"))?;
        let layout = std::alloc::Layout::array::<u8>(text.len())
            .ok()
            .and_then(crate::shared_allocation_bytes)
            .ok_or_else(|| input.error("shared text allocation layout overflow"))?;
        input.allocate(layout)?;
        input.finish_shared(identity, Arc::<str>::from(text))
    }
}

impl<T: Record + 'static> Record for Arc<[T]> {
    fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> {
        let (identity, first) = output.shared_identity(Arc::as_ptr(self), self.len())?;
        identity.write(output)?;
        first.write(output)?;
        if first {
            output.record(|output| {
                output.sequence(self.len())?;
                T::write_slice(self, output)
            })?;
        }
        Ok(())
    }
    fn read<Context>(input: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        let identity = u64::read(input)?;
        if !bool::read(input)? {
            return input.shared::<Self>(identity);
        }
        input.reject_external_definition::<Self>()?;
        input.begin_shared(identity)?;
        let values = input.record(|input| {
            let length = input.sequence::<T>()?;
            let allocation = std::alloc::Layout::array::<T>(length)
                .ok()
                .and_then(crate::shared_allocation_bytes)
                .ok_or_else(|| input.error("shared slice allocation layout overflow"))?;
            input.allocate(allocation)?;
            T::read_arc_slice(length, input)
        })?;
        input.finish_shared(identity, values)
    }
}

macro_rules! tuple {
    ($($name:ident:$position:tt),*) => {
        impl<$($name: Record),*> Record for ($($name,)*) {
            fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> { $(self.$position.write(output)?;)* Ok(()) }
            fn read<Context>(input: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> { Ok(($(<$name as Record>::read(input)?,)*)) }
        }
    };
}
tuple!(A:0);
tuple!(A:0,B:1);
tuple!(A:0,B:1,C:2);
tuple!(A:0,B:1,C:2,D:3);
tuple!(A:0,B:1,C:2,D:3,E:4);
tuple!(A:0,B:1,C:2,D:3,E:4,F:5);
tuple!(A:0,B:1,C:2,D:3,E:4,F:5,G:6);
tuple!(A:0,B:1,C:2,D:3,E:4,F:5,G:6,H:7);

// An ordered collection iterates in its keys' `Ord`, which for an interned
// number is the order it was minted in. Under a renumbering those numbers are
// written canonically, so we sort entries by their encoded keys. Without
// renumbering the collection's `Ord` already gives a stable order.
impl<K: Record + Ord, V: Record> Record for BTreeMap<K, V> {
    fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> {
        output.record(|output| {
            output.sequence(self.len())?;
            if output.is_renumbering() && self.len() > 1 {
                return write_in_canonical_key_order(self.iter(), output, |key, value, output| {
                    key.write(output)?;
                    value.write(output)
                });
            }
            for (key, value) in self {
                key.write(output)?;
                value.write(output)?;
            }
            Ok(())
        })
    }
    fn read<Context>(input: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        input.record(|input| {
            let length = input.sequence::<(K, V)>()?;
            let mut values = Self::new();
            for _ in 0..length {
                let key = K::read(input)?;
                let value = V::read(input)?;
                if values.insert(key, value).is_some() {
                    return Err(input.error("duplicate map key"));
                }
            }
            Ok(values)
        })
    }
}

impl<T: Record + Ord> Record for BTreeSet<T> {
    fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> {
        output.record(|output| {
            output.sequence(self.len())?;
            if output.is_renumbering() && self.len() > 1 {
                return write_in_canonical_key_order(
                    self.iter().map(|value| (value, ())),
                    output,
                    |value, (), output| value.write(output),
                );
            }
            for value in self {
                value.write(output)?;
            }
            Ok(())
        })
    }
    fn read<Context>(input: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        input.record(|input| {
            let length = input.sequence::<T>()?;
            let mut values = Self::new();
            for _ in 0..length {
                if !values.insert(T::read(input)?) {
                    return Err(input.error("duplicate set entry"));
                }
            }
            Ok(values)
        })
    }
}

// A hashed collection iterates in an order chosen per instance, so writing it
// in that order gave equal values different bytes, and a key over a record's
// bytes never matched again. We encode each key with the writer's current
// renumbering in a single pass and sort by those encoded key spans only when
// out of order. Distinct key encodings give a stable order across hash seeds.
// The reader inserts each entry and rejects duplicates.
pub fn write_in_canonical_key_order<'value, K: Record + 'value, Entry>(
    entries: impl Iterator<Item = (&'value K, Entry)>,
    output: &mut RecordWriter,
    mut write_entry: impl FnMut(&'value K, Entry, &mut RecordWriter) -> Result<(), RecordError>,
) -> Result<(), RecordError> {
    let (minimum_entry_count, _) = entries.size_hint();
    let mut encoded_keys = Vec::with_capacity(minimum_entry_count.saturating_mul(8));
    let mut keyed_entries: Vec<(&'value K, Entry, usize, usize)> =
        Vec::with_capacity(minimum_entry_count);
    let mut key_writer = output.scratch();
    let mut already_sorted = true;
    for (key, entry) in entries {
        key_writer.reset_scratch_record();
        key.write(&mut key_writer)?;
        let encoded_key_start = encoded_keys.len();
        let encoded_key_bytes = key_writer.encoded_record_bytes();
        if already_sorted
            && let Some(&(_, _, previous_start, previous_end)) = keyed_entries.last()
            && &encoded_keys[previous_start..previous_end] > encoded_key_bytes
        {
            already_sorted = false;
        }
        encoded_keys.extend_from_slice(encoded_key_bytes);
        keyed_entries.push((key, entry, encoded_key_start, encoded_keys.len()));
    }
    if !already_sorted {
        keyed_entries.sort_unstable_by(|left, right| {
            encoded_keys[left.2..left.3].cmp(&encoded_keys[right.2..right.3])
        });
    }
    for (key, entry, _, _) in keyed_entries {
        write_entry(key, entry, output)?;
    }
    Ok(())
}

impl<K: Record + Hash + Eq, V: Record, S: BuildHasher + Default> Record for HashMap<K, V, S> {
    fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> {
        output.record(|output| {
            output.sequence(self.len())?;
            if self.len() > 1 {
                return write_in_canonical_key_order(self.iter(), output, |key, value, output| {
                    key.write(output)?;
                    value.write(output)
                });
            }
            for (key, value) in self {
                key.write(output)?;
                value.write(output)?;
            }
            Ok(())
        })
    }
    fn read<Context>(input: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        input.record(|input| {
            let length = input.sequence::<(K, V)>()?;
            let initial_capacity = if std::mem::size_of::<K>() == 0 {
                length.min(1)
            } else {
                length.min(input.remaining_bytes())
            };
            let mut values = Self::with_capacity_and_hasher(initial_capacity, S::default());
            for _ in 0..length {
                let key = K::read(input)?;
                let value = V::read(input)?;
                if values.insert(key, value).is_some() {
                    return Err(input.error("duplicate map key"));
                }
            }
            Ok(values)
        })
    }
}

impl<T: Record + Hash + Eq, S: BuildHasher + Default> Record for HashSet<T, S> {
    fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> {
        output.record(|output| {
            output.sequence(self.len())?;
            if self.len() > 1 {
                return write_in_canonical_key_order(
                    self.iter().map(|value| (value, ())),
                    output,
                    |value, (), output| value.write(output),
                );
            }
            for value in self {
                value.write(output)?;
            }
            Ok(())
        })
    }
    fn read<Context>(input: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        input.record(|input| {
            let length = input.sequence::<T>()?;
            let initial_capacity = if std::mem::size_of::<T>() == 0 {
                length.min(1)
            } else {
                length.min(input.remaining_bytes())
            };
            let mut values = Self::with_capacity_and_hasher(initial_capacity, S::default());
            for _ in 0..length {
                if !values.insert(T::read(input)?) {
                    return Err(input.error("duplicate set entry"));
                }
            }
            Ok(values)
        })
    }
}

impl<T: Record> Record for std::ops::Range<T> {
    fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> {
        self.start.write(output)?;
        self.end.write(output)
    }
    fn read<Context>(input: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        Ok(T::read(input)?..T::read(input)?)
    }
}

impl Record for std::time::Duration {
    fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> {
        self.as_secs().write(output)?;
        self.subsec_nanos().write(output)
    }
    fn read<Context>(input: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        let seconds = u64::read(input)?;
        let nanos = u32::read(input)?;
        if nanos >= 1_000_000_000 {
            return Err(input.error("invalid duration fraction"));
        }
        Ok(Self::new(seconds, nanos))
    }
}

// Prefix host paths with an OS tag (`0` = Unix raw bytes, `1` = Windows UTF-16
// code units) so decoding on a different host OS fails closed.
fn write_os_str(os_string: &std::ffi::OsStr, output: &mut RecordWriter) -> Result<(), RecordError> {
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        0u8.write(output)?;
        output.record(|output| {
            let bytes = os_string.as_bytes();
            output.sequence(bytes.len())?;
            output.extend(bytes)
        })
    }
    #[cfg(windows)]
    {
        use std::os::windows::ffi::OsStrExt;
        1u8.write(output)?;
        os_string.encode_wide().collect::<Vec<_>>().write(output)
    }
    #[cfg(not(any(unix, windows)))]
    {
        let _ = os_string;
        Err(output.error("host path encoding is unsupported"))
    }
}

impl Record for std::ffi::OsString {
    fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> {
        write_os_str(self.as_os_str(), output)
    }
    fn read<Context>(input: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        let tag = u8::read(input)?;
        #[cfg(unix)]
        {
            use std::os::unix::ffi::OsStringExt;
            if tag != 0 {
                return Err(input.error("foreign host path encoding"));
            }
            input.record(|input| {
                let length = input.sequence::<u8>()?;
                Ok(Self::from_vec(input.take(length)?.to_vec()))
            })
        }
        #[cfg(windows)]
        {
            use std::os::windows::ffi::OsStringExt;
            if tag != 1 {
                return Err(input.error("foreign host path encoding"));
            }
            Vec::<u16>::read(input).map(|words| Self::from_wide(&words))
        }
        #[cfg(not(any(unix, windows)))]
        {
            let _ = tag;
            Err(input.error("host path encoding is unsupported"))
        }
    }
}

impl Record for std::path::PathBuf {
    fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> {
        write_os_str(self.as_os_str(), output)
    }
    fn read<Context>(input: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        std::ffi::OsString::read(input).map(Self::from)
    }
}

impl Record for Box<std::path::Path> {
    fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> {
        write_os_str(self.as_os_str(), output)
    }
    fn read<Context>(input: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        std::path::PathBuf::read(input).map(std::path::PathBuf::into_boxed_path)
    }
}

impl<T: Clone + Record> Record for Cow<'_, [T]> {
    fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> {
        output.record(|output| {
            output.sequence(self.len())?;
            T::write_slice(self, output)
        })
    }
    fn read<Context>(input: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        Vec::<T>::read(input).map(Cow::Owned)
    }
}

macro_rules! nonzero {
    ($($name:ident:$primitive:ty),*) => {$ (
        impl Record for std::num::$name {
            fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> { self.get().write(output) }
            fn read<Context>(input: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
                Self::new(<$primitive>::read(input)?).ok_or_else(|| input.error("nonzero coordinate has the reserved zero value"))
            }
        }
    )*};
}
nonzero!(NonZeroU8:u8,NonZeroU16:u16,NonZeroU32:u32,NonZeroU64:u64,NonZeroU128:u128,NonZeroUsize:usize,NonZeroI8:i8,NonZeroI16:i16,NonZeroI32:i32,NonZeroI64:i64,NonZeroI128:i128,NonZeroIsize:isize);

impl Record for Box<str> {
    fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> {
        output.sequence(self.len())?;
        output.extend(self.as_bytes())
    }
    fn read<Context>(input: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        let length = input.sequence::<u8>()?;
        let text =
            std::str::from_utf8(input.take(length)?).map_err(|_| input.error("invalid UTF-8"))?;
        Ok(Self::from(text))
    }
}

impl<T: Record> Record for std::sync::Mutex<T> {
    fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> {
        self.lock()
            .map_err(|_| output.error("persistent graph owner is poisoned"))?
            .write(output)
    }
    fn read<Context>(input: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        T::read(input).map(Self::new)
    }
}
