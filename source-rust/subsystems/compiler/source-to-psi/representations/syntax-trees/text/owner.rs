// Support module defining `SyntaxTextOwner` and `RetainedSource` with process-wide generation IDs and lazy open-addressed lookup.

use arena::Handle;
use source_files::SlabStr;
use std::borrow::Borrow;
use std::sync::atomic::{AtomicU32, Ordering};

// :RetainedTextGeneration
// Every retained source buffer gets a unique process-wide monotonic generation
// ID (`arena_index` is always 1). Because these IDs are independent of syntax
// page generations, `PageRelocation` leaves `Handle<RetainedSource>` untouched,
// and `Record::read` remaps serialized generations onto fresh process-wide IDs
// so decoded forests cannot collide with live ones.
static NEXT_SOURCE_GENERATION: AtomicU32 = AtomicU32::new(1);

#[derive(Clone)]
pub struct RetainedSource {
    generation: u32, // Nonzero process-wide generation from `NEXT_SOURCE_GENERATION`.
    text: SlabStr,
}

pub trait SyntaxTextContext {
    fn source_text(&self, source: Handle<RetainedSource>) -> &str;
}

// Below 8 retained files, a linear scan over `sources` touches at most two
// cache lines and avoids allocating a hash table for single-file parses.
const GENERATION_INDEX_THRESHOLD: usize = 8;

// Fibonacci multiplicative mix (golden ratio 2^32 / phi) to spread sequential
// generation IDs across power-of-two bucket indices before masking.
#[inline]
const fn hash_generation(generation: u32) -> usize {
    let mixed = generation.wrapping_mul(0x9e37_79b9);
    (mixed ^ (mixed >> 16)) as usize
}

#[cold]
#[inline(never)]
fn missing_retained_source() -> ! {
    panic!("retained syntax source does not belong to this forest")
}

#[derive(Clone, Default)]
pub struct SyntaxTextOwner {
    sources: Vec<RetainedSource>, // Kept strictly sorted by ascending `generation` for binary/merge joins.
    /// Open-addressed power-of-2 index `(generation, one_based_source_index)` built
    /// once `sources.len() >= GENERATION_INDEX_THRESHOLD` (`0` = empty slot).
    generation_buckets: Vec<(u32, u32)>,
}

impl SyntaxTextOwner {
    fn from_sorted_sources(sources: Vec<RetainedSource>) -> Self {
        let mut owner = Self {
            sources,
            generation_buckets: Vec::new(),
        };
        if owner.sources.len() >= GENERATION_INDEX_THRESHOLD {
            owner.rebuild_generation_buckets();
        }
        owner
    }

    fn rebuild_generation_buckets(&mut self) {
        if self.sources.len() < GENERATION_INDEX_THRESHOLD {
            self.generation_buckets.clear();
            return;
        }
        let capacity = self
            .sources
            .len()
            .saturating_mul(10)
            .div_ceil(7)
            .next_power_of_two()
            .max(16);
        let mask = capacity - 1;
        let mut buckets = vec![(0u32, 0u32); capacity];
        for (index, source) in self.sources.iter().enumerate() {
            let one_based =
                u32::try_from(index + 1).expect("retained syntax source count exceeds u32");
            let mut slot = hash_generation(source.generation) & mask;
            while buckets[slot].1 != 0 {
                slot = (slot + 1) & mask;
            }
            buckets[slot] = (source.generation, one_based);
        }
        self.generation_buckets = buckets;
    }

    fn index_appended_tail(&mut self, previous_len: usize) {
        let new_len = self.sources.len();
        if new_len < GENERATION_INDEX_THRESHOLD {
            return;
        }
        // Maintain a <= 70% load factor (`new_len * 10 >= buckets * 7` avoids
        // division and floating-point arithmetic) so linear probe chains stay short.
        if self.generation_buckets.is_empty()
            || new_len.saturating_mul(10) >= self.generation_buckets.len().saturating_mul(7)
        {
            self.rebuild_generation_buckets();
            return;
        }
        let mask = self.generation_buckets.len() - 1;
        for (offset, source) in self.sources[previous_len..].iter().enumerate() {
            let one_based = u32::try_from(previous_len + offset + 1)
                .expect("retained syntax source count exceeds u32");
            let mut slot = hash_generation(source.generation) & mask;
            while self.generation_buckets[slot].1 != 0 {
                slot = (slot + 1) & mask;
            }
            self.generation_buckets[slot] = (source.generation, one_based);
        }
    }

    /// Clears retained source handles while keeping the backing `Vec` allocations
    /// for callers that recycle a `SyntaxTrees` across independent files.
    pub fn clear_retain_capacity(&mut self) {
        self.sources.clear();
        self.generation_buckets.clear();
    }

    pub fn retain(&mut self, text: SlabStr) -> Handle<RetainedSource> {
        let generation = NEXT_SOURCE_GENERATION
            .try_update(Ordering::Relaxed, Ordering::Relaxed, |current| {
                current.checked_add(1)
            })
            .expect("retained syntax source generation exhausted");
        let previous_len = self.sources.len();
        self.sources.push(RetainedSource { generation, text });
        self.index_appended_tail(previous_len);
        Handle::from_parts(1, generation)
    }

    pub fn retain_from(&mut self, other: &Self) {
        self.merge_sources(other.sources.iter(), RetainedSource::clone);
    }

    pub fn adopt(&mut self, other: Self) {
        if self.sources.is_empty() {
            self.sources = other.sources;
            self.generation_buckets = other.generation_buckets;
        } else {
            self.merge_sources(other.sources.into_iter(), std::convert::identity);
        }
    }

    // Syntax copies often retain the same file repeatedly. Leave the destination
    // in place until a new generation actually falls between existing entries.
    fn merge_sources<Source: Borrow<RetainedSource>>(
        &mut self,
        incoming: impl ExactSizeIterator<Item = Source>,
        retain: impl Fn(Source) -> RetainedSource,
    ) {
        let mut incoming = incoming.peekable();
        let Some(first) = incoming.peek() else {
            return;
        };
        let first_generation = first.borrow().generation;
        if self
            .sources
            .last()
            .is_none_or(|last| last.generation < first_generation)
        {
            let previous_len = self.sources.len();
            self.sources.extend(incoming.map(retain));
            self.index_appended_tail(previous_len);
            return;
        }

        let mut position = self
            .sources
            .partition_point(|entry| entry.generation < first_generation);
        while let Some(source) = incoming.peek() {
            let generation = source.borrow().generation;
            while position < self.sources.len() && self.sources[position].generation < generation {
                position += 1;
            }
            if position == self.sources.len() {
                let previous_len = self.sources.len();
                self.sources.extend(incoming.map(retain));
                self.index_appended_tail(previous_len);
                return;
            }
            if self.sources[position].generation != generation {
                break;
            }
            incoming.next();
            position += 1;
        }
        match incoming.len() {
            0 => return,
            1 => {
                self.sources
                    .insert(position, retain(incoming.next().unwrap()));
                self.rebuild_generation_buckets();
                return;
            }
            _ => {}
        }

        let mut existing = std::mem::take(&mut self.sources).into_iter().peekable();
        let mut merged = Vec::with_capacity(existing.len() + incoming.len());
        merged.extend(existing.by_ref().take(position));
        while let (Some(previous), Some(next)) = (existing.peek(), incoming.peek()) {
            match previous.generation.cmp(&next.borrow().generation) {
                std::cmp::Ordering::Less => merged.push(existing.next().unwrap()),
                std::cmp::Ordering::Equal => {
                    merged.push(existing.next().unwrap());
                    incoming.next();
                }
                std::cmp::Ordering::Greater => merged.push(retain(incoming.next().unwrap())),
            }
        }
        merged.extend(existing);
        merged.extend(incoming.map(retain));
        self.sources = merged;
        self.rebuild_generation_buckets();
    }
}

impl SyntaxTextContext for SyntaxTextOwner {
    #[inline]
    fn source_text(&self, source: Handle<RetainedSource>) -> &str {
        assert_eq!(
            source.arena_index(),
            1,
            "invalid retained syntax source handle"
        );
        let generation = source.generation();
        // Fast path for parsing and single-file passes, which repeatedly resolve
        // identifiers from the most recently retained source buffer.
        if let Some(last) = self.sources.last()
            && last.generation == generation
        {
            return &last.text;
        }
        if !self.generation_buckets.is_empty() {
            let mask = self.generation_buckets.len() - 1;
            let mut slot = hash_generation(generation) & mask;
            loop {
                let (stored_generation, one_based) = self.generation_buckets[slot];
                if one_based == 0 {
                    missing_retained_source();
                }
                if stored_generation == generation {
                    return &self.sources[(one_based - 1) as usize].text;
                }
                slot = (slot + 1) & mask;
            }
        }
        for entry in &self.sources {
            if entry.generation == generation {
                return &entry.text;
            }
        }
        missing_retained_source();
    }
}

impl std::fmt::Debug for SyntaxTextOwner {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("SyntaxTextOwner")
            .field("source_count", &self.sources.len())
            .finish()
    }
}
impl std::fmt::Debug for RetainedSource {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("RetainedSource")
            .field("generation", &self.generation)
            .field("bytes", &self.text.len())
            .finish()
    }
}

impl RetainedSource {
    fn read_storage<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<(u32, Self), record_storage::RecordError> {
        let original: u32 = record_storage::Record::read(input)?;
        if original == 0 {
            return Err(input.error("retained syntax source has a zero generation"));
        }
        let text: SlabStr = record_storage::Record::read(input)?;
        let generation = input.define_generation::<Self, _>(original, &text, || {
            NEXT_SOURCE_GENERATION
                .try_update(Ordering::Relaxed, Ordering::Relaxed, |current| {
                    current.checked_add(1)
                })
                .map_err(|_| "retained syntax source generation exhausted")
        })?;
        Ok((original, Self { generation, text }))
    }
}
impl record_storage::Record for RetainedSource {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        record_storage::Record::write(&self.generation, output)?;
        record_storage::Record::write(&self.text, output)
    }
    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        Self::read_storage(input).map(|(_, source)| source)
    }
}
impl record_storage::Record for SyntaxTextOwner {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        record_storage::Record::write(&self.sources, output)
    }
    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        input.remap_generations::<RetainedSource>();
        let mut sources = input.record(|input| {
            let length = input.sequence::<RetainedSource>()?;
            let mut sources = Vec::with_capacity(length);
            let mut previous = 0;
            for _ in 0..length {
                let (original, source) = RetainedSource::read_storage(input)?;
                if original <= previous {
                    return Err(
                        input.error("retained syntax sources are not in unique generation order")
                    );
                }
                previous = original;
                sources.push(source);
            }
            Ok(sources)
        })?;
        if !sources.is_sorted_by_key(|source| source.generation) {
            sources.sort_unstable_by_key(|source| source.generation);
        }
        Ok(Self::from_sorted_sources(sources))
    }
}

#[cfg(test)]
mod generation_index_tests {
    use super::*;

    #[test]
    fn open_addressed_generation_index_matches_all_sources_across_merges() {
        let mut even = SyntaxTextOwner::default();
        let mut odd = SyntaxTextOwner::default();
        let mut handles = Vec::new();
        for source_index in 0..48 {
            let label = format!("file_{source_index:02}");
            let handle = if source_index % 2 == 0 {
                even.retain(SlabStr::from(label.as_str()))
            } else {
                odd.retain(SlabStr::from(label.as_str()))
            };
            handles.push((handle, label));
        }
        assert!(!even.generation_buckets.is_empty());
        assert!(!odd.generation_buckets.is_empty());

        let mut merged = even.clone();
        merged.retain_from(&odd);
        for (handle, label) in &handles {
            assert_eq!(merged.source_text(*handle), label.as_str());
        }

        even.adopt(odd);
        for (handle, label) in &handles {
            assert_eq!(even.source_text(*handle), label.as_str());
        }
    }

    #[test]
    #[should_panic(expected = "does not belong to this forest")]
    fn indexed_owner_rejects_foreign_handle() {
        let mut owner = SyntaxTextOwner::default();
        for source_index in 0..16 {
            owner.retain(SlabStr::from(format!("source_{source_index}")));
        }
        let mut foreign = SyntaxTextOwner::default();
        let missing = foreign.retain(SlabStr::from("foreign"));
        let _ = owner.source_text(missing);
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod storage_tests;
