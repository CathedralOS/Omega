// Thread-safe mutex-wrapped `OwnedInterner` and lock-free-read, forkable
// `OwnedTextInterner` for the `paged` module.

use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock};

#[derive(record_storage::Record)]
pub struct OwnedInterner<T> {
    table: Mutex<T>,
}

impl<T: Default> Default for OwnedInterner<T> {
    fn default() -> Self {
        Self {
            table: Mutex::new(T::default()),
        }
    }
}

impl<T: Clone> Clone for OwnedInterner<T> {
    fn clone(&self) -> Self {
        Self {
            table: Mutex::new(
                self.table
                    .lock()
                    .unwrap_or_else(|error| error.into_inner())
                    .clone(),
            ),
        }
    }
}

impl<T: PartialEq> PartialEq for OwnedInterner<T> {
    fn eq(&self, other: &Self) -> bool {
        if std::ptr::eq(self, other) {
            return true;
        }
        // Concurrent comparisons in opposite directions acquire both tables
        // in the same order. Neither table can change during the comparison.
        let (first, second) = if std::ptr::from_ref(self).addr() < std::ptr::from_ref(other).addr()
        {
            (self, other)
        } else {
            (other, self)
        };
        first.with(|left| second.with(|right| left == right))
    }
}

impl<T: Eq> Eq for OwnedInterner<T> {}

impl<T> std::fmt::Debug for OwnedInterner<T> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str("OwnedInterner")
    }
}

impl<T> OwnedInterner<T> {
    pub fn with<R>(&self, run: impl FnOnce(&T) -> R) -> R {
        let table = self.table.lock().unwrap_or_else(|error| error.into_inner());
        run(&table)
    }

    pub fn with_mut<R>(&self, run: impl FnOnce(&mut T) -> R) -> R {
        let mut table = self.table.lock().unwrap_or_else(|error| error.into_inner());
        run(&mut table)
    }
}

pub struct OwnedTextInterner {
    pub(super) prefixes: Vec<TextPrefix>, // Frozen ancestor prefixes shared across forks; disjoint ascending `[start, end)`.
    prefix_len: usize, // Total slots owned by `prefixes`; local slots start at `prefix_len`.
    pub(super) local: Arc<TextInternerStorage>, // Private append-only storage for texts minted after the last clone.
}

#[derive(Clone)]
pub(super) struct TextPrefix {
    start: usize, // Inclusive logical slot offset in the owning `OwnedTextInterner`.
    end: usize, // Exclusive logical slot offset; caps visibility into `storage` even if the parent keeps appending.
    pub(super) storage: Arc<TextInternerStorage>,
}

pub(super) struct TextInternerStorage {
    texts: [OnceLock<Box<[OnceLock<Box<str>>]>>; TEXT_PAGES], // Geometric pages of size `FIRST_TEXT_PAGE << page`.
    pub(super) indexes: [OnceLock<TextIndex>; INDEX_GENERATIONS], // Doubling open-addressed tables; old generations stay valid for concurrent readers.
    generation: AtomicUsize, // Active index in `indexes`, published with Release after the table is populated.
    minted_count: AtomicUsize, // Published slot count readable without taking `minted`.
    minted: Mutex<usize>,    // Serializes minting new slots and growing `indexes`.
}

pub(super) const FIRST_TEXT_PAGE: usize = 256;
const TEXT_PAGES: usize = 25;
pub(super) const FIRST_INDEX_WORDS: usize = 1024;
const INDEX_GENERATIONS: usize = 24;

pub(super) struct TextIndex {
    // Open-addressed table; `0` = empty, nonzero = `(tag << 32) | (text_slot + 1)`.
    pub(super) words: Box<[AtomicU64]>,
}

enum Probe {
    Found(usize),
    Vacant(usize),
}

impl Default for OwnedTextInterner {
    fn default() -> Self {
        Self {
            prefixes: Vec::new(),
            prefix_len: 0,
            local: Arc::new(TextInternerStorage::default()),
        }
    }
}

impl Default for TextInternerStorage {
    fn default() -> Self {
        Self {
            texts: [const { OnceLock::new() }; TEXT_PAGES],
            indexes: [const { OnceLock::new() }; INDEX_GENERATIONS],
            generation: AtomicUsize::new(0),
            minted_count: AtomicUsize::new(0),
            minted: Mutex::new(0),
        }
    }
}

impl OwnedTextInterner {
    // A fork captures each prefix's visible length. The producer may append to
    // its storage later, but those slots never enter the fork's numbering.
    // New texts use a private storage, not a copy of the retained prefix.
    pub fn intern(&self, text: &str) -> usize {
        let tag = text_tag(text);
        if let Some(slot) = self.prefix_slot_with_tag(text, tag) {
            return slot;
        }
        self.prefix_len
            + self
                .local
                .intern_with_tag(text, tag, u32::MAX as usize - self.prefix_len)
    }

    pub fn text(&self, slot: usize) -> Option<&str> {
        if slot >= u32::MAX as usize {
            return None;
        }
        if slot >= self.prefix_len {
            let local_slot = slot - self.prefix_len;
            if local_slot >= self.local.len() {
                return None;
            }
            return self.local.text(local_slot);
        }
        let position = first_prefix_for_slot(&self.prefixes, slot);
        let prefix = self.prefixes.get(position)?;
        prefix.storage.text(slot - prefix.start)
    }

    fn prefix_slot_with_tag(&self, text: &str, tag: u32) -> Option<usize> {
        self.prefixes.iter().find_map(|prefix| {
            let slot = prefix.storage.slot_with_tag(text, tag)?;
            (slot < prefix.end - prefix.start).then_some(prefix.start + slot)
        })
    }

    pub fn slot(&self, text: &str) -> Option<usize> {
        if self.is_empty() {
            return None;
        }
        let tag = text_tag(text);
        self.prefix_slot_with_tag(text, tag).or_else(|| {
            self.local
                .slot_with_tag(text, tag)
                .map(|slot| self.prefix_len + slot)
        })
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.prefix_len + self.local.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    #[cfg(test)]
    pub(super) fn texts_in_order(&self) -> Vec<&str> {
        let length = self.len();
        (0..length)
            .map(|slot| self.text(slot).expect("a minted slot publishes its text"))
            .collect()
    }
}

#[inline]
fn first_prefix_for_slot(prefixes: &[TextPrefix], slot: usize) -> usize {
    let Some(first) = prefixes.first() else {
        return 0;
    };
    if first.end > slot {
        return 0;
    }
    let last_index = prefixes.len() - 1;
    if last_index == 0 {
        return 1;
    }
    if prefixes[last_index].end <= slot {
        return prefixes.len();
    }
    if last_index == 1 || prefixes[last_index - 1].end <= slot {
        return last_index;
    }
    1 + prefixes[1..last_index].partition_point(|prefix| prefix.end <= slot)
}

impl TextInternerStorage {
    #[cfg(test)]
    pub(super) fn intern(&self, text: &str, capacity: usize) -> usize {
        self.intern_with_tag(text, text_tag(text), capacity)
    }

    // Fast-path lock-free probe on the current index before serializing on
    // `minted`. When growth is needed, we populate `indexes[generation + 1]`
    // completely before advancing `generation` with Release ordering so
    // concurrent readers never observe a half-built table.
    pub(super) fn intern_with_tag(&self, text: &str, tag: u32, capacity: usize) -> usize {
        if let Probe::Found(text_slot) = self.current_index().probe(tag, text, self)
            && text_slot < self.minted_count.load(Ordering::Acquire)
        {
            return text_slot;
        }
        let mut minted = self
            .minted
            .lock()
            .unwrap_or_else(|error| error.into_inner());
        let generation = self.generation.load(Ordering::Acquire);
        let text_index = self.index(generation);
        let vacant_index_slot = match text_index.probe(tag, text, self) {
            Probe::Found(text_slot) => return text_slot,
            Probe::Vacant(index_slot) => index_slot,
        };
        let text_slot = *minted;
        assert!(text_slot < capacity, "text interner slot space exhausted");
        *minted += 1;
        let (text_page_index, text_page_offset) = text_position(text_slot);
        let published = self.texts[text_page_index].get_or_init(|| {
            (0..FIRST_TEXT_PAGE << text_page_index)
                .map(|_| OnceLock::new())
                .collect()
        })[text_page_offset]
            .set(text.into());
        debug_assert!(published.is_ok(), "a text slot is minted once");
        let encoded_index_entry = encode_index_entry(tag, text_slot);
        if *minted * 2 > text_index.words.len() {
            let grown_index = TextIndex::with_words(text_index.words.len() * 2);
            for entry in text_index.words.iter() {
                let existing_index_entry = entry.load(Ordering::Relaxed);
                if existing_index_entry != 0 {
                    grown_index.insert(existing_index_entry);
                }
            }
            grown_index.insert(encoded_index_entry);
            assert!(
                self.indexes[generation + 1].set(grown_index).is_ok(),
                "only minting grows the index"
            );
            self.generation.store(generation + 1, Ordering::Release);
        } else {
            text_index.words[vacant_index_slot].store(encoded_index_entry, Ordering::Release);
        }
        self.minted_count.store(*minted, Ordering::Release);
        text_slot
    }

    pub fn text(&self, slot: usize) -> Option<&str> {
        let (page, offset) = text_position(slot);
        self.texts
            .get(page)?
            .get()?
            .get(offset)?
            .get()
            .map(AsRef::as_ref)
    }

    #[cfg(test)]
    pub fn slot(&self, text: &str) -> Option<usize> {
        self.slot_with_tag(text, text_tag(text))
    }

    // Retry if `generation` advanced during the probe so a concurrent resize
    // moving a newly minted entry to the next table cannot cause a false miss.
    pub(super) fn slot_with_tag(&self, text: &str, tag: u32) -> Option<usize> {
        if self.len() == 0 {
            return None;
        }
        loop {
            let generation = self.generation.load(Ordering::Acquire);
            if let Some(index) = self.indexes[generation].get()
                && let Probe::Found(slot) = index.probe(tag, text, self)
            {
                return (slot < self.minted_count.load(Ordering::Acquire)).then_some(slot);
            }
            if self.generation.load(Ordering::Acquire) == generation {
                return None;
            }
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.minted_count.load(Ordering::Acquire)
    }

    pub(super) fn current_index(&self) -> &TextIndex {
        self.index(self.generation.load(Ordering::Acquire))
    }

    fn index(&self, generation: usize) -> &TextIndex {
        if generation == 0 {
            self.indexes[0].get_or_init(|| TextIndex::with_words(FIRST_INDEX_WORDS))
        } else {
            self.indexes[generation]
                .get()
                .expect("the current index generation is published before it is named")
        }
    }
}

impl TextIndex {
    fn with_words(count: usize) -> Self {
        Self {
            words: (0..count).map(|_| AtomicU64::new(0)).collect(),
        }
    }

    fn probe(&self, tag: u32, text: &str, interner: &TextInternerStorage) -> Probe {
        let index_mask = self.words.len() - 1;
        let mut index_slot = index_start(tag, index_mask);
        loop {
            let encoded_entry = self.words[index_slot].load(Ordering::Acquire);
            if encoded_entry == 0 {
                return Probe::Vacant(index_slot);
            }
            if (encoded_entry >> 32) as u32 == tag {
                let text_slot = (encoded_entry as u32 - 1) as usize;
                if interner.text(text_slot) == Some(text) {
                    return Probe::Found(text_slot);
                }
            }
            index_slot = (index_slot + 1) & index_mask;
        }
    }

    fn probe_relaxed(&self, tag: u32, text: &str, interner: &TextInternerStorage) -> Probe {
        let index_mask = self.words.len() - 1;
        let mut index_slot = index_start(tag, index_mask);
        loop {
            let encoded_entry = self.words[index_slot].load(Ordering::Relaxed);
            if encoded_entry == 0 {
                return Probe::Vacant(index_slot);
            }
            if (encoded_entry >> 32) as u32 == tag {
                let text_slot = (encoded_entry as u32 - 1) as usize;
                if interner.text(text_slot) == Some(text) {
                    return Probe::Found(text_slot);
                }
            }
            index_slot = (index_slot + 1) & index_mask;
        }
    }

    fn insert(&self, encoded_entry: u64) {
        let index_mask = self.words.len() - 1;
        let mut index_slot = index_start((encoded_entry >> 32) as u32, index_mask);
        while self.words[index_slot].load(Ordering::Relaxed) != 0 {
            index_slot = (index_slot + 1) & index_mask;
        }
        self.words[index_slot].store(encoded_entry, Ordering::Relaxed);
    }
}

// Pack `(tag, text_slot + 1)` into one u64 so `0` unambiguously marks an empty bucket.
fn encode_index_entry(tag: u32, text_slot: usize) -> u64 {
    (u64::from(tag) << 32) | (text_slot as u64 + 1)
}

fn index_start(tag: u32, index_mask: usize) -> usize {
    (u64::from(tag).wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 32) as usize & index_mask
}

// Map a 0-based slot to `(page, offset)` across geometric pages of size
// `FIRST_TEXT_PAGE << page` (256, 512, 1024, ...) in O(1) via `ilog2`.
fn text_position(slot: usize) -> (usize, usize) {
    let biased = slot + FIRST_TEXT_PAGE;
    let page = (biased.ilog2() - FIRST_TEXT_PAGE.ilog2()) as usize;
    (page, biased - (FIRST_TEXT_PAGE << page))
}

fn text_tag(text: &str) -> u32 {
    const SEED: u64 = 0x51_7c_c1_b7_27_22_0a_95;
    let bytes = text.as_bytes();
    let mut hash = bytes.len() as u64;
    let (words, remainder) = bytes.as_chunks::<8>();
    for word in words {
        hash = (hash.rotate_left(5) ^ u64::from_le_bytes(*word)).wrapping_mul(SEED);
    }
    let mut tail = [0u8; 8];
    tail[..remainder.len()].copy_from_slice(remainder);
    hash = (hash.rotate_left(5) ^ u64::from_le_bytes(tail)).wrapping_mul(SEED);
    ((hash >> 32) ^ hash) as u32
}

impl Clone for OwnedTextInterner {
    fn clone(&self) -> Self {
        let local_len = self.local.len();
        let mut prefixes = Vec::with_capacity(self.prefixes.len() + usize::from(local_len != 0));
        prefixes.extend(self.prefixes.iter().cloned());
        let prefix_len = self.prefix_len + local_len;
        if local_len != 0 {
            prefixes.push(TextPrefix {
                start: self.prefix_len,
                end: prefix_len,
                storage: Arc::clone(&self.local),
            });
        }
        Self {
            prefixes,
            prefix_len,
            local: Arc::new(TextInternerStorage::default()),
        }
    }
}

impl PartialEq for OwnedTextInterner {
    fn eq(&self, other: &Self) -> bool {
        if std::ptr::eq(self, other) {
            return true;
        }
        let length = self.len();
        if length != other.len() {
            return false;
        }
        let mut start = 0usize;
        for (left, right) in self.prefixes.iter().zip(&other.prefixes) {
            if left.start == start
                && right.start == start
                && left.end == right.end
                && Arc::ptr_eq(&left.storage, &right.storage)
            {
                start = left.end;
            } else {
                break;
            }
        }
        if start == self.prefix_len
            && let Some(right) = other.prefixes.get(self.prefixes.len())
            && right.start == start
            && Arc::ptr_eq(&self.local, &right.storage)
        {
            start = right.end.min(length);
        } else if start == other.prefix_len
            && let Some(left) = self.prefixes.get(other.prefixes.len())
            && left.start == start
            && Arc::ptr_eq(&other.local, &left.storage)
        {
            start = left.end.min(length);
        }
        (start..length).all(|slot| self.text(slot) == other.text(slot))
    }
}

impl Eq for OwnedTextInterner {}

impl std::fmt::Debug for OwnedTextInterner {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str("OwnedTextInterner")
    }
}

fn write_text_entry(
    output: &mut record_storage::RecordWriter,
    text: &str,
) -> Result<(), record_storage::RecordError> {
    output.sequence(text.len())?;
    output.extend(text.as_bytes())
}

fn write_storage_prefix(
    storage: &TextInternerStorage,
    mut remaining: usize,
    output: &mut record_storage::RecordWriter,
) -> Result<(), record_storage::RecordError> {
    let mut page_index = 0usize;
    while remaining != 0 {
        let page = storage.texts[page_index]
            .get()
            .expect("a minted slot publishes its text");
        let take = remaining.min(page.len());
        for cell in &page[..take] {
            let text = cell.get().expect("a minted slot publishes its text");
            write_text_entry(output, text)?;
        }
        remaining -= take;
        page_index += 1;
    }
    Ok(())
}

impl OwnedTextInterner {
    // Each minted slot's place when the texts are sorted. Slots minted by
    // parallel passes race for their numbers; these places depend only on
    // the texts.
    pub fn sorted_numbering(&self) -> Vec<u32> {
        let length = self.len();
        if length <= 1 {
            return (0..length as u32).collect();
        }
        let mut entries: Vec<(&str, u32)> = Vec::with_capacity(length);
        let mut already_sorted = true;
        let mut previous: Option<&str> = None;
        for slot in 0..length {
            let text = self.text(slot).expect("a minted slot publishes its text");
            if let Some(prev) = previous
                && prev > text
            {
                already_sorted = false;
            }
            previous = Some(text);
            entries.push((text, slot as u32));
        }
        if already_sorted {
            return (0..length as u32).collect();
        }
        entries.sort_unstable_by_key(|(text, _)| *text);
        let mut numbers = vec![0u32; length];
        for (place, (_, slot)) in entries.into_iter().enumerate() {
            numbers[slot as usize] = place as u32;
        }
        numbers
    }

    // Writes the texts as the ordinary record does, each at `numbers[slot]`.
    // A reader rebuilds the interner in that order, so reading back gives
    // every text the number written for it. `numbers` must be a numbering
    // of exactly these slots, such as `sorted_numbering`.
    pub fn write_renumbered(
        &self,
        output: &mut record_storage::RecordWriter,
        numbers: &[u32],
    ) -> Result<(), record_storage::RecordError> {
        let length = self.len();
        if numbers.len() != length {
            return Err(output.error("a renumbering of another set of texts"));
        }
        if numbers
            .iter()
            .enumerate()
            .all(|(slot, &target)| target as usize == slot)
        {
            return record_storage::Record::write(self, output);
        }
        let mut placed: Vec<Option<&str>> = vec![None; length];
        for (slot, &target) in numbers.iter().enumerate() {
            let text = self.text(slot).expect("a minted slot publishes its text");
            let Some(place) = placed.get_mut(target as usize) else {
                return Err(output.error("a renumbering past its texts"));
            };
            if place.replace(text).is_some() {
                return Err(output.error("a renumbering gives two texts one number"));
            }
        }
        output.record(|output| {
            output.sequence(length)?;
            for text in &placed {
                write_text_entry(output, text.unwrap_or_default())?;
            }
            Ok(())
        })
    }
}

impl record_storage::Record for OwnedTextInterner {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        let local_len = self.local.len();
        let length = self.prefix_len + local_len;
        output.record(|output| {
            output.sequence(length)?;
            for prefix in &self.prefixes {
                write_storage_prefix(&prefix.storage, prefix.end - prefix.start, output)?;
            }
            write_storage_prefix(&self.local, local_len, output)
        })
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        input.record(|input| {
            let count = input.sequence::<()>()?;
            if count > u32::MAX as usize {
                return Err(input.error("text interner slot space exhausted"));
            }
            // Decode directly from the input bytes. Charge the retained core,
            // geometric text pages and one pre-sized open-addressing index before
            // allocating them; each spelling is charged by its byte sequence.
            let mut allocation =
                record_storage::shared_allocation_bytes(std::alloc::Layout::new::<
                    TextInternerStorage,
                >())
                .ok_or_else(|| input.error("text storage allocation overflow"))?;
            let mut target_index_words = 0usize;
            if count != 0 {
                let (last_page, _) = text_position(count - 1);
                for page in 0..=last_page {
                    allocation = allocation
                        .checked_add(
                            (FIRST_TEXT_PAGE << page)
                                .checked_mul(std::mem::size_of::<OnceLock<Box<str>>>())
                                .ok_or_else(|| input.error("text page allocation overflow"))?,
                        )
                        .ok_or_else(|| input.error("text storage allocation overflow"))?;
                }
                let mut words = FIRST_INDEX_WORDS;
                while count > words / 2 {
                    words = words
                        .checked_mul(2)
                        .ok_or_else(|| input.error("text index allocation overflow"))?;
                }
                target_index_words = words;
                allocation = allocation
                    .checked_add(
                        words
                            .checked_mul(std::mem::size_of::<AtomicU64>())
                            .ok_or_else(|| input.error("text index allocation overflow"))?,
                    )
                    .ok_or_else(|| input.error("text storage allocation overflow"))?;
            }
            input.allocate(allocation)?;
            let mut interner = Self::default();
            if count == 0 {
                return Ok(interner);
            }
            let storage = Arc::get_mut(&mut interner.local)
                .expect("freshly decoded text interner storage is uniquely owned");
            let index =
                storage.indexes[0].get_or_init(|| TextIndex::with_words(target_index_words));
            let mut page_index = 0usize;
            let mut page_offset = 0usize;
            let mut page_capacity = FIRST_TEXT_PAGE;
            for slot in 0..count {
                let length = input.sequence::<u8>()?;
                let text = std::str::from_utf8(input.take(length)?)
                    .map_err(|_| input.error("invalid UTF-8"))?;
                let tag = text_tag(text);
                let vacant_index_slot = match index.probe_relaxed(tag, text, storage) {
                    Probe::Found(_) => return Err(input.error("duplicate interned text")),
                    Probe::Vacant(index_slot) => index_slot,
                };
                let page = if page_offset == 0 {
                    storage.texts[page_index]
                        .get_or_init(|| (0..page_capacity).map(|_| OnceLock::new()).collect())
                } else {
                    storage.texts[page_index]
                        .get()
                        .expect("current decode page was initialized at offset 0")
                };
                let published = page[page_offset].set(text.into());
                debug_assert!(published.is_ok(), "a text slot is minted once");
                index.words[vacant_index_slot]
                    .store(encode_index_entry(tag, slot), Ordering::Relaxed);
                page_offset += 1;
                if page_offset == page_capacity {
                    page_index += 1;
                    page_offset = 0;
                    page_capacity <<= 1;
                }
            }
            *storage.minted_count.get_mut() = count;
            *storage
                .minted
                .get_mut()
                .unwrap_or_else(|error| error.into_inner()) = count;
            Ok(interner)
        })
    }
}
