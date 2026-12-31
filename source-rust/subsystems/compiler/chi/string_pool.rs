//! Flat UTF-8 string pool with open-addressed linear-probing deduplication.
//!
//! Stores all string payloads contiguously in `bytes` with `count + 1` byte
//! boundaries in `offsets`. `ChiStrId::EMPTY` (`0`) always resolves to `""`;
//! interned non-empty strings receive 1-based handles `1..=count`.

use crate::ids::ChiStrId;

/// Error returned when a [`StringPool`] exceeds `u32` byte or entry capacity.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StringPoolOverflow;

/// Borrowed read-only view over a [`StringPool`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StringPoolView<'a> {
    pub bytes: &'a [u8],
    pub offsets: &'a [u32],
}

impl<'a> StringPoolView<'a> {
    pub const EMPTY: Self = Self {
        bytes: &[],
        offsets: &[0],
    };

    /// Number of stored non-empty entries (`ChiStrId(1..=len)`).
    #[inline]
    pub fn len(self) -> usize {
        self.offsets.len().saturating_sub(1)
    }

    #[inline]
    pub fn is_empty(self) -> bool {
        self.len() == 0
    }

    /// Look up `id`, returning `None` if out-of-bounds or malformed.
    #[inline]
    pub fn get(self, id: ChiStrId) -> Option<&'a str> {
        if id.is_empty() {
            return Some("");
        }
        let slot = (id.raw() - 1) as usize;
        let next_slot = slot.checked_add(1)?;
        let start = *self.offsets.get(slot)? as usize;
        let end = *self.offsets.get(next_slot)? as usize;
        if start > end || end > self.bytes.len() {
            return None;
        }
        std::str::from_utf8(&self.bytes[start..end]).ok()
    }

    /// Validate that every offset is monotonic, in bounds, and valid UTF-8.
    pub fn validate(self) -> bool {
        if self.offsets.is_empty() || self.offsets[0] != 0 {
            return false;
        }
        let mut previous = 0usize;
        for &offset_raw in &self.offsets[1..] {
            let offset = offset_raw as usize;
            if offset < previous || offset > self.bytes.len() {
                return false;
            }
            if std::str::from_utf8(&self.bytes[previous..offset]).is_err() {
                return false;
            }
            previous = offset;
        }
        previous == self.bytes.len()
    }

    /// Copy the borrowed pool into an owned [`StringPool`].
    pub fn to_owned_pool(self) -> StringPool {
        let mut pool = StringPool {
            bytes: self.bytes.to_vec(),
            offsets: if self.offsets.is_empty() {
                vec![0]
            } else {
                self.offsets.to_vec()
            },
            probe_slots: Vec::new(),
        };
        pool.rebuild_index();
        pool
    }
}

/// Owned flat UTF-8 string pool with open-addressed linear-probing interning.
#[derive(Debug, Clone)]
pub struct StringPool {
    bytes: Vec<u8>,
    offsets: Vec<u32>,
    /// Open-addressed hash table storing 1-based `ChiStrId` (`0` = empty slot).
    probe_slots: Vec<u32>,
}

impl Default for StringPool {
    fn default() -> Self {
        Self::new()
    }
}

impl PartialEq for StringPool {
    fn eq(&self, other: &Self) -> bool {
        self.bytes == other.bytes && self.offsets == other.offsets
    }
}

impl Eq for StringPool {}

impl StringPool {
    pub fn new() -> Self {
        Self {
            bytes: Vec::new(),
            offsets: vec![0],
            probe_slots: Vec::new(),
        }
    }

    /// Clear contents while retaining allocated capacity for wave reuse.
    pub fn clear(&mut self) {
        self.bytes.clear();
        self.offsets.clear();
        self.offsets.push(0);
        self.probe_slots.clear();
    }

    #[inline]
    pub fn view(&self) -> StringPoolView<'_> {
        StringPoolView {
            bytes: &self.bytes,
            offsets: &self.offsets,
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.offsets.len().saturating_sub(1)
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    #[inline]
    pub fn get(&self, id: ChiStrId) -> Option<&str> {
        self.view().get(id)
    }

    /// Append a raw string entry verbatim (preserving exact wire order even if
    /// duplicate or empty strings were present in an untrusted wire stream).
    pub fn push_raw(&mut self, text: &str) -> Result<ChiStrId, StringPoolOverflow> {
        let next_end = self
            .bytes
            .len()
            .checked_add(text.len())
            .and_then(|end| u32::try_from(end).ok())
            .ok_or(StringPoolOverflow)?;
        let next_id_raw = u32::try_from(self.len() + 1).map_err(|_| StringPoolOverflow)?;
        self.bytes.extend_from_slice(text.as_bytes());
        self.offsets.push(next_end);
        let id = ChiStrId(next_id_raw);
        if !self.probe_slots.is_empty() {
            self.ensure_probe_capacity();
            self.insert_probe_slot(text.as_bytes(), id);
        }
        Ok(id)
    }

    /// Intern `text`, returning `ChiStrId::EMPTY` for `""` or an existing/new
    /// 1-based `ChiStrId` for non-empty strings.
    pub fn intern(&mut self, text: &str) -> ChiStrId {
        if text.is_empty() {
            return ChiStrId::EMPTY;
        }
        if self.probe_slots.is_empty() && !self.is_empty() {
            self.rebuild_index();
        }
        self.ensure_probe_capacity();
        let needle = text.as_bytes();
        let mask = self.probe_slots.len() - 1;
        let mut slot = (fnv1a_hash(needle) as usize) & mask;
        loop {
            let entry = self.probe_slots[slot];
            if entry == 0 {
                break;
            }
            if self.entry_bytes(entry) == needle {
                return ChiStrId(entry);
            }
            slot = (slot + 1) & mask;
        }
        let next_end = u32::try_from(self.bytes.len() + needle.len())
            .expect("Chi string pool exceeded u32 byte capacity");
        let next_id =
            u32::try_from(self.len() + 1).expect("Chi string pool exceeded u32 entry capacity");
        self.bytes.extend_from_slice(needle);
        self.offsets.push(next_end);
        self.probe_slots[slot] = next_id;
        ChiStrId(next_id)
    }

    fn entry_bytes(&self, one_based_id: u32) -> &[u8] {
        let index = (one_based_id - 1) as usize;
        let start = self.offsets[index] as usize;
        let end = self.offsets[index + 1] as usize;
        &self.bytes[start..end]
    }

    fn ensure_probe_capacity(&mut self) {
        let count = self.len();
        if self.probe_slots.is_empty() || (count + 1) * 4 >= self.probe_slots.len() * 3 {
            let needed = (count + 1).saturating_mul(2).max(16).next_power_of_two();
            self.probe_slots.clear();
            self.probe_slots.resize(needed, 0);
            for entry_index in 0..count {
                let id = ChiStrId((entry_index + 1) as u32);
                let start = self.offsets[entry_index] as usize;
                let end = self.offsets[entry_index + 1] as usize;
                let hash = fnv1a_hash(&self.bytes[start..end]);
                let mask = self.probe_slots.len() - 1;
                let mut slot = (hash as usize) & mask;
                while self.probe_slots[slot] != 0 {
                    slot = (slot + 1) & mask;
                }
                self.probe_slots[slot] = id.raw();
            }
        }
    }

    fn insert_probe_slot(&mut self, bytes: &[u8], id: ChiStrId) {
        let mask = self.probe_slots.len() - 1;
        let mut slot = (fnv1a_hash(bytes) as usize) & mask;
        while self.probe_slots[slot] != 0 {
            if self.entry_bytes(self.probe_slots[slot]) == bytes {
                return;
            }
            slot = (slot + 1) & mask;
        }
        self.probe_slots[slot] = id.raw();
    }

    fn rebuild_index(&mut self) {
        self.probe_slots.clear();
        if !self.is_empty() {
            self.ensure_probe_capacity();
        }
    }
}

#[inline]
fn fnv1a_hash(bytes: &[u8]) -> u64 {
    let mut state: u64 = 0xcbf2_9ce4_8422_2325;
    for &byte in bytes {
        state ^= u64::from(byte);
        state = state.wrapping_mul(0x0000_0100_0000_01b3);
    }
    state
}
