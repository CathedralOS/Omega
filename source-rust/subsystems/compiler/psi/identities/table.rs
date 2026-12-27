// Interned string table (`TerminalIdentityTable`) with open-addressed FNV-1a lookup and invocation-local scope isolation.

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct TerminalIdentityIndex(pub u32);

impl Default for TerminalIdentityIndex {
    fn default() -> Self {
        Self::ABSENT
    }
}

impl TerminalIdentityIndex {
    pub const ABSENT: Self = Self(0);

    pub const fn is_absent(self) -> bool {
        self.0 == Self::ABSENT.0
    }
}

const EMPTY_BUCKET: u32 = u32::MAX;

const fn hash_identity_text(text: &str) -> u64 {
    let bytes = text.as_bytes();
    let mut hash: u64 = 0xcbf29ce484222325;
    let mut index = 0;
    while index < bytes.len() {
        hash ^= bytes[index] as u64;
        hash = hash.wrapping_mul(0x100000001b3);
        index += 1;
    }
    hash
}

fn bucket_capacity_for(len: usize) -> usize {
    (len * 2).next_power_of_two().max(16)
}

use std::sync::{Arc, LazyLock};

#[derive(Debug, Clone)]
struct TerminalIdentityTableData {
    entries: Vec<Box<str>>, // Slot 0 is always `""` (`TerminalIdentityIndex::ABSENT`); all other entries are unique.
    invocation: Option<InvocationCodeScope>, // Present only for in-memory invocation tables; refused on wire serialization.
    invocation_local: Vec<TerminalIdentityIndex>, // Strictly increasing indices of entries bound to `invocation`.
    // Open-addressed FNV-1a index over `entries`; `EMPTY_BUCKET` marks an empty slot.
    // Rebuilt when load exceeds 70% (`buckets.len() * 7 < next_len * 10`, avoiding division).
    buckets: Vec<u32>,
}

impl TerminalIdentityTableData {
    fn empty() -> Self {
        Self {
            entries: vec![Box::from("")],
            invocation: None,
            invocation_local: Vec::new(),
            buckets: Vec::new(),
        }
    }

    fn probe_slot(&self, text: &str, hash: u64) -> Result<u32, usize> {
        let mask = self.buckets.len() - 1;
        let mut slot = (hash as usize) & mask;
        loop {
            let position = self.buckets[slot];
            if position == EMPTY_BUCKET {
                return Err(slot);
            }
            if self.entries[position as usize].as_ref() == text {
                return Ok(position);
            }
            slot = (slot + 1) & mask;
        }
    }

    fn probe_bucket(&self, text: &str) -> Option<u32> {
        if self.buckets.is_empty() {
            return None;
        }
        self.probe_slot(text, hash_identity_text(text)).ok()
    }

    fn insert_bucket_overwrite(
        buckets: &mut [u32],
        entries: &[Box<str>],
        text: &str,
        position: u32,
    ) {
        let mask = buckets.len() - 1;
        let mut slot = (hash_identity_text(text) as usize) & mask;
        loop {
            let current = buckets[slot];
            if current == EMPTY_BUCKET || entries[current as usize].as_ref() == text {
                buckets[slot] = position;
                return;
            }
            slot = (slot + 1) & mask;
        }
    }

    fn insert_bucket_unique(
        buckets: &mut [u32],
        entries: &[Box<str>],
        text: &str,
        position: u32,
    ) -> bool {
        let mask = buckets.len() - 1;
        let mut slot = (hash_identity_text(text) as usize) & mask;
        loop {
            let current = buckets[slot];
            if current == EMPTY_BUCKET {
                buckets[slot] = position;
                return true;
            }
            if entries[current as usize].as_ref() == text {
                return false;
            }
            slot = (slot + 1) & mask;
        }
    }

    fn ensure_bucket_capacity(&mut self, next_len: usize) {
        if self.buckets.len() * 7 >= next_len * 10 {
            return;
        }
        let mut buckets = vec![EMPTY_BUCKET; bucket_capacity_for(next_len)];
        for (index, entry) in self.entries.iter().enumerate() {
            Self::insert_bucket_overwrite(&mut buckets, &self.entries, entry, index as u32);
        }
        self.buckets = buckets;
    }
}

static EMPTY_IDENTITY_TABLE: LazyLock<Arc<TerminalIdentityTableData>> =
    LazyLock::new(|| Arc::new(TerminalIdentityTableData::empty()));

#[derive(Debug, Clone)]
pub struct TerminalIdentityTable(Arc<TerminalIdentityTableData>);

// Intentionally ignores `buckets`, which is a derived lookup index over `entries`.
// Short-circuits in O(1) when two tables share the same backing `Arc`.
impl PartialEq for TerminalIdentityTable {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
            || (self.0.entries == other.0.entries
                && self.0.invocation == other.0.invocation
                && self.0.invocation_local == other.0.invocation_local)
    }
}

impl Eq for TerminalIdentityTable {}

#[derive(Debug, Clone)]
pub struct InvocationCodeScope(Arc<()>);

impl PartialEq for InvocationCodeScope {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}
impl Eq for InvocationCodeScope {}

impl Default for TerminalIdentityTable {
    fn default() -> Self {
        Self(Arc::clone(&EMPTY_IDENTITY_TABLE))
    }
}

impl TerminalIdentityTable {
    pub fn same_invocation_declaration(
        &self,
        identity: TerminalIdentityIndex,
        other: &Self,
        other_identity: TerminalIdentityIndex,
    ) -> bool {
        self.is_invocation_local(identity)
            && other.is_invocation_local(other_identity)
            && self.text(identity) == other.text(other_identity)
            && self
                .0
                .invocation
                .as_ref()
                .zip(other.0.invocation.as_ref())
                .is_some_and(|(left, right)| left == right)
    }

    pub fn is_invocation_local(&self, identity: TerminalIdentityIndex) -> bool {
        let Some(&first) = self.0.invocation_local.first() else {
            return false;
        };
        if identity < first {
            return false;
        }
        if identity == first {
            return true;
        }
        let last_index = self.0.invocation_local.len() - 1;
        let last = self.0.invocation_local[last_index];
        if identity > last {
            return false;
        }
        if identity == last {
            return true;
        }
        if last_index <= 1 {
            return false;
        }
        // `invocation_local` is strictly sorted by insertion order; use endpoint
        // bounds and a linear scan up to 16 entries before falling back to binary search.
        if self.0.invocation_local.len() <= 16 {
            self.0.invocation_local[1..last_index].contains(&identity)
        } else {
            self.0.invocation_local[1..last_index]
                .binary_search(&identity)
                .is_ok()
        }
    }

    pub fn invocation_scope(&self) -> Option<&InvocationCodeScope> {
        self.0.invocation.as_ref()
    }

    pub fn invocation_local_entries(&self) -> &[TerminalIdentityIndex] {
        &self.0.invocation_local
    }

    pub fn entries(&self) -> &[Box<str>] {
        &self.0.entries
    }

    pub fn index_of(&self, text: &str) -> Option<TerminalIdentityIndex> {
        if self.0.buckets.is_empty() {
            return self
                .0
                .entries
                .iter()
                .rposition(|entry| entry.as_ref() == text)
                .map(|position| TerminalIdentityIndex(position as u32));
        }
        self.0.probe_bucket(text).map(TerminalIdentityIndex)
    }

    pub fn text(&self, index: TerminalIdentityIndex) -> Option<&str> {
        self.0.entries.get(index.0 as usize).map(AsRef::as_ref)
    }

    pub fn into_builder(self) -> TerminalIdentityTableBuilder {
        TerminalIdentityTableBuilder { table: self }
    }

    /// Returns a portable copy of this identity table preserving all indices
    /// and string entries while dropping the process-local invocation scope.
    pub fn strip_invocation_scope(&self) -> Self {
        Self(Arc::new(TerminalIdentityTableData {
            entries: self.0.entries.clone(),
            invocation: None,
            invocation_local: Vec::new(),
            buckets: self.0.buckets.clone(),
        }))
    }

    /// Binds a portable identity table to a fresh process-local
    /// `InvocationCodeScope` with the exact strictly ascending
    /// `invocation_local` indices.
    pub fn with_fresh_invocation_scope(
        &self,
        invocation_local: Vec<TerminalIdentityIndex>,
    ) -> Result<Self, &'static str> {
        let entry_count = self.0.entries.len();
        if !invocation_local.windows(2).all(|pair| pair[0] < pair[1])
            || invocation_local
                .iter()
                .any(|index| index.0 == 0 || (index.0 as usize) >= entry_count)
        {
            return Err("invalid invocation-local identity indices");
        }
        Ok(Self(Arc::new(TerminalIdentityTableData {
            entries: self.0.entries.clone(),
            invocation: Some(InvocationCodeScope(Arc::new(()))),
            invocation_local,
            buckets: self.0.buckets.clone(),
        })))
    }
}

#[derive(Debug)]
pub struct TerminalIdentityTableBuilder {
    table: TerminalIdentityTable,
}

impl Default for TerminalIdentityTableBuilder {
    fn default() -> Self {
        Self {
            table: TerminalIdentityTable(Arc::new(TerminalIdentityTableData::empty())),
        }
    }
}

impl TerminalIdentityTableBuilder {
    pub fn for_invocation() -> Self {
        Self {
            table: TerminalIdentityTable(Arc::new(TerminalIdentityTableData {
                invocation: Some(InvocationCodeScope(Arc::new(()))),
                ..TerminalIdentityTableData::empty()
            })),
        }
    }

    pub fn is_invocation_scoped(&self) -> bool {
        self.table.0.invocation.is_some()
    }

    pub fn intern_invocation_local(
        &mut self,
        coordinate: &str,
    ) -> Result<TerminalIdentityIndex, &'static str> {
        if self.table.0.invocation.is_none() {
            return Err(
                "portable Terminal identities cannot contain invocation-local declarations",
            );
        }
        if let Some(identity) = self.index_of(coordinate) {
            if !self.table.is_invocation_local(identity) {
                return Err("invocation-local coordinate collides with a portable identity");
            }
            return Ok(identity);
        }
        let identity = self.intern(coordinate);
        Arc::make_mut(&mut self.table.0)
            .invocation_local
            .push(identity);
        Ok(identity)
    }

    pub fn intern(&mut self, text: &str) -> TerminalIdentityIndex {
        let empty_slot = if self.table.0.buckets.is_empty() {
            if let Some(existing) = self
                .table
                .0
                .entries
                .iter()
                .rposition(|entry| entry.as_ref() == text)
                .map(|position| TerminalIdentityIndex(position as u32))
            {
                return existing;
            }
            None
        } else {
            let hash = hash_identity_text(text);
            match self.table.0.probe_slot(text, hash) {
                Ok(existing) => return TerminalIdentityIndex(existing),
                Err(slot) => Some(slot),
            }
        };
        let data = Arc::make_mut(&mut self.table.0);
        let position = u32::try_from(data.entries.len())
            .ok()
            .filter(|&position| position < EMPTY_BUCKET)
            .expect("terminal identity table overflowed u32 entries");
        data.entries.push(Box::from(text));
        let previous_capacity = data.buckets.len();
        data.ensure_bucket_capacity(data.entries.len());
        if data.buckets.len() == previous_capacity
            && let Some(slot) = empty_slot
        {
            data.buckets[slot] = position;
        }
        TerminalIdentityIndex(position)
    }

    pub fn index_of(&self, text: &str) -> Option<TerminalIdentityIndex> {
        self.table.index_of(text)
    }

    pub fn text(&self, index: TerminalIdentityIndex) -> Option<&str> {
        self.table.text(index)
    }

    pub fn as_table(&self) -> &TerminalIdentityTable {
        &self.table
    }

    pub fn snapshot(&self) -> TerminalIdentityTable {
        self.table.clone()
    }

    pub fn build(self) -> TerminalIdentityTable {
        self.table
    }
}

impl From<Vec<String>> for TerminalIdentityTable {
    fn from(entries: Vec<String>) -> Self {
        let entries: Vec<Box<str>> = entries.into_iter().map(String::into_boxed_str).collect();
        let mut buckets = if entries.len() <= 1 {
            Vec::new()
        } else {
            vec![EMPTY_BUCKET; bucket_capacity_for(entries.len())]
        };
        if !buckets.is_empty() {
            for (position, entry) in entries.iter().enumerate() {
                TerminalIdentityTableData::insert_bucket_overwrite(
                    &mut buckets,
                    &entries,
                    entry,
                    position as u32,
                );
            }
        }
        Self(Arc::new(TerminalIdentityTableData {
            entries,
            invocation: None,
            invocation_local: Vec::new(),
            buckets,
        }))
    }
}

impl record_storage::Record for TerminalIdentityTable {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        // Refuse to serialize invocation-scoped tables so session-local
        // coordinates can never escape into portable Psi artifacts.
        if self.0.invocation.is_some() || !self.0.invocation_local.is_empty() {
            return Err(output.error("invocation-local identity cannot leave its retained owner"));
        }
        self.0.entries.write(output)
    }
    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        let entries = Vec::<Box<str>>::read(input)?;
        if entries.first().is_none_or(|entry| !entry.is_empty()) {
            return Err(input.error("identity table has no absent entry"));
        }
        let mut buckets = if entries.len() <= 1 {
            Vec::new()
        } else {
            vec![EMPTY_BUCKET; bucket_capacity_for(entries.len())]
        };
        if !buckets.is_empty() {
            TerminalIdentityTableData::insert_bucket_unique(&mut buckets, &entries, "", 0);
            for (ordinal, entry) in entries.iter().enumerate().skip(1) {
                let Ok(position) = u32::try_from(ordinal) else {
                    return Err(input.error("terminal identity table overflowed u32 entries"));
                };
                if position == EMPTY_BUCKET {
                    return Err(input.error("terminal identity table overflowed u32 entries"));
                }
                if !TerminalIdentityTableData::insert_bucket_unique(
                    &mut buckets,
                    &entries,
                    entry,
                    position,
                ) {
                    return Err(
                        input.error("identity table repeats an entry or has an empty identity")
                    );
                }
            }
        }
        Ok(Self(Arc::new(TerminalIdentityTableData {
            entries,
            invocation: None,
            invocation_local: Vec::new(),
            buckets,
        })))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn positions_stay_consistent_across_builder_roundtrips_and_from_vec() {
        let mut builder = TerminalIdentityTableBuilder::default();
        assert_eq!(
            builder.as_table().index_of(""),
            Some(TerminalIdentityIndex::ABSENT)
        );
        let alpha = builder.intern("pkg::alpha");
        let beta = builder.intern("pkg::beta");
        assert_eq!(builder.intern("pkg::alpha"), alpha);
        assert_eq!(builder.as_table().index_of("pkg::alpha"), Some(alpha));
        assert_eq!(builder.as_table().index_of("pkg::beta"), Some(beta));
        assert_eq!(builder.as_table().index_of("pkg::missing"), None);

        let snapshot = builder.snapshot();
        assert!(Arc::ptr_eq(&snapshot.0, &builder.as_table().0));
        assert_eq!(snapshot.index_of("pkg::beta"), Some(beta));

        let table = builder.build();
        assert_eq!(table, snapshot);
        assert!(Arc::ptr_eq(&table.0, &snapshot.0));

        let mut resumed = table.into_builder();
        let gamma = resumed.intern("pkg::gamma");
        assert_eq!(resumed.index_of("pkg::alpha"), Some(alpha));
        assert_eq!(resumed.index_of("pkg::gamma"), Some(gamma));
        assert_eq!(snapshot.index_of("pkg::gamma"), None);
        assert!(!Arc::ptr_eq(&snapshot.0, &resumed.as_table().0));

        let from_vec = TerminalIdentityTable::from(vec![
            String::new(),
            "pkg::alpha".to_owned(),
            "pkg::beta".to_owned(),
        ]);
        assert_eq!(from_vec, snapshot);
        assert_eq!(from_vec.index_of("pkg::alpha"), Some(alpha));
        assert_eq!(from_vec.index_of("pkg::beta"), Some(beta));
    }

    #[test]
    fn invocation_local_lookup_and_single_probe_intern_scale_past_linear_threshold() {
        let mut builder = TerminalIdentityTableBuilder::for_invocation();
        let portable = builder.intern("pkg::portable");
        let mut local_ids = Vec::new();
        for ordinal in 0..24 {
            let coord = format!("inv::local_{ordinal}");
            let id = builder.intern_invocation_local(&coord).unwrap();
            assert_eq!(builder.intern_invocation_local(&coord).unwrap(), id);
            local_ids.push(id);
        }
        let table = builder.build();
        assert!(!table.is_invocation_local(TerminalIdentityIndex::ABSENT));
        assert!(!table.is_invocation_local(portable));
        for &id in &local_ids {
            assert!(table.is_invocation_local(id));
        }
    }
}
