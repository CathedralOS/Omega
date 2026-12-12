use super::private_inputs::InvocationPrivateInputs;
use semantic_vocabulary::{InvocationSite, MachineId, ObligationId, Proposition};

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

#[derive(Debug, Clone, Eq)]
pub struct TerminalIdentityTable {
    entries: Vec<String>,
    invocation: Option<InvocationCodeScope>,
    invocation_local: Vec<TerminalIdentityIndex>,
    private_inputs: Option<std::sync::Arc<InvocationPrivateInputs>>,
    private_results: Option<std::sync::Arc<[super::InvocationPrivateResult]>>,
    // Open-addressed FNV-1a index over `entries`; `EMPTY_BUCKET` marks an empty slot.
    buckets: Vec<u32>,
}

impl PartialEq for TerminalIdentityTable {
    fn eq(&self, other: &Self) -> bool {
        self.entries == other.entries
            && self.invocation == other.invocation
            && self.invocation_local == other.invocation_local
            && self.private_inputs == other.private_inputs
            && self.private_results == other.private_results
    }
}

#[derive(Debug, Clone)]
pub struct InvocationCodeScope(std::sync::Arc<()>);

impl PartialEq for InvocationCodeScope {
    fn eq(&self, other: &Self) -> bool {
        std::sync::Arc::ptr_eq(&self.0, &other.0)
    }
}
impl Eq for InvocationCodeScope {}

impl Default for TerminalIdentityTable {
    fn default() -> Self {
        Self {
            entries: vec![String::new()],
            invocation: None,
            invocation_local: Vec::new(),
            private_inputs: None,
            private_results: None,
            buckets: Vec::new(),
        }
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
                .invocation
                .as_ref()
                .zip(other.invocation.as_ref())
                .is_some_and(|(left, right)| left == right)
    }

    /// The checker inferred this input from arrivals in this accepted invocation.
    pub fn inferred_input_clause(&self, callee: MachineId, clause: usize) -> bool {
        self.private_inputs
            .as_ref()
            .is_some_and(|inputs| inputs.clause(callee, clause).is_some())
    }

    pub fn matches_inferred_input_clause(
        &self,
        callee: MachineId,
        clause: usize,
        predicate: &Proposition,
    ) -> bool {
        self.private_inputs
            .as_ref()
            .and_then(|inputs| inputs.clause(callee, clause))
            == Some(predicate)
    }

    /// This exact call proved the inferred input when the checker discharged the invocation.
    pub fn proved_inferred_input(
        &self,
        caller: MachineId,
        site: InvocationSite,
        callee: MachineId,
        clause: usize,
        obligation: ObligationId,
    ) -> bool {
        self.private_inputs
            .as_ref()
            .is_some_and(|inputs| inputs.proved(caller, site, callee, clause, obligation))
    }

    /// The invocation checker established this inferred guarantee at the actual
    /// normal exits of this machine. Portable programs replay their own evidence.
    pub fn proved_private_result(&self, machine: &crate::TerminalMachine, ordinal: usize) -> bool {
        let Ok(index) = u32::try_from(ordinal) else {
            return false;
        };
        let Some(results) = &self.private_results else {
            return false;
        };
        let Some(first) = results.first() else {
            return false;
        };
        let key = (machine.id, index);
        let first_key = (first.machine, first.ordinal);
        if key < first_key {
            return false;
        }
        if key == first_key {
            return first.matches(machine, ordinal);
        }
        let last_index = results.len() - 1;
        let last = &results[last_index];
        let last_key = (last.machine, last.ordinal);
        if key > last_key {
            return false;
        }
        if key == last_key {
            return last.matches(machine, ordinal);
        }
        if last_index <= 1 {
            return false;
        }
        results[1..last_index]
            .binary_search_by_key(&key, |row| (row.machine, row.ordinal))
            .is_ok_and(|offset| results[1 + offset].matches(machine, ordinal))
    }

    #[doc(hidden)]
    pub fn retain_checked_private_results(
        &mut self,
        mut rows: Vec<super::InvocationPrivateResult>,
    ) -> Result<(), &'static str> {
        if self.invocation.is_none() || self.private_results.is_some() {
            return Err("private result receipts require fresh invocation identities");
        }
        if rows.len() > 1
            && !rows
                .windows(2)
                .all(|pair| (pair[0].machine, pair[0].ordinal) < (pair[1].machine, pair[1].ordinal))
        {
            if !rows.is_sorted_by_key(|row| (row.machine, row.ordinal)) {
                rows.sort_unstable_by_key(|row| (row.machine, row.ordinal));
            }
            if rows.windows(2).any(|pair| {
                (pair[0].machine, pair[0].ordinal) == (pair[1].machine, pair[1].ordinal)
            }) {
                return Err("an inferred result has competing checked origins");
            }
        }
        if !rows.is_empty() {
            self.private_results = Some(rows.into());
        }
        Ok(())
    }

    #[doc(hidden)]
    pub fn retain_checked_private_inputs(
        &mut self,
        inputs: InvocationPrivateInputs,
    ) -> Result<(), &'static str> {
        if self.invocation.is_none() || self.private_inputs.is_some() {
            return Err("private input receipts require their fresh invocation identities");
        }
        if !inputs.is_empty() {
            self.private_inputs = Some(std::sync::Arc::new(inputs));
        }
        Ok(())
    }

    pub fn is_invocation_local(&self, identity: TerminalIdentityIndex) -> bool {
        let Some(&first) = self.invocation_local.first() else {
            return false;
        };
        if identity < first {
            return false;
        }
        if identity == first {
            return true;
        }
        let last_index = self.invocation_local.len() - 1;
        let last = self.invocation_local[last_index];
        if identity > last {
            return false;
        }
        if identity == last {
            return true;
        }
        if last_index <= 1 {
            return false;
        }
        if self.invocation_local.len() <= 16 {
            self.invocation_local[1..last_index].contains(&identity)
        } else {
            self.invocation_local[1..last_index]
                .binary_search(&identity)
                .is_ok()
        }
    }

    pub fn invocation_scope(&self) -> Option<&InvocationCodeScope> {
        self.invocation.as_ref()
    }

    pub fn invocation_local_entries(&self) -> &[TerminalIdentityIndex] {
        &self.invocation_local
    }

    pub fn entries(&self) -> &[String] {
        &self.entries
    }

    fn probe_slot(&self, text: &str, hash: u64) -> Result<u32, usize> {
        let mask = self.buckets.len() - 1;
        let mut slot = (hash as usize) & mask;
        loop {
            let position = self.buckets[slot];
            if position == EMPTY_BUCKET {
                return Err(slot);
            }
            if self.entries[position as usize] == text {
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

    fn insert_bucket_overwrite(buckets: &mut [u32], entries: &[String], text: &str, position: u32) {
        let mask = buckets.len() - 1;
        let mut slot = (hash_identity_text(text) as usize) & mask;
        loop {
            let current = buckets[slot];
            if current == EMPTY_BUCKET || entries[current as usize] == text {
                buckets[slot] = position;
                return;
            }
            slot = (slot + 1) & mask;
        }
    }

    fn insert_bucket_unique(
        buckets: &mut [u32],
        entries: &[String],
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
            if entries[current as usize] == text {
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

    pub fn index_of(&self, text: &str) -> Option<TerminalIdentityIndex> {
        if self.buckets.is_empty() {
            return self
                .entries
                .iter()
                .rposition(|entry| entry == text)
                .map(|position| TerminalIdentityIndex(position as u32));
        }
        self.probe_bucket(text).map(TerminalIdentityIndex)
    }

    pub fn text(&self, index: TerminalIdentityIndex) -> Option<&str> {
        self.entries.get(index.0 as usize).map(String::as_str)
    }

    pub fn into_builder(self) -> TerminalIdentityTableBuilder {
        TerminalIdentityTableBuilder { table: self }
    }
}

#[derive(Debug, Default)]
pub struct TerminalIdentityTableBuilder {
    table: TerminalIdentityTable,
}

impl TerminalIdentityTableBuilder {
    pub fn for_invocation() -> Self {
        Self {
            table: TerminalIdentityTable {
                invocation: Some(InvocationCodeScope(std::sync::Arc::new(()))),
                ..TerminalIdentityTable::default()
            },
        }
    }

    pub fn is_invocation_scoped(&self) -> bool {
        self.table.invocation.is_some()
    }

    pub fn intern_invocation_local(
        &mut self,
        coordinate: &str,
    ) -> Result<TerminalIdentityIndex, &'static str> {
        if self.table.invocation.is_none() {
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
        self.table.invocation_local.push(identity);
        Ok(identity)
    }

    pub fn intern(&mut self, text: &str) -> TerminalIdentityIndex {
        let empty_slot = if self.table.buckets.is_empty() {
            if let Some(existing) = self
                .table
                .entries
                .iter()
                .rposition(|entry| entry == text)
                .map(|position| TerminalIdentityIndex(position as u32))
            {
                return existing;
            }
            None
        } else {
            let hash = hash_identity_text(text);
            match self.table.probe_slot(text, hash) {
                Ok(existing) => return TerminalIdentityIndex(existing),
                Err(slot) => Some(slot),
            }
        };
        let position = u32::try_from(self.table.entries.len())
            .ok()
            .filter(|&position| position < EMPTY_BUCKET)
            .expect("terminal identity table overflowed u32 entries");
        self.table.entries.push(text.to_owned());
        let previous_capacity = self.table.buckets.len();
        self.table.ensure_bucket_capacity(self.table.entries.len());
        if self.table.buckets.len() == previous_capacity
            && let Some(slot) = empty_slot
        {
            self.table.buckets[slot] = position;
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
        let mut buckets = if entries.len() <= 1 {
            Vec::new()
        } else {
            vec![EMPTY_BUCKET; bucket_capacity_for(entries.len())]
        };
        if !buckets.is_empty() {
            for (position, entry) in entries.iter().enumerate() {
                Self::insert_bucket_overwrite(&mut buckets, &entries, entry, position as u32);
            }
        }
        Self {
            entries,
            invocation: None,
            invocation_local: Vec::new(),
            private_inputs: None,
            private_results: None,
            buckets,
        }
    }
}

impl record_storage::Record for TerminalIdentityTable {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        if self.invocation.is_some() || !self.invocation_local.is_empty() {
            return Err(output.error("invocation-local identity cannot leave its retained owner"));
        }
        self.entries.write(output)
    }
    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        let entries = Vec::<String>::read(input)?;
        if entries.first().is_none_or(|entry| !entry.is_empty()) {
            return Err(input.error("identity table has no absent entry"));
        }
        let mut buckets = if entries.len() <= 1 {
            Vec::new()
        } else {
            vec![EMPTY_BUCKET; bucket_capacity_for(entries.len())]
        };
        if !buckets.is_empty() {
            Self::insert_bucket_unique(&mut buckets, &entries, "", 0);
            for (ordinal, entry) in entries.iter().enumerate().skip(1) {
                let Ok(position) = u32::try_from(ordinal) else {
                    return Err(input.error("terminal identity table overflowed u32 entries"));
                };
                if position == EMPTY_BUCKET {
                    return Err(input.error("terminal identity table overflowed u32 entries"));
                }
                if !Self::insert_bucket_unique(&mut buckets, &entries, entry, position) {
                    return Err(
                        input.error("identity table repeats an entry or has an empty identity")
                    );
                }
            }
        }
        Ok(Self {
            entries,
            invocation: None,
            invocation_local: Vec::new(),
            private_inputs: None,
            private_results: None,
            buckets,
        })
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
        assert_eq!(snapshot.index_of("pkg::beta"), Some(beta));

        let table = builder.build();
        assert_eq!(table, snapshot);

        let mut resumed = table.into_builder();
        let gamma = resumed.intern("pkg::gamma");
        assert_eq!(resumed.index_of("pkg::alpha"), Some(alpha));
        assert_eq!(resumed.index_of("pkg::gamma"), Some(gamma));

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
