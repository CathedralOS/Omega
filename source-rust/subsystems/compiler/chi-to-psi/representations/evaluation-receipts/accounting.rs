#![deny(clippy::wildcard_enum_match_arm)]
// Tracks compile-time evaluation receipts and per-constant symbol reaches for
// source preparation.
//
// `SourceCompletionAccounting` stores two copy-on-write `Arc` buffers:
// - `receipts`: every actual canonical-artifact execution
//   (`CanonicalScalarEvaluationReceipt`). Merging two accounts deduplicates by
//   transient `Arc` pointer identity while preserving the incoming account's
//   order for newly added receipts.
// - `constant_reaches`: an `OpenAccountingMap` mapping `(arena_index, generation)`
//   to the symbols reached while materializing a named constant. It stays an
//   inline linear Vec up to 16 entries and promotes to an open-addressed power-
//   of-two slot table above that.

// Scope boundary: only actual canonical-artifact execution contributes an
// evaluation receipt. `constant_reaches` is kept only while source preparation
// is running and dropped via `release_constant_inputs` once preparation returns,
// so only validated work charges travel downstream.
#![forbid(unsafe_code)]

use std::sync::Arc;

pub use build_time_evaluation::scalars::{
    CanonicalScalarEvaluationReceipt, PureTerminalEvaluationOutcome,
};

/// Only actual canonical-artifact execution contributes an evaluation receipt.
#[derive(Debug, Clone)]
pub enum PureEvaluationRecord {
    CanonicalScalar(Arc<CanonicalScalarEvaluationReceipt>),
}

impl PureEvaluationRecord {
    // A transient ordering of actual immutable occurrences, never a semantic
    // cache key. Output order remains the incoming account's own order.
    fn occurrence(&self) -> usize {
        match self {
            Self::CanonicalScalar(receipt) => Arc::as_ptr(receipt) as usize,
        }
    }
    fn has_complete_usage(&self) -> bool {
        match self {
            Self::CanonicalScalar(receipt) => receipt.returned(),
        }
    }
    fn validate_charge(&self) -> Result<(), String> {
        match self {
            Self::CanonicalScalar(receipt) => receipt.validate_charge(),
        }
    }
}

/// Actual costs incurred before preparation refused its request.
#[derive(Debug)]
pub struct SourcePreparationFailure {
    pub diagnostics: Vec<diagnostics::Diagnostic>,
    pub accounting: SourceCompletionAccounting,
}

const ACCOUNTING_MAP_INLINE_LIMIT: usize = 16;

trait AccountingKeyHash: Copy + Eq {
    fn key_hash(self) -> u64;
}

// SplitMix64 finalizer: spreads sequential arena indices and `(index, gen)`
// pairs across all 64 bits so low-bit power-of-two masking doesn't cluster.
fn mix_u64(mut value: u64) -> u64 {
    value ^= value >> 30;
    value = value.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    value ^= value >> 27;
    value = value.wrapping_mul(0x94d0_49bb_1331_11eb);
    value ^ (value >> 31)
}

impl AccountingKeyHash for usize {
    fn key_hash(self) -> u64 {
        mix_u64(self as u64)
    }
}

impl AccountingKeyHash for (u32, u32) {
    fn key_hash(self) -> u64 {
        mix_u64((u64::from(self.0) << 32) | u64::from(self.1))
    }
}

const EMPTY_ACCOUNTING_SLOT: u32 = u32::MAX; // Sentinel for unoccupied slots; caps `entries.len()` below `u32::MAX`.

#[derive(Debug, Clone)]
struct OpenAccountingMap<K, V> {
    entries: Vec<(K, V)>,
    slots: Option<Arc<[u32]>>, // `None` while `entries.len() <= ACCOUNTING_MAP_INLINE_LIMIT`; power-of-two length once promoted.
}

impl<K, V> Default for OpenAccountingMap<K, V> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            slots: None,
        }
    }
}

impl<K: AccountingKeyHash, V> OpenAccountingMap<K, V> {
    fn encode_slot(entry_index: usize) -> u32 {
        u32::try_from(entry_index)
            .ok()
            .filter(|&slot| slot != EMPTY_ACCOUNTING_SLOT)
            .expect("OpenAccountingMap entry index fits in u32 slot")
    }

    fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    fn get(&self, key: K) -> Option<&V> {
        let Some(slots) = &self.slots else {
            return self
                .entries
                .iter()
                .find(|(entry_key, _)| *entry_key == key)
                .map(|(_, value)| value);
        };
        let mask = slots.len() - 1;
        let mut slot_position = (key.key_hash() as usize) & mask;
        loop {
            let slot_value = slots[slot_position];
            if slot_value == EMPTY_ACCOUNTING_SLOT {
                return None;
            }
            let (entry_key, value) = &self.entries[slot_value as usize];
            if *entry_key == key {
                return Some(value);
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn upsert(&mut self, key: K, value: V) {
        if self.slots.is_none() {
            if let Some((_, existing)) = self
                .entries
                .iter_mut()
                .find(|(entry_key, _)| *entry_key == key)
            {
                *existing = value;
                return;
            }
            self.entries.push((key, value));
            if self.entries.len() > ACCOUNTING_MAP_INLINE_LIMIT {
                self.rebuild_slots((ACCOUNTING_MAP_INLINE_LIMIT * 2).next_power_of_two() * 2);
            }
            return;
        }
        // Keep load factor <= 0.7 using integer arithmetic (`(len + 1) * 10 > cap * 7`)
        // to avoid division and floating-point math on every insert.
        if let Some(slots) = &self.slots
            && (self.entries.len() + 1) * 10 > slots.len() * 7
        {
            self.rebuild_slots(slots.len() * 2);
        }
        let slot_capacity = self.slots.as_ref().expect("promoted slots exist").len();
        let mask = slot_capacity - 1;
        let mut slot_position = (key.key_hash() as usize) & mask;
        loop {
            let slot_value = self.slots.as_ref().expect("promoted slots exist")[slot_position];
            if slot_value == EMPTY_ACCOUNTING_SLOT {
                let entry_index = self.entries.len();
                self.entries.push((key, value));
                if let Some(slots) = self.slots.as_mut().and_then(Arc::get_mut) {
                    slots[slot_position] = Self::encode_slot(entry_index);
                } else {
                    self.rebuild_slots(slot_capacity);
                }
                return;
            }
            let entry_index = slot_value as usize;
            if self.entries[entry_index].0 == key {
                self.entries[entry_index].1 = value;
                return;
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn merge_owned(&mut self, other: Self) {
        for (key, value) in other.entries {
            self.upsert(key, value);
        }
    }

    fn merge_cloned(&mut self, other: &Self)
    where
        V: Clone,
    {
        for (key, value) in &other.entries {
            self.upsert(*key, value.clone());
        }
    }

    fn rebuild_slots(&mut self, capacity: usize) {
        let mut slots = vec![EMPTY_ACCOUNTING_SLOT; capacity];
        let mask = capacity - 1;
        for (entry_index, &(entry_key, _)) in self.entries.iter().enumerate() {
            let mut slot_position = (entry_key.key_hash() as usize) & mask;
            while slots[slot_position] != EMPTY_ACCOUNTING_SLOT {
                slot_position = (slot_position + 1) & mask;
            }
            slots[slot_position] = Self::encode_slot(entry_index);
        }
        self.slots = Some(Arc::from(slots));
    }
}

#[derive(Debug, Clone, Default)]
pub struct SourceCompletionAccounting {
    receipts: Arc<Vec<PureEvaluationRecord>>,
    // Materializing a named constant must also check the original expressions.
    // Keep those inputs only until the source preparation finishes.
    constant_reaches: Arc<OpenAccountingMap<(u32, u32), Vec<symbols::SymbolHandle>>>,
}

impl SourceCompletionAccounting {
    pub fn record_constant_reaches(
        &mut self,
        rows: impl IntoIterator<Item = (symbols::SymbolHandle, Vec<symbols::SymbolHandle>)>,
    ) {
        let mut iter = rows.into_iter().peekable();
        if iter.peek().is_some() {
            let reaches = Arc::make_mut(&mut self.constant_reaches);
            for (symbol, reached) in iter {
                reaches.upsert((symbol.arena_index(), symbol.generation()), reached);
            }
        }
    }

    pub fn constant_reach(
        &self,
        symbol: symbols::SymbolHandle,
    ) -> Option<&[symbols::SymbolHandle]> {
        self.constant_reaches
            .get((symbol.arena_index(), symbol.generation()))
            .map(Vec::as_slice)
    }

    /// Once preparation returns its result or diagnostics, only the charges travel on.
    pub fn release_constant_inputs(&mut self) {
        if !self.constant_reaches.is_empty() {
            self.constant_reaches = Arc::default();
        }
    }

    pub fn has_complete_usage(&self) -> bool {
        self.receipts
            .iter()
            .all(PureEvaluationRecord::has_complete_usage)
    }

    pub fn receipts(&self) -> &[PureEvaluationRecord] {
        &self.receipts
    }

    pub fn validate_charges(&self) -> Result<(), String> {
        for receipt in self.receipts() {
            receipt.validate_charge()?;
        }
        Ok(())
    }
}

impl Extend<CanonicalScalarEvaluationReceipt> for SourceCompletionAccounting {
    fn extend<I: IntoIterator<Item = CanonicalScalarEvaluationReceipt>>(&mut self, receipts: I) {
        let mut receipts = receipts.into_iter().peekable();
        if receipts.peek().is_some() {
            Arc::make_mut(&mut self.receipts).extend(
                receipts.map(|receipt| PureEvaluationRecord::CanonicalScalar(Arc::new(receipt))),
            );
        }
    }
}

impl SourceCompletionAccounting {
    pub fn append(&mut self, other: Self) {
        if self.constant_reaches.is_empty() {
            self.constant_reaches = other.constant_reaches;
        } else if !other.constant_reaches.is_empty()
            && !Arc::ptr_eq(&self.constant_reaches, &other.constant_reaches)
        {
            let destination = Arc::make_mut(&mut self.constant_reaches);
            match Arc::try_unwrap(other.constant_reaches) {
                Ok(owned) => destination.merge_owned(owned),
                Err(shared) => destination.merge_cloned(&shared),
            }
        }
        if self.receipts.is_empty() {
            self.receipts = other.receipts;
        } else if !other.receipts.is_empty() && !Arc::ptr_eq(&self.receipts, &other.receipts) {
            if other.receipts.len() == 1 {
                let occurrence = other.receipts[0].occurrence();
                if !self
                    .receipts
                    .iter()
                    .any(|existing| existing.occurrence() == occurrence)
                {
                    let receipt = match Arc::try_unwrap(other.receipts) {
                        Ok(mut owned) => owned.pop().expect("checked single receipt"),
                        Err(shared) => shared[0].clone(),
                    };
                    Arc::make_mut(&mut self.receipts).push(receipt);
                }
                return;
            }
            // Prepare membership over these actual occurrences, not the
            // universe of possible IDs. Tag 0 sorts before any incoming
            // position (position + 1), so an existing occurrence always wins.
            let mut occurrences = Vec::with_capacity(self.receipts.len() + other.receipts.len());
            occurrences.extend(
                self.receipts
                    .iter()
                    .map(|receipt| (receipt.occurrence(), 0_usize)),
            );
            occurrences.extend(
                other
                    .receipts
                    .iter()
                    .enumerate()
                    .map(|(position, receipt)| (receipt.occurrence(), position + 1)),
            );
            occurrences.sort_unstable();
            occurrences.dedup_by_key(|(occurrence, _)| *occurrence);
            occurrences.retain(|(_, tag)| *tag != 0);
            if !occurrences.is_empty() {
                occurrences.sort_unstable_by_key(|(_, tag)| *tag);
                let target = Arc::make_mut(&mut self.receipts);
                target.reserve(occurrences.len());
                for (_, tag) in occurrences {
                    target.push(other.receipts[tag - 1].clone());
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sym(index: u32, gen_num: u32) -> symbols::SymbolHandle {
        symbols::SymbolHandle::from_parts(index, gen_num)
    }

    #[test]
    fn sorted_constant_reaches_insert_lookup_merge_and_release() {
        let mut left = SourceCompletionAccounting::default();
        left.record_constant_reaches([
            (sym(5, 1), vec![sym(10, 1)]),
            (sym(2, 1), vec![sym(20, 1)]),
        ]);
        assert_eq!(
            left.constant_reach(sym(2, 1)),
            Some([sym(20, 1)].as_slice())
        );
        assert_eq!(
            left.constant_reach(sym(5, 1)),
            Some([sym(10, 1)].as_slice())
        );
        assert_eq!(left.constant_reach(sym(3, 1)), None);

        // Overwrite existing key via record_constant_reaches.
        left.record_constant_reaches([(sym(5, 1), vec![sym(11, 1), sym(12, 1)])]);
        assert_eq!(
            left.constant_reach(sym(5, 1)),
            Some([sym(11, 1), sym(12, 1)].as_slice())
        );

        let mut right = SourceCompletionAccounting::default();
        right.record_constant_reaches([
            (sym(1, 1), vec![sym(30, 1)]),
            (sym(5, 1), vec![sym(99, 1)]),
            (sym(8, 1), vec![sym(40, 1)]),
        ]);

        // Self-append (ptr_eq) is a no-op; merging right overwrites sym(5,1) and inserts 1 and 8.
        let cloned_left = left.clone();
        left.append(cloned_left);
        left.append(right);
        assert_eq!(
            left.constant_reach(sym(1, 1)),
            Some([sym(30, 1)].as_slice())
        );
        assert_eq!(
            left.constant_reach(sym(2, 1)),
            Some([sym(20, 1)].as_slice())
        );
        assert_eq!(
            left.constant_reach(sym(5, 1)),
            Some([sym(99, 1)].as_slice())
        );
        assert_eq!(
            left.constant_reach(sym(8, 1)),
            Some([sym(40, 1)].as_slice())
        );

        left.release_constant_inputs();
        assert_eq!(left.constant_reach(sym(5, 1)), None);
    }

    #[test]
    fn open_accounting_map_promotes_and_merges_owned_and_cloned() {
        let mut owned_dst: OpenAccountingMap<usize, &'static str> = OpenAccountingMap::default();
        for key in (1..=24usize).rev() {
            owned_dst.upsert(key, "a");
        }
        assert!(owned_dst.slots.is_some());
        let mut cloned_dst = owned_dst.clone();

        let mut incoming: OpenAccountingMap<usize, &'static str> = OpenAccountingMap::default();
        incoming.upsert(3, "b2");
        incoming.upsert(25, "x");
        incoming.upsert(26, "y");

        cloned_dst.merge_cloned(&incoming);
        owned_dst.merge_owned(incoming);
        for key in 1..=26usize {
            assert_eq!(owned_dst.get(key), cloned_dst.get(key));
        }
        assert_eq!(owned_dst.get(3), Some(&"b2"));
        assert_eq!(owned_dst.get(25), Some(&"x"));
        assert_eq!(owned_dst.get(26), Some(&"y"));
        assert_eq!(owned_dst.get(99), None);
    }
}
