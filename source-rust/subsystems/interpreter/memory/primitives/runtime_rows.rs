// Wraps `FlatOrderedMap` (and `DensePlaceRows` for `PlaceId`-keyed frame tables)
// with exact `EvaluationStorageLease` cell accounting so every inserted row
// reserves a cell and removals release it.
//
// `LocalAccount` wraps `EvaluationInvocationAccount` in a single-threaded `Rc`
// so creating, suspending, restoring, and dropping the ~30 runtime tables inside
// a `TerminalExecution` avoids atomic `Arc` refcount RMWs while preserving exact
// `same_invocation` identity and storage budget enforcement.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::storage::flat_ordered_map::FlatOrderedMap;
use build_model::accounting::{EvaluationInvocationAccount, EvaluationStorageLease};
use build_model::contracts::EvaluationAccountingError;
use semantic_vocabulary::PlaceId;
use std::cmp::Ordering;
use std::rc::Rc;

/// Single-threaded handle to the invocation's `EvaluationInvocationAccount`.
/// `TerminalExecution` is already `!Send` (due to `Rc<dyn TerminalScalarBacking>`),
/// so sharing the account via `Rc` eliminates per-table and per-frame atomic RMWs.
#[derive(Debug, Clone)]
pub(crate) struct LocalAccount(Rc<EvaluationInvocationAccount>);

impl LocalAccount {
    #[inline]
    pub(crate) fn new(account: &EvaluationInvocationAccount) -> Self {
        Self(Rc::new(account.clone()))
    }

    #[inline]
    pub(crate) fn from_option(account: Option<&EvaluationInvocationAccount>) -> Option<Self> {
        account.map(Self::new)
    }

    #[inline]
    pub(crate) fn same_invocation(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.0, &other.0) || self.0.same_invocation(&other.0)
    }

    #[inline]
    pub(crate) fn reserve_storage(
        &self,
        cells: u64,
        payload_bytes: u64,
    ) -> Result<EvaluationStorageLease, EvaluationAccountingError> {
        self.0.reserve_storage(cells, payload_bytes)
    }
}

fn reserve_row(
    lease: &mut Option<EvaluationStorageLease>,
    account: Option<&LocalAccount>,
) -> Result<(), TerminalInterpretError> {
    reserve_rows(lease, account, 1)
}

fn reserve_rows(
    lease: &mut Option<EvaluationStorageLease>,
    account: Option<&LocalAccount>,
    count: usize,
) -> Result<(), TerminalInterpretError> {
    if count == 0 {
        return Ok(());
    }
    let count = u64::try_from(count).map_err(|_| malformed())?;
    if let Some(lease) = lease {
        lease
            .grow(count, 0)
            .map_err(TerminalInterpretError::Storage)?;
    } else if let Some(account) = account {
        *lease = Some(
            account
                .reserve_storage(count, 0)
                .map_err(TerminalInterpretError::Storage)?,
        );
    }
    Ok(())
}

pub(crate) fn fund_cells_from_budget(
    lease: &mut Option<EvaluationStorageLease>,
    account: Option<&LocalAccount>,
    budget: &mut Option<EvaluationStorageLease>,
    count: usize,
) -> Result<(), TerminalInterpretError> {
    if count == 0 {
        return Ok(());
    }
    if let Some(budget) = budget.as_mut() {
        let cells = u64::try_from(count).map_err(|_| malformed())?;
        if let Some(target) = lease.as_mut() {
            target
                .absorb_cells(budget, cells)
                .map_err(TerminalInterpretError::Storage)?;
        } else {
            *lease = Some(
                budget
                    .split_cells(cells)
                    .map_err(TerminalInterpretError::Storage)?,
            );
        }
    } else if account.is_some() {
        reserve_rows(lease, account, count)?;
    }
    Ok(())
}

#[inline]
fn accounts_compatible(left: Option<&LocalAccount>, right: Option<&LocalAccount>) -> bool {
    match (left, right) {
        (Some(left), Some(right)) => left.same_invocation(right),
        (None, None) => true,
        (Some(_), None) | (None, Some(_)) => false,
    }
}

// Only tables of descriptors need to report changes to the loans held
// by their containing allocation. Staged rows acquire no loans until
// publication, so aborted writes need no corresponding release.
#[derive(Debug)]
struct OwnerChanges<K> {
    owner: fn(&K) -> u64,
    pending: std::collections::VecDeque<u64>,
}

impl<K> OwnerChanges<K> {
    fn record(&mut self, key: &K) {
        let id = (self.owner)(key);
        if self.pending.back() != Some(&id) {
            self.pending.push_back(id);
        }
    }
}

#[derive(Debug)]
pub(crate) struct RuntimeRows<Key, Value> {
    rows: FlatOrderedMap<Key, Value>,
    changes: Option<OwnerChanges<Key>>,
    lease: Option<EvaluationStorageLease>, // Always sized to `rows.len()` cells when `account` is `Some`.
    account: Option<LocalAccount>, // Checked for invocation identity before `append` absorbs another table's lease.
}

impl<Key: Ord, Value> RuntimeRows<Key, Value> {
    pub(crate) fn new(account: Option<&EvaluationInvocationAccount>) -> Self {
        Self {
            rows: FlatOrderedMap::new(),
            changes: None,
            lease: None,
            account: LocalAccount::from_option(account),
        }
    }

    #[inline]
    pub(crate) fn new_local(account: Option<&LocalAccount>) -> Self {
        Self {
            rows: FlatOrderedMap::new(),
            changes: None,
            lease: None,
            account: account.cloned(),
        }
    }

    pub(crate) const fn new_detached() -> Self {
        Self {
            rows: FlatOrderedMap::new(),
            changes: None,
            lease: None,
            account: None,
        }
    }

    #[inline]
    pub(crate) fn tracking_owners(mut self, owner: fn(&Key) -> u64) -> Self {
        self.changes = Some(OwnerChanges {
            owner,
            pending: Default::default(),
        });
        self
    }

    #[inline(always)]
    pub(crate) fn has_changed_owners(&self) -> bool {
        self.changes
            .as_ref()
            .is_some_and(|changes| !changes.pending.is_empty())
    }

    pub(crate) fn drain_changed_owners(&mut self, into: &mut Vec<u64>) {
        if let Some(changes) = &mut self.changes
            && !changes.pending.is_empty()
        {
            into.extend(changes.pending.drain(..));
        }
    }

    fn changing(&mut self, key: &Key) {
        if let Some(changes) = &mut self.changes {
            changes.record(key);
        }
    }

    pub(crate) fn get_mut(&mut self, key: &Key) -> Option<&mut Value> {
        self.changing(key);
        self.rows.get_mut(key)
    }

    pub(crate) fn attach_account(&mut self, account: Option<&EvaluationInvocationAccount>) {
        if self.account.is_none()
            && let Some(account) = account
        {
            self.account = Some(LocalAccount::new(account));
        }
    }

    pub(crate) fn from_rows(
        account: Option<&EvaluationInvocationAccount>,
        rows: impl IntoIterator<Item = (Key, Value)>,
    ) -> Result<Self, TerminalInterpretError> {
        let mut owned = Self::new(account);
        for (key, value) in rows {
            owned.insert(key, value)?;
        }
        Ok(owned)
    }

    pub(crate) fn from_rows_local(
        account: Option<&LocalAccount>,
        rows: impl IntoIterator<Item = (Key, Value)>,
    ) -> Result<Self, TerminalInterpretError> {
        let mut owned = Self::new_local(account);
        for (key, value) in rows {
            owned.insert(key, value)?;
        }
        Ok(owned)
    }

    #[inline]
    pub(crate) fn find_index_by(&self, cmp: impl FnMut(&Key) -> Ordering) -> Option<(u32, u32)> {
        self.rows.find_index_by(cmp)
    }

    #[inline]
    pub(crate) fn get_at(&self, chunk_index: u32, entry_index: u32) -> Option<&Value> {
        self.rows.get_at(chunk_index, entry_index)
    }

    #[inline]
    pub(crate) fn get_mut_at(&mut self, chunk_index: u32, entry_index: u32) -> Option<&mut Value> {
        self.rows.get_mut_at(chunk_index, entry_index)
    }

    #[inline]
    pub(crate) fn get_by(&self, cmp: impl FnMut(&Key) -> Ordering) -> Option<&Value> {
        self.rows.get_by(cmp)
    }

    #[inline]
    pub(crate) fn get_mut_by(&mut self, cmp: impl FnMut(&Key) -> Ordering) -> Option<&mut Value> {
        if let Some(changes) = &mut self.changes {
            let (key, value) = self.rows.get_key_value_mut_by(cmp)?;
            changes.record(key);
            return Some(value);
        }
        self.rows.get_mut_by(cmp)
    }

    #[inline]
    pub(crate) fn contains_key_by(&self, cmp: impl FnMut(&Key) -> Ordering) -> bool {
        self.rows.contains_key_by(cmp)
    }

    pub(crate) fn insert(
        &mut self,
        key: Key,
        value: Value,
    ) -> Result<Option<Value>, TerminalInterpretError> {
        self.changing(&key);
        let lease = &mut self.lease;
        let account = self.account.as_ref();
        self.rows.insert_with(
            key,
            value,
            |existing, value| Ok(Some(std::mem::replace(existing, value))),
            |value| Ok((value, None)),
            || reserve_row(lease, account),
        )
    }

    pub(crate) fn insert_funded(
        &mut self,
        key: Key,
        value: Value,
        budget: &mut Option<EvaluationStorageLease>,
    ) -> Result<Option<Value>, TerminalInterpretError> {
        self.changing(&key);
        let lease = &mut self.lease;
        let account = self.account.as_ref();
        self.rows.insert_with(
            key,
            value,
            |existing, value| Ok(Some(std::mem::replace(existing, value))),
            |value| Ok((value, None)),
            || fund_cells_from_budget(lease, account, budget, 1),
        )
    }

    pub(crate) fn insert_with<Arg, Out>(
        &mut self,
        key: Key,
        argument: Arg,
        on_occupied: impl FnOnce(&mut Value, Arg) -> Result<Out, TerminalInterpretError>,
        on_vacant: impl FnOnce(Arg) -> Result<(Value, Out), TerminalInterpretError>,
    ) -> Result<Out, TerminalInterpretError> {
        self.changing(&key);
        let lease = &mut self.lease;
        let account = self.account.as_ref();
        self.rows
            .insert_with(key, argument, on_occupied, on_vacant, || {
                reserve_row(lease, account)
            })
    }

    /// Bulk-insert a batch of entries, reserving storage cells once and using
    /// sorted chunk construction when keys are strictly ascending and disjoint
    /// from existing rows.
    pub(crate) fn extend_batch(
        &mut self,
        mut batch: Vec<(Key, Value)>,
    ) -> Result<(), TerminalInterpretError> {
        if batch.is_empty() {
            return Ok(());
        }
        if batch.len() == 1 {
            let (key, value) = batch.pop().expect("single batch row");
            self.insert(key, value)?;
            return Ok(());
        }
        if let Some(changes) = &mut self.changes {
            for (key, _) in &batch {
                changes.record(key);
            }
        }
        let mut strictly_ascending = batch.windows(2).all(|pair| pair[0].0 < pair[1].0);
        if !strictly_ascending && self.rows.is_empty() {
            batch.sort_by(|left, right| left.0.cmp(&right.0));
            strictly_ascending = batch.windows(2).all(|pair| pair[0].0 < pair[1].0);
        }
        if strictly_ascending {
            if self.rows.is_empty() {
                reserve_rows(&mut self.lease, self.account.as_ref(), batch.len())?;
                self.rows.extend_from_sorted_unique(batch);
                return Ok(());
            }
            if self
                .rows
                .last_key_value()
                .is_some_and(|(last, _)| *last < batch[0].0)
            {
                reserve_rows(&mut self.lease, self.account.as_ref(), batch.len())?;
                self.rows.extend_from_sorted_unique(batch);
                return Ok(());
            }
        }
        let mut dedup = FlatOrderedMap::new();
        dedup.extend_dedup(batch);
        let new_count = dedup
            .keys()
            .filter(|key| !self.rows.contains_key(key))
            .count();
        reserve_rows(&mut self.lease, self.account.as_ref(), new_count)?;
        self.rows.append(&mut dedup);
        Ok(())
    }

    pub(crate) fn insert_vacant(
        &mut self,
        key: Key,
        value: Value,
    ) -> Result<&mut Value, TerminalInterpretError> {
        self.changing(&key);
        let lease = &mut self.lease;
        let account = self.account.as_ref();
        self.rows
            .insert_vacant(key, value, malformed, || reserve_row(lease, account))
    }

    fn retire_removed_rows(&mut self) {
        if let Some(lease) = &mut self.lease {
            lease.truncate_cells(u64::try_from(self.rows.len()).unwrap_or(u64::MAX));
        }
    }

    pub(crate) fn remove(&mut self, key: &Key) -> Option<Value> {
        self.changing(key);
        let removed = self.rows.remove(key);
        if removed.is_some() {
            self.retire_removed_rows();
        }
        removed
    }

    pub(crate) fn remove_keys_batch(&mut self, keys: &[Key]) {
        if self.rows.is_empty() || keys.is_empty() {
            return;
        }
        let mut removed_any = false;
        for key in keys {
            self.changing(key);
            if self.rows.remove(key).is_some() {
                removed_any = true;
            }
        }
        if removed_any {
            self.retire_removed_rows();
        }
    }

    pub(crate) fn remove_matching_in_range<Range>(
        &mut self,
        range: Range,
        should_remove: impl FnMut(&Key, &mut Value) -> bool,
    ) where
        Range: std::ops::RangeBounds<Key>,
    {
        let mut should_remove = should_remove;
        if self.rows.remove_matching_in_range(range, |key, value| {
            if let Some(changes) = &mut self.changes {
                changes.record(key);
            }
            should_remove(key, value)
        }) {
            self.retire_removed_rows();
        }
    }

    pub(crate) fn range_mut<Range>(
        &mut self,
        range: Range,
    ) -> impl Iterator<Item = (&Key, &mut Value)> + '_
    where
        Range: std::ops::RangeBounds<Key>,
    {
        let changes = &mut self.changes;
        self.rows.range_mut(range).inspect(move |(key, _)| {
            if let Some(changes) = changes {
                changes.record(key);
            }
        })
    }

    pub(crate) fn clear(&mut self) {
        if let Some(changes) = &mut self.changes {
            for key in self.rows.keys() {
                changes.record(key);
            }
        }
        self.rows.clear();
        self.lease = None;
    }

    pub(crate) fn retain(&mut self, keep: impl FnMut(&Key, &mut Value) -> bool) {
        let mut keep = keep;
        self.rows.retain(|key, value| {
            if let Some(changes) = &mut self.changes {
                changes.record(key);
            }
            keep(key, value)
        });
        self.retire_removed_rows();
    }

    pub(crate) fn take(&mut self) -> Self {
        let mut empty = Self::new_local(self.account.as_ref());
        if let Some(mut changes) = self.changes.take() {
            for key in self.rows.keys() {
                changes.record(key);
            }
            empty.changes = Some(changes);
        }
        std::mem::replace(self, empty)
    }

    pub(crate) fn validate_append(&self, other: &Self) -> Result<(), TerminalInterpretError> {
        if other.rows.is_empty() {
            return Ok(());
        }
        if !accounts_compatible(self.account.as_ref(), other.account.as_ref()) {
            return Err(TerminalInterpretError::Storage(
                EvaluationAccountingError::LeaseAccountMismatch,
            ));
        }
        Ok(())
    }

    pub(crate) fn append(&mut self, other: &mut Self) -> Result<(), TerminalInterpretError> {
        self.validate_append(other)?;
        if other.rows.is_empty() {
            return Ok(());
        }
        match (&mut self.lease, &mut other.lease) {
            (Some(destination), Some(source)) => destination
                .absorb(source)
                .map_err(TerminalInterpretError::Storage)?,
            (None, Some(_)) | (None, None) => self.lease = other.lease.take(),
            (Some(_), None) => {}
        }
        if self.changes.is_some() || other.changes.is_some() {
            for key in other.rows.keys() {
                self.changing(key);
                if let Some(changes) = &mut other.changes {
                    changes.record(key);
                }
            }
        }
        self.rows.append(&mut other.rows);
        self.retire_removed_rows();
        Ok(())
    }

    pub(crate) fn pop_first(&mut self) -> Option<(Key, Value)> {
        let entry = self.rows.pop_first();
        if let Some((key, _)) = &entry {
            self.changing(key);
            self.retire_removed_rows();
        }
        entry
    }

    pub(crate) fn require(&self, key: &Key) -> Result<&Value, TerminalInterpretError> {
        self.get(key).ok_or(malformed())
    }

    pub(crate) fn local_account(&self) -> Option<&LocalAccount> {
        self.account.as_ref()
    }

    pub(crate) fn as_map(&self) -> &FlatOrderedMap<Key, Value> {
        &self.rows
    }

    super::delegate_methods! {
        to (rows);
        pub(crate) fn get(&self, key: &Key) -> Option<&Value>;

        pub(crate) fn contains_key(&self, key: &Key) -> bool;
        pub(crate) fn is_empty(&self) -> bool;
    }

    pub(crate) fn len(&self) -> usize {
        self.rows.len()
    }

    pub(crate) fn keys(&self) -> impl Iterator<Item = &Key> {
        self.rows.keys()
    }

    pub(crate) fn values(&self) -> impl Iterator<Item = &Value> {
        self.rows.values()
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = (&Key, &Value)> {
        self.rows.iter()
    }
}

impl<'rows, Key, Value> IntoIterator for &'rows RuntimeRows<Key, Value> {
    type Item = (&'rows Key, &'rows Value);
    type IntoIter = <&'rows FlatOrderedMap<Key, Value> as IntoIterator>::IntoIter;
    fn into_iter(self) -> Self::IntoIter {
        (&self.rows).into_iter()
    }
}

impl<Key, Value> std::borrow::Borrow<FlatOrderedMap<Key, Value>> for RuntimeRows<Key, Value> {
    fn borrow(&self) -> &FlatOrderedMap<Key, Value> {
        &self.rows
    }
}

const DENSE_PLACE_LIMIT: u64 = 65_536;

/// Dense O(1) slot table for frame-local `PlaceId -> Value` bindings with a
/// `FlatOrderedMap` overflow for synthetic `PlaceId`s above `DENSE_PLACE_LIMIT`,
/// preserving exact `EvaluationStorageLease` accounting and zero atomic RMWs.
const DENSE_PLACE_BITSET_SLOTS: usize = 256;

#[derive(Debug)]
pub(crate) struct DensePlaceRows<Value> {
    slots: Vec<Option<(PlaceId, Value)>>, // 0-based by `PlaceId - 1` up to `DENSE_PLACE_LIMIT`.
    overflow: FlatOrderedMap<PlaceId, Value>,
    dense_live_bits: [u64; 4], // Exact occupancy bitset for dense slots `0..256`; keeps range checks and small scans O(1).
    high_live_count: usize,    // Occupied entries at dense slot >= 256 or in `overflow`.
    live_count: usize,
    lease: Option<EvaluationStorageLease>,
    account: Option<LocalAccount>,
}

impl<Value> DensePlaceRows<Value> {
    pub(crate) fn new(account: Option<&EvaluationInvocationAccount>) -> Self {
        Self {
            slots: Vec::new(),
            overflow: FlatOrderedMap::new(),
            dense_live_bits: [0; 4],
            high_live_count: 0,
            live_count: 0,
            lease: None,
            account: LocalAccount::from_option(account),
        }
    }

    #[inline]
    pub(crate) fn new_local(account: Option<&LocalAccount>) -> Self {
        Self {
            slots: Vec::new(),
            overflow: FlatOrderedMap::new(),
            dense_live_bits: [0; 4],
            high_live_count: 0,
            live_count: 0,
            lease: None,
            account: account.cloned(),
        }
    }

    #[inline]
    fn mark_slot_live(&mut self, slot_index: usize) {
        if slot_index < DENSE_PLACE_BITSET_SLOTS {
            self.dense_live_bits[slot_index >> 6] |= 1u64 << (slot_index & 63);
        } else {
            self.high_live_count += 1;
        }
    }

    #[inline]
    fn mark_slot_vacant(&mut self, slot_index: usize) {
        if slot_index < DENSE_PLACE_BITSET_SLOTS {
            self.dense_live_bits[slot_index >> 6] &= !(1u64 << (slot_index & 63));
        } else {
            self.high_live_count -= 1;
        }
    }

    pub(crate) fn from_rows(
        account: Option<&EvaluationInvocationAccount>,
        rows: impl IntoIterator<Item = (PlaceId, Value)>,
    ) -> Result<Self, TerminalInterpretError> {
        let mut owned = Self::new(account);
        for (key, value) in rows {
            owned.insert(key, value)?;
        }
        Ok(owned)
    }

    pub(crate) fn from_rows_local(
        account: Option<&LocalAccount>,
        rows: impl IntoIterator<Item = (PlaceId, Value)>,
    ) -> Result<Self, TerminalInterpretError> {
        let mut owned = Self::new_local(account);
        for (key, value) in rows {
            owned.insert(key, value)?;
        }
        Ok(owned)
    }

    #[inline]
    fn dense_index(key: PlaceId) -> Option<usize> {
        let raw = key.get();
        if raw <= DENSE_PLACE_LIMIT {
            Some((raw - 1) as usize)
        } else {
            None
        }
    }

    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.live_count
    }

    #[inline]
    pub(crate) fn is_empty(&self) -> bool {
        self.live_count == 0
    }

    /// O(1) bitwise intersection against the dense occupancy bitset (`PlaceId 1..=256`).
    #[inline(always)]
    pub(crate) fn intersects_dense_mask(&self, mask: [u64; 4]) -> bool {
        ((self.dense_live_bits[0] & mask[0])
            | (self.dense_live_bits[1] & mask[1])
            | (self.dense_live_bits[2] & mask[2])
            | (self.dense_live_bits[3] & mask[3]))
            != 0
    }

    #[inline(always)]
    pub(crate) fn get(&self, key: &PlaceId) -> Option<&Value> {
        if let Some(slot_index) = Self::dense_index(*key) {
            self.slots
                .get(slot_index)
                .and_then(|slot| slot.as_ref().map(|(_, value)| value))
        } else {
            self.get_overflow_cold(key)
        }
    }

    #[cold]
    #[inline(never)]
    fn get_overflow_cold(&self, key: &PlaceId) -> Option<&Value> {
        self.overflow.get(key)
    }

    #[inline]
    pub(crate) fn get_mut(&mut self, key: &PlaceId) -> Option<&mut Value> {
        if let Some(slot_index) = Self::dense_index(*key) {
            self.slots
                .get_mut(slot_index)
                .and_then(|slot| slot.as_mut().map(|(_, value)| value))
        } else {
            self.overflow.get_mut(key)
        }
    }

    #[inline(always)]
    pub(crate) fn contains_key(&self, key: &PlaceId) -> bool {
        self.get(key).is_some()
    }

    /// Moves a single dense place to a vacant dense destination without
    /// cloning when storage accounting is inactive (`self.account.is_none()`).
    #[inline(always)]
    pub(crate) fn move_place_unaccounted(&mut self, source: PlaceId, destination: PlaceId) -> bool {
        if self.account.is_some() {
            return false;
        }
        let (Some(source_index), Some(destination_index)) =
            (Self::dense_index(source), Self::dense_index(destination))
        else {
            return false;
        };
        if source_index >= self.slots.len() {
            return false;
        }
        if destination_index < self.slots.len() && self.slots[destination_index].is_some() {
            return false;
        }
        let Some((_, value)) = self.slots[source_index].take() else {
            return false;
        };
        self.mark_slot_vacant(source_index);
        if destination_index >= self.slots.len() {
            self.slots.resize_with(destination_index + 1, || None);
        }
        self.slots[destination_index] = Some((destination, value));
        self.mark_slot_live(destination_index);
        true
    }

    #[inline]
    pub(crate) fn require(&self, key: &PlaceId) -> Result<&Value, TerminalInterpretError> {
        self.get(key).ok_or(malformed())
    }

    pub(crate) fn insert(
        &mut self,
        key: PlaceId,
        value: Value,
    ) -> Result<Option<Value>, TerminalInterpretError> {
        if let Some(slot_index) = Self::dense_index(key) {
            if slot_index < self.slots.len()
                && let Some((_, existing)) = &mut self.slots[slot_index]
            {
                return Ok(Some(std::mem::replace(existing, value)));
            }
            if self.account.is_some() {
                reserve_row(&mut self.lease, self.account.as_ref())?;
            }
            if slot_index >= self.slots.len() {
                self.slots.resize_with(slot_index + 1, || None);
            }
            self.slots[slot_index] = Some((key, value));
            self.mark_slot_live(slot_index);
            self.live_count += 1;
            Ok(None)
        } else {
            let lease = &mut self.lease;
            let account = self.account.as_ref();
            let live_count = &mut self.live_count;
            let high_live_count = &mut self.high_live_count;
            self.overflow.insert_with(
                key,
                value,
                |existing, value| Ok(Some(std::mem::replace(existing, value))),
                |value| Ok((value, None)),
                || {
                    reserve_row(lease, account)?;
                    *live_count += 1;
                    *high_live_count += 1;
                    Ok(())
                },
            )
        }
    }

    pub(crate) fn insert_funded(
        &mut self,
        key: PlaceId,
        value: Value,
        budget: &mut Option<EvaluationStorageLease>,
    ) -> Result<Option<Value>, TerminalInterpretError> {
        if let Some(slot_index) = Self::dense_index(key) {
            if slot_index < self.slots.len()
                && let Some((_, existing)) = &mut self.slots[slot_index]
            {
                return Ok(Some(std::mem::replace(existing, value)));
            }
            if self.account.is_some() {
                fund_cells_from_budget(&mut self.lease, self.account.as_ref(), budget, 1)?;
            }
            if slot_index >= self.slots.len() {
                self.slots.resize_with(slot_index + 1, || None);
            }
            self.slots[slot_index] = Some((key, value));
            self.mark_slot_live(slot_index);
            self.live_count += 1;
            Ok(None)
        } else {
            let lease = &mut self.lease;
            let account = self.account.as_ref();
            let live_count = &mut self.live_count;
            let high_live_count = &mut self.high_live_count;
            self.overflow.insert_with(
                key,
                value,
                |existing, value| Ok(Some(std::mem::replace(existing, value))),
                |value| Ok((value, None)),
                || {
                    fund_cells_from_budget(lease, account, budget, 1)?;
                    *live_count += 1;
                    *high_live_count += 1;
                    Ok(())
                },
            )
        }
    }

    pub(crate) fn insert_vacant(
        &mut self,
        key: PlaceId,
        value: Value,
    ) -> Result<&mut Value, TerminalInterpretError> {
        if let Some(slot_index) = Self::dense_index(key) {
            if slot_index < self.slots.len() && self.slots[slot_index].is_some() {
                return Err(malformed());
            }
            if self.account.is_some() {
                reserve_row(&mut self.lease, self.account.as_ref())?;
            }
            if slot_index >= self.slots.len() {
                self.slots.resize_with(slot_index + 1, || None);
            }
            self.mark_slot_live(slot_index);
            self.live_count += 1;
            Ok(&mut self.slots[slot_index].insert((key, value)).1)
        } else {
            let lease = &mut self.lease;
            let account = self.account.as_ref();
            let live_count = &mut self.live_count;
            let high_live_count = &mut self.high_live_count;
            self.overflow.insert_vacant(key, value, malformed, || {
                reserve_row(lease, account)?;
                *live_count += 1;
                *high_live_count += 1;
                Ok(())
            })
        }
    }

    fn retire_removed_rows(&mut self) {
        if let Some(lease) = &mut self.lease {
            lease.truncate_cells(u64::try_from(self.live_count).unwrap_or(u64::MAX));
        }
    }

    pub(crate) fn remove(&mut self, key: &PlaceId) -> Option<Value> {
        if let Some(slot_index) = Self::dense_index(*key) {
            let removed = self
                .slots
                .get_mut(slot_index)
                .and_then(|slot| slot.take().map(|(_, value)| value));
            if removed.is_some() {
                self.mark_slot_vacant(slot_index);
                self.live_count -= 1;
                self.retire_removed_rows();
            }
            removed
        } else {
            let removed = self.overflow.remove(key);
            if removed.is_some() {
                self.high_live_count -= 1;
                self.live_count -= 1;
                self.retire_removed_rows();
            }
            removed
        }
    }

    pub(crate) fn retain(&mut self, mut keep: impl FnMut(&PlaceId, &mut Value) -> bool) {
        if self.live_count == 0 {
            return;
        }
        let mut live_count = 0usize;
        let mut dense_live_bits = [0u64; 4];
        let mut high_live_count = 0usize;
        for (slot_index, slot) in self.slots.iter_mut().enumerate() {
            if let Some((place, value)) = slot.as_mut() {
                if keep(place, value) {
                    live_count += 1;
                    if slot_index < DENSE_PLACE_BITSET_SLOTS {
                        dense_live_bits[slot_index >> 6] |= 1u64 << (slot_index & 63);
                    } else {
                        high_live_count += 1;
                    }
                } else {
                    *slot = None;
                }
            }
        }
        self.overflow.retain(&mut keep);
        let overflow_len = self.overflow.len();
        live_count += overflow_len;
        high_live_count += overflow_len;
        self.dense_live_bits = dense_live_bits;
        self.high_live_count = high_live_count;
        self.live_count = live_count;
        self.retire_removed_rows();
    }

    #[inline]
    pub(crate) fn clear(&mut self) {
        if self.live_count == 0 {
            self.lease = None;
            return;
        }
        if self.high_live_count == 0 && self.live_count <= 4 {
            for (word_index, word) in self.dense_live_bits.iter_mut().enumerate() {
                let mut bits = *word;
                while bits != 0 {
                    let bit = bits.trailing_zeros() as usize;
                    self.slots[(word_index << 6) + bit] = None;
                    bits &= bits - 1;
                }
                *word = 0;
            }
            self.live_count = 0;
            self.lease = None;
            return;
        }
        self.slots.clear();
        self.overflow.clear();
        self.dense_live_bits = [0; 4];
        self.high_live_count = 0;
        self.live_count = 0;
        self.lease = None;
    }

    pub(crate) fn take(&mut self) -> Self {
        let empty = Self::new_local(self.account.as_ref());
        std::mem::replace(self, empty)
    }

    pub(crate) fn validate_append(&self, other: &Self) -> Result<(), TerminalInterpretError> {
        if other.live_count == 0 {
            return Ok(());
        }
        if !accounts_compatible(self.account.as_ref(), other.account.as_ref()) {
            return Err(TerminalInterpretError::Storage(
                EvaluationAccountingError::LeaseAccountMismatch,
            ));
        }
        Ok(())
    }

    pub(crate) fn append(&mut self, other: &mut Self) -> Result<(), TerminalInterpretError> {
        self.validate_append(other)?;
        if other.live_count == 0 {
            return Ok(());
        }
        match (&mut self.lease, &mut other.lease) {
            (Some(destination), Some(source)) => destination
                .absorb(source)
                .map_err(TerminalInterpretError::Storage)?,
            (None, Some(_)) | (None, None) => self.lease = other.lease.take(),
            (Some(_), None) => {}
        }
        if self.live_count == 0 {
            std::mem::swap(&mut self.slots, &mut other.slots);
            std::mem::swap(&mut self.overflow, &mut other.overflow);
            std::mem::swap(&mut self.dense_live_bits, &mut other.dense_live_bits);
            std::mem::swap(&mut self.high_live_count, &mut other.high_live_count);
            std::mem::swap(&mut self.live_count, &mut other.live_count);
            return Ok(());
        }
        if other.slots.len() > self.slots.len() {
            self.slots.resize_with(other.slots.len(), || None);
        }
        for (slot_index, incoming) in other.slots.drain(..).enumerate() {
            if let Some(entry) = incoming
                && self.slots[slot_index].replace(entry).is_none()
            {
                self.mark_slot_live(slot_index);
                self.live_count += 1;
            }
        }
        let prev_overflow = self.overflow.len();
        self.overflow.append(&mut other.overflow);
        let added_overflow = self.overflow.len() - prev_overflow;
        self.high_live_count += added_overflow;
        self.live_count += added_overflow;
        other.dense_live_bits = [0; 4];
        other.high_live_count = 0;
        other.live_count = 0;
        self.retire_removed_rows();
        Ok(())
    }

    #[inline(always)]
    fn bitset_range_has_any(&self, start: usize, end_inclusive: usize) -> bool {
        let clamped_end = end_inclusive.min(DENSE_PLACE_BITSET_SLOTS - 1);
        let first_word = start >> 6;
        let last_word = clamped_end >> 6;
        for (word_index, &bits) in self
            .dense_live_bits
            .iter()
            .enumerate()
            .take(last_word + 1)
            .skip(first_word)
        {
            if bits == 0 {
                continue;
            }
            let lo = if word_index == first_word {
                start & 63
            } else {
                0
            };
            let hi = if word_index == last_word {
                clamped_end & 63
            } else {
                63
            };
            let mask = (!0u64 << lo) & (!0u64 >> (63 - hi));
            if (bits & mask) != 0 {
                return true;
            }
        }
        false
    }

    #[inline(always)]
    pub(crate) fn range_has_any(&self, first: PlaceId, last: PlaceId) -> bool {
        if self.live_count == 0 || first > last {
            return false;
        }
        if first.get() <= DENSE_PLACE_LIMIT {
            let start = (first.get() - 1) as usize;
            let end_inclusive = (last.get().min(DENSE_PLACE_LIMIT) - 1) as usize;
            if start < DENSE_PLACE_BITSET_SLOTS && self.bitset_range_has_any(start, end_inclusive) {
                return true;
            }
            if self.high_live_count == 0 {
                return false;
            }
        }
        if self.high_live_count == 0 {
            return false;
        }
        self.range_has_any_high_cold(first, last)
    }

    #[cold]
    #[inline(never)]
    fn range_has_any_high_cold(&self, first: PlaceId, last: PlaceId) -> bool {
        if first.get() <= DENSE_PLACE_LIMIT {
            let start = (first.get() - 1) as usize;
            let end_inclusive = (last.get().min(DENSE_PLACE_LIMIT) - 1) as usize;
            let high_start = start.max(DENSE_PLACE_BITSET_SLOTS);
            if high_start <= end_inclusive && high_start < self.slots.len() {
                let clamped_end = end_inclusive.min(self.slots.len() - 1);
                if self.slots[high_start..=clamped_end]
                    .iter()
                    .any(Option::is_some)
                {
                    return true;
                }
            }
        }
        if last.get() > DENSE_PLACE_LIMIT && !self.overflow.is_empty() {
            return self.overflow.range(first..=last).next().is_some();
        }
        false
    }

    #[inline]
    pub(crate) fn all_live_values_match(&self, mut pred: impl FnMut(&Value) -> bool) -> bool {
        if self.live_count == 0 {
            return true;
        }
        for (word_index, &word) in self.dense_live_bits.iter().enumerate() {
            let mut bits = word;
            while bits != 0 {
                let bit = bits.trailing_zeros() as usize;
                let slot_index = (word_index << 6) + bit;
                if let Some((_, value)) = &self.slots[slot_index]
                    && !pred(value)
                {
                    return false;
                }
                bits &= bits - 1;
            }
        }
        if self.high_live_count > 0 {
            for slot in self.slots.iter().skip(DENSE_PLACE_BITSET_SLOTS) {
                if let Some((_, value)) = slot
                    && !pred(value)
                {
                    return false;
                }
            }
            for value in self.overflow.values() {
                if !pred(value) {
                    return false;
                }
            }
        }
        true
    }

    #[inline]
    pub(crate) fn all_live_matching_places_satisfy(
        &self,
        mut place_pred: impl FnMut(PlaceId) -> bool,
        mut value_pred: impl FnMut(&Value) -> bool,
    ) -> bool {
        if self.live_count == 0 {
            return true;
        }
        for (word_index, &word) in self.dense_live_bits.iter().enumerate() {
            let mut bits = word;
            while bits != 0 {
                let bit = bits.trailing_zeros() as usize;
                let slot_index = (word_index << 6) + bit;
                if let Some((place, value)) = &self.slots[slot_index]
                    && place_pred(*place)
                    && !value_pred(value)
                {
                    return false;
                }
                bits &= bits - 1;
            }
        }
        if self.high_live_count > 0 {
            for slot in self.slots.iter().skip(DENSE_PLACE_BITSET_SLOTS) {
                if let Some((place, value)) = slot
                    && place_pred(*place)
                    && !value_pred(value)
                {
                    return false;
                }
            }
            for (&place, value) in self.overflow.iter() {
                if place_pred(place) && !value_pred(value) {
                    return false;
                }
            }
        }
        true
    }

    #[inline]
    pub(crate) fn remove_live_places_where_unaccounted(
        &mut self,
        mut pred: impl FnMut(PlaceId) -> bool,
    ) {
        debug_assert!(self.account.is_none());
        if self.live_count == 0 {
            return;
        }
        for (word_index, word) in self.dense_live_bits.iter_mut().enumerate() {
            let mut bits = *word;
            while bits != 0 {
                let bit = bits.trailing_zeros() as usize;
                let slot_index = (word_index << 6) + bit;
                let should_remove = self.slots[slot_index]
                    .as_ref()
                    .is_some_and(|(place, _)| pred(*place));
                if should_remove {
                    self.slots[slot_index] = None;
                    *word &= !(1u64 << bit);
                    self.live_count -= 1;
                }
                bits &= bits - 1;
            }
        }
        if self.high_live_count > 0 {
            for slot in self.slots.iter_mut().skip(DENSE_PLACE_BITSET_SLOTS) {
                if slot.as_ref().is_some_and(|(place, _)| pred(*place)) {
                    *slot = None;
                    self.high_live_count -= 1;
                    self.live_count -= 1;
                }
            }
            if !self.overflow.is_empty() {
                let before = self.overflow.len();
                self.overflow.retain(|&place, _| !pred(place));
                let removed = before - self.overflow.len();
                self.high_live_count -= removed;
                self.live_count -= removed;
            }
        }
    }

    pub(crate) fn keys(&self) -> impl Iterator<Item = &PlaceId> {
        self.slots
            .iter()
            .filter_map(|slot| slot.as_ref().map(|(place, _)| place))
            .chain(self.overflow.keys())
    }

    pub(crate) fn values(&self) -> impl Iterator<Item = &Value> {
        self.slots
            .iter()
            .filter_map(|slot| slot.as_ref().map(|(_, value)| value))
            .chain(self.overflow.values())
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = (&PlaceId, &Value)> {
        self.slots
            .iter()
            .filter_map(|slot| slot.as_ref().map(|(place, value)| (place, value)))
            .chain(self.overflow.iter())
    }
}

impl<'rows, Value> IntoIterator for &'rows DensePlaceRows<Value> {
    type Item = (&'rows PlaceId, &'rows Value);
    type IntoIter = std::iter::Chain<
        std::iter::FilterMap<
            std::slice::Iter<'rows, Option<(PlaceId, Value)>>,
            fn(&'rows Option<(PlaceId, Value)>) -> Option<(&'rows PlaceId, &'rows Value)>,
        >,
        <&'rows FlatOrderedMap<PlaceId, Value> as IntoIterator>::IntoIter,
    >;

    fn into_iter(self) -> Self::IntoIter {
        fn entry_ref<V>(slot: &Option<(PlaceId, V)>) -> Option<(&PlaceId, &V)> {
            slot.as_ref().map(|(place, value)| (place, value))
        }
        self.slots
            .iter()
            .filter_map(
                entry_ref
                    as fn(
                        &'rows Option<(PlaceId, Value)>,
                    ) -> Option<(&'rows PlaceId, &'rows Value)>,
            )
            .chain(&self.overflow)
    }
}

#[cfg(test)]
mod tests {
    use super::{DensePlaceRows, RuntimeRows};
    use build_model::accounting::BuildEvaluationSponsor;
    use build_model::contracts::{
        BuildEvaluationSponsorLimits, EvaluationMeasurementIdentity,
        TerminalStorageScheduleIdentity,
    };
    use semantic_vocabulary::PlaceId;

    fn sponsor(cells: u64) -> BuildEvaluationSponsor {
        BuildEvaluationSponsor::new_with_measurement(
            BuildEvaluationSponsorLimits::new(100, 8, 2, 2, cells, 100, 100, 100).unwrap(),
            EvaluationMeasurementIdentity::TerminalPsi {
                work_schedule: terminal_work::WorkSchedule::CURRENT.identity(),
                storage_schedule: TerminalStorageScheduleIdentity::CURRENT,
            },
        )
        .unwrap()
    }

    #[test]
    fn dense_place_rows_track_accounting_and_overflow_identically() {
        let sponsor = sponsor(3);
        let account = sponsor
            .begin_invocation(sponsor.measurement(), 100)
            .unwrap();
        let low = PlaceId::new(4).unwrap();
        let high = PlaceId::new(70_000).unwrap();
        let extra = PlaceId::new(70_001).unwrap();
        let mut rows = DensePlaceRows::new(Some(&account));
        assert_eq!(rows.insert(low, 11u32).unwrap(), None);
        assert_eq!(rows.insert(low, 12).unwrap(), Some(11));
        assert_eq!(rows.insert(high, 21).unwrap(), None);
        assert_eq!(rows.insert(extra, 31).unwrap(), None);
        assert_eq!(sponsor.live_storage_cells(), 3);
        assert!(rows.insert(PlaceId::new(9).unwrap(), 41).is_err());
        assert!(rows.range_has_any(PlaceId::new(1).unwrap(), PlaceId::new(5).unwrap()));
        assert!(!rows.range_has_any(PlaceId::new(5).unwrap(), PlaceId::new(10).unwrap()));
        assert!(rows.range_has_any(high, extra));
        assert_eq!(
            rows.iter().map(|(k, v)| (*k, *v)).collect::<Vec<_>>(),
            vec![(low, 12), (high, 21), (extra, 31)]
        );
        assert_eq!(rows.remove(&low), Some(12));
        assert_eq!(rows.remove(&high), Some(21));
        assert_eq!(sponsor.live_storage_cells(), 1);
        drop(rows);
        assert_eq!(sponsor.live_storage_cells(), 0);
    }

    #[test]
    fn replacement_keeps_its_cell_and_refused_growth_keeps_the_table() {
        let sponsor = sponsor(1);
        let account = sponsor
            .begin_invocation(sponsor.measurement(), 100)
            .unwrap();
        let mut rows = RuntimeRows::new(Some(&account));
        assert_eq!(rows.insert(1u32, 7u32).unwrap(), None);
        assert_eq!(rows.insert(1, 8).unwrap(), Some(7));
        assert!(rows.insert(2, 9).is_err());
        assert_eq!(
            rows.iter()
                .map(|(key, value)| (*key, *value))
                .collect::<Vec<_>>(),
            [(1, 8)]
        );
        assert_eq!(sponsor.live_storage_cells(), 1);
        assert_eq!(rows.remove(&2), None);
        assert_eq!(sponsor.live_storage_cells(), 1);
        assert_eq!(rows.remove(&1), Some(8));
        assert_eq!(sponsor.live_storage_cells(), 0);
        rows.insert(3, 10).unwrap();
        drop(rows);
        assert_eq!(sponsor.live_storage_cells(), 0);
    }

    #[test]
    fn frame_transfer_keeps_both_the_reservation_and_the_next_frames_account() {
        let sponsor = sponsor(2);
        let account = sponsor
            .begin_invocation(sponsor.measurement(), 100)
            .unwrap();
        let mut active = RuntimeRows::from_rows(Some(&account), [(1u32, 7u32), (2, 8)]).unwrap();
        let mut saved = active.take();
        assert_eq!(sponsor.live_storage_cells(), 2);
        assert_eq!(active.len(), 0);
        assert!(active.insert(3, 9).is_err());
        saved.clear();
        active.insert(3, 9).unwrap();
        assert_eq!(sponsor.live_storage_cells(), 1);
        drop(active);
        assert_eq!(sponsor.live_storage_cells(), 0);
    }

    #[test]
    fn state_join_transfers_cells_and_retires_replaced_destinations_without_recharging() {
        let sponsor = sponsor(4);
        let account = sponsor
            .begin_invocation(sponsor.measurement(), 100)
            .unwrap();
        let mut active = RuntimeRows::from_rows(Some(&account), [(1u32, 7u32), (2, 8)]).unwrap();
        let mut staged = RuntimeRows::from_rows(Some(&account), [(2, 20), (3, 30)]).unwrap();
        assert_eq!(sponsor.live_storage_cells(), 4);
        active.append(&mut staged).unwrap();
        assert_eq!(active.get(&2), Some(&20));
        assert_eq!(active.len(), 3);
        assert_eq!(staged.len(), 0);
        assert_eq!(sponsor.live_storage_cells(), 3);
        staged.insert(4, 40).unwrap();
        assert_eq!(sponsor.live_storage_cells(), 4);
        drop(active);
        assert_eq!(sponsor.live_storage_cells(), 1);
        drop(staged);
        assert_eq!(sponsor.live_storage_cells(), 0);
        assert_eq!(
            account.snapshot().unwrap().record().peak_live_storage_cells,
            4
        );
    }

    #[test]
    fn copies_reserve_their_overlap_and_partial_construction_retires_rows() {
        for limit in [3, 4] {
            let sponsor = sponsor(limit);
            let account = sponsor
                .begin_invocation(sponsor.measurement(), 100)
                .unwrap();
            let rows = RuntimeRows::from_rows(Some(&account), [(1u32, 7u32), (2, 8)]).unwrap();
            let copy = RuntimeRows::from_rows(
                Some(&account),
                rows.iter().map(|(key, value)| (*key, *value)),
            );
            if limit == 3 {
                assert!(copy.is_err());
                assert_eq!(sponsor.live_storage_cells(), 2);
                assert!(RuntimeRows::from_rows(Some(&account), [(3, 9), (4, 10)]).is_err());
                assert_eq!(sponsor.live_storage_cells(), 2);
            } else {
                let mut copy = copy.unwrap();
                assert_eq!(sponsor.live_storage_cells(), 4);
                copy.insert(1, 99).unwrap();
                assert_eq!(rows.get(&1), Some(&7));
                assert_eq!(copy.get(&1), Some(&99));
                drop(copy);
                assert_eq!(sponsor.live_storage_cells(), 2);
            }
            drop(rows);
            assert_eq!(sponsor.live_storage_cells(), 0);
        }
    }

    #[test]
    fn sibling_invocations_share_limits_but_cannot_transfer_account_identity() {
        let sponsor = sponsor(2);
        let first = sponsor
            .begin_invocation(sponsor.measurement(), 100)
            .unwrap();
        let second = sponsor
            .begin_invocation(sponsor.measurement(), 100)
            .unwrap();
        let mut left = RuntimeRows::from_rows(Some(&first), [(1u32, 7u32)]).unwrap();
        let mut right = RuntimeRows::from_rows(Some(&second), [(2, 8)]).unwrap();
        assert!(left.insert(3, 9).is_err());
        assert!(left.append(&mut right).is_err());
        assert_eq!(left.get(&1), Some(&7));
        assert_eq!(right.get(&2), Some(&8));
        assert_eq!(sponsor.live_storage_cells(), 2);
        drop(left);
        assert_eq!(sponsor.live_storage_cells(), 1);
        right.insert(3, 9).unwrap();
        assert_eq!(sponsor.live_storage_cells(), 2);
        drop(right);
        assert_eq!(sponsor.live_storage_cells(), 0);
    }

    #[test]
    fn vacant_receiving_row_is_funded_before_mutation_and_never_replaces() {
        let sponsor = sponsor(1);
        let account = sponsor
            .begin_invocation(sponsor.measurement(), 100)
            .unwrap();
        let mut rows = RuntimeRows::new(Some(&account));
        let receiving = rows.insert_vacant(1u32, 7u32).unwrap();
        assert_eq!(sponsor.live_storage_cells(), 1);
        *receiving = 8;
        assert!(rows.insert_vacant(1, 99).is_err());
        assert!(rows.insert_vacant(2, 99).is_err());
        assert_eq!(rows.get(&1), Some(&8));
        assert_eq!(rows.get(&2), None);
        drop(rows);
        assert_eq!(sponsor.live_storage_cells(), 0);
    }

    #[test]
    fn range_removal_and_batch_removal_retire_storage_lease_accurately() {
        let sponsor = sponsor(6);
        let account = sponsor
            .begin_invocation(sponsor.measurement(), 100)
            .unwrap();
        let mut rows = RuntimeRows::from_rows(
            Some(&account),
            [(1u32, 10u32), (2, 20), (3, 30), (4, 40), (5, 50)],
        )
        .unwrap();
        assert_eq!(sponsor.live_storage_cells(), 5);

        rows.remove_matching_in_range(2u32..=4u32, |_, value| *value != 30);
        assert_eq!(sponsor.live_storage_cells(), 3);
        assert_eq!(rows.get(&1), Some(&10));
        assert_eq!(rows.get(&2), None);
        assert_eq!(rows.get(&3), Some(&30));
        assert_eq!(rows.get(&4), None);
        assert_eq!(rows.get(&5), Some(&50));

        for (_, value) in rows.range_mut(3u32..=5u32) {
            *value += 1;
        }
        assert_eq!(rows.get(&1), Some(&10));
        assert_eq!(rows.get(&3), Some(&31));
        assert_eq!(rows.get(&5), Some(&51));

        rows.remove_keys_batch(&[1, 5, 99]);
        assert_eq!(sponsor.live_storage_cells(), 1);
        assert_eq!(rows.get(&3), Some(&31));

        drop(rows);
        assert_eq!(sponsor.live_storage_cells(), 0);
    }

    #[test]
    fn extend_batch_reserves_once_and_preserves_lease_on_refusal() {
        let sponsor = sponsor(4);
        let account = sponsor
            .begin_invocation(sponsor.measurement(), 100)
            .unwrap();
        let mut rows = RuntimeRows::new(Some(&account));
        rows.extend_batch(vec![(1u32, 10u32), (2, 20)]).unwrap();
        assert_eq!(sponsor.live_storage_cells(), 2);
        rows.extend_batch(vec![(3, 30), (4, 40)]).unwrap();
        assert_eq!(sponsor.live_storage_cells(), 4);
        assert!(rows.extend_batch(vec![(5, 50), (6, 60)]).is_err());
        assert_eq!(sponsor.live_storage_cells(), 4);
        assert_eq!(rows.len(), 4);
        assert_eq!(rows.get(&1), Some(&10));
        assert_eq!(rows.get(&4), Some(&40));
        drop(rows);
        assert_eq!(sponsor.live_storage_cells(), 0);
    }

    #[test]
    fn extend_batch_is_transactional_when_unsorted_or_overlapping_hits_budget() {
        let sponsor = sponsor(3);
        let account = sponsor
            .begin_invocation(sponsor.measurement(), 100)
            .unwrap();
        let mut rows = RuntimeRows::from_rows(Some(&account), [(2u32, 20u32)]).unwrap();
        assert_eq!(sponsor.live_storage_cells(), 1);
        // Unsorted + overlapping batch requiring 3 new cells (1, 3, 4) exceeds
        // remaining budget of 2 cells and must leave existing rows unchanged.
        assert!(
            rows.extend_batch(vec![(4, 40), (2, 200), (1, 10), (3, 30)])
                .is_err()
        );
        assert_eq!(rows.len(), 1);
        assert_eq!(rows.get(&2), Some(&20));
        assert_eq!(sponsor.live_storage_cells(), 1);

        // Overlapping + duplicate-key batch needing only 2 new cells (1, 3)
        // succeeds with last-write-wins semantics.
        rows.extend_batch(vec![(3, 30), (2, 200), (1, 10), (2, 201)])
            .unwrap();
        assert_eq!(rows.len(), 3);
        assert_eq!(rows.get(&1), Some(&10));
        assert_eq!(rows.get(&2), Some(&201));
        assert_eq!(rows.get(&3), Some(&30));
        assert_eq!(sponsor.live_storage_cells(), 3);
    }
}
