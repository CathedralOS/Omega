// Wraps `BTreeMap` with exact `EvaluationStorageLease` cell accounting so every inserted row reserves a cell and removals release it.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use build_model::accounting::{EvaluationInvocationAccount, EvaluationStorageLease};
use build_model::contracts::EvaluationAccountingError;
use std::collections::{BTreeMap, btree_map};

fn reserve_row(
    lease: &mut Option<EvaluationStorageLease>,
    account: Option<&EvaluationInvocationAccount>,
) -> Result<(), TerminalInterpretError> {
    reserve_rows(lease, account, 1)
}

fn reserve_rows(
    lease: &mut Option<EvaluationStorageLease>,
    account: Option<&EvaluationInvocationAccount>,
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
    account: Option<&EvaluationInvocationAccount>,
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

#[derive(Debug)]
pub(crate) struct RuntimeRows<Key, Value> {
    rows: BTreeMap<Key, Value>,
    lease: Option<EvaluationStorageLease>, // Always sized to `rows.len()` cells when `account` is `Some`.
    account: Option<EvaluationInvocationAccount>, // Checked for invocation identity before `append` absorbs another table's lease.
}

impl<Key: Ord, Value> RuntimeRows<Key, Value> {
    pub(crate) fn new(account: Option<&EvaluationInvocationAccount>) -> Self {
        Self {
            rows: BTreeMap::new(),
            lease: None,
            account: account.cloned(),
        }
    }

    pub(crate) const fn new_detached() -> Self {
        Self {
            rows: BTreeMap::new(),
            lease: None,
            account: None,
        }
    }

    #[inline]
    pub(crate) fn attach_account(&mut self, account: Option<&EvaluationInvocationAccount>) {
        if self.account.is_none()
            && let Some(account) = account
        {
            self.account = Some(account.clone());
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

    pub(crate) fn insert(
        &mut self,
        key: Key,
        value: Value,
    ) -> Result<Option<Value>, TerminalInterpretError> {
        match self.rows.entry(key) {
            btree_map::Entry::Occupied(mut entry) => Ok(Some(entry.insert(value))),
            btree_map::Entry::Vacant(entry) => {
                reserve_row(&mut self.lease, self.account.as_ref())?;
                entry.insert(value);
                Ok(None)
            }
        }
    }

    pub(crate) fn insert_funded(
        &mut self,
        key: Key,
        value: Value,
        budget: &mut Option<EvaluationStorageLease>,
    ) -> Result<Option<Value>, TerminalInterpretError> {
        match self.rows.entry(key) {
            btree_map::Entry::Occupied(mut entry) => Ok(Some(entry.insert(value))),
            btree_map::Entry::Vacant(entry) => {
                fund_cells_from_budget(&mut self.lease, self.account.as_ref(), budget, 1)?;
                entry.insert(value);
                Ok(None)
            }
        }
    }

    pub(crate) fn insert_with<Arg, R>(
        &mut self,
        key: Key,
        arg: Arg,
        on_occupied: impl FnOnce(&mut Value, Arg) -> Result<R, TerminalInterpretError>,
        on_vacant: impl FnOnce(Arg) -> Result<(Value, R), TerminalInterpretError>,
    ) -> Result<R, TerminalInterpretError> {
        match self.rows.entry(key) {
            btree_map::Entry::Occupied(mut entry) => on_occupied(entry.get_mut(), arg),
            btree_map::Entry::Vacant(entry) => {
                let (value, result) = on_vacant(arg)?;
                reserve_row(&mut self.lease, self.account.as_ref())?;
                entry.insert(value);
                Ok(result)
            }
        }
    }

    /// Bulk-insert a batch of entries, reserving storage cells once and using
    /// `BTreeMap`'s sorted bottom-up builder when keys are strictly ascending
    /// and disjoint from existing rows.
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
        let mut strictly_ascending = batch.windows(2).all(|pair| pair[0].0 < pair[1].0);
        if !strictly_ascending && self.rows.is_empty() {
            batch.sort_by(|left, right| left.0.cmp(&right.0));
            strictly_ascending = batch.windows(2).all(|pair| pair[0].0 < pair[1].0);
        }
        if strictly_ascending {
            if self.rows.is_empty() {
                reserve_rows(&mut self.lease, self.account.as_ref(), batch.len())?;
                self.rows = batch.into_iter().collect();
                return Ok(());
            }
            if self
                .rows
                .last_key_value()
                .is_some_and(|(last, _)| *last < batch[0].0)
            {
                reserve_rows(&mut self.lease, self.account.as_ref(), batch.len())?;
                let mut tail: BTreeMap<Key, Value> = batch.into_iter().collect();
                self.rows.append(&mut tail);
                return Ok(());
            }
        }
        let mut dedup = BTreeMap::new();
        for (key, value) in batch {
            dedup.insert(key, value);
        }
        let new_count = dedup
            .keys()
            .filter(|key| !self.rows.contains_key(key))
            .count();
        reserve_rows(&mut self.lease, self.account.as_ref(), new_count)?;
        self.rows.extend(dedup);
        Ok(())
    }

    pub(crate) fn insert_vacant(
        &mut self,
        key: Key,
        value: Value,
    ) -> Result<&mut Value, TerminalInterpretError> {
        let btree_map::Entry::Vacant(entry) = self.rows.entry(key) else {
            return Err(malformed());
        };
        reserve_row(&mut self.lease, self.account.as_ref())?;
        Ok(entry.insert(value))
    }

    fn retire_removed_rows(&mut self) {
        if let Some(lease) = &mut self.lease {
            lease.truncate_cells(u64::try_from(self.rows.len()).unwrap_or(u64::MAX));
        }
    }

    pub(crate) fn remove(&mut self, key: &Key) -> Option<Value> {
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
        mut should_remove: impl FnMut(&Key, &mut Value) -> bool,
    ) where
        Range: std::ops::RangeBounds<Key>,
    {
        if self.rows.is_empty() {
            return;
        }
        let mut removed_any = false;
        for _ in self
            .rows
            .extract_if(range, |key, value| should_remove(key, value))
        {
            removed_any = true;
        }
        if removed_any {
            self.retire_removed_rows();
        }
    }

    pub(crate) fn range_mut<Range>(&mut self, range: Range) -> btree_map::RangeMut<'_, Key, Value>
    where
        Range: std::ops::RangeBounds<Key>,
    {
        self.rows.range_mut(range)
    }

    pub(crate) fn clear(&mut self) {
        self.rows.clear();
        self.lease = None;
    }

    pub(crate) fn retain(&mut self, keep: impl FnMut(&Key, &mut Value) -> bool) {
        self.rows.retain(keep);
        self.retire_removed_rows();
    }

    pub(crate) fn take(&mut self) -> Self {
        let empty = Self::new(self.account.as_ref());
        std::mem::replace(self, empty)
    }

    pub(crate) fn validate_append(&self, other: &Self) -> Result<(), TerminalInterpretError> {
        if other.rows.is_empty() {
            return Ok(());
        }
        let compatible = match (&self.account, &other.account) {
            (Some(left), Some(right)) => left.same_invocation(right),
            (None, None) => true,
            _ => false,
        };
        if !compatible {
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
            (None, _) => self.lease = other.lease.take(),
            _ => {}
        }
        if self.rows.is_empty() {
            std::mem::swap(&mut self.rows, &mut other.rows);
        } else {
            self.rows.append(&mut other.rows);
        }
        self.retire_removed_rows();
        Ok(())
    }

    pub(crate) fn pop_first(&mut self) -> Option<(Key, Value)> {
        let entry = self.rows.pop_first();
        if entry.is_some() {
            self.retire_removed_rows();
        }
        entry
    }

    pub(crate) fn require(&self, key: &Key) -> Result<&Value, TerminalInterpretError> {
        self.get(key).ok_or(malformed())
    }

    pub(crate) fn account(&self) -> Option<&EvaluationInvocationAccount> {
        self.account.as_ref()
    }

    pub(crate) fn as_map(&self) -> &BTreeMap<Key, Value> {
        &self.rows
    }

    super::delegate_methods! {
        to (rows);
        pub(crate) fn get(&self, key: &Key) -> Option<&Value>;
        pub(crate) fn get_mut(&mut self, key: &Key) -> Option<&mut Value>;
        pub(crate) fn contains_key(&self, key: &Key) -> bool;
        pub(crate) fn len(&self) -> usize;
        pub(crate) fn is_empty(&self) -> bool;
        pub(crate) fn keys(&self) -> btree_map::Keys<'_, Key, Value>;
        pub(crate) fn values(&self) -> btree_map::Values<'_, Key, Value>;
        pub(crate) fn iter(&self) -> btree_map::Iter<'_, Key, Value>;
    }
}

impl<'rows, Key, Value> IntoIterator for &'rows RuntimeRows<Key, Value> {
    type Item = (&'rows Key, &'rows Value);
    type IntoIter = btree_map::Iter<'rows, Key, Value>;
    fn into_iter(self) -> Self::IntoIter {
        self.rows.iter()
    }
}

impl<Key, Value> std::borrow::Borrow<BTreeMap<Key, Value>> for RuntimeRows<Key, Value> {
    fn borrow(&self) -> &BTreeMap<Key, Value> {
        &self.rows
    }
}

#[cfg(test)]
mod tests {
    use super::RuntimeRows;
    use build_model::accounting::BuildEvaluationSponsor;
    use build_model::contracts::{
        BuildEvaluationSponsorLimits, EvaluationMeasurementIdentity,
        TerminalStorageScheduleIdentity,
    };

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
