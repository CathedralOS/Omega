// Dense register-slot storage for per-frame `ValueId -> TerminalScalarValue` bindings with exact `EvaluationStorageLease` accounting and slab recycling.

use crate::boundary::errors::TerminalInterpretError;
use crate::boundary::values::TerminalScalarValue;
use crate::storage::runtime_rows::LocalAccount;
use build_model::accounting::{EvaluationInvocationAccount, EvaluationStorageLease};
use build_model::contracts::EvaluationAccountingError;
use semantic_vocabulary::{ScalarSecrecy, ValueId};

const DENSE_LIMIT: u64 = 65_536;
// The stack grows with concurrent frames. Recycling keeps dense and sparse
// capacity together, but never holds a sponsor lease or account between uses.
pub(crate) type ScalarPool = arena::IdTable<ValueId, ScalarSlots>;

fn reserve_row(
    lease: &mut Option<EvaluationStorageLease>,
    account: Option<&LocalAccount>,
) -> Result<(), TerminalInterpretError> {
    if let Some(lease) = lease {
        lease.grow(1, 0).map_err(TerminalInterpretError::Storage)?;
    } else if let Some(account) = account {
        *lease = Some(
            account
                .reserve_storage(1, 0)
                .map_err(TerminalInterpretError::Storage)?,
        );
    }
    Ok(())
}

#[derive(Debug)]
pub(crate) struct ScalarSlots {
    slots: Vec<Option<TerminalScalarValue>>, // 0-based by `ValueId - 1` up to `DENSE_LIMIT`; replaces per-instruction `BTreeMap` probes with O(1) indexing.
    overflow: Vec<(ValueId, TerminalScalarValue)>, // Sorted by `ValueId` for synthetic IDs above `DENSE_LIMIT`.
    secret_slots: Vec<bool>, // Lazily allocated orthogonal secrecy flags for dense slots (empty for public-only frames).
    secret_overflow: Vec<ValueId>, // Secret overflow `ValueId`s (empty for public-only frames).
    live_count: usize, // Total occupied entries across `slots` and `overflow`; keeps `lease` truncation O(1).
    lease: Option<EvaluationStorageLease>,
    account: Option<LocalAccount>,
}

impl ScalarSlots {
    pub(crate) fn new(account: Option<&EvaluationInvocationAccount>) -> Self {
        Self {
            slots: Vec::new(),
            overflow: Vec::new(),
            secret_slots: Vec::new(),
            secret_overflow: Vec::new(),
            live_count: 0,
            lease: None,
            account: LocalAccount::from_option(account),
        }
    }

    #[inline]
    pub(crate) fn new_local(account: Option<&LocalAccount>) -> Self {
        Self {
            slots: Vec::new(),
            overflow: Vec::new(),
            secret_slots: Vec::new(),
            secret_overflow: Vec::new(),
            live_count: 0,
            lease: None,
            account: account.cloned(),
        }
    }

    #[inline]
    pub(crate) fn acquire(pool: &mut ScalarPool, account: Option<&LocalAccount>) -> Self {
        match pool.pop() {
            Some(mut values) => {
                values.account = account.cloned();
                values
            }
            None => Self::new_local(account),
        }
    }

    /// Clears all live scalar slots in place without releasing backing capacity
    /// or touching the slab pool. Caller must verify `account.is_none()`.
    #[inline]
    pub(crate) fn clear_in_place(&mut self) {
        debug_assert!(self.account.is_none());
        self.slots.clear();
        self.overflow.clear();
        self.secret_slots.clear();
        self.secret_overflow.clear();
        self.live_count = 0;
    }

    pub(crate) fn recycle_into(mut self, pool: &mut ScalarPool) {
        if self.slots.capacity() != 0 || self.overflow.capacity() != 0 {
            self.slots.clear();
            self.overflow.clear();
            self.secret_slots.clear();
            self.secret_overflow.clear();
            self.live_count = 0;
            self.lease = None;
            self.account = None;
            pool.push(self);
        }
    }

    // The frame is about to be retired. Its lease remains charged until
    // recycle_into drops it, just as for all other registers in that frame.
    pub(crate) fn take_return(&mut self, slot: usize) -> Option<TerminalScalarValue> {
        let value = self.slots.get_mut(slot)?.take()?;
        if let Some(flag) = self.secret_slots.get_mut(slot) {
            *flag = false;
        }
        self.live_count -= 1;
        Some(value)
    }

    #[inline]
    pub(crate) fn is_dense_secret(&self, slot_index: usize) -> bool {
        self.secret_slots.get(slot_index).copied().unwrap_or(false)
    }

    #[inline]
    pub(crate) fn is_secret(&self, key: ValueId) -> bool {
        if let Some(slot_index) = Self::dense_index(key) {
            self.is_dense_secret(slot_index)
        } else {
            self.secret_overflow.binary_search(&key).is_ok()
        }
    }

    #[inline]
    pub(crate) fn secrecy(&self, key: ValueId) -> ScalarSecrecy {
        if self.is_secret(key) {
            ScalarSecrecy::Secret
        } else {
            ScalarSecrecy::Public
        }
    }

    pub(crate) fn set_secrecy(&mut self, key: ValueId, secrecy: ScalarSecrecy) {
        if let Some(slot_index) = Self::dense_index(key) {
            if secrecy.is_secret() {
                if slot_index >= self.secret_slots.len() {
                    self.secret_slots.resize(slot_index + 1, false);
                }
                self.secret_slots[slot_index] = true;
            } else if let Some(flag) = self.secret_slots.get_mut(slot_index) {
                *flag = false;
            }
        } else if secrecy.is_secret() {
            if let Err(pos) = self.secret_overflow.binary_search(&key) {
                self.secret_overflow.insert(pos, key);
            }
        } else if let Ok(pos) = self.secret_overflow.binary_search(&key) {
            self.secret_overflow.remove(pos);
        }
    }

    #[inline]
    pub(crate) fn insert_with_secrecy(
        &mut self,
        key: ValueId,
        value: TerminalScalarValue,
        secrecy: ScalarSecrecy,
    ) -> Result<Option<TerminalScalarValue>, TerminalInterpretError> {
        let prev = self.insert(key, value)?;
        self.set_secrecy(key, secrecy);
        Ok(prev)
    }

    #[inline]
    pub(crate) fn dense_index(key: ValueId) -> Option<usize> {
        let raw = key.get();
        if raw <= DENSE_LIMIT {
            Some((raw - 1) as usize)
        } else {
            None
        }
    }

    #[inline]
    fn overflow_position(&self, key: ValueId) -> Option<usize> {
        let first = self.overflow.first()?;
        if key < first.0 {
            return None;
        }
        if key == first.0 {
            return Some(0);
        }
        let last_index = self.overflow.len() - 1;
        let last = &self.overflow[last_index];
        if key > last.0 {
            return None;
        }
        if key == last.0 {
            return Some(last_index);
        }
        if last_index <= 1 {
            return None;
        }
        if let Ok(offset) = usize::try_from(key.get() - first.0.get())
            && let Some((candidate, _)) = self.overflow.get(offset)
            && *candidate == key
        {
            return Some(offset);
        }
        self.overflow[1..last_index]
            .binary_search_by_key(&key, |(entry_key, _)| *entry_key)
            .ok()
            .map(|offset| offset + 1)
    }

    #[inline]
    fn search_overflow_below_last(&self, key: ValueId) -> Result<usize, usize> {
        let last_index = self.overflow.len() - 1;
        if last_index == 0 {
            return Err(0);
        }
        match self.overflow[0].0.cmp(&key) {
            std::cmp::Ordering::Equal => return Ok(0),
            std::cmp::Ordering::Greater => return Err(0),
            std::cmp::Ordering::Less => {}
        }
        if last_index <= 1 {
            return Err(1);
        }
        match self.overflow[1..last_index].binary_search_by_key(&key, |(entry_key, _)| *entry_key) {
            Ok(offset) => Ok(offset + 1),
            Err(offset) => Err(offset + 1),
        }
    }

    #[inline]
    pub(crate) fn get(&self, key: &ValueId) -> Option<&TerminalScalarValue> {
        if let Some(slot_index) = Self::dense_index(*key) {
            self.slots.get(slot_index).and_then(Option::as_ref)
        } else {
            self.overflow_position(*key)
                .map(|overflow_index| &self.overflow[overflow_index].1)
        }
    }

    #[inline(always)]
    pub(crate) fn get_dense(&self, slot_index: usize) -> Option<&TerminalScalarValue> {
        self.slots.get(slot_index).and_then(Option::as_ref)
    }

    #[inline]
    pub(crate) fn is_dense_occupied(&self, slot_index: usize) -> bool {
        self.slots.get(slot_index).is_some_and(Option::is_some)
    }

    /// Zero-drop in-place integer register overwrite when `slot_index` already
    /// holds an `Integer`; avoids 64-byte `Option<TerminalScalarValue>` moves
    /// and `WideInteger` drop-glue checks on hot arithmetic and field loads.
    #[inline(always)]
    pub(crate) fn set_dense_int_fast(
        &mut self,
        slot_index: usize,
        scalar_type: semantic_vocabulary::IntegerType,
        value: semantic_vocabulary::IntegerValue,
    ) -> Result<(), TerminalInterpretError> {
        if let Some(slot) = self.slots.get_mut(slot_index) {
            if let Some(TerminalScalarValue::Integer {
                scalar_type: existing_ty,
                value: existing_val,
            }) = slot
            {
                *existing_ty = scalar_type;
                *existing_val = value;
                return Ok(());
            }
            if slot.is_none() && self.account.is_none() {
                // `slot` was just proven `None`, so forgetting the replaced
                // `None` leaks nothing and avoids emitting a `drop_in_place` call.
                std::mem::forget(slot.replace(TerminalScalarValue::Integer { scalar_type, value }));
                self.live_count += 1;
                return Ok(());
            }
        }
        self.set_dense_discard_slow_int(slot_index, scalar_type, value)
    }

    #[cold]
    #[inline(never)]
    fn set_dense_discard_slow_int(
        &mut self,
        slot_index: usize,
        scalar_type: semantic_vocabulary::IntegerType,
        value: semantic_vocabulary::IntegerValue,
    ) -> Result<(), TerminalInterpretError> {
        self.set_dense_discard(
            slot_index,
            TerminalScalarValue::Integer { scalar_type, value },
        )
    }

    /// Zero-drop in-place boolean register overwrite (writes 2 bytes instead of 64).
    #[inline(always)]
    pub(crate) fn set_dense_bool_fast(
        &mut self,
        slot_index: usize,
        value: bool,
        width: semantic_vocabulary::BooleanWidth,
    ) -> Result<(), TerminalInterpretError> {
        if let Some(slot) = self.slots.get_mut(slot_index) {
            if let Some(TerminalScalarValue::BooleanBits(existing_val, existing_width)) = slot {
                *existing_val = value;
                *existing_width = width;
                return Ok(());
            }
            if slot.is_none() && self.account.is_none() {
                // `slot` was just proven `None`, so forgetting the replaced
                // `None` leaks nothing and avoids emitting a `drop_in_place` call.
                std::mem::forget(slot.replace(TerminalScalarValue::BooleanBits(value, width)));
                self.live_count += 1;
                return Ok(());
            }
        }
        self.set_dense_discard_slow_bool(slot_index, value, width)
    }

    #[cold]
    #[inline(never)]
    fn set_dense_discard_slow_bool(
        &mut self,
        slot_index: usize,
        value: bool,
        width: semantic_vocabulary::BooleanWidth,
    ) -> Result<(), TerminalInterpretError> {
        self.set_dense_discard(slot_index, TerminalScalarValue::BooleanBits(value, width))
    }

    /// Fast register write discarding any previous slot value. Keeps the common
    /// unaccounted in-bounds write inline and pushes resizing/accounting cold.
    #[inline(always)]
    pub(crate) fn set_dense_discard(
        &mut self,
        slot_index: usize,
        value: TerminalScalarValue,
    ) -> Result<(), TerminalInterpretError> {
        if slot_index < self.slots.len() {
            let entry = &mut self.slots[slot_index];
            if entry.is_some() {
                *entry = Some(value);
                return Ok(());
            }
            if self.account.is_none() {
                *entry = Some(value);
                self.live_count += 1;
                return Ok(());
            }
        } else if self.account.is_none() {
            return self.set_dense_discard_grow_unaccounted(slot_index, value);
        }
        self.set_dense_discard_accounted(slot_index, value)
    }

    #[cold]
    #[inline(never)]
    fn set_dense_discard_grow_unaccounted(
        &mut self,
        slot_index: usize,
        value: TerminalScalarValue,
    ) -> Result<(), TerminalInterpretError> {
        if slot_index > self.slots.len() {
            self.slots.resize(slot_index, None);
        }
        self.slots.push(Some(value));
        self.live_count += 1;
        Ok(())
    }

    #[cold]
    #[inline(never)]
    fn set_dense_discard_accounted(
        &mut self,
        slot_index: usize,
        value: TerminalScalarValue,
    ) -> Result<(), TerminalInterpretError> {
        let _ = self.set_dense(slot_index, value)?;
        Ok(())
    }

    #[inline]
    pub(crate) fn set_dense(
        &mut self,
        slot_index: usize,
        value: TerminalScalarValue,
    ) -> Result<Option<TerminalScalarValue>, TerminalInterpretError> {
        if slot_index < self.slots.len() {
            if let Some(existing) = &mut self.slots[slot_index] {
                return Ok(Some(std::mem::replace(existing, value)));
            }
            if self.account.is_some() {
                reserve_row(&mut self.lease, self.account.as_ref())?;
            }
            self.slots[slot_index] = Some(value);
            self.live_count += 1;
            return Ok(None);
        }
        if self.account.is_some() {
            reserve_row(&mut self.lease, self.account.as_ref())?;
        }
        if slot_index > self.slots.len() {
            self.slots.resize(slot_index, None);
        }
        self.slots.push(Some(value));
        self.live_count += 1;
        Ok(None)
    }

    #[inline]
    pub(crate) fn set_dense_funded(
        &mut self,
        slot_index: usize,
        value: TerminalScalarValue,
        budget: &mut Option<EvaluationStorageLease>,
    ) -> Result<Option<TerminalScalarValue>, TerminalInterpretError> {
        if slot_index < self.slots.len() {
            if let Some(existing) = &mut self.slots[slot_index] {
                return Ok(Some(std::mem::replace(existing, value)));
            }
            if self.account.is_some() {
                crate::storage::runtime_rows::fund_cells_from_budget(
                    &mut self.lease,
                    self.account.as_ref(),
                    budget,
                    1,
                )?;
            }
            self.slots[slot_index] = Some(value);
            self.live_count += 1;
            return Ok(None);
        }
        if self.account.is_some() {
            crate::storage::runtime_rows::fund_cells_from_budget(
                &mut self.lease,
                self.account.as_ref(),
                budget,
                1,
            )?;
        }
        if slot_index > self.slots.len() {
            self.slots.resize(slot_index, None);
        }
        self.slots.push(Some(value));
        self.live_count += 1;
        Ok(None)
    }

    #[inline]
    pub(crate) fn insert_vacant(
        &mut self,
        key: ValueId,
        value: TerminalScalarValue,
    ) -> Result<&mut TerminalScalarValue, TerminalInterpretError> {
        if let Some(slot_index) = Self::dense_index(key) {
            if slot_index < self.slots.len() && self.slots[slot_index].is_some() {
                return Err(crate::boundary::errors::malformed());
            }
            if self.account.is_some() {
                reserve_row(&mut self.lease, self.account.as_ref())?;
            }
            if slot_index >= self.slots.len() {
                self.slots.resize(slot_index + 1, None);
            }
            self.live_count += 1;
            Ok(self.slots[slot_index].insert(value))
        } else if !self.overflow.last().is_some_and(|(last, _)| *last >= key) {
            if self.account.is_some() {
                reserve_row(&mut self.lease, self.account.as_ref())?;
            }
            self.overflow.push((key, value));
            self.live_count += 1;
            Ok(&mut self.overflow.last_mut().expect("pushed entry").1)
        } else if self.overflow.last().is_some_and(|(last, _)| *last == key) {
            Err(crate::boundary::errors::malformed())
        } else {
            match self.search_overflow_below_last(key) {
                Ok(_) => Err(crate::boundary::errors::malformed()),
                Err(insert_index) => {
                    if self.account.is_some() {
                        reserve_row(&mut self.lease, self.account.as_ref())?;
                    }
                    self.overflow.insert(insert_index, (key, value));
                    self.live_count += 1;
                    Ok(&mut self.overflow[insert_index].1)
                }
            }
        }
    }

    #[inline]
    pub(crate) fn insert(
        &mut self,
        key: ValueId,
        value: TerminalScalarValue,
    ) -> Result<Option<TerminalScalarValue>, TerminalInterpretError> {
        if let Some(slot_index) = Self::dense_index(key) {
            self.set_dense(slot_index, value)
        } else if !self.overflow.last().is_some_and(|(last, _)| *last >= key) {
            if self.account.is_some() {
                reserve_row(&mut self.lease, self.account.as_ref())?;
            }
            self.overflow.push((key, value));
            self.live_count += 1;
            Ok(None)
        } else if let Some((last_key, last_value)) = self.overflow.last_mut()
            && *last_key == key
        {
            Ok(Some(std::mem::replace(last_value, value)))
        } else {
            match self.search_overflow_below_last(key) {
                Ok(insert_index) => Ok(Some(std::mem::replace(
                    &mut self.overflow[insert_index].1,
                    value,
                ))),
                Err(insert_index) => {
                    if self.account.is_some() {
                        reserve_row(&mut self.lease, self.account.as_ref())?;
                    }
                    self.overflow.insert(insert_index, (key, value));
                    self.live_count += 1;
                    Ok(None)
                }
            }
        }
    }

    fn retire_removed_rows(&mut self) {
        if let Some(lease) = &mut self.lease {
            lease.truncate_cells(u64::try_from(self.live_count).unwrap_or(u64::MAX));
        }
    }

    pub(crate) fn remove(&mut self, key: &ValueId) -> Option<TerminalScalarValue> {
        let removed = if let Some(slot_index) = Self::dense_index(*key) {
            if let Some(flag) = self.secret_slots.get_mut(slot_index) {
                *flag = false;
            }
            self.slots.get_mut(slot_index).and_then(Option::take)
        } else {
            if let Ok(pos) = self.secret_overflow.binary_search(key) {
                self.secret_overflow.remove(pos);
            }
            self.overflow_position(*key)
                .map(|overflow_index| self.overflow.remove(overflow_index).1)
        };
        if removed.is_some() {
            self.live_count -= 1;
            self.retire_removed_rows();
        }
        removed
    }

    pub(crate) fn append_sparse(
        &mut self,
        incoming: &mut SparseScalarBindings,
    ) -> Result<(), TerminalInterpretError> {
        if incoming.pairs.is_empty() {
            return Ok(());
        }
        let compatible = match (&self.account, &incoming.account) {
            (Some(left), Some(right)) => left.same_invocation(right),
            (None, None) => true,
            _ => false,
        };
        if !compatible {
            return Err(TerminalInterpretError::Storage(
                EvaluationAccountingError::LeaseAccountMismatch,
            ));
        }
        match (&mut self.lease, &mut incoming.lease) {
            (Some(destination), Some(source)) => destination
                .absorb(source)
                .map_err(TerminalInterpretError::Storage)?,
            (None, _) => self.lease = incoming.lease.take(),
            _ => {}
        }
        for (key, value, secrecy) in incoming.pairs.drain(..) {
            if let Some(slot_index) = Self::dense_index(key) {
                if slot_index >= self.slots.len() {
                    self.slots.resize(slot_index + 1, None);
                }
                if self.slots[slot_index].replace(value).is_none() {
                    self.live_count += 1;
                }
            } else if !self.overflow.last().is_some_and(|(last, _)| *last >= key) {
                self.overflow.push((key, value));
                self.live_count += 1;
            } else if let Some((last_key, last_value)) = self.overflow.last_mut()
                && *last_key == key
            {
                *last_value = value;
            } else {
                match self.search_overflow_below_last(key) {
                    Ok(position) => self.overflow[position].1 = value,
                    Err(position) => {
                        self.overflow.insert(position, (key, value));
                        self.live_count += 1;
                    }
                }
            }
            self.set_secrecy(key, secrecy);
        }
        self.retire_removed_rows();
        Ok(())
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = (ValueId, &TerminalScalarValue)> + '_ {
        let dense = self
            .slots
            .iter()
            .enumerate()
            .filter_map(|(slot_index, slot)| {
                let value = slot.as_ref()?;
                let id = ValueId::new(u64::try_from(slot_index + 1).ok()?)?;
                Some((id, value))
            });
        let overflow = self.overflow.iter().map(|(key, value)| (*key, value));
        dense.chain(overflow)
    }
}

/// Sparse scalar argument list for block transitions. Unlike `ScalarSlots`,
/// staging a few block parameters whose `ValueId`s sit high in a large machine
/// allocates only `O(parameters.len())` space instead of resizing a dense slab
/// up to the maximum `ValueId`, while preserving exact `EvaluationStorageLease`
/// pre-reservation before transactional commit.
#[derive(Debug, Default)]
pub(crate) struct SparseScalarBindings {
    pairs: Vec<(ValueId, TerminalScalarValue, ScalarSecrecy)>,
    lease: Option<EvaluationStorageLease>,
    account: Option<LocalAccount>,
}

impl SparseScalarBindings {
    pub(crate) fn prepare(&mut self, capacity: usize, account: Option<&LocalAccount>) {
        debug_assert!(self.pairs.is_empty() && self.lease.is_none());
        self.pairs.reserve(capacity);
        self.account = account.cloned();
    }

    pub(crate) fn recycle_into(self, scratch: &mut Self) {
        debug_assert!(self.pairs.is_empty());
        if self.pairs.capacity() > scratch.pairs.capacity() {
            scratch.pairs = self.pairs;
        }
    }

    pub(crate) fn push_with_secrecy(
        &mut self,
        key: ValueId,
        value: TerminalScalarValue,
        secrecy: ScalarSecrecy,
    ) -> Result<(), TerminalInterpretError> {
        if let Some((_, existing, existing_secrecy)) = self
            .pairs
            .iter_mut()
            .find(|(existing_key, _, _)| *existing_key == key)
        {
            *existing = value;
            *existing_secrecy = secrecy;
            return Ok(());
        }
        if self.account.is_some() {
            reserve_row(&mut self.lease, self.account.as_ref())?;
        }
        self.pairs.push((key, value, secrecy));
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn recycled_frames_keep_large_and_sparse_capacity_without_stale_values() {
        let mut pool = ScalarPool::default();
        let high = ValueId::new(u64::MAX).unwrap();
        for depth in 0..66 {
            let mut frame = ScalarSlots::new(None);
            let slot = if depth == 65 { 4096 } else { 0 };
            frame
                .set_dense(
                    slot,
                    TerminalScalarValue::BooleanBits(true, semantic_vocabulary::BooleanWidth::BYTE),
                )
                .unwrap();
            frame
                .insert(
                    high,
                    TerminalScalarValue::BooleanBits(
                        false,
                        semantic_vocabulary::BooleanWidth::BYTE,
                    ),
                )
                .unwrap();
            frame.recycle_into(&mut pool);
        }
        assert_eq!(pool.len(), 66);
        let mut reused = ScalarSlots::acquire(&mut pool, None);
        assert!(reused.slots.capacity() > 4096);
        assert!(reused.overflow.capacity() > 0);
        assert_eq!(reused.iter().count(), 0);
        assert!(reused.get(&high).is_none());
        assert!(reused.get_dense(4096).is_none());
        reused
            .insert(
                high,
                TerminalScalarValue::BooleanBits(true, semantic_vocabulary::BooleanWidth::BYTE),
            )
            .unwrap();
        assert_eq!(
            reused.get(&high),
            Some(&TerminalScalarValue::BooleanBits(
                true,
                semantic_vocabulary::BooleanWidth::BYTE
            ))
        );
    }
}
