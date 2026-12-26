// Compact dense-prefix plus sorted-tail index mapping SSA `ValueId`s to row slots.

use semantic_vocabulary::ValueId;

/// Index sorted, unique SSA definitions. Keep sparse IDs in the original rows
/// and spend at most eight 16-bit handles per row on direct lookup.
#[derive(Default)]
pub(super) struct ValueSlots {
    handles: std::sync::Arc<[u16]>,
}

impl ValueSlots {
    pub(super) fn new<Row>(rows: &[Row], value_of: impl Fn(&Row) -> ValueId) -> Self {
        let limit = rows.len().saturating_mul(8).min(u16::MAX as usize) as u64;
        let dense_count = rows.partition_point(|row| value_of(row).get() <= limit);
        let dense = &rows[..dense_count];
        let Some(last) = dense.last() else {
            return Self::default();
        };
        let mut handles = vec![0; value_of(last).get() as usize];
        for (slot, row) in dense.iter().enumerate() {
            // IDs start at one, so the slot handle cannot exceed the ID.
            handles[value_of(row).get() as usize - 1] = (slot + 1) as u16;
        }
        Self {
            handles: std::sync::Arc::from(handles),
        }
    }

    #[inline]
    pub(super) fn lookup<Row>(
        &self,
        value: ValueId,
        rows: &[Row],
        value_of: impl Fn(&Row) -> ValueId,
    ) -> Option<usize> {
        let offset = value.get() - 1;
        if offset < self.handles.len() as u64 {
            return self.handles[offset as usize]
                .checked_sub(1)
                .map(usize::from);
        }
        // The last handle is the number of rows covered by the index.
        let dense_count = self.handles.last().copied().unwrap_or(0) as usize;
        rows[dense_count..]
            .binary_search_by_key(&value, value_of)
            .ok()
            .map(|slot| dense_count + slot)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sparse_values_do_not_expand_the_dense_prefix() {
        let values =
            [1, 3, 65_535, 65_536, (1 << 32) + 1, u64::MAX].map(|raw| ValueId::new(raw).unwrap());
        let slots = ValueSlots::new(&values, |value| *value);
        assert_eq!(&*slots.handles, &[1, 0, 2]);
        for (slot, &value) in values.iter().enumerate() {
            assert_eq!(slots.lookup(value, &values, |entry| *entry), Some(slot));
        }
        for raw in [2, 4, 65_534, (1 << 32) + 3] {
            let missing = ValueId::new(raw).unwrap();
            assert_eq!(slots.lookup(missing, &values, |entry| *entry), None);
        }
        let sparse = &values[2..];
        let slots = ValueSlots::new(sparse, |value| *value);
        assert!(slots.handles.is_empty());
        assert_eq!(slots.lookup(sparse[0], sparse, |entry| *entry), Some(0));
    }

    #[test]
    fn last_dense_handle_does_not_wrap_to_zero() {
        let values: Vec<_> = (1..=65_536).map(|raw| ValueId::new(raw).unwrap()).collect();
        let slots = ValueSlots::new(&values, |value| *value);
        assert_eq!(slots.handles.last(), Some(&u16::MAX));
        for slot in [65_534, 65_535] {
            assert_eq!(
                slots.lookup(values[slot], &values, |entry| *entry),
                Some(slot)
            );
        }
    }
}
