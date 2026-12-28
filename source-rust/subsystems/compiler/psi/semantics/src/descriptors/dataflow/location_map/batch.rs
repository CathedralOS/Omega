use super::*;

/// Only unordered batches need a stable sort. Compact equal runs in the same buffer.
pub(in crate::descriptors::dataflow) fn sort_and_dedup_last_wins<Value>(
    entries: &mut Vec<(DescriptorLocation, Value)>,
) {
    let Some(first_repeat_or_inversion) =
        entries.windows(2).position(|pair| pair[0].0 >= pair[1].0)
    else {
        return;
    };
    if !entries[first_repeat_or_inversion..].is_sorted_by(|earlier, later| earlier.0 <= later.0) {
        entries.sort_by(|left, right| left.0.cmp(&right.0));
    }
    // dedup_by passes the row it would discard first.
    entries.dedup_by(|later, earlier| {
        if later.0 != earlier.0 {
            return false;
        }
        std::mem::swap(earlier, later);
        true
    });
}

pub(in crate::descriptors::dataflow) fn merge_sorted_owned<Value>(
    mut existing: Vec<(DescriptorLocation, Value)>,
    incoming: impl ExactSizeIterator<Item = (DescriptorLocation, Value)>,
) -> Vec<(DescriptorLocation, Value)> {
    let mut incoming = incoming.peekable();
    let Some((first, _)) = incoming.peek() else {
        return existing;
    };
    if !existing.last().is_some_and(|(last, _)| last >= first) {
        existing.extend(incoming);
        return existing;
    }
    let mut merged = Vec::with_capacity(existing.len() + incoming.len());
    let mut existing = existing.into_iter().peekable();
    while let (Some(previous), Some((key, _))) = (existing.peek(), incoming.peek()) {
        match previous.0.cmp(key) {
            Ordering::Less => merged.push(existing.next().expect("peeked")),
            Ordering::Greater => merged.push(incoming.next().expect("peeked")),
            Ordering::Equal => {
                existing.next();
                merged.push(incoming.next().expect("peeked"));
            }
        }
    }
    merged.extend(existing);
    merged.extend(incoming);
    merged
}

impl<Value: Clone + PartialEq> Extend<(DescriptorLocation, Value)> for LocationMap<Value> {
    fn extend<Items: IntoIterator<Item = (DescriptorLocation, Value)>>(&mut self, items: Items) {
        let mut entries: Vec<(DescriptorLocation, Value)> = items.into_iter().collect();
        if entries.len() <= 4 {
            for (location, value) in entries {
                self.insert(location, value);
            }
            return;
        }
        sort_and_dedup_last_wins(&mut entries);
        self.extend_sorted(entries);
    }
}

impl<Value: Clone + PartialEq> FromIterator<(DescriptorLocation, Value)> for LocationMap<Value> {
    fn from_iter<Items: IntoIterator<Item = (DescriptorLocation, Value)>>(items: Items) -> Self {
        Self::from_entries(items.into_iter().collect(), None)
    }
}

impl<Value: Clone + PartialEq, const COUNT: usize> From<[(DescriptorLocation, Value); COUNT]>
    for LocationMap<Value>
{
    fn from(items: [(DescriptorLocation, Value); COUNT]) -> Self {
        items.into_iter().collect()
    }
}

impl<Value: Clone + PartialEq> LocationMap<Value> {
    pub(in crate::descriptors::dataflow) fn from_entries(
        mut entries: Vec<(DescriptorLocation, Value)>,
        unknown: Option<Value>,
    ) -> Self {
        sort_and_dedup_last_wins(&mut entries);
        let (inventory, ids) = Inventory::build(entries, unknown);
        Self::from_inventory(inventory, ids)
    }

    /// Initial storage has many unknown slots. Keep those rows as IDs while
    /// sorting so each location does not need room for a full origin set.
    pub(in crate::descriptors::dataflow) fn from_indexed_entries(
        mut entries: Vec<(DescriptorLocation, ValueId)>,
        values: Vec<Value>,
        unknown: Value,
    ) -> Self {
        sort_and_dedup_last_wins(&mut entries);
        let (keys, ids) = entries.into_iter().unzip();
        Self::from_inventory(Inventory::new(keys, values, Some(unknown)), ids)
    }

    fn from_inventory(inventory: Inventory<Value>, ids: Vec<ValueId>) -> Self {
        let len = ids.len();
        Self {
            snapshot: Some(Arc::new(Snapshot {
                tables: Arc::new(Tables::new(Arc::new(inventory))),
                dense: DenseValues::new(ids),
                extra: Vec::new(),
                len,
            })),
        }
    }

    /// The entry cache owns only the inventory. Do not retain the solver's
    /// temporary values or newly discovered paths through that cache.
    pub(in crate::descriptors::dataflow) fn start_analysis(&mut self) {
        if let Some(snapshot) = self.snapshot.as_mut().map(Arc::make_mut) {
            assert!(snapshot.extra.is_empty());
            snapshot.tables = Arc::new(Tables::new(Arc::clone(&snapshot.tables.inventory)));
        }
    }

    pub(in crate::descriptors::dataflow) fn insert(
        &mut self,
        location: DescriptorLocation,
        value: Value,
    ) -> bool {
        self.write(location, value, false).1.inserted_root
    }

    pub(in crate::descriptors::dataflow) fn write(
        &mut self,
        location: DescriptorLocation,
        value: Value,
        replace: bool,
    ) -> (LocationId, SubtreeChange) {
        if self.snapshot.is_none() {
            *self = Self::from_entries(vec![(location, value)], None);
            let change = SubtreeChange {
                inserted_root: true,
                removed_descendants: false,
            };
            return (LocationId(0), change);
        }
        let snapshot = self.snapshot.as_mut().expect("initialized map");
        let (id, previous) = snapshot
            .lookup(location.root, |path| path.cmp(&location.path))
            .unwrap_or_else(|| (snapshot.tables.intern_extra(location), ValueId::ABSENT));
        let removed_descendants = replace && Arc::make_mut(snapshot).remove_descendants(id);
        let inserted_root = previous == ValueId::ABSENT;
        if inserted_root || snapshot.tables.value(previous) != &value {
            let snapshot = Arc::make_mut(snapshot);
            snapshot.put(id, snapshot.tables.store(value));
        }
        let change = SubtreeChange {
            inserted_root,
            removed_descendants,
        };
        (id, change)
    }

    pub(in crate::descriptors::dataflow) fn remove(
        &mut self,
        location: &DescriptorLocation,
    ) -> bool {
        let Some(snapshot) = &mut self.snapshot else {
            return false;
        };
        let Some((id, value)) = snapshot.lookup(location.root, |path| path.cmp(&location.path))
        else {
            return false;
        };
        if value == ValueId::ABSENT {
            return false;
        }
        Arc::make_mut(snapshot).put(id, ValueId::ABSENT);
        true
    }

    pub(in crate::descriptors::dataflow) fn retain_for_roots(
        &mut self,
        roots: &[PlaceId],
        mut keep: impl FnMut(&DescriptorLocation, &Value) -> bool,
    ) {
        let Some(snapshot) = &mut self.snapshot else {
            return;
        };
        let mut sorted;
        let roots = if roots.windows(2).all(|pair| pair[0] < pair[1]) {
            roots
        } else {
            sorted = roots.to_vec();
            sorted.sort_unstable();
            sorted.dedup();
            &sorted
        };
        let mut removed = Vec::new();
        for &root in roots {
            for (id, value) in snapshot.rows(Some((root, &[]))) {
                let key = snapshot.tables.key(id);
                if key.root != root {
                    break;
                }
                if !keep(key, snapshot.tables.value(value)) {
                    removed.push(id);
                }
            }
        }
        if removed.is_empty() {
            return;
        }
        let snapshot = Arc::make_mut(snapshot);
        for id in removed {
            snapshot.put(id, ValueId::ABSENT);
        }
    }

    pub(in crate::descriptors::dataflow) fn retain(
        &mut self,
        mut keep: impl FnMut(&DescriptorLocation, &Value) -> bool,
    ) {
        let Some(snapshot) = &mut self.snapshot else {
            return;
        };
        let removed: Vec<_> = snapshot
            .rows(None)
            .filter_map(|(id, value)| {
                (!keep(snapshot.tables.key(id), snapshot.tables.value(value))).then_some(id)
            })
            .collect();
        if removed.is_empty() {
            return;
        }
        let snapshot = Arc::make_mut(snapshot);
        for id in removed {
            snapshot.put(id, ValueId::ABSENT);
        }
    }

    pub(in crate::descriptors::dataflow) fn intersect_with(
        &self,
        other: &Self,
        mut merge: impl FnMut(&Value, &Value) -> Value,
    ) -> Self {
        let mut result = self.clone();
        result.retain(|key, _| other.get(key).is_some());
        for (key, left) in self.iter() {
            if let Some(right) = other.get(key)
                && left != right
            {
                result.insert(key.clone(), merge(left, right));
            }
        }
        result
    }

    pub(in crate::descriptors::dataflow) fn extend_sorted(
        &mut self,
        entries: Vec<(DescriptorLocation, Value)>,
    ) {
        if self.snapshot.is_none() && !entries.is_empty() {
            *self = Self::from_entries(entries, None);
        } else {
            for (key, value) in entries {
                self.insert(key, value);
            }
        }
    }

    #[cfg(test)]
    pub(in crate::descriptors::dataflow) fn replace_subtrees_sorted(
        &mut self,
        entries: Vec<(DescriptorLocation, Value)>,
    ) {
        for (key, value) in entries {
            self.replace_subtree(key, value);
        }
    }

    #[cfg(test)]
    pub(in crate::descriptors::dataflow) fn replace_subtree(
        &mut self,
        key: DescriptorLocation,
        value: Value,
    ) -> SubtreeChange {
        self.write(key, value, true).1
    }
}

impl<Value> Snapshot<Value> {
    fn remove_descendants(&mut self, id: LocationId) -> bool {
        let key = self.tables.key(id);
        let range = self.tables.inventory.range(key.root);
        let start = range.start
            + self.tables.inventory.keys[range.clone()]
                .partition_point(|candidate| candidate.path <= key.path);
        let mut removed = 0;
        for index in start..range.end {
            if !key.contains(&self.tables.inventory.keys[index]) {
                break;
            }
            if self.dense.get(index) != ValueId::ABSENT {
                self.dense.set(index, ValueId::ABSENT);
                removed += 1;
            }
        }
        let first = self
            .extra
            .partition_point(|&(candidate, _)| self.tables.key(candidate) <= key);
        let count = self.extra[first..]
            .partition_point(|&(candidate, _)| key.contains(self.tables.key(candidate)));
        self.extra.drain(first..first + count);
        self.len -= removed + count;
        removed + count > 0
    }
}
