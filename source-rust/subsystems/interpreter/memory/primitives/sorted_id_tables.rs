// Flat sorted-slice map and set (`SortedIdMap`, `SortedIdSet`) for small dense-ID collections in interpreter frames and boundary supplies, avoiding heap allocation on empty frames and per-node tree overhead on frame clones.

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct SortedIdMap<K, V> {
    rows: Vec<(K, V)>, // Strictly ascending by key with no duplicates.
}

impl<K, V> Default for SortedIdMap<K, V> {
    fn default() -> Self {
        Self { rows: Vec::new() }
    }
}

impl<K: Ord, V> SortedIdMap<K, V> {
    pub(crate) const fn new() -> Self {
        Self { rows: Vec::new() }
    }

    pub(crate) fn from_sorted_unique(rows: Vec<(K, V)>) -> Self {
        debug_assert!(rows.windows(2).all(|pair| pair[0].0 < pair[1].0));
        Self { rows }
    }

    pub(crate) fn extend_unique_batch(&mut self, mut entries: Vec<(K, V)>) -> Result<(), K> {
        if entries.is_empty() {
            return Ok(());
        }
        if entries.len() > 1 && !entries.windows(2).all(|pair| pair[0].0 < pair[1].0) {
            entries.sort_by(|left, right| left.0.cmp(&right.0));
            if let Some(dup_index) = entries.windows(2).position(|pair| pair[0].0 == pair[1].0) {
                return Err(entries.swap_remove(dup_index).0);
            }
        }
        if self.rows.is_empty() {
            self.rows = entries;
            return Ok(());
        }
        if self.rows[self.rows.len() - 1].0 < entries[0].0 {
            self.rows.extend(entries);
            return Ok(());
        }
        let mut left_index = 0usize;
        let mut right_index = 0usize;
        while left_index < self.rows.len() && right_index < entries.len() {
            match self.rows[left_index].0.cmp(&entries[right_index].0) {
                std::cmp::Ordering::Less => left_index += 1,
                std::cmp::Ordering::Greater => right_index += 1,
                std::cmp::Ordering::Equal => {
                    return Err(entries.swap_remove(right_index).0);
                }
            }
        }
        let existing = std::mem::take(&mut self.rows);
        let mut merged = Vec::with_capacity(existing.len() + entries.len());
        let mut left_iter = existing.into_iter().peekable();
        let mut right_iter = entries.into_iter().peekable();
        loop {
            match (left_iter.peek(), right_iter.peek()) {
                (Some(left), Some(right)) => {
                    if left.0 < right.0 {
                        merged.push(left_iter.next().expect("peeked left"));
                    } else {
                        merged.push(right_iter.next().expect("peeked right"));
                    }
                }
                (Some(_), None) => {
                    merged.extend(left_iter);
                    break;
                }
                (None, Some(_)) => {
                    merged.extend(right_iter);
                    break;
                }
                (None, None) => break,
            }
        }
        self.rows = merged;
        Ok(())
    }

    pub(crate) fn len(&self) -> usize {
        self.rows.len()
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    pub(crate) fn clear(&mut self) {
        self.rows.clear();
    }

    #[inline]
    fn position(&self, key: &K) -> Option<usize> {
        let first = self.rows.first()?;
        match key.cmp(&first.0) {
            std::cmp::Ordering::Less => return None,
            std::cmp::Ordering::Equal => return Some(0),
            std::cmp::Ordering::Greater => {}
        }
        let last_index = self.rows.len() - 1;
        if last_index == 0 {
            return None;
        }
        match key.cmp(&self.rows[last_index].0) {
            std::cmp::Ordering::Greater => return None,
            std::cmp::Ordering::Equal => return Some(last_index),
            std::cmp::Ordering::Less => {}
        }
        if last_index <= 1 {
            return None;
        }
        self.rows[1..last_index]
            .binary_search_by(|(entry_key, _)| entry_key.cmp(key))
            .ok()
            .map(|offset| offset + 1)
    }

    #[inline]
    fn search_below_last(&self, key: &K) -> Result<usize, usize> {
        let last_index = self.rows.len() - 1;
        if last_index == 0 {
            return Err(0);
        }
        match self.rows[0].0.cmp(key) {
            std::cmp::Ordering::Equal => return Ok(0),
            std::cmp::Ordering::Greater => return Err(0),
            std::cmp::Ordering::Less => {}
        }
        if last_index <= 1 {
            return Err(1);
        }
        match self.rows[1..last_index].binary_search_by(|(entry_key, _)| entry_key.cmp(key)) {
            Ok(offset) => Ok(offset + 1),
            Err(offset) => Err(offset + 1),
        }
    }

    pub(crate) fn get(&self, key: &K) -> Option<&V> {
        let index = self.position(key)?;
        Some(&self.rows[index].1)
    }

    pub(crate) fn get_mut(&mut self, key: &K) -> Option<&mut V> {
        let index = self.position(key)?;
        Some(&mut self.rows[index].1)
    }

    pub(crate) fn contains_key(&self, key: &K) -> bool {
        self.position(key).is_some()
    }

    pub(crate) fn insert(&mut self, key: K, value: V) -> Option<V> {
        if let Some((last_key, last_value)) = self.rows.last_mut() {
            match key.cmp(last_key) {
                std::cmp::Ordering::Greater => {
                    self.rows.push((key, value));
                    return None;
                }
                std::cmp::Ordering::Equal => {
                    return Some(std::mem::replace(last_value, value));
                }
                std::cmp::Ordering::Less => {}
            }
        } else {
            self.rows.push((key, value));
            return None;
        }
        match self.search_below_last(&key) {
            Ok(index) => Some(std::mem::replace(&mut self.rows[index].1, value)),
            Err(index) => {
                self.rows.push((key, value));
                self.rows[index..].rotate_right(1);
                None
            }
        }
    }

    pub(crate) fn or_insert(&mut self, key: K, value: V) -> &mut V {
        if let Some((last_key, _)) = self.rows.last() {
            match key.cmp(last_key) {
                std::cmp::Ordering::Greater => {
                    self.rows.push((key, value));
                    return &mut self.rows.last_mut().expect("pushed entry").1;
                }
                std::cmp::Ordering::Equal => {
                    return &mut self.rows.last_mut().expect("non-empty rows").1;
                }
                std::cmp::Ordering::Less => {}
            }
        } else {
            self.rows.push((key, value));
            return &mut self.rows.last_mut().expect("pushed entry").1;
        }
        match self.search_below_last(&key) {
            Ok(index) => &mut self.rows[index].1,
            Err(index) => {
                self.rows.push((key, value));
                self.rows[index..].rotate_right(1);
                &mut self.rows[index].1
            }
        }
    }

    pub(crate) fn remove(&mut self, key: &K) -> Option<V> {
        let index = self.position(key)?;
        Some(self.rows.remove(index).1)
    }

    pub(crate) fn retain(&mut self, mut keep: impl FnMut(&K, &mut V) -> bool) {
        self.rows
            .retain_mut(|(entry_key, entry_value)| keep(entry_key, entry_value));
    }

    pub(crate) fn keys(&self) -> std::iter::Map<std::slice::Iter<'_, (K, V)>, fn(&(K, V)) -> &K> {
        self.rows.iter().map(|(entry_key, _)| entry_key)
    }

    pub(crate) fn values(&self) -> std::iter::Map<std::slice::Iter<'_, (K, V)>, fn(&(K, V)) -> &V> {
        self.rows.iter().map(|(_, entry_value)| entry_value)
    }

    pub(crate) fn iter(
        &self,
    ) -> std::iter::Map<std::slice::Iter<'_, (K, V)>, fn(&(K, V)) -> (&K, &V)> {
        self.rows
            .iter()
            .map(|(entry_key, entry_value)| (entry_key, entry_value))
    }
}

impl<K: Ord, V> std::ops::Index<&K> for SortedIdMap<K, V> {
    type Output = V;

    fn index(&self, key: &K) -> &Self::Output {
        self.get(key).expect("no entry found for key")
    }
}

fn compact_sorted_map_keep_last<K: PartialEq, V>(rows: &mut Vec<(K, V)>) {
    if rows.len() <= 1 {
        return;
    }
    let mut write_index = 0usize;
    for read_index in 0..rows.len() {
        if read_index + 1 < rows.len() && rows[read_index].0 == rows[read_index + 1].0 {
            continue;
        }
        if write_index != read_index {
            rows.swap(write_index, read_index);
        }
        write_index += 1;
    }
    rows.truncate(write_index);
}

impl<K: Ord, V> FromIterator<(K, V)> for SortedIdMap<K, V> {
    fn from_iter<T: IntoIterator<Item = (K, V)>>(iter: T) -> Self {
        let mut rows: Vec<(K, V)> = iter.into_iter().collect();
        if rows.len() > 1 && !rows.windows(2).all(|pair| pair[0].0 < pair[1].0) {
            // Stable sort preserves insertion order among equal keys so in-place
            // compaction retains the last value for each key, matching repeated `insert`.
            rows.sort_by(|left, right| left.0.cmp(&right.0));
            compact_sorted_map_keep_last(&mut rows);
        }
        Self { rows }
    }
}

impl<K: Ord, V> Extend<(K, V)> for SortedIdMap<K, V> {
    fn extend<T: IntoIterator<Item = (K, V)>>(&mut self, iter: T) {
        if self.rows.is_empty() {
            *self = iter.into_iter().collect();
            return;
        }
        let mut needs_sort = false;
        let iter = iter.into_iter();
        self.rows.reserve(iter.size_hint().0);
        for (key, value) in iter {
            if !needs_sort && self.rows.last().is_some_and(|(last, _)| *last >= key) {
                needs_sort = true;
            }
            self.rows.push((key, value));
        }
        if needs_sort {
            self.rows.sort_by(|left, right| left.0.cmp(&right.0));
            compact_sorted_map_keep_last(&mut self.rows);
        }
    }
}

impl<K, V> IntoIterator for SortedIdMap<K, V> {
    type Item = (K, V);
    type IntoIter = std::vec::IntoIter<(K, V)>;

    fn into_iter(self) -> Self::IntoIter {
        self.rows.into_iter()
    }
}

impl<'a, K, V> IntoIterator for &'a SortedIdMap<K, V> {
    type Item = (&'a K, &'a V);
    type IntoIter = std::iter::Map<std::slice::Iter<'a, (K, V)>, fn(&'a (K, V)) -> (&'a K, &'a V)>;

    fn into_iter(self) -> Self::IntoIter {
        self.rows
            .iter()
            .map(|(entry_key, entry_value)| (entry_key, entry_value))
    }
}

impl<K: Ord, V, const N: usize> From<[(K, V); N]> for SortedIdMap<K, V> {
    fn from(items: [(K, V); N]) -> Self {
        items.into_iter().collect()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct SortedIdSet<K> {
    rows: Vec<K>, // Strictly ascending with no duplicates.
}

impl<K> Default for SortedIdSet<K> {
    fn default() -> Self {
        Self { rows: Vec::new() }
    }
}

impl<K: Ord> SortedIdSet<K> {
    pub(crate) const fn new() -> Self {
        Self { rows: Vec::new() }
    }

    pub(crate) fn len(&self) -> usize {
        self.rows.len()
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    #[inline]
    fn position(&self, key: &K) -> Option<usize> {
        let first = self.rows.first()?;
        match key.cmp(first) {
            std::cmp::Ordering::Less => return None,
            std::cmp::Ordering::Equal => return Some(0),
            std::cmp::Ordering::Greater => {}
        }
        let last_index = self.rows.len() - 1;
        if last_index == 0 {
            return None;
        }
        match key.cmp(&self.rows[last_index]) {
            std::cmp::Ordering::Greater => return None,
            std::cmp::Ordering::Equal => return Some(last_index),
            std::cmp::Ordering::Less => {}
        }
        if last_index <= 1 {
            return None;
        }
        self.rows[1..last_index]
            .binary_search(key)
            .ok()
            .map(|offset| offset + 1)
    }

    pub(crate) fn contains(&self, key: &K) -> bool {
        self.position(key).is_some()
    }

    pub(crate) fn insert(&mut self, key: K) -> bool {
        if let Some(last) = self.rows.last() {
            match key.cmp(last) {
                std::cmp::Ordering::Greater => {
                    self.rows.push(key);
                    return true;
                }
                std::cmp::Ordering::Equal => return false,
                std::cmp::Ordering::Less => {}
            }
        } else {
            self.rows.push(key);
            return true;
        }
        let last_index = self.rows.len() - 1;
        if last_index == 0 {
            self.rows.push(key);
            self.rows.rotate_right(1);
            return true;
        }
        match self.rows[0].cmp(&key) {
            std::cmp::Ordering::Equal => return false,
            std::cmp::Ordering::Greater => {
                self.rows.push(key);
                self.rows.rotate_right(1);
                return true;
            }
            std::cmp::Ordering::Less => {}
        }
        if last_index <= 1 {
            self.rows.push(key);
            self.rows[1..].rotate_right(1);
            return true;
        }
        match self.rows[1..last_index].binary_search(&key) {
            Ok(_) => false,
            Err(offset) => {
                let insert_at = offset + 1;
                self.rows.push(key);
                self.rows[insert_at..].rotate_right(1);
                true
            }
        }
    }

    pub(crate) fn remove(&mut self, key: &K) -> bool {
        let Some(index) = self.position(key) else {
            return false;
        };
        self.rows.remove(index);
        true
    }

    pub(crate) fn retain(&mut self, keep: impl FnMut(&K) -> bool) {
        self.rows.retain(keep);
    }

    pub(crate) fn iter(&self) -> std::slice::Iter<'_, K> {
        self.rows.iter()
    }

    pub(crate) fn as_slice(&self) -> &[K] {
        &self.rows
    }

    pub(crate) fn remove_at(&mut self, index: usize) -> K {
        self.rows.remove(index)
    }

    pub(crate) fn remove_range(&mut self, range: std::ops::Range<usize>) {
        self.rows.drain(range);
    }

    pub(crate) fn range<R: std::ops::RangeBounds<K>>(&self, bounds: R) -> std::slice::Iter<'_, K> {
        use std::ops::Bound;
        if self.rows.is_empty() {
            return [].iter();
        }
        let start = match bounds.start_bound() {
            Bound::Unbounded => 0,
            Bound::Included(key) => partition_point_sorted(&self.rows, |row| row < key),
            Bound::Excluded(key) => partition_point_sorted(&self.rows, |row| row <= key),
        };
        if start >= self.rows.len() {
            return [].iter();
        }
        let end = match bounds.end_bound() {
            Bound::Unbounded => self.rows.len(),
            Bound::Included(key) => {
                start + partition_point_sorted(&self.rows[start..], |row| row <= key)
            }
            Bound::Excluded(key) => {
                start + partition_point_sorted(&self.rows[start..], |row| row < key)
            }
        };
        if start >= end {
            [].iter()
        } else {
            self.rows[start..end].iter()
        }
    }
}

#[inline]
fn partition_point_sorted<T>(rows: &[T], mut predicate: impl FnMut(&T) -> bool) -> usize {
    let Some(first) = rows.first() else {
        return 0;
    };
    if !predicate(first) {
        return 0;
    }
    let last_index = rows.len() - 1;
    if predicate(&rows[last_index]) {
        return rows.len();
    }
    if last_index <= 1 {
        return 1;
    }
    1 + rows[1..last_index].partition_point(predicate)
}

impl<K: Ord> Extend<K> for SortedIdSet<K> {
    fn extend<T: IntoIterator<Item = K>>(&mut self, iter: T) {
        if self.rows.is_empty() {
            *self = iter.into_iter().collect();
            return;
        }
        let mut needs_sort = false;
        let iter = iter.into_iter();
        self.rows.reserve(iter.size_hint().0);
        for key in iter {
            if !needs_sort && self.rows.last().is_some_and(|last| *last >= key) {
                needs_sort = true;
            }
            self.rows.push(key);
        }
        if needs_sort {
            self.rows.sort_unstable();
            self.rows.dedup();
        }
    }
}

impl<K: Ord, const N: usize> From<[K; N]> for SortedIdSet<K> {
    fn from(items: [K; N]) -> Self {
        items.into_iter().collect()
    }
}

impl<K> IntoIterator for SortedIdSet<K> {
    type Item = K;
    type IntoIter = std::vec::IntoIter<K>;

    fn into_iter(self) -> Self::IntoIter {
        self.rows.into_iter()
    }
}

impl<K: Ord> FromIterator<K> for SortedIdSet<K> {
    fn from_iter<T: IntoIterator<Item = K>>(iter: T) -> Self {
        let mut rows: Vec<K> = iter.into_iter().collect();
        if rows.len() > 1 && !rows.windows(2).all(|pair| pair[0] < pair[1]) {
            if !rows.is_sorted() {
                rows.sort_unstable();
            }
            rows.dedup();
        }
        Self { rows }
    }
}

impl<'a, K> IntoIterator for &'a SortedIdSet<K> {
    type Item = &'a K;
    type IntoIter = std::slice::Iter<'a, K>;

    fn into_iter(self) -> Self::IntoIter {
        self.rows.iter()
    }
}

#[cfg(test)]
mod tests {
    use super::{SortedIdMap, SortedIdSet};

    #[test]
    fn sorted_id_map_preserves_order_and_overwrites() {
        let mut map = SortedIdMap::new();
        assert!(map.is_empty());
        assert_eq!(map.insert(3u32, "c"), None);
        assert_eq!(map.insert(1u32, "a"), None);
        assert_eq!(map.insert(2u32, "b"), None);
        assert_eq!(map.insert(2u32, "B"), Some("b"));
        assert_eq!(map.get(&2), Some(&"B"));
        if let Some(value) = map.get_mut(&2) {
            *value = "B2";
        }
        assert_eq!(map.get(&2), Some(&"B2"));
        assert_eq!(*map.or_insert(2, "ignored"), "B2");
        assert_eq!(*map.or_insert(4, "d"), "d");
        let keys: Vec<_> = map.keys().copied().collect();
        assert_eq!(keys, vec![1, 2, 3, 4]);
        assert_eq!(map.remove(&2), Some("B2"));
        assert!(!map.contains_key(&2));
        map.retain(|&k, _| k != 3);
        assert_eq!(map.len(), 2);
        map.clear();
        assert!(map.is_empty());

        let mut extended: SortedIdMap<u32, &str> =
            [(3, "c1"), (1, "a"), (3, "c2")].into_iter().collect();
        assert_eq!(extended.get(&3), Some(&"c2"));
        extended.extend([(2, "b"), (3, "c3"), (0, "z")]);
        assert_eq!(
            extended.into_iter().collect::<Vec<_>>(),
            vec![(0, "z"), (1, "a"), (2, "b"), (3, "c3")]
        );
    }

    #[test]
    fn sorted_id_set_deduplicates_in_sorted_order() {
        let mut set: SortedIdSet<u32> = [5, 2, 5, 1].into_iter().collect();
        assert!(!set.insert(2));
        assert!(set.insert(3));
        assert!(set.contains(&3));
        let values: Vec<_> = (&set).into_iter().copied().collect();
        assert_eq!(values, vec![1, 2, 3, 5]);
        let tail: Vec<_> = set.range(2..).copied().collect();
        assert_eq!(tail, vec![2, 3, 5]);
        let mid: Vec<_> = set.range(2..5).copied().collect();
        assert_eq!(mid, vec![2, 3]);
        set.extend([4, 2, 0]);
        assert_eq!(
            set.iter().copied().collect::<Vec<_>>(),
            vec![0, 1, 2, 3, 4, 5]
        );
        set.retain(|&value| value % 2 == 0);
        assert_eq!(set, SortedIdSet::from([4, 0, 2]));
        assert_eq!(set.into_iter().collect::<Vec<_>>(), vec![0, 2, 4]);
    }
}
