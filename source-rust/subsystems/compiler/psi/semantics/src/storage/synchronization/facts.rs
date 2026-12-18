// Flat sorted key-value storage (`Facts`) for visited IR coordinates, plus the
// copy-on-write paged `BranchFacts` layer in `branches.rs` for control-flow forks.
//
// We store rows in a single sorted `Vec<(K, V)>` rather than indexing by raw ID
// so sparse external identities still cost one row without allocating gaps.
// Because IR walks usually insert keys in ascending order, `find` checks the
// tail and head before binary-searching the interior, keeping monotonic inserts
// O(1) while preserving O(log N) random lookup.

mod branches;
pub(super) use branches::BranchFacts;

#[derive(Clone)]
pub(super) struct Facts<K, V>(Vec<(K, V)>);

impl<K, V> Default for Facts<K, V> {
    fn default() -> Self {
        Self(Vec::new())
    }
}

impl<K: Ord, V> Facts<K, V> {
    fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    fn find(&self, key: &K) -> Result<usize, usize> {
        let Some((last_key, _)) = self.0.last() else {
            return Err(0);
        };
        let last_index = self.0.len() - 1;
        // Fast-path tail and head comparisons so monotonic IR-ID appends never
        // touch the binary search loop.
        match last_key.cmp(key) {
            std::cmp::Ordering::Less => return Err(self.0.len()),
            std::cmp::Ordering::Equal => return Ok(last_index),
            std::cmp::Ordering::Greater => {}
        }
        match key.cmp(&self.0[0].0) {
            std::cmp::Ordering::Less => return Err(0),
            std::cmp::Ordering::Equal => return Ok(0),
            std::cmp::Ordering::Greater => {}
        }
        if last_index <= 1 {
            return Err(1);
        }
        match self.0[1..last_index].binary_search_by(|row| row.0.cmp(key)) {
            Ok(slot) => Ok(1 + slot),
            Err(slot) => Err(1 + slot),
        }
    }

    pub fn get(&self, key: &K) -> Option<&V> {
        let position = self.find(key).ok()?;
        Some(&self.0[position].1)
    }

    pub fn get_mut(&mut self, key: &K) -> Option<&mut V> {
        let index = self.find(key).ok()?;
        Some(&mut self.0[index].1)
    }

    pub fn entries(&self) -> impl Iterator<Item = (&K, &V)> {
        self.0.iter().map(|(key, value)| (key, value))
    }

    pub fn clear(&mut self) {
        self.0.clear();
    }

    pub(super) fn as_slice(&self) -> &[(K, V)] {
        &self.0
    }

    pub(super) fn rows_mut(&mut self) -> &mut Vec<(K, V)> {
        &mut self.0
    }

    pub fn insert(&mut self, key: K, value: V) -> Option<V> {
        match self.find(&key) {
            Ok(i) => Some(std::mem::replace(&mut self.0[i].1, value)),
            Err(i) if i == self.0.len() => {
                self.0.push((key, value));
                None
            }
            Err(i) => {
                self.0.insert(i, (key, value));
                None
            }
        }
    }

    pub fn get_or_insert_with(&mut self, key: K, create: impl FnOnce() -> V) -> &mut V {
        let index = match self.find(&key) {
            Ok(index) => index,
            Err(index) if index == self.0.len() => {
                self.0.push((key, create()));
                index
            }
            Err(index) => {
                self.0.insert(index, (key, create()));
                index
            }
        };
        &mut self.0[index].1
    }

    pub fn retain(&mut self, mut keep: impl FnMut(&K, &mut V) -> bool) {
        self.0.retain_mut(|(key, value)| keep(key, value));
    }

    pub fn remove(&mut self, key: &K) -> Option<V> {
        let i = self.find(key).ok()?;
        Some(self.0.remove(i).1)
    }
}

impl<K: Ord, V> FromIterator<(K, V)> for Facts<K, V> {
    fn from_iter<I: IntoIterator<Item = (K, V)>>(rows: I) -> Self {
        let mut ordered: Vec<_> = rows.into_iter().collect();
        if ordered.len() > 1 && !ordered.is_sorted_by(|a, b| a.0 <= b.0) {
            ordered.sort_unstable_by(|a, b| a.0.cmp(&b.0));
        }
        Self(ordered)
    }
}
