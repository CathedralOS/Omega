// Dense numeric-keyed tables (`IdTable`) and bounded-density bitsets (`IdSet`)
// parameterized over caller-defined `NumericId` types.

use std::marker::PhantomData;

pub trait NumericId: Copy + Eq + Ord + std::hash::Hash {
    fn new(raw: u64) -> Option<Self>;
    fn get(self) -> u64;
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct IdTable<Id, T> {
    first: u64,     // Numeric identity of `values[0]`; defaults to `1` when empty.
    values: Vec<T>, // Contiguous values for `first..first + values.len()`.
    identity: PhantomData<Id>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NonDenseIdentities {
    pub expected: u64,
    pub found: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IdTableBuildError {
    RepeatedOrUnordered { previous: u64, found: u64 },
    SpanOverflow,
    SpanLimit { span: u64, maximum: usize },
    AllocationFailed,
}

impl<Id: NumericId, T> IdTable<Id, T> {
    pub fn from_rows(rows: impl IntoIterator<Item = (Id, T)>) -> Result<Self, NonDenseIdentities> {
        let mut rows = rows.into_iter();
        let Some((first, value)) = rows.next() else {
            return Ok(Self::default());
        };
        let first = first.get();
        let mut values = Vec::with_capacity(rows.size_hint().0.saturating_add(1));
        values.push(value);
        let mut expected = first.checked_add(1);
        for (identity, value) in rows {
            if expected != Some(identity.get()) {
                return Err(NonDenseIdentities {
                    expected: expected.unwrap_or(u64::MAX),
                    found: identity.get(),
                });
            }
            values.push(value);
            expected = expected.and_then(|next| next.checked_add(1));
        }
        Ok(Self {
            first,
            values,
            identity: PhantomData,
        })
    }

    pub fn from_rows_with_gaps(
        rows: impl IntoIterator<Item = (Id, T)>,
        maximum_span: usize,
    ) -> Result<Self, IdTableBuildError>
    where
        T: Default,
    {
        let mut rows = rows.into_iter();
        let Some((first, value)) = rows.next() else {
            return Ok(Self::default());
        };
        let first = first.get();
        if maximum_span == 0 {
            return Err(IdTableBuildError::SpanLimit {
                span: 1,
                maximum: maximum_span,
            });
        }
        let mut values = Vec::new();
        let initial_hint = rows.size_hint().0.saturating_add(1).min(maximum_span);
        values
            .try_reserve(initial_hint)
            .map_err(|_| IdTableBuildError::AllocationFailed)?;
        values.push(value);
        let mut previous = first;
        for (identity, value) in rows {
            let raw = identity.get();
            if raw <= previous {
                return Err(IdTableBuildError::RepeatedOrUnordered {
                    previous,
                    found: raw,
                });
            }
            let offset_u64 = raw - first;
            let span = offset_u64
                .checked_add(1)
                .ok_or(IdTableBuildError::SpanOverflow)?;
            if span > maximum_span as u64 {
                return Err(IdTableBuildError::SpanLimit {
                    span,
                    maximum: maximum_span,
                });
            }
            let offset =
                usize::try_from(offset_u64).map_err(|_| IdTableBuildError::SpanOverflow)?;
            let target_length = offset
                .checked_add(1)
                .ok_or(IdTableBuildError::SpanOverflow)?;
            if target_length > values.capacity() {
                values
                    .try_reserve(target_length - values.len())
                    .map_err(|_| IdTableBuildError::AllocationFailed)?;
            }
            if offset > values.len() {
                values.resize_with(offset, T::default);
            }
            values.push(value);
            previous = raw;
        }
        Ok(Self {
            first,
            values,
            identity: PhantomData,
        })
    }

    /// Appends one row and mints its identity: the next in this table's run,
    /// starting at 1 when empty, so a table built by pushing is dense by
    /// construction.
    pub fn push(&mut self, value: T) -> Id {
        if self.values.is_empty() {
            self.first = 1;
        }
        let next_raw = self
            .first
            .checked_add(u64::try_from(self.values.len()).expect("table length exceeds u64"))
            .expect("table identity overflow");
        let identity = Id::new(next_raw).expect("a pushed identity is nonzero");
        self.values.push(value);
        identity
    }

    /// Removes the last row, the one `push` minted most recently.
    pub fn pop(&mut self) -> Option<T> {
        self.values.pop()
    }

    #[inline]
    fn position(&self, identity: Id) -> Option<usize> {
        let offset = identity.get().checked_sub(self.first)?;
        usize::try_from(offset)
            .ok()
            .filter(|position| *position < self.values.len())
    }

    #[inline]
    pub fn get(&self, identity: Id) -> Option<&T> {
        self.position(identity)
            .map(|position| &self.values[position])
    }

    #[inline]
    pub fn get_mut(&mut self, identity: Id) -> Option<&mut T> {
        self.position(identity)
            .map(|position| &mut self.values[position])
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.values.len()
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.values.capacity()
    }

    pub fn shrink_to_fit(&mut self) {
        self.values.shrink_to_fit();
    }

    /// Moves the backing storage into a fresh exact-fit allocation on the
    /// current thread, releasing spare capacity and any worker-thread allocator
    /// pages pinned by the previous buffer.
    pub fn rehome_exact(&mut self) {
        if self.values.is_empty() {
            if self.values.capacity() != 0 {
                self.values = Vec::new();
            }
            return;
        }
        let mut moved = Vec::with_capacity(self.values.len());
        moved.append(&mut self.values);
        self.values = moved;
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.values.is_empty()
    }

    #[inline]
    pub fn first_raw(&self) -> u64 {
        self.first
    }

    #[inline]
    pub fn as_slice(&self) -> &[T] {
        &self.values
    }

    #[inline]
    pub fn values(&self) -> std::slice::Iter<'_, T> {
        self.values.iter()
    }

    #[inline]
    pub fn values_mut(&mut self) -> &mut [T] {
        &mut self.values
    }

    pub fn into_values(self) -> Vec<T> {
        self.values
    }

    pub fn into_rows(self) -> impl DoubleEndedIterator<Item = (Id, T)> + ExactSizeIterator {
        let first = self.first;
        self.values
            .into_iter()
            .enumerate()
            .map(move |(offset, value)| {
                let identity =
                    Id::new(first + offset as u64).expect("table identities are nonzero");
                (identity, value)
            })
    }

    /// Return the identity at one row ordinal without traversing earlier rows.
    pub fn identity_at(&self, position: usize) -> Option<Id> {
        self.values.get(position)?;
        Id::new(self.first.checked_add(u64::try_from(position).ok()?)?)
    }

    pub fn keys(&self) -> impl DoubleEndedIterator<Item = Id> + ExactSizeIterator + '_ {
        (0..self.values.len()).map(|offset| {
            Id::new(self.first + offset as u64).expect("table identities are nonzero")
        })
    }

    pub fn iter(&self) -> impl DoubleEndedIterator<Item = (Id, &T)> + ExactSizeIterator + '_ {
        self.keys().zip(self.values.iter())
    }

    pub fn iter_mut(
        &mut self,
    ) -> impl DoubleEndedIterator<Item = (Id, &mut T)> + ExactSizeIterator + '_ {
        let first = self.first;
        self.values
            .iter_mut()
            .enumerate()
            .map(move |(offset, value)| {
                let identity =
                    Id::new(first + offset as u64).expect("table identities are nonzero");
                (identity, value)
            })
    }

    pub fn map<U>(&self, mut derive: impl FnMut(Id, &T) -> U) -> IdTable<Id, U> {
        IdTable {
            first: self.first,
            values: self
                .iter()
                .map(|(identity, value)| derive(identity, value))
                .collect(),
            identity: PhantomData,
        }
    }
}

impl<Id, T> Default for IdTable<Id, T> {
    fn default() -> Self {
        Self {
            first: 1,
            values: Vec::new(),
            identity: PhantomData,
        }
    }
}

/// Upper exclusive bound on identities stored in the dense bitset (`1 << 20`
/// bits = 128 KiB maximum). Larger or sparse identities (for example from
/// untrusted or tampered wire artifacts) fall back to the sorted `overflow`
/// vector so membership checks never allocate proportionally to an arbitrary
/// `u64` identity.
const DENSE_BIT_LIMIT: u64 = 1 << 20;

#[derive(Debug, Clone)]
pub struct IdSet<Id> {
    words: Vec<u64>, // Dense bitset for IDs `< DENSE_BIT_LIMIT`; may retain trailing zero words after removals.
    overflow: Vec<u64>, // Sorted unique IDs `>= DENSE_BIT_LIMIT`.
    identity: PhantomData<Id>,
}

// Removing a high bit leaves trailing zero words in `words`, so equality trims
// both dense slices before comparing.
impl<Id> PartialEq for IdSet<Id> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.trimmed_words() == other.trimmed_words() && self.overflow == other.overflow
    }
}

impl<Id> Eq for IdSet<Id> {}

impl<Id> IdSet<Id> {
    #[inline]
    fn trimmed_words(&self) -> &[u64] {
        let used_word_count = self
            .words
            .iter()
            .rposition(|&word| word != 0)
            .map_or(0, |index| index + 1);
        &self.words[..used_word_count]
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.overflow.is_empty() && self.words.iter().all(|&word| word == 0)
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.words
            .iter()
            .map(|&word| word.count_ones() as usize)
            .sum::<usize>()
            + self.overflow.len()
    }

    #[inline]
    pub fn clear(&mut self) {
        self.words.clear();
        self.overflow.clear();
    }
}

pub struct IdSetIter<'a, Id> {
    words: &'a [u64],
    word_index: usize, // Next word to load from `words` once `current_word` is drained.
    current_word: u64, // Remaining set bits from `words[word_index - 1]`.
    overflow: &'a [u64],
    overflow_index: usize, // Next cursor in `overflow` after all dense words are exhausted.
    identity: PhantomData<Id>,
}

impl<Id: NumericId> Iterator for IdSetIter<'_, Id> {
    type Item = Id;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        while self.current_word == 0 {
            if self.word_index >= self.words.len() {
                let raw = *self.overflow.get(self.overflow_index)?;
                self.overflow_index += 1;
                return Some(Id::new(raw).expect("set member identity is valid"));
            }
            self.current_word = self.words[self.word_index];
            self.word_index += 1;
        }
        let bit = u64::from(self.current_word.trailing_zeros());
        // Clear the lowest set bit so the next iteration advances directly to the next member.
        self.current_word &= self.current_word - 1;
        let base = ((self.word_index - 1) as u64) * 64;
        Some(Id::new(base + bit).expect("set member identity is valid"))
    }
}

impl<Id: NumericId> std::iter::FusedIterator for IdSetIter<'_, Id> {}

impl<Id: NumericId> IdSet<Id> {
    pub fn new() -> Self {
        Self::default()
    }

    #[inline]
    pub fn iter(&self) -> IdSetIter<'_, Id> {
        IdSetIter {
            words: &self.words,
            word_index: 0,
            current_word: 0,
            overflow: &self.overflow,
            overflow_index: 0,
            identity: PhantomData,
        }
    }

    #[inline]
    fn dense_coordinate(identity: Id) -> Option<(usize, u64)> {
        let bit = identity.get();
        if bit < DENSE_BIT_LIMIT {
            Some(((bit / 64) as usize, 1 << (bit % 64)))
        } else {
            None
        }
    }

    #[inline]
    pub fn contains(&self, identity: Id) -> bool {
        match Self::dense_coordinate(identity) {
            Some((word, mask)) => self.words.get(word).is_some_and(|bits| bits & mask != 0),
            None => self.overflow.binary_search(&identity.get()).is_ok(),
        }
    }

    #[inline]
    pub fn insert(&mut self, identity: Id) -> bool {
        match Self::dense_coordinate(identity) {
            Some((word, mask)) => {
                if word >= self.words.len() {
                    self.words.resize(word + 1, 0);
                }
                let absent = self.words[word] & mask == 0;
                self.words[word] |= mask;
                absent
            }
            None => match self.overflow.binary_search(&identity.get()) {
                Ok(_) => false,
                Err(position) => {
                    self.overflow.insert(position, identity.get());
                    true
                }
            },
        }
    }

    /// Adds every member of `other` using the existing dense bit storage and
    /// sorted sparse overflow.
    pub fn union_with(&mut self, other: &Self) {
        let other_words = other.trimmed_words();
        if !other_words.is_empty() {
            let common = self.words.len().min(other_words.len());
            for (word, &incoming) in self.words[..common].iter_mut().zip(&other_words[..common]) {
                *word |= incoming;
            }
            if other_words.len() > common {
                self.words.extend_from_slice(&other_words[common..]);
            }
        }
        if !other.overflow.is_empty() {
            if self.overflow.is_empty() {
                self.overflow.extend_from_slice(&other.overflow);
            } else {
                let mut merged = Vec::with_capacity(self.overflow.len() + other.overflow.len());
                let mut left_index = 0;
                let mut right_index = 0;
                while left_index < self.overflow.len() && right_index < other.overflow.len() {
                    let left_value = self.overflow[left_index];
                    let right_value = other.overflow[right_index];
                    match left_value.cmp(&right_value) {
                        std::cmp::Ordering::Less => {
                            merged.push(left_value);
                            left_index += 1;
                        }
                        std::cmp::Ordering::Greater => {
                            merged.push(right_value);
                            right_index += 1;
                        }
                        std::cmp::Ordering::Equal => {
                            merged.push(left_value);
                            left_index += 1;
                            right_index += 1;
                        }
                    }
                }
                merged.extend_from_slice(&self.overflow[left_index..]);
                merged.extend_from_slice(&other.overflow[right_index..]);
                self.overflow = merged;
            }
        }
    }

    #[inline]
    pub fn remove(&mut self, identity: Id) -> bool {
        match Self::dense_coordinate(identity) {
            Some((word, mask)) => {
                let Some(bits) = self.words.get_mut(word) else {
                    return false;
                };
                let present = *bits & mask != 0;
                *bits &= !mask;
                present
            }
            None => match self.overflow.binary_search(&identity.get()) {
                Ok(position) => {
                    self.overflow.remove(position);
                    true
                }
                Err(_) => false,
            },
        }
    }
}

impl<Id> Default for IdSet<Id> {
    fn default() -> Self {
        Self {
            words: Vec::new(),
            overflow: Vec::new(),
            identity: PhantomData,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
    struct TestId(std::num::NonZeroU64);
    impl NumericId for TestId {
        fn new(raw: u64) -> Option<Self> {
            std::num::NonZeroU64::new(raw).map(Self)
        }
        fn get(self) -> u64 {
            self.0.get()
        }
    }

    fn id(raw: u64) -> TestId {
        TestId::new(raw).unwrap()
    }

    #[test]
    fn dense_set_accepts_zero_when_the_identity_type_does() {
        #[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
        struct ZeroBased(u64);
        impl NumericId for ZeroBased {
            fn new(raw: u64) -> Option<Self> {
                Some(Self(raw))
            }
            fn get(self) -> u64 {
                self.0
            }
        }

        let table = IdTable::from_rows([(ZeroBased(0), 'a'), (ZeroBased(1), 'b')]).unwrap();
        let mut set = IdSet::new();
        for key in table.keys() {
            assert!(!set.contains(key));
            assert!(set.insert(key));
        }
        assert!(set.insert(ZeroBased(64)));
        assert!(!set.insert(ZeroBased(0)));
        assert!(set.remove(ZeroBased(0)));
        assert!(!set.contains(ZeroBased(0)));
        assert!(set.contains(ZeroBased(1)) && set.contains(ZeroBased(64)));
    }

    #[test]
    fn dense_set_union_preserves_both_sides_across_word_boundaries() {
        let mut left = IdSet::new();
        left.insert(id(2));
        let mut right = IdSet::new();
        right.insert(id(65));
        left.union_with(&right);
        assert!(left.contains(id(2)));
        assert!(left.contains(id(65)));
        assert!(!left.contains(id(64)));
        assert!(!right.contains(id(2)));
        left.union_with(&IdSet::new());
        assert!(left.contains(id(65)));
    }

    #[test]
    fn table_holds_one_consecutive_run_in_identity_order() {
        let mut table = IdTable::from_rows([(id(4), 'a'), (id(5), 'b'), (id(6), 'c')]).unwrap();
        assert_eq!(table.get(id(3)), None);
        assert_eq!(table.get(id(5)), Some(&'b'));
        assert_eq!(table.get(id(7)), None);
        assert_eq!(table.keys().collect::<Vec<_>>(), [id(4), id(5), id(6)]);
        assert_eq!(table.identity_at(0), Some(id(4)));
        assert_eq!(table.identity_at(2), Some(id(6)));
        assert_eq!(table.identity_at(3), None);
        assert_eq!(table.identity_at(usize::MAX), None);
        let mut pushed = IdTable::<TestId, char>::default();
        pushed.push('x');
        assert_eq!(pushed.push('y'), id(2));
        assert_eq!(pushed.pop(), Some('y'));
        assert_eq!(pushed.push('z'), id(2));
        assert_eq!(IdTable::<TestId, ()>::default().identity_at(0), None);
        let high = IdTable::from_rows([(id(u64::MAX), ())]).unwrap();
        assert_eq!(high.identity_at(0), Some(id(u64::MAX)));
        assert_eq!(high.identity_at(1), None);
        assert_eq!(
            table.map(|_, value| value.to_ascii_uppercase()).get(id(6)),
            Some(&'C')
        );
        for (identity, value) in table.iter_mut().rev() {
            if identity == id(5) {
                *value = 'B';
            }
        }
        assert_eq!(
            table
                .iter()
                .map(|(id, value)| (id, *value))
                .collect::<Vec<_>>(),
            [(id(4), 'a'), (id(5), 'B'), (id(6), 'c')]
        );
        assert_eq!(
            IdTable::from_rows([(id(1), ()), (id(3), ())]),
            Err(NonDenseIdentities {
                expected: 2,
                found: 3
            })
        );
        assert!(IdTable::from_rows([(id(2), ()), (id(1), ())]).is_err());
        assert!(IdTable::from_rows([(id(2), ()), (id(2), ())]).is_err());
    }

    #[test]
    fn subset_rows_keep_coordinates_and_refuse_invalid_or_excessive_spans() {
        let rows =
            IdTable::from_rows_with_gaps([(id(4), Some('a')), (id(7), Some('b'))], 4).unwrap();
        assert_eq!(rows.get(id(4)), Some(&Some('a')));
        assert_eq!(rows.get(id(5)), Some(&None));
        assert_eq!(rows.get(id(7)), Some(&Some('b')));
        assert_eq!(rows.get(id(8)), None);
        assert_eq!(
            rows.keys().collect::<Vec<_>>(),
            [id(4), id(5), id(6), id(7)]
        );
        let high = IdTable::from_rows_with_gaps([(id(u64::MAX), Some('z'))], 1).unwrap();
        assert_eq!(high.get(id(u64::MAX)), Some(&Some('z')));
        assert!(matches!(
            IdTable::from_rows_with_gaps([(id(4), Some('a'))], 0),
            Err(IdTableBuildError::SpanLimit {
                span: 1,
                maximum: 0
            })
        ));
        assert!(IdTable::from_rows([(id(4), ()), (id(7), ())]).is_err());
        assert!(IdTable::from_rows_with_gaps([(id(7), Some('b')), (id(7), Some('c'))], 4).is_err());
        assert!(IdTable::from_rows_with_gaps([(id(7), Some('b')), (id(4), Some('c'))], 4).is_err());
        assert!(matches!(
            IdTable::from_rows_with_gaps([(id(1), Some('a')), (id(u64::MAX), Some('b'))], 16),
            Err(IdTableBuildError::SpanLimit { .. }) | Err(IdTableBuildError::SpanOverflow)
        ));
    }

    #[test]
    fn set_tracks_membership_across_words() {
        let mut set = IdSet::new();
        assert!(set.is_empty());
        assert_eq!(set.len(), 0);
        assert!(set.insert(id(70)));
        assert!(set.insert(id(1)));
        assert!(!set.insert(id(70)));
        assert_eq!(set.len(), 2);
        assert!(!set.is_empty());
        assert_eq!(set.iter().collect::<Vec<_>>(), vec![id(1), id(70)]);
        assert!(set.remove(id(70)) && !set.remove(id(70)) && !set.remove(id(900)));
        assert_eq!(set.len(), 1);

        // Removing the highest word member still compares equal to a set that never grew.
        let mut compact = IdSet::new();
        compact.insert(id(1));
        assert_eq!(set, compact);

        // Union extends directly into high words and skips empty trailing words.
        let mut high = IdSet::new();
        high.insert(id(257));
        high.insert(id(260));
        set.union_with(&high);
        assert_eq!(
            set.iter().collect::<Vec<_>>(),
            vec![id(1), id(257), id(260)]
        );
        assert_eq!(set.len(), 3);

        set.clear();
        assert!(set.is_empty());
        assert_eq!(set.len(), 0);
        assert_eq!(set, IdSet::new());
        assert_eq!(set.iter().next(), None);
    }

    #[test]
    fn set_handles_sparse_and_extreme_u64_identities_without_dense_growth() {
        let dense_edge = id(DENSE_BIT_LIMIT - 1);
        let sparse_edge = id(DENSE_BIT_LIMIT);
        let tampered_operation = id(0x00ff_0000_0000_0001);
        let maximum_id = id(u64::MAX);

        let mut set = IdSet::new();
        assert!(set.insert(tampered_operation));
        assert!(!set.insert(tampered_operation));
        assert!(set.insert(maximum_id));
        assert!(set.insert(sparse_edge));
        assert!(set.insert(id(7)));
        assert!(set.insert(dense_edge));
        assert!(set.words.len() <= (DENSE_BIT_LIMIT / 64) as usize);
        assert_eq!(set.len(), 5);
        assert!(!set.is_empty());
        assert!(set.contains(id(7)));
        assert!(set.contains(dense_edge));
        assert!(set.contains(sparse_edge));
        assert!(set.contains(tampered_operation));
        assert!(set.contains(maximum_id));
        assert!(!set.contains(id(DENSE_BIT_LIMIT + 1)));
        assert_eq!(
            set.iter().collect::<Vec<_>>(),
            vec![
                id(7),
                dense_edge,
                sparse_edge,
                tampered_operation,
                maximum_id
            ]
        );

        let mut other = IdSet::new();
        other.insert(id(2));
        other.insert(tampered_operation);
        other.insert(id(DENSE_BIT_LIMIT + 42));
        set.union_with(&other);
        assert_eq!(
            set.iter().collect::<Vec<_>>(),
            vec![
                id(2),
                id(7),
                dense_edge,
                sparse_edge,
                id(DENSE_BIT_LIMIT + 42),
                tampered_operation,
                maximum_id,
            ]
        );

        assert!(set.remove(tampered_operation));
        assert!(!set.remove(tampered_operation));
        assert!(!set.contains(tampered_operation));
        assert_eq!(set.len(), 6);

        let mut equal_set = IdSet::new();
        for member in [
            id(2),
            id(7),
            dense_edge,
            sparse_edge,
            id(DENSE_BIT_LIMIT + 42),
            maximum_id,
        ] {
            equal_set.insert(member);
        }
        assert_eq!(set, equal_set);

        set.clear();
        assert!(set.is_empty());
        assert_eq!(set.len(), 0);
        assert_eq!(set, IdSet::new());
    }

    #[test]
    #[should_panic(expected = "table identity overflow")]
    fn push_refuses_u64_identity_overflow_for_zero_based_identities() {
        #[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
        struct ZeroBased(u64);
        impl NumericId for ZeroBased {
            fn new(raw: u64) -> Option<Self> {
                Some(Self(raw))
            }
            fn get(self) -> u64 {
                self.0
            }
        }

        let mut table = IdTable::from_rows([(ZeroBased(u64::MAX), 'a')]).unwrap();
        let _ = table.push('b');
    }
}
