// Root-ordered arena wrapper maintaining an explicit root roster over retained
// backing storage in the `arena` module.

use std::marker::PhantomData;
use std::ops::{Index, IndexMut};

use super::{Handle, HandleSpan, RevisionStamp};
use crate::RetainedArena;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OrderedRootArena<T: Default> {
    handles: RetainedArena<Handle<T>>, // Stores root handle rosters so forks share unchanged order spans.
    roots: HandleSpan<Handle<T>>,      // Active slice within `handles` defining logical root order.
    pub(super) storage: RetainedArena<T>, // Retains all pushed rows even after `retain` removes them from `roots`.
    revision: RevisionStamp, // Covers both the retained values and the selected root roster.
}

impl<T: Default> OrderedRootArena<T> {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn push(&mut self, value: T) -> Handle<T> {
        self.revision.invalidate();
        let value = self.storage.append(value);
        self.handles.append_to_span(&mut self.roots, value);

        value
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.roots.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.roots.is_empty()
    }

    #[inline]
    pub fn first(&self) -> Option<&T> {
        self.handles
            .span_or_empty(self.roots)
            .first()
            .map(|&handle| self.storage.get(handle))
    }

    #[inline]
    pub fn last(&self) -> Option<&T> {
        self.handles
            .span_or_empty(self.roots)
            .last()
            .map(|&handle| self.storage.get(handle))
    }

    #[inline]
    pub fn get(&self, handle: Handle<T>) -> &T {
        self.storage.get(handle)
    }

    #[inline]
    pub fn contains(&self, handle: Handle<T>) -> bool {
        self.handles.span_or_empty(self.roots).contains(&handle)
    }

    #[inline]
    pub fn iter(&self) -> OrderedRootArenaIter<'_, T> {
        OrderedRootArenaIter {
            storage: &self.storage,
            handles: self.handles.span_or_empty(self.roots).iter(),
            marker: PhantomData,
        }
    }

    /// Read exact retained declaration metadata, including records no longer
    /// present in the live root roster. This does not restore root membership.
    pub fn retained_records(&self) -> impl Iterator<Item = &T> {
        self.storage.iter().map(|(_, record)| record)
    }

    pub fn retain(&mut self, mut keep: impl FnMut(&T) -> bool) {
        let handles = self.handles.span_or_empty(self.roots);
        let Some(first_drop) = handles
            .iter()
            .position(|handle| !keep(self.storage.get(*handle)))
        else {
            return;
        };
        // If every dropped root sits at the tail, shrink `self.roots` in place
        // without allocating a new handle span or disturbing cloned forks.
        let tail = &handles[first_drop + 1..];
        let Some(next_keep_offset) = tail
            .iter()
            .position(|handle| keep(self.storage.get(*handle)))
        else {
            self.revision.invalidate();
            self.roots = if first_drop == 0 {
                HandleSpan::empty()
            } else {
                HandleSpan::from_parts(self.roots.start(), first_drop as u32)
            };
            return;
        };
        let mut retained = Vec::with_capacity(handles.len() - 1 - next_keep_offset);
        retained.extend_from_slice(&handles[..first_drop]);
        retained.push(tail[next_keep_offset]);
        for &handle in &tail[next_keep_offset + 1..] {
            if keep(self.storage.get(handle)) {
                retained.push(handle);
            }
        }
        self.revision.invalidate();
        self.roots = self.handles.insert_many(retained);
    }

    #[inline]
    pub fn revision(&self) -> u64 {
        self.revision.get()
    }
}

impl<T: Default + Clone> OrderedRootArena<T> {
    pub fn get_mut(&mut self, handle: Handle<T>) -> &mut T {
        self.revision.invalidate();
        self.storage.get_mut(handle)
    }

    pub fn for_each_mut(&mut self, mut visit: impl FnMut(&mut T)) {
        self.revision.invalidate();
        let handles = self.handles.span_or_empty(self.roots);
        let storage = &mut self.storage;

        for handle in handles {
            visit(storage.get_mut(*handle));
        }
    }

    #[cfg(test)]
    pub fn find_mut(&mut self, mut matches: impl FnMut(&T) -> bool) -> Option<&mut T> {
        let handles = self.handles.span_or_empty(self.roots);
        let storage = &mut self.storage;

        for handle in handles {
            if matches(storage.get(*handle)) {
                self.revision.invalidate();
                return Some(storage.get_mut(*handle));
            }
        }

        None
    }
}

impl<T: Default> Default for OrderedRootArena<T> {
    fn default() -> Self {
        Self {
            handles: RetainedArena::new(),
            roots: HandleSpan::empty(),
            storage: RetainedArena::new(),
            revision: RevisionStamp::unstamped(),
        }
    }
}

impl<T: Default> Index<usize> for OrderedRootArena<T> {
    type Output = T;

    fn index(&self, index: usize) -> &Self::Output {
        let handle = self.handles.span_or_empty(self.roots)[index];

        self.storage.get(handle)
    }
}

impl<T: Default + Clone> IndexMut<usize> for OrderedRootArena<T> {
    fn index_mut(&mut self, index: usize) -> &mut Self::Output {
        self.revision.invalidate();
        let handle = self.handles.span_or_empty(self.roots)[index];

        self.storage.get_mut(handle)
    }
}

impl<'arena, T: Default> IntoIterator for &'arena OrderedRootArena<T> {
    type Item = &'arena T;
    type IntoIter = OrderedRootArenaIter<'arena, T>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

pub struct OrderedRootArenaIter<'arena, T: Default> {
    storage: &'arena RetainedArena<T>,
    handles: std::slice::Iter<'arena, Handle<T>>,
    marker: PhantomData<&'arena T>,
}

impl<'arena, T: Default> Iterator for OrderedRootArenaIter<'arena, T> {
    type Item = &'arena T;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        let handle = self.handles.next()?;

        Some(self.storage.get(*handle))
    }

    #[inline]
    fn nth(&mut self, skip_count: usize) -> Option<Self::Item> {
        let handle = self.handles.nth(skip_count)?;

        Some(self.storage.get(*handle))
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.handles.size_hint()
    }
}

impl<T: Default> DoubleEndedIterator for OrderedRootArenaIter<'_, T> {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        let handle = self.handles.next_back()?;

        Some(self.storage.get(*handle))
    }

    #[inline]
    fn nth_back(&mut self, skip_count: usize) -> Option<Self::Item> {
        let handle = self.handles.nth_back(skip_count)?;

        Some(self.storage.get(*handle))
    }
}

impl<T: Default> ExactSizeIterator for OrderedRootArenaIter<'_, T> {
    #[inline]
    fn len(&self) -> usize {
        self.handles.len()
    }
}

impl<T: Default> std::iter::FusedIterator for OrderedRootArenaIter<'_, T> {}

impl<T: Default + record_storage::Record + 'static> record_storage::Record for OrderedRootArena<T> {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.record(|output| {
            self.handles.write(output)?;
            self.roots.write(output)?;
            self.storage.write(output)
        })
    }
    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        input.record(|input| {
            let result = Self {
                handles: RetainedArena::read(input)?,
                roots: HandleSpan::read(input)?,
                storage: RetainedArena::read(input)?,
                revision: RevisionStamp::unstamped(),
            };
            let roots = result
                .handles
                .span(result.roots)
                .ok_or_else(|| input.error("ordered roots have no live roster"))?;
            // Fast path: API-constructed rosters (`push` + `retain`) have strictly
            // ascending `arena_index()`, proving uniqueness without allocating a
            // `HandleSet`. Fall back to `HandleSet` only when a root is out of order.
            let mut prev_index = 0u32;
            for (index, &root) in roots.iter().enumerate() {
                if !result.storage.is_valid(root) {
                    return Err(input.error("ordered root does not name live declaration storage"));
                }
                let arena_index = root.arena_index();
                if arena_index > prev_index {
                    prev_index = arena_index;
                    continue;
                }
                let seen_bytes = crate::HandleSet::<T>::allocation_bytes(roots.len())
                    .ok_or_else(|| input.error("ordered roots validation allocation overflow"))?;
                input.allocate(seen_bytes)?;
                let mut seen = crate::HandleSet::with_capacity(roots.len());
                seen.extend(roots[..index].iter().copied());
                if !seen.insert(root) {
                    return Err(input.error("ordered roots repeat a declaration"));
                }
                for &tail_root in &roots[index + 1..] {
                    if !result.storage.is_valid(tail_root) {
                        return Err(
                            input.error("ordered root does not name live declaration storage")
                        );
                    }
                    if !seen.insert(tail_root) {
                        return Err(input.error("ordered roots repeat a declaration"));
                    }
                }
                break;
            }
            Ok(result)
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn retain_prefix_truncates_in_place_preserving_forks_and_iter_traits() {
        let mut arena = OrderedRootArena::<u32>::new();
        for value in 0..24u32 {
            arena.push(value);
        }
        let fork = arena.clone();

        // ExactSizeIterator + DoubleEndedIterator + nth/nth_back + first/last.
        assert_eq!(arena.first(), Some(&0));
        assert_eq!(arena.last(), Some(&23));
        let mut iter = arena.iter();
        assert_eq!(iter.len(), 24);
        assert_eq!(iter.next_back(), Some(&23));
        assert_eq!(iter.nth_back(2), Some(&20));
        assert_eq!(iter.nth(2), Some(&2));
        assert_eq!(iter.len(), 17);

        // Tail-only drop takes prefix fast path without disturbing fork.
        let mut visited = 0usize;
        arena.retain(|&value| {
            visited += 1;
            value < 5
        });
        assert_eq!(visited, 24);
        assert_eq!(
            arena.iter().copied().collect::<Vec<_>>(),
            vec![0, 1, 2, 3, 4]
        );
        assert_eq!(fork.len(), 24);
        assert_eq!(fork[23], 23);

        // Subsequent push after prefix truncation copies only the live prefix cleanly.
        arena.push(99);
        assert_eq!(
            arena.iter().copied().collect::<Vec<_>>(),
            vec![0, 1, 2, 3, 4, 99]
        );
        assert_eq!(fork[5], 5);

        // Record round-trip over >16 roots exercises pre-sized single-pass validation.
        let limits = record_storage::RecordLimits::default();
        let bytes = record_storage::encode(&fork, limits).unwrap();
        let decoded: OrderedRootArena<u32> = record_storage::decode(&bytes, limits).unwrap();
        assert_eq!(decoded.len(), 24);
        assert_eq!(decoded.iter().rev().copied().next(), Some(23));

        // Dropping every root empties cleanly without allocating a handle span.
        arena.retain(|_| false);
        assert!(arena.is_empty());
        assert_eq!(arena.first(), None);
        assert_eq!(arena.last(), None);
        assert_eq!(arena.iter().len(), 0);
    }

    #[test]
    fn record_decode_accepts_out_of_order_roots_and_rejects_duplicates() {
        let limits = record_storage::RecordLimits::default();
        let mut storage = RetainedArena::<u32>::new();
        let h0 = storage.append(10);
        let h1 = storage.append(20);
        let h2 = storage.append(30);

        let mut ooo_handles = RetainedArena::<Handle<u32>>::new();
        let ooo_span = ooo_handles.insert_many([h2, h0, h1]);
        let ooo_arena = OrderedRootArena {
            handles: ooo_handles,
            roots: ooo_span,
            storage: storage.clone(),
            revision: RevisionStamp::unstamped(),
        };
        let ooo_bytes = record_storage::encode(&ooo_arena, limits).unwrap();
        let decoded: OrderedRootArena<u32> = record_storage::decode(&ooo_bytes, limits).unwrap();
        assert_eq!(
            decoded.iter().copied().collect::<Vec<_>>(),
            vec![30, 10, 20]
        );
        assert_eq!(decoded.first(), Some(&30));
        assert_eq!(decoded.last(), Some(&20));

        let mut dup_handles = RetainedArena::<Handle<u32>>::new();
        let dup_span = dup_handles.insert_many([h0, h2, h1, h2]);
        let dup_arena = OrderedRootArena {
            handles: dup_handles,
            roots: dup_span,
            storage,
            revision: RevisionStamp::unstamped(),
        };
        let dup_bytes = record_storage::encode(&dup_arena, limits).unwrap();
        assert!(record_storage::decode::<OrderedRootArena<u32>>(&dup_bytes, limits).is_err());
    }

    #[test]
    fn out_of_order_root_validation_charges_handle_set_allocation_budget() {
        let generous = record_storage::RecordLimits::default();
        let mut storage = RetainedArena::<u32>::new();
        let handles: Vec<Handle<u32>> = (0..32u32).map(|value| storage.append(value)).collect();

        let mut ascending_handles = RetainedArena::<Handle<u32>>::new();
        let ascending_span = ascending_handles.insert_many(handles.iter().copied());
        let ascending = OrderedRootArena {
            handles: ascending_handles,
            roots: ascending_span,
            storage: storage.clone(),
            revision: RevisionStamp::unstamped(),
        };

        let mut reversed_handles = RetainedArena::<Handle<u32>>::new();
        let reversed_span = reversed_handles.insert_many(handles.iter().copied().rev());
        let reversed = OrderedRootArena {
            handles: reversed_handles,
            roots: reversed_span,
            storage,
            revision: RevisionStamp::unstamped(),
        };

        let ascending_bytes = record_storage::encode(&ascending, generous).unwrap();
        let reversed_bytes = record_storage::encode(&reversed, generous).unwrap();

        // Measure the exact base decode allocation consumed by ascending roots (zero HandleSet allocation).
        let mut probe_limits = generous;
        let _ = record_storage::decode_with_budget::<OrderedRootArena<u32>>(
            &ascending_bytes,
            &mut probe_limits,
        )
        .unwrap();
        let base_allocation = generous.allocation - probe_limits.allocation;
        let handle_set_bytes = crate::HandleSet::<u32>::allocation_bytes(32).unwrap();
        assert!(handle_set_bytes > 0);

        // With budget just 1 byte short of `base_allocation + handle_set_bytes`, ascending roots
        // still decode (zero-allocation fast path), while out-of-order roots fail closed.
        let tight_limits = record_storage::RecordLimits {
            allocation: base_allocation + handle_set_bytes - 1,
            ..generous
        };
        assert!(
            record_storage::decode::<OrderedRootArena<u32>>(&ascending_bytes, tight_limits).is_ok()
        );
        assert!(
            record_storage::decode::<OrderedRootArena<u32>>(&reversed_bytes, tight_limits).is_err()
        );

        // Exact `base_allocation + handle_set_bytes` budget allows out-of-order decoding to succeed.
        let exact_limits = record_storage::RecordLimits {
            allocation: base_allocation + handle_set_bytes,
            ..generous
        };
        let decoded: OrderedRootArena<u32> =
            record_storage::decode(&reversed_bytes, exact_limits).unwrap();
        assert_eq!(decoded.len(), 32);
        assert_eq!(decoded.first(), Some(&31));
        assert_eq!(decoded.last(), Some(&0));
    }
}
