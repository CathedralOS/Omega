//! Root-ordered arena wrapper retaining explicit root order over backing storage.

use std::marker::PhantomData;
use std::ops::{Index, IndexMut};

use super::{Handle, HandleSpan, RevisionStamp};
use crate::RetainedArena;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OrderedRootArena<T: Default> {
    handles: RetainedArena<Handle<T>>,
    roots: HandleSpan<Handle<T>>,
    pub(super) storage: RetainedArena<T>,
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

    pub fn len(&self) -> usize {
        self.roots.len()
    }

    pub fn is_empty(&self) -> bool {
        self.roots.is_empty()
    }

    pub fn first(&self) -> Option<&T> {
        self.iter().next()
    }

    pub fn get(&self, handle: Handle<T>) -> &T {
        self.storage.get(handle)
    }

    pub fn contains(&self, handle: Handle<T>) -> bool {
        self.handles.span_or_empty(self.roots).contains(&handle)
    }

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
        let mut retained = Vec::with_capacity(handles.len() - 1);
        retained.extend_from_slice(&handles[..first_drop]);
        for &handle in &handles[first_drop + 1..] {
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

    fn next(&mut self) -> Option<Self::Item> {
        let handle = self.handles.next()?;

        Some(self.storage.get(*handle))
    }
}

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
            if roots.iter().any(|handle| !result.storage.is_valid(*handle)) {
                return Err(input.error("ordered root does not name live declaration storage"));
            }
            let mut seen = crate::HandleSet::new();
            for &root in roots {
                if !seen.insert(root) {
                    return Err(input.error("ordered roots repeat a declaration"));
                }
            }
            Ok(result)
        })
    }
}
