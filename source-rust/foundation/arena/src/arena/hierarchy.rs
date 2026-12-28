// Parent-child hierarchy wrapper storing each parent's children as a contiguous
// `HandleSpan` in the `arena` module.

use std::marker::PhantomData;

use super::{Arena, Handle, HandleSpan, SpanHandles};

pub trait HierarchyNode: Clone + Default + Sized {
    fn parent(&self) -> Handle<Self>;
    fn set_parent(&mut self, parent: Handle<Self>);
    fn children(&self) -> HandleSpan<Self>;
    fn set_children(&mut self, children: HandleSpan<Self>);
}

/// Row storage for a hierarchy. Storage owns handle validation; the hierarchy
/// owns parent relationships, child publication and decoded graph validation.
/// Every iterated handle must resolve within `storage_len` physical slots.
/// A contained span must enumerate only live rows without overflowing its slots.
pub trait HierarchyStorage<T: HierarchyNode>: Default {
    fn get(&self, handle: Handle<T>) -> &T;
    fn get_mut(&mut self, handle: Handle<T>) -> &mut T;
    fn is_valid(&self, handle: Handle<T>) -> bool;
    fn append(&mut self, value: T) -> Handle<T>;
    fn insert_many(&mut self, values: impl IntoIterator<Item = T>) -> HandleSpan<T>;
    fn contains_span(&self, span: HandleSpan<T>) -> bool;
    fn iter<'rows>(&'rows self) -> impl Iterator<Item = (Handle<T>, &'rows T)>
    where
        T: 'rows;
    fn len(&self) -> usize;
    fn is_empty(&self) -> bool {
        self.len() == 0
    }
    fn storage_len(&self) -> usize;
}

impl<T: HierarchyNode> HierarchyStorage<T> for Arena<T> {
    fn get(&self, handle: Handle<T>) -> &T {
        self.get(handle)
    }
    fn get_mut(&mut self, handle: Handle<T>) -> &mut T {
        self.get_mut(handle)
    }
    fn is_valid(&self, handle: Handle<T>) -> bool {
        self.is_valid(handle)
    }
    fn append(&mut self, value: T) -> Handle<T> {
        self.append(value)
    }
    fn insert_many(&mut self, values: impl IntoIterator<Item = T>) -> HandleSpan<T> {
        self.insert_many(values)
    }
    fn contains_span(&self, span: HandleSpan<T>) -> bool {
        self.span(span).is_some()
    }
    fn iter<'rows>(&'rows self) -> impl Iterator<Item = (Handle<T>, &'rows T)>
    where
        T: 'rows,
    {
        self.iter()
    }
    fn len(&self) -> usize {
        self.len()
    }
    fn storage_len(&self) -> usize {
        self.storage_slice().len()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HierarchyArena<T: HierarchyNode, Storage = Arena<T>> {
    nodes: Storage, // Backing row store owning handle and span validity.
    marker: PhantomData<fn() -> T>,
}

impl<T: HierarchyNode, Storage: HierarchyStorage<T>> HierarchyArena<T, Storage> {
    #[inline]
    pub fn get(&self, node: Handle<T>) -> &T {
        self.nodes.get(node)
    }

    #[inline]
    pub fn get_mut(&mut self, node: Handle<T>) -> &mut T {
        self.nodes.get_mut(node)
    }

    pub fn insert_root(&mut self, mut node: T) -> Handle<T> {
        node.set_parent(Handle::invalid());
        node.set_children(HandleSpan::empty());

        self.nodes.append(node)
    }

    // Publishes a parent's child set once as a single contiguous span so sibling
    // walks stay flat slices; refuses overwriting an existing child span.
    pub fn insert_children(
        &mut self,
        parent: Handle<T>,
        children: impl IntoIterator<Item = T>,
    ) -> HandleSpan<T> {
        assert!(
            self.nodes.is_valid(parent),
            "hierarchy arena parent handle must be valid"
        );
        assert!(
            self.get(parent).children().is_empty(),
            "hierarchy arena parent already has a child range"
        );

        let child_span = self
            .nodes
            .insert_many(children.into_iter().map(|mut child| {
                child.set_parent(parent);
                child.set_children(HandleSpan::empty());
                child
            }));

        self.nodes.get_mut(parent).set_children(child_span);

        child_span
    }

    // Appends a late child whose `parent()` points to `parent` without relocating
    // or invalidating `parent`'s existing contiguous child span.
    pub fn insert_supplemental_child(&mut self, parent: Handle<T>, mut node: T) -> Handle<T> {
        node.set_parent(parent);
        node.set_children(HandleSpan::empty());

        self.nodes.append(node)
    }

    #[inline]
    pub fn child_handles(&self, parent: Handle<T>) -> Option<SpanHandles<T>> {
        let children = self.get(parent).children();

        if children.is_empty() {
            return Some(SpanHandles::empty());
        }

        if !self.nodes.contains_span(children) {
            return None;
        }

        Some(children.handles())
    }

    #[cfg(test)]
    #[inline]
    pub fn find_child(
        &self,
        parent: Handle<T>,
        mut matches: impl FnMut(Handle<T>, &T) -> bool,
    ) -> Option<Handle<T>> {
        self.child_handles(parent)?
            .find(|&child| matches(child, self.get(child)))
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    #[inline]
    pub fn nodes(&self) -> &Storage {
        &self.nodes
    }
}

impl<T: HierarchyNode> HierarchyArena<T> {
    pub fn new() -> Self {
        Self::default()
    }

    #[inline]
    pub fn children(&self, parent: Handle<T>) -> Option<&[T]> {
        self.nodes.span(self.get(parent).children())
    }
}

impl<T: HierarchyNode, Storage: HierarchyStorage<T>> Default for HierarchyArena<T, Storage> {
    fn default() -> Self {
        Self {
            nodes: Storage::default(),
            marker: PhantomData,
        }
    }
}

impl<T: HierarchyNode, Storage: HierarchyStorage<T> + record_storage::Record> record_storage::Record
    for HierarchyArena<T, Storage>
{
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        self.nodes.write(output)
    }
    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        let nodes = Storage::read(input)?;
        // When every live node points only to a root or a strictly earlier slot
        // (`parent.arena_index() < handle.arena_index()`), the parent graph is
        // topologically ordered and guaranteed acyclic without scratch storage.
        let mut is_strictly_top_down = true;
        for (handle, node) in nodes.iter() {
            let parent = node.parent();
            if parent.is_valid() {
                if !nodes.is_valid(parent) {
                    return Err(input.error("hierarchy parent does not name live storage"));
                }
                if parent.arena_index() >= handle.arena_index() {
                    is_strictly_top_down = false;
                }
            }
            let children = node.children();
            if !children.is_empty() {
                if !nodes.contains_span(children) {
                    return Err(input.error("hierarchy child range does not name live storage"));
                }
                if children
                    .handles()
                    .any(|child| nodes.get(child).parent() != handle)
                {
                    return Err(input.error("hierarchy child range disagrees with its parent"));
                }
            }
        }
        let storage_length = nodes.storage_len();
        if is_strictly_top_down || storage_length == 0 || nodes.is_empty() {
            return Ok(Self {
                nodes,
                marker: PhantomData,
            });
        }
        input.allocate(storage_length)?;
        // 0 = unvisited, 1 = visiting (on active chain), 2 = completed (acyclic).
        let mut state = vec![0u8; storage_length];
        // Allocated lazily: top-down hierarchies resolve every node in O(1)
        // via root or already-completed parent checks without touching `chain`.
        let mut chain: Vec<usize> = Vec::new();
        for (handle, node) in nodes.iter() {
            let start_position = handle.arena_index() as usize - 1;
            if state[start_position] == 2 {
                continue;
            }
            let parent = node.parent();
            if !parent.is_valid() {
                state[start_position] = 2;
                continue;
            }
            let parent_position = parent.arena_index() as usize - 1;
            if state[parent_position] == 2 {
                state[start_position] = 2;
                continue;
            }
            if parent_position == start_position {
                return Err(input.error("hierarchy parent chain is cyclic"));
            }
            chain.clear();
            state[start_position] = 1;
            push_chain_slot(input, &mut chain, storage_length, start_position)?;
            let mut current = parent;
            while current.is_valid() {
                let position = current.arena_index() as usize - 1;
                match state[position] {
                    2 => break,
                    1 => return Err(input.error("hierarchy parent chain is cyclic")),
                    _ => {}
                }
                state[position] = 1;
                push_chain_slot(input, &mut chain, storage_length, position)?;
                current = nodes.get(current).parent();
            }
            for &position in &chain {
                state[position] = 2;
            }
        }
        Ok(Self {
            nodes,
            marker: PhantomData,
        })
    }
}

fn push_chain_slot<Context>(
    input: &mut record_storage::RecordReader<'_, Context>,
    chain: &mut Vec<usize>,
    storage_length: usize,
    position: usize,
) -> Result<(), record_storage::RecordError> {
    if chain.len() == chain.capacity() {
        let old_capacity = chain.capacity();
        let target_capacity = if old_capacity == 0 {
            16.min(storage_length)
        } else {
            old_capacity.saturating_mul(2).min(storage_length)
        };
        let growth = target_capacity.saturating_sub(old_capacity);
        let growth_bytes = growth
            .checked_mul(std::mem::size_of::<usize>())
            .ok_or_else(|| input.error("hierarchy validation allocation overflow"))?;
        input.allocate(growth_bytes)?;
        chain.reserve_exact(growth);
    }
    chain.push(position);
    Ok(())
}
