// Reusable flat POD per-machine arena (`PlainAffineArena`) for plain-affine
// ownership walks:
// - `RegionHandle(u32)` + append-only `RegionPool` (`RegionNode` 20B Copy +
//   `RegionChild` 24B Copy) replacing nested `Region { children: Vec<...> }`
//   trees with 6 canonical leaf sentinels (`0..6`) and flat slab-backed nodes.
// - `WorkState` + `EnteringTable` storing every block's entry frontier in flat
//   contiguous slabs (`regions_slab`, `erased_slab`, `active_slab`) with
//   in-place `meet_with` and zero per-block `Vec` allocations.
// - `ArrivalPool` reusing edge `WorkState`s and flat `actions`/`borrowed_header_ends`
//   slabs across blocks and machines.
// - Pooled in `MachineSemanticArena` (`offset = 0` reset between machines,
//   trimming only extreme outliers on drop).

use super::*;

/// Packed 4-byte handle into `RegionPool`. Every leaf state (empty `children`)
/// maps bijectively onto sentinels `0..7` so 98%+ of places allocate zero pool
/// nodes and copying a frontier's region table is a single flat `memcpy`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub(super) struct RegionHandle(u32);

impl RegionHandle {
    pub(super) const NONE: Self = Self(0);
    pub(super) const WHOLE_AVAILABLE: Self = Self(1);
    pub(super) const WHOLE_VACANT: Self = Self(2);
    pub(super) const WHOLE_INITIALIZING: Self = Self(3);
    pub(super) const WHOLE_COMPONENTS_AVAILABLE: Self = Self(4);
    pub(super) const WHOLE_COMPONENTS_VACANT: Self = Self(5);
    pub(super) const WHOLE_WINDOW_VACANT: Self = Self(6);
    const FIRST_NODE: u32 = 7;

    #[inline]
    pub(super) const fn from_bool(available: bool) -> Self {
        if available {
            Self::WHOLE_AVAILABLE
        } else {
            Self::WHOLE_VACANT
        }
    }

    #[inline]
    pub(super) const fn is_none(self) -> bool {
        self.0 == Self::NONE.0
    }

    #[inline]
    pub(super) const fn is_some(self) -> bool {
        self.0 != Self::NONE.0
    }

    #[inline]
    pub(super) const fn is_whole_available(self) -> bool {
        self.0 == Self::WHOLE_AVAILABLE.0
    }

    #[inline]
    pub(super) const fn is_whole_vacant_value(self) -> bool {
        self.0 == Self::WHOLE_VACANT.0
    }

    #[inline]
    pub(super) const fn is_leaf(self) -> bool {
        self.0 < Self::FIRST_NODE
    }

    #[inline]
    pub(super) const fn node_index(self) -> Option<usize> {
        if self.0 >= Self::FIRST_NODE {
            Some((self.0 - Self::FIRST_NODE) as usize)
        } else {
            None
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct RegionNode {
    mode: Mode,
    base: bool,
    whole: bool,
    children_start: u32,
    children_len: u32,
    unavailable_children: u32,
    partition_count: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct RegionChild {
    pub(super) segment: AffineSegment,
    pub(super) handle: RegionHandle,
}

#[derive(Default)]
struct RegionStorage {
    nodes: Vec<RegionNode>,
    children: Vec<RegionChild>,
    has_runtime_selector: bool,
}

impl RegionStorage {
    fn clear(&mut self) {
        self.nodes.clear();
        self.children.clear();
        self.has_runtime_selector = false;
    }

    fn trim_oversized(&mut self, node_limit: usize, child_limit: usize) {
        self.clear();
        if self.nodes.capacity() > node_limit {
            self.nodes = Vec::new();
        }
        if self.children.capacity() > child_limit {
            self.children = Vec::new();
        }
    }

    #[inline]
    fn mode(&self, handle: RegionHandle) -> Mode {
        debug_assert!(handle.is_some());
        match handle.0 {
            1 | 2 => Mode::Value,
            3 => Mode::Initializing,
            4 | 5 => Mode::Components,
            6 => Mode::WindowVacant,
            raw => self.nodes[(raw - RegionHandle::FIRST_NODE) as usize].mode,
        }
    }

    #[inline]
    fn base(&self, handle: RegionHandle) -> bool {
        debug_assert!(handle.is_some());
        match handle.0 {
            1 | 4 => true,
            2 | 3 | 5 | 6 => false,
            raw => self.nodes[(raw - RegionHandle::FIRST_NODE) as usize].base,
        }
    }

    #[inline]
    fn is_whole(&self, handle: RegionHandle) -> bool {
        debug_assert!(handle.is_some());
        match handle.0 {
            1 => true,
            2..=6 => false,
            raw => self.nodes[(raw - RegionHandle::FIRST_NODE) as usize].whole,
        }
    }

    #[inline]
    fn partition_count(&self, handle: RegionHandle) -> u32 {
        debug_assert!(handle.is_some());
        match handle.0 {
            1..=3 | 6 => 0,
            4 | 5 => 1,
            raw => self.nodes[(raw - RegionHandle::FIRST_NODE) as usize].partition_count,
        }
    }

    #[inline]
    fn unavailable_children(&self, handle: RegionHandle) -> u32 {
        debug_assert!(handle.is_some());
        match handle.node_index() {
            None => 0,
            Some(node_index) => self.nodes[node_index].unavailable_children,
        }
    }

    #[inline]
    fn children_range(&self, handle: RegionHandle) -> (usize, usize) {
        match handle.node_index() {
            None => (0, 0),
            Some(node_index) => {
                let node = self.nodes[node_index];
                let start = node.children_start as usize;
                (start, start + node.children_len as usize)
            }
        }
    }

    #[inline]
    fn children_of(&self, handle: RegionHandle) -> &[RegionChild] {
        let (start, end) = self.children_range(handle);
        &self.children[start..end]
    }

    #[inline]
    fn has_children(&self, handle: RegionHandle) -> bool {
        !handle.is_leaf()
    }

    #[inline]
    fn is_empty_vacant(&self, handle: RegionHandle) -> bool {
        matches!(handle.0, 2 | 3 | 5 | 6)
    }

    #[inline]
    fn is_prunable_child(&self, child: RegionHandle, parent_base: bool) -> bool {
        child == RegionHandle::from_bool(parent_base)
    }

    fn intern_node(
        &mut self,
        mut mode: Mode,
        base: bool,
        children_start: usize,
        children_len: usize,
        unavailable_children: u32,
        partition_count: u32,
    ) -> RegionHandle {
        if mode == Mode::Initializing && base && unavailable_children == 0 {
            mode = Mode::Value;
        }
        if children_len == 0 {
            return match (mode, base) {
                (Mode::Value, true) | (Mode::Initializing, true) | (Mode::WindowVacant, true) => {
                    RegionHandle::WHOLE_AVAILABLE
                }
                (Mode::Value, false) => RegionHandle::WHOLE_VACANT,
                (Mode::Initializing, false) => RegionHandle::WHOLE_INITIALIZING,
                (Mode::Components, true) => RegionHandle::WHOLE_COMPONENTS_AVAILABLE,
                (Mode::Components, false) => RegionHandle::WHOLE_COMPONENTS_VACANT,
                (Mode::WindowVacant, false) => RegionHandle::WHOLE_WINDOW_VACANT,
            };
        }
        let whole = mode == Mode::Value && base && unavailable_children == 0;
        if !self.has_runtime_selector {
            for child in &self.children[children_start..children_start + children_len] {
                if matches!(child.segment, AffineSegment::RuntimeIndex(_)) {
                    self.has_runtime_selector = true;
                    break;
                }
            }
        }
        let node_index = self.nodes.len();
        self.nodes.push(RegionNode {
            mode,
            base,
            whole,
            children_start: u32::try_from(children_start)
                .expect("region child slab offset fits in u32"),
            children_len: u32::try_from(children_len)
                .expect("region child slab length fits in u32"),
            unavailable_children,
            partition_count,
        });
        RegionHandle(
            u32::try_from(node_index)
                .expect("region node count fits in u32")
                .checked_add(RegionHandle::FIRST_NODE)
                .expect("region handle fits in u32"),
        )
    }

    fn eq_handles(&self, left: RegionHandle, right: RegionHandle) -> bool {
        if left == right {
            return true;
        }
        if left.is_leaf() || right.is_leaf() {
            return false;
        }
        let left_node = self.nodes[left.node_index().expect("non-leaf")];
        let right_node = self.nodes[right.node_index().expect("non-leaf")];
        if left_node.mode != right_node.mode
            || left_node.base != right_node.base
            || left_node.whole != right_node.whole
            || left_node.children_len != right_node.children_len
            || left_node.unavailable_children != right_node.unavailable_children
            || left_node.partition_count != right_node.partition_count
        {
            return false;
        }
        let left_children = self.children_of(left);
        let right_children = self.children_of(right);
        left_children
            .iter()
            .zip(right_children)
            .all(|(entry_left, entry_right)| {
                entry_left.segment == entry_right.segment
                    && self.eq_handles(entry_left.handle, entry_right.handle)
            })
    }

    fn available_static(&self, handle: RegionHandle, path: &[Segment]) -> bool {
        self.available_static_for(handle, path, Self::is_whole)
    }

    #[cfg(test)]
    fn tag_available_static(&self, handle: RegionHandle, path: &[Segment]) -> bool {
        self.available_static_for(handle, path, Self::is_tag_available)
    }

    #[inline]
    fn is_tag_available(&self, handle: RegionHandle) -> bool {
        self.mode(handle) == Mode::Value && self.base(handle)
    }

    fn available_static_for(
        &self,
        handle: RegionHandle,
        path: &[Segment],
        at: fn(&Self, RegionHandle) -> bool,
    ) -> bool {
        let Some((head, tail)) = path.split_first() else {
            return at(self, handle);
        };
        let children = self.children_of(handle);
        if children.is_empty() {
            return self.base(handle);
        }
        let key = AffineSegment::Static(*head);
        let Some(query) = key.index_selector() else {
            return match children.binary_search_by_key(&key, |child| child.segment) {
                Ok(position) => self.available_static_for(children[position].handle, tail, at),
                Err(_) => self.base(handle),
            };
        };
        let mut matched_equal = false;
        for child in children {
            let Some(existing) = child.segment.index_selector() else {
                continue;
            };
            match static_index_relation(query, existing) {
                IndexRelation::Equal => {
                    matched_equal = true;
                    if !self.available_static_for(child.handle, tail, at) {
                        return false;
                    }
                }
                IndexRelation::NotEqual => {}
                IndexRelation::Unknown => {
                    if !self.available_static_for(child.handle, tail, at) {
                        return false;
                    }
                }
            }
        }
        if matched_equal {
            true
        } else {
            self.base(handle)
        }
    }

    fn available_with(
        &self,
        handle: RegionHandle,
        path: &[AffineSegment],
        rel: &mut impl FnMut(IndexSelector, IndexSelector) -> IndexRelation,
    ) -> bool {
        self.available_for_with(handle, path, Self::is_whole, rel)
    }

    fn tag_available_with(
        &self,
        handle: RegionHandle,
        path: &[AffineSegment],
        rel: &mut impl FnMut(IndexSelector, IndexSelector) -> IndexRelation,
    ) -> bool {
        self.available_for_with(handle, path, Self::is_tag_available, rel)
    }

    fn available_for_with(
        &self,
        handle: RegionHandle,
        path: &[AffineSegment],
        at: fn(&Self, RegionHandle) -> bool,
        rel: &mut impl FnMut(IndexSelector, IndexSelector) -> IndexRelation,
    ) -> bool {
        let Some((head, tail)) = path.split_first() else {
            return at(self, handle);
        };
        if let AffineSegment::Window { start, end } = *head {
            // The window is only an observation. No path that extracts or
            // initializes storage may use it as an individual element.
            return tail.is_empty()
                && start <= end
                && self.base(handle)
                && self.children_of(handle).iter().all(|child| {
                    !child.segment.may_select_window(start, end) || at(self, child.handle)
                });
        }
        let children = self.children_of(handle);
        if children.is_empty() {
            return self.base(handle);
        }
        let Some(query) = head.index_selector() else {
            return match children.binary_search_by_key(head, |child| child.segment) {
                Ok(position) => self.available_for_with(children[position].handle, tail, at, rel),
                Err(_) => self.base(handle),
            };
        };
        let mut matched_equal = false;
        for child in children {
            let Some(existing) = child.segment.index_selector() else {
                continue;
            };
            match rel(query, existing) {
                IndexRelation::Equal => {
                    matched_equal = true;
                    if !self.available_for_with(child.handle, tail, at, rel) {
                        return false;
                    }
                }
                IndexRelation::NotEqual => {}
                IndexRelation::Unknown => {
                    if !self.available_for_with(child.handle, tail, at, rel) {
                        return false;
                    }
                }
            }
        }
        if matched_equal {
            true
        } else {
            self.base(handle)
        }
    }

    fn selected_with(
        &self,
        handle: RegionHandle,
        path: &[AffineSegment],
        rel: &mut impl FnMut(IndexSelector, IndexSelector) -> IndexRelation,
    ) -> Option<RegionHandle> {
        let Some((head, tail)) = path.split_first() else {
            return Some(handle);
        };
        let children = self.children_of(handle);
        if children.is_empty() {
            return None;
        }
        let Some(query) = head.index_selector() else {
            return match children.binary_search_by_key(head, |child| child.segment) {
                Ok(position) => self.selected_with(children[position].handle, tail, rel),
                Err(_) => None,
            };
        };
        for child in children {
            if let Some(existing) = child.segment.index_selector()
                && rel(query, existing) == IndexRelation::Equal
            {
                return self.selected_with(child.handle, tail, rel);
            }
        }
        None
    }

    fn moved_whole(&self, handle: RegionHandle, path: &[Segment]) -> bool {
        let Some((head, tail)) = path.split_first() else {
            return !self.base(handle) && !self.has_children(handle);
        };
        let children = self.children_of(handle);
        let key = AffineSegment::Static(*head);
        match children.binary_search_by_key(&key, |child| child.segment) {
            Ok(position) => self.moved_whole(children[position].handle, tail),
            Err(_) => !self.base(handle),
        }
    }

    fn view_static(&self, mut handle: RegionHandle, path: &[Segment]) -> RegionHandle {
        for segment in path {
            let children = self.children_of(handle);
            let key = AffineSegment::Static(*segment);
            match children.binary_search_by_key(&key, |child| child.segment) {
                Ok(position) => handle = children[position].handle,
                Err(_) => return RegionHandle::from_bool(self.base(handle)),
            }
        }
        handle
    }

    fn view_affine(&self, mut handle: RegionHandle, path: &[AffineSegment]) -> RegionHandle {
        for segment in path {
            let children = self.children_of(handle);
            match children.binary_search_by_key(segment, |child| child.segment) {
                Ok(position) => handle = children[position].handle,
                Err(_) => return RegionHandle::from_bool(self.base(handle)),
            }
        }
        handle
    }

    fn set_with(
        &mut self,
        handle: RegionHandle,
        path: &[AffineSegment],
        available: bool,
        rel: &mut impl FnMut(IndexSelector, IndexSelector) -> IndexRelation,
    ) -> RegionHandle {
        self.replace_with(handle, path, RegionHandle::from_bool(available), rel)
    }

    fn replace_with(
        &mut self,
        handle: RegionHandle,
        path: &[AffineSegment],
        replacement: RegionHandle,
        rel: &mut impl FnMut(IndexSelector, IndexSelector) -> IndexRelation,
    ) -> RegionHandle {
        let Some((head, tail)) = path.split_first() else {
            return replacement;
        };
        let mode = self.mode(handle);
        let base = self.base(handle);
        let old_partition_count = self.partition_count(handle);
        let old_unavail = self.unavailable_children(handle);
        let (start, end) = self.children_range(handle);
        let child_len = end - start;

        if let Some(query) = head.index_selector()
            && child_len > 0
        {
            let mut inline_matched: [(usize, RegionHandle); 8] = [(0, RegionHandle::NONE); 8];
            let mut inline_count = 0usize;
            let mut overflow_matched: Vec<(usize, RegionHandle)> = Vec::new();
            for offset in 0..child_len {
                let entry = self.children[start + offset];
                if let Some(existing) = entry.segment.index_selector()
                    && rel(query, existing) == IndexRelation::Equal
                {
                    if overflow_matched.is_empty() && inline_count < inline_matched.len() {
                        inline_matched[inline_count] = (offset, entry.handle);
                        inline_count += 1;
                    } else {
                        if overflow_matched.is_empty() {
                            overflow_matched.extend_from_slice(&inline_matched[..inline_count]);
                        }
                        overflow_matched.push((offset, entry.handle));
                    }
                }
            }
            let match_count = if overflow_matched.is_empty() {
                inline_count
            } else {
                overflow_matched.len()
            };
            if match_count > 0 {
                let mut any_changed = false;
                if overflow_matched.is_empty() {
                    for slot in &mut inline_matched[..inline_count] {
                        let old_child = slot.1;
                        let new_child = self.replace_with(old_child, tail, replacement, rel);
                        if new_child != old_child || self.is_prunable_child(new_child, base) {
                            any_changed = true;
                        }
                        slot.1 = new_child;
                    }
                } else {
                    for slot in &mut overflow_matched {
                        let old_child = slot.1;
                        let new_child = self.replace_with(old_child, tail, replacement, rel);
                        if new_child != old_child || self.is_prunable_child(new_child, base) {
                            any_changed = true;
                        }
                        slot.1 = new_child;
                    }
                }
                if !any_changed {
                    return handle;
                }
                let matched_slice: &[(usize, RegionHandle)] = if overflow_matched.is_empty() {
                    &inline_matched[..inline_count]
                } else {
                    &overflow_matched
                };
                let new_start = self.children.len();
                let mut new_unavail = 0u32;
                let mut new_partitions = u32::from(mode == Mode::Components);
                let mut match_cursor = 0usize;
                for offset in 0..child_len {
                    let entry = self.children[start + offset];
                    let updated = if match_cursor < matched_slice.len()
                        && matched_slice[match_cursor].0 == offset
                    {
                        let next_handle = matched_slice[match_cursor].1;
                        match_cursor += 1;
                        if self.is_prunable_child(next_handle, base) {
                            continue;
                        }
                        next_handle
                    } else {
                        entry.handle
                    };
                    new_unavail += u32::from(!self.is_whole(updated));
                    new_partitions += self.partition_count(updated);
                    self.children.push(RegionChild {
                        segment: entry.segment,
                        handle: updated,
                    });
                }
                let new_len = self.children.len() - new_start;
                return self.intern_node(
                    mode,
                    base,
                    new_start,
                    new_len,
                    new_unavail,
                    new_partitions,
                );
            }
        }

        let search = self.children[start..end].binary_search_by_key(head, |child| child.segment);
        match search {
            Ok(offset) => {
                let old_child = self.children[start + offset].handle;
                let new_child = self.replace_with(old_child, tail, replacement, rel);
                if new_child == old_child {
                    return handle;
                }
                let was_unavail = u32::from(!self.is_whole(old_child));
                let old_child_partitions = self.partition_count(old_child);
                let pruned = self.is_prunable_child(new_child, base);
                let new_child_unavail = if pruned {
                    0
                } else {
                    u32::from(!self.is_whole(new_child))
                };
                let new_child_partitions = if pruned {
                    0
                } else {
                    self.partition_count(new_child)
                };
                let new_unavail = old_unavail + new_child_unavail - was_unavail;
                let new_partitions =
                    old_partition_count + new_child_partitions - old_child_partitions;
                let new_start = self.children.len();
                self.children.extend_from_within(start..start + offset);
                if !pruned {
                    self.children.push(RegionChild {
                        segment: *head,
                        handle: new_child,
                    });
                }
                self.children.extend_from_within(start + offset + 1..end);
                let new_len = self.children.len() - new_start;
                self.intern_node(mode, base, new_start, new_len, new_unavail, new_partitions)
            }
            Err(insert_offset) => {
                if self.is_prunable_child(replacement, base) {
                    return handle;
                }
                let new_child =
                    self.replace_with(RegionHandle::from_bool(base), tail, replacement, rel);
                if self.is_prunable_child(new_child, base) {
                    return handle;
                }
                let new_unavail = old_unavail + u32::from(!self.is_whole(new_child));
                let new_partitions = old_partition_count + self.partition_count(new_child);
                let new_start = self.children.len();
                self.children
                    .extend_from_within(start..start + insert_offset);
                self.children.push(RegionChild {
                    segment: *head,
                    handle: new_child,
                });
                self.children.extend_from_within(start + insert_offset..end);
                let new_len = self.children.len() - new_start;
                self.intern_node(mode, base, new_start, new_len, new_unavail, new_partitions)
            }
        }
    }

    fn set_mode_initializing(&mut self, handle: RegionHandle) -> RegionHandle {
        debug_assert!(handle.is_some());
        if self.mode(handle) == Mode::Initializing {
            return handle;
        }
        if handle.is_leaf() {
            return match handle.0 {
                1 => RegionHandle::WHOLE_AVAILABLE,
                2 | 3 | 5 | 6 => RegionHandle::WHOLE_INITIALIZING,
                4 => RegionHandle::WHOLE_AVAILABLE,
                _ => unreachable!("leaf handle is 1..=6"),
            };
        }
        let mut node = self.nodes[handle.node_index().expect("non-leaf")];
        if node.mode == Mode::Components {
            node.partition_count -= 1;
        }
        node.mode = Mode::Initializing;
        node.whole = false;
        let node_index = self.nodes.len();
        self.nodes.push(node);
        RegionHandle(
            u32::try_from(node_index)
                .expect("region node count fits in u32")
                .checked_add(RegionHandle::FIRST_NODE)
                .expect("region handle fits in u32"),
        )
    }

    fn mark_initializing(&mut self, handle: RegionHandle, path: &[AffineSegment]) -> RegionHandle {
        let Some((head, tail)) = path.split_first() else {
            if self.is_whole(handle) || self.mode(handle) == Mode::Initializing {
                return handle;
            }
            return self.set_mode_initializing(handle);
        };
        let (start, end) = self.children_range(handle);
        let Ok(offset) =
            self.children[start..end].binary_search_by_key(head, |child| child.segment)
        else {
            return handle;
        };
        let old_child = self.children[start + offset].handle;
        let new_child = self.mark_initializing(old_child, tail);
        if new_child == old_child {
            return handle;
        }
        let mode = self.mode(handle);
        let base = self.base(handle);
        let was_unavail = u32::from(!self.is_whole(old_child));
        let now_unavail = u32::from(!self.is_whole(new_child));
        let old_child_partitions = self.partition_count(old_child);
        let new_child_partitions = self.partition_count(new_child);
        let new_unavail = self.unavailable_children(handle) + now_unavail - was_unavail;
        let new_partitions =
            self.partition_count(handle) + new_child_partitions - old_child_partitions;
        let new_start = self.children.len();
        self.children.extend_from_within(start..start + offset);
        self.children.push(RegionChild {
            segment: *head,
            handle: new_child,
        });
        self.children.extend_from_within(start + offset + 1..end);
        let new_len = self.children.len() - new_start;
        self.intern_node(mode, base, new_start, new_len, new_unavail, new_partitions)
    }

    fn partition(&mut self, handle: RegionHandle, path: &[AffineSegment]) -> RegionHandle {
        let Some((head, tail)) = path.split_first() else {
            if self.mode(handle) == Mode::Components {
                return handle;
            }
            if handle.is_leaf() {
                return if self.base(handle) {
                    RegionHandle::WHOLE_COMPONENTS_AVAILABLE
                } else {
                    RegionHandle::WHOLE_COMPONENTS_VACANT
                };
            }
            let mut node = self.nodes[handle.node_index().expect("non-leaf")];
            node.mode = Mode::Components;
            node.partition_count += 1;
            node.whole = false;
            let node_index = self.nodes.len();
            self.nodes.push(node);
            return RegionHandle(
                u32::try_from(node_index)
                    .expect("region node count fits in u32")
                    .checked_add(RegionHandle::FIRST_NODE)
                    .expect("region handle fits in u32"),
            );
        };
        let mode = self.mode(handle);
        let base = self.base(handle);
        let old_unavail = self.unavailable_children(handle);
        let old_partitions = self.partition_count(handle);
        let (start, end) = self.children_range(handle);
        match self.children[start..end].binary_search_by_key(head, |child| child.segment) {
            Ok(offset) => {
                let old_child = self.children[start + offset].handle;
                let new_child = self.partition(old_child, tail);
                if new_child == old_child {
                    return handle;
                }
                let new_unavail = old_unavail + u32::from(!self.is_whole(new_child))
                    - u32::from(!self.is_whole(old_child));
                let new_partitions = old_partitions + self.partition_count(new_child)
                    - self.partition_count(old_child);
                let new_start = self.children.len();
                self.children.extend_from_within(start..start + offset);
                self.children.push(RegionChild {
                    segment: *head,
                    handle: new_child,
                });
                self.children.extend_from_within(start + offset + 1..end);
                let new_len = self.children.len() - new_start;
                self.intern_node(mode, base, new_start, new_len, new_unavail, new_partitions)
            }
            Err(insert_offset) => {
                let new_child = self.partition(RegionHandle::from_bool(base), tail);
                let new_unavail = old_unavail + u32::from(!self.is_whole(new_child));
                let new_partitions = old_partitions + self.partition_count(new_child);
                let new_start = self.children.len();
                self.children
                    .extend_from_within(start..start + insert_offset);
                self.children.push(RegionChild {
                    segment: *head,
                    handle: new_child,
                });
                self.children.extend_from_within(start + insert_offset..end);
                let new_len = self.children.len() - new_start;
                self.intern_node(mode, base, new_start, new_len, new_unavail, new_partitions)
            }
        }
    }

    fn initializing_with(
        &self,
        handle: RegionHandle,
        path: &[AffineSegment],
        rel: &mut impl FnMut(IndexSelector, IndexSelector) -> IndexRelation,
    ) -> bool {
        if self.is_whole(handle) {
            return false;
        }
        if self.mode(handle) == Mode::Initializing {
            return true;
        }
        let children = self.children_of(handle);
        if children.is_empty() {
            return false;
        }
        match path.split_first() {
            None => children
                .iter()
                .any(|child| self.initializing_with(child.handle, &[], rel)),
            Some((AffineSegment::Window { start, end }, [])) => children.iter().any(|child| {
                child.segment.may_select_window(*start, *end)
                    && self.initializing_with(child.handle, &[], rel)
            }),
            Some((head, tail)) => children.iter().any(|child| {
                (child.segment == *head
                    || child
                        .segment
                        .index_selector()
                        .zip(head.index_selector())
                        .is_some_and(|(existing, query)| {
                            rel(query, existing) != IndexRelation::NotEqual
                        }))
                    && self.initializing_with(child.handle, tail, rel)
            }),
        }
    }

    fn contains_partition_with(
        &self,
        handle: RegionHandle,
        path: &[AffineSegment],
        rel: &mut impl FnMut(IndexSelector, IndexSelector) -> IndexRelation,
    ) -> bool {
        if self.partition_count(handle) == 0 {
            return false;
        }
        let Some((head, tail)) = path.split_first() else {
            return true;
        };
        let children = self.children_of(handle);
        if let Some(query) = head.index_selector() {
            return children.iter().any(|child| {
                child.segment.index_selector().is_some_and(|existing| {
                    rel(query, existing) != IndexRelation::NotEqual
                        && self.contains_partition_with(child.handle, tail, rel)
                })
            });
        }
        children
            .binary_search_by_key(head, |child| child.segment)
            .is_ok_and(|position| {
                self.contains_partition_with(children[position].handle, tail, rel)
            })
    }

    fn contains_partition_static(&self, handle: RegionHandle, path: &[Segment]) -> bool {
        if self.partition_count(handle) == 0 {
            return false;
        }
        let Some((head, tail)) = path.split_first() else {
            return true;
        };
        let children = self.children_of(handle);
        let key = AffineSegment::Static(*head);
        if let Some(query) = key.index_selector() {
            return children.iter().any(|child| {
                child.segment.index_selector().is_some_and(|existing| {
                    static_index_relation(query, existing) != IndexRelation::NotEqual
                        && self.contains_partition_static(child.handle, tail)
                })
            });
        }
        children
            .binary_search_by_key(&key, |child| child.segment)
            .is_ok_and(|position| self.contains_partition_static(children[position].handle, tail))
    }

    fn same_partitions(&self, left: RegionHandle, right: RegionHandle) -> bool {
        if left == right {
            return true;
        }
        let left_count = self.partition_count(left);
        if left_count != self.partition_count(right) {
            return false;
        }
        if left_count == 0 {
            return true;
        }
        if (self.mode(left) == Mode::Components) != (self.mode(right) == Mode::Components) {
            return false;
        }
        let mut mine = self
            .children_of(left)
            .iter()
            .filter(|child| self.partition_count(child.handle) != 0);
        let mut theirs = self
            .children_of(right)
            .iter()
            .filter(|child| self.partition_count(child.handle) != 0);
        loop {
            match (mine.next(), theirs.next()) {
                (None, None) => return true,
                (Some(entry_left), Some(entry_right)) => {
                    if entry_left.segment != entry_right.segment
                        || !self.same_partitions(entry_left.handle, entry_right.handle)
                    {
                        return false;
                    }
                }
                _ => return false,
            }
        }
    }

    fn visit_vacancies(
        &self,
        handle: RegionHandle,
        prefix: &mut Vec<AffineSegment>,
        visit: &mut impl FnMut(&[AffineSegment]),
    ) {
        if !self.base(handle) {
            visit(prefix);
            return;
        }
        for child in self.children_of(handle) {
            if self.is_whole(child.handle) {
                continue;
            }
            prefix.push(child.segment);
            self.visit_vacancies(child.handle, prefix, visit);
            prefix.pop();
        }
    }

    fn collect_initializations(
        &self,
        handle: RegionHandle,
        prefix: &mut Vec<AffineSegment>,
        segments: &mut Vec<AffineSegment>,
        ranges: &mut Vec<(u32, u32)>,
    ) {
        if self.mode(handle) == Mode::Initializing {
            let start = u32::try_from(segments.len()).expect("init scratch fits in u32");
            segments.extend_from_slice(prefix);
            ranges.push((
                start,
                u32::try_from(prefix.len()).expect("path fits in u32"),
            ));
        } else if !self.is_whole(handle) {
            for child in self.children_of(handle) {
                prefix.push(child.segment);
                self.collect_initializations(child.handle, prefix, segments, ranges);
                prefix.pop();
            }
        }
    }

    fn try_for_each_vacancy<E>(
        &self,
        handle: RegionHandle,
        prefix: &mut Vec<AffineSegment>,
        visit: &mut impl FnMut(&[AffineSegment]) -> Result<(), E>,
    ) -> Result<(), E> {
        if !self.base(handle) {
            return visit(prefix);
        }
        for child in self.children_of(handle) {
            if self.is_whole(child.handle) {
                continue;
            }
            prefix.push(child.segment);
            self.try_for_each_vacancy(child.handle, prefix, visit)?;
            prefix.pop();
        }
        Ok(())
    }

    fn try_visit_vacancies<E>(
        &self,
        handle: RegionHandle,
        prefix: &mut Vec<AffineSegment>,
        visit: &mut impl FnMut(&[AffineSegment]) -> Result<std::ops::ControlFlow<()>, E>,
    ) -> Result<std::ops::ControlFlow<()>, E> {
        if !self.base(handle) {
            return visit(prefix);
        }
        for child in self.children_of(handle) {
            if self.is_whole(child.handle) {
                continue;
            }
            prefix.push(child.segment);
            let flow = self.try_visit_vacancies(child.handle, prefix, visit)?;
            prefix.pop();
            if flow.is_break() {
                return Ok(flow);
            }
        }
        Ok(std::ops::ControlFlow::Continue(()))
    }

    fn collect_runtime_selectors(
        &self,
        handle: RegionHandle,
        output: &mut Vec<semantic_vocabulary::ValueId>,
    ) {
        for child in self.children_of(handle) {
            if let AffineSegment::RuntimeIndex(value) = child.segment {
                output.push(value);
            }
            if self.has_children(child.handle) {
                self.collect_runtime_selectors(child.handle, output);
            }
        }
    }

    fn has_rebuilt_hole(&self, handle: RegionHandle) -> bool {
        if handle.is_leaf() {
            return false;
        }
        if !self.base(handle) {
            return true;
        }
        self.children_of(handle)
            .iter()
            .any(|child| self.has_rebuilt_hole(child.handle))
    }

    fn has_ambiguous_index_store(
        &self,
        handle: RegionHandle,
        path: &[AffineSegment],
        rel: &mut impl FnMut(IndexSelector, IndexSelector) -> IndexRelation,
    ) -> bool {
        let Some((head, tail)) = path.split_first() else {
            return false;
        };
        let children = self.children_of(handle);
        if children.is_empty() {
            return false;
        }
        let Some(query) = head.index_selector() else {
            return children
                .binary_search_by_key(head, |child| child.segment)
                .is_ok_and(|position| {
                    self.has_ambiguous_index_store(children[position].handle, tail, rel)
                });
        };
        let mut matched_equal = false;
        let mut saw_unknown_unavailable = false;
        for child in children {
            let Some(existing) = child.segment.index_selector() else {
                continue;
            };
            match rel(query, existing) {
                IndexRelation::Equal => {
                    matched_equal = true;
                    if self.has_ambiguous_index_store(child.handle, tail, rel) {
                        return true;
                    }
                }
                IndexRelation::NotEqual => {}
                IndexRelation::Unknown => {
                    if !self.available_with(child.handle, tail, rel) {
                        saw_unknown_unavailable = true;
                    }
                }
            }
        }
        !matched_equal && saw_unknown_unavailable
    }
}

/// Flat POD pool for all `RegionHandle` tries within a single machine walk.
/// Reused across machines via `PlainAffineArena` (`clear()` keeps warm capacity).
#[derive(Default)]
pub(super) struct RegionPool {
    storage: RegionStorage,
    scratch_segments: Vec<AffineSegment>,
    scratch_ranges: Vec<(u32, u32)>,
    scratch_prefix: Vec<AffineSegment>,
}

const REGION_NODE_RETENTION_LIMIT: usize = 8_192;
const REGION_CHILD_RETENTION_LIMIT: usize = 16_384;
const REGION_SCRATCH_RETENTION_LIMIT: usize = 1_024;

impl RegionPool {
    pub(super) fn clear(&mut self) {
        self.storage.clear();
        self.scratch_segments.clear();
        self.scratch_ranges.clear();
        self.scratch_prefix.clear();
    }

    pub(super) fn trim_oversized(&mut self) {
        self.storage
            .trim_oversized(REGION_NODE_RETENTION_LIMIT, REGION_CHILD_RETENTION_LIMIT);
        self.scratch_segments.clear();
        if self.scratch_segments.capacity() > REGION_SCRATCH_RETENTION_LIMIT {
            self.scratch_segments = Vec::new();
        }
        self.scratch_ranges.clear();
        if self.scratch_ranges.capacity() > REGION_SCRATCH_RETENTION_LIMIT {
            self.scratch_ranges = Vec::new();
        }
        self.scratch_prefix.clear();
        if self.scratch_prefix.capacity() > REGION_SCRATCH_RETENTION_LIMIT {
            self.scratch_prefix = Vec::new();
        }
    }

    #[inline]
    pub(super) fn mode(&self, handle: RegionHandle) -> Mode {
        self.storage.mode(handle)
    }

    #[inline]
    pub(super) fn base(&self, handle: RegionHandle) -> bool {
        self.storage.base(handle)
    }

    #[inline]
    pub(super) fn is_whole(&self, handle: RegionHandle) -> bool {
        self.storage.is_whole(handle)
    }

    #[cfg(test)]
    #[inline]
    pub(super) fn partition_count(&self, handle: RegionHandle) -> u32 {
        self.storage.partition_count(handle)
    }

    #[inline]
    pub(super) fn children_of(&self, handle: RegionHandle) -> &[RegionChild] {
        self.storage.children_of(handle)
    }

    #[inline]
    pub(super) fn has_children(&self, handle: RegionHandle) -> bool {
        self.storage.has_children(handle)
    }

    #[inline]
    pub(super) fn has_runtime_selector(&self) -> bool {
        self.storage.has_runtime_selector
    }

    #[inline]
    pub(super) fn is_empty_vacant(&self, handle: RegionHandle) -> bool {
        self.storage.is_empty_vacant(handle)
    }

    #[inline]
    pub(super) const fn is_window_vacant(&self, handle: RegionHandle) -> bool {
        handle.0 == RegionHandle::WHOLE_WINDOW_VACANT.0
    }

    #[inline]
    pub(super) fn eq_handles(&self, left: RegionHandle, right: RegionHandle) -> bool {
        self.storage.eq_handles(left, right)
    }

    #[inline]
    pub(super) fn available_static(&self, handle: RegionHandle, path: &[Segment]) -> bool {
        self.storage.available_static(handle, path)
    }

    #[cfg(test)]
    #[inline]
    pub(super) fn tag_available_static(&self, handle: RegionHandle, path: &[Segment]) -> bool {
        self.storage.tag_available_static(handle, path)
    }

    #[inline]
    pub(super) fn available_with(
        &self,
        handle: RegionHandle,
        path: &[AffineSegment],
        rel: &mut impl FnMut(IndexSelector, IndexSelector) -> IndexRelation,
    ) -> bool {
        self.storage.available_with(handle, path, rel)
    }

    #[inline]
    pub(super) fn tag_available_with(
        &self,
        handle: RegionHandle,
        path: &[AffineSegment],
        rel: &mut impl FnMut(IndexSelector, IndexSelector) -> IndexRelation,
    ) -> bool {
        self.storage.tag_available_with(handle, path, rel)
    }

    #[inline]
    pub(super) fn selected_with(
        &self,
        handle: RegionHandle,
        path: &[AffineSegment],
        rel: &mut impl FnMut(IndexSelector, IndexSelector) -> IndexRelation,
    ) -> Option<RegionHandle> {
        self.storage.selected_with(handle, path, rel)
    }

    #[inline]
    pub(super) fn moved_whole(&self, handle: RegionHandle, path: &[Segment]) -> bool {
        self.storage.moved_whole(handle, path)
    }

    #[cfg(test)]
    pub(super) fn qualification_survives(
        &self,
        handle: RegionHandle,
        path: &[Segment],
        mut active_case: impl FnMut(&[Segment]) -> Result<semantic_vocabulary::StructuralCaseId, Error>,
    ) -> Result<bool, Error> {
        if self.moved_whole(handle, path) {
            return Ok(false);
        }
        for (position, segment) in path.iter().enumerate() {
            if let Segment::Case(case) = segment
                && active_case(&path[..position])? != *case
            {
                return Ok(false);
            }
        }
        Ok(true)
    }

    #[inline]
    pub(super) fn view_static(&self, handle: RegionHandle, path: &[Segment]) -> RegionHandle {
        self.storage.view_static(handle, path)
    }

    #[inline]
    pub(super) fn view_affine(&self, handle: RegionHandle, path: &[AffineSegment]) -> RegionHandle {
        self.storage.view_affine(handle, path)
    }

    #[cfg(test)]
    pub(super) fn set_static(
        &mut self,
        handle: RegionHandle,
        path: &[Segment],
        available: bool,
    ) -> RegionHandle {
        let affine = static_path(path);
        self.storage
            .set_with(handle, &affine, available, &mut static_index_relation)
    }

    #[inline]
    pub(super) fn set_with(
        &mut self,
        handle: RegionHandle,
        path: &[AffineSegment],
        available: bool,
        rel: &mut impl FnMut(IndexSelector, IndexSelector) -> IndexRelation,
    ) -> RegionHandle {
        self.storage.set_with(handle, path, available, rel)
    }

    #[inline]
    pub(super) fn replace_with(
        &mut self,
        handle: RegionHandle,
        path: &[AffineSegment],
        replacement: RegionHandle,
        rel: &mut impl FnMut(IndexSelector, IndexSelector) -> IndexRelation,
    ) -> RegionHandle {
        self.storage.replace_with(handle, path, replacement, rel)
    }

    #[inline]
    pub(super) fn set_mode_initializing(&mut self, handle: RegionHandle) -> RegionHandle {
        self.storage.set_mode_initializing(handle)
    }

    #[inline]
    pub(super) fn initializing_at_root(&self, handle: RegionHandle) -> bool {
        match handle.0 {
            1 | 2 | 4 | 5 | 6 => false,
            3 => true,
            _ => self
                .storage
                .initializing_with(handle, &[], &mut static_index_relation),
        }
    }

    #[inline]
    pub(super) fn initializing_at(&self, handle: RegionHandle, path: &[AffineSegment]) -> bool {
        self.storage
            .initializing_with(handle, path, &mut static_index_relation)
    }

    #[inline]
    pub(super) fn initializing_with(
        &self,
        handle: RegionHandle,
        path: &[AffineSegment],
        rel: &mut impl FnMut(IndexSelector, IndexSelector) -> IndexRelation,
    ) -> bool {
        self.storage.initializing_with(handle, path, rel)
    }

    #[inline]
    pub(super) fn partition(
        &mut self,
        handle: RegionHandle,
        path: &[AffineSegment],
    ) -> RegionHandle {
        self.storage.partition(handle, path)
    }

    #[inline]
    pub(super) fn contains_partition_static(&self, handle: RegionHandle, path: &[Segment]) -> bool {
        self.storage.contains_partition_static(handle, path)
    }

    #[inline]
    pub(super) fn contains_partition_with(
        &self,
        handle: RegionHandle,
        path: &[AffineSegment],
        rel: &mut impl FnMut(IndexSelector, IndexSelector) -> IndexRelation,
    ) -> bool {
        self.storage.contains_partition_with(handle, path, rel)
    }

    #[inline]
    pub(super) fn same_partitions(&self, left: RegionHandle, right: RegionHandle) -> bool {
        self.storage.same_partitions(left, right)
    }

    /// What both regions hold available: every part either has vacated is vacant.
    /// Preserves exact rebuilt-hole, `Mode::WindowVacant`, and `Mode::Initializing` semantics.
    pub(super) fn intersection(&mut self, left: RegionHandle, right: RegionHandle) -> RegionHandle {
        if right == RegionHandle::WHOLE_AVAILABLE || self.storage.eq_handles(left, right) {
            return left;
        }
        if left == RegionHandle::WHOLE_WINDOW_VACANT || right == RegionHandle::WHOLE_WINDOW_VACANT {
            return RegionHandle::WHOLE_WINDOW_VACANT;
        }
        if right == RegionHandle::WHOLE_VACANT {
            return RegionHandle::WHOLE_VACANT;
        }
        if right == RegionHandle::WHOLE_INITIALIZING {
            return RegionHandle::WHOLE_INITIALIZING;
        }
        let Self {
            storage,
            scratch_segments,
            scratch_ranges,
            scratch_prefix,
        } = self;

        scratch_segments.clear();
        scratch_ranges.clear();
        scratch_prefix.clear();
        storage.visit_vacancies(right, scratch_prefix, &mut |path| {
            let start = u32::try_from(scratch_segments.len()).expect("vacancy scratch fits in u32");
            scratch_segments.extend_from_slice(path);
            scratch_ranges.push((start, u32::try_from(path.len()).expect("path fits in u32")));
        });
        let mut both = left;
        for &(start, len) in scratch_ranges.iter() {
            let start = start as usize;
            let end = start + len as usize;
            both = storage.set_with(
                both,
                &scratch_segments[start..end],
                false,
                &mut static_index_relation,
            );
        }

        scratch_segments.clear();
        scratch_ranges.clear();
        scratch_prefix.clear();
        storage.collect_initializations(right, scratch_prefix, scratch_segments, scratch_ranges);
        for &(start, len) in scratch_ranges.iter() {
            let start = start as usize;
            let end = start + len as usize;
            both = storage.mark_initializing(both, &scratch_segments[start..end]);
        }
        both
    }

    pub(super) fn try_for_each_vacancy<E>(
        &self,
        handle: RegionHandle,
        prefix: &mut Vec<AffineSegment>,
        visit: &mut impl FnMut(&[AffineSegment]) -> Result<(), E>,
    ) -> Result<(), E> {
        self.storage.try_for_each_vacancy(handle, prefix, visit)
    }

    pub(super) fn try_visit_vacancies<E>(
        &self,
        handle: RegionHandle,
        prefix: &mut Vec<AffineSegment>,
        visit: &mut impl FnMut(&[AffineSegment]) -> Result<std::ops::ControlFlow<()>, E>,
    ) -> Result<std::ops::ControlFlow<()>, E> {
        self.storage.try_visit_vacancies(handle, prefix, visit)
    }

    #[cfg(test)]
    pub(super) fn vacancies(
        &self,
        handle: RegionHandle,
        prefix: &mut Vec<AffineSegment>,
        output: &mut Vec<Vec<AffineSegment>>,
    ) {
        self.storage
            .visit_vacancies(handle, prefix, &mut |path| output.push(path.to_vec()));
    }

    #[inline]
    pub(super) fn collect_runtime_selectors(
        &self,
        handle: RegionHandle,
        output: &mut Vec<semantic_vocabulary::ValueId>,
    ) {
        self.storage.collect_runtime_selectors(handle, output);
    }

    #[inline]
    pub(super) fn has_rebuilt_hole(&self, handle: RegionHandle) -> bool {
        self.storage.has_rebuilt_hole(handle)
    }

    #[inline]
    pub(super) fn has_ambiguous_index_store(
        &self,
        handle: RegionHandle,
        path: &[AffineSegment],
        rel: &mut impl FnMut(IndexSelector, IndexSelector) -> IndexRelation,
    ) -> bool {
        self.storage.has_ambiguous_index_store(handle, path, rel)
    }
}

/// Active frontier working state reused across blocks and edges with zero
/// per-block `Vec` allocations. Maintains compact `u64` live/non-whole bitsets
/// in lockstep with `regions` when `bitsets_synced` is true so copies, loads,
/// stores, join checks, and open-window checks scale with actually-live slots
/// rather than total places or total borrowed headers in the machine.
#[derive(Debug, Clone, Default, Eq)]
pub(super) struct WorkState {
    pub(super) regions: Vec<RegionHandle>,
    pub(super) live_bits: Vec<u64>,
    pub(super) non_whole_bits: Vec<u64>,
    pub(super) live_count: usize,
    pub(super) bitsets_synced: bool,
    pub(super) erased_sources: Vec<Option<bool>>,
    pub(super) active: Vec<PlaceId>,
    pub(super) claims: claims::ClaimsState,
    pub(super) residents: resident::Contents,
}

impl PartialEq for WorkState {
    fn eq(&self, other: &Self) -> bool {
        self.regions == other.regions
            && self.erased_sources == other.erased_sources
            && self.active == other.active
            && self.claims == other.claims
            && self.residents == other.residents
    }
}

const WORK_STATE_RETENTION_LIMIT: usize = 4_096;

impl WorkState {
    pub(super) fn clear(&mut self) {
        self.regions.clear();
        self.live_bits.clear();
        self.non_whole_bits.clear();
        self.live_count = 0;
        self.bitsets_synced = false;
        self.erased_sources.clear();
        self.active.clear();
        self.claims.clear();
        self.residents.clear();
    }

    pub(super) fn init_regions_from_roots(&mut self, roots: &[Option<Root>]) {
        let place_count = roots.len();
        let words = place_count.div_ceil(64);
        self.regions.clear();
        self.regions.reserve(place_count);
        self.live_bits.clear();
        self.live_bits.resize(words, 0);
        self.non_whole_bits.clear();
        self.non_whole_bits.resize(words, 0);
        self.live_count = 0;
        for (raw, root) in roots.iter().enumerate() {
            if root.as_ref().is_some_and(|root| root.parameter) {
                self.regions.push(RegionHandle::WHOLE_AVAILABLE);
                self.live_bits[raw >> 6] |= 1u64 << (raw & 63);
                self.live_count += 1;
            } else {
                self.regions.push(RegionHandle::NONE);
            }
        }
        self.bitsets_synced = true;
    }

    #[inline]
    pub(super) fn set_region(&mut self, raw: usize, handle: RegionHandle) {
        let previous = self.regions[raw];
        if previous == handle {
            return;
        }
        self.regions[raw] = handle;
        if self.bitsets_synced {
            let word = raw >> 6;
            let bit = 1u64 << (raw & 63);
            let was_live = previous.is_some();
            let is_live = handle.is_some();
            if was_live != is_live {
                if is_live {
                    self.live_bits[word] |= bit;
                    self.live_count += 1;
                } else {
                    self.live_bits[word] &= !bit;
                    self.live_count -= 1;
                }
            }
            if is_live && handle != RegionHandle::WHOLE_AVAILABLE {
                self.non_whole_bits[word] |= bit;
            } else {
                self.non_whole_bits[word] &= !bit;
            }
        }
    }

    #[inline]
    pub(super) fn take_region(&mut self, raw: usize) -> RegionHandle {
        let previous = self.regions[raw];
        if previous.is_some() {
            self.set_region(raw, RegionHandle::NONE);
        }
        previous
    }

    #[inline]
    pub(super) fn has_any_non_whole(&self) -> bool {
        !self.bitsets_synced || self.non_whole_bits.iter().any(|&word| word != 0)
    }

    #[cfg(test)]
    pub(super) fn sync_bitsets_from_regions(&mut self) {
        let words = self.regions.len().div_ceil(64);
        self.live_bits.clear();
        self.live_bits.resize(words, 0);
        self.non_whole_bits.clear();
        self.non_whole_bits.resize(words, 0);
        self.live_count = 0;
        for (raw, &handle) in self.regions.iter().enumerate() {
            if handle.is_some() {
                let word = raw >> 6;
                let bit = 1u64 << (raw & 63);
                self.live_bits[word] |= bit;
                self.live_count += 1;
                if handle != RegionHandle::WHOLE_AVAILABLE {
                    self.non_whole_bits[word] |= bit;
                }
            }
        }
        self.bitsets_synced = true;
    }

    pub(super) fn copy_from(&mut self, source: &Self) {
        self.regions.clear();
        self.regions.extend_from_slice(&source.regions);
        self.live_bits.clear();
        self.live_bits.extend_from_slice(&source.live_bits);
        self.non_whole_bits.clear();
        self.non_whole_bits
            .extend_from_slice(&source.non_whole_bits);
        self.live_count = source.live_count;
        self.bitsets_synced = source.bitsets_synced;
        self.erased_sources.clear();
        self.erased_sources
            .extend_from_slice(&source.erased_sources);
        self.active.clear();
        self.active.extend_from_slice(&source.active);
        self.claims.copy_from(&source.claims);
        self.residents.copy_from(&source.residents);
    }

    /// Sparse copy preserving exact dense `regions` contents while touching
    /// only set bits in `live_bits` (or `borrowed_roots` + `active` for manual
    /// test states without synced bitsets).
    pub(super) fn copy_from_sparse(&mut self, source: &Self, borrowed_roots: &[usize]) {
        if self.regions.len() != source.regions.len() {
            self.copy_from(source);
            return;
        }
        if self.bitsets_synced
            && source.bitsets_synced
            && self.live_bits.len() == source.live_bits.len()
        {
            for (word_index, (&dst_word, &src_word)) in
                self.live_bits.iter().zip(&source.live_bits).enumerate()
            {
                let base = word_index << 6;
                let mut clear_mask = dst_word & !src_word;
                while clear_mask != 0 {
                    let bit = clear_mask.trailing_zeros() as usize;
                    clear_mask &= clear_mask - 1;
                    self.regions[base + bit] = RegionHandle::NONE;
                }
                let mut copy_mask = src_word;
                while copy_mask != 0 {
                    let bit = copy_mask.trailing_zeros() as usize;
                    copy_mask &= copy_mask - 1;
                    let raw = base + bit;
                    self.regions[raw] = source.regions[raw];
                }
            }
            self.live_bits.copy_from_slice(&source.live_bits);
            self.non_whole_bits.copy_from_slice(&source.non_whole_bits);
            self.live_count = source.live_count;
        } else {
            self.bitsets_synced = false;
            self.live_bits.clear();
            self.non_whole_bits.clear();
            self.live_count = 0;
            for &raw in borrowed_roots {
                self.regions[raw] = RegionHandle::NONE;
            }
            for &place in &self.active {
                let raw = (place.get() - 1) as usize;
                self.regions[raw] = RegionHandle::NONE;
            }
            for &raw in borrowed_roots {
                self.regions[raw] = source.regions[raw];
            }
            for &place in &source.active {
                let raw = (place.get() - 1) as usize;
                self.regions[raw] = source.regions[raw];
            }
        }
        if !source.erased_sources.is_empty() || !self.erased_sources.is_empty() {
            self.erased_sources.clear();
            self.erased_sources
                .extend_from_slice(&source.erased_sources);
        }
        self.active.clear();
        self.active.extend_from_slice(&source.active);
        self.claims.copy_from(&source.claims);
        self.residents.copy_from(&source.residents);
    }

    pub(super) fn trim_oversized(&mut self) {
        self.clear();
        if self.regions.capacity() > WORK_STATE_RETENTION_LIMIT {
            self.regions = Vec::new();
        }
        if self.live_bits.capacity() > WORK_STATE_RETENTION_LIMIT / 64 {
            self.live_bits = Vec::new();
        }
        if self.non_whole_bits.capacity() > WORK_STATE_RETENTION_LIMIT / 64 {
            self.non_whole_bits = Vec::new();
        }
        if self.erased_sources.capacity() > WORK_STATE_RETENTION_LIMIT {
            self.erased_sources = Vec::new();
        }
        if self.active.capacity() > WORK_STATE_RETENTION_LIMIT {
            self.active = Vec::new();
        }
    }

    #[cfg(test)]
    pub(super) fn eq_in(&self, other: &Self, pool: &RegionPool) -> bool {
        self.regions.len() == other.regions.len()
            && self.erased_sources == other.erased_sources
            && self.active == other.active
            && self.claims == other.claims
            && self.residents == other.residents
            && self
                .regions
                .iter()
                .zip(&other.regions)
                .all(|(&left, &right)| pool.eq_handles(left, right))
    }

    #[cfg(test)]
    pub(super) fn meet_in(&self, other: &Self, pool: &mut RegionPool) -> Result<Self, Error> {
        let mut table = EnteringTable::default();
        table.reset_for(1, self.regions.len(), self.erased_sources.len());
        table.store_from(0, self);
        let mut scratch_active = Vec::new();
        table.meet_with(0, other, None, pool, &mut scratch_active)?;
        let mut joined = Self::default();
        table.load_into(0, &mut joined);
        Ok(joined)
    }
}

/// Per-block sparse header inside `EnteringTable`. Storing only non-`NONE`
/// region handles and `Some(_)` erased entries turns `O(B * P)` slab zeroing,
/// copying, and meeting into `O(B * K_live)`.
#[derive(Clone, Copy)]
struct EnteringBlock {
    present: bool,
    region_start: u32,
    region_len: u32,
    erased_start: u32,
    erased_len: u32,
    active_start: u32,
    active_len: u32,
    claims_slot: u32,
    residents_slot: u32,
}

impl EnteringBlock {
    const EMPTY: Self = Self {
        present: false,
        region_start: 0,
        region_len: 0,
        erased_start: 0,
        erased_len: 0,
        active_start: 0,
        active_len: 0,
        claims_slot: UNSET_SLOT,
        residents_slot: UNSET_SLOT,
    };
}

#[inline]
fn region_at_sorted_slice(entries: &[(u32, RegionHandle)], target_slot: u32) -> RegionHandle {
    if entries.len() <= 12 {
        for &(slot, handle) in entries {
            if slot == target_slot {
                return handle;
            }
            if slot > target_slot {
                break;
            }
        }
        return RegionHandle::NONE;
    }
    match entries.binary_search_by_key(&target_slot, |&(slot, _)| slot) {
        Ok(entry_index) => entries[entry_index].1,
        Err(_) => RegionHandle::NONE,
    }
}

/// Flat sparse CSR table of per-block entering frontiers, replacing dense
/// `block_count * place_count` slabs. Each block records only its non-`NONE`
/// `(slot, RegionHandle)` entries (sorted by `slot`) and `Some(retired)`
/// erased-source entries, and `meet_with` shrinks each block's slice in place.
#[derive(Default)]
pub(super) struct EnteringTable {
    block_count: usize,
    place_count: usize,
    erased_len: usize,
    blocks: Vec<EnteringBlock>,
    region_entries: Vec<(u32, RegionHandle)>,
    erased_entries: Vec<(u32, bool)>,
    active_slab: Vec<PlaceId>,
    claims_pool: Vec<claims::ClaimsState>,
    residents_pool: Vec<resident::Contents>,
    scratch_live_bits: Vec<u64>,
}

const UNSET_SLOT: u32 = u32::MAX;
const ENTERING_SLAB_RETENTION_LIMIT: usize = 65_536;
const ENTERING_BLOCK_RETENTION_LIMIT: usize = 4_096;

impl EnteringTable {
    pub(super) fn reset_for(&mut self, block_count: usize, place_count: usize, erased_len: usize) {
        self.block_count = block_count;
        self.place_count = place_count;
        self.erased_len = erased_len;
        self.blocks.clear();
        self.blocks.resize(block_count, EnteringBlock::EMPTY);
        self.region_entries.clear();
        self.erased_entries.clear();
        self.active_slab.clear();
        self.claims_pool.clear();
        self.residents_pool.clear();
        let words = place_count.div_ceil(64);
        if self.scratch_live_bits.len() < words {
            self.scratch_live_bits.resize(words, 0);
        }
    }

    pub(super) fn clear(&mut self) {
        self.block_count = 0;
        self.place_count = 0;
        self.erased_len = 0;
        self.blocks.clear();
        self.region_entries.clear();
        self.erased_entries.clear();
        self.active_slab.clear();
        self.claims_pool.clear();
        self.residents_pool.clear();
        self.scratch_live_bits.clear();
    }

    pub(super) fn trim_oversized(&mut self) {
        self.clear();
        if self.blocks.capacity() > ENTERING_BLOCK_RETENTION_LIMIT {
            self.blocks = Vec::new();
        }
        if self.region_entries.capacity() > ENTERING_SLAB_RETENTION_LIMIT {
            self.region_entries = Vec::new();
        }
        if self.erased_entries.capacity() > ENTERING_SLAB_RETENTION_LIMIT {
            self.erased_entries = Vec::new();
        }
        if self.active_slab.capacity() > ENTERING_SLAB_RETENTION_LIMIT {
            self.active_slab = Vec::new();
        }
        if self.claims_pool.capacity() > 64 {
            self.claims_pool = Vec::new();
        }
        if self.residents_pool.capacity() > 64 {
            self.residents_pool = Vec::new();
        }
        if self.scratch_live_bits.capacity() > WORK_STATE_RETENTION_LIMIT / 64 {
            self.scratch_live_bits = Vec::new();
        }
    }

    #[inline]
    pub(super) fn is_present(&self, block_slot: usize) -> bool {
        self.blocks
            .get(block_slot)
            .is_some_and(|block| block.present)
    }

    #[inline]
    pub(super) fn region_at(&self, block_slot: usize, raw: usize) -> RegionHandle {
        let block = self.blocks[block_slot];
        debug_assert!(block.present);
        let start = block.region_start as usize;
        let end = start + block.region_len as usize;
        let Ok(target_slot) = u32::try_from(raw) else {
            return RegionHandle::NONE;
        };
        region_at_sorted_slice(&self.region_entries[start..end], target_slot)
    }

    #[cfg(test)]
    pub(super) fn load_into(&self, block_slot: usize, destination: &mut WorkState) {
        let block = self.blocks[block_slot];
        debug_assert!(block.present);
        destination.regions.clear();
        destination
            .regions
            .resize(self.place_count, RegionHandle::NONE);
        let region_start = block.region_start as usize;
        let region_end = region_start + block.region_len as usize;
        for &(raw, handle) in &self.region_entries[region_start..region_end] {
            destination.regions[raw as usize] = handle;
        }
        destination.erased_sources.clear();
        if self.erased_len > 0 {
            destination.erased_sources.resize(self.erased_len, None);
            let erased_start = block.erased_start as usize;
            let erased_end = erased_start + block.erased_len as usize;
            for &(raw, retired) in &self.erased_entries[erased_start..erased_end] {
                destination.erased_sources[raw as usize] = Some(retired);
            }
        }
        self.load_metadata_into(block, destination);
    }

    pub(super) fn load_into_sparse(
        &self,
        block_slot: usize,
        destination: &mut WorkState,
        borrowed_roots: &[usize],
    ) {
        let block = self.blocks[block_slot];
        debug_assert!(block.present);
        let words = self.place_count.div_ceil(64);
        if destination.regions.len() != self.place_count {
            destination.regions.clear();
            destination
                .regions
                .resize(self.place_count, RegionHandle::NONE);
            destination.live_bits.clear();
            destination.live_bits.resize(words, 0);
            destination.non_whole_bits.clear();
            destination.non_whole_bits.resize(words, 0);
            destination.live_count = 0;
            destination.bitsets_synced = true;
        } else if destination.bitsets_synced && destination.live_bits.len() == words {
            for (word_index, word) in destination.live_bits.iter_mut().enumerate() {
                let mut mask = *word;
                if mask != 0 {
                    *word = 0;
                    let base = word_index << 6;
                    while mask != 0 {
                        let bit = mask.trailing_zeros() as usize;
                        mask &= mask - 1;
                        destination.regions[base + bit] = RegionHandle::NONE;
                    }
                }
            }
            destination.non_whole_bits.fill(0);
            destination.live_count = 0;
        } else {
            for &raw in borrowed_roots {
                destination.regions[raw] = RegionHandle::NONE;
            }
            for &place in &destination.active {
                let raw = (place.get() - 1) as usize;
                destination.regions[raw] = RegionHandle::NONE;
            }
            destination.live_bits.clear();
            destination.live_bits.resize(words, 0);
            destination.non_whole_bits.clear();
            destination.non_whole_bits.resize(words, 0);
            destination.live_count = 0;
            destination.bitsets_synced = true;
        }
        let region_start = block.region_start as usize;
        let region_end = region_start + block.region_len as usize;
        for &(raw, handle) in &self.region_entries[region_start..region_end] {
            destination.set_region(raw as usize, handle);
        }
        if self.erased_len == 0 {
            destination.erased_sources.clear();
        } else {
            if destination.erased_sources.len() != self.erased_len {
                destination.erased_sources.clear();
                destination.erased_sources.resize(self.erased_len, None);
            }
            let erased_start = block.erased_start as usize;
            let erased_end = erased_start + block.erased_len as usize;
            for &(raw, retired) in &self.erased_entries[erased_start..erased_end] {
                destination.erased_sources[raw as usize] = Some(retired);
            }
        }
        self.load_metadata_into(block, destination);
    }

    #[inline]
    fn load_metadata_into(&self, block: EnteringBlock, destination: &mut WorkState) {
        let active_start = block.active_start as usize;
        let active_end = active_start + block.active_len as usize;
        destination.active.clear();
        destination
            .active
            .extend_from_slice(&self.active_slab[active_start..active_end]);
        if block.claims_slot == UNSET_SLOT {
            destination.claims.clear();
        } else {
            destination
                .claims
                .copy_from(&self.claims_pool[block.claims_slot as usize]);
        }
        if block.residents_slot == UNSET_SLOT {
            destination.residents.clear();
        } else {
            destination
                .residents
                .copy_from(&self.residents_pool[block.residents_slot as usize]);
        }
    }

    pub(super) fn store_from(&mut self, block_slot: usize, source: &WorkState) {
        debug_assert_eq!(source.regions.len(), self.place_count);
        debug_assert_eq!(source.erased_sources.len(), self.erased_len);
        let region_start = self.region_entries.len();
        for (raw, &handle) in source.regions.iter().enumerate() {
            if handle.is_some() {
                self.region_entries.push((raw as u32, handle));
            }
        }
        let region_len = self.region_entries.len() - region_start;
        self.store_tail(block_slot, source, region_start, region_len);
    }

    pub(super) fn store_from_sparse(
        &mut self,
        block_slot: usize,
        source: &WorkState,
        borrowed_roots: &[usize],
    ) {
        debug_assert_eq!(source.regions.len(), self.place_count);
        debug_assert_eq!(source.erased_sources.len(), self.erased_len);
        let region_start = self.region_entries.len();
        if source.bitsets_synced {
            for (word_index, &word) in source.live_bits.iter().enumerate() {
                let mut mask = word;
                let base = word_index << 6;
                while mask != 0 {
                    let bit = mask.trailing_zeros() as usize;
                    mask &= mask - 1;
                    let raw = base + bit;
                    let handle = source.regions[raw];
                    debug_assert!(handle.is_some());
                    self.region_entries.push((raw as u32, handle));
                }
            }
        } else {
            for &raw in borrowed_roots {
                let handle = source.regions[raw];
                if handle.is_some() {
                    self.region_entries.push((raw as u32, handle));
                }
            }
            for &place in &source.active {
                let raw = (place.get() - 1) as usize;
                let handle = source.regions[raw];
                if handle.is_some() {
                    self.region_entries.push((raw as u32, handle));
                }
            }
            let slice = &mut self.region_entries[region_start..];
            if slice.len() > 1 {
                if !slice.is_sorted_by_key(|&(slot, _)| slot) {
                    slice.sort_unstable_by_key(|&(slot, _)| slot);
                }
                let mut write_cursor = 1usize;
                for read_cursor in 1..slice.len() {
                    if slice[read_cursor].0 != slice[write_cursor - 1].0 {
                        slice[write_cursor] = slice[read_cursor];
                        write_cursor += 1;
                    }
                }
                self.region_entries.truncate(region_start + write_cursor);
            }
        }
        let region_len = self.region_entries.len() - region_start;
        self.store_tail(block_slot, source, region_start, region_len);
    }

    fn store_tail(
        &mut self,
        block_slot: usize,
        source: &WorkState,
        region_start: usize,
        region_len: usize,
    ) {
        let erased_start = self.erased_entries.len();
        if self.erased_len > 0 {
            for (raw, &entry) in source.erased_sources.iter().enumerate() {
                if let Some(retired) = entry {
                    self.erased_entries.push((raw as u32, retired));
                }
            }
        }
        let erased_len = self.erased_entries.len() - erased_start;

        let active_start =
            u32::try_from(self.active_slab.len()).expect("active slab offset fits in u32");
        let active_len =
            u32::try_from(source.active.len()).expect("active slice length fits in u32");
        self.active_slab.extend_from_slice(&source.active);

        let previous_claims = self.blocks[block_slot].claims_slot;
        let claims_slot = if source.claims.is_default_empty() {
            UNSET_SLOT
        } else if previous_claims != UNSET_SLOT {
            self.claims_pool[previous_claims as usize].copy_from(&source.claims);
            previous_claims
        } else {
            let slot = u32::try_from(self.claims_pool.len()).expect("claims pool fits in u32");
            self.claims_pool.push(source.claims.clone());
            slot
        };

        let previous_residents = self.blocks[block_slot].residents_slot;
        let residents_slot = if source.residents.is_empty() {
            UNSET_SLOT
        } else if previous_residents != UNSET_SLOT {
            self.residents_pool[previous_residents as usize].copy_from(&source.residents);
            previous_residents
        } else {
            let slot =
                u32::try_from(self.residents_pool.len()).expect("residents pool fits in u32");
            self.residents_pool.push(source.residents.clone());
            slot
        };

        self.blocks[block_slot] = EnteringBlock {
            present: true,
            region_start: u32::try_from(region_start).expect("region slab offset fits in u32"),
            region_len: u32::try_from(region_len).expect("region slice length fits in u32"),
            erased_start: u32::try_from(erased_start).expect("erased slab offset fits in u32"),
            erased_len: u32::try_from(erased_len).expect("erased slice length fits in u32"),
            active_start,
            active_len,
            claims_slot,
            residents_slot,
        };
    }

    pub(super) fn matches_work_state_sparse(
        &self,
        block_slot: usize,
        other: &WorkState,
        borrowed_roots: Option<&[usize]>,
        pool: &RegionPool,
    ) -> bool {
        let Some(&block) = self.blocks.get(block_slot) else {
            return false;
        };
        if !block.present
            || other.regions.len() != self.place_count
            || other.erased_sources.len() != self.erased_len
        {
            return false;
        }
        let active_start = block.active_start as usize;
        let active_end = active_start + block.active_len as usize;
        if &self.active_slab[active_start..active_end] != other.active.as_slice() {
            return false;
        }
        if self.erased_len > 0 {
            let erased_start = block.erased_start as usize;
            let erased_end = erased_start + block.erased_len as usize;
            let stored_erased = &self.erased_entries[erased_start..erased_end];
            if borrowed_roots.is_some() {
                for &(raw, retired) in stored_erased {
                    if other.erased_sources[raw as usize] != Some(retired) {
                        return false;
                    }
                }
            } else {
                let mut cursor = 0usize;
                for (raw, &entry) in other.erased_sources.iter().enumerate() {
                    let expected = if cursor < stored_erased.len()
                        && stored_erased[cursor].0 as usize == raw
                    {
                        let value = Some(stored_erased[cursor].1);
                        cursor += 1;
                        value
                    } else {
                        None
                    };
                    if entry != expected {
                        return false;
                    }
                }
            }
        }
        let claims_match = if block.claims_slot == UNSET_SLOT {
            other.claims.is_default_empty()
        } else {
            self.claims_pool[block.claims_slot as usize] == other.claims
        };
        if !claims_match {
            return false;
        }
        let residents_match = if block.residents_slot == UNSET_SLOT {
            other.residents.is_empty()
        } else {
            self.residents_pool[block.residents_slot as usize] == other.residents
        };
        if !residents_match {
            return false;
        }
        let region_start = block.region_start as usize;
        let region_end = region_start + block.region_len as usize;
        let stored_regions = &self.region_entries[region_start..region_end];
        if other.bitsets_synced {
            if stored_regions.len() != other.live_count {
                return false;
            }
            for &(raw, left) in stored_regions {
                if !pool.eq_handles(left, other.regions[raw as usize]) {
                    return false;
                }
            }
            return true;
        }
        for &(raw, left) in stored_regions {
            if !pool.eq_handles(left, other.regions[raw as usize]) {
                return false;
            }
        }
        match borrowed_roots {
            Some(borrowed) => {
                for &raw in borrowed {
                    if other.regions[raw].is_some()
                        && region_at_sorted_slice(stored_regions, raw as u32).is_none()
                    {
                        return false;
                    }
                }
                for &place in &other.active {
                    let raw = (place.get() - 1) as usize;
                    if other.regions[raw].is_some()
                        && region_at_sorted_slice(stored_regions, raw as u32).is_none()
                    {
                        return false;
                    }
                }
                true
            }
            None => {
                let mut other_live = 0usize;
                for &handle in &other.regions {
                    if handle.is_some() {
                        other_live += 1;
                    }
                }
                other_live == stored_regions.len()
            }
        }
    }

    /// Intersects `incoming` into `block_slot`'s entering frontier in place,
    /// returning `Ok(true)` if the block's entering frontier changed.
    pub(super) fn meet_with(
        &mut self,
        block_slot: usize,
        incoming: &WorkState,
        borrowed_roots: Option<&[usize]>,
        pool: &mut RegionPool,
        scratch_active: &mut Vec<PlaceId>,
    ) -> Result<bool, Error> {
        if !self.is_present(block_slot) {
            match borrowed_roots {
                Some(borrowed) => self.store_from_sparse(block_slot, incoming, borrowed),
                None => self.store_from(block_slot, incoming),
            }
            return Ok(true);
        }
        if incoming.regions.len() != self.place_count {
            return Err(Error::malformed("two arrivals track different places"));
        }
        if self.matches_work_state_sparse(block_slot, incoming, borrowed_roots, pool) {
            return Ok(false);
        }
        let block = self.blocks[block_slot];
        if block.claims_slot == UNSET_SLOT {
            if !incoming.claims.is_default_empty() {
                return Err(Error::unsupported(
                    "arrivals disagree on their exact logical claim frontier",
                ));
            }
        } else {
            self.claims_pool[block.claims_slot as usize].verify_agrees(&incoming.claims)?;
        }
        if block.residents_slot == UNSET_SLOT {
            if !incoming.residents.is_empty() {
                return Err(Error::unsupported(
                    "arrivals disagree on the resident field custody of a placed extent",
                ));
            }
        } else {
            self.residents_pool[block.residents_slot as usize]
                .verify_agrees(&incoming.residents)?;
        }

        let region_start = block.region_start as usize;
        let region_end = region_start + block.region_len as usize;
        let mut changed = false;

        // Validate partition compatibility first before mutating any state.
        for &(raw, old_mine) in &self.region_entries[region_start..region_end] {
            let theirs = incoming.regions[raw as usize];
            if theirs.is_some() && !pool.same_partitions(old_mine, theirs) {
                return Err(Error::unsupported(
                    "arrivals disagree on the nominal component partition",
                ));
            }
        }

        // Update sparse erased-source retirement flags while `region_entries`
        // still holds `old_mine` for every previously live slot.
        if block.erased_len > 0 {
            let erased_start = block.erased_start as usize;
            let erased_end = erased_start + block.erased_len as usize;
            let region_slice = &self.region_entries[region_start..region_end];
            for &mut (raw, ref mut old_retired) in
                &mut self.erased_entries[erased_start..erased_end]
            {
                let old_mine = region_at_sorted_slice(region_slice, raw);
                let theirs = incoming.regions[raw as usize];
                let next_is_none = old_mine.is_none() || theirs.is_none();
                let mine_whole = if old_mine.is_some() {
                    old_mine.is_whole_available()
                } else {
                    *old_retired
                };
                let theirs_whole = if theirs.is_some() {
                    theirs.is_whole_available()
                } else {
                    incoming.erased_sources.get(raw as usize) == Some(&Some(true))
                };
                let next_retired = next_is_none && mine_whole && theirs_whole;
                if next_retired != *old_retired {
                    *old_retired = next_retired;
                    changed = true;
                }
            }
        }

        // Intersect live regions in place: intersection only shrinks the set of
        // non-`NONE` entries, so the block's slice never grows. Record surviving
        // slots in `scratch_live_bits` for O(1) active-order membership tests.
        let words = self.place_count.div_ceil(64);
        if self.scratch_live_bits.len() < words {
            self.scratch_live_bits.resize(words, 0);
        }
        let mut write_offset = region_start;
        for read_offset in region_start..region_end {
            let (raw, old_mine) = self.region_entries[read_offset];
            let theirs = incoming.regions[raw as usize];
            if theirs.is_some() {
                let next_region = pool.intersection(old_mine, theirs);
                if !pool.eq_handles(old_mine, next_region) {
                    changed = true;
                }
                self.region_entries[write_offset] = (raw, next_region);
                let slot = raw as usize;
                self.scratch_live_bits[slot >> 6] |= 1u64 << (slot & 63);
                write_offset += 1;
            } else {
                changed = true;
            }
        }
        let new_region_len = write_offset - region_start;
        self.blocks[block_slot].region_len =
            u32::try_from(new_region_len).expect("region slice length fits in u32");

        let old_active_start = block.active_start as usize;
        let old_active_end = old_active_start + block.active_len as usize;
        scratch_active.clear();
        let active_check: Result<usize, Error> = (|| {
            for &place in &self.active_slab[old_active_start..old_active_end] {
                let raw = index(place.get())?;
                if raw < self.place_count
                    && (self.scratch_live_bits[raw >> 6] & (1u64 << (raw & 63))) != 0
                {
                    scratch_active.push(place);
                }
            }
            let mut matched = 0usize;
            for &place in &incoming.active {
                let raw = index(place.get())?;
                if raw < self.place_count
                    && (self.scratch_live_bits[raw >> 6] & (1u64 << (raw & 63))) != 0
                {
                    if scratch_active.get(matched) != Some(&place) {
                        return Err(Error::unsupported(
                            "owned homes established in different orders at a reconvergence",
                        ));
                    }
                    matched += 1;
                }
            }
            Ok(matched)
        })();
        for &(raw, _) in &self.region_entries[region_start..write_offset] {
            let slot = raw as usize;
            self.scratch_live_bits[slot >> 6] = 0;
        }
        let matched = active_check?;
        if matched != scratch_active.len() {
            return Err(Error::unsupported(
                "owned homes established in different orders at a reconvergence",
            ));
        }
        if scratch_active.len() != block.active_len as usize {
            let new_start =
                u32::try_from(self.active_slab.len()).expect("active slab offset fits in u32");
            let new_len =
                u32::try_from(scratch_active.len()).expect("active slice length fits in u32");
            self.active_slab.extend_from_slice(scratch_active);
            self.blocks[block_slot].active_start = new_start;
            self.blocks[block_slot].active_len = new_len;
            changed = true;
        }
        Ok(changed)
    }

    #[cfg(test)]
    pub(super) fn from_states(states: &[Option<WorkState>]) -> Self {
        let place_count = states
            .iter()
            .flatten()
            .map(|state| state.regions.len())
            .max()
            .unwrap_or(0);
        let erased_len = states
            .iter()
            .flatten()
            .map(|state| state.erased_sources.len())
            .max()
            .unwrap_or(0);
        let mut table = Self::default();
        table.reset_for(states.len(), place_count, erased_len);
        for (slot, state) in states.iter().enumerate() {
            if let Some(state) = state {
                table.store_from(slot, state);
            }
        }
        table
    }
}

/// Compact edge metadata inside `ArrivalPool`; edge actions and borrowed header
/// ends are sliced from flat contiguous slabs rather than per-edge `Vec`s.
#[derive(Clone, Copy)]
pub(super) struct ArrivalHeader {
    pub(super) edge: EdgeId,
    pub(super) target: Option<BlockId>,
    pub(super) actions_len: u32,
    pub(super) borrowed_ends_start: u32,
    pub(super) borrowed_ends_len: u32,
}

#[derive(Default)]
pub(super) struct ArrivalPool {
    pub(super) headers: Vec<ArrivalHeader>,
    pub(super) states: Vec<WorkState>,
    pub(super) actions: Vec<TerminalAffineCleanupAction>,
    pub(super) borrowed_header_ends: Vec<PlaceId>,
}

const ARRIVAL_STATES_RETENTION_LIMIT: usize = 64;
const ARRIVAL_SLAB_RETENTION_LIMIT: usize = 4_096;

impl ArrivalPool {
    pub(super) fn clear(&mut self) {
        self.headers.clear();
        self.actions.clear();
        self.borrowed_header_ends.clear();
    }

    pub(super) fn reset_states_for_machine(&mut self) {
        self.clear();
        for state in &mut self.states {
            state.clear();
        }
    }

    pub(super) fn ensure_state_slots(&mut self, count: usize) {
        if self.states.len() < count {
            self.states.resize_with(count, WorkState::default);
        }
    }

    pub(super) fn trim_oversized(&mut self) {
        self.clear();
        if self.headers.capacity() > ARRIVAL_STATES_RETENTION_LIMIT {
            self.headers = Vec::new();
        }
        if self.states.len() > ARRIVAL_STATES_RETENTION_LIMIT {
            self.states.truncate(ARRIVAL_STATES_RETENTION_LIMIT);
            self.states.shrink_to_fit();
        }
        for state in &mut self.states {
            state.trim_oversized();
        }
        if self.actions.capacity() > ARRIVAL_SLAB_RETENTION_LIMIT {
            self.actions = Vec::new();
        }
        if self.borrowed_header_ends.capacity() > ARRIVAL_SLAB_RETENTION_LIMIT {
            self.borrowed_header_ends = Vec::new();
        }
    }
}

pub(super) type ContractRow = (
    StructuralTypeId,
    terminal_psi::StructuralMultiplicity,
    StructuralAccess,
    Option<terminal_psi::StructuralMultiplicity>,
);

/// Per-machine flat POD arena leased through `MachineSemanticArena` across all
/// plain-affine walks on a worker thread.
pub(super) struct PlainAffineArena {
    pub(super) regions: RegionPool,
    pub(super) entering: EnteringTable,
    pub(super) work_state: WorkState,
    pub(super) arrivals: ArrivalPool,
    pub(super) live: liveness::LiveBits,
    pub(super) backing: liveness::ReferenceBackingUses,
    pub(super) backing_scratch: liveness::BackingScratch,
    pub(super) contracts: Vec<Option<ContractRow>>,
    pub(super) whole_restoration: Vec<WholeRestorationContract>,
    pub(super) qualified: Vec<Decomposition>,
    pub(super) carried: Vec<PlaceId>,
    pub(super) roots: Vec<Option<Root>>,
    pub(super) borrowed_roots: Vec<usize>,
    pub(super) lent_window_roots: Vec<usize>,
    pub(super) borrowed_headers: Vec<PlaceId>,
    pub(super) borrowed_roots_bits: Vec<u64>,
    pub(super) lent_window_roots_bits: Vec<u64>,
    pub(super) borrowed_headers_bits: Vec<u64>,
    pub(super) residences: Vec<(usize, Residence)>,
    pub(super) scratch_selectors: Vec<semantic_vocabulary::ValueId>,
    pub(super) resolving_formations: Vec<OperationId>,
    pub(super) descriptor_releases: ::arena::EpochMarks,
    pub(super) explicit_retirements: ::arena::EpochMarks,
    pub(super) local_homes: ::arena::EpochMarks,
    pub(super) edge_explicit_retirements: ::arena::EpochMarks,
    pub(super) rpo_rank: Vec<usize>,
    pub(super) rpo_blocks: Vec<usize>,
    pub(super) queued: Vec<u8>,
    pub(super) seen: Vec<u8>,
    pub(super) dfs: Vec<(usize, bool)>,
    pub(super) scratch_active: Vec<PlaceId>,
    pub(super) assembly_disposed_scratch: Vec<PlaceId>,
}

impl Default for PlainAffineArena {
    fn default() -> Self {
        Self {
            regions: RegionPool::default(),
            entering: EnteringTable::default(),
            work_state: WorkState::default(),
            arrivals: ArrivalPool::default(),
            live: liveness::LiveBits::default(),
            backing: liveness::ReferenceBackingUses::default(),
            backing_scratch: liveness::BackingScratch::default(),
            contracts: Vec::new(),
            whole_restoration: Vec::new(),
            qualified: Vec::new(),
            carried: Vec::new(),
            roots: Vec::new(),
            borrowed_roots: Vec::new(),
            lent_window_roots: Vec::new(),
            borrowed_headers: Vec::new(),
            borrowed_roots_bits: Vec::new(),
            lent_window_roots_bits: Vec::new(),
            borrowed_headers_bits: Vec::new(),
            residences: Vec::new(),
            scratch_selectors: Vec::new(),
            resolving_formations: Vec::new(),
            descriptor_releases: ::arena::EpochMarks::new(0),
            explicit_retirements: ::arena::EpochMarks::new(0),
            local_homes: ::arena::EpochMarks::new(0),
            edge_explicit_retirements: ::arena::EpochMarks::new(0),
            rpo_rank: Vec::new(),
            rpo_blocks: Vec::new(),
            queued: Vec::new(),
            seen: Vec::new(),
            dfs: Vec::new(),
            scratch_active: Vec::new(),
            assembly_disposed_scratch: Vec::new(),
        }
    }
}

const PLAIN_AFFINE_VEC_RETENTION_LIMIT: usize = 4_096;

fn trim_vec<T>(buffer: &mut Vec<T>, limit: usize) {
    buffer.clear();
    if buffer.capacity() > limit {
        *buffer = Vec::new();
    }
}

fn trim_epoch_marks(marks: &mut ::arena::EpochMarks, limit: usize) {
    marks.clear();
    if marks.len() > limit {
        *marks = ::arena::EpochMarks::new(0);
    }
}

impl crate::machine_arena::ReusableArena for PlainAffineArena {
    fn reset(&mut self) {
        self.regions.clear();
        self.entering.clear();
        self.work_state.clear();
        self.arrivals.clear();
        self.live.clear();
        self.backing.clear();
        self.backing_scratch.clear();
        self.contracts.clear();
        self.whole_restoration.clear();
        self.qualified.clear();
        self.carried.clear();
        self.roots.clear();
        self.borrowed_roots.clear();
        self.lent_window_roots.clear();
        self.borrowed_headers.clear();
        self.borrowed_roots_bits.clear();
        self.lent_window_roots_bits.clear();
        self.borrowed_headers_bits.clear();
        self.residences.clear();
        self.scratch_selectors.clear();
        self.resolving_formations.clear();
        self.rpo_rank.clear();
        self.rpo_blocks.clear();
        self.queued.clear();
        self.seen.clear();
        self.dfs.clear();
        self.scratch_active.clear();
        self.assembly_disposed_scratch.clear();
    }

    fn trim_oversized(&mut self) {
        self.regions.trim_oversized();
        self.entering.trim_oversized();
        self.work_state.trim_oversized();
        self.arrivals.trim_oversized();
        self.live.trim_oversized();
        self.backing.trim_oversized();
        self.backing_scratch.trim_oversized();
        trim_vec(&mut self.contracts, PLAIN_AFFINE_VEC_RETENTION_LIMIT);
        trim_vec(
            &mut self.whole_restoration,
            PLAIN_AFFINE_VEC_RETENTION_LIMIT,
        );
        trim_vec(&mut self.qualified, PLAIN_AFFINE_VEC_RETENTION_LIMIT);
        trim_vec(&mut self.carried, PLAIN_AFFINE_VEC_RETENTION_LIMIT);
        trim_vec(&mut self.roots, PLAIN_AFFINE_VEC_RETENTION_LIMIT);
        trim_vec(&mut self.borrowed_roots, PLAIN_AFFINE_VEC_RETENTION_LIMIT);
        trim_vec(
            &mut self.lent_window_roots,
            PLAIN_AFFINE_VEC_RETENTION_LIMIT,
        );
        trim_vec(&mut self.borrowed_headers, PLAIN_AFFINE_VEC_RETENTION_LIMIT);
        trim_vec(
            &mut self.borrowed_roots_bits,
            PLAIN_AFFINE_VEC_RETENTION_LIMIT / 64,
        );
        trim_vec(
            &mut self.lent_window_roots_bits,
            PLAIN_AFFINE_VEC_RETENTION_LIMIT / 64,
        );
        trim_vec(
            &mut self.borrowed_headers_bits,
            PLAIN_AFFINE_VEC_RETENTION_LIMIT / 64,
        );
        trim_vec(&mut self.residences, PLAIN_AFFINE_VEC_RETENTION_LIMIT);
        trim_vec(
            &mut self.scratch_selectors,
            PLAIN_AFFINE_VEC_RETENTION_LIMIT,
        );
        trim_vec(
            &mut self.resolving_formations,
            PLAIN_AFFINE_VEC_RETENTION_LIMIT,
        );
        trim_epoch_marks(
            &mut self.descriptor_releases,
            PLAIN_AFFINE_VEC_RETENTION_LIMIT,
        );
        trim_epoch_marks(
            &mut self.explicit_retirements,
            PLAIN_AFFINE_VEC_RETENTION_LIMIT,
        );
        trim_epoch_marks(&mut self.local_homes, PLAIN_AFFINE_VEC_RETENTION_LIMIT);
        trim_epoch_marks(
            &mut self.edge_explicit_retirements,
            PLAIN_AFFINE_VEC_RETENTION_LIMIT,
        );
        trim_vec(&mut self.rpo_rank, PLAIN_AFFINE_VEC_RETENTION_LIMIT);
        trim_vec(&mut self.rpo_blocks, PLAIN_AFFINE_VEC_RETENTION_LIMIT);
        trim_vec(&mut self.queued, PLAIN_AFFINE_VEC_RETENTION_LIMIT);
        trim_vec(&mut self.seen, PLAIN_AFFINE_VEC_RETENTION_LIMIT);
        trim_vec(&mut self.dfs, PLAIN_AFFINE_VEC_RETENTION_LIMIT);
        trim_vec(&mut self.scratch_active, PLAIN_AFFINE_VEC_RETENTION_LIMIT);
        trim_vec(
            &mut self.assembly_disposed_scratch,
            PLAIN_AFFINE_VEC_RETENTION_LIMIT,
        );
    }
}

thread_local! {
    pub(super) static PLAIN_AFFINE_POOL: std::cell::RefCell<Vec<PlainAffineArena>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

pub(crate) fn purge_thread_local_scratch() {
    let _ = PLAIN_AFFINE_POOL.try_with(|pool| {
        if let Ok(mut entries) = pool.try_borrow_mut() {
            *entries = Vec::new();
        }
    });
}
