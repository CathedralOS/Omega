// Balanced windowed sequences backing `ResidentStorageSlot::Live` and
// `ResidentStorageSlot::PlainElements` so splitting, merging, vacancy checks,
// and slice projection avoid O(N) vector moves and sequence clones.

use crate::boundary::values::TerminalStructuralValue;
use crate::storage::element_views::immutable_sequence::ImmutableStructuralSequence;
use crate::storage::record::owned_value::StagedOwnedValue;
use std::ops::Range;
use std::sync::Arc;

#[derive(Default)]
pub(crate) struct ResidentCellSequence {
    root: Option<Box<ResidentCellNode>>,
}

struct ResidentCellNode {
    height: u8,
    cell_count: usize,
    vacant_cell_count: usize,
    retained_custody_count: usize,
    kind: ResidentCellNodeKind,
}

enum ResidentCellNodeKind {
    Leaf(Box<StagedOwnedValue>),
    Branch {
        left: Box<ResidentCellNode>,
        right: Box<ResidentCellNode>,
    },
}

fn cell_has_vacant_fields(cell: &StagedOwnedValue) -> bool {
    !cell.vacant_fields.is_empty()
}

fn cell_has_retained_custody(cell: &StagedOwnedValue) -> bool {
    !cell.vacant_fields.is_empty()
        || !cell.claim_paths.is_empty()
        || !cell.affine_regions.is_empty()
}

impl ResidentCellNode {
    fn leaf(cell: StagedOwnedValue) -> Box<Self> {
        let vacant_cell_count = usize::from(cell_has_vacant_fields(&cell));
        let retained_custody_count = usize::from(cell_has_retained_custody(&cell));
        Box::new(Self {
            height: 1,
            cell_count: 1,
            vacant_cell_count,
            retained_custody_count,
            kind: ResidentCellNodeKind::Leaf(Box::new(cell)),
        })
    }

    fn branch(left: Box<Self>, right: Box<Self>) -> Box<Self> {
        let height = left.height.max(right.height).saturating_add(1);
        let cell_count = left.cell_count + right.cell_count;
        let vacant_cell_count = left.vacant_cell_count + right.vacant_cell_count;
        let retained_custody_count = left.retained_custody_count + right.retained_custody_count;
        Box::new(Self {
            height,
            cell_count,
            vacant_cell_count,
            retained_custody_count,
            kind: ResidentCellNodeKind::Branch { left, right },
        })
    }

    fn into_children(self) -> (Box<Self>, Box<Self>) {
        match self.kind {
            ResidentCellNodeKind::Branch { left, right } => (left, right),
            ResidentCellNodeKind::Leaf(_) => {
                unreachable!("branch decomposition requires a branch node")
            }
        }
    }

    fn balance_join(left: Box<Self>, right: Box<Self>) -> Box<Self> {
        if left.height > right.height + 1 {
            let (left_left, left_right) = left.into_children();
            if left_left.height >= left_right.height {
                let merged_right = Self::balance_join(left_right, right);
                Self::branch(left_left, merged_right)
            } else {
                let (mid_left, mid_right) = left_right.into_children();
                let new_left = Self::branch(left_left, mid_left);
                let new_right = Self::balance_join(mid_right, right);
                Self::branch(new_left, new_right)
            }
        } else if right.height > left.height + 1 {
            let (right_left, right_right) = right.into_children();
            if right_right.height >= right_left.height {
                let merged_left = Self::balance_join(left, right_left);
                Self::branch(merged_left, right_right)
            } else {
                let (mid_left, mid_right) = right_left.into_children();
                let new_left = Self::balance_join(left, mid_left);
                let new_right = Self::branch(mid_right, right_right);
                Self::branch(new_left, new_right)
            }
        } else {
            Self::branch(left, right)
        }
    }

    fn join_optional(left: Option<Box<Self>>, right: Option<Box<Self>>) -> Option<Box<Self>> {
        match (left, right) {
            (None, other) | (other, None) => other,
            (Some(left_node), Some(right_node)) => Some(Self::balance_join(left_node, right_node)),
        }
    }

    fn split_at(self: Box<Self>, cut_index: usize) -> (Option<Box<Self>>, Option<Box<Self>>) {
        if cut_index == 0 {
            return (None, Some(self));
        }
        if cut_index >= self.cell_count {
            return (Some(self), None);
        }
        let (left, right) = self.into_children();
        if cut_index < left.cell_count {
            let (left_prefix, left_suffix) = left.split_at(cut_index);
            (left_prefix, Self::join_optional(left_suffix, Some(right)))
        } else if cut_index > left.cell_count {
            let right_cut = cut_index - left.cell_count;
            let (right_prefix, right_suffix) = right.split_at(right_cut);
            (Self::join_optional(Some(left), right_prefix), right_suffix)
        } else {
            (Some(left), Some(right))
        }
    }
}

impl ResidentCellSequence {
    pub(crate) fn from_single(cell: StagedOwnedValue) -> Self {
        Self {
            root: Some(ResidentCellNode::leaf(cell)),
        }
    }

    pub(crate) fn len(&self) -> usize {
        self.root.as_ref().map_or(0, |node| node.cell_count)
    }

    pub(crate) fn has_vacant_fields(&self) -> bool {
        self.root
            .as_ref()
            .is_some_and(|node| node.vacant_cell_count > 0)
    }

    pub(crate) fn has_retained_custody(&self) -> bool {
        self.root
            .as_ref()
            .is_some_and(|node| node.retained_custody_count > 0)
    }

    pub(crate) fn single(&self) -> Option<&StagedOwnedValue> {
        let root = self.root.as_deref()?;
        if root.cell_count != 1 {
            return None;
        }
        match &root.kind {
            ResidentCellNodeKind::Leaf(cell) => Some(cell),
            ResidentCellNodeKind::Branch { .. } => None,
        }
    }

    pub(crate) fn single_mut_with<Output>(
        &mut self,
        update: impl FnOnce(&mut StagedOwnedValue) -> Output,
    ) -> Option<Output> {
        let root = self.root.as_deref_mut()?;
        if root.cell_count != 1 {
            return None;
        }
        let ResidentCellNodeKind::Leaf(cell) = &mut root.kind else {
            return None;
        };
        let output = update(cell);
        root.vacant_cell_count = usize::from(cell_has_vacant_fields(cell));
        root.retained_custody_count = usize::from(cell_has_retained_custody(cell));
        Some(output)
    }

    pub(crate) fn split_at(self, cut_index: usize) -> Option<(Self, Self)> {
        if cut_index > self.len() {
            return None;
        }
        let Some(root) = self.root else {
            return Some((Self::default(), Self::default()));
        };
        let (left, right) = root.split_at(cut_index);
        Some((Self { root: left }, Self { root: right }))
    }

    pub(crate) fn merge(left: Self, right: Self) -> Self {
        Self {
            root: ResidentCellNode::join_optional(left.root, right.root),
        }
    }

    pub(crate) fn iter(&self) -> ResidentCellIter<'_> {
        let mut stack = Vec::new();
        if let Some(root) = self.root.as_deref() {
            stack.push(root);
        }
        ResidentCellIter { stack }
    }
}

pub(crate) struct ResidentCellIter<'a> {
    stack: Vec<&'a ResidentCellNode>,
}

impl<'a> Iterator for ResidentCellIter<'a> {
    type Item = &'a StagedOwnedValue;

    fn next(&mut self) -> Option<Self::Item> {
        while let Some(node) = self.stack.pop() {
            match &node.kind {
                ResidentCellNodeKind::Leaf(cell) => return Some(cell),
                ResidentCellNodeKind::Branch { left, right } => {
                    self.stack.push(right);
                    self.stack.push(left);
                }
            }
        }
        None
    }
}

impl<'a> IntoIterator for &'a ResidentCellSequence {
    type Item = &'a StagedOwnedValue;
    type IntoIter = ResidentCellIter<'a>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

#[derive(Clone, Default)]
pub(crate) struct PlainElementSequence {
    root: Option<Arc<PlainElementNode>>,
}

struct PlainElementNode {
    height: u8,
    element_count: usize,
    kind: PlainElementNodeKind,
}

enum PlainElementNodeKind {
    Slice {
        sequence: Arc<ImmutableStructuralSequence>,
        range: Range<usize>,
    },
    Branch {
        left: Arc<PlainElementNode>,
        right: Arc<PlainElementNode>,
    },
}

impl PlainElementNode {
    fn slice_node(sequence: Arc<ImmutableStructuralSequence>, range: Range<usize>) -> Arc<Self> {
        debug_assert!(range.start < range.end && range.end <= sequence.len());
        Arc::new(Self {
            height: 1,
            element_count: range.end - range.start,
            kind: PlainElementNodeKind::Slice { sequence, range },
        })
    }

    fn branch(left: Arc<Self>, right: Arc<Self>) -> Arc<Self> {
        let height = left.height.max(right.height).saturating_add(1);
        let element_count = left.element_count + right.element_count;
        Arc::new(Self {
            height,
            element_count,
            kind: PlainElementNodeKind::Branch { left, right },
        })
    }

    fn try_coalesce_slices(left: &Arc<Self>, right: &Arc<Self>) -> Option<Arc<Self>> {
        let (
            PlainElementNodeKind::Slice {
                sequence: left_sequence,
                range: left_range,
            },
            PlainElementNodeKind::Slice {
                sequence: right_sequence,
                range: right_range,
            },
        ) = (&left.kind, &right.kind)
        else {
            return None;
        };
        if Arc::ptr_eq(left_sequence, right_sequence) && left_range.end == right_range.start {
            Some(Self::slice_node(
                Arc::clone(left_sequence),
                left_range.start..right_range.end,
            ))
        } else {
            None
        }
    }

    fn balance_join(left: Arc<Self>, right: Arc<Self>) -> Arc<Self> {
        if let Some(coalesced) = Self::try_coalesce_slices(&left, &right) {
            return coalesced;
        }
        if left.height > right.height + 1 {
            let PlainElementNodeKind::Branch {
                left: left_left,
                right: left_right,
            } = &left.kind
            else {
                unreachable!("taller node must be a branch");
            };
            if left_left.height >= left_right.height {
                let merged_right = Self::balance_join(Arc::clone(left_right), right);
                Self::branch(Arc::clone(left_left), merged_right)
            } else {
                let PlainElementNodeKind::Branch {
                    left: mid_left,
                    right: mid_right,
                } = &left_right.kind
                else {
                    unreachable!("inner tall node must be a branch");
                };
                let new_left = Self::branch(Arc::clone(left_left), Arc::clone(mid_left));
                let new_right = Self::balance_join(Arc::clone(mid_right), right);
                Self::branch(new_left, new_right)
            }
        } else if right.height > left.height + 1 {
            let PlainElementNodeKind::Branch {
                left: right_left,
                right: right_right,
            } = &right.kind
            else {
                unreachable!("taller node must be a branch");
            };
            if right_right.height >= right_left.height {
                let merged_left = Self::balance_join(left, Arc::clone(right_left));
                Self::branch(merged_left, Arc::clone(right_right))
            } else {
                let PlainElementNodeKind::Branch {
                    left: mid_left,
                    right: mid_right,
                } = &right_left.kind
                else {
                    unreachable!("inner tall node must be a branch");
                };
                let new_left = Self::balance_join(left, Arc::clone(mid_left));
                let new_right = Self::branch(Arc::clone(mid_right), Arc::clone(right_right));
                Self::branch(new_left, new_right)
            }
        } else {
            Self::branch(left, right)
        }
    }

    fn join_optional(left: Option<Arc<Self>>, right: Option<Arc<Self>>) -> Option<Arc<Self>> {
        match (left, right) {
            (None, other) | (other, None) => other,
            (Some(left_node), Some(right_node)) => Some(Self::balance_join(left_node, right_node)),
        }
    }

    fn split_at(node: &Arc<Self>, cut_index: usize) -> (Option<Arc<Self>>, Option<Arc<Self>>) {
        if cut_index == 0 {
            return (None, Some(Arc::clone(node)));
        }
        if cut_index >= node.element_count {
            return (Some(Arc::clone(node)), None);
        }
        match &node.kind {
            PlainElementNodeKind::Slice { sequence, range } => {
                let split_offset = range.start + cut_index;
                let left = Self::slice_node(Arc::clone(sequence), range.start..split_offset);
                let right = Self::slice_node(Arc::clone(sequence), split_offset..range.end);
                (Some(left), Some(right))
            }
            PlainElementNodeKind::Branch { left, right } => {
                if cut_index < left.element_count {
                    let (left_prefix, left_suffix) = Self::split_at(left, cut_index);
                    (
                        left_prefix,
                        Self::join_optional(left_suffix, Some(Arc::clone(right))),
                    )
                } else if cut_index > left.element_count {
                    let right_cut = cut_index - left.element_count;
                    let (right_prefix, right_suffix) = Self::split_at(right, right_cut);
                    (
                        Self::join_optional(Some(Arc::clone(left)), right_prefix),
                        right_suffix,
                    )
                } else {
                    (Some(Arc::clone(left)), Some(Arc::clone(right)))
                }
            }
        }
    }

    fn element(&self, mut position: usize) -> Option<&TerminalStructuralValue> {
        let mut current = self;
        loop {
            match &current.kind {
                PlainElementNodeKind::Slice { sequence, range } => {
                    let offset = range.start.checked_add(position)?;
                    if offset >= range.end {
                        return None;
                    }
                    return sequence.element(offset);
                }
                PlainElementNodeKind::Branch { left, right } => {
                    if position < left.element_count {
                        current = left;
                    } else {
                        position -= left.element_count;
                        current = right;
                    }
                }
            }
        }
    }
}

impl PlainElementSequence {
    pub(crate) fn from_sequence(sequence: Arc<ImmutableStructuralSequence>) -> Self {
        let length = sequence.len();
        if length == 0 {
            Self::default()
        } else {
            Self {
                root: Some(PlainElementNode::slice_node(sequence, 0..length)),
            }
        }
    }

    pub(crate) fn len(&self) -> usize {
        self.root.as_ref().map_or(0, |node| node.element_count)
    }

    pub(crate) fn first(&self) -> Option<&TerminalStructuralValue> {
        self.element(0)
    }

    pub(crate) fn element(&self, position: usize) -> Option<&TerminalStructuralValue> {
        self.root.as_deref()?.element(position)
    }

    pub(crate) fn split_at(&self, cut_index: usize) -> Option<(Self, Self)> {
        if cut_index > self.len() {
            return None;
        }
        let Some(root) = &self.root else {
            return Some((Self::default(), Self::default()));
        };
        let (left, right) = PlainElementNode::split_at(root, cut_index);
        Some((Self { root: left }, Self { root: right }))
    }

    pub(crate) fn merge(left: Self, right: Self) -> Self {
        Self {
            root: PlainElementNode::join_optional(left.root, right.root),
        }
    }

    pub(crate) fn iter(&self) -> PlainElementIter<'_> {
        self.iter_range(0..self.len())
    }

    pub(crate) fn iter_range(&self, range: Range<usize>) -> PlainElementIter<'_> {
        let mut stack = Vec::new();
        if let Some(root) = &self.root {
            let clamped_start = range.start.min(root.element_count);
            let clamped_end = range.end.min(root.element_count);
            if clamped_start < clamped_end {
                stack.push((root.as_ref(), clamped_start..clamped_end));
            }
        }
        PlainElementIter {
            stack,
            current_slice: &[],
        }
    }
}

pub(crate) struct PlainElementIter<'a> {
    stack: Vec<(&'a PlainElementNode, Range<usize>)>,
    current_slice: &'a [TerminalStructuralValue],
}

impl PlainElementIter<'_> {
    pub(crate) fn empty() -> Self {
        Self {
            stack: Vec::new(),
            current_slice: &[],
        }
    }
}

impl<'a> Iterator for PlainElementIter<'a> {
    type Item = &'a TerminalStructuralValue;

    fn next(&mut self) -> Option<Self::Item> {
        loop {
            if let Some((first, rest)) = self.current_slice.split_first() {
                self.current_slice = rest;
                return Some(first);
            }
            let (node, window) = self.stack.pop()?;
            if window.start >= window.end {
                continue;
            }
            match &node.kind {
                PlainElementNodeKind::Slice { sequence, range } => {
                    let slice_start = range.start + window.start;
                    let slice_end = range.start + window.end;
                    self.current_slice = &sequence.as_slice()[slice_start..slice_end];
                }
                PlainElementNodeKind::Branch { left, right } => {
                    let left_count = left.element_count;
                    if window.end > left_count {
                        let right_start = window.start.saturating_sub(left_count);
                        let right_end = window.end - left_count;
                        self.stack.push((right.as_ref(), right_start..right_end));
                    }
                    if window.start < left_count {
                        let left_end = window.end.min(left_count);
                        self.stack.push((left.as_ref(), window.start..left_end));
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{
        PlainElementNode, PlainElementNodeKind, PlainElementSequence, ResidentCellNode,
        ResidentCellNodeKind, ResidentCellSequence,
    };
    use crate::boundary::values::TerminalStructuralValue;
    use crate::storage::element_views::immutable_sequence::ImmutableStructuralSequence;
    use crate::storage::record::owned_value::{FlatSegmentSpans, StagedOwnedValue};
    use crate::storage::record::storage::ConstructorStorage;
    use semantic_vocabulary::StructuralTypeId;
    use std::sync::Arc;
    use terminal_psi::{StructuralPathSegment, TerminalIdentityIndex};

    fn dummy_structural_value(ordinal: u64) -> TerminalStructuralValue {
        TerminalStructuralValue {
            opaque_identity: ordinal,
            path: Vec::new(),
            structural_type: StructuralTypeId::new(1).unwrap(),
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
        }
    }

    fn dummy_staged_cell(ordinal: u64, has_claim: bool) -> StagedOwnedValue {
        let mut claim_paths = FlatSegmentSpans::default();
        if has_claim {
            claim_paths.push(&[StructuralPathSegment::Field(TerminalIdentityIndex(
                ordinal as u32,
            ))]);
        }
        StagedOwnedValue {
            value: dummy_structural_value(ordinal),
            storage: ConstructorStorage::new(None),
            claim_paths,
            affine_regions: Vec::new(),
            vacant_fields: FlatSegmentSpans::default(),
        }
    }

    fn assert_cell_tree_balanced(node: &ResidentCellNode) {
        if let ResidentCellNodeKind::Branch { left, right } = &node.kind {
            let diff = left.height.abs_diff(right.height);
            assert!(
                diff <= 1,
                "resident cell tree imbalanced: left={} right={}",
                left.height,
                right.height
            );
            assert_eq!(node.height, left.height.max(right.height) + 1);
            assert_eq!(node.cell_count, left.cell_count + right.cell_count);
            assert_eq!(
                node.vacant_cell_count,
                left.vacant_cell_count + right.vacant_cell_count
            );
            assert_eq!(
                node.retained_custody_count,
                left.retained_custody_count + right.retained_custody_count
            );
            assert_cell_tree_balanced(left);
            assert_cell_tree_balanced(right);
        }
    }

    fn assert_plain_tree_balanced(node: &PlainElementNode) -> usize {
        match &node.kind {
            PlainElementNodeKind::Slice { .. } => 1,
            PlainElementNodeKind::Branch { left, right } => {
                let diff = left.height.abs_diff(right.height);
                assert!(
                    diff <= 1,
                    "plain element tree imbalanced: left={} right={}",
                    left.height,
                    right.height
                );
                assert_eq!(node.height, left.height.max(right.height) + 1);
                assert_eq!(node.element_count, left.element_count + right.element_count);
                1 + assert_plain_tree_balanced(left) + assert_plain_tree_balanced(right)
            }
        }
    }

    #[test]
    fn resident_cell_sequence_preserves_order_balance_and_cached_counts() {
        let total_cells = 4096usize;
        let mut sequence = ResidentCellSequence::default();
        for ordinal in 0..total_cells {
            let cell = dummy_staged_cell(ordinal as u64, ordinal == 1234);
            sequence =
                ResidentCellSequence::merge(sequence, ResidentCellSequence::from_single(cell));
        }
        assert_eq!(sequence.len(), total_cells);
        assert!(!sequence.has_vacant_fields());
        assert!(sequence.has_retained_custody());
        assert_cell_tree_balanced(sequence.root.as_deref().unwrap());

        let (left_half, right_half) = sequence.split_at(2048).unwrap();
        assert_eq!(left_half.len(), 2048);
        assert_eq!(right_half.len(), 2048);
        assert!(left_half.has_retained_custody());
        assert!(!right_half.has_retained_custody());
        assert_cell_tree_balanced(left_half.root.as_deref().unwrap());
        assert_cell_tree_balanced(right_half.root.as_deref().unwrap());

        // Re-merge and peel every element from the front in O(N log N) total time.
        let mut remaining = ResidentCellSequence::merge(left_half, right_half);
        for expected_ordinal in 0..total_cells {
            let (mut head, tail) = remaining.split_at(1).unwrap();
            let head_cell = head.single().unwrap();
            assert_eq!(head_cell.value.opaque_identity, expected_ordinal as u64);
            if expected_ordinal == 7 {
                head.single_mut_with(|cell| {
                    cell.vacant_fields
                        .push(&[StructuralPathSegment::Field(TerminalIdentityIndex(1))]);
                })
                .unwrap();
                assert!(head.has_vacant_fields());
                assert!(head.has_retained_custody());
            }
            remaining = tail;
        }
        assert_eq!(remaining.len(), 0);
        assert!(!remaining.has_retained_custody());
    }

    #[test]
    fn plain_element_sequence_splits_in_constant_time_and_coalesces_adjacent_slices() {
        let count = 2048usize;
        let backing = Arc::new(
            ImmutableStructuralSequence::from_values(
                count,
                (0..count).map(|ordinal| Ok(dummy_structural_value(ordinal as u64))),
                None,
            )
            .unwrap(),
        );
        let full = PlainElementSequence::from_sequence(Arc::clone(&backing));
        let (prefix, suffix) = full.split_at(777).unwrap();
        assert_eq!(prefix.len(), 777);
        assert_eq!(suffix.len(), count - 777);
        assert_eq!(prefix.element(776).unwrap().opaque_identity, 776);
        assert_eq!(suffix.element(0).unwrap().opaque_identity, 777);

        let rejoined = PlainElementSequence::merge(prefix, suffix);
        assert_eq!(rejoined.len(), count);
        // Adjacent slices of the same backing sequence coalesce back to one single node.
        assert_eq!(
            assert_plain_tree_balanced(rejoined.root.as_ref().unwrap()),
            1
        );

        // Cross-slab merge preserves order, stays balanced, and supports windowed iteration.
        let second_backing = Arc::new(
            ImmutableStructuralSequence::from_values(
                5,
                (10_000..10_005).map(|ordinal| Ok(dummy_structural_value(ordinal))),
                None,
            )
            .unwrap(),
        );
        let second = PlainElementSequence::from_sequence(second_backing);
        let combined = PlainElementSequence::merge(rejoined, second);
        assert_eq!(combined.len(), count + 5);
        assert_plain_tree_balanced(combined.root.as_ref().unwrap());
        let observed: Vec<_> = combined
            .iter_range((count - 2)..(count + 3))
            .map(|value| value.opaque_identity)
            .collect();
        assert_eq!(
            observed,
            vec![
                (count - 2) as u64,
                (count - 1) as u64,
                10_000,
                10_001,
                10_002,
            ]
        );
    }
}
