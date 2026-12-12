//! A borrowed place can select one of several concrete homes. Copying that
//! borrow preserves the selection. Another choice over the same homes can
//! independently select a different one.

use super::conditions::{BranchConditions, Witness};
use semantic_vocabulary::PlaceId;
use std::hash::{Hash, Hasher};
use std::rc::Rc;
use terminal_psi::StructuralPathSegment as Segment;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum Allocation {
    Private(usize),
    ExclusiveInput(usize),
    SharedInput(PlaceId),
}

impl Allocation {
    pub(super) fn local_id(self) -> Option<usize> {
        match self {
            Self::Private(id) | Self::ExclusiveInput(id) => Some(id),
            Self::SharedInput(_) => None,
        }
    }
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Home {
    allocation: Allocation,
    path: Vec<Segment>,
}

/// Reading a choice joins the homes visited so far. A write can leave
/// the old word in place on any path that selected a different home.
#[derive(Clone, Copy)]
pub(super) struct TargetBranches<'a> {
    pub(super) earlier: BranchConditions<'a>,
    pub(super) selected: BranchConditions<'a>,
    pub(super) skipped: BranchConditions<'a>,
}

#[derive(Clone)]
enum Root {
    Allocation(Allocation),
    Choice(Rc<[Witness<Home>]>),
}

impl PartialEq for Root {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Allocation(left), Self::Allocation(right)) => left == right,
            (Self::Choice(left), Self::Choice(right)) => Rc::ptr_eq(left, right),
            _ => false,
        }
    }
}
impl Eq for Root {}

// A copied choice denotes the same selection; another selection over the
// same candidates can pick differently. Hash the same identity that Eq uses.
impl Hash for Root {
    fn hash<H: Hasher>(&self, state: &mut H) {
        std::mem::discriminant(self).hash(state);
        match self {
            Self::Allocation(home) => home.hash(state),
            Self::Choice(homes) => Rc::as_ptr(homes).cast::<Home>().hash(state),
        }
    }
}

#[derive(Clone, PartialEq, Eq, Hash)]
pub(in super::super) struct Location {
    root: Root,
    pub(super) path: Vec<Segment>,
    /// Every retained selector is a parameter of the original activation.
    /// A choice made by another value can independently select another index.
    indices: Vec<(usize, semantic_vocabulary::ValueId)>,
}

impl Location {
    pub(super) fn allocation(id: Allocation) -> Self {
        Self {
            root: Root::Allocation(id),
            path: Vec::new(),
            indices: Vec::new(),
        }
    }

    pub(in super::super) fn input(place: PlaceId) -> Self {
        Self::allocation(Allocation::SharedInput(place))
    }

    pub(in super::super) fn includes_shared(&self) -> bool {
        match &self.root {
            Root::Allocation(home) => matches!(home, Allocation::SharedInput(_)),
            Root::Choice(homes) => homes
                .iter()
                .any(|w| matches!(w.value.allocation, Allocation::SharedInput(_))),
        }
    }

    pub(in super::super) fn is_async_shared(&self, shared_allocations: &[usize]) -> bool {
        if shared_allocations.is_empty() {
            return false;
        }
        match &self.root {
            Root::Allocation(home) => home
                .local_id()
                .is_some_and(|id| shared_allocations.contains(&id)),
            Root::Choice(homes) => {
                !homes.is_empty()
                    && homes.iter().all(|w| {
                        w.value
                            .allocation
                            .local_id()
                            .is_some_and(|id| shared_allocations.contains(&id))
                    })
            }
        }
    }

    pub(in super::super) fn collect_local_ids(&self, out: &mut Vec<usize>) {
        let mut record = |home: Allocation| {
            if let Some(id) = home.local_id()
                && !out.contains(&id)
            {
                out.push(id);
            }
        };
        match &self.root {
            Root::Allocation(home) => record(*home),
            Root::Choice(homes) => {
                for w in homes.iter() {
                    record(w.value.allocation);
                }
            }
        }
    }

    pub(super) fn select(
        &mut self,
        window: std::ops::Range<u64>,
        input: Option<semantic_vocabulary::ValueId>,
    ) {
        if let Some(id) = input {
            self.indices.push((self.path.len(), id));
        }
        self.path.push(Segment::FixedRange {
            start: window.start,
            end: window.end,
        });
    }

    pub(in super::super) fn stable(&self) -> bool {
        let count_ranges = |path: &[Segment]| {
            path.iter()
                .filter(|s| matches!(s, Segment::FixedRange { .. }))
                .count()
        };
        let tail_ranges = count_ranges(&self.path);
        match &self.root {
            Root::Allocation(_) => tail_ranges == self.indices.len(),
            Root::Choice(homes) => {
                let Some(needed) = self.indices.len().checked_sub(tail_ranges) else {
                    return false;
                };
                homes.iter().all(|w| count_ranges(&w.value.path) == needed)
            }
        }
    }

    pub(super) fn tracks_selection(&self) -> bool {
        (self.is_choice() || !self.indices.is_empty()) && self.stable()
    }

    pub(super) fn is_choice(&self) -> bool {
        matches!(self.root, Root::Choice(_))
    }

    pub(super) fn each_home(&self, mut visit: impl FnMut(Allocation, &[Segment])) {
        self.each_candidate(|allocation, path, _| visit(allocation, path));
    }

    fn any_home(&self, visit: &mut impl FnMut(Allocation, &[Segment]) -> bool) -> bool {
        match &self.root {
            Root::Allocation(n) => visit(*n, &self.path),
            Root::Choice(homes) => {
                let mut scratch = Vec::new();
                for group in homes.chunk_by(|a, b| a.value == b.value) {
                    let home = &group[0].value;
                    let matched = if self.path.is_empty() {
                        visit(home.allocation, &home.path)
                    } else {
                        scratch.clear();
                        scratch.extend_from_slice(&home.path);
                        scratch.extend_from_slice(&self.path);
                        visit(home.allocation, &scratch)
                    };
                    if matched {
                        return true;
                    }
                }
                false
            }
        }
    }

    pub(super) fn each_candidate(
        &self,
        mut visit: impl FnMut(Allocation, &[Segment], Option<TargetBranches>),
    ) {
        match &self.root {
            Root::Allocation(n) => visit(*n, &self.path, None),
            Root::Choice(homes) => {
                let mut scratch = Vec::new();
                let mut start = 0;
                for group in homes.chunk_by(|a, b| a.value == b.value) {
                    let end = start + group.len();
                    let paths = Some(TargetBranches {
                        earlier: BranchConditions::Targets(&homes[..start], &[]),
                        selected: BranchConditions::Targets(group, &[]),
                        skipped: BranchConditions::Targets(&homes[..start], &homes[end..]),
                    });
                    let home = &group[0].value;
                    if self.path.is_empty() {
                        visit(home.allocation, &home.path, paths);
                    } else {
                        scratch.clear();
                        scratch.extend_from_slice(&home.path);
                        scratch.extend_from_slice(&self.path);
                        visit(home.allocation, &scratch, paths);
                    }
                    start = end;
                }
            }
        }
    }

    pub(super) fn join_on(
        &mut self,
        other: &Self,
        left: BranchConditions,
        right: BranchConditions,
    ) {
        if self == other {
            return;
        }
        let mut candidates = Vec::new();
        for (selection, arm, other_arm) in [(&*self, left, right), (other, right, left)] {
            selection.collect_candidates(&mut candidates, arm, other_arm);
        }
        self.replace_candidates(candidates);
    }

    /// Preserve the conditions that chose each index or slice when projecting its location.
    pub(super) fn from_alternatives<T>(
        values: &[Witness<T>],
        mut element: impl FnMut(&T) -> Option<Self>,
    ) -> Option<Self> {
        let (first, rest) = values.split_first()?;
        let mut result = element(&first.value)?;
        if rest.is_empty() {
            return Some(result);
        }
        let mut candidates = Vec::with_capacity(values.len());
        result.collect_candidates(
            &mut candidates,
            BranchConditions::Edge(&first.when),
            BranchConditions::ANY,
        );
        for row in rest {
            element(&row.value)?.collect_candidates(
                &mut candidates,
                BranchConditions::Edge(&row.when),
                BranchConditions::ANY,
            );
        }
        result.replace_candidates(candidates);
        Some(result)
    }

    fn collect_candidates(
        &self,
        candidates: &mut Vec<Witness<Home>>,
        arm: BranchConditions,
        other_arm: BranchConditions,
    ) {
        self.each_candidate(|allocation, path, paths| {
            let selected = paths.map_or(BranchConditions::ANY, |branches| branches.selected);
            selected.visit(|prior| {
                arm.extend(prior, other_arm, |when| {
                    Witness::include(
                        candidates,
                        Home {
                            allocation,
                            path: path.to_vec(),
                        },
                        when,
                    );
                })
            });
        });
    }

    fn replace_candidates(&mut self, mut candidates: Vec<Witness<Home>>) {
        self.indices.clear();
        if candidates.len() > 1 && !candidates.is_sorted_by(|left, right| left.value <= right.value)
        {
            candidates.sort_unstable_by(|left, right| left.value.cmp(&right.value));
        }
        if let Some(first) = candidates.first()
            && candidates
                .last()
                .is_some_and(|last| first.value == last.value)
        {
            let first = candidates.swap_remove(0);
            self.root = Root::Allocation(first.value.allocation);
            self.path = first.value.path;
        } else {
            self.root = Root::Choice(candidates.into());
            self.path.clear();
        }
    }

    pub(super) fn may_be_written_by(&self, other: &Self) -> bool {
        if let (Root::Allocation(left), Root::Allocation(right)) = (&self.root, &other.root) {
            return left == right && crate::structural_paths_may_overlap(&self.path, &other.path);
        }
        self.any_home(&mut |left, first| {
            other.any_home(&mut |right, second| {
                left == right && crate::structural_paths_may_overlap(first, second)
            })
        })
    }

    /// The extra projections below this exact selection, when it contains
    /// the other place. Equal candidate sets alone cannot establish this.
    pub(in super::super) fn suffix<'a>(&self, other: &'a Self) -> Option<&'a [Segment]> {
        if self.root == other.root
            && self.indices == other.indices
            && let Some(suffix) = other.path.strip_prefix(self.path.as_slice())
            && self.stable()
            && other.stable()
        {
            Some(suffix)
        } else {
            None
        }
    }
}
