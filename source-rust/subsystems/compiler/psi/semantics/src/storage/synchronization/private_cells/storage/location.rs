//! A borrowed place can select one of several concrete homes. Copying that
//! borrow preserves the selection. Another choice over the same homes can
//! independently select a different one.

use super::Assumption;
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

#[derive(Clone)]
struct Home {
    allocation: Allocation,
    path: Vec<Segment>,
    when: Vec<Assumption>,
    skipped: Vec<Assumption>,
}

impl Home {
    /// The old word survives when the write selects another home. A guard
    /// that distinguishes those paths holds for all candidates except one,
    /// so it must appear on at least one of the first two candidates.
    fn record_skipped_guards(homes: &mut [Self]) {
        let [first, second, ..] = homes else { return };
        let mut guards = first.when.clone();
        guards.extend(
            second
                .when
                .iter()
                .filter(|guard| !first.when.contains(guard)),
        );
        for guard in guards {
            let mut missing = homes
                .iter()
                .enumerate()
                .filter(|(_, home)| !home.when.contains(&guard));
            if let Some((index, _)) = missing.next()
                && missing.next().is_none()
            {
                homes[index].skipped.push(guard);
            }
        }
    }
}

#[derive(Clone)]
enum Root {
    Allocation(Allocation),
    Choice(Rc<[Home]>),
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
        let mut shared = false;
        self.each_home(|home, _| shared |= matches!(home, Allocation::SharedInput(_)));
        shared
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
        let mut known = true;
        self.each_home(|_, path| {
            let ranges = path
                .iter()
                .filter(|s| matches!(s, Segment::FixedRange { .. }))
                .count();
            known &= ranges == self.indices.len();
        });
        known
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

    pub(super) fn each_candidate(
        &self,
        mut visit: impl FnMut(Allocation, &[Segment], Option<(&[Assumption], &[Assumption])>),
    ) {
        match &self.root {
            Root::Allocation(n) => visit(*n, &self.path, None),
            Root::Choice(homes) => {
                for home in homes.iter() {
                    if self.path.is_empty() {
                        visit(
                            home.allocation,
                            &home.path,
                            Some((&home.skipped, &home.when)),
                        );
                    } else {
                        let mut path = home.path.clone();
                        path.extend_from_slice(&self.path);
                        visit(home.allocation, &path, Some((&home.skipped, &home.when)));
                    }
                }
            }
        }
    }

    pub(in super::super) fn join(&mut self, other: &Self) {
        self.join_on(other, &[], &[]);
    }

    pub(super) fn join_on(&mut self, other: &Self, left: &[Assumption], right: &[Assumption]) {
        if self == other {
            return;
        }
        let mut candidates = Vec::new();
        for (selection, arm, other_arm) in [(&*self, left, right), (other, right, left)] {
            selection.each_candidate(|allocation, path, paths| {
                let mut when = paths.map_or_else(Vec::new, |(_, selected)| selected.to_vec());
                for guard in arm {
                    if !other_arm.contains(guard) && !when.contains(guard) {
                        when.push(*guard);
                    }
                }
                candidates.push(Home {
                    allocation,
                    path: path.to_vec(),
                    when,
                    skipped: Vec::new(),
                });
            });
        }
        self.indices.clear();
        candidates.sort_unstable_by(|a, b| (a.allocation, &a.path).cmp(&(b.allocation, &b.path)));
        candidates.dedup_by(|next, kept| {
            if next.allocation != kept.allocation || next.path != kept.path {
                return false;
            }
            kept.when.retain(|guard| next.when.contains(guard));
            true
        });
        if let [only] = candidates.as_slice() {
            self.root = Root::Allocation(only.allocation);
            self.path = only.path.clone();
        } else {
            Home::record_skipped_guards(&mut candidates);
            self.root = Root::Choice(candidates.into());
            self.path.clear();
        }
    }

    pub(super) fn may_be_written_by(&self, other: &Self) -> bool {
        let mut overlap = false;
        self.each_home(|left, first| {
            other.each_home(|right, second| {
                overlap |= left == right && crate::structural_paths_may_overlap(first, second);
            });
        });
        overlap
    }

    /// The extra projections below this exact selection, when it contains
    /// the other place. Equal candidate sets alone cannot establish this.
    pub(in super::super) fn suffix<'a>(&self, other: &'a Self) -> Option<&'a [Segment]> {
        if self.root == other.root
            && self.indices == other.indices
            && self.stable()
            && other.stable()
        {
            other.path.strip_prefix(self.path.as_slice())
        } else {
            None
        }
    }
}
