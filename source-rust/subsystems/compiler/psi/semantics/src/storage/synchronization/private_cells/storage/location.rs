// Represents concrete allocations and branch-selected borrow choices (`Location`),
// preserving identity across copies while keeping independent choices distinct.

use super::conditions::{BranchConditions, Witness};
use semantic_vocabulary::PlaceId;
use std::hash::{Hash, Hasher};
use std::rc::Rc;
use terminal_psi::StructuralPathSegment as Segment;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum Allocation {
    Private(usize),        // Fresh allocation created inside this execution.
    ExclusiveInput(usize), // Entry parameter with exclusive access; tracked locally once written.
    SharedInput(PlaceId),  // Entry parameter with shared access; external writers may mutate it.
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
    Choice(Rc<[Witness<Home>]>), // Sorted by `Home`; `Rc::ptr_eq` identifies the same choice event.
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

    pub(in super::super) fn project_static_path(&self, path: &[Segment]) -> Option<Self> {
        if path.is_empty() {
            return Some(self.clone());
        }
        if !path
            .iter()
            .all(|segment| matches!(segment, Segment::Field(_) | Segment::FixedIndex(_)))
        {
            return None;
        }
        let mut projected = self.clone();
        projected.path.extend_from_slice(path);
        Some(projected)
    }

    pub(in super::super) fn includes_shared(&self) -> bool {
        match &self.root {
            Root::Allocation(home) => matches!(home, Allocation::SharedInput(_)),
            Root::Choice(homes) => homes
                .iter()
                .any(|w| matches!(w.value.allocation, Allocation::SharedInput(_))),
        }
    }

    pub(in super::super) fn is_async_shared(
        &self,
        shared_allocations: &[(usize, Vec<Segment>)],
    ) -> bool {
        if shared_allocations.is_empty() {
            return false;
        }
        let covered = |id: usize, path: &[Segment]| {
            shared_allocations
                .iter()
                .any(|(shared_id, shared_path)| *shared_id == id && path.starts_with(shared_path))
        };
        match &self.root {
            Root::Allocation(home) => home.local_id().is_some_and(|id| covered(id, &self.path)),
            Root::Choice(homes) => {
                !homes.is_empty()
                    && homes.iter().all(|w| {
                        w.value
                            .allocation
                            .local_id()
                            .is_some_and(|id| covered(id, &w.value.path))
                    })
            }
        }
    }

    // A single local allocation at a stable path (whole allocation or exact
    // field/element projection) can be marked async-shared for its subtree
    // without sharing sibling fields or other elements.
    pub(super) fn async_shared_target(&self) -> Option<(usize, Vec<Segment>)> {
        match self.root {
            Root::Allocation(home) if self.stable() => {
                home.local_id().map(|id| (id, self.path.clone()))
            }
            _ => None,
        }
    }

    // Unlike includes_shared (used to invalidate values), progress requires
    // a shared input on every alternative before it can defer a wait.
    pub(in super::super) fn only_shared_inputs(&self) -> bool {
        match &self.root {
            Root::Allocation(home) => matches!(home, Allocation::SharedInput(_)),
            Root::Choice(homes) => {
                !homes.is_empty()
                    && homes
                        .iter()
                        .all(|w| matches!(w.value.allocation, Allocation::SharedInput(_)))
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

    // Every `FixedRange` segment along the path must correspond to a tracked
    // entry-parameter index so two copies of this `Location` name the same element.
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

    /// Build a candidate selection indexed by a pending-provider observation
    /// so each candidate home carries the exact provider-choice condition.
    pub(in super::super) fn choice_by_provider(
        choice: crate::synchronization::progress::ScalarFact,
        locations: &[Self],
    ) -> Option<Self> {
        let (first, rest) = locations.split_first()?;
        if rest.is_empty() {
            return Some(first.clone());
        }
        let scalar_type = choice.ty();
        let mut candidates = Vec::with_capacity(locations.len());
        for (index, location) in locations.iter().enumerate() {
            let literal = crate::synchronization::progress::ScalarFact::from_integer(
                scalar_type,
                semantic_vocabulary::IntegerValue::Unsigned(u128::try_from(index).ok()?),
            )?;
            let guard = super::Assumption::equals(choice, literal);
            location.collect_candidates(
                &mut candidates,
                BranchConditions::Edge(std::slice::from_ref(&guard)),
                BranchConditions::ANY,
            );
        }
        let mut result = first.clone();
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

#[test]
fn sharing_a_choice_does_not_share_every_possible_allocation() {
    let first = Location::allocation(Allocation::Private(11));
    let second = Location::allocation(Allocation::Private(12));
    let mut choice = first.clone();
    choice.join_on(&second, BranchConditions::ANY, BranchConditions::ANY);
    let mut memory = super::Storage::default();
    memory.mark_async_shared(&choice);
    assert!(!first.is_async_shared(&memory.async_shared_allocations));
    assert!(!second.is_async_shared(&memory.async_shared_allocations));

    memory.mark_async_shared(&first);
    assert!(first.is_async_shared(&memory.async_shared_allocations));
    assert!(!choice.is_async_shared(&memory.async_shared_allocations));
    memory.mark_async_shared(&second);
    assert!(choice.is_async_shared(&memory.async_shared_allocations));
}

#[test]
fn sharing_a_projection_does_not_share_sibling_storage() {
    let root = Location::allocation(Allocation::ExclusiveInput(17));
    let mut field = root.clone();
    field
        .path
        .push(Segment::Field(terminal_psi::TerminalIdentityIndex(1)));
    let mut memory = super::Storage::default();
    memory.mark_async_shared(&field);
    assert!(!root.is_async_shared(&memory.async_shared_allocations));
    memory.mark_async_shared(&root);
    assert!(field.is_async_shared(&memory.async_shared_allocations));
}

#[test]
fn progress_cannot_defer_a_mixed_private_and_shared_choice() {
    let input = Location::input(PlaceId::new(1).unwrap());
    let other = Location::input(PlaceId::new(2).unwrap());
    let mut mixed = input.clone();
    mixed.join_on(&other, BranchConditions::ANY, BranchConditions::ANY);
    assert!(mixed.only_shared_inputs());
    let private = Location::allocation(Allocation::Private(1));
    mixed.join_on(&private, BranchConditions::ANY, BranchConditions::ANY);
    assert!(mixed.includes_shared());
    assert!(!mixed.only_shared_inputs());
}
