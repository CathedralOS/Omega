// We model activation-local storage as a persistent table of allocations
// (`contents`, keyed by dense fresh IDs from `next_identity`) paired with
// disjunctive path conditions (`conditions`) and a `selected` side-table for
// strong writes through multi-candidate borrows (`Location`). A by-value copy
// allocates a new home, while references (`Stored::Reference`) and slice views
// (`Stored::View`) keep pointing at the original allocation so aliases observe
// each other's writes.
//
// Reads (`get`) check `selected` first for exact suffixes of a tracked choice,
// then join across every candidate allocation in `Location`, and finally filter
// scalar alternatives by `conditions`. Writes (`set`) update `selected` strongly
// when the target is a tracked unshared choice and apply weak, branch-guarded
// updates to each underlying candidate allocation.
//
// We only prove facts about private allocations and exclusive/shared entry
// inputs. Once an opaque service call with unknown reach returns,
// `forget_storage` clears `contents`, `selected`, and `conditions` while keeping
// `next_identity` (so newly allocated homes stay distinct across forks) and
// `async_shared_allocations` (so concurrent mutators remain tracked).

mod conditions;
mod contents;
mod join;
mod location;
mod views;
use conditions::ActiveConditions;
pub(super) use join::Arrivals;
use location::Allocation;
pub(super) use location::Location;
pub(super) use views::Views;

use super::super::facts::BranchFacts;
use crate::synchronization::progress::condition::Assumption;
use contents::Resident;
pub(super) use contents::Stored;
use semantic_vocabulary::{PlaceId, StructuralCaseId};
use std::cell::Cell;
use std::rc::Rc;
use terminal_psi::StructuralPathSegment as Segment;

#[derive(Clone, Default)]
pub(super) struct Storage {
    // Shared by forked executions. This supplier of fresh names is excluded
    // from joins and worklist keys; frame/control visitation bounds the calls.
    next_identity: Rc<Cell<usize>>,
    pub(super) conditions: ActiveConditions,
    contents: BranchFacts<usize, Stored>,
    pub(super) after_opaque_return: bool,
    /// A write through a selected reference establishes its value even
    /// when the individual candidate allocations only receive weak updates.
    selected: Rc<Vec<(Location, Stored)>>,
    // Until the caller observes the step result, a rejected step has the old
    // storage and a returned step has the worker's writes.
    pub(super) step_alternatives: Rc<Vec<usize>>,
    /// Local allocations shared with an asynchronous native worker thread whose
    /// body mutates atomics on that allocation. Preserved across opaque returns.
    pub(super) async_shared_allocations: Rc<Vec<(usize, Vec<Segment>)>>,
}

#[derive(Clone)]
struct CaseEffect {
    identity: usize,  // Matches `Stored::Observed { identity, .. }` on `target`.
    target: Location, // Cell refined when the outcome tag is inspected.
    cases: Vec<(StructuralCaseId, Stored)>, // Per-case refined value for `target`.
}

impl Storage {
    /// Existing borrows no longer identify storage whose contents can be proved.
    /// Keep the allocation counter shared across forks so new homes stay distinct.
    pub(super) fn forget_storage(&mut self) {
        self.contents = BranchFacts::default();
        self.selected = Rc::default();
        self.conditions = ActiveConditions::default();
        self.after_opaque_return = true;
    }

    pub(super) fn assume(&mut self, condition: Assumption) {
        self.conditions.assume(condition);
    }

    pub(super) fn mark_async_shared(&mut self, location: &Location) {
        if let Some((id, path)) = location.async_shared_target()
            && !self
                .async_shared_allocations
                .iter()
                .any(|(existing_id, existing_path)| {
                    *existing_id == id && path.starts_with(existing_path)
                })
        {
            Rc::make_mut(&mut self.async_shared_allocations).push((id, path));
        }
    }

    pub(super) fn join(&mut self, other: &Self, mut arrivals: Arrivals<'_>) {
        self.after_opaque_return |= other.after_opaque_return;
        if !self.async_shared_allocations.is_empty()
            && !Rc::ptr_eq(
                &self.async_shared_allocations,
                &other.async_shared_allocations,
            )
        {
            if other.async_shared_allocations.is_empty() {
                self.async_shared_allocations = Rc::clone(&other.async_shared_allocations);
            } else {
                Rc::make_mut(&mut self.async_shared_allocations)
                    .retain(|id| other.async_shared_allocations.contains(id));
            }
        }
        if !self.selected.is_empty() && !Rc::ptr_eq(&self.selected, &other.selected) {
            if other.selected.is_empty() {
                self.selected = Rc::clone(&other.selected);
            } else {
                Rc::make_mut(&mut self.selected).retain_mut(|(place, value)| {
                    if let Some((_, incoming)) =
                        other.selected.iter().find(|(home, _)| home == place)
                    {
                        arrivals.value(value, incoming);
                        true
                    } else {
                        false
                    }
                });
            }
        }
        self.contents
            .union(&other.contents, |left, right| arrivals.value(left, right));
        arrivals.record(self);
        self.conditions.join(&other.conditions);
    }

    pub(super) fn allocate(&mut self, contents: Stored) -> Location {
        self.allocate_with(contents, Allocation::Private)
    }

    pub(super) fn input(&mut self) -> Location {
        self.allocate_with(Stored::INCOMING, Allocation::ExclusiveInput)
    }

    pub(super) fn observation(
        &self,
        scalar_type: semantic_vocabulary::ScalarType,
        pending_provider: bool,
    ) -> super::super::progress::ScalarFact {
        super::super::progress::ScalarFact::Observation {
            occurrence: self.fresh_identity(),
            scalar_type,
            pending_provider,
        }
    }

    pub(super) fn unsigned_extent(
        &self,
        scalar_type: semantic_vocabulary::ScalarType,
        views: &Views,
    ) -> Option<super::super::progress::ScalarFact> {
        use super::super::progress::ScalarFact;
        if !matches!(scalar_type, semantic_vocabulary::ScalarType::Integer(ty)
            if ty.sign() == semantic_vocabulary::IntegerSign::Unsigned && ty.bits() == Some(64))
        {
            return None;
        }
        let (min, max) = views.lengths();
        if min == max {
            return ScalarFact::from_integer(
                scalar_type,
                semantic_vocabulary::IntegerValue::Unsigned(min.into()),
            );
        }
        Some(ScalarFact::BoundedUnsigned {
            occurrence: views
                .length_identity()
                .unwrap_or_else(|| self.fresh_identity()),
            scalar_type,
            min,
            max,
        })
    }

    pub(super) fn fresh_identity(&self) -> usize {
        let id = self.next_identity.get();
        self.next_identity.set(id + 1);
        id
    }

    fn allocate_with(&mut self, contents: Stored, home: fn(usize) -> Allocation) -> Location {
        let id = self.fresh_identity();
        self.contents.insert(id, contents);
        Location::allocation(home(id))
    }

    /// The outcome remains usable when moved or copied. Its tag only refines
    /// the resident while all incoming paths preserve this exact observation.
    pub(super) fn allocate_outcome(
        &mut self,
        mut outcome: Stored,
        target: Location,
        resident: Stored,
        cases: Vec<(StructuralCaseId, Stored)>,
    ) -> Location {
        let identity = self.fresh_identity();
        self.set(
            &target,
            Stored::Observed {
                identity,
                value: Rc::new(resident),
            },
        );
        outcome.attach_observation(Rc::new(CaseEffect {
            identity,
            target,
            cases,
        }));
        self.allocate(outcome)
    }

    pub(super) fn step_variant(&mut self, case: StructuralCaseId) -> Stored {
        let alternative = self.fresh_identity();
        Rc::make_mut(&mut self.step_alternatives).push(alternative);
        Stored::step_variant(case, alternative)
    }

    pub(super) fn select_outcome(&mut self, outcome: &Stored, tag: StructuralCaseId) {
        if let Some(id) = outcome.step_alternative()
            && let Ok(index) = self.step_alternatives.binary_search(&id)
        {
            Rc::make_mut(&mut self.step_alternatives).remove(index);
        }
        let Some(effect) = outcome.observation() else {
            return;
        };
        if let Stored::Observed { identity, .. } = self.get(&effect.target)
            && identity == effect.identity
            && let Some((_, value)) = effect.cases.iter().find(|(case, _)| *case == tag)
        {
            self.set(
                &effect.target,
                Stored::Observed {
                    identity,
                    value: Rc::new(value.clone()),
                },
            );
        }
    }

    pub(super) fn locate(
        &self,
        bindings: &super::activation::Bindings,
        root: PlaceId,
        path: &[Segment],
    ) -> Option<Location> {
        let mut location = bindings.places.get(&root)?.clone();
        for (i, segment) in path.iter().enumerate() {
            if let Segment::RuntimeIndex { index, .. } = segment {
                let operand = bindings.contents(index).under(&self.conditions);
                location = if let Stored::View(views) = self.get(&location) {
                    operand.index_target(|word| views.element(word))?
                } else {
                    let root_type = bindings.machine.structural_place_type(root)?;
                    let extent =
                        super::super::spin::fixed_extent(bindings.module, root_type, &path[..i])?;
                    operand
                        .index_target(|word| Self::index_in(location.clone(), word, 0..extent))?
                };
            } else {
                location = self.project(location, std::slice::from_ref(segment))?;
            }
        }
        Some(location)
    }

    pub(super) fn view_element(
        &self,
        view: &Location,
        index: Stored,
        path: &[Segment],
    ) -> Option<Location> {
        let Stored::View(views) = self.get(view) else {
            return None;
        };
        let location = index
            .under(&self.conditions)
            .index_target(|word| views.element(word))?;
        self.project(location, path)
    }

    pub(super) fn index(
        location: Location,
        operand: Option<super::super::progress::ScalarFact>,
        extent: u64,
    ) -> Option<Location> {
        Self::index_in(location, operand.map(Resident::Value), 0..extent)
    }

    /// The index is relative to the checked window. Translate it back to the
    /// backing allocation so overlapping views read and write the same element.
    fn index_in(
        mut location: Location,
        operand: Option<Resident>,
        window: std::ops::Range<u64>,
    ) -> Option<Location> {
        if window.is_empty() {
            return None;
        }
        let offset = match operand {
            Some(Resident::Zero) => Some(0),
            Some(Resident::Value(word)) if word.literal().is_some() => Some(word.index()?),
            _ => None,
        };
        let index = match offset {
            Some(offset) => {
                let index = window.start.checked_add(offset)?;
                if index >= window.end {
                    return None;
                }
                index
            }
            None if window.end - window.start == 1 => window.start,
            None => {
                let id = operand.and_then(|value| match value {
                    Resident::Value(super::super::progress::ScalarFact::EntryInput(input)) => {
                        Some(input.id)
                    }
                    _ => None,
                });
                location.select(window, id);
                return Some(location);
            }
        };
        location.path.push(Segment::FixedIndex(index));
        Some(location)
    }

    pub(super) fn project(&self, mut location: Location, path: &[Segment]) -> Option<Location> {
        for segment in path {
            match segment {
                Segment::Field(_) => location.path.push(segment.clone()),
                Segment::FixedIndex(index) => {
                    if let Stored::View(views) = self.get(&location) {
                        location = views.fixed_element(*index)?;
                    } else {
                        location.path.push(segment.clone());
                    }
                }
                Segment::Case(tag) if self.get(&location).tag() == Some(*tag) => {
                    location.path.push(segment.clone());
                }
                Segment::Referent if !location.is_choice() && location.includes_shared() => {
                    location.path.push(segment.clone());
                }
                Segment::Referent => {
                    let Stored::Reference(referent) = self.get(&location) else {
                        return None;
                    };
                    location = referent;
                }
                _ => return None,
            }
        }
        Some(location)
    }

    pub(super) fn get(&self, location: &Location) -> Stored {
        let mut result: Option<Stored> = None;
        let check_selected = !self.selected.is_empty() && location.tracks_selection();
        if check_selected {
            for (home, stored) in self.selected.iter() {
                if let Some(path) = home.suffix(location) {
                    return stored.read(path).under(&self.conditions);
                }
            }
        }
        location.each_candidate(|allocation, path, branches| {
            let value = allocation
                .local_id()
                .and_then(|id| self.contents.get(&id))
                .unwrap_or(&Stored::Unknown)
                .read(path);
            if let (Some(prior), Some(branches)) = (&mut result, branches) {
                prior.join_on(&value, (branches.earlier, branches.selected));
            } else {
                result = Some(value);
            }
        });
        let mut value = result.unwrap_or_default();
        if check_selected {
            for (home, stored) in self.selected.iter() {
                if let Some(path) = location.suffix(home) {
                    *value.project_mut(path) = stored.clone();
                }
            }
        }
        value.under(&self.conditions)
    }

    /// A caller can account for an unknown incoming value. It cannot
    /// establish progress for a private candidate that this activation left held.
    pub(super) fn only_caller_can_block(
        &self,
        location: &Location,
        mut can_block: impl FnMut(&Stored) -> bool,
    ) -> bool {
        let mut caller = false;
        let mut local = false;
        location.each_home(|home, path| {
            if local {
                return;
            }
            match home {
                Allocation::SharedInput(_) => caller = true,
                _ => {
                    let value = home
                        .local_id()
                        .and_then(|id| self.contents.get(&id))
                        .unwrap_or(&Stored::Unknown)
                        .read(path);
                    if matches!(home, Allocation::ExclusiveInput(_)) && value.is_incoming() {
                        caller = true;
                    } else {
                        local |= can_block(&value);
                    }
                }
            }
        });
        caller && !local
    }

    pub(super) fn set(&mut self, location: &Location, new: Stored) {
        let shared = location.includes_shared();
        let tracks = location.tracks_selection();
        if !self.selected.is_empty() || (tracks && !shared) {
            let choices = Rc::make_mut(&mut self.selected);
            let mut contained = false;
            if !choices.is_empty() {
                choices.retain_mut(|(home, stored)| {
                    if !shared && let Some(path) = home.suffix(location) {
                        *stored.project_mut(path) = new.clone();
                        contained = true;
                        return true;
                    }
                    !home.may_be_written_by(location)
                });
            }
            if tracks && !contained && !shared {
                choices.push((location.clone(), new.clone()));
            }
        }
        location.each_candidate(|allocation, path, alternatives| {
            if let Some(id) = allocation.local_id() {
                self.contents.get_or_insert_with(id, Stored::default).write(
                    path,
                    &new,
                    alternatives.map(|branches| (branches.skipped, branches.selected)),
                );
            }
        });
    }
}
