// Tracks slice view descriptors (`Views`) as one or more branch-guarded
// `(backing, range)` windows so length queries and indexing stay tied to the backing allocation.

use super::conditions::{BranchConditions, Witness};
use super::contents::{Resident, Stored};
use super::{Location, Storage};
use crate::synchronization::progress::ScalarFact;
use crate::synchronization::progress::condition::Assumption;
use semantic_vocabulary::IntegerValue;
use std::{ops::Range, rc::Rc};

#[derive(Clone, PartialEq, Eq)]
pub(in super::super) struct Window {
    backing: Location, // Underlying array allocation this slice borrows from.
    range: Range<u64>, // Half-open `[start, end)` element window within `backing`.
}

#[derive(Clone)]
pub(in super::super) enum Views {
    One(Window),
    Several {
        windows: Rc<[Witness<Window>]>,
        /// A control-flow choice fixes one length for all copies of the descriptor.
        /// A summary of possibly different cells carries only the bounds.
        length_identity: Option<usize>,
    },
}

impl Views {
    pub(in super::super) fn new(backing: Location, range: Range<u64>) -> Self {
        Self::One(Window { backing, range })
    }

    pub(in super::super) fn same_view(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::One(left), Self::One(right)) => left == right,
            (Self::Several { windows: left, .. }, Self::Several { windows: right, .. }) => {
                Rc::ptr_eq(left, right)
            }
            _ => false,
        }
    }

    pub(super) fn join(
        &mut self,
        other: &Self,
        borrow: &mut impl FnMut(&mut Location, &Location),
        paths: (BranchConditions, BranchConditions),
        arrival: Option<&Storage>,
    ) {
        if let (Self::One(left), Self::One(right)) = (&mut *self, other)
            && left.range == right.range
        {
            borrow(&mut left.backing, &right.backing);
            return;
        }
        if let (Self::Several { windows: left, .. }, Self::Several { windows: right, .. }) =
            (&*self, other)
            && Rc::ptr_eq(left, right)
        {
            return;
        }
        let count = |v: &Self| match v {
            Self::One(_) => 1,
            Self::Several { windows, .. } => windows.len(),
        };
        let mut candidates = Vec::with_capacity(count(self) + count(other));
        for (views, incoming, other) in [(&*self, paths.0, paths.1), (other, paths.1, paths.0)] {
            let mut include = |window: &Window, prior: &[Assumption]| {
                incoming.extend(prior, other, |when| {
                    Witness::include(&mut candidates, window.clone(), when);
                });
            };
            match views {
                Self::One(window) => include(window, &[]),
                Self::Several { windows, .. } => {
                    for window in windows.iter() {
                        include(&window.value, &window.when);
                    }
                }
            }
        }
        let length_identity = arrival
            .filter(|_| self.has_single_length_value() && other.has_single_length_value())
            .map(Storage::fresh_identity);
        *self = Self::Several {
            windows: candidates.into(),
            length_identity,
        };
    }

    fn has_single_length_value(&self) -> bool {
        if self.length_identity().is_some() {
            return true;
        }
        let (min, max) = self.lengths();
        min == max
    }

    pub(super) fn length_identity(&self) -> Option<usize> {
        match self {
            Self::One(_) => None,
            Self::Several {
                length_identity, ..
            } => *length_identity,
        }
    }

    pub(super) fn lengths(&self) -> (u64, u64) {
        let length = |window: &Window| window.range.end - window.range.start;
        match self {
            Self::One(window) => (length(window), length(window)),
            Self::Several { windows, .. } => {
                windows.iter().fold((u64::MAX, 0), |(min, max), row| {
                    let length = length(&row.value);
                    (min.min(length), max.max(length))
                })
            }
        }
    }

    /// Keep the length tied to the branch that selected this descriptor. A
    /// copied descriptor must also give the same answer when read twice.
    pub(in super::super) fn length_value(&self, bounds: ScalarFact) -> Stored {
        let Self::Several {
            windows,
            length_identity,
            ..
        } = self
        else {
            return Stored::Scalar(bounds);
        };
        if bounds.literal().is_some() || windows.iter().all(|row| row.when.is_empty()) {
            return Stored::Scalar(bounds);
        }
        let mut values = Vec::with_capacity(windows.len());
        for row in windows.iter() {
            let length = row.value.range.end - row.value.range.start;
            let Some(word) =
                ScalarFact::from_integer(bounds.ty(), IntegerValue::Unsigned(length.into()))
            else {
                return Stored::Scalar(bounds);
            };
            let mut when = row.when.clone();
            if length_identity.is_some() {
                when.push(Assumption::equals(bounds, word));
            }
            Witness::include(&mut values, Resident::Value(word), when);
        }
        Stored::Alternatives {
            pending_provider: false,
            values,
        }
    }

    pub(in super::super) fn subslice(&self, range: Range<u64>) -> Option<Self> {
        let narrow = |window: &Window| {
            let start = window.range.start.checked_add(range.start)?;
            let end = window.range.start.checked_add(range.end)?;
            (start <= end && end <= window.range.end).then(|| Window {
                backing: window.backing.clone(),
                range: start..end,
            })
        };
        Some(match self {
            Self::One(window) => Self::One(narrow(window)?),
            Self::Several { windows, .. } => Self::Several {
                windows: windows
                    .iter()
                    .map(|row| {
                        Some(Witness {
                            value: narrow(&row.value)?,
                            when: row.when.clone(),
                        })
                    })
                    .collect::<Option<_>>()?,
                // Sub-slicing produces a derived descriptor whose length is no
                // longer tied to the parent join's `length_identity`.
                length_identity: None,
            },
        })
    }

    pub(super) fn element(&self, index: Option<Resident>) -> Option<Location> {
        self.project(|w| Storage::index_in(w.backing.clone(), index, w.range.clone()))
    }

    pub(in super::super) fn fixed_element(&self, offset: u64) -> Option<Location> {
        self.project(|window| {
            let index = window.range.start.checked_add(offset)?;
            if index >= window.range.end {
                return None;
            }
            let mut location = window.backing.clone();
            location
                .path
                .push(terminal_psi::StructuralPathSegment::FixedIndex(index));
            Some(location)
        })
    }

    fn project(&self, project: impl Fn(&Window) -> Option<Location>) -> Option<Location> {
        match self {
            Self::One(window) => project(window),
            Self::Several { windows, .. } => Location::from_alternatives(windows, project),
        }
    }
}
