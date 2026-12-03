//! Each possible slice carries its own backing allocation and half-open window.
//! A length check or projection must hold for every slice reaching the join.

use super::super::super::progress::ScalarFact;
use super::{Location, Storage};
use std::{ops::Range, rc::Rc};

#[derive(Clone, PartialEq, Eq)]
pub(in super::super) struct Window {
    backing: Location,
    range: Range<u64>,
}

#[derive(Clone)]
pub(in super::super) enum Views {
    One(Window),
    Several {
        windows: Rc<[Window]>,
        /// A control-flow choice fixes one length for all copies of the descriptor.
        /// A summary of possibly different cells carries only the bounds.
        length_identity: Option<usize>,
    },
}

impl Views {
    pub(in super::super) fn new(backing: Location, range: Range<u64>) -> Self {
        Self::One(Window { backing, range })
    }

    fn windows(&self) -> &[Window] {
        match self {
            Self::One(window) => std::slice::from_ref(window),
            Self::Several { windows, .. } => windows,
        }
    }

    pub(super) fn join(
        &mut self,
        other: &Self,
        borrow: &mut impl FnMut(&mut Location, &Location),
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
        let mut candidates = self.windows().to_vec();
        for window in other.windows() {
            if !candidates.contains(window) {
                candidates.push(window.clone());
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
        self.windows().iter().fold((u64::MAX, 0), |(min, max), w| {
            let length = w.range.end - w.range.start;
            (min.min(length), max.max(length))
        })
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
                windows: windows.iter().map(narrow).collect::<Option<_>>()?,
                length_identity: None,
            },
        })
    }

    pub(super) fn element(&self, index: Option<ScalarFact>) -> Option<Location> {
        self.project(|w| Storage::index_in(w.backing.clone(), index, w.range.clone()))
    }

    pub(super) fn fixed_element(&self, offset: u64) -> Option<Location> {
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
        let mut windows = self.windows().iter().map(project);
        let mut result = windows.next()??;
        for location in windows {
            result.join(&location?);
        }
        Some(result)
    }
}
