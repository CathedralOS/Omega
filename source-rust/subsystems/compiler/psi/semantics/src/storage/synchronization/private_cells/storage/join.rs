// Joins borrowed `Location`s together with the storage contents from their own
// control-flow arms so a cell cleared on every arm stays proved clear after the join.

use super::{Location, Storage, Stored};

pub(in super::super) struct Arrivals<'a> {
    left: &'a Storage,
    right: &'a Storage,
    selections: Vec<Selection>, // Deduplicates `(left, right)` borrow pairs joined during one merge.
}

struct Selection {
    left: Location,
    right: Location,
    result: Location, // Joined choice location returned to callers.
    contents: Stored, // Join of `left.get(left)` and `right.get(right)` under their arm guards.
}

impl<'a> Arrivals<'a> {
    pub(in super::super) fn new(left: &'a Storage, right: &'a Storage) -> Self {
        Self {
            left,
            right,
            selections: Vec::new(),
        }
    }

    pub(in super::super) fn place(&mut self, left: &mut Location, right: &Location) {
        if left == right {
            return;
        }
        if let Some(known) = self
            .selections
            .iter()
            .find(|selection| selection.left == *left && selection.right == *right)
        {
            *left = known.result.clone();
            return;
        }
        let mut result = left.clone();
        let paths = (
            self.left.conditions.branches(),
            self.right.conditions.branches(),
        );
        result.join_on(right, paths.0, paths.1);
        let mut contents = self.left.get(left);
        contents.join_with(
            &self.right.get(right),
            &mut |left, right| left.join_on(right, paths.0, paths.1),
            paths,
            Some(self.left),
        );
        self.selections.push(Selection {
            left: left.clone(),
            right: right.clone(),
            result: result.clone(),
            contents,
        });
        *left = result;
    }

    pub(in super::super) fn value(&mut self, left: &mut Stored, right: &Stored) {
        let left_memory = self.left;
        let paths = (
            self.left.conditions.branches(),
            self.right.conditions.branches(),
        );
        left.join_with(
            right,
            &mut |left, right| self.place(left, right),
            paths,
            Some(left_memory),
        );
    }

    pub(super) fn record(self, storage: &mut Storage) {
        let known = std::rc::Rc::make_mut(&mut storage.selected);
        known.extend(self.selections.into_iter().filter_map(|selection| {
            (selection.result.tracks_selection()
                && !selection.result.includes_shared()
                && !matches!(selection.contents, Stored::Unknown))
            .then_some((selection.result, selection.contents))
        }));
    }
}
