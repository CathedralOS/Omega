//! Follow a projected place back to its value before each assignment.
//! A field write replaces that field's packages and leaves sibling paths alone.
use super::*;

pub(crate) type CopyPoint = Option<usize>;

#[derive(Default)]
pub(crate) struct CopyHistory(Vec<Change>);

struct Change {
    previous: CopyPoint,
    kind: ChangeKind,
}

enum ChangeKind {
    Assign(Assignment),
    Join(usize),
}

impl CopyHistory {
    fn push(&mut self, previous: CopyPoint, kind: ChangeKind) -> CopyPoint {
        let point = self.0.len();
        self.0.push(Change { previous, kind });
        Some(point)
    }

    pub(crate) fn assign(&mut self, previous: CopyPoint, assignment: Assignment) -> CopyPoint {
        if previous.is_none() && assignment.value.is_none() {
            return None;
        }
        self.push(previous, ChangeKind::Assign(assignment))
    }

    pub(crate) fn join(&mut self, left: CopyPoint, right: CopyPoint) -> CopyPoint {
        if left == right {
            return left;
        }
        left?;
        self.push(left, ChangeKind::Join(right?))
    }

    pub(crate) fn related(
        &self,
        program: &TypedTrees,
        state: &State,
        head: CopyPoint,
        left: &PackageSubject,
        right: &PackageSubject,
    ) -> bool {
        if left == right {
            return true;
        }
        if head.is_none() {
            return false;
        }
        let mut paths = vec![(head, left.clone(), right.clone())];
        // A common predecessor of two arms can be visited twice with the same
        // pair. Expand each distinct question at a join only once.
        let mut visited_joins: Vec<(usize, PackageSubject, PackageSubject)> = Vec::new();
        while let Some((mut point, mut left, mut right)) = paths.pop() {
            while left != right {
                let Some(index) = point else { return false };
                let change = &self.0[index];
                match &change.kind {
                    ChangeKind::Assign(assignment) => {
                        for place in [&mut left, &mut right] {
                            if !assignment.before(program, state, place) {
                                return false;
                            }
                        }
                    }
                    ChangeKind::Join(other) => {
                        if visited_joins
                            .iter()
                            .any(|(join_point, seen_left, seen_right)| {
                                *join_point == index && seen_left == &left && seen_right == &right
                            })
                        {
                            break;
                        }
                        visited_joins.push((index, left.clone(), right.clone()));
                        paths.push((Some(*other), left.clone(), right.clone()));
                    }
                }
                point = change.previous;
            }
        }
        true
    }
}
