// A caller can supply the same storage to many downstream instructions.
// Remember only fully explored, acyclic branches without policy requirements
// or retained owners. These have no rule whose answer depends on the original
// instruction, its principals, or the set of domains permitted by a provider.
use super::{AccessOperation, FlatMap, MachineId, Subject, SubjectCallers};
use std::sync::Mutex;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Check {
    Access(AccessOperation, bool),
    Outside(bool),
}

type Branches = FlatMap<(Subject, Check), ()>;

// Bound scratch independently of the number of paths through the graph.
// Once a shard fills, further subjects take the ordinary walk. No lock spans
// descriptor substitution, rule checking, or a recursive lookup.
pub(super) struct UnrestrictedBranches {
    shards: Box<[Mutex<Branches>]>,
}

impl UnrestrictedBranches {
    pub(super) fn new() -> Self {
        Self {
            shards: (0..256).map(|_| Mutex::default()).collect(),
        }
    }

    fn shard(&self, subject: &Subject) -> std::sync::MutexGuard<'_, Branches> {
        self.shards[subject.machine.get() as usize % self.shards.len()]
            .lock()
            .expect("permission branch table poisoned")
    }
}

enum Visit {
    Enter,
    FinishOwner,
    FinishBranch(usize),
}

pub(super) struct CallerWalk<'a> {
    branches: &'a UnrestrictedBranches,
    check: Check,
    pending: Vec<(Subject, Visit)>,
    visited: FlatMap<Subject, bool>,
    // A single counter invalidates every enclosing candidate without scanning
    // the stack. Siblings opened later start at the new count.
    barriers: usize,
}

impl<'a> CallerWalk<'a> {
    pub(super) fn new(branches: &'a UnrestrictedBranches, check: Check, original: Subject) -> Self {
        Self {
            branches,
            check,
            pending: vec![(original, Visit::Enter)],
            visited: FlatMap::default(),
            barriers: 0,
        }
    }

    pub(super) fn next(&mut self) -> Result<Option<Subject>, MachineId> {
        while let Some((subject, visit)) = self.pending.pop() {
            match visit {
                Visit::FinishOwner => {
                    self.visited.insert(subject, true);
                    continue;
                }
                Visit::FinishBranch(start) => {
                    if start == self.barriers {
                        let mut shard = self.branches.shard(&subject);
                        if shard.rows.len() < 256 {
                            shard.insert((subject, self.check), ());
                        }
                    }
                    continue;
                }
                Visit::Enter => {}
            }
            match self.visited.get(&subject) {
                Some(true) => {
                    // An ordinary back edge is allowed by the original walk,
                    // but cannot establish an independent branch summary.
                    self.barriers += 1;
                    continue;
                }
                Some(false) => return Err(subject.machine),
                None => {}
            }
            if !self.visited.rows.is_empty() {
                let key = (subject, self.check);
                if self.branches.shard(&key.0).get(&key).is_some() {
                    continue;
                }
                return Ok(Some(key.0));
            }
            return Ok(Some(subject));
        }
        Ok(None)
    }

    pub(super) fn enter(&mut self, subject: &Subject, retained: bool) {
        self.visited.insert(subject.clone(), !retained);
    }

    pub(super) fn follow(
        &mut self,
        subject: Subject,
        retained: bool,
        has_requirements: bool,
        callers: SubjectCallers,
    ) {
        if retained {
            self.barriers += 1;
            self.pending.push((subject, Visit::FinishOwner));
        } else if has_requirements {
            self.barriers += 1;
        } else if self.visited.rows.len() > 1 {
            self.pending
                .push((subject, Visit::FinishBranch(self.barriers)));
        }
        self.pending.extend(
            callers
                .subjects
                .into_iter()
                .map(|caller| (caller, Visit::Enter)),
        );
    }
}

#[cfg(test)]
mod tests {
    use super::super::{BlockId, DescriptorCallOrigin, DescriptorSourceOrigin};
    use super::*;

    fn subject(position: u32) -> Subject {
        Subject {
            machine: MachineId::new(1).unwrap(),
            position: (BlockId::new(1).unwrap(), position),
            source: DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Empty),
            active_principal: true,
            public_input: None,
        }
    }

    fn descend(walk: &mut CallerWalk<'_>, retained: bool, governed: bool, positions: &[u32]) {
        let current = walk.next().unwrap().unwrap();
        walk.enter(&current, retained);
        walk.follow(
            current,
            retained,
            governed,
            SubjectCallers {
                subjects: positions.iter().copied().map(subject).collect(),
                has_empty_actuals: false,
            },
        );
    }

    fn reaches(branches: &UnrestrictedBranches, check: Check, position: u32) -> bool {
        let mut walk = CallerWalk::new(branches, check, subject(0));
        descend(&mut walk, false, false, &[position]);
        walk.next().unwrap().is_some()
    }

    #[test]
    fn only_completed_branches_with_the_exact_subject_and_check_are_reusable() {
        let branches = UnrestrictedBranches::new();
        let read = Check::Access(AccessOperation::Read, true);
        let mut walk = CallerWalk::new(&branches, read, subject(0));
        descend(&mut walk, false, false, &[1]);
        descend(&mut walk, false, false, &[2]);
        assert!(reaches(&branches, read, 1));
        descend(&mut walk, false, false, &[]);
        assert!(walk.next().unwrap().is_none());
        assert!(!reaches(&branches, read, 1));
        assert!(reaches(&branches, read, 3));
        assert!(reaches(
            &branches,
            Check::Access(AccessOperation::Write, true),
            1
        ));
        assert!(reaches(
            &branches,
            Check::Access(AccessOperation::Read, false),
            1
        ));
        assert!(reaches(&branches, Check::Outside(false), 1));
    }

    #[test]
    fn governed_descendants_owners_and_back_edges_prevent_reuse() {
        for (retained, governed, children) in [
            (false, true, vec![]),
            (true, false, vec![3]),
            (false, false, vec![1]),
        ] {
            let branches = UnrestrictedBranches::new();
            let check = Check::Outside(false);
            let mut walk = CallerWalk::new(&branches, check, subject(0));
            descend(&mut walk, false, false, &[1]);
            descend(&mut walk, false, false, &[2]);
            descend(&mut walk, retained, governed, &children);
            if retained {
                descend(&mut walk, false, false, &[]);
            }
            assert!(walk.next().unwrap().is_none());
            assert!(reaches(&branches, check, 1));
        }
    }

    #[test]
    fn recursive_owner_still_fails() {
        let branches = UnrestrictedBranches::new();
        let mut walk = CallerWalk::new(&branches, Check::Outside(true), subject(0));
        descend(&mut walk, true, false, &[0]);
        assert!(matches!(walk.next(), Err(machine) if machine == subject(0).machine));
    }
}
