// A caller can supply the same storage to many downstream instructions.
// Only a fully checked component with no policies or retained owners along
// any reachable path is independent of the original instruction.
use super::{AccessOperation, FlatMap, MachineId, Subject, SubjectCallers};
use std::sync::Mutex;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Check {
    Access(AccessOperation, bool),
    Outside(bool),
}

// When a completed branch has zero policy requirements on every reachable node,
// `AccessOperation` only affects the four `may_write` checks (`reads_and_writes().1`).
// Collapsing distinct write-like operations onto one key eliminates duplicate
// walks and shard pressure without weakening any soundness check.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum CheckKey {
    Access {
        may_write: bool,
        include_contents: bool,
    },
    Outside(bool),
}

impl From<Check> for CheckKey {
    fn from(check: Check) -> Self {
        match check {
            Check::Access(operation, include_contents) => Self::Access {
                may_write: operation.reads_and_writes().1,
                include_contents,
            },
            Check::Outside(may_write) => Self::Outside(may_write),
        }
    }
}

type Branches = FlatMap<(Subject, CheckKey), ()>;

pub(super) struct UnrestrictedBranches {
    shards: Box<[Mutex<Branches>]>,
    shard_limit: usize,
    pub(super) parameters: super::BareParameters,
}

impl Drop for UnrestrictedBranches {
    fn drop(&mut self) {
        if worker_budget::current_workers() > 1 && self.shards.len() >= 16 {
            use worker_budget::prelude::*;
            let shards = std::mem::take(&mut self.shards);
            shards.into_vec().into_par_iter().for_each(drop);
        }
    }
}

impl UnrestrictedBranches {
    pub(super) fn new(machine_count: usize) -> Self {
        // Bound scratch by module size, independently of the number of
        // paths. Recycle each shard independently so early, cold branches
        // cannot permanently displace later shared caller components.
        const SHARDS: usize = 256;
        Self {
            shards: (0..SHARDS).map(|_| Mutex::default()).collect(),
            shard_limit: 256.max(machine_count.saturating_mul(128) / SHARDS),
            parameters: super::BareParameters::default(),
        }
    }

    // A bare input has no producer whose initial state depends on the
    // instruction. Its substitution visits the same incoming calls at
    // every use. Only the completed proof key uses the entry position;
    // the active walk and all rule routes retain the actual instruction.
    fn key(&self, mut subject: Subject, check: Check) -> (Subject, CheckKey) {
        if let Some((entry, _)) = self.parameters.get(&subject) {
            subject.position = (entry, 0);
        }
        (subject, CheckKey::from(check))
    }

    fn shard(&self, key: &(Subject, CheckKey)) -> std::sync::MutexGuard<'_, Branches> {
        let index = (Branches::key_hash(key) >> 32) as usize % self.shards.len();
        self.shards[index]
            .lock()
            .expect("permission branch table poisoned")
    }
}

enum Visit {
    Enter(Subject),
    Finish(usize),
}

#[derive(Clone, Copy)]
enum State {
    Active(usize),
    Retained,
    Complete { unrestricted: bool },
}

pub(super) struct CallerWalk<'a> {
    branches: &'a UnrestrictedBranches,
    check: Check,
    pending: Vec<Visit>,
    visited: FlatMap<Subject, State>,
    // Path-based strongly connected components. Each candidate root holds
    // the discovery index and barrier count when the branch opened.
    active: Vec<usize>,
    roots: Vec<(usize, usize)>,
    barriers: usize,
}

impl<'a> CallerWalk<'a> {
    pub(super) fn new(branches: &'a UnrestrictedBranches, check: Check, original: Subject) -> Self {
        Self {
            branches,
            check,
            pending: vec![Visit::Enter(original)],
            visited: FlatMap::default(),
            active: Vec::new(),
            roots: Vec::new(),
            barriers: 0,
        }
    }

    pub(super) fn next(&mut self) -> Result<Option<Subject>, MachineId> {
        while let Some(visit) = self.pending.pop() {
            let subject = match visit {
                Visit::Finish(index) => {
                    self.finish(index);
                    continue;
                }
                Visit::Enter(subject) => subject,
            };
            match self.visited.get(&subject).copied() {
                Some(State::Retained) => return Err(subject.machine),
                Some(State::Active(index)) => {
                    // The suffix belongs to one component. It cannot be
                    // published until all exits of its oldest root succeed.
                    while self.roots.last().is_some_and(|&(root, _)| root > index) {
                        self.roots.pop();
                    }
                    continue;
                }
                Some(State::Complete { unrestricted }) => {
                    if !unrestricted {
                        self.barriers += 1;
                    }
                    continue;
                }
                None => {}
            }
            if self.visited.rows.is_empty() {
                if self.branches.parameters.get(&subject).is_some() {
                    let position = subject.position;
                    let mut key = self.branches.key(subject, self.check);
                    if self.branches.shard(&key).get(&key).is_some() {
                        continue;
                    }
                    key.0.position = position;
                    return Ok(Some(key.0));
                }
                return Ok(Some(subject));
            }
            let position = subject.position;
            let mut key = self.branches.key(subject, self.check);
            if self.branches.shard(&key).get(&key).is_none() {
                key.0.position = position;
                return Ok(Some(key.0));
            }
        }
        Ok(None)
    }

    pub(super) fn enter(&mut self, subject: &Subject, retained: bool) {
        let index = self.visited.rows.len();
        self.active.push(index);
        self.roots.push((index, self.barriers));
        self.pending.push(Visit::Finish(index));
        let state = if retained {
            self.barriers += 1;
            State::Retained
        } else {
            State::Active(index)
        };
        self.visited.insert(subject.clone(), state);
    }

    pub(super) fn follow(&mut self, has_requirements: bool, callers: SubjectCallers) {
        if has_requirements {
            self.barriers += 1;
        }
        self.pending
            .extend(callers.subjects.into_iter().map(Visit::Enter));
    }

    fn finish(&mut self, index: usize) {
        // Recursion through an owner is forbidden only while that owner's
        // frame is on the DFS path, even if its component is still open.
        self.visited.rows[index].2 = State::Active(index);
        let &(root, start) = self.roots.last().expect("open caller component");
        if root != index {
            return;
        }
        self.roots.pop();
        let unrestricted = start == self.barriers;
        while let Some(member) = self.active.pop() {
            let (_, subject, state) = &mut self.visited.rows[member];
            *state = State::Complete { unrestricted };
            if unrestricted && (member != 0 || self.branches.parameters.get(subject).is_some()) {
                let key = self.branches.key(subject.clone(), self.check);
                let mut shard = self.branches.shard(&key);
                if shard.rows.len() == self.branches.shard_limit {
                    // Forgetting a completed proof only causes a fresh walk.
                    // Active components and barriers stay local to this DFS.
                    shard.clear();
                }
                shard.insert(key, ());
            }
            if member == root {
                break;
            }
        }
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
        let branches = UnrestrictedBranches::new(0);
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
    fn governed_descendants_and_owners_prevent_reuse() {
        for (retained, governed, children) in [(false, true, vec![]), (true, false, vec![3])] {
            let branches = UnrestrictedBranches::new(0);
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
        let branches = UnrestrictedBranches::new(0);
        let mut walk = CallerWalk::new(&branches, Check::Outside(true), subject(0));
        descend(&mut walk, true, false, &[0]);
        assert!(matches!(walk.next(), Err(machine) if machine == subject(0).machine));
    }
    #[test]
    fn cycle_waits_for_every_exit_before_reuse() {
        for governed in [false, true] {
            let branches = UnrestrictedBranches::new(0);
            let check = Check::Outside(false);
            let mut walk = CallerWalk::new(&branches, check, subject(0));
            descend(&mut walk, false, false, &[1]);
            // Visit the back edge through 2 before the last exit through 3.
            descend(&mut walk, false, false, &[3, 2]);
            descend(&mut walk, false, false, &[1]);
            descend(&mut walk, false, governed, &[]);
            assert!(reaches(&branches, check, 2));
            assert!(walk.next().unwrap().is_none());
            for position in [1, 2] {
                assert_eq!(reaches(&branches, check, position), governed);
            }
        }
    }

    // Fill the bounded table with unrelated completed branches, then have
    // many accesses share a new chain. Every walk must reach the chain's
    // governed sibling, even if all its unrestricted nodes are reusable.
    #[test]
    fn shared_chain_after_branch_pressure() {
        let check = Check::Outside(false);
        let mut samples = Vec::new();
        for _ in 0..5 {
            let branches = UnrestrictedBranches::new(0);
            let mut fill = CallerWalk::new(&branches, check, subject(0));
            descend(&mut fill, false, false, &(1..80_001).collect::<Vec<_>>());
            for _ in 1..80_001 {
                descend(&mut fill, false, false, &[]);
            }
            assert!(fill.next().unwrap().is_none());
            drop(fill);

            let start = std::time::Instant::now();
            let mut visits = 0;
            let mut governed = 0;
            for access in 0..128 {
                let mut walk = CallerWalk::new(&branches, check, subject(90_000 + access));
                descend(&mut walk, false, false, &[81_000, 80_001]);
                while let Some(current) = walk.next().unwrap() {
                    let position = current.position.1;
                    walk.enter(&current, false);
                    let mut callers = SubjectCallers::default();
                    if position == 81_000 {
                        governed += 1;
                    } else {
                        visits += 1;
                        if position < 80_512 {
                            callers.subjects.push(subject(position + 1));
                        }
                    }
                    walk.follow(position == 81_000, callers);
                }
            }
            samples.push(start.elapsed().as_secs_f64() * 1000.0);
            assert_eq!(std::hint::black_box(governed), 128);
            // The first walk must check every link. A collision during the
            // fill may evict a link, but cannot disable reuse permanently.
            assert!((512..=1024).contains(&std::hint::black_box(visits)));
        }
        samples.sort_by(f64::total_cmp);
        eprintln!(
            "shared chain ms min={:.3} avg={:.3} max={:.3}",
            samples[0],
            samples.iter().sum::<f64>() / samples.len() as f64,
            samples.last().unwrap()
        );
    }

    #[test]
    fn a_second_path_to_a_governed_component_stays_restricted() {
        let branches = UnrestrictedBranches::new(0);
        let check = Check::Outside(false);
        let mut walk = CallerWalk::new(&branches, check, subject(0));
        descend(&mut walk, false, false, &[1, 2]);
        descend(&mut walk, false, true, &[]);
        descend(&mut walk, false, false, &[2]);
        assert!(walk.next().unwrap().is_none());
        assert!(reaches(&branches, check, 1));
    }
}
