// Support module comparing final emitted cost of an allocation finalist against ordinary recovery.

use std::sync::Mutex;

#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct Cost {
    pub instructions: u64,
    pub loads: u64,
    pub stores: u64,
    pub critical: u64,
}
impl Cost {
    // Static throughput proxy, in quarter instruction units. Stores occupy
    // both address and data resources. A dependent chain limits overlap.
    pub fn score(self) -> u128 {
        4 * self.instructions as u128
            + 2 * self.loads as u128
            + 4 * self.stores as u128
            + self.critical as u128
    }
}
#[derive(Default, Clone, Copy, PartialEq)]
enum Phase {
    #[default]
    Candidate,
    Ordinary,
    Publish,
}
#[derive(Default)]
struct Pair {
    candidate: Option<Cost>,
    ordinary: Option<Cost>,
    ambiguous: bool, // Set if one machine id records two distinct costs in the same phase; disqualifies the pair.
}
#[derive(Default)]
struct State {
    phase: Phase,
    // Sorted by ascending machine id; preserves deterministic iteration without
    // per-node BTreeMap heap allocations.
    pairs: Vec<(u64, Pair)>,
}

impl State {
    fn index_of(&self, id: u64) -> Result<usize, usize> {
        self.pairs.binary_search_by_key(&id, |&(key, _)| key)
    }

    fn ensure_pair(&mut self, id: u64) {
        if self.pairs.last().is_none_or(|&(last, _)| last < id) {
            self.pairs.push((id, Pair::default()));
            return;
        }
        if let Err(insert_at) = self.index_of(id) {
            self.pairs.insert(insert_at, (id, Pair::default()));
        }
    }

    fn get(&self, id: u64) -> Option<&Pair> {
        self.index_of(id).ok().map(|index| &self.pairs[index].1)
    }

    fn get_mut(&mut self, id: u64) -> Option<&mut Pair> {
        self.index_of(id).ok().map(|index| &mut self.pairs[index].1)
    }
}

#[derive(Default)]
pub struct Comparison(Mutex<State>);
impl Comparison {
    /// Identify private trial measurements without exposing the decision state.
    pub fn probe_name(&self) -> Option<&'static str> {
        match self.0.lock().unwrap().phase {
            Phase::Candidate => Some("candidate"),
            Phase::Ordinary => Some("ordinary"),
            Phase::Publish => None,
        }
    }

    pub fn finalist(&self, id: u64) {
        let mut state = self.0.lock().unwrap();
        if state.phase == Phase::Candidate {
            state.ensure_pair(id);
        }
    }
    pub fn measuring(&self, id: u64) -> bool {
        let state = self.0.lock().unwrap();
        state.phase != Phase::Publish && state.index_of(id).is_ok()
    }
    pub fn record(&self, id: u64, cost: Cost) {
        let mut state = self.0.lock().unwrap();
        let phase = state.phase;
        let Some(pair) = state.get_mut(id) else {
            return;
        };
        let slot = match phase {
            Phase::Candidate => &mut pair.candidate,
            Phase::Ordinary => &mut pair.ordinary,
            Phase::Publish => return,
        };
        if slot.replace(cost).is_some_and(|old| old != cost) {
            pair.ambiguous = true;
        }
    }
    pub fn baseline(&self) -> bool {
        let mut state = self.0.lock().unwrap();
        state.phase = Phase::Ordinary;
        state
            .pairs
            .iter()
            .any(|(_, pair)| pair.candidate.is_some() && !pair.ambiguous)
    }
    pub fn finish(&self) -> Vec<(u64, Cost, Cost)> {
        let mut state = self.0.lock().unwrap();
        state.phase = Phase::Publish;
        state
            .pairs
            .iter()
            .filter(|(_, pair)| !pair.ambiguous)
            .filter_map(|&(id, ref pair)| Some((id, pair.candidate?, pair.ordinary?)))
            .collect()
    }
    pub fn prefer_ordinary(&self, id: u64) -> bool {
        let state = self.0.lock().unwrap();
        let Some(pair) = state.get(id) else {
            return false;
        };
        if pair.ambiguous {
            return false;
        }
        match (state.phase, pair.candidate, pair.ordinary) {
            (Phase::Ordinary, Some(_), _) => true,
            // Ties stay with ordinary recovery; a finalist must strictly beat the baseline to replace it.
            (Phase::Publish, Some(candidate), Some(ordinary)) => {
                ordinary.score() <= candidate.score()
            }
            _ => false,
        }
    }
}

#[test]
fn compare_only_complete_unambiguous_pairs() {
    let comparison = Comparison::default();
    assert_eq!(comparison.probe_name(), Some("candidate"));
    let first_cost = Cost {
        instructions: 5,
        ..Cost::default()
    };
    let second_cost = Cost {
        instructions: 6,
        ..first_cost
    };
    for id in 1..=4 {
        comparison.finalist(id);
        comparison.record(id, second_cost);
    }
    comparison.record(2, first_cost);
    assert!(comparison.baseline());
    assert_eq!(comparison.probe_name(), Some("ordinary"));
    assert!(comparison.prefer_ordinary(1));
    assert!(!comparison.prefer_ordinary(2));
    comparison.record(1, first_cost);
    comparison.record(4, second_cost);
    assert_eq!(
        comparison.finish(),
        [(1, second_cost, first_cost), (4, second_cost, second_cost)]
    );
    assert_eq!(comparison.probe_name(), None);
    assert!(comparison.prefer_ordinary(1) && comparison.prefer_ordinary(4));
    assert!(!comparison.prefer_ordinary(3));
}

#[test]
fn out_of_order_finalists_preserve_sorted_finish_and_dedup() {
    let comparison = Comparison::default();
    let fast = Cost {
        instructions: 3,
        ..Cost::default()
    };
    let slow = Cost {
        instructions: 9,
        ..Cost::default()
    };
    for id in [30u64, 10, 20, 10, 20] {
        comparison.finalist(id);
    }
    assert!(comparison.measuring(10) && comparison.measuring(20) && comparison.measuring(30));
    assert!(!comparison.measuring(15));
    comparison.record(30, slow);
    comparison.record(10, fast);
    comparison.record(20, slow);
    assert!(comparison.baseline());
    comparison.record(20, fast);
    comparison.record(30, fast);
    comparison.record(10, slow);
    assert_eq!(
        comparison.finish(),
        [(10, fast, slow), (20, slow, fast), (30, slow, fast)]
    );
    assert!(!comparison.prefer_ordinary(10));
    assert!(comparison.prefer_ordinary(20) && comparison.prefer_ordinary(30));
}
