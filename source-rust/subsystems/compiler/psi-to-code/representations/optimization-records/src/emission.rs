//! Compare the final code of the allocation finalist against ordinary recovery.
//! Only replace a completed ordinary plan. A failed probe has no authority.
use std::{collections::BTreeMap, sync::Mutex};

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
    ambiguous: bool,
}
#[derive(Default)]
struct State {
    phase: Phase,
    pairs: BTreeMap<u64, Pair>,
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
        let mut s = self.0.lock().unwrap();
        if s.phase == Phase::Candidate {
            s.pairs.entry(id).or_default();
        }
    }
    pub fn measuring(&self, id: u64) -> bool {
        let s = self.0.lock().unwrap();
        s.phase != Phase::Publish && s.pairs.contains_key(&id)
    }
    pub fn record(&self, id: u64, cost: Cost) {
        let mut s = self.0.lock().unwrap();
        let phase = s.phase;
        let Some(p) = s.pairs.get_mut(&id) else {
            return;
        };
        let slot = match phase {
            Phase::Candidate => &mut p.candidate,
            Phase::Ordinary => &mut p.ordinary,
            Phase::Publish => return,
        };
        if slot.replace(cost).is_some_and(|old| old != cost) {
            p.ambiguous = true;
        }
    }
    pub fn baseline(&self) -> bool {
        let mut s = self.0.lock().unwrap();
        s.phase = Phase::Ordinary;
        s.pairs
            .values()
            .any(|p| p.candidate.is_some() && !p.ambiguous)
    }
    pub fn finish(&self) -> Vec<(u64, Cost, Cost)> {
        let mut s = self.0.lock().unwrap();
        s.phase = Phase::Publish;
        s.pairs
            .iter()
            .filter(|(_, p)| !p.ambiguous)
            .filter_map(|(&id, p)| Some((id, p.candidate?, p.ordinary?)))
            .collect()
    }
    pub fn prefer_ordinary(&self, id: u64) -> bool {
        let s = self.0.lock().unwrap();
        let Some(p) = s.pairs.get(&id) else {
            return false;
        };
        if p.ambiguous {
            return false;
        }
        match (s.phase, p.candidate, p.ordinary) {
            (Phase::Ordinary, Some(_), _) => true,
            (Phase::Publish, Some(c), Some(o)) => o.score() <= c.score(),
            _ => false,
        }
    }
}

#[test]
fn compare_only_complete_unambiguous_pairs() {
    let s = Comparison::default();
    assert_eq!(s.probe_name(), Some("candidate"));
    let a = Cost {
        instructions: 5,
        ..Cost::default()
    };
    let b = Cost {
        instructions: 6,
        ..a
    };
    for id in 1..=4 {
        s.finalist(id);
        s.record(id, b);
    }
    s.record(2, a);
    assert!(s.baseline());
    assert_eq!(s.probe_name(), Some("ordinary"));
    assert!(s.prefer_ordinary(1));
    assert!(!s.prefer_ordinary(2));
    s.record(1, a);
    s.record(4, b);
    assert_eq!(s.finish(), [(1, b, a), (4, b, b)]);
    assert_eq!(s.probe_name(), None);
    assert!(s.prefer_ordinary(1) && s.prefer_ordinary(4));
    assert!(!s.prefer_ordinary(3));
}
