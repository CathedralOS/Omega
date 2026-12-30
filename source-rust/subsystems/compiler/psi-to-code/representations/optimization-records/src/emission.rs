// Static throughput cost record used to compare per-function spill-recovery candidates
// against ordinary recovery before emitting post-allocation machine rows.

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

#[test]
fn cost_score_weights_stores_loads_instructions_and_critical_path() {
    let ordinary = Cost {
        instructions: 10,
        loads: 2,
        stores: 2,
        critical: 12,
    };
    let cheaper_candidate = Cost {
        instructions: 10,
        loads: 1,
        stores: 1,
        critical: 12,
    };
    let heavier_store = Cost {
        instructions: 10,
        loads: 1,
        stores: 3,
        critical: 12,
    };
    assert_eq!(ordinary.score(), 40 + 4 + 8 + 12);
    assert!(cheaper_candidate.score() < ordinary.score());
    assert!(ordinary.score() < heavier_store.score());
}
