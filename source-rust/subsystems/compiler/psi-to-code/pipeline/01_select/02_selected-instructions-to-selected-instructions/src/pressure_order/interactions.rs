// Test-only support module for `pressure_order`: offline pairwise interaction
// screener that evaluates baseline, single-rule, and pair-rule bitmasks under a
// fixed evaluation budget without altering production compilation.
use super::*;
use target::NativeTarget;

const MAX_RULES: usize = 8;
const MAX_CELLS: usize = 1 + MAX_RULES + MAX_RULES * (MAX_RULES - 1) / 2;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Interaction {
    pair: usize,            // Two-bit mask naming the pair of transformations under test.
    extra_savings: i128, // Super-additive bonus: `(single[l] + single[r]) - baseline - together`.
    improves_on_both: bool, // Strictly cheaper than both the baseline and either single rule alone.
    requires_both: bool, // True when neither single rule beats baseline, yet the pair does.
}

#[derive(Debug, PartialEq, Eq)]
struct Discovery {
    winner: usize,                 // Bitmask with lowest `(cost, rule_count, mask)`.
    comparisons: Vec<Interaction>, // One entry per unordered pair `(left, right)` with `left < right`.
}

// Check capacity up front. Missing evidence or an incomplete budget means
// retain the original. Never let a cheap early case consume a later pair's slot.
// A complete study with eight rules needs at most 37 independent evaluations.
fn screen(
    rules: usize,
    budget: usize,
    mut evaluate: impl FnMut(usize) -> Option<u64>,
) -> Option<Discovery> {
    if !(2..=MAX_RULES).contains(&rules)
        || 1 + rules + rules * (rules - 1) / 2 > budget.min(MAX_CELLS)
    {
        return None;
    }
    let baseline = evaluate(0)?;
    let mut best = (baseline, 0_usize, 0_usize);
    let mut single = [0; MAX_RULES];
    let mut comparisons = Vec::with_capacity(rules * (rules - 1) / 2);
    for (index, cost) in single.iter_mut().enumerate().take(rules) {
        let mask = 1 << index;
        *cost = evaluate(mask)?;
        best = best.min((*cost, 1, mask));
    }
    for right in 1..rules {
        for left in 0..right {
            let pair = (1 << left) | (1 << right);
            let together = evaluate(pair)?;
            best = best.min((together, 2, pair));
            let cheaper_single = single[left].min(single[right]);
            let improves_on_both = together < baseline.min(cheaper_single);
            comparisons.push(Interaction {
                pair,
                extra_savings: i128::from(single[left]) + i128::from(single[right])
                    - i128::from(baseline)
                    - i128::from(together),
                improves_on_both,
                requires_both: improves_on_both && cheaper_single >= baseline,
            });
        }
    }
    Some(Discovery {
        winner: best.2,
        comparisons,
    })
}

#[test]
fn find_an_enabling_pair_on_the_same_selected_input() {
    let input = tests::example(NativeTarget::windows_x64(), [0, 3, 1, 2]);
    let mut peaks = [0; 4];
    let result = screen(2, 4, |mask| {
        // Each trial receives a fresh input and applies both actions as a
        // single candidate. There is no profitability cut between actions.
        let mut functions = [input.clone()];
        if mask != 0 {
            let mode = Mode {
                schedule: mask & 1 != 0,
                reassociate: mask & 2 != 0,
            };
            let budget = OptimizationWorkBudget::new(4096, 1, 4096, 1, 1).unwrap();
            apply(&mut functions, mode, budget);
        }
        let peak = cost(&functions[0]).peak as u64;
        peaks[mask] = peak;
        Some(peak)
    })
    .unwrap();
    assert_eq!(peaks, [4, 4, 4, 2]);
    assert_eq!(result.winner, 3);
    assert!(result.comparisons[0].requires_both);
    assert_eq!(result.comparisons[0].extra_savings, 2);
    assert_eq!(cost(&input).peak, 4);
}

#[test]
fn interaction_sign_does_not_decide_profitability() {
    // Fewer rules win ties. A positive interaction can still be worse
    // than the retained input. A negative one can still earn its cost.
    for (costs, winner, bonus) in [
        ([12, 12, 12, 8], 3, 4),
        ([17, 15, 16, 15], 1, -1),
        ([12, 9, 8, 7], 3, -2),
        ([12, 17, 19, 14], 0, 10),
        ([224, 28, 32, 224], 1, -388),
        ([u64::MAX, u64::MAX, u64::MAX, 0], 3, i128::from(u64::MAX)),
    ] {
        let result = screen(2, 4, |mask| Some(costs[mask])).unwrap();
        assert_eq!(result.winner, winner);
        assert_eq!(result.comparisons[0].extra_savings, bonus);
    }
}

#[test]
fn retain_input_on_missing_evidence_or_budget_exhaustion() {
    for (rules, budget) in [(0, 0), (1, 4), (9, 100), (8, 36), (3, 6)] {
        assert_eq!(screen(rules, budget, |_| panic!("no budget")), None);
    }
    assert_eq!(
        screen(2, 4, |mask| [Some(7), Some(1), Some(3), None][mask]),
        None
    );
    let mut visits = [false; 256];
    let result = screen(8, 37, |mask| {
        assert!(!visits[mask]);
        visits[mask] = true;
        assert!(mask.count_ones() <= 2);
        Some(if mask == 192 { 0 } else { 1 })
    })
    .unwrap();
    assert_eq!(result.winner, 192);
    assert_eq!(result.comparisons.len(), 28);
    assert_eq!(visits.iter().filter(|visited| **visited).count(), 37);
}

// Each record supplies a case label, the independently chosen minimum mask,
// then four or eight costs in mask order. The third action can expose a
// different context. Its triple is a holdout, never a pair-search candidate.
#[test]
fn replay_interaction_costs() {
    fn verify(line: &str) {
        let mut fields = line.split_ascii_whitespace();
        let label = fields.next().unwrap();
        let expected: usize = fields.next().unwrap().parse().unwrap();
        let costs = fields
            .map(|field| field.parse::<u64>().unwrap())
            .collect::<Vec<_>>();
        let rules = match costs.len() {
            4 => 2,
            8 => 3,
            _ => panic!("invalid cost matrix for {label}"),
        };
        let result = screen(rules, 7, |mask| costs.get(mask).copied()).unwrap();
        assert_eq!(result.winner, expected, "{label}");
        for comparison in result.comparisons {
            let first = comparison.pair & comparison.pair.wrapping_neg();
            let second = comparison.pair ^ first;
            let [original, left, right, joint] =
                [0, first, second, comparison.pair].map(|mask| i128::from(costs[mask]));
            assert_eq!(
                comparison.extra_savings,
                (right - joint) - (original - left),
                "{label}"
            );
            assert_eq!(
                comparison.requires_both,
                left >= original && right >= original && joint < original,
                "{label}"
            );
        }
    }
    // Measured spill bytes, with bits for ready scheduling, regrouping
    // and allocation recovery. Starting from the older recovery policy.
    verify("pressure 3 7376 5840 7376 0 3328 2336 3328 0");
    verify("all-three-required 0 7 7 7 7 7 7 7 1");
    if let Some(path) = std::env::var_os("OMEGA_INTERACTION_REPLAY") {
        let input = std::fs::read_to_string(path).unwrap();
        assert!(!input.is_empty());
        for line in input.lines() {
            verify(line);
        }
        eprintln!("interaction cases replayed: {}", input.lines().count());
    }
}
