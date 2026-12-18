// Aggregates unique-key and per-visit byte-cost totals and skip/error reasons for
// pure-region extraction replay, enforcing the 99% solved / 99.7% optimal / 0.1% excess gates.

type Cost = Result<u64, &'static str>;

#[derive(Default)]
pub(super) struct Report {
    unique: Totals, // One score per distinct DAG key, charged at its worst visit excess.
    visits: Totals, // Every compiler observation scored individually (not dynamic executions).
    reasons: Vec<Reason>, // Deduplicated skip and fatal-error tallies across unique keys and visits.
}

struct Reason {
    name: &'static str, // Reason tag (e.g. `"budget"`, `"unknown_bytes"`, `"below_minimum"`).
    graphs: usize,      // Number of distinct graph keys that recorded this reason at least once.
    visits: usize,      // Total visit count that recorded this reason.
    last_graph: usize,  // `unique.captured` ordinal of the last graph that bumped `graphs`.
}

impl Reason {
    fn skipped(&self) -> bool {
        matches!(
            self.name,
            "unknown_bytes" | "graph_limit" | "budget" | "ineligible_plan" | "placement_unproved"
        )
    }
}

#[derive(Default)]
struct Totals {
    captured: usize, // Captured keys or visits fed into the report (excludes `uncaptured`).
    solved: usize,   // Subset with both a certified minimum and a valid proposed cost >= minimum.
    optimal: usize,  // Subset of `solved` where `proposed == minimum`.
    minimum: u128,   // Sum of certified minimum bytes across `solved`.
    excess: u128,    // Sum of `proposed - minimum` bytes across `solved`.
}

impl Totals {
    fn score(&mut self, minimum: u64, proposed: u64) {
        self.solved += 1;
        self.optimal += usize::from(proposed == minimum);
        self.minimum += u128::from(minimum);
        self.excess += u128::from(proposed - minimum);
    }

    fn passes(&self, uncaptured: usize) -> bool {
        let total = self.captured as u128 + uncaptured as u128;
        self.solved > 0
            && self.solved as u128 * 100 >= total * 99
            && self.optimal as u128 * 1000 >= self.solved as u128 * 997
            && self.excess <= self.minimum / 1000
    }

    fn print(&self, arch: &str, weight: &str, uncaptured: usize) {
        let total = self.captured as u128 + uncaptured as u128;
        eprintln!(
            "DAG {arch} {weight} captured={} uncaptured={uncaptured} solved={}/{total} optimal={}/{} minimum_bytes={} excess_bytes={}",
            self.captured, self.solved, self.optimal, self.solved, self.minimum, self.excess
        );
    }
}

impl Report {
    fn note(&mut self, name: &'static str) {
        let graph = self.unique.captured;
        if let Some(reason) = self.reasons.iter_mut().find(|reason| reason.name == name) {
            reason.graphs += usize::from(reason.last_graph != graph);
            reason.visits += 1;
            reason.last_graph = graph;
        } else {
            self.reasons.push(Reason {
                name,
                graphs: 1,
                visits: 1,
                last_graph: graph,
            });
        }
    }

    pub(super) fn graph(&mut self, minimum: Cost, costs: &[Cost]) {
        self.observations(costs.iter().map(|&cost| (minimum, cost)));
    }

    // The same graph can recur under different register lifetimes.
    // Score each visit separately, then charge the largest excess once.
    // Ties use the smaller denominator. One skip invalidates the key.
    pub(super) fn observations(&mut self, visits: impl ExactSizeIterator<Item = (Cost, Cost)>) {
        assert!(visits.len() > 0, "captured graph has no visits");
        self.unique.captured += 1;
        self.visits.captured += visits.len();
        let mut worst = (0, std::cmp::Reverse(u64::MAX));
        let mut complete = true;
        for (minimum, cost) in visits {
            match (minimum, cost) {
                (Ok(limit), Ok(bytes)) if bytes >= limit => {
                    self.visits.score(limit, bytes);
                    worst = worst.max((bytes - limit, std::cmp::Reverse(limit)));
                    continue;
                }
                (Ok(_), Ok(_)) => self.note("below_minimum"),
                // An oracle skip must never hide a bad production plan.
                (Err(first), Err(second)) if first != second => {
                    self.note(first);
                    self.note(second);
                }
                (Err(reason), _) | (_, Err(reason)) => self.note(reason),
            }
            complete = false;
        }
        if complete {
            let (excess, std::cmp::Reverse(limit)) = worst;
            self.unique.score(limit, limit + excess);
        }
    }

    // A bounded qualification has its own denominator. The large-corpus
    // gate below remains independent and still requires a million keys.
    pub(super) fn require_minima(&self, scope: &str, uncaptured: usize) {
        assert_eq!(uncaptured, 0, "{scope} missing graphs");
        for totals in [&self.unique, &self.visits] {
            assert_ne!(totals.captured, 0, "{scope} empty inventory");
            assert_eq!(totals.solved, totals.captured, "{scope} unproved minimum");
            assert_eq!(totals.optimal, totals.solved, "{scope} suboptimal choice");
            assert_eq!(totals.excess, 0, "{scope} excess bytes");
        }
    }

    pub(super) fn finish(&self, arch: &str, uncaptured: usize, enforce: bool) {
        // Without structural keys, assume each missed region was distinct.
        self.unique.print(arch, "unique_worst", uncaptured);
        self.visits.print(arch, "visits", uncaptured);
        for reason in &self.reasons {
            let status = if reason.skipped() { "skip" } else { "error" };
            eprintln!(
                "DAG {arch} {status}={} unique={} visits={}",
                reason.name, reason.graphs, reason.visits
            );
        }
        assert!(
            self.reasons.iter().all(Reason::skipped),
            "{arch} invalid extraction comparison"
        );
        if enforce {
            assert!(self.unique.captured >= 1_000_000, "{arch} too few graphs");
            assert!(self.unique.passes(uncaptured), "{arch} unique gate failed");
            assert!(self.visits.passes(uncaptured), "{arch} visit gate failed");
        }
    }
}

#[test]
fn repeated_graph_scores_the_worst_visit_once() {
    let mut report = Report::default();
    report.graph(Ok(5), &[Ok(5), Ok(8), Ok(6)]);
    report.graph(Ok(2), &[Ok(2)]);
    assert_eq!((report.unique.solved, report.unique.optimal), (2, 1));
    assert_eq!((report.unique.minimum, report.unique.excess), (7, 3));
    assert_eq!((report.visits.solved, report.visits.optimal), (4, 2));
    assert_eq!((report.visits.minimum, report.visits.excess), (17, 4));
}

#[test]
fn skips_preserve_scorable_visits_and_count_distinct_graphs() {
    let mut report = Report::default();
    let unknown = Err("unknown_bytes");
    report.graph(Ok(1), &[Ok(1), unknown, unknown]);
    report.graph(unknown, &[unknown, Err("ineligible_plan")]);
    report.graph(Err("budget"), &[Ok(1)]);
    report.graph(Err("graph_limit"), &[Ok(1)]);
    report.finish("test", 1, false);
    assert_eq!((report.unique.captured, report.unique.solved), (4, 0));
    assert_eq!((report.visits.captured, report.visits.solved), (7, 1));
    let reason = &report.reasons[0];
    assert_eq!((reason.graphs, reason.visits), (2, 4));
}

#[test]
fn invalid_comparisons_fail_even_in_measurement_mode() {
    for (minimum, cost) in [
        (Ok(3), Ok(2)),
        (Err("budget"), Err("invalid_plan")),
        (Err("internal_error"), Err("unknown_bytes")),
    ] {
        let mut report = Report::default();
        report.graph(minimum, &[cost]);
        assert!(std::panic::catch_unwind(|| report.finish("test", 0, false)).is_err());
    }
}

#[test]
fn exact_gate_boundaries_include_uncaptured_regions() {
    let mut totals = Totals {
        captured: 1_000_000,
        solved: 990_000,
        optimal: 987_030,
        minimum: 3_000_000,
        excess: 3_000,
    };
    assert!(totals.passes(0));
    assert!(!totals.passes(1));
    totals.optimal -= 1;
    assert!(!totals.passes(0));
    totals.optimal += 1;
    totals.minimum -= 1;
    assert!(!totals.passes(0));
}

#[test]
fn bounded_minima_refuse_missing_and_suboptimal_observations() {
    let fails = |report: &Report, missing| {
        std::panic::catch_unwind(|| report.require_minima("region", missing)).is_err()
    };
    let mut report = Report::default();
    assert!(fails(&report, 0));
    for totals in [&mut report.unique, &mut report.visits] {
        totals.captured = 1;
        totals.score(4, 4);
    }
    report.require_minima("region", 0);
    assert!(fails(&report, 1));
    report.visits.captured += 1;
    assert!(fails(&report, 0));
    report.visits.score(4, 5);
    assert!(fails(&report, 0));
}

#[test]
fn enforcement_requires_distinct_graphs_and_both_weightings() {
    let solved = |count| Totals {
        captured: count,
        solved: count,
        optimal: count,
        ..Totals::default()
    };
    let mut report = Report {
        unique: solved(999_999),
        visits: solved(2_000_000),
        ..Report::default()
    };
    let fails =
        |report: &Report| std::panic::catch_unwind(|| report.finish("test", 0, true)).is_err();
    assert!(fails(&report));
    report.graph(Err("budget"), &[Ok(1)]);
    report.finish("test", 0, true);
    report.unique.captured += 11_000;
    report.visits.captured += 11_000;
    assert!(fails(&report));
    report.unique = solved(1_000_000);
    report.visits.captured += 11_000;
    assert!(fails(&report));
}

#[test]
fn an_expensive_temporary_cannot_hide_a_miss_on_a_cheaper_visit() {
    let mut report = Report::default();
    report.observations([(Ok(9), Ok(9)), (Ok(6), Ok(8))].into_iter());
    assert_eq!((report.unique.solved, report.unique.optimal), (1, 0));
    assert_eq!((report.unique.minimum, report.unique.excess), (6, 2));
    assert_eq!((report.visits.minimum, report.visits.excess), (15, 2));
}
