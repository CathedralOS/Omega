// Offline trace replay harness for the pure-region byte extractor. We parse serialized
// `DAGBYTES*` capture records, verify each region's instruction correspondence and
// algebraic identities, and compare the compiler's proposed and retained byte costs
// against the exact DAG oracle (`byte_oracle`) and placement solver (`byte_placement`).
// We sort captured `Visit` keys before materializing graphs so we solve and allocate
// scratch tables for one unique DAG shape at a time, while still scoring every visit's
// distinct fallback cost and register-lifetime cutoffs.
//
// Scope boundary: this module is test-only audit infrastructure. The production compiler
// never searches, aggregates, or replays these graphs; the raw trace records act as
// standalone witnesses that can be re-checked independently of extraction and scheduling.
//
// Provenance: default trace fixtures live under `tests/fixtures/byte_oracle/positive/`
// (`dot_product/`, `prism/`, `placement_tradeoffs/`), and callers can point
// `OMEGA_DAG_TRACES` at external captures or run `generated_scalar_matrix` with
// `feature = "dag-bytes"`.
use super::byte_oracle::{Choice, Graph, solve, verify};
use super::byte_placement::{CopyBytes, vector_result};
use super::byte_report::Report;
use std::io::{BufRead, BufReader};

pub(super) mod correspondence;
mod identity;
mod width;

fn bytes(field: &str) -> Option<u32> {
    (field != "?").then(|| field.parse().expect("bad byte count"))
}

pub(super) fn graph(key: &str) -> Graph {
    if key == "empty" {
        return Graph {
            roots: Vec::new(),
            classes: Vec::new(),
        };
    }
    let (outputs, table) = key.split_once(' ').expect("missing choices");
    let roots = outputs
        .split(',')
        .map(|field| field.parse().unwrap())
        .collect();
    let classes = table
        .split('|')
        .map(|class| {
            class
                .split(';')
                .map(|entry| {
                    let (name, edges) = entry.split_once('@').expect("missing byte field");
                    let (opcode, latency) = name.rsplit_once('~').expect("missing latency");
                    assert!(!opcode.is_empty() && latency.parse::<u32>().is_ok());
                    let mut fields = edges.split(',');
                    let cost = bytes(fields.next().unwrap());
                    assert_eq!(
                        matches!(
                            opcode,
                            "input" | "vector" | "vector256" | "vector512" | "float32" | "float64"
                        ),
                        cost == Some(0)
                    );
                    let children: Vec<usize> = fields.map(|child| child.parse().unwrap()).collect();
                    assert!(children.len() <= 3 && (cost != Some(0) || children.is_empty()));
                    Choice {
                        name: name.into(),
                        bytes: cost,
                        children,
                    }
                })
                .collect()
        })
        .collect();
    Graph { roots, classes }
}

#[test]
fn lexer_placements_need_live_copies_and_one_unavoidable_save() {
    for (key, cutoffs, minimum, saves) in [
        ("0,1 input~0@0|Add(_,_)~1@4,0,2|input~0@0", ",0,1", 7, 0),
        (
            "0,1,2,1,3,4 input~0@0|input~0@0|input~0@0|Sub(_,_)~1@6,2,1|input~0@0",
            ",0,1,2,1",
            24,
            1,
        ),
        (
            "0,1,2,2,3 input~0@0|input~0@0|Or(_,_)~1@6,0,4|Const(2)~1@5|ShlImm(_,8)~1@7,1",
            ",0,1",
            27,
            0,
        ),
    ] {
        let mut region = graph(key);
        let prices = charge_outputs(&mut region, 3, "x86_64");
        let answer = solve(&region, 100).unwrap();
        let (placed, placement) =
            super::byte_placement::minimum(&region, &answer, cutoffs, prices, 100, 100_000)
                .unwrap()
                .unwrap();
        assert_eq!(placed.bytes, minimum);
        assert_eq!(placement.saved.len(), saves);
        assert!(!placement.order.is_empty());
        // The original fallback is an exclusive ceiling, even when it
        // costs exactly as much as the best legal graph placement.
        assert!(
            super::byte_placement::minimum(&region, &answer, cutoffs, prices, minimum, 100_000,)
                .unwrap()
                .is_none()
        );
    }
}

#[test]
fn overlapping_destinations_price_the_complete_plan() {
    use super::byte_placement::minimum;
    // The first two graphs come from full compiler captures. A repeated
    // output consumes a position, but cannot hold a second input.
    for (key, cutoffs, bytes, saves) in [
        ("0,0,1 input~0@0|input~0@0", ",1,0", 12, 1),
        ("0,0,1 input~0@0|Zext(_,16)~1@3,2|input~0@0", ",1,0", 12, 1),
        (
            "0,1,2,3 input~0@0|input~0@0|input~0@0|input~0@0",
            ",0,1,2,2",
            15,
            1,
        ),
        (
            "0,1,2,3 input~0@0|input~0@0|input~0@0|input~0@0",
            ",0,1,2,3",
            12,
            0,
        ),
        // Equally cheap raw inputs can have different cutoffs.
        ("0,1 input~0@0|input~0@0;input~0@0", ",0,0,2", 6, 0),
        // A literal premium can beat a save or cost more than one.
        ("0,1 input~0@0|input~0@0;Const(7)~1@5", ",0,0", 8, 0),
        ("0,1 input~0@0|input~0@0;Const(7)~1@10", ",0,0", 9, 1),
        // Three consumers can share one preservation of an unrooted input.
        (
            "0,1,2 Zext(_,8)~1@4,3|Zext(_,16)~1@3,3|Zext(_,32)~1@2,3|input~0@0",
            ",0",
            12,
            1,
        ),
    ] {
        let mut region = graph(key);
        let prices = charge_outputs(&mut region, 3, "x86_64");
        let relaxed = solve(&region, 100).unwrap();
        let (solution, proof) = minimum(&region, &relaxed, cutoffs, prices, 100, 1_000)
            .unwrap()
            .unwrap();
        assert_eq!((solution.bytes, proof.saved.len()), (bytes, saves), "{key}");
        assert!(
            minimum(&region, &relaxed, cutoffs, prices, bytes, 1_000)
                .unwrap()
                .is_none(),
            "{key}"
        );
    }
}

#[cfg(feature = "dag-bytes")]
#[test]
fn scalar_and_vector_homes_only_interfere_with_their_own_bank() {
    use super::byte_placement::minimum;
    for (arch, scalar) in [("x86_64", 3u32), ("arm64", 4)] {
        let vector = vector_copy_bytes(arch).unwrap();
        assert_eq!(vector, 4);
        assert_eq!(encoded_vector_copy_bytes(arch), Some(vector));
        for (key, cutoffs, scalar_copies, vector_copies, saves) in [
            ("0,1 input~0@0|vector~0@0", ",0,0", 1, 1, 0),
            ("0,1 vector~0@0|vector~0@0", ",0,0", 0, 3, 1),
            (
                "0,1,2,3 vector~0@0|input~0@0|vector~0@0|input~0@0",
                ",0,0,0,0",
                3,
                3,
                2,
            ),
        ] {
            let mut region = graph(key);
            let prices = charge_outputs(&mut region, scalar, arch);
            let relaxed = solve(&region, 100).unwrap();
            let expected = u64::from(scalar * scalar_copies + vector * vector_copies);
            let (answer, placement) = minimum(&region, &relaxed, cutoffs, prices, 100, 1000)
                .unwrap()
                .unwrap();
            assert_eq!(answer.bytes, expected, "{arch} {key}");
            assert_eq!(placement.saved.len(), saves, "{arch} {key}");
            assert_eq!(
                minimum(&region, &relaxed, cutoffs, prices, expected, 1000),
                Ok(None)
            );
        }
    }
}

#[cfg(feature = "dag-bytes")]
#[test]
fn windows_compiler_scalar_cycle_with_an_independent_zero_vector() {
    use super::byte_placement::minimum;
    // Two visits in the compiler. The first and eighth inputs both expire
    // at the first output. One save is unavoidable, and one suffices.
    let mut region = graph(concat!(
        "0,1,2,3,4,5,6,7,8,9,10,11 ",
        "input~0@0|input~0@0|input~0@0|input~0@0|input~0@0|input~0@0|",
        "input~0@0|input~0@0|input~0@0|input~0@0|input~0@0|VecZero~1@4"
    ));
    let prices = charge_outputs(&mut region, 3, "x86_64");
    let relaxed = solve(&region, 1000).unwrap();
    assert_eq!(relaxed.bytes, 37);
    let cutoffs = ",0,1,2,3,4,5,6,0,8,9,10";
    let (answer, proof) = minimum(&region, &relaxed, cutoffs, prices, 41, 1000)
        .unwrap()
        .unwrap();
    assert_eq!(proof.saved.len(), 1);
    assert_eq!(answer.bytes, 40);
    assert_eq!(
        minimum(&region, &relaxed, cutoffs, prices, 40, 1000),
        Ok(None)
    );
}

#[test]
fn simd_widths_share_the_placement_bank() {
    for key in [
        "0,1 vector~0@0|vector256~0@0",
        "0,1 vector~0@0|vector512~0@0",
        "0,1 vector~0@0|float64~0@0",
    ] {
        let mut region = graph(key);
        let prices = charge_outputs(&mut region, 3, "x86_64");
        let relaxed = solve(&region, 100).unwrap();
        let (answer, placement) =
            super::byte_placement::minimum(&region, &relaxed, ",0,0", prices, 100, 1000)
                .unwrap()
                .unwrap();
        assert_eq!(answer.bytes, 12);
        assert_eq!(placement.saved.len(), 1);
    }
}

#[test]
fn inconsistent_bank_or_missing_scratch_price_cannot_certify_a_placement() {
    use super::byte_placement::minimum;
    let prices = CopyBytes {
        scalar: 3,
        vector: None,
    };
    for key in [
        "0,1 vector~0@0|vector~0@0",
        "0 input~0@0;vector~0@0",
        "0 vector~0@0;vector256~0@0",
    ] {
        let region = graph(key);
        let relaxed = solve(&region, 100).unwrap();
        assert_eq!(
            minimum(&region, &relaxed, ",0,0", prices, 100, 1000),
            Err("placement_unproved")
        );
    }
}

#[test]
fn missing_lifetimes_and_exhausted_search_do_not_certify_the_original() {
    use super::byte_placement::minimum;
    let mut region = graph("0,1 input~0@0|input~0@0;Const(7)~1@5");
    let prices = charge_outputs(&mut region, 3, "x86_64");
    let relaxed = solve(&region, 100).unwrap();
    for cutoffs in ["", ",0", ",0,3", ",0,0,0"] {
        assert_eq!(
            minimum(&region, &relaxed, cutoffs, prices, 10, 100),
            Err("placement_unproved")
        );
    }
    // Two trials suffice for an incumbent costing nine. A cheaper
    // alternative is still pending, so exhaustion must discard that answer.
    assert_eq!(
        minimum(&region, &relaxed, ",0,0", prices, 10, 2),
        Err("placement_unproved")
    );
}

#[test]
fn every_three_input_assignment_matches_explicit_write_permutations() {
    let permutations = [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ];
    // All bank assignments, including the original all-scalar Arm case.
    for banks in 0..8u8 {
        let vector = [1, 2, 4].map(|bit| banks & bit != 0);
        let sources = vector.map(|packed| if packed { "vector~0@0" } else { "input~0@0" });
        for scalar in [3u32, 4] {
            let mut region = graph(&format!("0,1,2 {}", sources.join("|")));
            let prices = CopyBytes {
                scalar,
                vector: Some(4),
            };
            let costs = vector.map(|packed| if packed { 4 } else { scalar });
            price_destinations(&mut region, prices);
            let relaxed = solve(&region, 100).unwrap();
            for code in 0..64usize {
                let limits = [code % 4, code / 4 % 4, code / 16];
                let cutoffs = format!(",{},{},{}", limits[0], limits[1], limits[2]);
                // In any given order an input needs a save precisely when a
                // preceding write could have overwritten it.
                let extra = permutations
                    .iter()
                    .map(|order| {
                        order
                            .iter()
                            .enumerate()
                            .filter(|&(position, &reader)| {
                                order[..position].iter().any(|&writer| {
                                    vector[writer] == vector[reader] && writer >= limits[reader]
                                })
                            })
                            .map(|(_, &reader)| costs[reader])
                            .sum::<u32>()
                    })
                    .min()
                    .unwrap();
                let (solution, _) =
                    super::byte_placement::minimum(&region, &relaxed, &cutoffs, prices, 100, 100)
                        .unwrap()
                        .unwrap();
                assert_eq!(
                    solution.bytes,
                    u64::from(costs.iter().sum::<u32>() + extra),
                    "{banks} {scalar} {cutoffs}"
                );
            }
        }
    }
}

#[test]
fn a_consumer_can_read_an_input_before_the_equivalent_literal_output() {
    for (arch, copy, literal, select) in [("x86_64", 3, 5, 7), ("arm64", 4, 4, 4)] {
        let key = format!("0,1 Const(1)~1@{literal};input~0@0|Select~2@{select},0,2|input~0@0");
        let mut region = graph(&key);
        let prices = charge_outputs(&mut region, copy, arch);
        let relaxed = solve(&region, 100).unwrap();
        let (solution, placement) =
            super::byte_placement::minimum(&region, &relaxed, ",0,0", prices, 100, 100)
                .unwrap()
                .unwrap();
        assert_eq!(solution.bytes, literal + select);
        assert_eq!(solution.plan, [Some(0), Some(0), Some(0)]);
        assert_eq!(placement.raw, [(0, 1)]);
        assert_eq!(placement.order, [1, 0]);
        assert!(placement.saved.is_empty());
    }
}

#[test]
fn consumers_on_opposite_sides_of_a_write_can_use_different_homes() {
    // The first add needs both raw inputs. Its write can destroy both.
    // Materializing the literal afterwards supplies the second add.
    let mut region =
        graph("0,1,2 Const(7)~1@5;input~0@0|Add(_,_)~1@4,0,3|Add(_,_)~1@4,1,0|input~0@0");
    let prices = charge_outputs(&mut region, 3, "x86_64");
    let relaxed = solve(&region, 100).unwrap();
    let (solution, placement) =
        super::byte_placement::minimum(&region, &relaxed, ",0,0", prices, 14, 100)
            .unwrap()
            .unwrap();
    assert_eq!(solution.bytes, 13);
    assert_eq!(placement.order, [1, 0, 2]);
    assert_eq!(placement.raw, [(0, 1)]);
    assert!(placement.saved.is_empty());
}

fn latency(graph: &Graph, choices: &[Option<usize>]) -> u64 {
    graph
        .classes
        .iter()
        .zip(choices)
        .filter_map(|(class, &choice)| {
            Some(
                class[choice?]
                    .name
                    .rsplit_once('~')
                    .unwrap()
                    .1
                    .parse::<u64>()
                    .unwrap(),
            )
        })
        .sum()
}

// Prices pinned by the target encoder tests. A distinct virtual output
// needs one copy when it names an external input or repeats a previous
// output. This is a cost model with freely placeable virtual destinations.
fn charge_outputs(graph: &mut Graph, copy: u32, architecture: &str) -> CopyBytes {
    let prices = CopyBytes {
        scalar: copy,
        vector: graph
            .classes
            .iter()
            .flatten()
            .any(vector_result)
            .then(|| vector_copy_bytes(architecture))
            .flatten(),
    };
    price_destinations(graph, prices);
    prices
}

fn price_destinations(graph: &mut Graph, prices: CopyBytes) {
    let mut multiplicities = vec![0u32; graph.classes.len()];
    for &root in &graph.roots {
        multiplicities[root] += 1;
    }
    for (class, outputs) in graph.classes.iter_mut().zip(multiplicities) {
        if outputs == 0 {
            continue;
        }
        for choice in class {
            choice.bytes = choice.bytes.and_then(|bytes| {
                let copies = outputs - u32::from(bytes != 0);
                if copies == 0 {
                    return Some(bytes);
                }
                let copy = prices.for_class(vector_result(choice))?;
                bytes.checked_add(copies.checked_mul(copy)?)
            });
        }
    }
}

// Distinct low vector registers use a four-byte packed move on x86-64
// and one four-byte instruction on AArch64. Keep the encoder as a
// differential check only, outside the independent placement oracle.
fn vector_copy_bytes(architecture: &str) -> Option<u32> {
    matches!(architecture, "x86_64" | "arm64").then_some(4)
}

#[cfg(feature = "dag-bytes")]
fn encoded_vector_copy_bytes(architecture: &str) -> Option<u32> {
    use super::{
        EmitRows, SelectedInstructionId, SelectedInstructionProvenance, VirtualRegisterId,
    };
    use register_environment::baseline_target_register_environment;
    use target::NativeTarget;
    let target = match architecture {
        "x86_64" => NativeTarget::linux_x64(),
        "arm64" => NativeTarget::linux_arm64(),
        _ => return None,
    };
    let environment = baseline_target_register_environment(target).ok()?;
    let rows = EmitRows::resolve(
        &environment,
        &environment.selected_keys(),
        target.architecture,
    )?;
    let row = rows.build_vec_copy(
        VirtualRegisterId(0),
        VirtualRegisterId(1),
        SelectedInstructionId(0),
        SelectedInstructionProvenance::default(),
    )?;
    super::byte_cost::encoded_bytes(target.architecture, &row)
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Visit {
    key: std::sync::Arc<str>, // Canonical serialized DAG (`roots classes`); primary sort key for grouping.
    before: Option<u32>,      // Encoded bytes of the incoming region before rewriting.
    cutoffs: std::sync::Arc<str>, // Leading-comma list of last-use root cutoffs per external leaf.
    plan: std::sync::Arc<str>, // Comma-separated choice indices per class (`!` if ineligible).
    after: Option<u32>,       // Encoded bytes of the retained region (equals `before` when kept).
    rewritten: bool,          // True for `rewrite` records, false for `keep`.
}

fn compare_retained(
    report: &mut Report,
    certified: &mut Report,
    arch: &str,
    graph: &mut Graph,
    visits: &[Visit],
    copy: u32,
) {
    let study = std::env::var_os("OMEGA_DAG_JOINT")
        .is_some()
        .then(|| (graph.clone(), solve(graph, 100_000)));
    let prices = charge_outputs(graph, copy, arch);
    let best = solve(graph, 100_000);
    if let Ok(answer) = &best {
        assert_eq!(verify(graph, &answer.plan), Ok(answer.bytes));
    }
    // Keeping the original is always an available complete alternative.
    // Distinct fallback costs define distinct decision problems.
    for group in visits.chunk_by(|left, right| left.before == right.before) {
        let minimum = best.as_ref().map_err(|reason| *reason).and_then(|answer| {
            let baseline = group[0].before.ok_or("unknown_bytes")?;
            Ok(answer.bytes.min(u64::from(baseline)))
        });
        let mut costs = Vec::with_capacity(group.len());
        let mut witnessed = Vec::with_capacity(group.len());
        for same in group.chunk_by(|left, right| left == right) {
            let visit = &same[0];
            let actual = visit.after.map(u64::from).ok_or("unknown_bytes");
            // Only the original is available by construction. A reported
            // rewrite price cannot witness its own order or scratch costs.
            let mut certified_minimum = minimum;
            let mut result = actual;
            let mut placed = None;
            if let (Ok(limit), Ok(_), Ok(answer)) = (minimum, actual, &best)
                && let Some(before) = visit.before.map(u64::from)
                && before > limit
            {
                match super::byte_placement::minimum(
                    graph,
                    answer,
                    &visit.cutoffs,
                    prices,
                    before,
                    1_000_000,
                ) {
                    Ok(Some((solution, placement))) => {
                        if let Some((raw, Ok(additive))) = &study {
                            let chosen = verify(raw, &solution.plan).unwrap();
                            assert!(chosen >= additive.bytes);
                            if chosen > additive.bytes {
                                let restricted = super::byte_placement::best_at_minimum(
                                    raw,
                                    additive.bytes,
                                    graph,
                                    &visit.cutoffs,
                                    prices,
                                    before,
                                );
                                if let Ok(tied) = restricted {
                                    assert!(tied >= solution.bytes);
                                }
                                eprintln!(
                                    "DAG joint {arch} visits={} extraction={} chosen={chosen} restricted={restricted:?} placed={} original={before} retained={actual:?} cutoffs={} graph={}",
                                    same.len(),
                                    additive.bytes,
                                    solution.bytes,
                                    visit.cutoffs,
                                    visit.key
                                );
                            }
                        }
                        certified_minimum = Ok(solution.bytes);
                        placed = Some((solution, placement));
                    }
                    Ok(None) => certified_minimum = Ok(before),
                    Err(reason) => result = Err(reason),
                }
            }
            if let (Ok(limit), Ok(bytes)) = (certified_minimum, result)
                && bytes < limit
            {
                eprintln!(
                    "DAG below_minimum {arch} visits={} original={:?} retained={bytes} limit={limit} proposal={} cutoffs={} graph={}",
                    same.len(),
                    visit.before,
                    visit.plan,
                    visit.cutoffs,
                    visit.key
                );
            }
            witnessed.extend(std::iter::repeat_n((certified_minimum, result), same.len()));
            if let (Ok(limit), Ok(bytes)) = (certified_minimum, actual)
                && bytes > limit
            {
                let kind = if !visit.rewritten {
                    "kept_original"
                } else if visit.after > visit.before {
                    "larger_rewrite"
                } else {
                    "rewrite_gap"
                };
                let witness = match &placed {
                    Some((solution, _)) => format!("{:?}", solution.plan),
                    None if result.is_ok() => "original".into(),
                    None => "unproved".into(),
                };
                let placement = placed
                    .as_ref()
                    .map(|(_, proof)| (&proof.saved, &proof.order, &proof.raw));
                eprintln!(
                    "DAG region_gap {arch} {kind} visits={} original={} retained={bytes} lower_bound={limit} proposal={} witness={witness} placement={placement:?} cutoffs={} graph={}",
                    same.len(),
                    visit.before.unwrap(),
                    visit.plan,
                    visit.cutoffs,
                    visit.key
                );
            }
            costs.extend(std::iter::repeat_n(actual, same.len()));
        }
        report.graph(minimum, &costs);
        certified.observations(witnessed.into_iter());
    }
}

#[derive(Default)]
struct Corpus {
    // We sort serialized keys before allocating individual nodes so we materialize
    // the solver's graph and temporary tables for only one unique key at a time.
    visits: Vec<Visit>,
    uncaptured: usize, // Regions marked `uncaptured` or `joined` (incomparable in isolation).
    rewritten: usize,  // Count of `rewrite` observations across the corpus.
    measured: usize,   // Observations where both `before` and `after` byte counts are known.
    original: u64,     // Sum of `before` bytes across `measured` observations.
    retained: u64,     // Sum of `after` bytes across `measured` observations.
    larger: usize,     // Count of `measured` observations where `after > before`.
}

impl Corpus {
    #[cfg(feature = "dag-bytes")]
    fn add_matrix_row(&mut self, completed: usize, position: usize, row: &str) -> usize {
        let pending = self.visits.len() + self.uncaptured;
        assert_eq!(
            position,
            completed + pending,
            "missing or repeated matrix position"
        );
        self.add(row);
        let length = self.visits.len() + self.uncaptured;
        assert_eq!(length, pending + 1, "expected exactly one matrix visit");
        length
    }

    fn add(&mut self, row: &str) {
        let mut fields = row.splitn(4, ' ');
        let mode = fields.next().unwrap();
        let before = bytes(fields.next().unwrap());
        let after = bytes(fields.next().unwrap());
        let payload = fields.next().unwrap();
        match mode {
            "keep" => assert_eq!(before, after),
            "rewrite" => self.rewritten += 1,
            // A different graph with an extra incoming instruction won.
            // Its cost is incomparable with this region in isolation.
            "joined" => {
                self.uncaptured += 1;
                return;
            }
            _ => panic!("bad region outcome"),
        }
        if let (Some(before), Some(after)) = (before, after) {
            self.measured += 1;
            self.original += u64::from(before);
            self.retained += u64::from(after);
            self.larger += usize::from(after > before);
        }
        if payload == "uncaptured" {
            self.uncaptured += 1;
        } else {
            let (plan, key) = payload.split_once(' ').expect("incomplete observation");
            let (plan, cutoffs) = plan.split_once('/').expect("missing cutoffs");
            self.visits.push(Visit {
                key: key.into(),
                plan: plan.into(),
                before,
                cutoffs: cutoffs.into(),
                after,
                rewritten: mode == "rewrite",
            });
        }
    }

    fn replay(&mut self, arch: &str, copy: u32, enforce: bool) -> usize {
        assert!(!self.visits.is_empty(), "no captured graphs for {arch}");
        self.visits.sort_unstable();
        let mut report = Report::default();
        let mut regions = Report::default();
        let mut certified = Report::default();
        let mut nontrivial = 0;
        let mut missed = 0;
        let mut affine_comparisons = 0;
        let mut subtraction_pairs = 0;
        let mut cover_counts = [(0usize, 0usize); 8];
        let mut widths = [(0usize, 0usize); 4];
        let mut peak_rows = 0;
        for group in self.visits.chunk_by(|left, right| left.key == right.key) {
            let key = &group[0].key;
            let mut graph = graph(key);
            let (comparisons, pairs) = identity::check(&graph, arch)
                .unwrap_or_else(|reason| panic!("{arch} {reason}: {key}"));
            affine_comparisons += comparisons;
            subtraction_pairs += pairs * group.len();
            let alternative = graph.classes.iter().any(|choices| choices.len() > 1);
            nontrivial += usize::from(alternative);
            let best = solve(&graph, 100_000);
            if let Ok(answer) = &best {
                assert_eq!(verify(&graph, &answer.plan), Ok(answer.bytes), "{key}");
            }
            // The solver validates the DAG and every price before its first
            // budget charge. An exhausted search can still have a certificate.
            let category = if graph.classes.is_empty() {
                0
            } else if matches!(&best, Ok(_) | Err("budget"))
                && let Some((kind, bytes)) = super::noltis::cover::certificate(&graph)
            {
                if let Ok(answer) = &best {
                    assert_eq!(bytes, answer.bytes, "{key}");
                }
                1 + kind as usize
            } else {
                7
            };
            cover_counts[category].0 += 1;
            cover_counts[category].1 += group.len();
            if alternative {
                let mut category = 3;
                if matches!(&best, Ok(_) | Err("budget"))
                    && let Some(proof) = width::certificate(&graph, true)
                {
                    if let Ok(answer) = &best {
                        assert_eq!(proof.bytes, answer.bytes, "{key}");
                    }
                    category = proof.width;
                    peak_rows = peak_rows.max(proof.peak);
                }
                widths[category].0 += 1;
                widths[category].1 += group.len();
            }
            let mut costs = Vec::with_capacity(group.len());
            for same in group.chunk_by(|left, right| left.plan == right.plan) {
                let encoded = same[0].plan.as_ref();
                if encoded == "!" {
                    costs.extend(std::iter::repeat_n(Err("ineligible_plan"), same.len()));
                    continue;
                }
                let plan: Vec<_> = encoded
                    .split(',')
                    .filter(|_| encoded != "empty" || !graph.classes.is_empty())
                    .map(|index| (index != "-").then(|| index.parse().unwrap()))
                    .collect();
                let proposed = verify(&graph, &plan);
                if let (Ok(answer), Ok(actual)) = (&best, proposed)
                    && actual > answer.bytes
                {
                    missed += 1;
                    let kind = if latency(&graph, &plan) < latency(&graph, &answer.plan) {
                        "latency_tradeoff"
                    } else {
                        "selection_gap"
                    };
                    eprintln!(
                        "DAG miss {arch} {kind} visits={} proposed={actual} minimum={} chosen={encoded} witness={:?} graph={key}",
                        same.len(),
                        answer.bytes,
                        answer.plan
                    );
                }
                costs.extend(std::iter::repeat_n(proposed, same.len()));
            }
            report.graph(best.map(|solution| solution.bytes), &costs);
            compare_retained(&mut regions, &mut certified, arch, &mut graph, group, copy);
        }
        eprintln!(
            "DAG retained {arch} regions={} rewrites={} comparable={} input_bytes={} retained_bytes={} larger={} unique_with_choices={nontrivial} missed_plans={missed}",
            self.visits.len() + self.uncaptured,
            self.rewritten,
            self.measured,
            self.original,
            self.retained,
            self.larger
        );
        eprintln!(
            "DAG cover {arch} (keys,visits) empty={:?} fixed={:?} independent={:?} unary={:?} pairs={:?} interacting={:?} forest={:?} unsupported={:?} uncaptured={}",
            cover_counts[0],
            cover_counts[1],
            cover_counts[2],
            cover_counts[3],
            cover_counts[4],
            cover_counts[5],
            cover_counts[6],
            cover_counts[7],
            self.uncaptured
        );
        eprintln!(
            "DAG width {arch} choices (keys,visits) independent={:?} forest={:?} two={:?} unsupported={:?} peak_rows={peak_rows}",
            widths[0], widths[1], widths[2], widths[3]
        );
        eprintln!(
            "DAG identity {arch} affine_comparisons={affine_comparisons} subtraction_pairs={subtraction_pairs}"
        );
        report.finish(&format!("proposal {arch}"), self.uncaptured, enforce);
        regions.finish(&format!("relaxed {arch}"), self.uncaptured, false);
        certified.finish(&format!("region {arch}"), self.uncaptured, enforce);
        if std::env::var_os("OMEGA_DAG_REQUIRE_MINIMA").is_some_and(|value| value == "1") {
            report.require_minima(&format!("proposal {arch}"), self.uncaptured);
            certified.require_minima(&format!("region {arch}"), self.uncaptured);
        }
        nontrivial
    }
}

#[test]
fn compare_production_traces() {
    let supplied = std::env::var_os("OMEGA_DAG_TRACES");
    let fixture = supplied.is_none();
    let traces: Vec<_> = if let Some(paths) = supplied {
        std::env::split_paths(&paths).collect()
    } else {
        let directory = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/fixtures/byte_oracle/positive/dot_product");
        ["linux_arm64.trace.gz", "linux_x86_64.trace.gz"]
            .map(|file| directory.join(file))
            .into()
    };
    let proof_scope = std::env::var_os("OMEGA_DAG_REQUIRE_LEAN");
    let mut copies = proof_scope.as_ref().map(|scope| {
        assert!(
            scope == "copies" || scope == "all",
            "expected Lean scope copies or all"
        );
        correspondence::copy_kernel::Batch::default()
    });
    let mut x86 = Corpus::default();
    let mut arm = Corpus::default();
    let mut correspondence = [0usize; 3];
    let mut proof_tokens = [0usize; 4];
    let mut indexed_transports = 0;
    let mut exact_inputs = 0;
    let mut conditional = 0usize;
    let mut transfers = 0usize;
    let mut packed = 0usize;
    let mut rejected = 0usize;
    let mut changed_origins = 0usize;
    let mut missing_literals = 0usize;
    let report_evidence = std::env::var_os("OMEGA_DAG_EVIDENCE").as_deref() == Some("1".as_ref());
    let require_shifts =
        std::env::var_os("OMEGA_DAG_REQUIRE_SHIFTS").is_some_and(|value| value == "1");
    let audit_shifts = require_shifts
        || std::env::var_os("OMEGA_DAG_SHIFT_CATALOG").is_some_and(|value| value == "1");
    let mut shifts = super::byte_site_replay::ShiftCatalog::default();
    let mut pair = std::env::var_os("OMEGA_DAG_REQUIRE_PAIRED_INPUT")
        .is_some_and(|value| value == "1")
        .then(super::byte_site_replay::InputPair::default);
    for (file_index, path) in traces.iter().enumerate() {
        let mut count = 0;
        let mut coverage = super::byte_site_replay::Coverage::default();
        if std::env::var_os("OMEGA_DAG_REQUIRE_SEALED").is_some_and(|value| value == "1") {
            coverage.require_sealed_invocations();
        }
        if pair.is_some()
            || std::env::var_os("OMEGA_DAG_REQUIRE_VISITS").is_some_and(|value| value == "1")
        {
            coverage.require_call_rosters();
        }
        if pair.is_some()
            || std::env::var_os("OMEGA_DAG_REQUIRE_FINAL_OPERANDS")
                .is_some_and(|value| value == "1")
        {
            coverage.require_final_operands();
        }
        if fixture || std::env::var_os("OMEGA_DAG_REQUIRE_CALLS").is_some_and(|value| value == "1")
        {
            coverage.require_retained_calls();
        }
        coverage.require_entries =
            std::env::var_os("OMEGA_DAG_REQUIRE_PSI_ENTRIES").is_some_and(|value| value == "1");
        if pair.is_some()
            || coverage.require_entries
            || std::env::var_os("OMEGA_DAG_PSI_ENTRIES").is_some_and(|value| value == "1")
        {
            coverage.require_sealed_invocations();
            coverage.audit_entries = true;
        }
        if audit_shifts {
            coverage.shift_catalog = Some(Default::default());
        }
        if let Some(image) = std::env::var_os("OMEGA_DAG_MACHO_IMAGE") {
            assert_eq!(traces.len(), 1, "expected one trace per image");
            coverage.require_image(image.into());
        }
        let mut failures = 0;
        enum TraceLines<'trace> {
            Memory(std::io::Lines<std::io::Cursor<&'trace [u8]>>),
            File(std::io::Lines<BufReader<std::fs::File>>),
        }
        impl Iterator for TraceLines<'_> {
            type Item = std::io::Result<String>;
            fn next(&mut self) -> Option<Self::Item> {
                match self {
                    Self::Memory(lines) => lines.next(),
                    Self::File(lines) => lines.next(),
                }
            }
        }
        let file = std::fs::File::open(path).unwrap();
        let mut text = String::new();
        let lines = if fixture {
            use std::io::Read;
            const LIMIT: u64 = 16 * 1024 * 1024;
            flate2::read::MultiGzDecoder::new(file)
                .take(LIMIT + 1)
                .read_to_string(&mut text)
                .unwrap();
            assert!(text.len() as u64 <= LIMIT, "oversized dot product trace");
            TraceLines::Memory(std::io::Cursor::new(text.as_bytes()).lines())
        } else {
            TraceLines::File(BufReader::new(file).lines())
        };
        for (offset, line) in lines.enumerate() {
            let line = line.unwrap();
            if let Some(pair) = &mut pair {
                pair.observe(&line);
            }
            let Some((arch, region, verdict)) = coverage.audit(&line) else {
                continue;
            };
            if let Some(copies) = &mut copies {
                copies.observe(
                    &line,
                    proof_scope.as_ref().is_some_and(|scope| scope == "all"),
                );
            }
            if report_evidence {
                let line_number = offset + 1;
                match &verdict {
                    Ok(evidence) => {
                        use super::byte_site_replay::Evidence::{Packed, Scalar};
                        eprintln!("DAGEVIDENCE1 {file_index} {line_number} {evidence}");
                        if let Scalar([input, retained, _, discharged])
                        | Packed([input, retained, _, discharged]) = evidence
                            && input != retained
                        {
                            eprintln!(
                                "DAGDISCHARGE1 {file_index} {line_number} {discharged} {}",
                                input - retained - discharged
                            );
                        }
                    }
                    Err(_) => eprintln!("DAGEVIDENCE1 {file_index} {line_number} rejected - - -"),
                }
            }
            if let Err(reason) = verdict {
                eprintln!("DAG rejected {} {reason}", path.display());
                failures += 1;
            }
            if fixture {
                assert_eq!(
                    arch,
                    ["Aarch64", "X86_64"][file_index],
                    "wrong fixture architecture"
                );
            }
            match arch {
                "X86_64" => x86.add(region),
                "Aarch64" => arm.add(region),
                _ => panic!("unsupported architecture {arch}"),
            }
            count += 1;
        }
        if fixture {
            assert_eq!(count, 85, "incomplete dot product region inventory");
            assert_eq!(
                coverage.exact_inputs, 4,
                "changed dot product exact population"
            );
            assert_eq!(
                coverage.indexed_transports,
                [0, 2][file_index],
                "changed proof transport population"
            );
        }
        let [checked, unsupported] = coverage.correspondence;
        if let Some(counts) = coverage.shift_catalog.take() {
            shifts.observed += counts.observed;
            shifts.examined += counts.examined;
            shifts.folded_zero += counts.folded_zero;
            shifts.failed += counts.failed;
        }
        indexed_transports += coverage.indexed_transports;
        exact_inputs += coverage.exact_inputs;
        conditional += coverage.conditional;
        transfers += coverage.transfers;
        packed += coverage.packed;
        for (total, count) in proof_tokens.iter_mut().zip(coverage.proof_tokens) {
            *total += count;
        }
        correspondence[0] += checked;
        correspondence[1] += unsupported;
        rejected += failures;
        correspondence[2] += count - checked - unsupported - failures;
        if let Some(pair) = &mut pair {
            pair.check(&coverage);
        }
        let final_gaps = coverage.finish();
        changed_origins += final_gaps.changed_origins;
        missing_literals += final_gaps.missing_literals;
        assert!(count > 0, "no observations in {}", path.display());
    }
    if let Some(pair) = pair {
        pair.finish();
    }
    let [checked, unsupported, missing] = correspondence;
    let [input, retained, commuted, discharged] = proof_tokens;
    let unresolved = input - retained - discharged;
    let unchecked = exact_inputs
        .checked_sub(input)
        .expect("excess checked proofs");
    eprintln!(
        "DAG proof_coverage observed={exact_inputs} checked={input} unchecked={unchecked} retained={retained} discharged={discharged} unresolved_checked={unresolved}"
    );
    let regions = checked + unsupported + missing + rejected;
    eprintln!("DAG lineage regions={regions} checked_transports={indexed_transports}");
    eprintln!("DAG exact_disposition discharged={discharged} unresolved={unresolved}");
    eprintln!(
        "DAG checked_exact_facts input={input} retained={retained} commuted={commuted} absent={}",
        input - retained
    );
    eprintln!(
        "DAG correspondence checked={checked} scalar={} packed={packed} unsupported={unsupported} rejected={rejected} missing={missing} of_unsupported_need_entry_range={conditional} of_checked_authorized_transfers={transfers}",
        checked - packed
    );
    let enforce = std::env::var_os("OMEGA_DAG_ENFORCE").is_some();
    // A host test capture can cover just one ISA. Report every observed
    // region, including uncaptured ones. Enforcement always needs both.
    assert!(
        !x86.visits.is_empty() || !arm.visits.is_empty(),
        "no captured graphs"
    );
    if enforce || !x86.visits.is_empty() || x86.uncaptured != 0 {
        x86.replay("x86_64", 3, enforce);
    }
    if enforce || !arm.visits.is_empty() || arm.uncaptured != 0 {
        arm.replay("arm64", 4, enforce);
    }
    if audit_shifts {
        eprintln!(
            "DAG shift catalog x86_64 observed={} examined={} skipped={} failed={} folded_zero={}",
            shifts.observed,
            shifts.examined,
            shifts.observed - shifts.examined,
            shifts.failed,
            shifts.folded_zero
        );
        assert_eq!(shifts.failed, 0, "incorrect x86 shift alternatives");
        if require_shifts {
            assert!(shifts.observed > 0, "empty x86 shift population");
            assert_eq!(
                shifts.observed, shifts.examined,
                "incomplete x86 shift catalog"
            );
        }
    }
    assert_eq!(rejected, 0, "invalid instruction correspondence");
    assert_eq!(missing_literals, 0, "missing final scalar constant");
    assert_eq!(changed_origins, 0, "changed final scalar origins");
    let require_exact =
        std::env::var_os("OMEGA_DAG_REQUIRE_EXACT").is_some_and(|value| value == "1");
    let require_lineage =
        fixture || std::env::var_os("OMEGA_DAG_REQUIRE_LINEAGE").is_some_and(|value| value == "1");
    if require_lineage {
        assert!(indexed_transports > 0, "no checked exact transports");
    }
    if let Some(copies) = copies {
        assert_eq!(checked, regions, "incomplete source correspondence");
        copies.finish(regions, proof_scope.is_some_and(|scope| scope == "all"));
    }
    let require_exact = require_lineage || require_exact;
    if require_exact {
        assert_eq!(unchecked, 0, "unchecked exact arithmetic occurrences");
        assert_eq!(unresolved, 0, "unresolved exact arithmetic obligations");
    }
    if require_exact || std::env::var_os("OMEGA_DAG_REQUIRE_IDENTITY").is_some() {
        assert!(
            checked != 0 && unsupported == 0 && missing == 0,
            "incomplete instruction correspondence"
        );
    }
}

#[cfg(feature = "dag-bytes")]
#[test]
fn matrix_batches_reject_gaps_and_repeated_positions() {
    let row = "rewrite 12 6 0,0/,0,1 0,1 input~0@0|input~0@0";
    let append = |position| {
        let mut corpus = Corpus::default();
        assert_eq!(corpus.add_matrix_row(257, 257, row), 1);
        corpus.add_matrix_row(257, position, row)
    };
    assert_eq!(append(258), 2);
    for position in [257, 259] {
        assert!(std::panic::catch_unwind(|| append(position)).is_err());
    }
}

// Strict local minima compose across disjoint batches. Distinct graph totals
// do not, so keep the million-key gate on a single globally sorted corpus.
#[cfg(feature = "dag-bytes")]
fn matrix_batch_size(count: usize, requested: Option<usize>, enforce: bool, strict: bool) -> usize {
    assert!((1..=super::byte_matrix::CASES).contains(&count));
    if enforce {
        assert_eq!(count, super::byte_matrix::CASES);
    }
    let size = requested.unwrap_or(count);
    assert!(size > 0, "empty matrix batch");
    if size < count {
        assert!(
            strict && !enforce,
            "batching requires strict local minima without global graph counts"
        );
    }
    size.min(count)
}

#[cfg(feature = "dag-bytes")]
#[test]
fn batches_cannot_replace_global_graph_counts_or_skip_minima() {
    use super::byte_matrix::CASES;
    assert_eq!(matrix_batch_size(CASES, None, true, true), CASES);
    assert_eq!(matrix_batch_size(990, Some(257), false, true), 257);
    for (count, size, enforce, strict) in [
        (CASES, 257, true, true),
        (990, 257, false, false),
        (990, 0, false, true),
        (990, 990, true, true),
    ] {
        assert!(
            std::panic::catch_unwind(|| matrix_batch_size(count, Some(size), enforce, strict))
                .is_err()
        );
    }
}

#[cfg(feature = "dag-bytes")]
#[test]
fn generated_scalar_matrix() {
    use super::byte_matrix;
    use target::NativeTarget;
    let count =
        std::env::var("OMEGA_DAG_CASES").map_or(64, |value| value.parse::<usize>().unwrap());
    let enforce = std::env::var_os("OMEGA_DAG_ENFORCE").is_some();
    let requested = std::env::var_os("OMEGA_DAG_BATCH_SIZE")
        .map(|value| value.to_str().unwrap().parse().unwrap());
    let strict = std::env::var_os("OMEGA_DAG_REQUIRE_MINIMA").is_some_and(|value| value == "1");
    let batch_size = matrix_batch_size(count, requested, enforce, strict);
    for (target, arch, copy) in [
        (NativeTarget::linux_x64(), "x86_64", 3),
        (NativeTarget::linux_arm64(), "arm64", 4),
    ] {
        let mut corpus = Corpus::default();
        let start = std::time::Instant::now();
        let mut replay_time = std::time::Duration::ZERO;
        let mut completed = 0;
        let (pairs, triples) = byte_matrix::generate(target, count, |position, row| {
            let pending = corpus.add_matrix_row(completed, position, &row);
            let end = position + 1;
            if pending == batch_size || end == count {
                let replay_start = std::time::Instant::now();
                assert_eq!(corpus.visits.len() + corpus.uncaptured, end - completed);
                let alternatives = corpus.replay(arch, copy, enforce);
                if enforce {
                    assert!(
                        alternatives >= 1_000_000,
                        "too few distinct choice-bearing graphs"
                    );
                }
                if batch_size < count {
                    eprintln!("DAG matrix {arch} batch={completed}..{end}");
                }
                completed = end;
                corpus = Corpus::default();
                replay_time += replay_start.elapsed();
            }
        });
        assert_eq!(completed, count, "incomplete matrix");
        eprintln!(
            "DAG matrix {arch} checked={count}/{} pairs={pairs} triples={triples} elapsed={:?}",
            byte_matrix::CASES,
            start.elapsed() - replay_time
        );
        eprintln!(
            "DAG matrix {arch} replayed={count} elapsed={:?}",
            start.elapsed()
        );
    }
}

#[test]
fn attainable_relaxed_cost_needs_no_scratch_copy() {
    let mut corpus = Corpus::default();
    corpus.add("rewrite 12 6 0,0/,0,1 0,1 input~0@0|input~0@0");
    corpus.replay("x86_64", 3, false);
}

#[test]
#[should_panic(expected = "invalid extraction comparison")]
fn unattainable_relaxed_cost_cannot_certify_a_rewrite() {
    // Each destination may overwrite the other input. Either order needs
    // a third copy, even though both output copies alone cost six bytes.
    let mut corpus = Corpus::default();
    corpus.add("rewrite 12 6 0,0/,0,0 0,1 input~0@0|input~0@0");
    corpus.replay("x86_64", 3, false);
}

#[test]
fn a_retained_region_and_two_proposals_share_one_key() {
    let mut corpus = Corpus::default();
    for event in ["keep 8 8 0,-/", "rewrite 12 8 1,0/", "rewrite 12 8 1,0/"] {
        corpus.add(&format!("{event} 0 Single~4@12;Use~1@4,1|Leaf~1@4"));
    }
    corpus.add("keep ? ? uncaptured");
    corpus.replay("fixture", 4, false);
    assert_eq!(
        (corpus.retained, corpus.original, corpus.uncaptured),
        (24, 32, 1)
    );
}

#[test]
#[should_panic(expected = "invalid extraction comparison")]
fn an_omitted_shared_dependency_is_fatal() {
    let mut corpus = Corpus::default();
    corpus.add("keep 8 8 0,-/ 0 Use~1@4,1,1|Leaf~1@4");
    corpus.replay("fixture", 4, false);
}

#[test]
#[should_panic(expected = "missing cutoffs")]
fn missing_cutoffs_separator_is_rejected() {
    let mut corpus = Corpus::default();
    corpus.add("keep 8 8 0,- 0 Single~4@12;Use~1@4,1|Leaf~1@4");
}

#[test]
fn an_external_result_can_lose_after_paying_for_output_copies() {
    let mut example = graph("0,0 input~0@0;Const(1)~1@2");
    assert_eq!(solve(&example, 20).unwrap().bytes, 0);
    charge_outputs(&mut example, 3, "x86_64");
    let best = solve(&example, 20).unwrap();
    assert_eq!(best.bytes, 5);
    assert_eq!(best.plan, [Some(1)]);
}

#[test]
fn prism_placements() {
    // This historical capture predates the wider x86 register bank. Translate
    // its flags and RIP units only at the fixture boundary, keeping all effects.
    let capture =
        include_str!("../../../../tests/fixtures/byte_oracle/positive/prism/repaired.trace");
    assert!(!capture.contains("RegisterUnitId(160)"));
    assert!(!capture.contains("RegisterUnitId(162)"));
    let current = capture
        .replace("RegisterUnitId(96)", "RegisterUnitId(160)")
        .replace("RegisterUnitId(98)", "RegisterUnitId(162)");
    let mut repaired = current.lines();
    // Pin the seven spans independently of the fixture and solver.
    for (block, start, width, original, extraction, placed) in [
        (18, 0, 15, 75, 39, 51),
        (5, 0, 16, 78, 39, 51),
        (3, 43, 97, 431, 371, 371),
        (4, 44, 97, 431, 371, 371),
        (0, 17, 97, 431, 371, 371),
        (40, 0, 91, 394, 323, 323),
        (32, 0, 91, 394, 323, 323),
    ] {
        let emitted = repaired.next().unwrap().splitn(9, ' ').collect::<Vec<_>>();
        assert_eq!(emitted[0], "DAGBYTES5");
        assert_eq!(emitted[1], "X86_64");
        assert_eq!(
            emitted[3..6],
            [block, start, width].map(|value| value.to_string())
        );
        let payload = emitted[8].splitn(5, ' ').collect::<Vec<_>>();
        assert_eq!(payload[0], "rewrite");
        assert_eq!(payload[1], original.to_string());
        assert_eq!(payload[2], placed.to_string());
        let raw = graph(payload[4]);
        let mut region = raw.clone();
        let cutoffs = payload[3].split_once('/').unwrap().1;
        let additive = solve(&region, 100_000).unwrap();
        let prices = charge_outputs(&mut region, 3, "x86_64");
        let relaxed = solve(&region, 100_000).unwrap();
        let result =
            super::byte_placement::minimum(&region, &relaxed, cutoffs, prices, original, 1_000_000);
        let (solution, proof) = result.unwrap().unwrap();
        let premises = correspondence::Premises {
            exact_origins: super::byte_site_replay::proof_origins(emitted[6]),
            flags: Some("RegisterUnitId(160)"),
            ..Default::default()
        };
        correspondence::verify(emitted[7], width, emitted[8], &premises, false).unwrap();
        assert_eq!(additive.bytes, extraction);
        assert_eq!(verify(&raw, &solution.plan), Ok(extraction));
        assert_eq!(solution.bytes, placed);
        assert!(proof.saved.is_empty());
    }
    assert!(repaired.next().is_none());
}

// Each row retains the original limit, the additive minimum, the cheapest
// placement across *all* additive minimizers, the joint minimum and the DAG.
// Recompute every bound. A single expensive witness would not rule out a tie.
#[test]
fn captured_tradeoffs_require_reopening_extraction() {
    let cases = include_str!(
        "../../../../tests/fixtures/byte_oracle/positive/placement_tradeoffs/cases.txt"
    );
    assert!(!cases.is_empty());
    for line in cases.lines() {
        let fields = line.splitn(7, ' ').collect::<Vec<_>>();
        let architecture = fields[0];
        let copy = match architecture {
            "x86_64" => 3,
            "arm64" => 4,
            _ => panic!("bad target"),
        };
        let original = fields[1].parse().unwrap();
        let raw = graph(fields[6]);
        let additive = solve(&raw, 100_000).unwrap();
        let mut region = raw.clone();
        let prices = charge_outputs(&mut region, copy, architecture);
        let relaxed = solve(&region, 100_000).unwrap();
        let (best, _) = super::byte_placement::minimum(
            &region, &relaxed, fields[5], prices, original, 1_000_000,
        )
        .unwrap()
        .unwrap();
        let restricted = super::byte_placement::best_at_minimum(
            &raw,
            additive.bytes,
            &region,
            fields[5],
            prices,
            original,
        )
        .unwrap();
        assert_eq!(
            [additive.bytes, restricted, best.bytes],
            [2, 3, 4].map(|index| fields[index].parse::<u64>().unwrap()),
            "{line}"
        );
        assert!(
            restricted > best.bytes && verify(&raw, &best.plan).unwrap() > additive.bytes,
            "{line}"
        );
    }
}
