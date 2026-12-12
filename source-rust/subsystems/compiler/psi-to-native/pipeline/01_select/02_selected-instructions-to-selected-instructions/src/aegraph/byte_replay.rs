//! Replay only checked-in test logic. The ordinary compiler never searches
//! or aggregates these graphs. The raw records are also standalone witnesses.
use super::byte_oracle::{Choice, Graph, solve, verify};
use super::byte_report::Report;
use std::io::{BufRead, BufReader};

fn bytes(field: &str) -> Option<u32> {
    (field != "?").then(|| field.parse().expect("bad byte count"))
}

fn graph(key: &str) -> Graph {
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
                    assert_eq!(matches!(opcode, "input" | "vector"), cost == Some(0));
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
    use super::byte_placement::{placement_floor, witness};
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
        charge_outputs(&mut region, 3, "x86_64");
        let answer = solve(&region, 100).unwrap();
        let premium = placement_floor(&region, cutoffs, 3).unwrap();
        assert_eq!(premium, saves as u64 * 3);
        assert_eq!(verify(&region, &answer.plan).unwrap() + premium, minimum);
        let (saved, order) = witness(&region, &answer, cutoffs, saves).unwrap();
        assert_eq!(saved.len(), saves);
        assert!(!order.is_empty());
        if saves > 0 {
            assert_eq!(witness(&region, &answer, cutoffs, saves - 1), None);
        }
    }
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
fn charge_outputs(graph: &mut Graph, copy: u32, arch: &str) {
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
                let copy = if choice.name.starts_with("vector~") || choice.name.starts_with("Vec") {
                    vector_copy_bytes(arch)?
                } else {
                    copy
                };
                bytes.checked_add(copies.checked_mul(copy)?)
            });
        }
    }
}

#[cfg(feature = "dag-bytes")]
fn vector_copy_bytes(arch: &str) -> Option<u32> {
    use super::{
        EmitRows, SelectedInstructionId, SelectedInstructionProvenance, VirtualRegisterId,
    };
    use register_environment::baseline_target_register_environment;
    use target::NativeTarget;
    let target = match arch {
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

#[cfg(not(feature = "dag-bytes"))]
fn vector_copy_bytes(_arch: &str) -> Option<u32> {
    None
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Visit {
    key: String,
    before: Option<u32>,
    cutoffs: String,
    plan: String,
    after: Option<u32>,
    rewritten: bool,
}

fn compare_retained(
    report: &mut Report,
    certified: &mut Report,
    arch: &str,
    graph: &mut Graph,
    visits: &[Visit],
    copy: u32,
) {
    charge_outputs(graph, copy, arch);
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
            // Never charge a scratch copy to the original fallback.
            let certified_minimum = minimum.map(|limit| {
                if actual == Ok(limit) {
                    return limit;
                }
                let premium = super::byte_placement::placement_floor(graph, &visit.cutoffs, copy)
                    .unwrap_or(0);
                (limit + premium).min(u64::from(visit.before.unwrap()))
            });
            // If both observed sequences miss the bound, independently
            // try to schedule the oracle plan under the captured hazards.
            let placement = match (certified_minimum, actual, &best) {
                (Ok(limit), Ok(bytes), Ok(answer))
                    if bytes > limit
                        && answer.bytes <= limit
                        && copy != 0
                        && (limit - answer.bytes).is_multiple_of(u64::from(copy))
                        && visit.before.map(u64::from) != Some(limit) =>
                {
                    let saves = (limit - answer.bytes) / u64::from(copy);
                    super::byte_placement::witness(graph, answer, &visit.cutoffs, saves as usize)
                }
                _ => None,
            };
            let result = match (certified_minimum, actual) {
                (Ok(limit), Ok(bytes))
                    if bytes > limit
                        && visit.before.map(u64::from) != Some(limit)
                        && placement.is_none() =>
                {
                    Err("placement_unproved")
                }
                _ => actual,
            };
            witnessed.extend(std::iter::repeat_n((certified_minimum, result), same.len()));
            if let (Ok(limit), Ok(bytes), Ok(answer)) = (certified_minimum, actual, &best)
                && bytes > limit
            {
                let kind = if !visit.rewritten {
                    "kept_original"
                } else if visit.after > visit.before {
                    "larger_rewrite"
                } else {
                    "rewrite_gap"
                };
                eprintln!(
                    "DAG region_gap {arch} {kind} visits={} original={} retained={bytes} lower_bound={limit} proposal={} witness={:?} placement={placement:?} cutoffs={} graph={}",
                    same.len(),
                    visit.before.unwrap(),
                    visit.plan,
                    answer.plan,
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
    // Sort the serialized keys before allocating individual nodes. Materialize
    // the solver's graph and temporary tables for only one unique key at a time.
    visits: Vec<Visit>,
    uncaptured: usize,
    rewritten: usize,
    measured: usize,
    original: u64,
    retained: u64,
    larger: usize,
}

impl Corpus {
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
            let (plan, cutoffs) = plan.split_once('/').unwrap_or((plan, ""));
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
        for group in self.visits.chunk_by(|left, right| left.key == right.key) {
            let key = &group[0].key;
            let mut graph = graph(key);
            let alternative = graph.classes.iter().any(|choices| choices.len() > 1);
            nontrivial += usize::from(alternative);
            let best = solve(&graph, 100_000);
            if let Ok(answer) = &best {
                assert_eq!(verify(&graph, &answer.plan), Ok(answer.bytes), "{key}");
            }
            let mut costs = Vec::with_capacity(group.len());
            for same in group.chunk_by(|left, right| left.plan == right.plan) {
                let encoded = &same[0].plan;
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
        report.finish(&format!("proposal {arch}"), self.uncaptured, enforce);
        regions.finish(&format!("relaxed {arch}"), self.uncaptured, false);
        certified.finish(&format!("region {arch}"), self.uncaptured, enforce);
        nontrivial
    }
}

#[test]
fn compare_production_traces() {
    let traces = std::env::var_os("OMEGA_DAG_TRACES").unwrap_or_else(|| {
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/fixtures/byte_oracle/positive/dot_product/selection.trace")
            .into_os_string()
    });
    let mut x86 = Corpus::default();
    let mut arm = Corpus::default();
    for path in std::env::split_paths(&traces) {
        let mut count = 0;
        let input = BufReader::new(std::fs::File::open(&path).unwrap());
        for line in input.lines() {
            let line = line.unwrap();
            let Some(row) = line
                .strip_prefix("DAGBYTES1 ")
                .or_else(|| line.strip_prefix("DAGBYTES2 "))
            else {
                assert!(!line.contains("DAGBYTES"), "bad trace record {line}");
                continue;
            };
            let (arch, region) = row.split_once(' ').unwrap();
            match arch {
                "X86_64" => x86.add(region),
                "Aarch64" => arm.add(region),
                _ => panic!("unsupported architecture {arch}"),
            }
            count += 1;
        }
        assert!(count > 0, "no observations in {}", path.display());
    }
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
}

#[cfg(feature = "dag-bytes")]
#[test]
fn generated_scalar_matrix() {
    use super::byte_matrix;
    use target::NativeTarget;
    let count =
        std::env::var("OMEGA_DAG_CASES").map_or(64, |value| value.parse::<usize>().unwrap());
    let enforce = std::env::var_os("OMEGA_DAG_ENFORCE").is_some();
    for (target, arch, copy) in [
        (NativeTarget::linux_x64(), "x86_64", 3),
        (NativeTarget::linux_arm64(), "arm64", 4),
    ] {
        let mut corpus = Corpus::default();
        let start = std::time::Instant::now();
        byte_matrix::generate(target, count, |row| corpus.add(&row));
        assert_eq!(corpus.visits.len() + corpus.uncaptured, count);
        eprintln!(
            "DAG matrix {arch} checked={count}/{} elapsed={:?}",
            byte_matrix::CASES,
            start.elapsed()
        );
        let alternatives = corpus.replay(arch, copy, enforce);
        if enforce {
            assert!(
                alternatives >= 1_000_000,
                "too few distinct choice-bearing graphs"
            );
        }
        eprintln!(
            "DAG matrix {arch} replayed={count} elapsed={:?}",
            start.elapsed()
        );
    }
    if enforce {
        assert_eq!(count, byte_matrix::CASES);
    }
}

#[test]
fn a_retained_region_and_two_proposals_share_one_key() {
    let mut corpus = Corpus::default();
    for event in ["keep 8 8 0,-", "rewrite 12 8 1,0", "rewrite 12 8 1,0"] {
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
    corpus.add("keep 8 8 0,- 0 Use~1@4,1,1|Leaf~1@4");
    corpus.replay("fixture", 4, false);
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
