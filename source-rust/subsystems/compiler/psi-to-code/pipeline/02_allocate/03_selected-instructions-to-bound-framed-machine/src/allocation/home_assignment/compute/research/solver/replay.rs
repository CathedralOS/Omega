// Offline capture audit replaying `graphs.csv` and `problems.csv` one capture
// at a time to verify quotient merges, chordality loss witnesses, factor
// graphs, and optimality certificates.

mod production;
mod structure;

use super::{Problem, View, width};
use std::{fs, io::Write, path::Path};
use structure::{Certificate, Graph};

fn numbers(field: &str) -> Vec<usize> {
    if field.is_empty() || field == "-" {
        return Vec::new();
    }
    field.split('.').map(|item| item.parse().unwrap()).collect()
}
fn pairs(field: &str) -> Vec<(usize, usize)> {
    field
        .split_whitespace()
        .map(|item| {
            let [left, right] = numbers(item).try_into().unwrap();
            (left, right)
        })
        .collect()
}
fn list(values: &[usize]) -> String {
    values
        .iter()
        .map(usize::to_string)
        .collect::<Vec<_>>()
        .join(".")
}

pub(super) fn problem(fields: &[&str]) -> (Problem, Vec<usize>) {
    let mut views = Vec::new();
    for entry in fields[2].split_whitespace() {
        let parts = entry.split(':').collect::<Vec<_>>();
        let index = parts[0].parse::<u16>().unwrap() as usize;
        assert!(views.len() <= index);
        views.resize_with(index, || View {
            read: vec![],
            write: vec![],
            saved: vec![],
        });
        let units = |field: &str| {
            numbers(field)
                .into_iter()
                .map(|unit| u16::try_from(unit).unwrap())
                .collect()
        };
        views.push(View {
            read: units(parts[1]),
            write: units(parts[2]),
            saved: units(parts[3]),
        });
    }
    let problem = Problem {
        views,
        // A blank field denotes zero domains. Each empty domain needs its own "-".
        domains: if fields[3].is_empty() {
            Vec::new()
        } else {
            fields[3]
                .split(' ')
                .map(|domain| {
                    assert!(!domain.is_empty(), "blank register domain");
                    numbers(domain)
                })
                .collect()
        },
        interference: pairs(fields[4]),
        early: pairs(fields[5]),
        copies: pairs(fields[6]),
    };
    assert!(problem.valid());
    (problem, numbers(fields[7]))
}

fn trace(fields: &[&str], problem: &Problem, output: &mut impl Write) {
    let vertices: Vec<usize> = fields[2]
        .split_whitespace()
        .map(|id| id.parse().unwrap())
        .collect();
    let candidates: Vec<_> = fields[3].split_whitespace().map(numbers).collect();
    assert_eq!(vertices.len(), candidates.len());
    let mut roots = vertices.clone();
    let edges = pairs(fields[4]);
    let vertex_lookup = structure::VertexIdLookup::from_ids(&vertices);
    let position = |id| vertex_lookup.get(id).unwrap();
    let links = fields[5]
        .split_whitespace()
        .map(|pair| ("tie", pair))
        .chain(fields[6].split_whitespace().map(|pair| ("transfer", pair)));
    let mut previous = None;
    let mut preceding: Option<Graph> = None;
    for (step, (kind, link)) in std::iter::once(("original", "")).chain(links).enumerate() {
        let mut merge = None;
        let mut predicted_loss = None;
        if step > 0 {
            let [left, right, _site] = numbers(link).try_into().unwrap();
            let (leader, removed) = (roots[position(left)], roots[position(right)]);
            if leader != removed {
                if previous == Some(true) {
                    predicted_loss = Some(
                        preceding
                            .as_ref()
                            .unwrap()
                            .loses_chordality(leader, removed),
                    );
                }
                merge = Some((leader, removed));
                for root in &mut roots {
                    if *root == removed {
                        *root = leader;
                    }
                }
            }
        }
        let mut id_lookup = structure::VertexIdLookup::new();
        let mapping: Vec<_> = roots
            .iter()
            .map(|&root| id_lookup.get_or_insert(root))
            .collect();
        let ids = id_lookup.into_ids();
        let remap = |rows: &[(usize, usize)]| {
            rows.iter()
                .map(|&(left, right)| (mapping[position(left)], mapping[position(right)]))
                .collect::<Vec<_>>()
        };
        let quotient = remap(&edges);
        let graph = Graph::new(ids, &quotient);
        let certificate = graph.classify();
        assert!(graph.check(&certificate));
        let (chordal, proof) = match certificate {
            Certificate::Order(order) => (true, order),
            Certificate::Hole(cycle) => (false, cycle),
        };
        let original_ids = proof
            .into_iter()
            .map(|index| graph.ids[index])
            .collect::<Vec<_>>();
        let change = match (previous, chordal) {
            (None, _) => "initial",
            (Some(true), false) => "loss",
            (Some(false), true) => "restore",
            _ => "unchanged",
        };
        if let Some(loss) = predicted_loss {
            assert_eq!(loss, !chordal);
        }
        let merged = merge.is_some();
        let path = if change == "loss" {
            let (first, second) = merge.unwrap();
            list(
                &preceding
                    .as_ref()
                    .unwrap()
                    .lift(&original_ids, first, second),
            )
        } else {
            String::new()
        };
        writeln!(
            output,
            "{},{},{step},{kind},{link},{merged},{},{},{chordal},{change},{},{path}",
            fields[0],
            fields[1],
            graph.ids.len(),
            graph.edges,
            list(&original_ids)
        )
        .unwrap();
        previous = Some(chordal);
        if graph.ids.len() == problem.domains.len() {
            let mut intersection: Vec<Option<Vec<usize>>> = vec![None; graph.ids.len()];
            for (&component, choices) in mapping.iter().zip(&candidates) {
                intersection[component]
                    .get_or_insert_with(|| choices.clone())
                    .retain(|view| choices.contains(view));
            }
            assert!(
                intersection
                    .iter()
                    .map(|row| row.as_ref().unwrap())
                    .eq(problem.domains.iter())
            );
            assert_eq!(quotient, problem.interference);
            assert_eq!(remap(&pairs(fields[7])), problem.early);
            assert_eq!(remap(&pairs(fields[8])), problem.copies);
        }
        preceding = Some(graph);
    }
    roots.sort_unstable();
    roots.dedup();
    assert_eq!(roots.len(), problem.domains.len());
    assert_eq!(previous, Some(width(problem).0));
}

// These edges describe factor scopes only. They impose no new constraints.
fn factor_graphs(fields: &[&str], problem: &Problem, output: &mut impl Write) {
    let ids = fields[2]
        .split_whitespace()
        .map(|id| id.parse::<usize>().unwrap())
        .collect::<Vec<_>>();
    let id_lookup = structure::VertexIdLookup::from_ids(&ids);
    let position = |id| id_lookup.get(id).unwrap();
    let links = fields[5]
        .split_whitespace()
        .chain(fields[6].split_whitespace())
        .map(|item| {
            let [left, right, _] = numbers(item).try_into().unwrap();
            (left, right)
        })
        .collect::<Vec<_>>();
    let project = |rows: &[(usize, usize)]| {
        rows.iter()
            .map(|&(left, right)| (position(left), position(right)))
            .collect::<Vec<_>>()
    };
    let test = |count, parts: &[&[(usize, usize)]]| {
        let edges = parts
            .iter()
            .flat_map(|part| part.iter().copied())
            .filter(|(left, right)| left != right)
            .collect::<Vec<_>>();
        let graph = Graph::new((0..count).collect(), &edges);
        let proof = graph.classify();
        assert!(graph.check(&proof));
        matches!(proof, Certificate::Order(_))
    };
    let edges = project(&pairs(fields[4]));
    let equalities = project(&links);
    let early = project(&pairs(fields[7]));
    let copies = project(&pairs(fields[8]));
    let count = problem.domains.len();
    writeln!(
        output,
        "{},{},{},{},{},{},{}",
        fields[0],
        fields[1],
        test(ids.len(), &[&edges, &equalities]),
        test(ids.len(), &[&edges, &copies]),
        test(ids.len(), &[&edges, &equalities, &copies, &early]),
        test(count, &[&problem.interference, &problem.copies]),
        test(
            count,
            &[&problem.interference, &problem.copies, &problem.early]
        )
    )
    .unwrap();
}

fn audit(directory: &Path) {
    let input = fs::read_to_string(directory.join("graphs.csv")).unwrap();
    let programs = fs::read_to_string(directory.join("problems.csv")).unwrap();
    let graphs = input
        .lines()
        .skip(1)
        .map(|line| line.split(',').collect::<Vec<_>>())
        .collect::<Vec<_>>();
    let mut used = vec![false; graphs.len()];
    let mut output = fs::File::create(directory.join("merges.csv")).unwrap();
    writeln!(output,"machine,attempt,step,kind,operands_site,merged,vertices,edges,chordal,change,order_or_cycle,induced_path").unwrap();
    let mut factors = fs::File::create(directory.join("factors.csv")).unwrap();
    writeln!(
        factors,
        "machine,attempt,plus_equality,plus_copies,all_pairs,quotient_copies,quotient_pairs"
    )
    .unwrap();
    let mut results = fs::File::create(directory.join("certificates.csv")).unwrap();
    writeln!(
        results,
        "machine,domains,production_saved,production_broken,status,opt_saved,opt_broken,nodes,homes,lower_saved,lower_broken,elapsed_ns"
    )
    .unwrap();
    for line in programs.lines().skip(1) {
        let fields = line.split(',').collect::<Vec<_>>();
        let matching = graphs
            .iter()
            .enumerate()
            .filter(|(_, row)| row[..2] == fields[..2])
            .collect::<Vec<_>>();
        assert_eq!(
            matching.len(),
            1,
            "ambiguous function in {}",
            directory.display()
        );
        let (index, graph) = matching[0];
        assert!(!std::mem::replace(&mut used[index], true));
        let (problem, homes) = problem(&fields);
        trace(graph, &problem, &mut output);
        factor_graphs(graph, &problem, &mut factors);
        if fields[1] != "0" {
            continue;
        }
        let (saved, broken) = problem
            .score(&homes)
            .expect("invalid production assignment");
        let started = std::time::Instant::now();
        let answer = super::certificate::certify(&problem, &homes);
        let elapsed = started.elapsed().as_nanos();
        let proven = if let Some(cost) = answer.cost {
            assert!(answer.lower <= cost);
            assert_eq!(problem.score(&answer.homes), Some(cost));
            format!("{},{}", cost.0, cost.1)
        } else {
            ",".into()
        };
        writeln!(
            results,
            "{},{},{saved},{broken},{},{proven},{},{},{},{},{elapsed}",
            fields[0],
            problem.domains.len(),
            answer.status,
            answer.nodes,
            list(&answer.homes),
            answer.lower.0,
            answer.lower.1
        )
        .unwrap();
    }
    assert!(
        used.iter().all(|entry| *entry),
        "unprojectable graph in {}",
        directory.display()
    );
}

#[test]
#[should_panic(expected = "blank register domain")]
fn reject_blank_register_domain() {
    problem(&["1", "0", "0:0:0:", "0  0", "", "", "", ""]);
}

#[test]
fn preserve_empty_domain_ids_in_recovery_captures() {
    {
        let candidates = "- 0 - 1 -";
        let row = format!("15,10,0:0:0: 1:1:1:,{candidates},1.4,0.3,2.4,");
        let (instance, _) = problem(&row.split(',').collect::<Vec<_>>());
        assert_eq!(instance.domains, [vec![], vec![0], vec![], vec![1], vec![]]);
        assert_eq!(instance.interference, [(1, 4)]);
        assert_eq!(instance.early, [(0, 3)]);
        assert_eq!(instance.copies, [(2, 4)]);
    }
    for (candidates, count) in [("", 0), ("-", 1)] {
        let row = format!("1,0,,{candidates},,,,");
        let (instance, _) = problem(&row.split(',').collect::<Vec<_>>());
        assert_eq!(instance.domains.len(), count);
    }
}

#[test]
fn replay_allocation_capture() {
    // Identifying the ends of an induced path closes a chordless square.
    let raw = "1,0,0 1 2 3 4,0 0.1 0.1 0.1 0.1,0.1 1.2 2.3 3.4,,0.4.7,,0.2";
    let projected = "1,0,0:0:0: 1:1:1:,0 0.1 0.1 0.1,0.1 1.2 2.3 3.0,,0.2,0.1.0.1";
    let fields = raw.split(',').collect::<Vec<_>>();
    let (instance, homes) = problem(&projected.split(',').collect::<Vec<_>>());
    let mut steps = Vec::new();
    trace(&fields, &instance, &mut steps);
    let steps = String::from_utf8(steps).unwrap();
    assert_eq!(steps.lines().count(), 2);
    assert!(steps.contains("transfer,0.4.7,true,4,4,false,loss,"));
    assert!(steps.trim_end().ends_with(",0.1.2.3.4"));
    assert_eq!(
        super::certificate::certify(&instance, &homes).cost,
        Some((0, 0))
    );

    let Some(directory) = std::env::var_os("OMEGA_REPLAY_DIR") else {
        return;
    };
    let root = std::path::PathBuf::from(directory);
    let mut cases = Vec::new();
    if root.join("graphs.csv").is_file() {
        cases.push(root);
    } else {
        for entry in fs::read_dir(root).unwrap() {
            let path = entry.unwrap().path();
            for directory in [path.clone(), path.join("log")] {
                if directory.join("graphs.csv").is_file() {
                    cases.push(directory);
                }
            }
        }
    }
    assert!(!cases.is_empty());
    cases.sort();
    for directory in cases {
        println!("replay {}", directory.display());
        audit(&directory);
    }
}

#[test]
fn every_recorded_path_yields_its_induced_cycle() {
    let cases = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/allocation_research/positive/structure/losses.csv"
    ));
    for line in cases.lines().skip(1) {
        let fields = line.split(',').collect::<Vec<_>>();
        let path = numbers(fields[7]);
        let cycle = numbers(fields[8]);
        let size = path.len();
        assert!(size >= 5);
        let mut edges = (1..size)
            .map(|index| (index - 1, index))
            .collect::<Vec<_>>();
        let before = Graph::new(path.clone(), &edges);
        assert_eq!(before.lift(&cycle, path[0], path[size - 1]), path);
        edges.last_mut().unwrap().1 = 0;
        let after = Graph::new(path[..size - 1].to_vec(), &edges);
        let witness = cycle.iter().map(|&id| after.index_of(id)).collect();
        assert!(after.check(&Certificate::Hole(witness)));
    }
}

#[test]
fn captured_cost_gaps_have_legal_minimizers() {
    let fixtures = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/allocation_research/positive/structure/gaps.csv"
    ));
    // The production exchange test has a stronger contract on the original
    // fixtures. These new witnesses establish gaps still open in the study.
    let interactions = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/allocation_research/positive/structure/interaction_gaps.csv"
    ));
    for row in fixtures.lines().skip(1).chain(interactions.lines().skip(1)) {
        let fields = row.split(',').collect::<Vec<_>>();
        let (instance, production) = problem(&fields[2..10]);
        let expected = (fields[10].parse().unwrap(), fields[11].parse().unwrap());
        let optimum = numbers(fields[12]);
        assert_eq!(instance.score(&optimum), Some(expected));
        assert!(instance.score(&production).unwrap() > expected);
        let proof = super::certificate::certify(&instance, &production);
        assert_eq!(
            proof.cost,
            Some(expected),
            "{} {} {}",
            fields[0],
            fields[1],
            fields[2]
        );
        assert_eq!(instance.score(&proof.homes), Some(expected));
    }
}
