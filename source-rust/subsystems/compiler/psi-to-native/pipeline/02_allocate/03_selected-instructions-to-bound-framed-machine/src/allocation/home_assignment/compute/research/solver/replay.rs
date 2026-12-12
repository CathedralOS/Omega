//! Offline audit of one capture at a time. Do not rely on line ordering across
//! files. Refuse ambiguous body-local IDs instead of joining unrelated functions.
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

fn problem(fields: &[&str]) -> (Problem, Vec<usize>) {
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
        domains: fields[3].split_whitespace().map(numbers).collect(),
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
    let position = |id| vertices.iter().position(|&entry| entry == id).unwrap();
    let links = fields[5]
        .split_whitespace()
        .map(|pair| ("tie", pair))
        .chain(fields[6].split_whitespace().map(|pair| ("transfer", pair)));
    let mut previous = None;
    let mut preceding: Option<Graph> = None;
    for (step, (kind, link)) in std::iter::once(("original", "")).chain(links).enumerate() {
        let mut merge = None;
        if step > 0 {
            let [left, right, _site] = numbers(link).try_into().unwrap();
            let (leader, removed) = (roots[position(left)], roots[position(right)]);
            if leader != removed {
                merge = Some((leader, removed));
                for root in &mut roots {
                    if *root == removed {
                        *root = leader;
                    }
                }
            }
        }
        let mut ids = Vec::new();
        let mapping: Vec<_> = roots
            .iter()
            .map(|&root| {
                if let Some(index) = ids.iter().position(|&entry| entry == root) {
                    index
                } else {
                    ids.push(root);
                    ids.len() - 1
                }
            })
            .collect();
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
    let mut results = fs::File::create(directory.join("certificates.csv")).unwrap();
    writeln!(
        results,
        "machine,domains,production_saved,production_broken,status,opt_saved,opt_broken,nodes,homes"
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
        if fields[1] != "0" {
            continue;
        }
        let (saved, broken) = problem
            .score(&homes)
            .expect("invalid production assignment");
        let answer = super::certificate::certify(&problem, &homes);
        let proven = if let Some(cost) = answer.cost {
            assert_eq!(problem.score(&answer.homes), Some(cost));
            format!("{},{}", cost.0, cost.1)
        } else {
            ",".into()
        };
        writeln!(
            results,
            "{},{},{saved},{broken},{},{proven},{},{}",
            fields[0],
            problem.domains.len(),
            answer.status,
            answer.nodes,
            list(&answer.homes)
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
#[ignore = "requires OMEGA_REPLAY_DIR with independent capture directories"]
fn replay_allocation_capture() {
    let root = std::path::PathBuf::from(std::env::var_os("OMEGA_REPLAY_DIR").unwrap());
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
