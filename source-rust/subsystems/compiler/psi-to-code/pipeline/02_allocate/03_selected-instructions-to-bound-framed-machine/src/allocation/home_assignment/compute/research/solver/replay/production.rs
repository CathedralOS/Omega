// Replay tests exercising production two-view exchanges and experimental group
// coalescing on recorded assignments without passing the independent solver's
// winner.

use super::super::super::super::{
    domain::AllocationDomain, placement, prepared_affinities::PreparedAffinities,
    prepared_conflicts::PreparedConflicts, preservation_preference::PreservationPreference,
};
use super::super::Problem;
use crate::register_mask::RegisterMask;
use register_environment::baseline_target_register_environment;
use register_homes::VirtualRegisterAllocationLegality;
use register_model::RegisterViewId;
use selected_instructions::{
    CopyAffinity, EarlyClobberConstraint, EarlyClobberUse, FunctionLiveRanges, LiveRangePoint,
    LivenessPosition, SelectedBlockId, SelectedInstructionId, VirtualInterference,
    VirtualRegisterId,
};
use semantic_vocabulary::MachineId;
use target::NativeTarget;

fn apply(problem: &Problem, incumbent: &[usize], target: NativeTarget) -> Vec<usize> {
    run(problem, incumbent, target, None, &[])
}

fn run(
    problem: &Problem,
    incumbent: &[usize],
    target: NativeTarget,
    group_budget: Option<usize>,
    depths: &[u32],
) -> Vec<usize> {
    let environment = baseline_target_register_environment(target).unwrap();
    let physical = environment.physical();
    let register = |index: usize| VirtualRegisterId(index.try_into().unwrap());
    let view = |index: usize| RegisterViewId(index.try_into().unwrap());
    let class = |index: usize| physical.model().views[problem.domains[index][0]].class;
    let leaders: Vec<_> = (0..problem.domains.len())
        .map(|index| VirtualRegisterAllocationLegality {
            virtual_register: register(index),
            class: class(index),
            spans: register_homes::LegalitySpanSlice::EMPTY,
            early_clobber_points: vec![],
            entry_transitions: vec![],
        })
        .collect();
    let domains: Vec<_> = problem
        .domains
        .iter()
        .enumerate()
        .map(|(index, choices)| AllocationDomain {
            leader: leaders[index].virtual_register,
            class: leaders[index].class,
            extra_members: vec![],
            first_point: LiveRangePoint(0),
            candidates_mask: choices
                .iter()
                .filter(|&&choice| choice < RegisterMask::CAPACITY)
                .fold(RegisterMask::EMPTY, |mask, &choice| {
                    mask | RegisterMask::bit(choice)
                }),
            candidates: choices
                .iter()
                .copied()
                .filter(|&choice| choice >= RegisterMask::CAPACITY)
                .map(view)
                .collect(),
        })
        .collect();
    let instruction = SelectedInstructionId(0);
    let ranges = FunctionLiveRanges {
        machine: MachineId::new(1).unwrap(),
        virtual_occurrences: Box::new([]),
        virtual_fixed_constraints: Box::new([]),
        virtual_fragments: Box::new([]),
        virtual_edge_connectors: Box::new([]),
        arch_actions: Box::new([]),
        arch_fragments: Box::new([]),
        arch_edge_connectors: Box::new([]),
        block_domains: vec![],
        virtual_registers: vec![],
        architectural_units: vec![],
        tied_pairs: vec![],
        edge_transfers: vec![],
        consecutive_tuples: vec![],
        interference: problem
            .interference
            .iter()
            .map(|&(left, right)| VirtualInterference {
                lower: register(left.min(right)),
                higher: register(left.max(right)),
            })
            .collect::<Vec<_>>()
            .into(),
        copy_affinities: problem
            .copies
            .iter()
            .enumerate()
            .map(|(index, &(source, destination))| CopyAffinity {
                block: SelectedBlockId(index.try_into().unwrap()),
                instruction,
                source: register(source),
                destination: register(destination),
            })
            .collect(),
        early_clobbers: problem
            .early
            .iter()
            .map(|&(definition, used)| EarlyClobberConstraint {
                block: SelectedBlockId(0),
                instruction,
                position: LivenessPosition(0),
                early_point: LiveRangePoint(0),
                def_point: LiveRangePoint(1),
                def_operand: 0,
                def_virtual_register: register(definition),
                def_class: class(definition),
                uses: vec![EarlyClobberUse {
                    operand: 1,
                    virtual_register: register(used),
                    class: class(used),
                }],
            })
            .collect(),
    };
    let identity: Vec<_> = (0..domains.len() as u32).collect();
    let copies =
        PreparedAffinities::new_weighted(domains.len(), &identity, &ranges.copy_affinities, depths);
    let conflicts =
        PreparedConflicts::new(0, &domains, &identity, &ranges, physical, &copies).unwrap();
    let preference = PreservationPreference::with_avoided_views(physical, RegisterMask::EMPTY, &[]);
    if let Some(budget) = group_budget {
        let mut colors = incumbent.iter().copied().map(view).collect::<Vec<_>>();
        placement::refine(
            &domains,
            &conflicts,
            &copies,
            &preference,
            &mut colors,
            budget,
        );
        return colors
            .into_iter()
            .map(|entry| usize::from(entry.0))
            .collect();
    }
    let mut homes: Vec<_> = incumbent.iter().map(|&index| Some(view(index))).collect();
    placement::improve(&domains, &conflicts, &mut homes, &copies, &preference);
    homes
        .into_iter()
        .map(|entry| usize::from(entry.unwrap().0))
        .collect()
}

#[test]
fn group_exchanges_reach_interaction_minima() {
    let fixtures = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/allocation_research/positive/structure/interaction_gaps.csv"
    ));
    for row in fixtures.lines().skip(1) {
        let fields = row.split(',').collect::<Vec<_>>();
        let (instance, incumbent) = super::problem(&fields[2..10]);
        let target = match fields[1] {
            "arm64" => NativeTarget::macos_arm64(),
            "x64" => NativeTarget::windows_x64(),
            _ => panic!("unknown capture target"),
        };
        let expected = (fields[10].parse().unwrap(), fields[11].parse().unwrap());
        let result = run(&instance, &incumbent, target, Some(8192), &[]);
        assert_eq!(
            instance.score(&result),
            Some(expected),
            "{} {}",
            fields[0],
            fields[1]
        );
        // Exhaustion may preserve an earlier improvement. Never expose
        // a partial group or a pending displacement.
        for budget in [0, 1, 32, 64, 128, 512, 1024] {
            let partial = run(&instance, &incumbent, target, Some(budget), &[]);
            let score = instance.score(&partial).expect("invalid partial move");
            let original = instance.score(&incumbent).unwrap();
            assert!(score.0 <= original.0 && score.1 <= original.1);
            if budget == 0 {
                assert_eq!(partial, incumbent);
            }
        }
    }
}

#[test]
fn group_preserves_loop_matches_when_cold_edges_outnumber_them() {
    let target = NativeTarget::windows_x64();
    let environment = baseline_target_register_environment(target).unwrap();
    let [first, second] = ["rax", "rcx"].map(|name| {
        usize::from(
            environment
                .physical()
                .model()
                .view_named(name)
                .unwrap()
                .id
                .0,
        )
    });
    let problem = Problem {
        views: Vec::new(),
        domains: vec![vec![first, second], vec![first], vec![second]],
        interference: vec![],
        early: vec![],
        copies: vec![(0, 1), (0, 2), (0, 2)],
    };
    let original = [first, first, second];
    assert_eq!(
        run(&problem, &original, target, Some(8192), &[]),
        [second, first, second]
    );
    assert_eq!(
        run(&problem, &original, target, Some(8192), &[4, 0, 0]),
        original
    );
}

// Archived application traces carry candidates and conflicts but omit loop
// depths. Score the new assignments with the capture's independent unit model.
#[test]
fn replay_application_groups() {
    let Some(path) = std::env::var_os("OMEGA_GROUP_REPLAY") else {
        return;
    };
    let mut cases = Vec::new();
    for entry in std::fs::read_dir(path).unwrap() {
        let directory = entry.unwrap().path();
        let name = directory.file_name().unwrap().to_str().unwrap();
        if name.starts_with("app-") && name.ends_with("-fixed") {
            cases.push(directory);
        }
    }
    cases.sort();
    let mut checked = 0;
    let mut gains = 0;
    let mut saved = 0;
    for directory in cases {
        let name = directory.file_name().unwrap().to_str().unwrap();
        let target = if name.ends_with("-x64-fixed") {
            NativeTarget::windows_x64()
        } else {
            assert!(name.ends_with("-arm64-fixed"));
            NativeTarget::macos_arm64()
        };
        let problems = std::fs::read_to_string(directory.join("problems.csv")).unwrap();
        for row in problems.lines().skip(1) {
            let fields = row.split(',').collect::<Vec<_>>();
            if fields[1] != "0" {
                continue;
            }
            let (problem, original) = super::problem(&fields);
            let before = problem.score(&original).unwrap();
            let result = run(&problem, &original, target, Some(8192), &[]);
            let after = problem.score(&result).unwrap();
            assert!(
                after.0 <= before.0 && after.1 <= before.1,
                "{name} {}",
                fields[0]
            );
            checked += 1;
            if after != before {
                eprintln!("group {name} {} {before:?} -> {after:?}", fields[0]);
                gains += 1;
                saved += before.1 - after.1;
            }
        }
    }
    assert!(checked > 0);
    eprintln!("group assignments {checked}, improved {gains}, additional matches {saved}");
}

#[test]
fn exchanges_close_recorded_gaps_with_unit_weights() {
    let fixtures = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/allocation_research/positive/structure/gaps.csv"
    ));
    for row in fixtures.lines().skip(1) {
        let fields = row.split(',').collect::<Vec<_>>();
        let (instance, production) = super::problem(&fields[2..10]);
        let target = match fields[1] {
            "arm64" => NativeTarget::macos_arm64(),
            "x64" => NativeTarget::windows_x64(),
            _ => panic!("unknown capture target"),
        };
        let result = apply(&instance, &production, target);
        let expected = (fields[10].parse().unwrap(), fields[11].parse().unwrap());
        assert_eq!(
            instance.score(&result),
            Some(expected),
            "{} {} {}",
            fields[0],
            fields[1],
            fields[2]
        );
    }
}

#[test]
fn late_exchange_releases_an_earlier_copy_target() {
    let target = NativeTarget::windows_x64();
    let environment = baseline_target_register_environment(target).unwrap();
    let [first, second, third] = ["rax", "rcx", "rdx"].map(|name| {
        usize::from(
            environment
                .physical()
                .model()
                .view_named(name)
                .unwrap()
                .id
                .0,
        )
    });
    // The first copy cannot displace domain 2 into rcx. Only the later
    // copy moves it into rdx, making the first copy possible on a rescan.
    let problem = Problem {
        views: Vec::new(),
        domains: vec![
            vec![first, second],
            vec![first],
            vec![first, third],
            vec![third],
        ],
        interference: vec![(0, 2)],
        early: vec![],
        copies: vec![(0, 1), (2, 3)],
    };
    assert_eq!(
        apply(&problem, &[second, first, first, third], target),
        [first, first, third, third]
    );
}

#[test]
fn blocked_exchange_rolls_back_when_a_follower_would_clobber_an_alias() {
    let target = NativeTarget::windows_x64();
    let environment = baseline_target_register_environment(target).unwrap();
    let [wanted, current, alias] = ["rax", "rcx", "eax"].map(|name| {
        usize::from(
            environment
                .physical()
                .model()
                .view_named(name)
                .unwrap()
                .id
                .0,
        )
    });
    let mut problem = Problem {
        views: Vec::new(),
        domains: vec![
            vec![wanted, current],
            vec![wanted],
            vec![wanted, current],
            vec![alias],
        ],
        interference: vec![],
        early: vec![(2, 3)],
        copies: vec![(0, 1), (0, 2)],
    };
    let incumbent = [current, wanted, current, alias];
    assert_eq!(apply(&problem, &incumbent, target), incumbent);
    assert_eq!(
        run(&problem, &incumbent, target, Some(8192), &[]),
        incumbent
    );
    problem.early.clear();
    assert_eq!(
        run(&problem, &incumbent, target, Some(8192), &[]),
        [wanted, wanted, wanted, alias]
    );
    assert_eq!(
        apply(&problem, &incumbent, target),
        [wanted, wanted, wanted, alias]
    );
}
