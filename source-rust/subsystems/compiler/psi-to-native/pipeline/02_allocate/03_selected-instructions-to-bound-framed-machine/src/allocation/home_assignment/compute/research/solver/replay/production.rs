//! Run only the new production pass on phase two's original domain assignments.
//! The solver scores the result independently, without supplying its winner.
use super::super::super::super::{
    domain::AllocationDomain, placement, prepared_affinities::PreparedAffinities,
    prepared_conflicts::PreparedConflicts, preservation_preference::PreservationPreference,
};
use super::super::Problem;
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
    let environment = baseline_target_register_environment(target).unwrap();
    let physical = environment.physical();
    let register = |index: usize| VirtualRegisterId(index.try_into().unwrap());
    let view = |index: usize| RegisterViewId(index.try_into().unwrap());
    let class = |index: usize| physical.model().views[problem.domains[index][0]].class;
    let leaders: Vec<_> = (0..problem.domains.len())
        .map(|index| VirtualRegisterAllocationLegality {
            virtual_register: register(index),
            class: class(index),
            spans: vec![],
            early_clobber_points: vec![],
            entry_transitions: vec![],
        })
        .collect();
    let domains: Vec<_> = problem
        .domains
        .iter()
        .enumerate()
        .map(|(index, choices)| AllocationDomain {
            leader_member: &leaders[index],
            extra_members: vec![],
            first_point: LiveRangePoint(0),
            candidates_mask: choices
                .iter()
                .fold(0u128, |mask, &choice| mask | (1u128 << choice)),
            candidates: vec![],
        })
        .collect();
    let block = SelectedBlockId(0);
    let instruction = SelectedInstructionId(0);
    let ranges = FunctionLiveRanges {
        machine: MachineId::new(1).unwrap(),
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
            .map(|&(source, destination)| CopyAffinity {
                block,
                instruction,
                source: register(source),
                destination: register(destination),
            })
            .collect(),
        early_clobbers: problem
            .early
            .iter()
            .map(|&(definition, used)| EarlyClobberConstraint {
                block,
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
    let copies = PreparedAffinities::new(domains.len(), &identity, &ranges.copy_affinities);
    let conflicts =
        PreparedConflicts::new(0, &domains, &identity, &ranges, physical, &copies).unwrap();
    let preference = PreservationPreference::with_avoided_views(physical, 0, &[]);
    let mut homes: Vec<_> = incumbent.iter().map(|&index| Some(view(index))).collect();
    placement::improve(&domains, &conflicts, &mut homes, &copies, &preference);
    homes
        .into_iter()
        .map(|entry| usize::from(entry.unwrap().0))
        .collect()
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
    problem.early.clear();
    assert_eq!(
        apply(&problem, &incumbent, target),
        [wanted, wanted, wanted, alias]
    );
}
