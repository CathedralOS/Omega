// Research-only allocation capture and optimality-comparison harness
// (`feature = "allocation-research"`).
//
// Wraps `placement::compute_function_with_avoided_views_and_scratch` so every
// live allocation attempt is logged to `attempts.csv`, failed pressure
// attempts are recorded to `failures.csv`, and final admitted allocations are
// re-projected via `capture` into `homes.csv`, `problems.csv`, and
// `witnesses.csv`. Equality components are reconstructed independently from
// `tied_pairs` and `edge_transfers` using a flat CSR DFS so the independent
// solver in `solver/` never trusts allocator-internal domain grouping.

// Scope boundary: this module only observes and serializes numeric allocation
// problems and solver reports; it never modifies the production placement
// result or feeds solver outputs back into code generation.

mod graph;
mod solver;

use super::{RegisterHomeError, ipra, placement};
use register_homes::{FunctionAllocationLegality, FunctionRegisterHomes};
use register_model::{RegisterUnitId, ValidatedPhysicalRegisterModel};
use selected_instructions::{FunctionLiveRanges, VirtualRegisterId};
use solver::{Problem, View};

pub(crate) fn compute_function_with_avoided_views(
    inputs: placement::PlacementInputs<'_>,
    pressure: Option<&mut Vec<RegisterHomeError>>,
) -> Result<FunctionRegisterHomes, RegisterHomeError> {
    let mut scratch = placement::PlacementScratch::default();
    compute_function_with_avoided_views_and_scratch(inputs, pressure, &mut scratch)
}

pub(crate) fn compute_function_with_avoided_views_and_scratch(
    inputs: placement::PlacementInputs<'_>,
    pressure: Option<&mut Vec<RegisterHomeError>>,
    scratch: &mut placement::PlacementScratch,
) -> Result<FunctionRegisterHomes, RegisterHomeError> {
    let result =
        placement::compute_function_with_avoided_views_and_scratch(inputs, pressure, scratch);
    if crate::measurements::enabled() {
        use std::sync::atomic::{AtomicU64, Ordering};
        static NEXT_ATTEMPT: AtomicU64 = AtomicU64::new(1);
        let attempt = NEXT_ATTEMPT.fetch_add(1, Ordering::Relaxed);
        if std::env::var_os("OMEGA_RECOVERY_TRACE").is_some() {
            eprintln!(
                "recovery attempt={attempt} machine={} error={:?}",
                inputs.ranges.machine.get(),
                result.as_ref().err()
            );
        }
        let status = match &result {
            Ok(_) => "assigned",
            Err(RegisterHomeError::NoCompatibleHome { .. }) => "pressure",
            Err(_) => "other",
        };
        crate::record(
            "attempts.csv",
            "machine,status,attempt",
            &format!("{},{status},{attempt}", inputs.ranges.machine.get()),
        );
        if matches!(result, Err(RegisterHomeError::NoCompatibleHome { .. })) {
            // No ABI at this call site. Only zero-spill feasibility is meaningful.
            observe(
                attempt,
                inputs.legality,
                inputs.ranges,
                inputs.physical,
                inputs.selected,
                &[],
                None,
            );
        }
    }
    result
}

pub(crate) fn capture(retained: &crate::RetainedAllocation) {
    let facts = retained.facts();
    let physical = facts.environment.physical();
    let selected = facts.ranges.selected.as_ref();
    let context = (selected.functions.len() >= 2)
        .then(|| {
            ipra::IpraContext::for_environment(
                facts.environment,
                facts.legality.allocator_availability,
            )
        })
        .flatten();
    let mut summaries = ipra::IpraClobberTable::default();
    for entry in ipra::CallGraphOrder::compute(selected).entries {
        let index = entry.index;
        let function = &selected.functions[index];
        let homes = &facts.homes.functions[index];
        let ranges = &facts.ranges.functions[index];
        let legality = &facts.legality.functions[index];
        let refined = context.as_ref().map(|ipra_context| {
            ipra::refine_caller_legality(
                function,
                legality,
                ranges,
                physical,
                ipra_context,
                &summaries,
            )
        });
        observe(
            0,
            refined.as_deref().unwrap_or(legality),
            ranges,
            physical,
            Some(function),
            &facts.preservation.callee_saved_units,
            Some(homes),
        );
        if entry.ipra_eligible
            && let Some(ipra_context) = &context
        {
            summaries.record_function(
                function,
                homes,
                physical,
                ipra_context,
                selected.uses_private_windows_x64(function.machine),
            );
        }
    }
}

fn observe(
    attempt: u64,
    legality: &FunctionAllocationLegality,
    ranges: &FunctionLiveRanges,
    physical: &ValidatedPhysicalRegisterModel,
    selected: Option<&selected_instructions::SelectedFunction>,
    saved: &[RegisterUnitId],
    homes: Option<&FunctionRegisterHomes>,
) {
    let mut events = Vec::new();
    let mut total = 0u64;
    let mut longest = 0u64;
    let mut fixed = 0;
    for register in &ranges.virtual_registers {
        fixed += register.fixed_constraints.len();
        let mut length = 0u64;
        for fragment in &register.fragments {
            events.push((fragment.block, fragment.start, 1i64));
            events.push((fragment.block, fragment.end, -1));
            length += u64::from(fragment.end.0 - fragment.start.0);
        }
        total += length;
        longest = longest.max(length);
    }
    events.sort_unstable();
    let mut live = 0;
    let mut peak = 0;
    for (_, _, change) in events {
        live += change;
        peak = peak.max(live);
    }
    let machine = ranges.machine.get();
    use crate::allocation::assignment::runtime_spill::recovery::{
        LoopTopologyScratch, compute_loop_depths_into,
    };
    let mut topology = LoopTopologyScratch::default();
    if !ranges.copy_affinities.is_empty() {
        compute_loop_depths_into(ranges, selected, &mut topology);
    }
    graph::record(attempt, legality, ranges, &topology.depths);
    let (count, report) = match project(legality, ranges, physical, saved, homes, &topology.depths)
    {
        Some((problem, assignment)) => {
            witness(
                "problems.csv",
                machine,
                attempt,
                &problem,
                assignment.as_deref(),
            );
            let report = solver::report(&problem, assignment.as_deref());
            let fields = report.split(',').collect::<Vec<_>>();
            if fields[3] == "optimal" && (fields[0] != "valid" || fields[1..3] != fields[4..6]) {
                witness(
                    "witnesses.csv",
                    machine,
                    attempt,
                    &problem,
                    assignment.as_deref(),
                );
            }
            (problem.domains.len().to_string(), report)
        }
        None => (String::new(), "unsupported,,,unsupported,,,0,,,".to_owned()),
    };
    crate::record(
        if attempt == 0 {
            "homes.csv"
        } else {
            "failures.csv"
        },
        &format!(
            "machine,attempt,virtuals,domains,peak,live_points,longest,fixed,ties,transfers,early,affinities,edges,{}",
            solver::HEADER
        ),
        &format!(
            "{machine},{attempt},{},{count},{peak},{total},{longest},{fixed},{},{},{},{},{},{report}",
            ranges.virtual_registers.len(),
            ranges.tied_pairs.len(),
            ranges.edge_transfers.len(),
            ranges.early_clobbers.len(),
            ranges.copy_affinities.len(),
            ranges.interference.len()
        ),
    );
}

// Repeated unit penalties preserve the capture and certificate formats.
// Both sides of the equality projection must see the same multiplicities.
fn weighted_copies<'a>(
    ranges: &'a FunctionLiveRanges,
    depths: &'a [u32],
) -> impl Iterator<Item = &'a selected_instructions::CopyAffinity> {
    ranges.copy_affinities.iter().flat_map(|copy| {
        std::iter::repeat_n(
            copy,
            usize::from(super::prepared_affinities::copy_weight(copy, depths)),
        )
    })
}

fn project(
    legality: &FunctionAllocationLegality,
    ranges: &FunctionLiveRanges,
    physical: &ValidatedPhysicalRegisterModel,
    saved: &[RegisterUnitId],
    homes: Option<&FunctionRegisterHomes>,
    depths: &[u32],
) -> Option<(Problem, Option<Vec<usize>>)> {
    if !ranges.consecutive_tuples.is_empty()
        || legality
            .virtual_registers
            .iter()
            .any(|register| !register.entry_transitions.is_empty())
    {
        return None;
    }
    const UNMAPPED_DOMAIN: u32 = u32::MAX;
    let extent = legality
        .virtual_registers
        .iter()
        .map(|row| row.virtual_register.0 as usize + 1)
        .max()
        .unwrap_or_default();
    let mut link_offsets = vec![0u32; extent + 1];
    for (left, right) in ranges
        .tied_pairs
        .iter()
        .map(|tie| (tie.use_virtual_register, tie.def_virtual_register))
        .chain(
            ranges
                .edge_transfers
                .iter()
                .map(|edge| (edge.argument, edge.parameter)),
        )
    {
        let left_index = left.0 as usize;
        let right_index = right.0 as usize;
        if left_index >= extent || right_index >= extent {
            return None;
        }
        link_offsets[left_index + 1] += 1;
        link_offsets[right_index + 1] += 1;
    }
    let mut running = 0u32;
    for slot in 0..extent {
        let degree = link_offsets[slot + 1];
        link_offsets[slot + 1] = running;
        running += degree;
    }
    let mut link_neighbors = vec![0u32; running as usize];
    for (left, right) in ranges
        .tied_pairs
        .iter()
        .map(|tie| (tie.use_virtual_register, tie.def_virtual_register))
        .chain(
            ranges
                .edge_transfers
                .iter()
                .map(|edge| (edge.argument, edge.parameter)),
        )
    {
        let left_index = left.0 as usize;
        let right_index = right.0 as usize;
        let left_pos = link_offsets[left_index + 1] as usize;
        link_neighbors[left_pos] = right.0;
        link_offsets[left_index + 1] += 1;
        let right_pos = link_offsets[right_index + 1] as usize;
        link_neighbors[right_pos] = left.0;
        link_offsets[right_index + 1] += 1;
    }
    let mut mapping = vec![UNMAPPED_DOMAIN; extent];
    let mut expected = vec![None; extent];
    let mut domains: Vec<Vec<usize>> = Vec::new();
    let mut stack: Vec<u32> = Vec::new();
    for row in &legality.virtual_registers {
        let index = row.virtual_register.0 as usize;
        let row_spans = legality.spans(row);
        let Some(first) = row_spans.first() else {
            if link_offsets[index] != link_offsets[index + 1] {
                return None;
            }
            continue;
        };
        expected[index] = Some(row.class);
        let domain = if mapping[index] != UNMAPPED_DOMAIN {
            mapping[index] as usize
        } else {
            let domain = domains.len();
            let domain_u32 = domain as u32;
            domains.push(
                legality
                    .span_candidates(first)
                    .iter()
                    .map(|view| view.0 as usize)
                    .collect(),
            );
            stack.clear();
            stack.push(row.virtual_register.0);
            while let Some(member_u32) = stack.pop() {
                let member = member_u32 as usize;
                if mapping[member] == UNMAPPED_DOMAIN {
                    mapping[member] = domain_u32;
                    let start = link_offsets[member] as usize;
                    let end = link_offsets[member + 1] as usize;
                    stack.extend_from_slice(&link_neighbors[start..end]);
                }
            }
            domain
        };
        domains[domain].retain(|&candidate| {
            let view = register_model::RegisterViewId(candidate as u16);
            row_spans
                .iter()
                .all(|span| legality.span_candidates(span).contains(&view))
                && row
                    .early_clobber_points
                    .iter()
                    .all(|point| point.candidates.contains(&view))
        });
    }
    let lookup = |id: VirtualRegisterId| {
        mapping
            .get(id.0 as usize)
            .copied()
            .filter(|&domain| domain != UNMAPPED_DOMAIN)
            .map(|domain| domain as usize)
    };
    let mut problem = Problem {
        views: physical
            .model()
            .views
            .iter()
            .map(|view| View {
                read: view.units.iter().map(|unit| unit.0).collect(),
                write: view.write_units.iter().map(|unit| unit.0).collect(),
                saved: view
                    .write_units
                    .iter()
                    .filter(|unit| saved.contains(unit))
                    .map(|unit| unit.0)
                    .collect(),
            })
            .collect(),
        domains,
        interference: Vec::new(),
        early: Vec::new(),
        copies: Vec::new(),
    };
    for edge in &ranges.interference {
        problem
            .interference
            .push((lookup(edge.lower)?, lookup(edge.higher)?));
    }
    for event in &ranges.early_clobbers {
        let definition = lookup(event.def_virtual_register)?;
        for operand in &event.uses {
            let used = lookup(operand.virtual_register)?;
            if definition == used {
                return None;
            }
            problem.early.push((definition, used));
        }
    }
    for copy in weighted_copies(ranges, depths) {
        problem
            .copies
            .push((lookup(copy.source)?, lookup(copy.destination)?));
    }
    let assigned = if let Some(homes) = homes {
        let mut views = vec![usize::MAX; problem.domains.len()];
        for assignment in &homes.assignments {
            let domain = lookup(assignment.virtual_register)?;
            if expected[assignment.virtual_register.0 as usize].take() != Some(assignment.class) {
                return None;
            }
            let view = assignment.view.0 as usize;
            if views[domain] != usize::MAX && views[domain] != view {
                return None;
            }
            views[domain] = view;
        }
        if expected.iter().any(Option::is_some) {
            return None;
        }
        Some(views)
    } else {
        None
    };
    Some((problem, assigned))
}

// Numeric replay inputs only. Each row contains the full referenced view table.
fn witness(
    file: &str,
    machine: u64,
    attempt: u64,
    problem: &Problem,
    assignment: Option<&[usize]>,
) {
    fn list(values: &[impl ToString]) -> String {
        values
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join(".")
    }
    let pairs = |edges: &[(usize, usize)]| {
        edges
            .iter()
            .map(|(left, right)| format!("{left}.{right}"))
            .collect::<Vec<_>>()
            .join(" ")
    };
    let mut used = problem
        .domains
        .iter()
        .flatten()
        .copied()
        .collect::<Vec<_>>();
    used.sort_unstable();
    used.dedup();
    let views = used
        .into_iter()
        .map(|index| {
            let view = &problem.views[index];
            format!(
                "{index}:{}:{}:{}",
                list(&view.read),
                list(&view.write),
                list(&view.saved)
            )
        })
        .collect::<Vec<_>>()
        .join(" ");
    let candidates = problem
        .domains
        .iter()
        // Match graphs.csv. Blank fields cannot distinguish no domains
        // from one domain with no usable register.
        .map(|domain| {
            if domain.is_empty() {
                "-".to_owned()
            } else {
                list(domain)
            }
        })
        .collect::<Vec<_>>()
        .join(" ");
    crate::record(
        file,
        "machine,attempt,views,candidates,edges,early,copies,homes",
        &format!(
            "{machine},{attempt},{views},{candidates},{},{},{},{}",
            pairs(&problem.interference),
            pairs(&problem.early),
            pairs(&problem.copies),
            list(assignment.unwrap_or_default())
        ),
    );
}

#[cfg(test)]
mod tests {
    use super::*;
    use register_environment::baseline_target_register_environment;
    use register_homes::{
        VirtualLegalitySpan, VirtualRegisterAllocationLegality, VirtualRegisterHome,
    };
    use selected_instructions::{
        CopyAffinity, DistinctUseDefTie, EdgeRegisterTransfer, LiveRangePoint, LivenessPosition,
        SelectedBlockId, SelectedInstructionId, VirtualInterference,
    };
    use semantic_vocabulary::{EdgeId, MachineId};
    use std::sync::Arc;
    use target::NativeTarget;

    #[test]
    fn project_csr_chains_64_vregs_and_fails_closed() {
        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let physical = env.physical();
        let class = physical.model().views[0].class;
        let views: Vec<_> = physical
            .model()
            .views
            .iter()
            .filter(|view| view.class == class)
            .take(4)
            .map(|view| view.id)
            .collect();
        let machine = MachineId::new(1).unwrap();
        let full_cands: Arc<[_]> = views.clone().into();
        let narrow_cands: Arc<[_]> = vec![views[1], views[2]].into();

        // 64 virtual registers split into 4 equal-size components (0..16, 16..32, 32..48, 48..64)
        // using alternating tied pairs and block-edge transfers.
        let legality = FunctionAllocationLegality::from_register_spans(
            machine,
            (0..64u32).map(|id| {
                (
                    VirtualRegisterId(id),
                    class,
                    vec![(
                        SelectedBlockId(0),
                        LiveRangePoint(0),
                        LiveRangePoint(2),
                        if id == 15 {
                            Arc::clone(&narrow_cands)
                        } else {
                            Arc::clone(&full_cands)
                        },
                    )],
                    Vec::new(),
                    Vec::new(),
                )
            }),
        );

        let mut tied_pairs = Vec::new();
        let mut edge_transfers = Vec::new();
        for comp in 0..4u32 {
            let base = comp * 16;
            for step in 0..15u32 {
                let left = VirtualRegisterId(base + step);
                let right = VirtualRegisterId(base + step + 1);
                if step % 2 == 0 {
                    tied_pairs.push(DistinctUseDefTie {
                        block: SelectedBlockId(0),
                        position: LivenessPosition(step),
                        instruction: SelectedInstructionId(step),
                        use_operand: 0,
                        use_virtual_register: left,
                        use_point: LiveRangePoint(0),
                        def_operand: 1,
                        def_virtual_register: right,
                        def_point: LiveRangePoint(1),
                        class,
                    });
                } else {
                    edge_transfers.push(EdgeRegisterTransfer {
                        source: SelectedBlockId(0),
                        target: SelectedBlockId(1),
                        psi_edge: EdgeId::new(1).unwrap(),
                        argument: left,
                        parameter: right,
                        class,
                    });
                }
            }
        }
        let ranges = FunctionLiveRanges {
            machine,
            block_domains: Vec::new(),
            virtual_registers: Vec::new(),
            tied_pairs,
            edge_transfers,
            copy_affinities: vec![CopyAffinity {
                block: SelectedBlockId(0),
                instruction: SelectedInstructionId(0),
                source: VirtualRegisterId(0),
                destination: VirtualRegisterId(16),
            }],
            consecutive_tuples: Vec::new(),
            early_clobbers: Vec::new(),
            architectural_units: Vec::new(),
            interference: vec![VirtualInterference {
                lower: VirtualRegisterId(15),
                higher: VirtualRegisterId(32),
            }]
            .into(),
        };
        let homes = FunctionRegisterHomes {
            machine,
            assignments: (0..64u32)
                .map(|id| VirtualRegisterHome {
                    virtual_register: VirtualRegisterId(id),
                    class,
                    view: views[(id / 16) as usize],
                })
                .collect(),
        };

        let (problem, assigned) = project(&legality, &ranges, physical, &[], Some(&homes), &[])
            .expect("valid projection");
        assert_eq!(problem.domains.len(), 4);
        assert_eq!(
            problem.domains[0],
            vec![views[1].0 as usize, views[2].0 as usize]
        );
        assert_eq!(problem.interference, vec![(0, 2)]);
        assert_eq!(problem.copies, vec![(0, 1)]);
        let (weighted, _) = project(&legality, &ranges, physical, &[], Some(&homes), &[2]).unwrap();
        assert_eq!(weighted.copies, vec![(0, 1); 4]);
        assert_eq!(
            assigned,
            Some(views.iter().map(|view| view.0 as usize).collect())
        );

        // Negative twin 1: conflicting home views within the same equality component.
        let mut conflicting_homes = homes;
        conflicting_homes.assignments[1].view = views[3];
        assert!(
            project(
                &legality,
                &ranges,
                physical,
                &[],
                Some(&conflicting_homes),
                &[]
            )
            .is_none()
        );

        // Negative twin 2: empty-span virtual register referenced by a tie fails closed.
        let mut empty_tied_legality = legality;
        empty_tied_legality.virtual_registers[0].spans = register_homes::LegalitySpanSlice::EMPTY;
        assert!(project(&empty_tied_legality, &ranges, physical, &[], None, &[]).is_none());
    }
}
