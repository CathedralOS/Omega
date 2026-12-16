//! Capture real attempts separately from final admitted functions. Reconstruct
//! equality components independently from the selected ties and edge transfers.
//! Only legality and the frozen call-clobber summary are trusted inputs.
mod graph;
mod solver;

use super::{RegisterHomeError, ipra, placement};
use register_homes::{FunctionAllocationLegality, FunctionRegisterHomes};
use register_model::{RegisterUnitId, ValidatedPhysicalRegisterModel};
use selected_instructions::{FunctionLiveRanges, SelectedFunction, VirtualRegisterId};
use solver::{Problem, View};

#[allow(clippy::too_many_arguments)]
pub(crate) fn compute_function_with_avoided_views(
    function: usize,
    legality: &FunctionAllocationLegality,
    ranges: &FunctionLiveRanges,
    selected: Option<&SelectedFunction>,
    physical: &ValidatedPhysicalRegisterModel,
    avoid_mask: u128,
    avoid_views: &[bool],
    pressure: Option<&mut Vec<RegisterHomeError>>,
) -> Result<FunctionRegisterHomes, RegisterHomeError> {
    let mut scratch = placement::PlacementScratch::default();
    compute_function_with_avoided_views_and_scratch(
        function,
        legality,
        ranges,
        selected,
        physical,
        avoid_mask,
        avoid_views,
        pressure,
        &mut scratch,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn compute_function_with_avoided_views_and_scratch(
    function: usize,
    legality: &FunctionAllocationLegality,
    ranges: &FunctionLiveRanges,
    selected: Option<&SelectedFunction>,
    physical: &ValidatedPhysicalRegisterModel,
    avoid_mask: u128,
    avoid_views: &[bool],
    pressure: Option<&mut Vec<RegisterHomeError>>,
    scratch: &mut placement::PlacementScratch,
) -> Result<FunctionRegisterHomes, RegisterHomeError> {
    let result = placement::compute_function_with_avoided_views_and_scratch(
        function,
        legality,
        ranges,
        selected,
        physical,
        avoid_mask,
        avoid_views,
        pressure,
        scratch,
    );
    if crate::measurements::enabled() {
        use std::sync::atomic::{AtomicU64, Ordering};
        static NEXT_ATTEMPT: AtomicU64 = AtomicU64::new(1);
        let attempt = NEXT_ATTEMPT.fetch_add(1, Ordering::Relaxed);
        if std::env::var_os("OMEGA_RECOVERY_TRACE").is_some() {
            eprintln!(
                "recovery attempt={attempt} machine={} error={:?}",
                ranges.machine.get(),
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
            &format!("{},{status},{attempt}", ranges.machine.get()),
        );
        if matches!(result, Err(RegisterHomeError::NoCompatibleHome { .. })) {
            // No ABI at this call site. Only zero-spill feasibility is meaningful.
            observe(attempt, legality, ranges, physical, &[], None);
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
        let refined = context.as_ref().map(|ctx| {
            ipra::refine_caller_legality(function, legality, ranges, physical, ctx, &summaries)
        });
        observe(
            0,
            refined.as_deref().unwrap_or(legality),
            ranges,
            physical,
            &facts.preservation.callee_saved_units,
            Some(homes),
        );
        if entry.ipra_eligible
            && let Some(ctx) = &context
        {
            summaries.record_function(function, homes, physical, ctx);
        }
    }
}

fn observe(
    attempt: u64,
    legality: &FunctionAllocationLegality,
    ranges: &FunctionLiveRanges,
    physical: &ValidatedPhysicalRegisterModel,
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
    graph::record(attempt, legality, ranges);
    let (count, report) = match project(legality, ranges, physical, saved, homes) {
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

fn project(
    legality: &FunctionAllocationLegality,
    ranges: &FunctionLiveRanges,
    physical: &ValidatedPhysicalRegisterModel,
    saved: &[RegisterUnitId],
    homes: Option<&FunctionRegisterHomes>,
) -> Option<(Problem, Option<Vec<usize>>)> {
    if !ranges.consecutive_tuples.is_empty()
        || legality
            .virtual_registers
            .iter()
            .any(|register| !register.entry_transitions.is_empty())
    {
        return None;
    }
    let extent = legality
        .virtual_registers
        .iter()
        .map(|row| row.virtual_register.0 as usize + 1)
        .max()
        .unwrap_or_default();
    let mut links = vec![Vec::new(); extent];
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
        links.get_mut(left.0 as usize)?.push(right.0 as usize);
        links.get_mut(right.0 as usize)?.push(left.0 as usize);
    }
    let mut mapping = vec![None; extent];
    let mut expected = vec![None; extent];
    let mut domains: Vec<Vec<usize>> = Vec::new();
    for row in &legality.virtual_registers {
        let index = row.virtual_register.0 as usize;
        let Some(first) = row.spans.first() else {
            if !links[index].is_empty() {
                return None;
            }
            continue;
        };
        expected[index] = Some(row.class);
        let domain = match mapping[index] {
            Some(existing) => existing,
            None => {
                let domain = domains.len();
                domains.push(
                    first
                        .candidates
                        .iter()
                        .map(|view| view.0 as usize)
                        .collect(),
                );
                let mut stack = vec![index];
                while let Some(member) = stack.pop() {
                    if mapping[member].is_none() {
                        mapping[member] = Some(domain);
                        stack.extend_from_slice(&links[member]);
                    }
                }
                domain
            }
        };
        domains[domain].retain(|&candidate| {
            let view = register_model::RegisterViewId(candidate as u16);
            row.spans.iter().all(|span| span.candidates.contains(&view))
                && row
                    .early_clobber_points
                    .iter()
                    .all(|point| point.candidates.contains(&view))
        });
    }
    let lookup = |id: VirtualRegisterId| mapping.get(id.0 as usize).copied().flatten();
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
    for copy in &ranges.copy_affinities {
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
