// Dispatches per-machine checking across the active worker budget in ranked
// batches while preserving deterministic lowest-ID refusal and
// identity-order output.

#[cfg(test)]
use arena::IdTable;
use semantic_vocabulary::MachineId;
use std::sync::atomic::{AtomicU64, Ordering};
use terminal_check_tables::{Checked, Construct, MachineTables, RefusalReason};
use worker_budget::prelude::*;

#[cfg(test)]
pub(crate) fn check<T: Send>(
    tables: &mut IdTable<MachineId, MachineTables>,
    activity: &mut crate::ProofSearchActivity,
    check: impl Fn(MachineId, &mut MachineTables, &mut crate::ProofSearchActivity) -> Checked<T> + Sync,
) -> Checked<IdTable<MachineId, T>> {
    check_with_formed(
        tables,
        None,
        activity,
        |id, tables, _, activity| check(id, tables, activity),
        std::convert::identity,
    )
}

// Inputs are consumed at most once, and the same slot receives the output.
// Keeping both fields optional also covers a batch without prepared inputs
// and work canceled after an earlier machine refused.
struct MachineSlot<T> {
    formed: Option<Checked<crate::FormedMachine>>,
    completed: Option<(Checked<T>, crate::ProofSearchActivity)>,
}

/// Consecutive ranges of a descending cost list put all the expensive
/// machines on one worker. Deal successive rows in opposite directions
/// so each range starts a large job and pairs high ranks with low ones.
fn ranked_lanes<T>(ranked: Vec<T>, workers: usize) -> Vec<Vec<T>> {
    let width = workers.min(ranked.len());
    let mut lanes: Vec<_> = (0..width)
        .map(|_| Vec::with_capacity(ranked.len().div_ceil(width)))
        .collect();
    let columns = 0..width;
    let order = columns.clone().chain(columns.rev()).cycle();
    for (job, lane) in ranked.into_iter().zip(order) {
        lanes[lane].push(job);
    }
    lanes
}

pub(crate) fn for_each_ranked<T: Send>(ranked: Vec<T>, work: impl Fn(T) + Sync) {
    ranked_lanes(ranked, worker_budget::current_workers())
        .into_par_iter()
        .for_each(|lane| lane.into_iter().for_each(&work));
}

#[cfg(test)]
pub(crate) fn for_each_ranked_with_scratch<T: Send, S: Default>(
    ranked: Vec<T>,
    work: impl Fn(&mut S, T) + Sync,
) {
    ranked_lanes(ranked, worker_budget::current_workers())
        .into_par_iter()
        .for_each(|lane| {
            let mut scratch = S::default();
            for item in lane {
                work(&mut scratch, item);
            }
        });
}

/// Check one bounded wave of machines in ranked LPT order while reusing
/// `lane_scratches` across waves, projecting results in wave identity order.
pub(crate) fn check_wave_with_scratch<T: Send, Output>(
    wave_entries: Vec<(MachineId, &mut MachineTables)>,
    wave_formed: Vec<Option<Checked<crate::FormedMachine>>>,
    lane_scratches: &mut Vec<crate::CheckingScratch>,
    prefer_serial: bool,
    activity: &mut crate::ProofSearchActivity,
    check: impl Fn(
        MachineId,
        &mut MachineTables,
        Option<Checked<crate::FormedMachine>>,
        &mut crate::ProofSearchActivity,
    ) -> Checked<T>
    + Sync,
    mut project: impl FnMut(T) -> Output,
) -> Checked<Vec<Output>> {
    let count = wave_entries.len();
    let mut outputs = Vec::with_capacity(count);
    if count == 0 {
        return Ok(outputs);
    }
    let mut formed_iter = wave_formed.into_iter();
    let total_obligations: usize = wave_entries
        .iter()
        .map(|(_, machine_tables)| machine_tables.obligations.len())
        .sum();
    let small_wave = prefer_serial || count < 2 || (count <= 32 && total_obligations < 64);
    if worker_budget::current_workers() == 1 || small_wave {
        let mut scratch = std::mem::take(&mut activity.scratch);
        for (id, machine_tables) in wave_entries {
            let mut local = activity.independent_scope_with_scratch(scratch);
            let row = formed_iter.next().flatten();
            let checked = check(id, machine_tables, row, &mut local);
            scratch = std::mem::take(&mut local.scratch);
            activity.merge(local);
            match checked {
                Ok(value) => outputs.push(project(value)),
                Err(error) => {
                    activity.scratch = scratch;
                    return Err(error);
                }
            }
        }
        activity.scratch = scratch;
        return Ok(outputs);
    }

    let first_failure = AtomicU64::new(u64::MAX);
    let wave_ids: Vec<MachineId> = wave_entries.iter().map(|(id, _)| *id).collect();
    let mut slots: Vec<_> = (0..count)
        .map(|_| MachineSlot {
            formed: formed_iter.next().flatten(),
            completed: None,
        })
        .collect();
    let mut jobs = Vec::with_capacity(count);
    for ((id, machine_tables), slot) in wave_entries.into_iter().zip(&mut slots) {
        let (join_obligations, block_count) = match &slot.formed {
            Some(Ok(formed)) => (
                formed.structure.join_plan.obligation_count(),
                formed.structure.branch_inputs.graph.block_count(),
            ),
            Some(Err(_)) | None => (0, 0),
        };
        let obligations = machine_tables.obligations.len();
        let knowledge = machine_tables.knowledge.len();
        let priority = obligations
            .saturating_add(join_obligations.saturating_mul(4))
            .saturating_add(block_count);
        let weight = std::cmp::Reverse((
            priority,
            obligations,
            knowledge,
            machine_tables.values.len(),
        ));
        jobs.push(((weight, id), machine_tables, slot));
    }
    if !jobs.is_sorted_by_key(|job| job.0) {
        jobs.sort_unstable_by_key(|job| job.0);
    }
    let lanes = ranked_lanes(jobs, worker_budget::current_workers());
    if lane_scratches.len() < lanes.len() {
        lane_scratches.resize_with(lanes.len(), crate::CheckingScratch::default);
    }
    let lane_pairs: Vec<_> = lanes.into_iter().zip(lane_scratches.iter_mut()).collect();
    lane_pairs.into_par_iter().for_each(|(lane, lane_scratch)| {
        for ((_, id), machine_tables, slot) in lane {
            if id.get() > first_failure.load(Ordering::Relaxed) {
                continue;
            }
            let mut local = activity.independent_scope_with_scratch(std::mem::take(lane_scratch));
            let verdict = check(id, machine_tables, slot.formed.take(), &mut local);
            *lane_scratch = std::mem::take(&mut local.scratch);
            if verdict.is_err() {
                first_failure.fetch_min(id.get(), Ordering::Relaxed);
            }
            slot.completed = Some((verdict, local));
        }
    });
    let mut failure = None;
    for (id, slot) in wave_ids.into_iter().zip(slots) {
        if let Some((verdict, local)) = slot.completed {
            activity.merge(local);
            if failure.is_none() {
                match verdict {
                    Ok(value) => outputs.push(project(value)),
                    Err(error) => failure = Some(error),
                }
            }
        } else if failure.is_none() {
            failure = Some(crate::refusal(
                RefusalReason::ForeignIdentity,
                id,
                Construct::Machine,
                "machine checking was canceled without an earlier refusal",
            ));
        }
    }
    failure.map_or(Ok(outputs), Err)
}

/// Project each successful row into its final table in identity order. The
/// projection may collect other ordered output (seals), private until success.
#[cfg(test)]
pub(crate) fn check_with_formed<T: Send, Output>(
    tables: &mut IdTable<MachineId, MachineTables>,
    formed: Option<crate::MachineStructures>,
    activity: &mut crate::ProofSearchActivity,
    check: impl Fn(
        MachineId,
        &mut MachineTables,
        Option<Checked<crate::FormedMachine>>,
        &mut crate::ProofSearchActivity,
    ) -> Checked<T>
    + Sync,
    mut project: impl FnMut(T) -> Output,
) -> Checked<IdTable<MachineId, Output>> {
    let mut result = IdTable::default();
    let count = tables.len();
    if count == 0 {
        return Ok(result);
    }
    let skip_formed = tables
        .identity_at(0)
        .and_then(|first| usize::try_from(first.get() - 1).ok())
        .unwrap_or(usize::MAX);
    let mut formed_iter =
        formed.map(|structures| structures.into_values().into_iter().skip(skip_formed));
    if worker_budget::current_workers() == 1 || count < 2 {
        let mut scratch = std::mem::take(&mut activity.scratch);
        for (id, tables) in tables.iter_mut() {
            let mut local = activity.independent_scope_with_scratch(scratch);
            let row = formed_iter
                .as_mut()
                .and_then(Iterator::next)
                .and_then(std::sync::OnceLock::into_inner);
            let checked = check(id, tables, row, &mut local);
            scratch = std::mem::take(&mut local.scratch);
            activity.merge(local);
            match checked {
                Ok(value) => {
                    result.push(project(value));
                }
                Err(error) => {
                    activity.scratch = scratch;
                    return Err(error);
                }
            }
        }
        activity.scratch = scratch;
        return Ok(result);
    }

    // Monotonic lowest failing `MachineId` hint; `Relaxed` suffices because
    // this only skips work with strictly higher IDs while final refusal
    // selection scans `slots` in identity order after the parallel join.
    let first_failure = AtomicU64::new(u64::MAX);
    // Each machine keeps its own slot throughout. Sort only the work order,
    // never the formed inputs or the discharge records produced by workers.
    let mut slots: Vec<_> = (0..count)
        .map(|_| MachineSlot {
            formed: formed_iter
                .as_mut()
                .and_then(Iterator::next)
                .and_then(std::sync::OnceLock::into_inner),
            completed: None,
        })
        .collect();
    drop(formed_iter);
    let mut jobs = Vec::with_capacity(count);
    for ((id, machine_tables), slot) in tables.iter_mut().zip(&mut slots) {
        // Weight join arrivals and control-flow blocks alongside raw
        // obligations because join-heavy bodies dominate Psi 06 wall time
        // and `tables.knowledge` is still empty before discharge starts.
        let (join_obligations, block_count) = match &slot.formed {
            Some(Ok(formed)) => (
                formed.structure.join_plan.obligation_count(),
                formed.structure.branch_inputs.graph.block_count(),
            ),
            Some(Err(_)) | None => (0, 0),
        };
        let obligations = machine_tables.obligations.len();
        let knowledge = machine_tables.knowledge.len();
        let priority = obligations
            .saturating_add(join_obligations.saturating_mul(4))
            .saturating_add(block_count);
        let weight = std::cmp::Reverse((
            priority,
            obligations,
            knowledge,
            machine_tables.values.len(),
        ));
        jobs.push(((weight, id), machine_tables, slot));
    }
    if !jobs.is_sorted_by_key(|job| job.0) {
        jobs.sort_unstable_by_key(|job| job.0);
    }
    for_each_ranked_with_scratch(
        jobs,
        |lane_scratch: &mut crate::CheckingScratch, ((_, id), tables, slot)| {
            if id.get() > first_failure.load(Ordering::Relaxed) {
                return;
            }
            let mut local = activity.independent_scope_with_scratch(std::mem::take(lane_scratch));
            let verdict = check(id, tables, slot.formed.take(), &mut local);
            *lane_scratch = std::mem::take(&mut local.scratch);
            if verdict.is_err() {
                first_failure.fetch_min(id.get(), Ordering::Relaxed);
            }
            slot.completed = Some((verdict, local));
        },
    );
    // Later jobs can finish before cancellation. Count all their searches
    // even after the lowest failing identity has fixed the refusal.
    let mut failure = None;
    for (id, slot) in tables.keys().zip(slots) {
        if let Some((verdict, local)) = slot.completed {
            activity.merge(local);
            if failure.is_none() {
                match verdict {
                    Ok(value) => {
                        result.push(project(value));
                    }
                    Err(error) => failure = Some(error),
                }
            }
        } else if failure.is_none() {
            failure = Some(crate::refusal(
                RefusalReason::ForeignIdentity,
                id,
                Construct::Machine,
                "machine checking was canceled without an earlier refusal",
            ));
        }
    }
    failure.map_or(Ok(result), Err)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::AtomicUsize;
    use worker_budget::ExecutionBudget;

    #[test]
    fn ranked_batches_spread_heavy_machines_and_keep_partial_rows() {
        let lanes = ranked_lanes(vec![90, 89, 88, 3, 2, 1, 0], 3);
        assert_eq!(lanes, [vec![90, 1, 0], vec![89, 2], vec![88, 3]]);
        assert_eq!(ranked_lanes(vec![2, 1], 4), [vec![2], vec![1]]);
        assert!(ranked_lanes(Vec::<usize>::new(), 4).is_empty());
    }

    #[test]
    fn nested_batches_share_workers_and_keep_the_lowest_refusal() {
        let budget = ExecutionBudget::with_workers(4).unwrap();
        let active = AtomicUsize::new(0);
        let peak = AtomicUsize::new(0);
        budget.run(|| {
            // Nested compilation uses this same budget, without a new pool.
            (0..4).into_par_iter().for_each(|_| {
                let mut tables = IdTable::default();
                for _ in 0..64 {
                    tables.push(MachineTables::default());
                }
                let mut activity = crate::ProofSearchActivity::default();
                let context = semantic_vocabulary::PropositionContext::default();
                let completed = AtomicUsize::new(0);
                let result = check(&mut tables, &mut activity, |id, tables, activity| {
                    assert!(worker_budget::on_budget_worker());
                    let _ = crate::prove::Prover::new(&context, &[], &[], &tables.values, activity);
                    completed.fetch_add(1, Ordering::SeqCst);
                    let running = active.fetch_add(1, Ordering::SeqCst) + 1;
                    peak.fetch_max(running, Ordering::SeqCst);
                    // Deliberately let later identities make progress first.
                    for _ in 0..65 - id.get() {
                        std::thread::yield_now();
                    }
                    active.fetch_sub(1, Ordering::SeqCst);
                    if matches!(id.get(), 3 | 8 | 40) {
                        Err(crate::refusal(
                            RefusalReason::Unsupported,
                            id,
                            Construct::Machine,
                            "refused",
                        ))
                    } else {
                        Ok(id)
                    }
                });
                assert_eq!(result.unwrap_err().site.in_machine().unwrap().0.get(), 3);
                assert_eq!(activity.started(), completed.load(Ordering::SeqCst));
            });
        });
        assert_eq!(active.load(Ordering::SeqCst), 0);
        assert!(peak.load(Ordering::SeqCst) <= budget.workers());
    }

    fn increasing_weights(machine_count: usize) -> IdTable<MachineId, MachineTables> {
        let mut tables = IdTable::default();
        let block = semantic_vocabulary::BlockId::new(1).unwrap();
        for count in 0..machine_count {
            let mut machine = MachineTables::default();
            for _ in 0..count {
                machine
                        .obligations
                        .push(terminal_check_tables::obligations::ObligationRow {
                            kind:
                                terminal_check_tables::obligations::ObligationKind::RecordIndexCompatibility {
                                    index: 0,
                                },
                            created_at: terminal_check_tables::ProgramPoint::BlockEntry(block),
                        });
            }
            tables.push(machine);
        }
        tables
    }

    #[test]
    fn ordered_projection_stops_at_the_lowest_refusal_after_reordering() {
        for workers in [1, 4] {
            let budget = ExecutionBudget::with_workers(workers).unwrap();
            budget.run(|| {
                let mut tables = increasing_weights(8);
                let mut activity = crate::ProofSearchActivity::default();
                let mut projected = Vec::new();
                let result = check_with_formed(
                    &mut tables,
                    None,
                    &mut activity,
                    |id, _, _, _| {
                        if matches!(id.get(), 3 | 7) {
                            return Err(crate::refusal(
                                RefusalReason::Unsupported,
                                id,
                                Construct::Machine,
                                "refused",
                            ));
                        }
                        Ok((id, vec![id.get()]))
                    },
                    |(id, rows)| {
                        projected.extend(rows);
                        id
                    },
                );
                assert_eq!(result.unwrap_err().site.in_machine().unwrap().0.get(), 3);
                assert_eq!(projected, [1, 2]);
            });
        }
    }

    #[test]
    fn lpt_reordered_and_empty_batches_restore_identity_order() {
        let budget = ExecutionBudget::with_workers(4).unwrap();
        budget.run(|| {
            let mut empty = IdTable::default();
            let mut empty_activity = crate::ProofSearchActivity::default();
            let empty_out = check(&mut empty, &mut empty_activity, |id, _, _| Ok(id)).unwrap();
            assert!(empty_out.is_empty());

            // Give later machines progressively more obligations so LPT
            // reordering runs while the output slots stay in identity order.
            let mut tables = increasing_weights(16);
            let mut activity = crate::ProofSearchActivity::default();
            let result = check(&mut tables, &mut activity, |id, _, _| Ok(id.get())).unwrap();
            let observed: Vec<u64> = result.values().copied().collect();
            let expected: Vec<u64> = (1..=16).collect();
            assert_eq!(observed, expected);
        });
    }
}
