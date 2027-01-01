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

pub(crate) fn machine_weight(
    tables: &MachineTables,
    formed: Option<&Checked<crate::FormedMachine>>,
) -> std::cmp::Reverse<(usize, usize, usize, usize)> {
    let (join_obligations, block_count) = match formed {
        Some(Ok(formed)) => (
            formed.structure.join_plan.obligation_count(),
            formed.structure.branch_inputs.graph.block_count(),
        ),
        Some(Err(_)) | None => (0, 0),
    };
    let obligations = tables.obligations.len();
    // Include CFG edge count so branch-heavy machines with few obligations
    // (such as large flag-dispatch matches before `FormedMachine` exists on
    // Pass 1) are ranked ahead of tiny helpers and never stall wave tails.
    let cfg_weight = block_count.max(tables.edges.len());
    let priority = obligations
        .saturating_add(join_obligations.saturating_mul(4))
        .saturating_add(cfg_weight);
    std::cmp::Reverse((
        priority,
        obligations,
        tables.knowledge.len(),
        tables.values.len(),
    ))
}

fn trim_scratch_after_machine(scratch: &mut crate::CheckingScratch, is_heavy: bool) {
    scratch.begin_machine();
    if is_heavy {
        let worker = scratch.worker();
        if worker
            .knowledge
            .as_ref()
            .is_some_and(crate::KnowledgeIndex::is_oversized)
        {
            worker.knowledge = None;
        }
        if worker.prover_pool.len() > 1 {
            worker.prover_pool.truncate(1);
        }
    }
}

/// Partitions descending-cost `jobs` into work-stealing lanes so the heaviest
/// machines run one-per-worker across all active `workers` without forcing
/// multiple stragglers onto a single serial lane, while lighter machines are
/// batched to amortize `CheckingScratch` reuse.
fn build_wave_lanes<T>(mut jobs: Vec<T>, workers: usize) -> Vec<Vec<T>> {
    let count = jobs.len();
    if count == 0 {
        return Vec::new();
    }
    if workers <= 1 {
        return vec![jobs];
    }
    let solo_heavy = workers.saturating_mul(2).min(count / 2).max(1);
    let rest = jobs.split_off(solo_heavy);
    let mut solo_iter = jobs.into_iter();
    let heaviest = solo_iter.next();
    // Spawn ranks 1..solo_heavy first so idle thieves immediately steal them
    // from the front of the deque, then lighter batches, then rank 0 last so
    // the coordinator pops the single heaviest machine first (LIFO).
    let mut combined: Vec<Vec<T>> = solo_iter.map(|job| vec![job]).collect();
    if !rest.is_empty() {
        combined.extend(ranked_lanes(rest, workers.saturating_mul(4)));
    }
    if let Some(top_job) = heaviest {
        combined.push(vec![top_job]);
    }
    combined
}

/// The caller ranks the entire program once. Workers take the next ranked
/// wave and reuse their scratch. Project in machine order, carrying the rank
/// back to the caller for placement in its output table.
pub(crate) fn check_wave_with_scratch<T: Send>(
    wave_entries: Vec<(MachineId, &mut MachineTables)>,
    wave_formed: Vec<Option<Checked<crate::FormedMachine>>>,
    lane_scratches: &mut Vec<crate::CheckingScratch>,
    activity: &mut crate::ProofSearchActivity,
    check: impl Fn(
        MachineId,
        &mut MachineTables,
        Option<Checked<crate::FormedMachine>>,
        &mut crate::ProofSearchActivity,
    ) -> Checked<T>
    + Sync,
    mut project: impl FnMut(usize, T),
) -> Checked<()> {
    let count = wave_entries.len();
    assert_eq!(wave_formed.len(), count);
    if count == 0 {
        return Ok(());
    }
    let workers = if count <= 32
        && wave_entries
            .iter()
            .map(|(_, tables)| tables.obligations.len())
            .sum::<usize>()
            < 64
    {
        1
    } else {
        worker_budget::current_workers()
    };
    let first_failure = AtomicU64::new(u64::MAX);
    let mut projection: Vec<_> = wave_entries
        .iter()
        .enumerate()
        .map(|(rank, (id, _))| (*id, rank))
        .collect();
    projection.sort_unstable_by_key(|&(id, _)| id);
    let mut slots: Vec<_> = wave_formed
        .into_iter()
        .map(|formed| MachineSlot {
            formed,
            completed: None,
        })
        .collect();
    let jobs = wave_entries.into_iter().zip(&mut slots).collect();
    // A single difficult proof can outlast the rest of a worker's queue.
    // Give the heaviest machines standalone tasks across all workers so no two
    // stragglers serialize on the same lane, and split the remainder into short
    // dynamic batches that reuse one capacity-trimmed `CheckingScratch`.
    lane_scratches.clear();
    let lanes: Vec<Vec<_>> = build_wave_lanes(jobs, workers);
    let activity_view = &*activity;
    let check = &check;
    let failure_limit = &first_failure;
    worker_budget::scope(|tasks| {
        for lane in lanes {
            tasks.spawn(move |_| {
                let mut lane_scratch = crate::CheckingScratch::default();
                for ((id, tables), slot) in lane {
                    if id.get() > failure_limit.load(Ordering::Relaxed) {
                        continue;
                    }
                    let is_heavy = tables.obligations.len() >= 64 || tables.knowledge.len() >= 256;
                    let scratch = std::mem::take(&mut lane_scratch);
                    let mut local = activity_view.independent_scope_with_scratch(scratch);
                    let verdict = check(id, tables, slot.formed.take(), &mut local);
                    let mut returned_scratch = std::mem::take(&mut local.scratch);
                    trim_scratch_after_machine(&mut returned_scratch, is_heavy);
                    lane_scratch = returned_scratch;
                    if verdict.is_err() {
                        failure_limit.fetch_min(id.get(), Ordering::Relaxed);
                    }
                    slot.completed = Some((verdict, local));
                }
                lane_scratch.finish_wave();
            });
        }
    });
    // Merge every completed search, including work beyond a refusal.
    let mut failure = None;
    for (id, rank) in projection {
        if let Some((verdict, local)) = slots[rank].completed.take() {
            activity.merge(local);
            if failure.is_none() {
                match verdict {
                    Ok(value) => project(rank, value),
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
    failure.map_or(Ok(()), Err)
}

#[cfg(test)]
fn check_with_formed<T: Send, Output>(
    tables: &mut IdTable<MachineId, MachineTables>,
    mut formed: Option<crate::MachineStructures>,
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
    let mut ranked: Vec<_> = tables.iter_mut().collect();
    ranked.sort_unstable_by_key(|(id, tables)| {
        let row = formed
            .as_ref()
            .and_then(|rows| rows.get(*id))
            .and_then(std::sync::OnceLock::get);
        (machine_weight(tables, row), *id)
    });
    let structures = ranked
        .iter()
        .map(|(id, _)| {
            formed
                .as_mut()
                .and_then(|rows| rows.get_mut(*id))
                .and_then(std::sync::OnceLock::take)
        })
        .collect();
    check_wave_with_scratch(
        ranked,
        structures,
        &mut Vec::new(),
        activity,
        check,
        |_, value| {
            result.push(project(value));
        },
    )?;
    Ok(result)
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

    #[test]
    fn heavy_machines_fan_out_across_all_workers_and_preserve_identity_order() {
        // On 16 workers with 96 machines, the top 16+ heaviest machines must
        // each occupy a standalone 1-job lane (never packed 4-per-lane into 4
        // serial chains).
        let ranked: Vec<usize> = (0..96).collect();
        let lanes = build_wave_lanes(ranked, 16);
        let solo_jobs: Vec<usize> = lanes
            .iter()
            .filter(|lane| lane.len() == 1)
            .map(|lane| lane[0])
            .collect();
        for heavy_rank in 0..16 {
            assert!(
                solo_jobs.contains(&heavy_rank),
                "heavy rank {heavy_rank} must run in its own standalone lane"
            );
        }
        // Rank 0 sits at the tail so the coordinator pops it first while
        // thieves steal ranks 1..15 from the head of the deque.
        assert_eq!(lanes.last().map(Vec::as_slice), Some(&[0][..]));
        assert_eq!(lanes.first().map(Vec::as_slice), Some(&[1][..]));

        // Verify execution across 8 workers with 72 machines preserves exact
        // identity-order output.
        let budget = ExecutionBudget::with_workers(8).unwrap();
        budget.run(|| {
            let mut tables = increasing_weights(72);
            let mut activity = crate::ProofSearchActivity::default();
            let result = check(&mut tables, &mut activity, |id, _, _| Ok(id.get())).unwrap();
            let observed: Vec<u64> = result.values().copied().collect();
            let expected: Vec<u64> = (1..=72).collect();
            assert_eq!(observed, expected);
        });
    }

    #[test]
    fn machine_weight_ranks_branch_heavy_zero_obligation_machines_ahead_of_helpers() {
        let block = semantic_vocabulary::BlockId::new(1).unwrap();
        let helper = MachineTables::default();
        let mut branch_heavy = MachineTables::default();
        for _ in 0..64 {
            branch_heavy
                .edges
                .push(terminal_check_tables::edges::EdgeRow {
                    source: block,
                    destination: terminal_check_tables::edges::Destination::Block(block),
                    dispositions: Default::default(),
                });
        }
        // `machine_weight` wraps priority in `Reverse`, so smaller key sorts first.
        assert!(machine_weight(&branch_heavy, None) < machine_weight(&helper, None));
    }
}
