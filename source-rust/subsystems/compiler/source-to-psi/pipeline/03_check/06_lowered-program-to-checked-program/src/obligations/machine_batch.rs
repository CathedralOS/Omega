// Dispatches per-machine checking across the active worker budget using LPT
// weight ordering while preserving deterministic lowest-ID refusal and
// identity-order output.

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

/// Project each successful row into its final table in identity order. The
/// projection may collect other ordered output (seals), private until success.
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
        for (id, tables) in tables.iter_mut() {
            let mut local = activity.independent_scope();
            let row = formed_iter.as_mut().and_then(Iterator::next);
            let checked = check(id, tables, row, &mut local);
            activity.merge(local);
            result.push(project(checked?));
        }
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
            formed: formed_iter.as_mut().and_then(Iterator::next),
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
            _ => (0, 0),
        };
        let obligations = machine_tables.obligations.len();
        let knowledge = machine_tables.knowledge.len();
        let priority = obligations
            .saturating_add(join_obligations.saturating_mul(4))
            .saturating_add(block_count);
        let weight = std::cmp::Reverse((priority, obligations, knowledge));
        jobs.push(((weight, id), machine_tables, slot));
    }
    if !jobs.is_sorted_by_key(|job| job.0) {
        jobs.sort_unstable_by_key(|job| job.0);
    }
    jobs.par_iter_mut()
        .with_max_len(1)
        .for_each(|((_, id), tables, slot)| {
            if id.get() > first_failure.load(Ordering::Relaxed) {
                return;
            }
            let mut local = activity.independent_scope();
            let verdict = check(*id, tables, slot.formed.take(), &mut local);
            if verdict.is_err() {
                first_failure.fetch_min(id.get(), Ordering::Relaxed);
            }
            slot.completed = Some((verdict, local));
        });
    drop(jobs);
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
