//! Inference has settled before this batch starts. Each job borrows the same
//! immutable module and exclusively owns one machine's checking tables; proof
//! contexts are constructed only by running jobs, on the invocation's workers.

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
    check_with_formed(tables, None, activity, |id, tables, _, activity| {
        check(id, tables, activity)
    })
}

pub(crate) fn check_with_formed<T: Send>(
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
) -> Checked<IdTable<MachineId, T>> {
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
            result.push(checked?);
        }
        return Ok(result);
    }

    let first_failure = AtomicU64::new(u64::MAX);
    // Queue references, not prepared contexts or copies of body payloads.
    // Sort largest machines first (LPT) so dominant bodies start immediately
    // on workers instead of forming a late serial tail, then restore identity
    // order before returning.
    let mut jobs = Vec::with_capacity(count);
    let mut already_lpt = true;
    let mut prev_weight: Option<(usize, usize, usize)> = None;
    for (slot, (id, machine_tables)) in tables.iter_mut().enumerate() {
        let row = formed_iter.as_mut().and_then(Iterator::next);
        // Weight join arrivals and control-flow blocks alongside raw
        // obligations because join-heavy bodies dominate Stage 03 wall time
        // and `tables.knowledge` is still empty before discharge starts.
        let (join_obligations, block_count) = match &row {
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
        let weight = (priority, obligations, knowledge);
        if let Some(prev) = prev_weight
            && weight > prev
        {
            already_lpt = false;
        }
        prev_weight = Some(weight);
        jobs.push((priority, slot, id, machine_tables, row));
    }
    if !already_lpt {
        jobs.sort_unstable_by(
            |(a_prio, _, a_id, a_tables, _), (b_prio, _, b_id, b_tables, _)| {
                (
                    *b_prio,
                    b_tables.obligations.len(),
                    b_tables.knowledge.len(),
                    a_id.get(),
                )
                    .cmp(&(
                        *a_prio,
                        a_tables.obligations.len(),
                        a_tables.knowledge.len(),
                        b_id.get(),
                    ))
            },
        );
    }
    let checked: Vec<_> = jobs
        .into_par_iter()
        .with_max_len(1)
        .map(|(_, slot, id, tables, row)| {
            let mut activity = activity.independent_scope();
            if id.get() > first_failure.load(Ordering::Relaxed) {
                return (slot, id, Ok(None), activity);
            }
            let verdict = check(id, tables, row, &mut activity);
            if verdict.is_err() {
                first_failure.fetch_min(id.get(), Ordering::Relaxed);
            }
            (slot, id, verdict.map(Some), activity)
        })
        .collect();
    // Restore exact identity order in O(N) via the dense slot index captured
    // before LPT sorting, merging every completed job's activity in the same
    // pass (including searches in later jobs that finished before cancellation).
    let mut ordered: Vec<Option<(MachineId, Checked<Option<T>>)>> = Vec::with_capacity(count);
    ordered.resize_with(count, || None);
    for (slot, id, verdict, searched) in checked {
        activity.merge(searched);
        ordered[slot] = Some((id, verdict));
    }
    // Indexed collection retains identity order. Do not collect a parallel
    // Result: its first completed error could hide a lower failing identity.
    for (slot, entry) in ordered.into_iter().enumerate() {
        let (id, checked) = entry.ok_or_else(|| {
            let id = MachineId::new(slot as u64 + 1).expect("one is nonzero");
            crate::refusal(
                RefusalReason::ForeignIdentity,
                id,
                Construct::Machine,
                "machine checking batch lost an ordered result slot",
            )
        })?;
        let checked = checked?.ok_or_else(|| {
            // A skipped row must follow the error that canceled it. Never
            // expose an incomplete batch as a successful checking product.
            crate::refusal(
                RefusalReason::ForeignIdentity,
                id,
                Construct::Machine,
                "machine checking was canceled without an earlier refusal",
            )
        })?;
        result.push(checked);
    }
    Ok(result)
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

    #[test]
    fn lpt_reordered_and_empty_batches_restore_identity_order() {
        let budget = ExecutionBudget::with_workers(4).unwrap();
        budget.run(|| {
            let mut empty = IdTable::default();
            let mut empty_activity = crate::ProofSearchActivity::default();
            let empty_out = check(&mut empty, &mut empty_activity, |id, _, _| Ok(id)).unwrap();
            assert!(empty_out.is_empty());

            // Give later machines progressively more obligations so LPT
            // reordering runs and dense-slot restoration must scatter them
            // back to exact 1..=16 identity order.
            let mut tables = IdTable::default();
            let block = semantic_vocabulary::BlockId::new(1).unwrap();
            for count in 0..16 {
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
            let mut activity = crate::ProofSearchActivity::default();
            let result = check(&mut tables, &mut activity, |id, _, _| Ok(id.get())).unwrap();
            let observed: Vec<u64> = result.values().copied().collect();
            let expected: Vec<u64> = (1..=16).collect();
            assert_eq!(observed, expected);
        });
    }
}
