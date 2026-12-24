// Support module for `aegraph::trial`: caches complete function-local aegraph
// results during discovery so follow-up probes can reuse unaffected machines
// while publication always runs the optimizer independently.
use super::Trial;
use crate::aegraph::{EntryRanges, TargetCostModel};
use operation_evidence::value_ranges::MachineValueRanges;
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::RegisterClassId;
use selected_instructions::{SelectedConstraintKeys, SelectedFunction, SelectedValueRanges};
use std::sync::atomic::{AtomicUsize, Ordering};

// Bound retained snapshots even for programs with many callable bodies.
// Capacity misses simply run the ordinary optimizer.
const MAX_SNAPSHOTS: usize = 4096;

#[derive(Debug)]
struct Snapshot {
    // Full input key; every field here must match exactly before we return `output`.
    input: SelectedFunction,
    environment: ValidatedTargetRegisterEnvironment,
    keys: SelectedConstraintKeys,
    class: RegisterClassId,
    model: TargetCostModel,
    ranges: Option<(
        Option<MachineValueRanges>,
        Option<SelectedValueRanges>,
        bool,
    )>,
    // Cached result returned on an exact hit.
    output: SelectedFunction,
    changed: bool,
}

/// One discovery pass shared by sequential private probes.
#[derive(Debug, Default)]
pub struct GraphReuse {
    rows: Vec<Snapshot>, // Sorted by `input.machine` after `prepare` so `candidates` can binary-search.
    reused: AtomicUsize, // Hits since the last `report()` reset.
    recomputed: AtomicUsize, // Misses since the last `report()` reset.
}

impl GraphReuse {
    pub(super) fn prepare(&mut self, sites: &[std::sync::Arc<str>]) {
        // Recompute the entire machine for every named decision. A single
        // machine may occur in several bodies or graph passes.
        let mut excluded: Vec<u64> = sites
            .iter()
            .filter_map(|site| {
                site.split_once('.')
                    .and_then(|(machine, _)| machine.parse::<u64>().ok())
            })
            .collect();
        if !excluded.is_empty() {
            if excluded.len() > 1 {
                if !excluded.is_sorted() {
                    excluded.sort_unstable();
                }
                excluded.dedup();
            }
            self.rows
                .retain(|row| excluded.binary_search(&row.input.machine.get()).is_err());
        }
        if !self.rows.is_sorted_by_key(|row| row.input.machine.get()) {
            self.rows
                .sort_unstable_by_key(|row| row.input.machine.get());
        }
    }

    pub(super) fn report(&self) {
        eprintln!(
            "frontier local eligible={} reused={} recomputed={}",
            self.rows.len(),
            self.reused.swap(0, Ordering::Relaxed),
            self.recomputed.swap(0, Ordering::Relaxed)
        );
    }

    fn candidates(&self, machine: u64) -> impl Iterator<Item = &Snapshot> {
        let start = self
            .rows
            .partition_point(|row| row.input.machine.get() < machine);
        self.rows[start..]
            .iter()
            .take_while(move |row| row.input.machine.get() == machine)
    }
}

pub(crate) fn optimize(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    class: RegisterClassId,
    ranges: Option<EntryRanges<'_>>,
    model: &TargetCostModel,
    run: impl FnOnce(&mut SelectedFunction) -> bool,
) -> bool {
    let Some(trial) = worker_budget::experiment::<Trial>() else {
        return run(function);
    };
    if let Some(reuse) = &trial.reuse {
        let facts = ranges.map(|entry| (entry.checked, entry.selected(), entry.normalize));
        let hit = reuse.candidates(function.machine.get()).find(|row| {
            row.class == class
                && &row.model == model
                && &row.keys == keys
                && row.ranges.as_ref().map(|(checked, selected, normalize)| {
                    (checked.as_ref(), selected.as_ref(), *normalize)
                }) == facts
                && &row.input == function
                && &row.environment == environment
        });
        if let Some(row) = hit {
            reuse.reused.fetch_add(1, Ordering::Relaxed);
            *function = row.output.clone();
            return row.changed;
        }
        reuse.recomputed.fetch_add(1, Ordering::Relaxed);
    }
    let Some(capture) = &trial.capture else {
        return run(function);
    };
    if !capture
        .lock()
        .is_ok_and(|cache| cache.rows.len() < MAX_SNAPSHOTS)
    {
        return run(function);
    }
    let input = function.clone();
    let changed = run(function);
    if let Ok(mut cache) = capture.lock()
        && cache.rows.len() < MAX_SNAPSHOTS
    {
        cache.rows.push(Snapshot {
            input,
            environment: environment.clone(),
            keys: keys.clone(),
            class,
            model: *model,
            ranges: ranges.map(|entry| {
                (
                    entry.checked.cloned(),
                    entry.selected().cloned(),
                    entry.normalize,
                )
            }),
            output: function.clone(),
            changed,
        });
    }
    changed
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::aegraph::tests::build_single_block_fn;
    use crate::aegraph::trial::{GraphComparison, GraphScreen};
    use selected_instructions::VirtualRegisterId;

    #[test]
    fn local_requires_exact_inputs_and_excludes_every_named_machine() {
        worker_budget::ExecutionBudget::with_workers(2)
            .unwrap()
            .run(|| {
                let target = target::NativeTarget::linux_x64();
                let (input, environment, keys, class) =
                    build_single_block_fn(target, 1, 0, Vec::new(), VirtualRegisterId(0));
                let model = TargetCostModel::for_architecture(target.architecture);
                let facts = MachineValueRanges::default();
                let ranges = Some(EntryRanges::external(&facts));
                for (site, eligible) in [("1.0.0.1.7", false), ("11.0.0.1.7", true)] {
                    let screen = GraphScreen::begin_with_capture(true).unwrap();
                    let mut expected = input.clone();
                    assert!(optimize(
                        &mut expected,
                        &environment,
                        &keys,
                        class,
                        ranges,
                        &model,
                        |function| {
                            function.provenance.edges.clear();
                            true
                        }
                    ));
                    let (_, cache) = screen.finish_with_reuse().unwrap();
                    let comparison = GraphComparison::begin_with_reuse(&[site], 1, cache).unwrap();
                    let mut actual = input.clone();
                    assert_eq!(
                        optimize(
                            &mut actual,
                            &environment,
                            &keys,
                            class,
                            ranges,
                            &model,
                            |_| false
                        ),
                        eligible
                    );
                    assert_eq!(&actual, if eligible { &expected } else { &input });
                    let mut changed = model;
                    changed.search.exact = !changed.search.exact;
                    assert!(!optimize(
                        &mut input.clone(),
                        &environment,
                        &keys,
                        class,
                        ranges,
                        &changed,
                        |_| false
                    ));
                    assert!(!optimize(
                        &mut input.clone(),
                        &environment,
                        &keys,
                        class,
                        None,
                        &model,
                        |_| false
                    ));
                    assert!(!optimize(
                        &mut expected,
                        &environment,
                        &keys,
                        class,
                        ranges,
                        &model,
                        |_| false
                    ));
                    assert!(!comparison.matches_plan());
                    let next = comparison.into_reuse().unwrap();
                    let second = GraphComparison::begin_with_reuse(&[site], 0, Some(next)).unwrap();
                    assert_eq!(
                        optimize(
                            &mut input.clone(),
                            &environment,
                            &keys,
                            class,
                            ranges,
                            &model,
                            |_| false
                        ),
                        eligible
                    );
                    drop(second);
                    assert!(!optimize(
                        &mut input.clone(),
                        &environment,
                        &keys,
                        class,
                        ranges,
                        &model,
                        |_| false
                    ));
                }
            });
    }

    #[test]
    fn prepare_deduplicates_exclusions_and_preserves_sorted_reuse_rows() {
        let target = target::NativeTarget::linux_x64();
        let model = TargetCostModel::for_architecture(target.architecture);
        let mut cache = GraphReuse::default();
        for machine in [9u64, 3, 5, 3] {
            let (mut input, environment, keys, class) =
                build_single_block_fn(target, 1, 0, Vec::new(), VirtualRegisterId(0));
            input.machine = semantic_vocabulary::MachineId::new(machine).unwrap();
            cache.rows.push(Snapshot {
                output: input.clone(),
                input,
                environment,
                keys,
                class,
                model,
                ranges: None,
                changed: false,
            });
        }

        // Duplicate and unsorted site exclusions remove only matching machines and sort rows.
        cache.prepare(&[
            std::sync::Arc::from("5.0.0.1.7"),
            std::sync::Arc::from("99.0.0.1.7"),
            std::sync::Arc::from("5.1.0.2.9"),
            std::sync::Arc::from("malformed"),
        ]);
        let machines: Vec<u64> = cache
            .rows
            .iter()
            .map(|row| row.input.machine.get())
            .collect();
        assert_eq!(machines, vec![3, 3, 9]);
        assert_eq!(cache.candidates(3).count(), 2);
        assert_eq!(cache.candidates(5).count(), 0);
        assert_eq!(cache.candidates(9).count(), 1);

        // Subsequent prepare with no exclusions keeps the sorted rows intact.
        cache.prepare(&[]);
        assert_eq!(cache.candidates(3).count(), 2);
        assert_eq!(cache.candidates(9).count(), 1);
    }
}
