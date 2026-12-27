use std::hint::black_box;
use std::time::Instant;
use worker_budget::{ExecutionBudget, prelude::*};

#[test]
fn dispatch() {
    ExecutionBudget::with_workers(4).unwrap().run(|| {
        for (len, repeats) in [(1usize, 200_000), (64, 5000), (16384, 300)] {
            let mut samples = [0; 7];
            for sample in &mut samples {
                let start = Instant::now();
                for _ in 0..repeats {
                    (0..black_box(len)).into_par_iter().for_each(|index| {
                        black_box(index);
                    });
                }
                *sample = start.elapsed().as_nanos() / repeats;
            }
            samples.sort_unstable();
            println!("{len} items: {} ns/batch {samples:?}", samples[3]);
        }
    });
}

#[test]
fn uneven_ranges_recycle_state_in_index_order() {
    ExecutionBudget::with_workers(4).unwrap().run(|| {
        let offsets = (0..11usize)
            .into_par_iter()
            .map_init(
                || 0,
                |offset, _| {
                    *offset += 1;
                    *offset
                },
            )
            .collect_vec();
        assert_eq!(offsets, [1, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2]);
        let starts = (0..11usize)
            .into_par_iter()
            .with_min_len(4)
            .map_init(|| None, |start, index| *start.get_or_insert(index))
            .collect_vec();
        assert_eq!(starts, [0, 0, 0, 0, 0, 0, 6, 6, 6, 6, 6]);
        let error = (0..31usize).into_par_iter().try_for_each(|index| {
            if index == 6 || index == 8 {
                Err(index)
            } else {
                Ok(())
            }
        });
        assert_eq!(error, Err(6));
    });
}

#[test]
fn panics_join_every_range_before_unwinding() {
    let budget = ExecutionBudget::with_workers(4).unwrap();
    for fail_at in [0, 5, 10, 15] {
        let mut values = [0; 20];
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            budget.run(|| {
                values
                    .par_iter_mut()
                    .enumerate()
                    .for_each(|(index, value)| {
                        assert_ne!(index, fail_at);
                        *value = 1;
                    })
            });
        }));
        assert!(result.is_err());
        assert_eq!(values.iter().sum::<usize>(), 15);
    }
}

#[test]
fn concurrent_callers_reuse_busy_workers_without_losing_ranges() {
    let budget = ExecutionBudget::with_workers(4).unwrap();
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| {
                budget.run(|| {
                    for len in 1..100usize {
                        let values = (0..len)
                            .into_par_iter()
                            .map(|index| index + 1)
                            .collect_vec();
                        assert_eq!(values, (1..=len).collect::<Vec<_>>());
                    }
                })
            });
        }
    });
}
