use std::hint::black_box;
use std::time::Instant;
use worker_budget::{ExecutionBudget, prelude::*};

#[test]
#[ignore = "release microbenchmark"]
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
