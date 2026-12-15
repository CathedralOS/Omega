//! Linux x86-64 end-to-end compiler regression. Run alone with the production
//! mimalloc allocator, one persistent worker and a heap that retains pages.
//! Set OMEGA_PAGE_TEST_DIR to a fresh output path. Run with
//! MIMALLOC_PURGE_DELAY=-1 mbx test --release -p omega --bin omega
//! --features compile-page-faults -- complete_compilation_pages --nocapture --test-threads=1

use artifacts::compile_timings::counters::compile_work_counters;
use std::path::{Path, PathBuf};
use std::time::Instant;

const SAMPLES: [&str; 4] = [
    "basics/standalone",
    "basics/text_greeting",
    "arithmetic/prime_sieve",
    "algorithms/bubble_sort",
];
const WARMUPS: usize = 7;
const MEASURED: usize = 3;

// /proc/self/stat covers the whole compiler, including worker threads.
// Include waited-for children so delegation cannot hide page faults.
fn faults() -> (u64, u64) {
    let stat = std::fs::read_to_string("/proc/self/stat").unwrap();
    let (minor, major) = super::parse_proc_stat_page_faults(&stat).unwrap();
    let mut fields = stat.rsplit_once(')').unwrap().1.split_whitespace();
    let child_minor: u64 = fields.nth(8).unwrap().parse().unwrap();
    let child_major: u64 = fields.nth(1).unwrap().parse().unwrap();
    (minor + child_minor, major + child_major)
}

fn compile(source: PathBuf, output: &Path) {
    let (crate::Invocation::Compile(request), diagnostic) = crate::arguments::parse(
        [
            "build".into(),
            "--target".into(),
            "linux_x86_64".into(),
            "--build-dir".into(),
            output.as_os_str().to_owned(),
            "--timings-tsv".into(),
            source.into_os_string(),
        ]
        .into_iter(),
    )
    .unwrap_or_else(|error| panic!("{}", error.message)) else {
        panic!("expected a compilation")
    };
    super::run(request, diagnostic);
    package_compilation::flush_pending_core_store_writes();
}

#[test]
fn complete_compilation_pages() {
    let output_root = PathBuf::from(
        std::env::var_os("OMEGA_PAGE_TEST_DIR")
            .expect("set OMEGA_PAGE_TEST_DIR to a fresh directory"),
    );
    std::fs::create_dir(&output_root).unwrap();
    let project_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(2)
        .unwrap();
    let workers = worker_budget::ExecutionBudget::with_workers(1).unwrap();
    let total = Instant::now();
    let measured = workers.run(|| {
        let mut baseline = faults();
        eprintln!("startup {baseline:?}");
        for pass in 0..WARMUPS + MEASURED {
            if pass == WARMUPS {
                baseline = faults();
            }
            for sample in SAMPLES {
                let output = output_root.join(format!("pass-{pass}")).join(sample);
                let source = project_root
                    .join("samples/programs")
                    .join(sample)
                    .join("build.omg");
                assert!(!output.exists());
                let begin = total.elapsed();
                let work = compile_work_counters();
                let before = faults();
                compile(source, &output);
                let after = faults();
                let completed = compile_work_counters();
                let end = total.elapsed();
                eprintln!(
                    "PAGES {pass} {sample} minor={} major={} start={} end={}",
                    after.0 - before.0,
                    after.1 - before.1,
                    begin.as_micros(),
                    end.as_micros()
                );
                assert!(completed.lowered_machines > work.lowered_machines);
                assert!(completed.kernel_verifications > work.kernel_verifications);
                assert!(output.join("omega-program").is_file());
            }
        }
        let end = faults();
        (end.0 - baseline.0, end.1 - baseline.1)
    });
    eprintln!("steady-state minor={} major={}", measured.0, measured.1);
    // Read the files after measurement so validation's own allocations and
    // filesystem activity cannot alter the working set between builds.
    for sample in SAMPLES {
        let image = |pass| {
            std::fs::read(
                output_root
                    .join(format!("pass-{pass}"))
                    .join(sample)
                    .join("omega-program"),
            )
            .unwrap()
        };
        let reference = image(0);
        assert!(reference.starts_with(b"\x7fELF"));
        for pass in 1..WARMUPS + MEASURED {
            assert!(image(pass) == reference, "{sample} changed on pass {pass}");
        }
    }
    assert_eq!(measured, (0, 0), "page faults after warmup");
}
