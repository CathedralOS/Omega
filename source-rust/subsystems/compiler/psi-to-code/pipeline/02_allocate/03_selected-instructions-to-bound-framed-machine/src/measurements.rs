// Optional CSV allocation measurement writer gated by `OMEGA_ALLOCATION_DIR`; never consulted by production compiler decisions.

use std::io::Write;
use std::sync::Mutex;

pub(crate) fn enabled() -> bool {
    std::env::var_os("OMEGA_ALLOCATION_DIR").is_some()
        && std::env::var_os("OMEGA_ALLOCATION_TIMING_ONLY").is_none()
}

pub(crate) fn record(file: &str, header: &str, row: &str) {
    // Serialize header-existence checks and appends across worker threads.
    static LOCK: Mutex<()> = Mutex::new(());
    let Some(directory) = std::env::var_os("OMEGA_ALLOCATION_DIR") else {
        return;
    };
    let _guard = LOCK.lock().expect("allocation measurement writer");
    let directory = std::path::Path::new(&directory);
    let probe = worker_budget::experiment::<optimization_core::emission::Comparison>()
        .and_then(|comparison| comparison.probe_name());
    let path = match probe {
        Some(name) => directory.join(format!("{name}-{file}")),
        None => directory.join(file),
    };
    let mut output = std::fs::OpenOptions::new()
        .append(true)
        .create(true)
        .open(&path)
        .unwrap_or_else(|error| panic!("cannot open {}: {error}", path.display()));
    if output.metadata().expect("measurement metadata").len() == 0 {
        writeln!(output, "{header}").expect("measurement header");
    }
    writeln!(output, "{row}").expect("measurement row");
}
