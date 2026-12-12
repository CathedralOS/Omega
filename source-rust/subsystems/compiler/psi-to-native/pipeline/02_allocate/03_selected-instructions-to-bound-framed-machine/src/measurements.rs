//! Optional allocation measurements. One new directory per compiler process.
//! Never consume measurements in a production decision.

use std::io::Write;
use std::sync::Mutex;

pub(crate) fn enabled() -> bool {
    std::env::var_os("OMEGA_ALLOCATION_DIR").is_some()
        && std::env::var_os("OMEGA_ALLOCATION_TIMING_ONLY").is_none()
}

pub(crate) fn record(file: &str, header: &str, row: &str) {
    static LOCK: Mutex<()> = Mutex::new(());
    let Some(directory) = std::env::var_os("OMEGA_ALLOCATION_DIR") else {
        return;
    };
    let _guard = LOCK.lock().expect("allocation measurement writer");
    let path = std::path::Path::new(&directory).join(file);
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
