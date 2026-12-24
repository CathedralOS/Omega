// Measures wall-clock time, Linux CPU ticks, and process RSS for diagnostic publication windows.

use std::io::Write;
use std::time::Instant;

pub(super) struct Window {
    name: &'static str,
    start: Instant,
    cpu: Option<u64>,
}

pub(super) fn start(enabled: bool, name: &'static str) -> Option<Window> {
    enabled.then(|| {
        let _ = writeln!(std::io::stderr().lock(), "[publication] begin {name}");
        Window {
            name,
            cpu: cpu_ticks(),
            start: Instant::now(),
        }
    })
}

impl Drop for Window {
    fn drop(&mut self) {
        let wall_us = self.start.elapsed().as_micros();
        let cpu = self.cpu.and_then(|start| cpu_ticks()?.checked_sub(start));
        let mut line = format!("[publication] end {} wall_us={wall_us}", self.name);
        if let Some(ticks) = cpu {
            line.push_str(&format!(" cpu_ticks={ticks}"));
        }
        if let Some(status) = proc_file("/proc/self/status") {
            for (field, label) in [("VmRSS:", "rss_kib"), ("VmHWM:", "peak_rss_kib")] {
                if let Some(value) = status
                    .lines()
                    .find_map(|line| line.strip_prefix(field))
                    .and_then(|row| row.split_whitespace().next()?.parse::<u64>().ok())
                {
                    line.push_str(&format!(" {label}={value}"));
                }
            }
        }
        let _ = writeln!(std::io::stderr().lock(), "{line}");
    }
}

fn proc_file(path: &str) -> Option<String> {
    if cfg!(target_os = "linux") {
        std::fs::read_to_string(path).ok()
    } else {
        None
    }
}

fn cpu_ticks() -> Option<u64> {
    process_ticks(&proc_file("/proc/self/stat")?)
}

// Fields 14 (`utime`) and 15 (`stime`) across all threads in `/proc/self/stat`.
// `comm` (field 2) may contain `)`, so we split at the last `)`; the remaining
// slice begins at field 3 (`state`), putting `utime` at 0-based index 11.
fn process_ticks(stat: &str) -> Option<u64> {
    let mut fields = stat.rsplit_once(')')?.1.split_whitespace();
    let user: u64 = fields.nth(11)?.parse().ok()?;
    user.checked_add(fields.next()?.parse().ok()?)
}

#[test]
fn process_time_skips_the_complete_command() {
    assert_eq!(
        process_ticks("12 (two ) names) R 4 5 6 7 8 9 10 11 12 13 30 40 200 300"),
        Some(70)
    );
    assert_eq!(process_ticks("12 (name) R 4"), None);
}
