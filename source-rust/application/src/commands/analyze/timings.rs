// Support submodule for `commands::analyze`: streams per-stage progress and rule scratch telemetry to stderr when `--timings` is enabled.
use omega_source::analysis::{Config, Rule, Stage, Timings};
use std::time::Instant;

pub(super) struct Trace {
    start: Option<Instant>, // `None` disables all timing output without extra branches at call sites.
    current: Option<(&'static str, Instant)>, // Active stage; its `analysis begin` line is printed immediately so it survives a timeout.
}

impl Trace {
    pub(super) fn new(enabled: bool) -> Self {
        Self {
            start: enabled.then(Instant::now),
            current: None,
        }
    }

    pub(super) fn begin(&mut self, name: &'static str) {
        if self.start.is_some() {
            self.end();
            eprintln!("analysis begin {name}");
            self.current = Some((name, Instant::now()));
        }
    }

    fn end(&mut self) {
        if let Some((name, start)) = self.current.take() {
            eprintln!(
                "analysis end {name} elapsed_ns={}",
                start.elapsed().as_nanos()
            );
        }
    }

    pub(super) fn finish(mut self, timings: Option<Timings>, config: Config) {
        self.end();
        if let Some(start) = self.start {
            let elapsed = start.elapsed();
            // Nested `analysis part` rows share one walk and are already
            // included in the elapsed time of their parent `inspect_psi` span.
            if let Some(stage_timings) = timings {
                if config.padding || config.sparse {
                    row("layout", &stage_timings.layout, false);
                }
                if config.sparse || config.allocations {
                    row("control_flow", &stage_timings.cycles, false);
                }
                for (rule, stage) in [
                    (Rule::Padding, stage_timings.padding),
                    (Rule::Sparse, stage_timings.sparse),
                    (Rule::Allocation, stage_timings.allocations),
                ] {
                    if rule.selected(&config) {
                        row(rule.id(), &stage, true);
                    }
                }
                row("report", &stage_timings.report, false);
            }
            eprintln!("analysis total elapsed_ns={}", elapsed.as_nanos());
        }
    }
}

fn row(name: &str, stage: &Stage, report_scratch_usage: bool) {
    let elapsed = stage.elapsed.as_nanos();
    let calls = stage.calls;
    if report_scratch_usage {
        eprintln!(
            "analysis part {name} elapsed_ns={elapsed} calls={calls} peak_scratch_bytes={}",
            stage.peak_scratch_bytes
        );
    } else {
        eprintln!("analysis part {name} elapsed_ns={elapsed} calls={calls}");
    }
}
