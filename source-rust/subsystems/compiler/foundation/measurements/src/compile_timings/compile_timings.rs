// Phase-timing ladder (`StageMeta`, `BoundaryCounts`, `PhaseTiming`, `CompileTimings`) that accumulates repeated stage measurements in first-seen order without clock reads when disabled.

pub mod counters;
pub mod source;

use std::sync::Arc;
use std::time::Instant;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StageMeta {
    pub name: &'static str,   // Stage display name (e.g. `"Psi 01"`).
    pub input: &'static str,  // Input representation name for `"name: input -> output"`.
    pub output: &'static str, // Output representation name for `"name: input -> output"`.
}

impl StageMeta {
    pub const fn new(name: &'static str, input: &'static str, output: &'static str) -> Self {
        Self {
            name,
            input,
            output,
        }
    }

    pub fn label(self) -> String {
        let mut output_text =
            String::with_capacity(self.name.len() + self.input.len() + self.output.len() + 6);
        output_text.push_str(self.name);
        output_text.push_str(": ");
        output_text.push_str(self.input);
        output_text.push_str(" -> ");
        output_text.push_str(self.output);
        output_text
    }

    // Match `"name: input -> output"` directly against `label` to avoid allocating a `String` on repeated phase lookups.
    #[inline]
    fn matches_label(self, label: &str) -> bool {
        let expected_len = self.name.len() + self.input.len() + self.output.len() + 6;
        if label.len() != expected_len {
            return false;
        }
        let Some(rest) = label.strip_prefix(self.name) else {
            return false;
        };
        let Some(rest) = rest.strip_prefix(": ") else {
            return false;
        };
        let Some(rest) = rest.strip_prefix(self.input) else {
            return false;
        };
        let Some(rest) = rest.strip_prefix(" -> ") else {
            return false;
        };
        rest == self.output
    }
}

/// Wall time to prepare native inputs for every target `--check` checks.
/// The targets prepare in parallel, so this is not a sum of per-target work.
pub const CHECKED_TARGET_PREPARATION: StageMeta = StageMeta::new(
    "native preparation",
    "PublishedTargetPrograms",
    "NativePrograms",
);

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct BoundaryCounts {
    pub input_units: Option<u64>,
    pub input_kind: Option<&'static str>,
    pub output_units: Option<u64>,
    pub output_kind: Option<&'static str>,
}

impl BoundaryCounts {
    pub const fn none() -> Self {
        Self {
            input_units: None,
            input_kind: None,
            output_units: None,
            output_kind: None,
        }
    }

    pub const fn new(
        input_units: u64,
        input_kind: &'static str,
        output_units: u64,
        output_kind: &'static str,
    ) -> Self {
        Self {
            input_units: Some(input_units),
            input_kind: Some(input_kind),
            output_units: Some(output_units),
            output_kind: Some(output_kind),
        }
    }

    pub const fn input(units: u64, kind: &'static str) -> Self {
        Self {
            input_units: Some(units),
            input_kind: Some(kind),
            output_units: None,
            output_kind: None,
        }
    }

    pub const fn output(units: u64, kind: &'static str) -> Self {
        Self {
            input_units: None,
            input_kind: None,
            output_units: Some(units),
            output_kind: Some(kind),
        }
    }

    pub const fn with_input(mut self, units: u64, kind: &'static str) -> Self {
        self.input_units = Some(units);
        self.input_kind = Some(kind);
        self
    }

    pub const fn with_output(mut self, units: u64, kind: &'static str) -> Self {
        self.output_units = Some(units);
        self.output_kind = Some(kind);
        self
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PhaseTiming {
    pub phase: Arc<str>, // Formatted `"name: input -> output"` label; unique within a `CompileTimings`.
    pub microseconds: u128, // Saturating sum of wall time across all `measurements`.
    pub measurements: u64, // Number of completed recordings merged into this row.
    pub input_units: Option<u64>, // Summed input count, or `None` if uncounted or unit kinds disagreed.
    pub input_kind: Option<&'static str>, // Unit label for `input_units` (e.g. `"files"`, `"bytes"`).
    pub output_units: Option<u64>, // Summed output count, or `None` if uncounted or unit kinds disagreed.
    pub output_kind: Option<&'static str>, // Unit label for `output_units`.
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct CompileTimings {
    enabled: bool, // Propagated into child scopes; `false` skips `Instant::now()` and count closures.
    phases: Vec<PhaseTiming>, // First-seen order; each `phase` label appears at most once.
}

impl CompileTimings {
    pub fn enabled() -> Self {
        Self {
            enabled: true,
            phases: Vec::new(),
        }
    }

    pub const fn is_enabled(&self) -> bool {
        self.enabled
    }

    pub fn phases(&self) -> &[PhaseTiming] {
        &self.phases
    }

    pub fn record_result<T, E>(
        &mut self,
        stage: StageMeta,
        work: impl FnOnce() -> Result<T, E>,
    ) -> Result<T, E> {
        self.record_scope(stage, |_| work())
    }

    /// Measure a fallible stage and collect O(1) boundary counts only when timings are enabled.
    pub fn record_result_counted<T, E>(
        &mut self,
        stage: StageMeta,
        work: impl FnOnce() -> Result<T, E>,
        counts: impl FnOnce(&Result<T, E>) -> BoundaryCounts,
    ) -> Result<T, E> {
        self.record_scope_counted(stage, |_| work(), counts)
    }

    /// Measure inclusive wall time while allowing a stage to report its own children.
    pub fn record_scope<T>(&mut self, stage: StageMeta, work: impl FnOnce(&mut Self) -> T) -> T {
        if !self.enabled {
            return work(self);
        }
        let start = Instant::now();
        let result = work(self);
        self.add_completed(stage, start.elapsed().as_micros());
        result
    }

    /// Measure inclusive wall time and attach O(1) boundary counts only when timings are enabled.
    pub fn record_scope_counted<T>(
        &mut self,
        stage: StageMeta,
        work: impl FnOnce(&mut Self) -> T,
        counts: impl FnOnce(&T) -> BoundaryCounts,
    ) -> T {
        if !self.enabled {
            return work(self);
        }
        let start = Instant::now();
        let result = work(self);
        let elapsed = start.elapsed().as_micros();
        let boundary = counts(&result);
        self.add_completed_with_counts(stage, elapsed, boundary);
        result
    }

    pub fn add_completed(&mut self, stage: StageMeta, microseconds: u128) {
        self.add_completed_with_counts(stage, microseconds, BoundaryCounts::none());
    }

    pub fn add_completed_with_counts(
        &mut self,
        stage: StageMeta,
        microseconds: u128,
        counts: BoundaryCounts,
    ) {
        self.add_measurements_with_counts(stage, microseconds, 1, counts);
    }

    pub fn add_measurements_with_counts(
        &mut self,
        stage: StageMeta,
        microseconds: u128,
        measurements: u64,
        counts: BoundaryCounts,
    ) {
        if !self.enabled || measurements == 0 {
            return;
        }
        if let Some(existing) = self
            .phases
            .iter_mut()
            .find(|timing| stage.matches_label(&timing.phase))
        {
            update_phase(existing, microseconds, measurements, counts);
        } else {
            self.phases.push(PhaseTiming {
                phase: Arc::from(stage.label()),
                microseconds,
                measurements,
                input_units: counts.input_units,
                input_kind: counts.input_kind,
                output_units: counts.output_units,
                output_kind: counts.output_kind,
            });
        }
    }

    pub fn extend(&mut self, shared: &Self) {
        if !self.enabled || shared.phases.is_empty() {
            return;
        }
        if self.phases.is_empty() {
            self.phases.clone_from(&shared.phases);
            return;
        }
        // `shared.phases` already holds distinct phase labels, so entries pushed
        // during this loop cannot match later items in `shared.phases`.
        let initial_phase_count = self.phases.len();
        for timing in &shared.phases {
            self.add_phase_within(
                initial_phase_count,
                &timing.phase,
                timing.microseconds,
                timing.measurements,
                BoundaryCounts {
                    input_units: timing.input_units,
                    input_kind: timing.input_kind,
                    output_units: timing.output_units,
                    output_kind: timing.output_kind,
                },
            );
        }
    }

    fn add_phase_within(
        &mut self,
        search_limit: usize,
        phase: &Arc<str>,
        microseconds: u128,
        measurements: u64,
        counts: BoundaryCounts,
    ) {
        if let Some(existing) = self.phases[..search_limit]
            .iter_mut()
            .find(|timing| timing.phase == *phase)
        {
            update_phase(existing, microseconds, measurements, counts);
        } else {
            self.phases.push(PhaseTiming {
                phase: Arc::clone(phase),
                microseconds,
                measurements,
                input_units: counts.input_units,
                input_kind: counts.input_kind,
                output_units: counts.output_units,
                output_kind: counts.output_kind,
            });
        }
    }
}

fn update_phase(
    existing: &mut PhaseTiming,
    microseconds: u128,
    measurements: u64,
    counts: BoundaryCounts,
) {
    existing.microseconds = existing.microseconds.saturating_add(microseconds);
    existing.measurements = existing.measurements.saturating_add(measurements);
    merge_unit(
        &mut existing.input_units,
        &mut existing.input_kind,
        counts.input_units,
        counts.input_kind,
    );
    merge_unit(
        &mut existing.output_units,
        &mut existing.output_kind,
        counts.output_units,
        counts.output_kind,
    );
}

fn merge_unit(
    existing_units: &mut Option<u64>,
    existing_kind: &mut Option<&'static str>,
    incoming_units: Option<u64>,
    incoming_kind: Option<&'static str>,
) {
    let (Some(units), Some(kind)) = (incoming_units, incoming_kind) else {
        return;
    };
    match (*existing_units, *existing_kind) {
        (None, None) => {
            *existing_units = Some(units);
            *existing_kind = Some(kind);
        }
        (Some(prev), Some(prev_kind)) if prev_kind == kind => {
            *existing_units = Some(prev.saturating_add(units));
        }
        // Mismatched unit kinds clear this side to `None` rather than summing incompatible units.
        _ => {
            *existing_units = None;
            *existing_kind = None;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::source::{LEX_FILES, LOAD_FILES, PARSE_FILES};
    use super::{BoundaryCounts, CompileTimings};

    #[test]
    fn repeated_phase_measurements_aggregate_without_reordering() {
        let mut timings = CompileTimings::enabled();
        timings.add_completed(PARSE_FILES, 7);
        timings.add_completed(LOAD_FILES, 13);
        timings.add_completed(PARSE_FILES, 17);

        assert_eq!(timings.phases().len(), 2);
        assert_eq!(timings.phases()[0].phase.as_ref(), PARSE_FILES.label());
        assert_eq!(timings.phases()[0].microseconds, 24);
        assert_eq!(timings.phases()[0].measurements, 2);
        assert_eq!(timings.phases()[1].phase.as_ref(), LOAD_FILES.label());
    }

    #[test]
    fn generic_error_measurement_preserves_the_exact_error() {
        let mut timings = CompileTimings::enabled();
        let result: Result<(), &'static str> =
            timings.record_result(PARSE_FILES, || Err("retained base"));

        assert_eq!(result, Err("retained base"));
        assert_eq!(timings.phases().len(), 1);
        assert_eq!(timings.phases()[0].phase.as_ref(), PARSE_FILES.label());
    }

    #[test]
    fn default_collection_runs_work_without_retaining_measurements() {
        let mut timings = CompileTimings::default();
        assert_eq!(timings.record_result(PARSE_FILES, || Ok::<_, ()>(7)), Ok(7));
        assert_eq!(
            timings.record_result_counted(
                LEX_FILES,
                || Ok::<_, ()>(9),
                |_| panic!("disabled collector must not compute boundary counts"),
            ),
            Ok(9)
        );
        timings.add_completed(LOAD_FILES, 3);
        assert!(timings.phases().is_empty());
    }

    #[test]
    fn shared_work_adds_to_local_measurements_without_enabling_collection() {
        let mut shared = CompileTimings::enabled();
        shared.add_completed_with_counts(
            LOAD_FILES,
            7,
            BoundaryCounts::new(2, "files", 120, "bytes"),
        );
        shared.add_completed_with_counts(
            LOAD_FILES,
            3,
            BoundaryCounts::new(1, "files", 80, "bytes"),
        );
        let mut local = CompileTimings::enabled();
        local.add_completed_with_counts(
            LOAD_FILES,
            3,
            BoundaryCounts::new(3, "files", 300, "bytes"),
        );
        local.extend(&shared);
        assert_eq!(local.phases()[0].microseconds, 13);
        assert_eq!(local.phases()[0].measurements, 3);
        assert_eq!(local.phases()[0].input_units, Some(6));
        assert_eq!(local.phases()[0].input_kind, Some("files"));
        assert_eq!(local.phases()[0].output_units, Some(500));
        assert_eq!(local.phases()[0].output_kind, Some("bytes"));
        assert_eq!(shared.phases()[0].microseconds, 10);
        assert_eq!(shared.phases()[0].input_units, Some(3));
        assert_eq!(shared.phases()[0].output_units, Some(200));
        let mut disabled = CompileTimings::default();
        disabled.extend(&shared);
        assert!(disabled.phases().is_empty());
    }

    #[test]
    fn boundary_counts_preserve_partial_updates_and_drop_mismatched_kinds() {
        let mut timings = CompileTimings::enabled();
        timings.add_completed_with_counts(
            LEX_FILES,
            10,
            BoundaryCounts::new(100, "bytes", 25, "tokens"),
        );
        // Uncounted update preserves existing counts.
        timings.add_completed(LEX_FILES, 5);
        assert_eq!(timings.phases()[0].input_units, Some(100));
        assert_eq!(timings.phases()[0].output_units, Some(25));
        // Partial output-only update sums output without disturbing input.
        timings.add_completed_with_counts(LEX_FILES, 4, BoundaryCounts::output(15, "tokens"));
        assert_eq!(timings.phases()[0].input_units, Some(100));
        assert_eq!(timings.phases()[0].output_units, Some(40));
        // Mismatched kind clears only that side rather than adding incompatible units.
        timings.add_completed_with_counts(LEX_FILES, 1, BoundaryCounts::input(2, "files"));
        assert_eq!(timings.phases()[0].input_units, None);
        assert_eq!(timings.phases()[0].input_kind, None);
        assert_eq!(timings.phases()[0].output_units, Some(40));
        assert_eq!(timings.phases()[0].output_kind, Some("tokens"));
    }

    #[test]
    fn extend_empty_and_mixed_phases_preserves_order_and_merges_overlaps() {
        let mut shared = CompileTimings::enabled();
        shared.add_completed(LOAD_FILES, 10);
        shared.add_completed(PARSE_FILES, 11);

        let mut empty_target = CompileTimings::enabled();
        empty_target.extend(&shared);
        assert_eq!(empty_target.phases().len(), 2);
        assert_eq!(empty_target.phases()[0].phase.as_ref(), LOAD_FILES.label());
        assert_eq!(empty_target.phases()[0].microseconds, 10);
        assert_eq!(empty_target.phases()[1].phase.as_ref(), PARSE_FILES.label());
        assert_eq!(empty_target.phases()[1].microseconds, 11);

        let mut mixed_target = CompileTimings::enabled();
        mixed_target.add_completed(LEX_FILES, 4);
        mixed_target.add_completed(LOAD_FILES, 5);
        mixed_target.extend(&shared);
        assert_eq!(mixed_target.phases().len(), 3);
        assert_eq!(mixed_target.phases()[0].phase.as_ref(), LEX_FILES.label());
        assert_eq!(mixed_target.phases()[0].microseconds, 4);
        assert_eq!(mixed_target.phases()[1].phase.as_ref(), LOAD_FILES.label());
        assert_eq!(mixed_target.phases()[1].microseconds, 15);
        assert_eq!(mixed_target.phases()[1].measurements, 2);
        assert_eq!(mixed_target.phases()[2].phase.as_ref(), PARSE_FILES.label());
        assert_eq!(mixed_target.phases()[2].microseconds, 11);
    }
}
