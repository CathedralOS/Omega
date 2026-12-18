// Support module for `driver`: records invocation-local stage timings and
// test-support operation counters across native lowering through image emission
// without feeding back into semantic inputs, reuse decisions, or admission.
// Failed invocations still flush their entered stages on `Drop`, and private
// callable bodies remain visible as separate `NativePipelineUnit::Callable` scopes.

use std::sync::atomic::AtomicU64;
#[cfg(feature = "test-support")]
use std::sync::{
    Mutex,
    atomic::{AtomicBool, Ordering},
};
use target::TargetProfile;

use artifacts::compile_timings::{BoundaryCounts, CompileTimings, StageMeta};

#[derive(Clone, Default)]
pub(crate) struct NativeTimings {
    rows: Option<std::sync::Arc<std::sync::Mutex<CompileTimings>>>, // `None` disables timing with zero lock or clock overhead.
    #[cfg(feature = "graph-probes")]
    pub(super) occupied: Option<std::sync::Arc<AtomicU64>>, // Shared across worker threads for one frontier probe pass.
}

impl NativeTimings {
    pub(crate) fn child(&self) -> Self {
        Self {
            rows: self
                .rows
                .as_ref()
                .map(|_| std::sync::Arc::new(std::sync::Mutex::new(CompileTimings::enabled()))),
            #[cfg(feature = "graph-probes")]
            occupied: None,
        }
    }

    pub(crate) fn include(&self, child: Self) {
        if let Some(rows) = &self.rows {
            child.report(&mut rows.lock().expect("native stage timings"));
        }
    }

    pub(crate) fn for_request(timings: &CompileTimings) -> Self {
        Self {
            rows: timings
                .is_enabled()
                .then(|| std::sync::Arc::new(std::sync::Mutex::new(CompileTimings::enabled()))),
            #[cfg(feature = "graph-probes")]
            occupied: None,
        }
    }

    pub(crate) fn is_enabled(&self) -> bool {
        self.rows.is_some()
    }

    pub(crate) fn measure_counted<T>(
        &self,
        stage: StageMeta,
        run: impl FnOnce() -> T,
        counts: impl FnOnce(&T) -> BoundaryCounts,
    ) -> T {
        let Some(rows) = &self.rows else { return run() };
        let started = std::time::Instant::now();
        let result = run();
        let elapsed = started.elapsed().as_micros();
        let boundary = counts(&result);
        rows.lock()
            .expect("native stage timings")
            .add_completed_with_counts(stage, elapsed, boundary);
        result
    }

    pub(crate) fn report(&self, timings: &mut CompileTimings) {
        if let Some(rows) = &self.rows {
            timings.extend(&rows.lock().expect("native stage timings"));
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NativePipelineUnit {
    Application,
    Callable,
}

#[cfg(feature = "test-support")]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NativePipelineInvocation {
    pub profile: TargetProfile,
    pub unit: NativePipelineUnit,
    pub stages: [u64; 7],
    pub fragment_emission_attempts: u64,
    pub image_emission_attempts: u64,
    pub completed: bool,
}

#[cfg(feature = "test-support")]
static ENABLED: AtomicBool = AtomicBool::new(false);
#[cfg(feature = "test-support")]
static INVOCATIONS: Mutex<Vec<NativePipelineInvocation>> = Mutex::new(Vec::new());

#[cfg(feature = "test-support")]
pub fn native_pipeline_invocations() -> Vec<NativePipelineInvocation> {
    ENABLED.store(true, Ordering::Relaxed);
    INVOCATIONS
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        .clone()
}

#[derive(Clone, Copy)]
pub enum NativePipelineStage {
    TargetBoundProgramToAbstract = 0,
    AbstractToTarget = 1,
    InstructionSelection = 2,
    SelectedOptimization = 3,
    RegisterAllocation = 4,
    SelectedFormEncoding = 5,
    ResolvedLayout = 6,
    FragmentEmission = 7,
    ImageEmission = 8,
}

pub struct NativePipelineObservation {
    #[cfg(feature = "test-support")]
    profile: TargetProfile,
    #[cfg(feature = "test-support")]
    unit: NativePipelineUnit,
    pub(crate) timings: NativeTimings,
    counts: [AtomicU64; 9], // Indexed by `NativePipelineStage as usize`.
    #[cfg(feature = "test-support")]
    completed: AtomicBool,
}

impl NativePipelineObservation {
    pub fn new(profile: TargetProfile, unit: NativePipelineUnit) -> Self {
        #[cfg(not(feature = "test-support"))]
        let _ = (profile, unit);
        Self {
            #[cfg(feature = "test-support")]
            profile,
            #[cfg(feature = "test-support")]
            unit,
            timings: NativeTimings::default(),
            counts: std::array::from_fn(|_| AtomicU64::new(0)),
            #[cfg(feature = "test-support")]
            completed: AtomicBool::new(false),
        }
    }

    pub fn counter(&self, stage: NativePipelineStage) -> &AtomicU64 {
        &self.counts[stage as usize]
    }

    pub fn enter(&self, stage: NativePipelineStage) {
        #[cfg(feature = "test-support")]
        self.counts[stage as usize].fetch_add(1, Ordering::Relaxed);
        #[cfg(not(feature = "test-support"))]
        let _ = stage;
    }

    pub fn complete(&self) {
        #[cfg(feature = "test-support")]
        self.completed.store(true, Ordering::Relaxed);
    }
}

#[cfg(feature = "test-support")]
impl Drop for NativePipelineObservation {
    fn drop(&mut self) {
        if !ENABLED.load(Ordering::Relaxed) {
            return;
        }
        let observation = NativePipelineInvocation {
            profile: self.profile,
            unit: self.unit,
            stages: std::array::from_fn(|stage| self.counts[stage].load(Ordering::Relaxed)),
            fragment_emission_attempts: self.counts[NativePipelineStage::FragmentEmission as usize]
                .load(Ordering::Relaxed),
            image_emission_attempts: self.counts[NativePipelineStage::ImageEmission as usize]
                .load(Ordering::Relaxed),
            completed: self.completed.load(Ordering::Relaxed),
        };
        INVOCATIONS
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .push(observation);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn native_timings_skips_measurement_when_disabled_and_reports_when_enabled() {
        let disabled_request = CompileTimings::default();
        let disabled = NativeTimings::for_request(&disabled_request);
        assert!(!disabled.is_enabled());
        let mut counts_called = false;
        let value = disabled.measure_counted(
            StageMeta::new("Native 04", "AbstractOperations", "TargetOperations"),
            || 42u64,
            |_| {
                counts_called = true;
                BoundaryCounts::none()
            },
        );
        assert_eq!(value, 42);
        assert!(!counts_called);

        let mut enabled_request = CompileTimings::enabled();
        let enabled = NativeTimings::for_request(&enabled_request);
        assert!(enabled.is_enabled());
        let value = enabled.measure_counted(
            StageMeta::new("Native 04", "AbstractOperations", "TargetOperations"),
            || 7u64,
            |result| BoundaryCounts::output(*result, "target_ops"),
        );
        assert_eq!(value, 7);
        enabled.report(&mut enabled_request);
        assert_eq!(enabled_request.phases().len(), 1);
    }
}
