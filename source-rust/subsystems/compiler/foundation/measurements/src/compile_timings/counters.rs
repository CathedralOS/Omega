// Process-wide Build activation counters for regression tests.
//
// These relaxed atomics count Build activations across the process. They are
// not semantic authority or per-invocation snapshots when compilations overlap.

static SOURCE_BUILD_EXECUTIONS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static PROVIDER_DEFAULT_EXECUTIONS: std::sync::atomic::AtomicU64 =
    std::sync::atomic::AtomicU64::new(0);

// Process-wide deterministic compiler work counters for regression budgets.
//
// Each counter tracks a load-bearing unit of compiler work whose blowup caused
// multi-second cold-compile regressions. They are relaxed atomics for single-
// invocation reporting (`--timings`) and deterministic budget tests, never
// semantic authority.
static KERNEL_VERIFICATIONS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static JOIN_PREPARES: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static JOIN_PLAN_DISCARDS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static RESULT_SUMMARY_EVALS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static COMPILE_TIME_JUDGMENTS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static LOWERED_MACHINES: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CompileWorkCounters {
    pub kernel_verifications: u64,
    pub join_prepares: u64,
    pub join_plan_discards: u64,
    pub result_summary_evals: u64,
    pub compile_time_judgments: u64,
    pub lowered_machines: u64,
}

pub fn compile_work_counters() -> CompileWorkCounters {
    use std::sync::atomic::Ordering::Relaxed;
    CompileWorkCounters {
        kernel_verifications: KERNEL_VERIFICATIONS.load(Relaxed),
        join_prepares: JOIN_PREPARES.load(Relaxed),
        join_plan_discards: JOIN_PLAN_DISCARDS.load(Relaxed),
        result_summary_evals: RESULT_SUMMARY_EVALS.load(Relaxed),
        compile_time_judgments: COMPILE_TIME_JUDGMENTS.load(Relaxed),
        lowered_machines: LOWERED_MACHINES.load(Relaxed),
    }
}

pub fn record_kernel_verification() {
    KERNEL_VERIFICATIONS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
}

pub fn record_join_prepare() {
    JOIN_PREPARES.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
}

pub fn record_join_plan_discard() {
    JOIN_PLAN_DISCARDS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
}

pub fn record_result_summary_eval() {
    RESULT_SUMMARY_EVALS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
}

pub fn record_compile_time_judgment() {
    COMPILE_TIME_JUDGMENTS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
}

pub fn record_lowered_machines(count: usize) {
    LOWERED_MACHINES.fetch_add(count as u64, std::sync::atomic::Ordering::Relaxed);
}

#[derive(Clone, Copy, Debug)]
pub enum BuildExecutionPurpose {
    Source,           // Original program or package companion, including its compiler default.
    ProviderDefaults, // Separate captured companion supplying provider defaults.
}

#[doc(hidden)]
pub fn source_build_execution_count() -> u64 {
    SOURCE_BUILD_EXECUTIONS.load(std::sync::atomic::Ordering::Relaxed)
}

#[doc(hidden)]
pub fn provider_defaults_execution_count() -> u64 {
    PROVIDER_DEFAULT_EXECUTIONS.load(std::sync::atomic::Ordering::Relaxed)
}

pub fn record_build_execution(purpose: BuildExecutionPurpose) {
    let counter = match purpose {
        BuildExecutionPurpose::Source => &SOURCE_BUILD_EXECUTIONS,
        BuildExecutionPurpose::ProviderDefaults => &PROVIDER_DEFAULT_EXECUTIONS,
    };
    counter.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn each_purpose_counts_only_its_own_build_executions() {
        let sources = source_build_execution_count();
        let providers = provider_defaults_execution_count();
        record_build_execution(BuildExecutionPurpose::Source);
        assert!(source_build_execution_count() > sources);
        record_build_execution(BuildExecutionPurpose::ProviderDefaults);
        assert!(provider_defaults_execution_count() > providers);
    }

    #[test]
    fn compile_work_counters_record_each_category_independently() {
        let before = compile_work_counters();
        record_kernel_verification();
        record_join_prepare();
        record_join_plan_discard();
        record_result_summary_eval();
        record_compile_time_judgment();
        record_lowered_machines(3);
        let after = compile_work_counters();
        assert!(after.kernel_verifications > before.kernel_verifications);
        assert!(after.join_prepares > before.join_prepares);
        assert!(after.join_plan_discards > before.join_plan_discards);
        assert!(after.result_summary_evals > before.result_summary_evals);
        assert!(after.compile_time_judgments > before.compile_time_judgments);
        assert!(after.lowered_machines >= before.lowered_machines + 3);
    }
}
