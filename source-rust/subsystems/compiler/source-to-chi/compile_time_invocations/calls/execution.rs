// Constructs the pure Terminal Psi sponsor account used to meter compile-time calls.

// Pure compile-time calls get a fixed work budget (`PURE_PSI_WORK_BUDGET`) and
// single-invocation limits (`1, 1, 1`), while unbounded storage limits
// (`u64::MAX`) leave memory bounds to the work schedule itself.
pub(crate) fn pure_terminal_invocation_account()
-> Result<build_model::accounting::EvaluationInvocationAccount, String> {
    let limits = build_model::contracts::BuildEvaluationSponsorLimits::new(
        build_time_evaluation::scalars::PURE_PSI_WORK_BUDGET,
        1,
        1,
        1,
        u64::MAX,
        u64::MAX,
        u64::MAX,
        u64::MAX,
    )
    .ok_or("pure invocation limits are invalid")?;
    let measurement = build_model::contracts::EvaluationMeasurementIdentity::TerminalPsi {
        work_schedule: terminal_work::WorkSchedule::CURRENT.identity(),
        storage_schedule: build_model::contracts::TerminalStorageScheduleIdentity::CURRENT,
    };
    build_model::accounting::BuildEvaluationSponsor::new_with_measurement(limits, measurement)
        .map_err(|error| format!("pure invocation sponsor: {error:?}"))?
        .begin_invocation(
            measurement,
            build_time_evaluation::scalars::PURE_PSI_WORK_BUDGET,
        )
        .map_err(|error| format!("pure invocation account: {error:?}"))
}
