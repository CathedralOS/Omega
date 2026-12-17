//! Execute a source-authenticated call using the common Build interpreter and its actual sponsor.

// execution_requirements sorts and deduplicates applications and emits
// conditions once per declaration, in ID order. Reuse either allocation.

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
