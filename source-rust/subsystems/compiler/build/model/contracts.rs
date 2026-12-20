// We define immutable measurement identities, sponsor limit ceilings, and
// validated usage telemetry records for compile-time Build execution without
// carrying any live locks, sponsors, or leases.
use semantic_vocabulary::WorkScheduleIdentity;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EvaluationResource {
    Work,
    LiveStorage,
    ResultCustody,
    BuildLog,
    FilesystemAttempts,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EvaluationAccountingError {
    UnsupportedMeasurementIdentity,
    MeasurementSponsorMismatch,
    ZeroInvocationWorkBudget,
    AccountUnavailable,
    CounterOverflow(EvaluationResource),
    BudgetExhausted(EvaluationResource),
    LeaseReleaseExceedsReservation,
    LeaseAccountMismatch,
}

impl std::fmt::Display for EvaluationAccountingError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::UnsupportedMeasurementIdentity => {
                formatter.write_str("unsupported evaluation measurement identity")
            }
            Self::MeasurementSponsorMismatch => {
                formatter.write_str("invocation measurement differs from its aggregate sponsor")
            }
            Self::ZeroInvocationWorkBudget => {
                formatter.write_str("evaluation invocation work budget is zero")
            }
            Self::AccountUnavailable => formatter.write_str("evaluation account is unavailable"),
            Self::CounterOverflow(resource) => {
                write!(formatter, "evaluation {resource:?} accounting overflowed")
            }
            Self::BudgetExhausted(resource) => {
                write!(formatter, "evaluation {resource:?} budget exhausted")
            }
            Self::LeaseReleaseExceedsReservation => {
                formatter.write_str("lease release exceeds held storage")
            }
            Self::LeaseAccountMismatch => {
                formatter.write_str("storage leases belong to different invocations")
            }
        }
    }
}
impl std::error::Error for EvaluationAccountingError {}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TerminalStorageScheduleIdentity(u32);

impl record_storage::Record for TerminalStorageScheduleIdentity {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.record(|output| self.0.write(output))
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        input.record(|input| {
            let marker = u32::read(input)?;
            Self::new(marker)
                .ok_or_else(|| input.error("terminal storage schedule marker must be nonzero"))
        })
    }
}

impl TerminalStorageScheduleIdentity {
    pub const CURRENT: Self = Self(1);
    pub const fn new(marker: u32) -> Option<Self> {
        if marker == 0 {
            None
        } else {
            Some(Self(marker))
        }
    }
    pub const fn marker(self) -> u32 {
        self.0
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum EvaluationMeasurementIdentity {
    TerminalPsi {
        work_schedule: WorkScheduleIdentity,
        storage_schedule: TerminalStorageScheduleIdentity,
    },
}

impl EvaluationMeasurementIdentity {
    pub fn current() -> Self {
        Self::TerminalPsi {
            work_schedule: WorkScheduleIdentity::new(1).expect("schedule marker 1 is nonzero"),
            storage_schedule: TerminalStorageScheduleIdentity::CURRENT,
        }
    }

    pub const fn is_current(self) -> bool {
        match self {
            Self::TerminalPsi {
                work_schedule,
                storage_schedule,
            } => work_schedule.marker() == 1 && storage_schedule.marker() == 1,
        }
    }

    // @Volatile: schema `8` and schedule markers `1` must stay in sync with
    // `EvaluationInvocationAccount::snapshot` in `accounting/invocation.rs`.
    pub const fn is_supported(self, schema: u32, schedule: u32) -> bool {
        match self {
            Self::TerminalPsi {
                work_schedule,
                storage_schedule,
            } => {
                schema == 8
                    && schedule == work_schedule.marker()
                    && work_schedule.marker() == 1
                    && storage_schedule.marker() == 1
            }
        }
    }
}

// @Volatile: bump when changing the ceiling fields on `BuildEvaluationSponsorLimits`.
pub const BUILD_EVALUATION_SPONSOR_LIMITS_SCHEMA_VERSION: u32 = 7;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BuildEvaluationSponsorLimits {
    work_budget: u64,
    maximum_build_log_bytes: u64,
    maximum_filesystem_operation_attempts: u64,
    maximum_live_filesystem_handles: u64,
    maximum_live_storage_cells: u64,
    maximum_live_payload_bytes: u64,
    maximum_result_storage_cells: u64,
    maximum_result_payload_bytes: u64,
}

impl record_storage::Record for BuildEvaluationSponsorLimits {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.record(|output| {
            self.work_budget.write(output)?;
            self.maximum_build_log_bytes.write(output)?;
            self.maximum_filesystem_operation_attempts.write(output)?;
            self.maximum_live_filesystem_handles.write(output)?;
            self.maximum_live_storage_cells.write(output)?;
            self.maximum_live_payload_bytes.write(output)?;
            self.maximum_result_storage_cells.write(output)?;
            self.maximum_result_payload_bytes.write(output)
        })
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        input.record(|input| {
            let work_budget = u64::read(input)?;
            let maximum_build_log_bytes = u64::read(input)?;
            let maximum_filesystem_operation_attempts = u64::read(input)?;
            let maximum_live_filesystem_handles = u64::read(input)?;
            let maximum_live_storage_cells = u64::read(input)?;
            let maximum_live_payload_bytes = u64::read(input)?;
            let maximum_result_storage_cells = u64::read(input)?;
            let maximum_result_payload_bytes = u64::read(input)?;
            Self::new(
                work_budget,
                maximum_build_log_bytes,
                maximum_filesystem_operation_attempts,
                maximum_live_filesystem_handles,
                maximum_live_storage_cells,
                maximum_live_payload_bytes,
                maximum_result_storage_cells,
                maximum_result_payload_bytes,
            )
            .ok_or_else(|| input.error("build evaluation sponsor limits must all be nonzero"))
        })
    }
}

impl BuildEvaluationSponsorLimits {
    pub const fn new(
        work_budget: u64,
        maximum_build_log_bytes: u64,
        maximum_filesystem_operation_attempts: u64,
        maximum_live_filesystem_handles: u64,
        maximum_live_storage_cells: u64,
        maximum_live_payload_bytes: u64,
        maximum_result_storage_cells: u64,
        maximum_result_payload_bytes: u64,
    ) -> Option<Self> {
        if work_budget == 0
            || maximum_build_log_bytes == 0
            || maximum_filesystem_operation_attempts == 0
            || maximum_live_filesystem_handles == 0
            || maximum_live_storage_cells == 0
            || maximum_live_payload_bytes == 0
            || maximum_result_storage_cells == 0
            || maximum_result_payload_bytes == 0
        {
            return None;
        }
        Some(Self {
            work_budget,
            maximum_build_log_bytes,
            maximum_filesystem_operation_attempts,
            maximum_live_filesystem_handles,
            maximum_live_storage_cells,
            maximum_live_payload_bytes,
            maximum_result_storage_cells,
            maximum_result_payload_bytes,
        })
    }

    pub const fn schema_version(self) -> u32 {
        BUILD_EVALUATION_SPONSOR_LIMITS_SCHEMA_VERSION
    }

    pub const fn work_budget(self) -> u64 {
        self.work_budget
    }

    pub const fn maximum_build_log_bytes(self) -> u64 {
        self.maximum_build_log_bytes
    }

    pub const fn maximum_filesystem_operation_attempts(self) -> u64 {
        self.maximum_filesystem_operation_attempts
    }

    pub const fn maximum_live_filesystem_handles(self) -> u64 {
        self.maximum_live_filesystem_handles
    }

    pub const fn maximum_live_storage_cells(self) -> u64 {
        self.maximum_live_storage_cells
    }

    pub const fn maximum_live_payload_bytes(self) -> u64 {
        self.maximum_live_payload_bytes
    }

    pub const fn maximum_result_storage_cells(self) -> u64 {
        self.maximum_result_storage_cells
    }

    pub const fn maximum_result_payload_bytes(self) -> u64 {
        self.maximum_result_payload_bytes
    }

    pub const fn maximum_live_cells(self) -> u64 {
        self.maximum_live_storage_cells()
    }

    pub const fn maximum_live_text_bytes(self) -> u64 {
        self.maximum_live_payload_bytes()
    }

    pub const fn maximum_result_cells(self) -> u64 {
        self.maximum_result_storage_cells()
    }

    pub const fn maximum_result_text_bytes(self) -> u64 {
        self.maximum_result_payload_bytes()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BuildEvaluationUsage {
    pub measurement: EvaluationMeasurementIdentity, // Engine work/storage schedules that produced these counters.
    pub usage_schema_version: u32, // Must equal `8` for the current `TerminalPsi` measurement.
    pub step_schedule_marker: u32, // Must match `measurement`'s `work_schedule.marker()`.
    pub invocation_work_budget: u64, // Deterministic ceiling applied to the single evaluation, not a CPU limit.
    pub sponsor_schema_version: Option<u32>, // Shared sponsor-limit schema for package review; `None` for standalone compilation.
    pub session_work_budget: Option<u64>, // Aggregate deterministic work available to the complete sponsored review session.
    pub session_build_log_byte_ceiling: Option<u64>, // Aggregate compiler-owned BuildLog bytes available to the session.
    pub session_filesystem_attempt_ceiling: Option<u64>, // Aggregate canonical filesystem operation attempts available to the session.
    pub session_live_filesystem_handle_ceiling: Option<u64>, // Maximum concurrent filesystem resources across the session.
    pub session_live_storage_cell_ceiling: Option<u64>, // Maximum concurrent logical storage cells across the session.
    pub session_live_payload_byte_ceiling: Option<u64>, // Maximum concurrent logical bytes in owned payload backings across the session.
    pub session_result_storage_cell_ceiling: Option<u64>, // Aggregate recursive result cells admitted across the session.
    pub session_result_payload_byte_ceiling: Option<u64>, // Aggregate owned result payload bytes admitted across the session.
    pub session_peak_live_filesystem_handles: u64, // Highest concurrent filesystem-handle reservation count observed in the session.
    pub session_peak_live_storage_cells: u64, // Highest concurrent logical storage-cell reservation count observed in the session.
    pub session_peak_live_payload_bytes: u64, // Highest concurrent owned payload-byte reservation count observed in the session.
    pub work_units: u64,                      // Work consumed by this build-machine evaluation.
    pub build_log_bytes: u64,                 // BuildLog bytes emitted by this evaluation.
    pub filesystem_operation_attempts: u64, // Filesystem operation attempts retained by this evaluation.
    pub peak_live_storage_cells: u64, // Maximum concurrent logical storage cells during this evaluation.
    pub peak_live_payload_bytes: u64, // Maximum concurrent logical bytes in owned payload backings during this evaluation.
    pub result_storage_cells: u64,    // Recursive result cells admitted by this evaluation.
    pub result_payload_bytes: u64,    // Owned result payload bytes admitted by this evaluation.
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BuildEvaluationUsageError {
    UnsupportedMeasurementIdentity,
    MeasurementSponsorMismatch,
    UnsupportedSponsorSchema,
    ZeroInvocationWorkBudget,
    InvocationWorkBudgetExceeded,
    UnsponsoredSessionUsage,
    ZeroSessionWorkBudget,
    ZeroSessionBuildLogCeiling,
    ZeroSessionFilesystemAttemptCeiling,
    ZeroLiveFilesystemHandleCeiling,
    ZeroLiveStorageCellCeiling,
    ZeroLivePayloadByteCeiling,
    ZeroResultStorageCellCeiling,
    ZeroResultPayloadByteCeiling,
    SessionWorkBudgetExceeded,
    SessionBuildLogExceeded,
    SessionFilesystemAttemptsExceeded,
    LiveFilesystemHandlesExceeded,
    LiveStorageCellsExceeded,
    InvocationStoragePeakExceedsSession,
    LivePayloadBytesExceeded,
    InvocationPayloadPeakExceedsSession,
    ResultStorageCellsExceeded,
    ResultPayloadBytesExceeded,
    IncompleteSponsorIdentity,
}

impl BuildEvaluationUsage {
    pub fn validate(&self) -> Result<(), BuildEvaluationUsageError> {
        if !self
            .measurement
            .is_supported(self.usage_schema_version, self.step_schedule_marker)
        {
            return Err(BuildEvaluationUsageError::UnsupportedMeasurementIdentity);
        }
        if self.invocation_work_budget == 0 {
            return Err(BuildEvaluationUsageError::ZeroInvocationWorkBudget);
        }
        if self.work_units > self.invocation_work_budget {
            return Err(BuildEvaluationUsageError::InvocationWorkBudgetExceeded);
        }
        if self
            .sponsor_schema_version
            .is_some_and(|schema| schema != BUILD_EVALUATION_SPONSOR_LIMITS_SCHEMA_VERSION)
        {
            return Err(BuildEvaluationUsageError::UnsupportedSponsorSchema);
        }
        // Sponsor fields are all-or-nothing: standalone records leave every
        // ceiling `None` and must report zero session peaks, while sponsored
        // records must supply every ceiling as nonzero.
        match (
            self.sponsor_schema_version,
            self.session_work_budget,
            self.session_build_log_byte_ceiling,
            self.session_filesystem_attempt_ceiling,
            self.session_live_filesystem_handle_ceiling,
            self.session_live_storage_cell_ceiling,
            self.session_live_payload_byte_ceiling,
            self.session_result_storage_cell_ceiling,
            self.session_result_payload_byte_ceiling,
        ) {
            (None, None, None, None, None, None, None, None, None) => {
                if self.session_peak_live_filesystem_handles != 0
                    || self.session_peak_live_storage_cells != 0
                    || self.session_peak_live_payload_bytes != 0
                {
                    return Err(BuildEvaluationUsageError::UnsponsoredSessionUsage);
                }
            }
            (Some(_), Some(0), Some(_), Some(_), Some(_), Some(_), Some(_), Some(_), Some(_)) => {
                return Err(BuildEvaluationUsageError::ZeroSessionWorkBudget);
            }
            (Some(_), Some(_), Some(0), Some(_), Some(_), Some(_), Some(_), Some(_), Some(_)) => {
                return Err(BuildEvaluationUsageError::ZeroSessionBuildLogCeiling);
            }
            (Some(_), Some(_), Some(_), Some(0), Some(_), Some(_), Some(_), Some(_), Some(_)) => {
                return Err(BuildEvaluationUsageError::ZeroSessionFilesystemAttemptCeiling);
            }
            (Some(_), Some(_), Some(_), Some(_), Some(0), Some(_), Some(_), Some(_), Some(_)) => {
                return Err(BuildEvaluationUsageError::ZeroLiveFilesystemHandleCeiling);
            }
            (Some(_), Some(_), Some(_), Some(_), Some(_), Some(0), Some(_), Some(_), Some(_)) => {
                return Err(BuildEvaluationUsageError::ZeroLiveStorageCellCeiling);
            }
            (Some(_), Some(_), Some(_), Some(_), Some(_), Some(_), Some(0), Some(_), Some(_)) => {
                return Err(BuildEvaluationUsageError::ZeroLivePayloadByteCeiling);
            }
            (Some(_), Some(_), Some(_), Some(_), Some(_), Some(_), Some(_), Some(0), Some(_)) => {
                return Err(BuildEvaluationUsageError::ZeroResultStorageCellCeiling);
            }
            (Some(_), Some(_), Some(_), Some(_), Some(_), Some(_), Some(_), Some(_), Some(0)) => {
                return Err(BuildEvaluationUsageError::ZeroResultPayloadByteCeiling);
            }
            (
                Some(_),
                Some(session_ceiling),
                Some(build_log_ceiling),
                Some(filesystem_attempt_ceiling),
                Some(live_filesystem_handle_ceiling),
                Some(live_storage_cell_ceiling),
                Some(live_payload_byte_ceiling),
                Some(result_storage_cell_ceiling),
                Some(result_payload_byte_ceiling),
            ) => {
                if self.work_units > session_ceiling {
                    return Err(BuildEvaluationUsageError::SessionWorkBudgetExceeded);
                }
                if self.build_log_bytes > build_log_ceiling {
                    return Err(BuildEvaluationUsageError::SessionBuildLogExceeded);
                }
                if self.filesystem_operation_attempts > filesystem_attempt_ceiling {
                    return Err(BuildEvaluationUsageError::SessionFilesystemAttemptsExceeded);
                }
                if self.session_peak_live_filesystem_handles > live_filesystem_handle_ceiling {
                    return Err(BuildEvaluationUsageError::LiveFilesystemHandlesExceeded);
                }
                if self.session_peak_live_storage_cells > live_storage_cell_ceiling
                    || self.peak_live_storage_cells > live_storage_cell_ceiling
                {
                    return Err(BuildEvaluationUsageError::LiveStorageCellsExceeded);
                }
                if self.peak_live_storage_cells > self.session_peak_live_storage_cells {
                    return Err(BuildEvaluationUsageError::InvocationStoragePeakExceedsSession);
                }
                if self.session_peak_live_payload_bytes > live_payload_byte_ceiling
                    || self.peak_live_payload_bytes > live_payload_byte_ceiling
                {
                    return Err(BuildEvaluationUsageError::LivePayloadBytesExceeded);
                }
                if self.peak_live_payload_bytes > self.session_peak_live_payload_bytes {
                    return Err(BuildEvaluationUsageError::InvocationPayloadPeakExceedsSession);
                }
                if self.result_storage_cells > result_storage_cell_ceiling {
                    return Err(BuildEvaluationUsageError::ResultStorageCellsExceeded);
                }
                if self.result_payload_bytes > result_payload_byte_ceiling {
                    return Err(BuildEvaluationUsageError::ResultPayloadBytesExceeded);
                }
            }
            _ => {
                return Err(BuildEvaluationUsageError::IncompleteSponsorIdentity);
            }
        }
        Ok(())
    }
}

impl record_storage::Record for BuildEvaluationUsage {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.record(|output| {
            self.measurement.write(output)?;
            self.usage_schema_version.write(output)?;
            self.step_schedule_marker.write(output)?;
            self.invocation_work_budget.write(output)?;
            self.sponsor_schema_version.write(output)?;
            self.session_work_budget.write(output)?;
            self.session_build_log_byte_ceiling.write(output)?;
            self.session_filesystem_attempt_ceiling.write(output)?;
            self.session_live_filesystem_handle_ceiling.write(output)?;
            self.session_live_storage_cell_ceiling.write(output)?;
            self.session_live_payload_byte_ceiling.write(output)?;
            self.session_result_storage_cell_ceiling.write(output)?;
            self.session_result_payload_byte_ceiling.write(output)?;
            self.session_peak_live_filesystem_handles.write(output)?;
            self.session_peak_live_storage_cells.write(output)?;
            self.session_peak_live_payload_bytes.write(output)?;
            self.work_units.write(output)?;
            self.build_log_bytes.write(output)?;
            self.filesystem_operation_attempts.write(output)?;
            self.peak_live_storage_cells.write(output)?;
            self.peak_live_payload_bytes.write(output)?;
            self.result_storage_cells.write(output)?;
            self.result_payload_bytes.write(output)
        })
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        input.record(|input| {
            let usage = Self {
                measurement: EvaluationMeasurementIdentity::read(input)?,
                usage_schema_version: u32::read(input)?,
                step_schedule_marker: u32::read(input)?,
                invocation_work_budget: u64::read(input)?,
                sponsor_schema_version: Option::<u32>::read(input)?,
                session_work_budget: Option::<u64>::read(input)?,
                session_build_log_byte_ceiling: Option::<u64>::read(input)?,
                session_filesystem_attempt_ceiling: Option::<u64>::read(input)?,
                session_live_filesystem_handle_ceiling: Option::<u64>::read(input)?,
                session_live_storage_cell_ceiling: Option::<u64>::read(input)?,
                session_live_payload_byte_ceiling: Option::<u64>::read(input)?,
                session_result_storage_cell_ceiling: Option::<u64>::read(input)?,
                session_result_payload_byte_ceiling: Option::<u64>::read(input)?,
                session_peak_live_filesystem_handles: u64::read(input)?,
                session_peak_live_storage_cells: u64::read(input)?,
                session_peak_live_payload_bytes: u64::read(input)?,
                work_units: u64::read(input)?,
                build_log_bytes: u64::read(input)?,
                filesystem_operation_attempts: u64::read(input)?,
                peak_live_storage_cells: u64::read(input)?,
                peak_live_payload_bytes: u64::read(input)?,
                result_storage_cells: u64::read(input)?,
                result_payload_bytes: u64::read(input)?,
            };
            usage.validate().map_err(|error| {
                input.error(format!("invalid build evaluation usage: {error:?}"))
            })?;
            Ok(usage)
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(record_storage::Record)]
    struct RawStorageSchedule(u32);

    #[derive(record_storage::Record)]
    struct RawSponsorLimits {
        work_budget: u64,
        maximum_build_log_bytes: u64,
        maximum_filesystem_operation_attempts: u64,
        maximum_live_filesystem_handles: u64,
        maximum_live_storage_cells: u64,
        maximum_live_payload_bytes: u64,
        maximum_result_storage_cells: u64,
        maximum_result_payload_bytes: u64,
    }

    #[test]
    fn contracts_wire_decode_preserves_layout_and_rejects_invalid_records() {
        // TerminalStorageScheduleIdentity: valid round-trip + wire parity + zero rejection.
        let valid_schedule = TerminalStorageScheduleIdentity::CURRENT;
        let schedule_bytes = record_storage::encode(&valid_schedule, Default::default()).unwrap();
        assert_eq!(
            schedule_bytes,
            record_storage::encode(&RawStorageSchedule(1), Default::default()).unwrap()
        );
        assert_eq!(
            record_storage::decode::<TerminalStorageScheduleIdentity>(
                &schedule_bytes,
                Default::default()
            )
            .unwrap(),
            valid_schedule
        );
        let zero_schedule =
            record_storage::encode(&RawStorageSchedule(0), Default::default()).unwrap();
        assert!(
            record_storage::decode::<TerminalStorageScheduleIdentity>(
                &zero_schedule,
                Default::default()
            )
            .is_err()
        );

        // BuildEvaluationSponsorLimits: valid round-trip + wire parity + zero ceiling rejection.
        let valid_limits = BuildEvaluationSponsorLimits::new(1, 2, 3, 4, 5, 6, 7, 8).unwrap();
        let limits_bytes = record_storage::encode(&valid_limits, Default::default()).unwrap();
        let raw_limits = RawSponsorLimits {
            work_budget: 1,
            maximum_build_log_bytes: 2,
            maximum_filesystem_operation_attempts: 3,
            maximum_live_filesystem_handles: 4,
            maximum_live_storage_cells: 5,
            maximum_live_payload_bytes: 6,
            maximum_result_storage_cells: 7,
            maximum_result_payload_bytes: 8,
        };
        assert_eq!(
            limits_bytes,
            record_storage::encode(&raw_limits, Default::default()).unwrap()
        );
        assert_eq!(
            record_storage::decode::<BuildEvaluationSponsorLimits>(
                &limits_bytes,
                Default::default()
            )
            .unwrap(),
            valid_limits
        );
        let zero_limits = RawSponsorLimits {
            maximum_result_payload_bytes: 0,
            ..raw_limits
        };
        let zero_limits_bytes = record_storage::encode(&zero_limits, Default::default()).unwrap();
        assert!(
            record_storage::decode::<BuildEvaluationSponsorLimits>(
                &zero_limits_bytes,
                Default::default()
            )
            .is_err()
        );

        // BuildEvaluationUsage: valid round-trip + forged usage rejection.
        let valid_usage = BuildEvaluationUsage {
            measurement: EvaluationMeasurementIdentity::current(),
            usage_schema_version: 8,
            step_schedule_marker: 1,
            invocation_work_budget: 100,
            sponsor_schema_version: None,
            session_work_budget: None,
            session_build_log_byte_ceiling: None,
            session_filesystem_attempt_ceiling: None,
            session_live_filesystem_handle_ceiling: None,
            session_live_storage_cell_ceiling: None,
            session_live_payload_byte_ceiling: None,
            session_result_storage_cell_ceiling: None,
            session_result_payload_byte_ceiling: None,
            session_peak_live_filesystem_handles: 0,
            session_peak_live_storage_cells: 0,
            session_peak_live_payload_bytes: 0,
            work_units: 42,
            build_log_bytes: 0,
            filesystem_operation_attempts: 0,
            peak_live_storage_cells: 1,
            peak_live_payload_bytes: 8,
            result_storage_cells: 1,
            result_payload_bytes: 8,
        };
        let usage_bytes = record_storage::encode(&valid_usage, Default::default()).unwrap();
        assert_eq!(
            record_storage::decode::<BuildEvaluationUsage>(&usage_bytes, Default::default())
                .unwrap(),
            valid_usage
        );

        let forged_usages = [
            BuildEvaluationUsage {
                usage_schema_version: 7,
                ..valid_usage
            },
            BuildEvaluationUsage {
                invocation_work_budget: 0,
                work_units: 0,
                ..valid_usage
            },
            BuildEvaluationUsage {
                work_units: 101,
                ..valid_usage
            },
            BuildEvaluationUsage {
                session_peak_live_storage_cells: 1,
                ..valid_usage
            },
            BuildEvaluationUsage {
                sponsor_schema_version: Some(BUILD_EVALUATION_SPONSOR_LIMITS_SCHEMA_VERSION),
                ..valid_usage
            },
        ];
        for forged in forged_usages {
            let bytes = record_storage::encode(&forged, Default::default()).unwrap();
            assert!(
                record_storage::decode::<BuildEvaluationUsage>(&bytes, Default::default()).is_err(),
                "forged BuildEvaluationUsage must be rejected on decode: {forged:?}"
            );
        }
    }
}
