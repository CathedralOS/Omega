// Deterministic resource accounting for compile-time Build evaluations.
//
// We combine an aggregate session sponsor (`BuildEvaluationSponsor`, bounded by
// `BuildEvaluationSponsorLimits`) with per-invocation accounts and movable RAII
// storage leases (`EvaluationInvocationAccount`, `EvaluationStorageLease` in
// `invocation`). Every charge validates overflow and both session and invocation
// ceilings before mutating either counter, so a refused reservation leaves both
// accounts untouched. Every sponsor binds an explicit
// `EvaluationMeasurementIdentity` so a different schedule cannot spend or
// substitute for this account's budget.

// We intentionally keep counter transactions and RAII leases separate from
// interpreter state: this module tracks logical work units, BuildLog bytes,
// filesystem operation attempts, live storage cells/payload bytes, and retained
// result custody without knowing anything about Psi execution or host I/O.

// Source-free accounting falsifiers live in `tests/accounts.rs`.

mod invocation;

use crate::contracts::{
    BuildEvaluationSponsorLimits, EvaluationAccountingError, EvaluationMeasurementIdentity,
};
pub use invocation::*;

use std::sync::{Arc, Mutex, MutexGuard};

#[derive(Debug)]
pub(crate) struct BuildEvaluationSponsorAccount {
    pub(crate) limits: BuildEvaluationSponsorLimits,
    pub(crate) measurement: EvaluationMeasurementIdentity, // Checked on every `begin_invocation`.
    pub(crate) consumed: Mutex<BuildEvaluationSponsorConsumption>, // Always locked before any invocation mutex (:LockOrder).
}

#[derive(Debug, Default)]
pub(crate) struct BuildEvaluationSponsorConsumption {
    pub(crate) work_units: u64, // Monotonic across all invocations in this session.
    pub(crate) build_log_bytes: u64, // Monotonic BuildLog bytes emitted across the session.
    pub(crate) filesystem_operation_attempts: u64, // Monotonic canonical filesystem attempts.
    pub(crate) peak_live_filesystem_handles: u64, // High-water mark of concurrent filesystem handles.
    pub(crate) live_storage_cells: u64,           // Current live cells; drops when leases release.
    pub(crate) peak_live_storage_cells: u64,      // High-water mark of `live_storage_cells`.
    pub(crate) live_payload_bytes: u64, // Current live payload bytes; drops when leases release.
    pub(crate) peak_live_payload_bytes: u64, // High-water mark of `live_payload_bytes`.
    pub(crate) result_storage_cells: u64, // Monotonic admitted result cells; never refunded on retry.
    pub(crate) result_payload_bytes: u64, // Monotonic admitted result payload bytes; never refunded.
}

#[derive(Debug, Clone)]
pub struct BuildEvaluationSponsor {
    pub(crate) account: Arc<BuildEvaluationSponsorAccount>,
}

impl BuildEvaluationSponsor {
    pub fn new(limits: BuildEvaluationSponsorLimits) -> Self {
        Self::new_with_measurement(limits, EvaluationMeasurementIdentity::current())
            .expect("the current Terminal Psi measurement is supported")
    }

    pub fn new_with_measurement(
        limits: BuildEvaluationSponsorLimits,
        measurement: EvaluationMeasurementIdentity,
    ) -> Result<Self, EvaluationAccountingError> {
        if !measurement.is_current() {
            return Err(EvaluationAccountingError::UnsupportedMeasurementIdentity);
        }
        Ok(Self {
            account: Arc::new(BuildEvaluationSponsorAccount {
                limits,
                measurement,
                consumed: Mutex::new(BuildEvaluationSponsorConsumption::default()),
            }),
        })
    }

    pub fn measurement(&self) -> EvaluationMeasurementIdentity {
        self.account.measurement
    }

    pub fn limits(&self) -> BuildEvaluationSponsorLimits {
        self.account.limits
    }

    // Recover from mutex poisoning on read-only telemetry queries so callers
    // still observe the last recorded counters after an unrelated panic.
    fn consumption(&self) -> MutexGuard<'_, BuildEvaluationSponsorConsumption> {
        self.account
            .consumed
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
    }

    pub fn consumed_work_units(&self) -> u64 {
        self.consumption().work_units
    }

    pub fn live_storage_cells(&self) -> u64 {
        self.consumption().live_storage_cells
    }

    pub fn peak_live_storage_cells(&self) -> u64 {
        self.consumption().peak_live_storage_cells
    }

    pub fn live_payload_bytes(&self) -> u64 {
        self.consumption().live_payload_bytes
    }

    pub fn peak_live_payload_bytes(&self) -> u64 {
        self.consumption().peak_live_payload_bytes
    }

    pub fn consumed_result_storage_cells(&self) -> u64 {
        self.consumption().result_storage_cells
    }

    pub fn consumed_result_payload_bytes(&self) -> u64 {
        self.consumption().result_payload_bytes
    }

    pub fn peak_live_cells(&self) -> u64 {
        self.peak_live_storage_cells()
    }
}
