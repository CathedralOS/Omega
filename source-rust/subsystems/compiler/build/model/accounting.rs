/*
We provide deterministic resource accounting for compile-time build evaluations,
combining aggregate session sponsors (`BuildEvaluationSponsor`,
`BuildEvaluationSponsorLimits`), per-invocation accounts and movable RAII
storage leases (`EvaluationInvocationAccount`, `EvaluationStorageLease` in
`invocation`), and versioned usage telemetry records (`BuildEvaluationUsage`,
`BuildEvaluationUsageError`).
*/

/*
Compile-time evaluation on the Terminal Psi measurement requires
strict, deterministic resource bounds over logical work units, BuildLog bytes,
filesystem operation attempts, live filesystem handles, live storage cells, live
payload bytes, and retained result custody. Separating pure counter transactions
and RAII leases from interpreter state lets us enforce fail-closed pre-site
reservations where any refused charge leaves both aggregate and invocation
accounts unchanged.
*/

/*
Every sponsor and usage record binds an explicit `EvaluationMeasurementIdentity`
so a different schedule cannot spend or substitute for this account's budget.
*/

mod invocation;

use crate::contracts::{
    BuildEvaluationSponsorLimits, EvaluationAccountingError, EvaluationMeasurementIdentity,
};
pub use invocation::*;

use std::sync::{Arc, Mutex, MutexGuard};

#[derive(Debug)]
pub(crate) struct BuildEvaluationSponsorAccount {
    pub(crate) limits: BuildEvaluationSponsorLimits,
    pub(crate) measurement: EvaluationMeasurementIdentity,
    pub(crate) consumed: Mutex<BuildEvaluationSponsorConsumption>,
}

#[derive(Debug, Default)]
pub(crate) struct BuildEvaluationSponsorConsumption {
    pub(crate) work_units: u64,
    pub(crate) build_log_bytes: u64,
    pub(crate) filesystem_operation_attempts: u64,
    pub(crate) peak_live_filesystem_handles: u64,
    pub(crate) live_storage_cells: u64,
    pub(crate) peak_live_storage_cells: u64,
    pub(crate) live_payload_bytes: u64,
    pub(crate) peak_live_payload_bytes: u64,
    pub(crate) result_storage_cells: u64,
    pub(crate) result_payload_bytes: u64,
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
