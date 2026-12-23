// We implement per-invocation resource accounts (`EvaluationInvocationAccount`),
// usage snapshots (`EvaluationInvocationUsage`), and movable RAII storage leases
// (`EvaluationStorageLease`) backed by a shared `BuildEvaluationSponsor`.

use crate::accounting::BuildEvaluationSponsor;
use crate::contracts::{
    BuildEvaluationUsage, EvaluationAccountingError, EvaluationMeasurementIdentity,
    EvaluationResource,
};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

#[derive(Debug, Default)]
struct InvocationConsumption {
    work_units: AtomicU64,
    build_log_bytes: AtomicU64,
    filesystem_operation_attempts: AtomicU64,
    live_storage_cells: AtomicU64,
    peak_live_storage_cells: AtomicU64,
    live_payload_bytes: AtomicU64,
    peak_live_payload_bytes: AtomicU64,
    result_storage_cells: AtomicU64,
    result_payload_bytes: AtomicU64,
}

#[derive(Debug)]
struct InvocationAccount {
    sponsor: BuildEvaluationSponsor,
    measurement: EvaluationMeasurementIdentity,
    work_budget: u64, // Nonzero per-invocation work cap; enforced alongside the sponsor's session cap.
    consumed: InvocationConsumption,
}

#[derive(Debug, Clone)]
pub struct EvaluationInvocationAccount {
    account: Arc<InvocationAccount>,
}

#[inline]
fn try_add_bounded(
    counter: &AtomicU64,
    delta: u64,
    limit: u64,
    resource: EvaluationResource,
) -> Result<u64, EvaluationAccountingError> {
    if delta == 0 {
        return Ok(counter.load(Ordering::Relaxed));
    }
    let mut current = counter.load(Ordering::Relaxed);
    loop {
        let next = current
            .checked_add(delta)
            .ok_or(EvaluationAccountingError::CounterOverflow(resource))?;
        if next > limit {
            return Err(EvaluationAccountingError::BudgetExhausted(resource));
        }
        match counter.compare_exchange_weak(current, next, Ordering::AcqRel, Ordering::Relaxed) {
            Ok(_) => return Ok(next),
            Err(observed) => current = observed,
        }
    }
}

#[inline]
fn record_peak(peak: &AtomicU64, observed: u64) {
    if observed > peak.load(Ordering::Relaxed) {
        peak.fetch_max(observed, Ordering::Relaxed);
    }
}

impl BuildEvaluationSponsor {
    pub fn owns_usage(&self, usage: &EvaluationInvocationUsage) -> bool {
        Arc::ptr_eq(&self.account, &usage.account.sponsor.account)
    }

    pub fn begin_invocation(
        &self,
        measurement: EvaluationMeasurementIdentity,
        work_budget: u64,
    ) -> Result<EvaluationInvocationAccount, EvaluationAccountingError> {
        if work_budget == 0 {
            return Err(EvaluationAccountingError::ZeroInvocationWorkBudget);
        }
        if !measurement.is_current() {
            return Err(EvaluationAccountingError::UnsupportedMeasurementIdentity);
        }
        if measurement != self.measurement() {
            return Err(EvaluationAccountingError::MeasurementSponsorMismatch);
        }
        Ok(EvaluationInvocationAccount {
            account: Arc::new(InvocationAccount {
                sponsor: self.clone(),
                measurement,
                work_budget,
                consumed: InvocationConsumption::default(),
            }),
        })
    }
}

impl EvaluationInvocationAccount {
    pub fn same_invocation(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.account, &other.account)
    }

    pub fn measurement(&self) -> EvaluationMeasurementIdentity {
        self.account.measurement
    }

    #[inline]
    fn reserve_work_pair(&self, units: u64) -> Result<(), EvaluationAccountingError> {
        if units == 0 {
            return Ok(());
        }
        let shared = &self.account.sponsor.account.consumed.work_units;
        let local = &self.account.consumed.work_units;
        let session_limit = self.account.sponsor.limits().work_budget();
        if let Err(error) = try_add_bounded(
            local,
            units,
            self.account.work_budget,
            EvaluationResource::Work,
        ) {
            if shared.load(Ordering::Relaxed).checked_add(units).is_none() {
                return Err(EvaluationAccountingError::CounterOverflow(
                    EvaluationResource::Work,
                ));
            }
            return Err(error);
        }
        if let Err(error) = try_add_bounded(
            shared.atomic(),
            units,
            session_limit,
            EvaluationResource::Work,
        ) {
            local.fetch_sub(units, Ordering::Relaxed);
            return Err(error);
        }
        Ok(())
    }

    #[inline]
    fn reserve_cell_pair(&self, cells: u64) -> Result<(u64, u64), EvaluationAccountingError> {
        let shared = &self.account.sponsor.account.consumed.live_storage_cells;
        let local = &self.account.consumed.live_storage_cells;
        let limit = self.account.sponsor.limits().maximum_live_storage_cells();
        let invocation_cells =
            match try_add_bounded(local, cells, limit, EvaluationResource::LiveStorage) {
                Ok(next) => next,
                Err(error) => {
                    if shared.load(Ordering::Relaxed).checked_add(cells).is_none() {
                        return Err(EvaluationAccountingError::CounterOverflow(
                            EvaluationResource::LiveStorage,
                        ));
                    }
                    return Err(error);
                }
            };
        let aggregate_cells = match try_add_bounded(
            shared.atomic(),
            cells,
            limit,
            EvaluationResource::LiveStorage,
        ) {
            Ok(next) => next,
            Err(error) => {
                local.fetch_sub(cells, Ordering::Relaxed);
                return Err(error);
            }
        };
        Ok((aggregate_cells, invocation_cells))
    }

    #[inline]
    fn reserve_byte_pair(
        &self,
        payload_bytes: u64,
    ) -> Result<(u64, u64), EvaluationAccountingError> {
        let shared = &self.account.sponsor.account.consumed.live_payload_bytes;
        let local = &self.account.consumed.live_payload_bytes;
        let limit = self.account.sponsor.limits().maximum_live_payload_bytes();
        let invocation_bytes =
            match try_add_bounded(local, payload_bytes, limit, EvaluationResource::LiveStorage) {
                Ok(next) => next,
                Err(error) => {
                    if shared
                        .load(Ordering::Relaxed)
                        .checked_add(payload_bytes)
                        .is_none()
                    {
                        return Err(EvaluationAccountingError::CounterOverflow(
                            EvaluationResource::LiveStorage,
                        ));
                    }
                    return Err(error);
                }
            };
        let aggregate_bytes = match try_add_bounded(
            shared.atomic(),
            payload_bytes,
            limit,
            EvaluationResource::LiveStorage,
        ) {
            Ok(next) => next,
            Err(error) => {
                local.fetch_sub(payload_bytes, Ordering::Relaxed);
                return Err(error);
            }
        };
        Ok((aggregate_bytes, invocation_bytes))
    }

    pub fn charge_work(&self, units: u64) -> Result<(), EvaluationAccountingError> {
        self.reserve_work_pair(units)
    }

    pub fn charge_build_log_bytes(&self, bytes: u64) -> Result<(), EvaluationAccountingError> {
        if bytes == 0 {
            return Ok(());
        }
        let shared = &self.account.sponsor.account.consumed.build_log_bytes;
        let local = &self.account.consumed.build_log_bytes;
        let limit = self.account.sponsor.limits().maximum_build_log_bytes();
        try_add_bounded(local, bytes, u64::MAX, EvaluationResource::BuildLog)?;
        if let Err(error) = try_add_bounded(shared, bytes, limit, EvaluationResource::BuildLog) {
            local.fetch_sub(bytes, Ordering::Relaxed);
            return Err(error);
        }
        Ok(())
    }

    pub fn charge_filesystem_operation_attempt(&self) -> Result<(), EvaluationAccountingError> {
        let shared = &self
            .account
            .sponsor
            .account
            .consumed
            .filesystem_operation_attempts;
        let local = &self.account.consumed.filesystem_operation_attempts;
        let limit = self
            .account
            .sponsor
            .limits()
            .maximum_filesystem_operation_attempts();
        try_add_bounded(local, 1, u64::MAX, EvaluationResource::FilesystemAttempts)?;
        if let Err(error) =
            try_add_bounded(shared, 1, limit, EvaluationResource::FilesystemAttempts)
        {
            local.fetch_sub(1, Ordering::Relaxed);
            return Err(error);
        }
        Ok(())
    }

    pub fn reserve_storage(
        &self,
        cells: u64,
        payload_bytes: u64,
    ) -> Result<EvaluationStorageLease, EvaluationAccountingError> {
        self.reserve_site(0, cells, payload_bytes)
    }

    pub fn reserve_site(
        &self,
        work_units: u64,
        cells: u64,
        payload_bytes: u64,
    ) -> Result<EvaluationStorageLease, EvaluationAccountingError> {
        self.increase_site(work_units, cells, payload_bytes)?;
        Ok(EvaluationStorageLease {
            account: self.clone(),
            cells,
            payload_bytes,
        })
    }

    // Validate every overflow and ceiling check across both accounts before
    // publishing any counter increase or high-water mark, rolling back earlier
    // dimensions on contention so a refused reservation leaves both accounts
    // untouched.
    fn increase_site(
        &self,
        work_units: u64,
        cells: u64,
        payload_bytes: u64,
    ) -> Result<(), EvaluationAccountingError> {
        let shared = &self.account.sponsor.account.consumed;
        let local = &self.account.consumed;
        if work_units == 0 && payload_bytes == 0 {
            if cells == 0 {
                return Ok(());
            }
            let (aggregate_cells, invocation_cells) = self.reserve_cell_pair(cells)?;
            record_peak(shared.peak_live_storage_cells.atomic(), aggregate_cells);
            record_peak(&local.peak_live_storage_cells, invocation_cells);
            return Ok(());
        }
        if work_units == 0 && cells == 0 {
            let (aggregate_bytes, invocation_bytes) = self.reserve_byte_pair(payload_bytes)?;
            record_peak(shared.peak_live_payload_bytes.atomic(), aggregate_bytes);
            record_peak(&local.peak_live_payload_bytes, invocation_bytes);
            return Ok(());
        }

        // Pre-check all requested dimensions before writing any shared counter so
        // deterministic refusals never transiently bump another dimension.
        let limits = self.account.sponsor.limits();
        if work_units > 0 {
            let aggregate_work = shared
                .work_units
                .load(Ordering::Relaxed)
                .checked_add(work_units)
                .ok_or(EvaluationAccountingError::CounterOverflow(
                    EvaluationResource::Work,
                ))?;
            let invocation_work = local
                .work_units
                .load(Ordering::Relaxed)
                .checked_add(work_units)
                .ok_or(EvaluationAccountingError::CounterOverflow(
                    EvaluationResource::Work,
                ))?;
            if aggregate_work > limits.work_budget() || invocation_work > self.account.work_budget {
                return Err(EvaluationAccountingError::BudgetExhausted(
                    EvaluationResource::Work,
                ));
            }
        }
        if cells > 0 {
            let aggregate_cells = shared
                .live_storage_cells
                .load(Ordering::Relaxed)
                .checked_add(cells)
                .ok_or(EvaluationAccountingError::CounterOverflow(
                    EvaluationResource::LiveStorage,
                ))?;
            let invocation_cells = local
                .live_storage_cells
                .load(Ordering::Relaxed)
                .checked_add(cells)
                .ok_or(EvaluationAccountingError::CounterOverflow(
                    EvaluationResource::LiveStorage,
                ))?;
            if payload_bytes > 0 {
                shared
                    .live_payload_bytes
                    .load(Ordering::Relaxed)
                    .checked_add(payload_bytes)
                    .ok_or(EvaluationAccountingError::CounterOverflow(
                        EvaluationResource::LiveStorage,
                    ))?;
                local
                    .live_payload_bytes
                    .load(Ordering::Relaxed)
                    .checked_add(payload_bytes)
                    .ok_or(EvaluationAccountingError::CounterOverflow(
                        EvaluationResource::LiveStorage,
                    ))?;
            }
            if aggregate_cells > limits.maximum_live_storage_cells()
                || invocation_cells > limits.maximum_live_storage_cells()
            {
                return Err(EvaluationAccountingError::BudgetExhausted(
                    EvaluationResource::LiveStorage,
                ));
            }
        }
        if payload_bytes > 0 {
            let aggregate_bytes = shared
                .live_payload_bytes
                .load(Ordering::Relaxed)
                .checked_add(payload_bytes)
                .ok_or(EvaluationAccountingError::CounterOverflow(
                    EvaluationResource::LiveStorage,
                ))?;
            let invocation_bytes = local
                .live_payload_bytes
                .load(Ordering::Relaxed)
                .checked_add(payload_bytes)
                .ok_or(EvaluationAccountingError::CounterOverflow(
                    EvaluationResource::LiveStorage,
                ))?;
            if aggregate_bytes > limits.maximum_live_payload_bytes()
                || invocation_bytes > limits.maximum_live_payload_bytes()
            {
                return Err(EvaluationAccountingError::BudgetExhausted(
                    EvaluationResource::LiveStorage,
                ));
            }
        }

        self.reserve_work_pair(work_units)?;
        let reserved_cells = if cells > 0 {
            match self.reserve_cell_pair(cells) {
                Ok(pair) => Some(pair),
                Err(error) => {
                    if work_units > 0 {
                        shared
                            .work_units
                            .atomic()
                            .fetch_sub(work_units, Ordering::AcqRel);
                        local.work_units.fetch_sub(work_units, Ordering::AcqRel);
                    }
                    return Err(error);
                }
            }
        } else {
            None
        };
        let reserved_bytes = if payload_bytes > 0 {
            match self.reserve_byte_pair(payload_bytes) {
                Ok(pair) => Some(pair),
                Err(error) => {
                    if cells > 0 {
                        shared
                            .live_storage_cells
                            .atomic()
                            .fetch_sub(cells, Ordering::AcqRel);
                        local.live_storage_cells.fetch_sub(cells, Ordering::AcqRel);
                    }
                    if work_units > 0 {
                        shared
                            .work_units
                            .atomic()
                            .fetch_sub(work_units, Ordering::AcqRel);
                        local.work_units.fetch_sub(work_units, Ordering::AcqRel);
                    }
                    return Err(error);
                }
            }
        } else {
            None
        };

        if let Some((aggregate_cells, invocation_cells)) = reserved_cells {
            record_peak(shared.peak_live_storage_cells.atomic(), aggregate_cells);
            record_peak(&local.peak_live_storage_cells, invocation_cells);
        }
        if let Some((aggregate_bytes, invocation_bytes)) = reserved_bytes {
            record_peak(shared.peak_live_payload_bytes.atomic(), aggregate_bytes);
            record_peak(&local.peak_live_payload_bytes, invocation_bytes);
        }
        Ok(())
    }

    fn release_storage(&self, cells: u64, payload_bytes: u64) {
        if cells == 0 && payload_bytes == 0 {
            return;
        }
        let shared = &self.account.sponsor.account.consumed;
        let local = &self.account.consumed;
        if cells > 0 {
            let previous_shared = shared
                .live_storage_cells
                .atomic()
                .fetch_sub(cells, Ordering::AcqRel);
            let previous_local = local.live_storage_cells.fetch_sub(cells, Ordering::AcqRel);
            debug_assert!(previous_shared >= cells && previous_local >= cells);
        }
        if payload_bytes > 0 {
            let previous_shared = shared
                .live_payload_bytes
                .atomic()
                .fetch_sub(payload_bytes, Ordering::AcqRel);
            let previous_local = local
                .live_payload_bytes
                .fetch_sub(payload_bytes, Ordering::AcqRel);
            debug_assert!(previous_shared >= payload_bytes && previous_local >= payload_bytes);
        }
    }

    pub fn charge_result_custody(
        &self,
        cells: u64,
        payload_bytes: u64,
    ) -> Result<(), EvaluationAccountingError> {
        if cells == 0 && payload_bytes == 0 {
            return Ok(());
        }
        let shared = &self.account.sponsor.account.consumed;
        let local = &self.account.consumed;
        let limits = self.account.sponsor.limits();
        let aggregate_cells = shared
            .result_storage_cells
            .load(Ordering::Relaxed)
            .checked_add(cells)
            .ok_or(EvaluationAccountingError::CounterOverflow(
                EvaluationResource::ResultCustody,
            ))?;
        let aggregate_bytes = shared
            .result_payload_bytes
            .load(Ordering::Relaxed)
            .checked_add(payload_bytes)
            .ok_or(EvaluationAccountingError::CounterOverflow(
                EvaluationResource::ResultCustody,
            ))?;
        local
            .result_storage_cells
            .load(Ordering::Relaxed)
            .checked_add(cells)
            .ok_or(EvaluationAccountingError::CounterOverflow(
                EvaluationResource::ResultCustody,
            ))?;
        local
            .result_payload_bytes
            .load(Ordering::Relaxed)
            .checked_add(payload_bytes)
            .ok_or(EvaluationAccountingError::CounterOverflow(
                EvaluationResource::ResultCustody,
            ))?;
        if aggregate_cells > limits.maximum_result_storage_cells()
            || aggregate_bytes > limits.maximum_result_payload_bytes()
        {
            return Err(EvaluationAccountingError::BudgetExhausted(
                EvaluationResource::ResultCustody,
            ));
        }

        if cells > 0 {
            try_add_bounded(
                &local.result_storage_cells,
                cells,
                u64::MAX,
                EvaluationResource::ResultCustody,
            )?;
            if let Err(error) = try_add_bounded(
                &shared.result_storage_cells,
                cells,
                limits.maximum_result_storage_cells(),
                EvaluationResource::ResultCustody,
            ) {
                local
                    .result_storage_cells
                    .fetch_sub(cells, Ordering::AcqRel);
                return Err(error);
            }
        }
        if payload_bytes > 0 {
            if let Err(error) = try_add_bounded(
                &local.result_payload_bytes,
                payload_bytes,
                u64::MAX,
                EvaluationResource::ResultCustody,
            ) {
                if cells > 0 {
                    shared
                        .result_storage_cells
                        .fetch_sub(cells, Ordering::AcqRel);
                    local
                        .result_storage_cells
                        .fetch_sub(cells, Ordering::AcqRel);
                }
                return Err(error);
            }
            if let Err(error) = try_add_bounded(
                &shared.result_payload_bytes,
                payload_bytes,
                limits.maximum_result_payload_bytes(),
                EvaluationResource::ResultCustody,
            ) {
                local
                    .result_payload_bytes
                    .fetch_sub(payload_bytes, Ordering::AcqRel);
                if cells > 0 {
                    shared
                        .result_storage_cells
                        .fetch_sub(cells, Ordering::AcqRel);
                    local
                        .result_storage_cells
                        .fetch_sub(cells, Ordering::AcqRel);
                }
                return Err(error);
            }
        }
        Ok(())
    }

    pub fn snapshot(&self) -> Result<EvaluationInvocationUsage, EvaluationAccountingError> {
        let shared = &self.account.sponsor.account.consumed;
        let local = &self.account.consumed;
        let limits = self.account.sponsor.limits();
        let EvaluationMeasurementIdentity::TerminalPsi { work_schedule, .. } =
            self.account.measurement;
        // @Volatile: schema version `8` must stay in sync with
        // `EvaluationMeasurementIdentity::is_supported` in `contracts.rs`.
        let (usage_schema_version, step_schedule_marker) = (8, work_schedule.marker());
        Ok(EvaluationInvocationUsage {
            account: Arc::clone(&self.account),
            record: BuildEvaluationUsage {
                measurement: self.account.measurement,
                usage_schema_version,
                step_schedule_marker,
                invocation_work_budget: self.account.work_budget,
                sponsor_schema_version: Some(limits.schema_version()),
                session_work_budget: Some(limits.work_budget()),
                session_build_log_byte_ceiling: Some(limits.maximum_build_log_bytes()),
                session_filesystem_attempt_ceiling: Some(
                    limits.maximum_filesystem_operation_attempts(),
                ),
                session_live_filesystem_handle_ceiling: Some(
                    limits.maximum_live_filesystem_handles(),
                ),
                session_live_storage_cell_ceiling: Some(limits.maximum_live_storage_cells()),
                session_live_payload_byte_ceiling: Some(limits.maximum_live_payload_bytes()),
                session_result_storage_cell_ceiling: Some(limits.maximum_result_storage_cells()),
                session_result_payload_byte_ceiling: Some(limits.maximum_result_payload_bytes()),
                session_peak_live_filesystem_handles: shared
                    .peak_live_filesystem_handles
                    .load(Ordering::Acquire),
                session_peak_live_storage_cells: shared
                    .peak_live_storage_cells
                    .load(Ordering::Acquire),
                session_peak_live_payload_bytes: shared
                    .peak_live_payload_bytes
                    .load(Ordering::Acquire),
                work_units: local.work_units.load(Ordering::Acquire),
                build_log_bytes: local.build_log_bytes.load(Ordering::Acquire),
                filesystem_operation_attempts: local
                    .filesystem_operation_attempts
                    .load(Ordering::Acquire),
                peak_live_storage_cells: local.peak_live_storage_cells.load(Ordering::Acquire),
                peak_live_payload_bytes: local.peak_live_payload_bytes.load(Ordering::Acquire),
                result_storage_cells: local.result_storage_cells.load(Ordering::Acquire),
                result_payload_bytes: local.result_payload_bytes.load(Ordering::Acquire),
            },
        })
    }

    pub fn owns_usage(&self, usage: &EvaluationInvocationUsage) -> bool {
        Arc::ptr_eq(&self.account, &usage.account)
    }
}

#[derive(Debug, Clone)]
pub struct EvaluationInvocationUsage {
    account: Arc<InvocationAccount>,
    record: BuildEvaluationUsage,
}

impl EvaluationInvocationUsage {
    pub fn record(&self) -> &BuildEvaluationUsage {
        &self.record
    }
}

#[derive(Debug)]
pub struct EvaluationStorageLease {
    account: EvaluationInvocationAccount,
    cells: u64,         // Live cells released back to both accounts on drop.
    payload_bytes: u64, // Live payload bytes released back to both accounts on drop.
}

impl EvaluationStorageLease {
    pub fn absorb(&mut self, other: &mut Self) -> Result<(), EvaluationAccountingError> {
        if !self.account.same_invocation(&other.account) {
            return Err(EvaluationAccountingError::LeaseAccountMismatch);
        }
        let cells = self.cells.checked_add(other.cells).ok_or(
            EvaluationAccountingError::CounterOverflow(EvaluationResource::LiveStorage),
        )?;
        let payload_bytes = self.payload_bytes.checked_add(other.payload_bytes).ok_or(
            EvaluationAccountingError::CounterOverflow(EvaluationResource::LiveStorage),
        )?;
        self.cells = cells;
        self.payload_bytes = payload_bytes;
        other.cells = 0;
        other.payload_bytes = 0;
        Ok(())
    }

    pub fn split_cells(&mut self, cells: u64) -> Result<Self, EvaluationAccountingError> {
        if cells > self.cells {
            return Err(EvaluationAccountingError::LeaseReleaseExceedsReservation);
        }
        self.cells -= cells;
        Ok(Self {
            account: self.account.clone(),
            cells,
            payload_bytes: 0,
        })
    }

    pub fn absorb_cells(
        &mut self,
        source: &mut Self,
        cells: u64,
    ) -> Result<(), EvaluationAccountingError> {
        if cells == 0 {
            return Ok(());
        }
        if !self.account.same_invocation(&source.account) {
            return Err(EvaluationAccountingError::LeaseAccountMismatch);
        }
        if cells > source.cells {
            return Err(EvaluationAccountingError::LeaseReleaseExceedsReservation);
        }
        let next =
            self.cells
                .checked_add(cells)
                .ok_or(EvaluationAccountingError::CounterOverflow(
                    EvaluationResource::LiveStorage,
                ))?;
        source.cells -= cells;
        self.cells = next;
        Ok(())
    }

    pub fn truncate_cells(&mut self, retained: u64) {
        if retained >= self.cells {
            return;
        }
        self.account.release_storage(self.cells - retained, 0);
        self.cells = retained;
    }

    pub fn grow(
        &mut self,
        cells: u64,
        payload_bytes: u64,
    ) -> Result<(), EvaluationAccountingError> {
        if cells == 0 && payload_bytes == 0 {
            return Ok(());
        }
        let new_cells =
            self.cells
                .checked_add(cells)
                .ok_or(EvaluationAccountingError::CounterOverflow(
                    EvaluationResource::LiveStorage,
                ))?;
        let new_bytes = self.payload_bytes.checked_add(payload_bytes).ok_or(
            EvaluationAccountingError::CounterOverflow(EvaluationResource::LiveStorage),
        )?;
        self.account.increase_site(0, cells, payload_bytes)?;
        self.cells = new_cells;
        self.payload_bytes = new_bytes;
        Ok(())
    }

    pub fn shrink(
        &mut self,
        cells: u64,
        payload_bytes: u64,
    ) -> Result<(), EvaluationAccountingError> {
        if cells == 0 && payload_bytes == 0 {
            return Ok(());
        }
        if cells > self.cells || payload_bytes > self.payload_bytes {
            return Err(EvaluationAccountingError::LeaseReleaseExceedsReservation);
        }
        self.account.release_storage(cells, payload_bytes);
        self.cells -= cells;
        self.payload_bytes -= payload_bytes;
        Ok(())
    }
}

impl Drop for EvaluationStorageLease {
    fn drop(&mut self) {
        self.account.release_storage(self.cells, self.payload_bytes);
    }
}

#[cfg(test)]
mod measurement_record {
    use super::EvaluationMeasurementIdentity;

    #[test]
    fn terminal_measurement_record_round_trips() {
        let limits = record_storage::RecordLimits::default();
        let identity = EvaluationMeasurementIdentity::current();
        let bytes = record_storage::encode(&identity, limits).expect("current measurement encodes");
        assert_eq!(
            record_storage::decode::<EvaluationMeasurementIdentity>(&bytes, limits).unwrap(),
            identity
        );
    }
}
