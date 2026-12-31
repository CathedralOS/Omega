// Runtime DMA external-loan and scoped ordering-event ledger for interpreter
// storage access (`wiki/spec/resources/device_access.md`).
//
// `DeviceAccessLedger` enforces:
// 1. Transferring storage to an external borrower requires an exact
//    `ConfinementReceipt` validated via
//    `access_admission::validate_external_loan_transfer`. Overbroad, stale, or
//    mismatched receipts reject without consuming the `ExternalLoanGrant`.
// 2. While an external loan is active, conflicting CPU reads/writes on the lent
//    byte range in the same `(space, mapping_era, lineage)` are rejected per
//    `ExternalLoanDirection` (`DeviceReads` excludes CPU writes; `DeviceWrites`
//    excludes CPU reads and writes; `BidirectionalShared` requires an admitted
//    atomic/coherence protocol).
// 3. Restoring `Stable` CPU custody requires proven borrower release and proved
//    ordering/coherence obligations via `access_admission::complete_external_loan`.
//    Device success without proven release never restores CPU access.
// 4. Scoped `OrderingEvent`s encode their `OrderingRole` discriminant into
//    canonical SHA-256 identity so equal payloads for distinct roles are never
//    interchangeable, invalidate pending `Publication`s on any intersecting
//    write before `Notification` (`validate_publication_before_notification`),
//    and require proven borrower release when `Acquisition` consumes
//    `Completion` (`validate_acquisition_consumes_completion`).

use access_admission::{
    ConfinementReceipt, ExternalLoanCompletion, ExternalLoanDirection, ExternalLoanGrant,
    OrderingEvent, OrderingRole, RestoredCpuCustody, complete_external_loan,
    validate_acquisition_consumes_completion, validate_external_loan_transfer,
    validate_publication_before_notification,
};
use access_vocabulary::extent_contracts::{
    AddressSpaceId, ExtentLineageId, ExternalLoanId, MappingEraId, MappingId, OrderingEventId,
};
use access_vocabulary::{AccessOperation, AccessPlanDiagnostic, AtomicAccessOperation};

/// CPU storage access polarity checked against active DMA external loans.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CpuStorageAccessKind {
    Read,
    Write,
    AtomicLoad,
    AtomicMutation,
}

impl CpuStorageAccessKind {
    pub const fn from_access_operation(operation: AccessOperation) -> Self {
        match operation {
            AccessOperation::Read => Self::Read,
            AccessOperation::Write
            | AccessOperation::Take
            | AccessOperation::Swap
            | AccessOperation::CompoundMutation => Self::Write,
            AccessOperation::Atomic(atomic_operation) => match atomic_operation {
                AtomicAccessOperation::Load(_) => Self::AtomicLoad,
                AtomicAccessOperation::Store(_)
                | AtomicAccessOperation::FetchAdd(_)
                | AtomicAccessOperation::FetchSub(_)
                | AtomicAccessOperation::FetchXor(_)
                | AtomicAccessOperation::FetchOr(_)
                | AtomicAccessOperation::FetchAnd(_)
                | AtomicAccessOperation::Swap(_)
                | AtomicAccessOperation::CompareExchange { .. }
                | AtomicAccessOperation::CompareExchangeOnce { .. }
                | AtomicAccessOperation::TryExchangeOnce { .. } => Self::AtomicMutation,
            },
        }
    }
}

/// Returned when starting a DMA external loan fails confinement or overlap
/// validation; preserves the unconsumed `ExternalLoanGrant` and
/// `ConfinementReceipt` for caller recovery.
#[derive(Debug)]
pub struct ExternalLoanTransferError {
    grant: ExternalLoanGrant,
    confinement: ConfinementReceipt,
    diagnostic: AccessPlanDiagnostic,
}

impl ExternalLoanTransferError {
    pub const fn diagnostic(&self) -> &AccessPlanDiagnostic {
        &self.diagnostic
    }

    pub fn into_parts(self) -> (ExternalLoanGrant, ConfinementReceipt, AccessPlanDiagnostic) {
        (self.grant, self.confinement, self.diagnostic)
    }
}

#[derive(Debug, Clone)]
struct ActiveExternalLoan {
    grant: ExternalLoanGrant,
    confinement: ConfinementReceipt,
}

#[derive(Debug, Clone, Copy)]
struct RecordedPublication {
    event: OrderingEvent,
    digest: [u8; 32],
    write_log_start: usize,
    consumed: bool,
}

#[derive(Debug, Clone, Copy)]
struct RecordedCompletion {
    event: OrderingEvent,
    digest: [u8; 32],
    acquired: bool,
}

fn checked_range_end(offset: u64, length: u64, label: &str) -> Result<u64, AccessPlanDiagnostic> {
    if length == 0 {
        return Err(AccessPlanDiagnostic(
            format!("{label} requires a non-zero byte length").into(),
        ));
    }
    offset
        .checked_add(length)
        .ok_or_else(|| AccessPlanDiagnostic(format!("{label} byte interval overflows").into()))
}

fn intervals_intersect(
    first_offset: u64,
    first_end: u64,
    second_offset: u64,
    second_end: u64,
) -> bool {
    first_offset < second_end && second_offset < first_end
}

fn directions_conflict_on_overlap(
    existing: ExternalLoanDirection,
    incoming: ExternalLoanDirection,
) -> bool {
    match (existing, incoming) {
        (ExternalLoanDirection::DeviceReads, ExternalLoanDirection::DeviceReads) => false,
        (
            ExternalLoanDirection::BidirectionalShared,
            ExternalLoanDirection::BidirectionalShared,
        ) => false,
        (ExternalLoanDirection::DeviceWrites, _)
        | (_, ExternalLoanDirection::DeviceWrites)
        | (ExternalLoanDirection::DeviceReads, ExternalLoanDirection::BidirectionalShared)
        | (ExternalLoanDirection::BidirectionalShared, ExternalLoanDirection::DeviceReads) => true,
    }
}

/// Interpreter runtime ledger for active DMA external loans and scoped
/// ordering events.
#[derive(Debug, Default)]
pub struct DeviceAccessLedger {
    active_loans: Vec<ActiveExternalLoan>,
    publications: Vec<RecordedPublication>,
    completions: Vec<RecordedCompletion>,
    intervening_writes: Vec<(AddressSpaceId, MappingId, u64, u64)>,
}

impl DeviceAccessLedger {
    pub const fn new() -> Self {
        Self {
            active_loans: Vec::new(),
            publications: Vec::new(),
            completions: Vec::new(),
            intervening_writes: Vec::new(),
        }
    }

    pub fn active_loan_count(&self) -> usize {
        self.active_loans.len()
    }

    pub fn has_active_loan(&self, loan: ExternalLoanId) -> bool {
        self.active_loans
            .iter()
            .any(|active| active.grant.loan == loan)
    }

    /// Transfer storage to an external device borrower after validating the
    /// exact `ConfinementReceipt`. On any rejection, returns the unconsumed
    /// `grant` and `confinement` intact inside `ExternalLoanTransferError`.
    pub fn start_external_loan(
        &mut self,
        grant: ExternalLoanGrant,
        confinement: ConfinementReceipt,
    ) -> Result<ExternalLoanId, ExternalLoanTransferError> {
        if let Err(diagnostic) = validate_external_loan_transfer(&grant, &confinement) {
            return Err(ExternalLoanTransferError {
                grant,
                confinement,
                diagnostic,
            });
        }
        if self.has_active_loan(grant.loan) {
            return Err(ExternalLoanTransferError {
                grant,
                confinement,
                diagnostic: AccessPlanDiagnostic(
                    "external loan identity is already active in the device access ledger".into(),
                ),
            });
        }
        let incoming_end =
            match checked_range_end(grant.offset, grant.length, "external loan grant") {
                Ok(end) => end,
                Err(diagnostic) => {
                    return Err(ExternalLoanTransferError {
                        grant,
                        confinement,
                        diagnostic,
                    });
                }
            };
        for active in &self.active_loans {
            if active.grant.space != grant.space
                || active.grant.mapping_era != grant.mapping_era
                || active.grant.lineage != grant.lineage
            {
                continue;
            }
            let active_end = active.grant.offset.saturating_add(active.grant.length);
            if intervals_intersect(active.grant.offset, active_end, grant.offset, incoming_end)
                && directions_conflict_on_overlap(active.grant.direction, grant.direction)
            {
                return Err(ExternalLoanTransferError {
                    grant,
                    confinement,
                    diagnostic: AccessPlanDiagnostic(
                        "external loan overlaps an active DMA loan with conflicting exclusion"
                            .into(),
                    ),
                });
            }
        }
        let loan_id = grant.loan;
        self.active_loans
            .push(ActiveExternalLoan { grant, confinement });
        Ok(loan_id)
    }

    /// Check whether a CPU storage access is permitted against all active DMA
    /// external loans covering the same `(space, mapping_era, lineage)`.
    pub fn authorize_cpu_access(
        &self,
        space: AddressSpaceId,
        mapping_era: MappingEraId,
        lineage: ExtentLineageId,
        offset: u64,
        length: u64,
        access: CpuStorageAccessKind,
    ) -> Result<(), AccessPlanDiagnostic> {
        let access_end = checked_range_end(offset, length, "cpu storage access")?;
        for active in &self.active_loans {
            if active.grant.space != space
                || active.grant.mapping_era != mapping_era
                || active.grant.lineage != lineage
            {
                continue;
            }
            let loan_end = active.grant.offset.saturating_add(active.grant.length);
            if !intervals_intersect(active.grant.offset, loan_end, offset, access_end) {
                continue;
            }
            let excluded = match access {
                CpuStorageAccessKind::Read => {
                    active.grant.direction.excludes_cpu_reads()
                        || active.grant.direction.requires_explicit_atomic_protocol()
                }
                CpuStorageAccessKind::Write => {
                    active.grant.direction.excludes_cpu_writes()
                        || active.grant.direction.requires_explicit_atomic_protocol()
                }
                CpuStorageAccessKind::AtomicLoad => active.grant.direction.excludes_cpu_reads(),
                CpuStorageAccessKind::AtomicMutation => {
                    active.grant.direction.excludes_cpu_writes()
                }
            };
            if excluded {
                return Err(AccessPlanDiagnostic(
                    format!(
                        "active {:?} DMA external loan excludes {:?} CPU access on {}..{}",
                        active.grant.direction, access, offset, access_end
                    )
                    .into(),
                ));
            }
        }
        Ok(())
    }

    /// Convenience wrapper checking an `AccessOperation` against active DMA
    /// external loans.
    pub fn authorize_cpu_operation(
        &self,
        space: AddressSpaceId,
        mapping_era: MappingEraId,
        lineage: ExtentLineageId,
        offset: u64,
        length: u64,
        operation: AccessOperation,
    ) -> Result<(), AccessPlanDiagnostic> {
        self.authorize_cpu_access(
            space,
            mapping_era,
            lineage,
            offset,
            length,
            CpuStorageAccessKind::from_access_operation(operation),
        )
    }

    /// Authorize a CPU write against active DMA external loans and record it in
    /// the write log so any pending `Publication` on an intersecting
    /// `(space, mapping, offset..offset+length)` is invalidated before
    /// `Notification`.
    pub fn record_cpu_write(
        &mut self,
        space: AddressSpaceId,
        mapping_era: MappingEraId,
        lineage: ExtentLineageId,
        mapping: MappingId,
        offset: u64,
        length: u64,
    ) -> Result<(), AccessPlanDiagnostic> {
        self.authorize_cpu_access(
            space,
            mapping_era,
            lineage,
            offset,
            length,
            CpuStorageAccessKind::Write,
        )?;
        self.intervening_writes
            .push((space, mapping, offset, length));
        Ok(())
    }

    /// Record a scoped `Publication` ordering event and return its canonical
    /// SHA-256 identity digest (which commits to `OrderingRole::Publication`).
    pub fn record_publication(
        &mut self,
        publication: OrderingEvent,
    ) -> Result<[u8; 32], AccessPlanDiagnostic> {
        if publication.role != OrderingRole::Publication {
            return Err(AccessPlanDiagnostic(
                "expected a Publication ordering event".into(),
            ));
        }
        let _ = checked_range_end(publication.offset, publication.length, "publication")?;
        let digest = publication.canonical_identity_digest();
        if self
            .publications
            .iter()
            .any(|recorded| recorded.event.event == publication.event || recorded.digest == digest)
        {
            return Err(AccessPlanDiagnostic(
                "publication ordering event is already recorded".into(),
            ));
        }
        self.publications.push(RecordedPublication {
            event: publication,
            digest,
            write_log_start: self.intervening_writes.len(),
            consumed: false,
        });
        Ok(digest)
    }

    /// Consume a previously recorded `Publication` with a matching
    /// `Notification` ordering event, rejecting if any intersecting write
    /// occurred between publication and notification.
    pub fn record_notification(
        &mut self,
        publication_event: OrderingEventId,
        notification: OrderingEvent,
    ) -> Result<[u8; 32], AccessPlanDiagnostic> {
        let publication_index = self
            .publications
            .iter()
            .position(|recorded| recorded.event.event == publication_event)
            .ok_or_else(|| {
                AccessPlanDiagnostic(
                    "referenced Publication ordering event was not recorded".into(),
                )
            })?;
        let recorded = self.publications[publication_index];
        if recorded.consumed {
            return Err(AccessPlanDiagnostic(
                "Publication ordering event was already consumed by a Notification".into(),
            ));
        }
        let notify_digest = notification.canonical_identity_digest();
        if notify_digest == recorded.digest {
            return Err(AccessPlanDiagnostic(
                "Notification ordering event cannot share canonical identity with Publication"
                    .into(),
            ));
        }
        let writes_since_publication = &self.intervening_writes[recorded.write_log_start..];
        validate_publication_before_notification(
            &recorded.event,
            &notification,
            writes_since_publication,
        )?;
        self.publications[publication_index].consumed = true;
        Ok(notify_digest)
    }

    /// Record a scoped `Completion` ordering event and return its canonical
    /// SHA-256 identity digest.
    pub fn record_completion_event(
        &mut self,
        completion: OrderingEvent,
    ) -> Result<[u8; 32], AccessPlanDiagnostic> {
        if completion.role != OrderingRole::Completion {
            return Err(AccessPlanDiagnostic(
                "expected a Completion ordering event".into(),
            ));
        }
        let _ = checked_range_end(completion.offset, completion.length, "completion")?;
        let digest = completion.canonical_identity_digest();
        if self
            .completions
            .iter()
            .any(|recorded| recorded.event.event == completion.event || recorded.digest == digest)
        {
            return Err(AccessPlanDiagnostic(
                "completion ordering event is already recorded".into(),
            ));
        }
        self.completions.push(RecordedCompletion {
            event: completion,
            digest,
            acquired: false,
        });
        Ok(digest)
    }

    /// Consume a previously recorded `Completion` ordering event with a
    /// matching `Acquisition` ordering event and proven borrower release.
    pub fn record_acquisition(
        &mut self,
        completion_event: OrderingEventId,
        acquisition: OrderingEvent,
        borrower_released: bool,
    ) -> Result<[u8; 32], AccessPlanDiagnostic> {
        let completion_index = self
            .completions
            .iter()
            .position(|recorded| recorded.event.event == completion_event)
            .ok_or_else(|| {
                AccessPlanDiagnostic("referenced Completion ordering event was not recorded".into())
            })?;
        let recorded = self.completions[completion_index];
        if recorded.acquired {
            return Err(AccessPlanDiagnostic(
                "Completion ordering event was already consumed by an Acquisition".into(),
            ));
        }
        let acquisition_digest = acquisition.canonical_identity_digest();
        if acquisition_digest == recorded.digest {
            return Err(AccessPlanDiagnostic(
                "Acquisition ordering event cannot share canonical identity with Completion".into(),
            ));
        }
        validate_acquisition_consumes_completion(&recorded.event, &acquisition, borrower_released)?;
        self.completions[completion_index].acquired = true;
        Ok(acquisition_digest)
    }

    /// Verify that an ordering event carries both the expected `OrderingRole`
    /// and the expected canonical SHA-256 identity digest. An equal payload
    /// with a different `OrderingRole` fails both role and digest verification.
    pub fn verify_ordering_event_role_digest(
        event: &OrderingEvent,
        expected_role: OrderingRole,
        expected_digest: [u8; 32],
    ) -> Result<(), AccessPlanDiagnostic> {
        if event.role != expected_role {
            return Err(AccessPlanDiagnostic(
                format!(
                    "ordering event role {:?} does not match expected role {:?}",
                    event.role, expected_role
                )
                .into(),
            ));
        }
        if event.canonical_identity_digest() != expected_digest {
            return Err(AccessPlanDiagnostic(
                "ordering event canonical identity digest does not match expected commitment"
                    .into(),
            ));
        }
        Ok(())
    }

    /// Complete a live external loan and restore `Stable` CPU custody only when
    /// `access_admission::complete_external_loan` proves borrower release and
    /// ordering/coherence obligations. On failure, the external loan remains
    /// active so CPU access stays excluded.
    pub fn complete_external_loan(
        &mut self,
        completion: ExternalLoanCompletion,
    ) -> Result<RestoredCpuCustody, AccessPlanDiagnostic> {
        let loan_index = self
            .active_loans
            .iter()
            .position(|active| active.grant.loan == completion.loan)
            .ok_or_else(|| {
                AccessPlanDiagnostic(
                    "external loan is not active in the device access ledger".into(),
                )
            })?;
        let restored = complete_external_loan(
            &self.active_loans[loan_index].grant,
            &self.active_loans[loan_index].confinement,
            &completion,
        )?;
        self.active_loans.swap_remove(loan_index);
        Ok(restored)
    }
}
