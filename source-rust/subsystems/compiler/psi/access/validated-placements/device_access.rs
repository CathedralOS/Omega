// DMA external loans, confinement receipts, and scoped Terminal Psi ordering
// events (`wiki/spec/resources/device_access.md`).
//
// `validate_external_loan_transfer` requires an exact `ConfinementReceipt`
// proving borrower, device, direction, address space, mapping era, lineage,
// range containment, and attenuated rights before any transfer starts.
// `complete_external_loan` restores CPU `Stable` custody only when the live
// loan and confinement receipt match verbatim and both borrower release and
// ordering/coherence obligations are proved (independent of device success or
// failure status). `OrderingEvent` encodes its `OrderingRole` discriminant into
// canonical identity so equal payloads for distinct roles are never
// interchangeable, invalidates `Publication` on any intersecting write before
// `Notification`, and binds `Acquisition` to a matching `Completion`.
//
// Scope: pure value-level validation; no hardware I/O or `unsafe` code.

use crate::AccessPlanDiagnostic;
use access_vocabulary::extent_contracts::{
    AddressSpaceId, DeviceInstanceId, ExtentLineageId, ExtentProvenanceId, ExtentRights,
    ExternalBorrowerId, ExternalCompletionFactId, ExternalLoanId, ExternalReachReceiptId,
    MappingEraId, MappingId, OrderingEventId, RuntimeScopeId,
};

/// Direction of a DMA external loan and its CPU exclusion discipline
/// (`wiki/spec/resources/device_access.md#external-loans`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ExternalLoanDirection {
    /// Shared loan: CPU mutation excluded while lent.
    DeviceReads,
    /// Exclusive loan: CPU reads and writes excluded while lent.
    DeviceWrites,
    /// Bidirectional sharing: requires explicit atomic/coherence protocol.
    BidirectionalShared,
}

impl ExternalLoanDirection {
    pub const fn excludes_cpu_writes(self) -> bool {
        match self {
            Self::DeviceReads | Self::DeviceWrites => true,
            Self::BidirectionalShared => false,
        }
    }

    pub const fn excludes_cpu_reads(self) -> bool {
        match self {
            Self::DeviceWrites => true,
            Self::DeviceReads | Self::BidirectionalShared => false,
        }
    }

    pub const fn requires_explicit_atomic_protocol(self) -> bool {
        matches!(self, Self::BidirectionalShared)
    }
}

/// Active DMA external loan grant binding borrower, device, direction, space,
/// provenance, mapping era, lineage, range, rights, and completion obligations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExternalLoanGrant {
    pub loan: ExternalLoanId,
    pub borrower: ExternalBorrowerId,
    pub device: DeviceInstanceId,
    pub direction: ExternalLoanDirection,
    pub space: AddressSpaceId,
    pub provenance: ExtentProvenanceId,
    pub mapping_era: MappingEraId,
    pub lineage: ExtentLineageId,
    pub offset: u64,
    pub length: u64,
    pub required_rights: ExtentRights,
    pub required_completion: ExternalCompletionFactId,
    pub atomic_protocol_admitted: bool,
}

/// Hardware-isolation or borrower-contract receipt confining a DMA transfer to
/// an exact range, space, mapping era, lineage, and attenuated rights.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConfinementReceipt {
    pub receipt: ExternalReachReceiptId,
    pub borrower: ExternalBorrowerId,
    pub device: DeviceInstanceId,
    pub direction: ExternalLoanDirection,
    pub space: AddressSpaceId,
    pub mapping_era: MappingEraId,
    pub lineage: ExtentLineageId,
    pub offset: u64,
    pub length: u64,
    pub attenuated_rights: ExtentRights,
}

/// Completion report for a live external loan. Device status is independent of
/// custody restoration: failure with proven release restores Stable custody,
/// whereas success without proven release never restores Stable access.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ExternalLoanCompletion {
    pub loan: ExternalLoanId,
    pub receipt: ExternalReachReceiptId,
    pub borrower: ExternalBorrowerId,
    pub device: DeviceInstanceId,
    pub direction: ExternalLoanDirection,
    pub space: AddressSpaceId,
    pub provenance: ExtentProvenanceId,
    pub mapping_era: MappingEraId,
    pub lineage: ExtentLineageId,
    pub completion_fact: ExternalCompletionFactId,
    pub device_succeeded: bool,
    pub borrower_released: bool,
    pub ordering_obligations_proved: bool,
}

/// Custody restored once completion proves borrower release and ordering.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RestoredCpuCustody {
    pub loan: ExternalLoanId,
    pub device_succeeded: bool,
}

fn checked_interval_end(
    offset: u64,
    length: u64,
    label: &str,
) -> Result<u64, AccessPlanDiagnostic> {
    if length == 0 {
        return Err(AccessPlanDiagnostic(
            format!("{label} requires a non-zero byte length").into(),
        ));
    }
    offset
        .checked_add(length)
        .ok_or_else(|| AccessPlanDiagnostic(format!("{label} byte interval overflows").into()))
}

/// Validate that a DMA transfer's `ConfinementReceipt` confines `grant` to its
/// exact borrower, device, direction, space, mapping era, lineage, range, and
/// attenuated rights before transfer starts.
pub fn validate_external_loan_transfer(
    grant: &ExternalLoanGrant,
    confinement: &ConfinementReceipt,
) -> Result<(), AccessPlanDiagnostic> {
    let grant_end = checked_interval_end(grant.offset, grant.length, "external loan grant")?;
    let confinement_end = checked_interval_end(
        confinement.offset,
        confinement.length,
        "confinement receipt",
    )?;
    if grant.direction.requires_explicit_atomic_protocol() && !grant.atomic_protocol_admitted {
        return Err(AccessPlanDiagnostic(
            "bidirectional external loan requires an admitted atomic/coherence protocol".into(),
        ));
    }
    if grant.borrower != confinement.borrower || grant.device != confinement.device {
        return Err(AccessPlanDiagnostic(
            "confinement receipt borrower or device does not match external loan grant".into(),
        ));
    }
    if grant.direction != confinement.direction {
        return Err(AccessPlanDiagnostic(
            "confinement receipt direction does not match external loan grant".into(),
        ));
    }
    if grant.space != confinement.space {
        return Err(AccessPlanDiagnostic(
            "confinement receipt address space does not match external loan grant".into(),
        ));
    }
    if grant.mapping_era != confinement.mapping_era || grant.lineage != confinement.lineage {
        return Err(AccessPlanDiagnostic(
            "stale confinement receipt: mapping era or lineage does not match external loan grant"
                .into(),
        ));
    }
    // Confinement must cover the exact granted range without overbroad reach.
    if confinement.offset != grant.offset || confinement_end != grant_end {
        return Err(AccessPlanDiagnostic(
            "confinement receipt range is missing or overbroad for external loan grant".into(),
        ));
    }
    if !grant
        .required_rights
        .as_slice()
        .iter()
        .all(|&right| confinement.attenuated_rights.contains_id(right))
    {
        return Err(AccessPlanDiagnostic(
            "confinement receipt attenuated rights do not cover required loan rights".into(),
        ));
    }
    Ok(())
}

/// Complete a live external loan and restore Stable CPU custody only when
/// every loan/confinement binding matches and both borrower release and
/// ordering/coherence obligations are proved.
pub fn complete_external_loan(
    grant: &ExternalLoanGrant,
    confinement: &ConfinementReceipt,
    completion: &ExternalLoanCompletion,
) -> Result<RestoredCpuCustody, AccessPlanDiagnostic> {
    validate_external_loan_transfer(grant, confinement)?;
    if completion.loan != grant.loan
        || completion.receipt != confinement.receipt
        || completion.borrower != grant.borrower
        || completion.device != grant.device
        || completion.direction != grant.direction
        || completion.space != grant.space
        || completion.provenance != grant.provenance
        || completion.mapping_era != grant.mapping_era
        || completion.lineage != grant.lineage
        || completion.completion_fact != grant.required_completion
    {
        return Err(AccessPlanDiagnostic(
            "external loan completion does not match the active loan and confinement receipt"
                .into(),
        ));
    }
    if !completion.borrower_released {
        return Err(AccessPlanDiagnostic(
            "external loan completion without proven borrower release never restores Stable access"
                .into(),
        ));
    }
    if !completion.ordering_obligations_proved {
        return Err(AccessPlanDiagnostic(
            "external loan completion without proved ordering/coherence obligations never restores Stable access".into(),
        ));
    }
    Ok(RestoredCpuCustody {
        loan: grant.loan,
        device_succeeded: completion.device_succeeded,
    })
}

/// Distinct ordering roles whose discriminant enters canonical identity
/// (`wiki/spec/resources/device_access.md#ordering-roles`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum OrderingRole {
    Publication = 1,
    CacheMaintenance = 2,
    Notification = 3,
    Completion = 4,
    Acquisition = 5,
}

/// Scoped Terminal Psi ordering event tying exact ranges, mapping, device
/// instance, and runtime queue/session scope to its ordering role.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct OrderingEvent {
    pub event: OrderingEventId,
    pub role: OrderingRole,
    pub loan: ExternalLoanId,
    pub device: DeviceInstanceId,
    pub runtime_scope: RuntimeScopeId,
    pub mapping: MappingId,
    pub space: AddressSpaceId,
    pub offset: u64,
    pub length: u64,
}

impl OrderingEvent {
    /// Canonical SHA-256 identity digest including the `OrderingRole`
    /// discriminant so equal payloads for different roles are never
    /// interchangeable.
    pub fn canonical_identity_digest(&self) -> [u8; 32] {
        let mut encoder = crate::digest_encoder::DomainDigestEncoder::new(
            b"omega.device_access.ordering_event.v1\0",
        );
        encoder.u64(u64::from(self.role as u8));
        encoder.u64(self.event.normalized_identity());
        encoder.u64(self.loan.normalized_identity());
        encoder.u64(self.device.normalized_identity());
        encoder.u64(self.runtime_scope.normalized_identity());
        encoder.u64(self.mapping.normalized_identity());
        encoder.u64(self.space.normalized_identity());
        encoder.u64(self.offset);
        encoder.u64(self.length);
        encoder.finish()
    }
}

/// Validate that a `Publication` event remains valid when consumed by a
/// `Notification` event: any intersecting write in the same space/mapping
/// between publication and notification invalidates the publication.
pub fn validate_publication_before_notification(
    publication: &OrderingEvent,
    notification: &OrderingEvent,
    intervening_writes: &[(AddressSpaceId, MappingId, u64, u64)],
) -> Result<(), AccessPlanDiagnostic> {
    if publication.role != OrderingRole::Publication {
        return Err(AccessPlanDiagnostic(
            "expected a Publication ordering event".into(),
        ));
    }
    if notification.role != OrderingRole::Notification {
        return Err(AccessPlanDiagnostic(
            "expected a Notification ordering event".into(),
        ));
    }
    if publication.loan != notification.loan
        || publication.device != notification.device
        || publication.runtime_scope != notification.runtime_scope
    {
        return Err(AccessPlanDiagnostic(
            "notification does not match publication loan, device, or runtime scope".into(),
        ));
    }
    let pub_end = checked_interval_end(publication.offset, publication.length, "publication")?;
    for &(space, mapping, write_offset, write_length) in intervening_writes {
        if space != publication.space || mapping != publication.mapping || write_length == 0 {
            continue;
        }
        let write_end = checked_interval_end(write_offset, write_length, "intervening write")?;
        if write_offset < pub_end && publication.offset < write_end {
            return Err(AccessPlanDiagnostic(
                "intersecting write invalidated Publication before Notification consumed it".into(),
            ));
        }
    }
    Ok(())
}

/// Validate that an `Acquisition` event consumes a `Completion` event tied to
/// the exact same external loan, device instance, and runtime scope.
pub fn validate_acquisition_consumes_completion(
    completion: &OrderingEvent,
    acquisition: &OrderingEvent,
    borrower_released: bool,
) -> Result<(), AccessPlanDiagnostic> {
    if completion.role != OrderingRole::Completion {
        return Err(AccessPlanDiagnostic(
            "expected a Completion ordering event".into(),
        ));
    }
    if acquisition.role != OrderingRole::Acquisition {
        return Err(AccessPlanDiagnostic(
            "expected an Acquisition ordering event".into(),
        ));
    }
    if completion.loan != acquisition.loan
        || completion.device != acquisition.device
        || completion.runtime_scope != acquisition.runtime_scope
    {
        return Err(AccessPlanDiagnostic(
            "acquisition does not match completion loan, device, or runtime scope".into(),
        ));
    }
    if !borrower_released {
        return Err(AccessPlanDiagnostic(
            "acquisition requires proven borrower release before restoring Stable CPU view".into(),
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use access_vocabulary::extent_contracts::ExtentRightId;

    fn sample_grant_and_confinement() -> (ExternalLoanGrant, ConfinementReceipt) {
        let right = ExtentRightId::from_normalized_identity(1).expect("right");
        let rights = ExtentRights::from_normalized_identities([right]);
        let grant = ExternalLoanGrant {
            loan: ExternalLoanId::from_normalized_identity(10).expect("loan"),
            borrower: ExternalBorrowerId::from_normalized_identity(20).expect("borrower"),
            device: DeviceInstanceId::from_normalized_identity(30).expect("device"),
            direction: ExternalLoanDirection::DeviceWrites,
            space: AddressSpaceId::from_normalized_identity(40).expect("space"),
            provenance: ExtentProvenanceId::from_normalized_identity(50).expect("provenance"),
            mapping_era: MappingEraId::from_normalized_identity(60).expect("era"),
            lineage: ExtentLineageId::from_normalized_identity(70).expect("lineage"),
            offset: 4096,
            length: 4096,
            required_rights: rights.clone(),
            required_completion: ExternalCompletionFactId::from_normalized_identity(80)
                .expect("completion"),
            atomic_protocol_admitted: false,
        };
        let confinement = ConfinementReceipt {
            receipt: ExternalReachReceiptId::from_normalized_identity(90).expect("receipt"),
            borrower: grant.borrower,
            device: grant.device,
            direction: grant.direction,
            space: grant.space,
            mapping_era: grant.mapping_era,
            lineage: grant.lineage,
            offset: grant.offset,
            length: grant.length,
            attenuated_rights: rights,
        };
        (grant, confinement)
    }

    #[test]
    fn external_loan_transfer_and_completion_enforce_confinement_and_release() {
        let (grant, confinement) = sample_grant_and_confinement();
        validate_external_loan_transfer(&grant, &confinement).expect("exact confinement passes");
        // Device failure with proven release still restores Stable CPU custody.
        let completion = ExternalLoanCompletion {
            loan: grant.loan,
            receipt: confinement.receipt,
            borrower: grant.borrower,
            device: grant.device,
            direction: grant.direction,
            space: grant.space,
            provenance: grant.provenance,
            mapping_era: grant.mapping_era,
            lineage: grant.lineage,
            completion_fact: grant.required_completion,
            device_succeeded: false,
            borrower_released: true,
            ordering_obligations_proved: true,
        };
        let restored = complete_external_loan(&grant, &confinement, &completion)
            .expect("proven release restores custody even on device failure");
        assert!(!restored.device_succeeded);

        // Device success WITHOUT proven release must reject.
        let mut unreleased = completion;
        unreleased.device_succeeded = true;
        unreleased.borrower_released = false;
        assert!(complete_external_loan(&grant, &confinement, &unreleased).is_err());

        // Overbroad or stale confinement rejects before transfer.
        let mut overbroad = confinement.clone();
        overbroad.length = 8192;
        assert!(validate_external_loan_transfer(&grant, &overbroad).is_err());
        let mut stale = confinement;
        stale.mapping_era = MappingEraId::from_normalized_identity(61).expect("new era");
        assert!(validate_external_loan_transfer(&grant, &stale).is_err());
    }

    #[test]
    fn ordering_roles_have_distinct_identities_and_invalidate_on_intersecting_writes() {
        let base = OrderingEvent {
            event: OrderingEventId::from_normalized_identity(1).expect("event"),
            role: OrderingRole::Publication,
            loan: ExternalLoanId::from_normalized_identity(10).expect("loan"),
            device: DeviceInstanceId::from_normalized_identity(30).expect("device"),
            runtime_scope: RuntimeScopeId::from_normalized_identity(100).expect("scope"),
            mapping: MappingId::from_normalized_identity(200).expect("mapping"),
            space: AddressSpaceId::from_normalized_identity(40).expect("space"),
            offset: 4096,
            length: 512,
        };
        let notify = OrderingEvent {
            role: OrderingRole::Notification,
            ..base
        };
        assert_ne!(
            base.canonical_identity_digest(),
            notify.canonical_identity_digest()
        );
        // Disjoint write preserves publication.
        validate_publication_before_notification(
            &base,
            &notify,
            &[(base.space, base.mapping, 8192, 64)],
        )
        .expect("disjoint write does not invalidate publication");
        // Intersecting write invalidates publication.
        assert!(
            validate_publication_before_notification(
                &base,
                &notify,
                &[(base.space, base.mapping, 4200, 16)],
            )
            .is_err()
        );
        let completion = OrderingEvent {
            role: OrderingRole::Completion,
            ..base
        };
        let acquisition = OrderingEvent {
            role: OrderingRole::Acquisition,
            ..base
        };
        validate_acquisition_consumes_completion(&completion, &acquisition, true)
            .expect("matching completion + release passes");
        assert!(
            validate_acquisition_consumes_completion(&completion, &acquisition, false).is_err()
        );
    }
}
