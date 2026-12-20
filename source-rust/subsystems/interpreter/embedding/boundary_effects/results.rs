// Boundary effect result types, host custody preflight checks, boundary crash
// admission, and result commitment into Terminal Psi execution state.

use crate::boundary::effects::TerminalEffect;
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::results::{TerminalCrash, TerminalCrashSite};
use crate::boundary::values::{
    TerminalAggregateValue, TerminalScalarValue, TerminalStructuralValue,
};
use crate::engine::execution::TerminalExecution;
use semantic_vocabulary::StructuralTypeId;
use terminal_psi::BoundaryMachineDeclaration;
use terminal_psi::BoundaryMachineResult;
use terminal_psi::CrashCause;
use terminal_psi::OperationResult;
use terminal_psi::StructuralMultiplicity;
use terminal_psi::StructuralTypeDeclaration;
use terminal_psi::StructuralTypeShape;

#[derive(Clone, PartialEq, Eq)]
pub struct TerminalByteSequenceValue(crate::storage::byte_sequences::ByteSequenceView);

impl std::fmt::Debug for TerminalByteSequenceValue {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("TerminalByteSequenceValue")
            .field("length", &self.0.bytes().len())
            .finish()
    }
}

impl TerminalByteSequenceValue {
    pub fn copy(
        bytes: &[u8],
        account: Option<&build_model::accounting::EvaluationInvocationAccount>,
    ) -> Result<Self, TerminalInterpretError> {
        let storage =
            crate::storage::byte_sequences::storage::ByteSequenceStorage::copy(bytes, account)?;
        Ok(Self(crate::storage::byte_sequences::ByteSequenceView::new(
            storage,
        )))
    }

    pub(crate) fn bytes(&self) -> &[u8] {
        self.0.bytes()
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TerminalEffectResult {
    Crash(CrashCause),
    Unit,
    Scalar(TerminalScalarValue),
    Aggregate(TerminalAggregateValue),
    Structural(TerminalStructuralValue),
    ByteSequence(TerminalByteSequenceValue),
    CapturedReference(super::storage_inputs::TerminalBoundaryReferenceSelection),
    Reference(TerminalReferenceResult),
}

/// A live scalar endpoint supplied under the admitted reference contract.
/// Copies retain backing identity; comparing payloads never reads the host.
#[derive(Debug, Clone)]
pub struct TerminalReferenceScalarBacking {
    pub path: Vec<semantic_vocabulary::CanonicalStructuralPathSegment>,
    pub backing: std::rc::Rc<dyn crate::TerminalScalarBacking>,
}

impl PartialEq for TerminalReferenceScalarBacking {
    fn eq(&self, other: &Self) -> bool {
        self.path == other.path && std::rc::Rc::ptr_eq(&self.backing, &other.backing)
    }
}
impl Eq for TerminalReferenceScalarBacking {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TerminalReferencePayload {
    Aggregate(TerminalAggregateValue),
    /// The aggregate follows declaration order; backing rows cover every
    /// scalar exactly once in canonical path order. Reads remain live and
    /// recheck the receiving declaration's representation and restrictions.
    Resident {
        aggregate: TerminalAggregateValue,
        scalars: Vec<TerminalReferenceScalarBacking>,
    },
    Zeroed,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalReferenceResult {
    pub referent: TerminalReferencePayload,
    pub references: Vec<(
        Vec<semantic_vocabulary::CanonicalStructuralPathSegment>,
        TerminalReferenceResult,
    )>, // Nested reference fields under `referent`, keyed by canonical path.
}

impl TerminalExecution<'_> {
    pub(crate) fn admit_boundary_crash(
        &self,
        declaration: &BoundaryMachineDeclaration,
        effect: &TerminalEffect,
        cause: CrashCause,
    ) -> Result<TerminalCrash, TerminalInterpretError> {
        let TerminalEffect::BoundaryCall {
            site:
                crate::TerminalEffectWait {
                    program,
                    machine,
                    block,
                    operation,
                    boundary,
                },
            arguments,
            ..
        } = effect
        else {
            return Err(malformed());
        };
        if program != &self.program.identity
            || *machine != self.current_machine
            || *block != self.current
            || *boundary != declaration.id
        {
            return Err(malformed());
        }
        let arguments = super::boundary_predicates::scalar_literals(arguments)?;
        super::crash_outcome::validate_boundary_crash_outcome(declaration, &arguments, cause)
            .map_err(|reason| TerminalInterpretError::BoundaryCrashNotPermitted {
                operation: *operation,
                boundary: *boundary,
                cause,
                reason,
            })?;
        Ok(TerminalCrash {
            site: TerminalCrashSite::BoundaryCall {
                machine: self.current_machine,
                block: self.current,
                operation: *operation,
                boundary: *boundary,
            },
            cause,
            site_guard: Vec::new(),
            frontier_lower_bound: self.live_claims.keys().copied().collect(),
        })
    }

    pub(crate) fn preflight_boundary_result(
        &self,
        boundary: &BoundaryMachineDeclaration,
        result: &OperationResult,
    ) -> Result<(), TerminalInterpretError> {
        if boundary.requires_checked_result(
            &self.program.catalogs.types.structural_domains,
            &self.program.catalogs.types.scalar_qualifications.domains,
        ) {
            return Err(TerminalInterpretError::RuntimeSupplySelectionRejected {
                boundary: boundary.id,
                reason: "host import cannot establish result provenance owned by another issuer",
            });
        }
        if let Some(result) = result.as_structural() {
            if !result.projected_qualifications.is_empty()
                || (!result.claims.is_empty()
                    && result.multiplicity != StructuralMultiplicity::Linear)
                || self.structural_values.contains_key(&result.place)
                || self.live_affine_discard_at(result.place).is_some()
            {
                return Err(malformed());
            }
            if requires_materialized_host_custody(&self.structural_types(), result.structural_type)
                && !self.supports_boundary_aggregate_result(boundary, result)
                && !self.supports_byte_sequence_result(result)
                && !self
                    .supports_captured_reference_result(&boundary.result_reference_regions, result)
                && !(self.supports_host_reference_result(result)
                    && (self.has_provider_reference_result_slot(boundary, result)
                        || boundary.result_reference_regions.iter().any(|region| {
                            region.path.is_empty()
                                && matches!(
                                    region.origin,
                                    terminal_psi::TerminalDynamicReferenceOrigin::Invocation { .. }
                                )
                        })))
            {
                return Err(malformed());
            }
        }
        Ok(())
    }

    fn has_provider_reference_result_slot(
        &self,
        boundary: &BoundaryMachineDeclaration,
        result: &terminal_psi::StructuralOperationResult,
    ) -> bool {
        use terminal_semantics::descriptor_results::{
            DescriptorProviderOutput, DescriptorSlotKind, DescriptorStoredOrigin,
        };
        if !self
            .reference_contract(result.structural_type)
            .is_ok_and(|(_, access)| {
                matches!(
                    access,
                    terminal_psi::StructuralAccess::SharedBorrow
                        | terminal_psi::StructuralAccess::MutableBorrow
                )
            })
        {
            return false;
        }
        // The semantic owner validates the complete frontier and its exact
        // result place. Input lifetime debts do not locate provider bytes.
        terminal_semantics::boundary_result_slots(
            &self.program.catalogs.types.structural_types, boundary,
            DescriptorSlotKind::BorrowedStorage, result,
        ).is_ok_and(|slots| matches!(slots.as_slice(), [slot]
            if matches!(slot.origins.as_slice(), [DescriptorStoredOrigin::Provider(origin)]
                if origin.boundary == boundary.id
                    && matches!(&origin.output, DescriptorProviderOutput::Result(path) if path.is_empty()))))
    }

    pub(crate) fn supports_provider_reference_result(
        &self,
        boundary: &BoundaryMachineDeclaration,
        result: &terminal_psi::StructuralOperationResult,
    ) -> bool {
        self.supports_host_reference_result(result)
            && self.has_provider_reference_result_slot(boundary, result)
    }

    pub(crate) fn supports_captured_reference_result(
        &self,
        regions: &[terminal_psi::TerminalDynamicReferenceRegion],
        result: &terminal_psi::StructuralOperationResult,
    ) -> bool {
        result.qualifications.is_empty()
            && result.projected_qualifications.is_empty()
            && result.claims.is_empty()
            && !regions.is_empty()
            && regions.iter().all(|region| {
                region.path.is_empty()
                    && matches!(
                        region.origin,
                        terminal_psi::TerminalDynamicReferenceOrigin::Parameter { .. }
                    )
            })
            && matches!(
                self.structural_types()
                    .get(&result.structural_type)
                    .map(|row| &row.shape),
                Some(StructuralTypeShape::Reference {
                    access: terminal_psi::StructuralAccess::SharedBorrow
                        | terminal_psi::StructuralAccess::MutableBorrow,
                    ..
                })
            )
    }

    pub(crate) fn commit_boundary_reference_result(
        &mut self,
        result: &terminal_psi::StructuralOperationResult,
        prepared: crate::storage::reference::PreparedReference,
    ) -> Result<(), TerminalInterpretError> {
        if self.structural_values.contains_key(&result.place)
            || self.live_affine_discard_at(result.place).is_some()
        {
            return Err(malformed());
        }
        let mut cursor = self.local_structural_identities.cursor();
        let mut carrier = TerminalStructuralValue::minted(
            self.local_structural_identities
                .allocate_staged(&mut cursor)?,
            result.structural_type,
            Vec::new(),
        );
        carrier.projected_qualifications = prepared.projected_qualifications;
        let referent_key = crate::boundary::values::StructuralRuntimePlace::from(&carrier);
        let mut staged_referent = crate::storage::runtime_rows::RuntimeRows::from_rows(
            self.account.as_ref(),
            [(referent_key, prepared.referent)],
        )?;
        let mut staged_value = crate::storage::runtime_rows::RuntimeRows::from_rows(
            self.account.as_ref(),
            [(result.place, carrier)],
        )?;
        self.reference_referents.validate_append(&staged_referent)?;
        self.structural_values.validate_append(&staged_value)?;
        self.reference_referents.append(&mut staged_referent)?;
        self.structural_values.append(&mut staged_value)?;
        self.local_structural_identities.commit_cursor(cursor);
        self.track_affine_result(result);
        Ok(())
    }

    fn supports_byte_sequence_result(
        &self,
        result: &terminal_psi::StructuralOperationResult,
    ) -> bool {
        result.qualifications.is_empty()
            && result.projected_qualifications.is_empty()
            && result.claims.is_empty()
            && matches!(
                self.structural_types()
                    .get(&result.structural_type)
                    .map(|definition| &definition.shape),
                Some(StructuralTypeShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BorrowedView {
                        access: Some(terminal_psi::StructuralAccess::SharedBorrow),
                    }
                ))
            )
    }

    fn supports_host_reference_result(
        &self,
        result: &terminal_psi::StructuralOperationResult,
    ) -> bool {
        if !result.qualifications.is_empty()
            || !result.projected_qualifications.is_empty()
            || !result.claims.is_empty()
        {
            return false;
        }
        let types = self.structural_types();
        self.reference_contract(result.structural_type)
            .is_ok_and(|(referent, _)| {
                types.get(&referent).is_some_and(|declaration| {
                    crate::boundary::values::AggregatePlan::new(declaration, |identity| {
                        types.get(&identity)
                    })
                    .is_ok_and(|plan| plan.is_scalar())
                }) || terminal_semantics::zeroed_structural_leaves_modulo_references(
                    types.values(),
                    referent,
                )
                .is_some()
            })
    }

    fn supports_aggregate_result(&self, result: &terminal_psi::StructuralOperationResult) -> bool {
        if !result.projected_qualifications.is_empty()
            || (!result.claims.is_empty() && result.multiplicity != StructuralMultiplicity::Linear)
        {
            return false;
        }
        let types = self.structural_types();
        types
            .get(&result.structural_type)
            .is_some_and(|declaration| {
                crate::boundary::values::AggregatePlan::supports_host_result(
                    declaration,
                    |identity| types.get(&identity),
                )
            })
    }

    fn supports_boundary_aggregate_result(
        &self,
        boundary: &BoundaryMachineDeclaration,
        result: &terminal_psi::StructuralOperationResult,
    ) -> bool {
        // Copied immutable contents acquire backing under this result's
        // actual root. They neither supply an unknown lifetime frontier
        // nor locate a returned reference in an input. Keep the published
        // lifetime debts; spatial reference returns use their existing
        // captured/reference completion instead of fresh byte contents.
        self.supports_aggregate_result(result)
            && terminal_semantics::boundary_result_lifetimes(
                &self.program.catalogs.types.structural_types,
                boundary,
            )
            .is_ok()
    }
}

fn inspect_custody_declaration(
    types: &crate::embedding::program::ProgramDeclarations<'_, StructuralTypeDeclaration>,
    type_id: StructuralTypeId,
    pending: &mut Vec<StructuralTypeId>,
) -> bool {
    let Some(declaration) = types.get(&type_id) else {
        return true;
    };
    match &declaration.shape {
        StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::TypeParameter
        | StructuralTypeShape::ByteSequence(_)
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::Sum { .. }
        | StructuralTypeShape::Mixed { .. }
        | StructuralTypeShape::TargetSum { .. } => {
            return true;
        }
        StructuralTypeShape::FixedArray {
            element,
            length: terminal_psi::ArrayExtent::Literal(_),
        } => {
            if types.scalar_array_leaf_shape(type_id).is_some() {
                return true;
            }
            pending.push(*element);
        }
        StructuralTypeShape::FixedArray { element, .. }
        | StructuralTypeShape::ElementView { element, .. } => pending.push(*element),
        StructuralTypeShape::Opaque
        | StructuralTypeShape::PrimitiveScalar(_)
        | StructuralTypeShape::Record { .. } => {}
    }
    for field in declaration.shape.fields() {
        match field.field_type {
            terminal_psi::StructuralFieldType::BoundedInteger(_)
            | terminal_psi::StructuralFieldType::RefinedScalar(_)
            | terminal_psi::StructuralFieldType::Atomic(_)
            | terminal_psi::StructuralFieldType::AtomicBoundedInteger(_)
            | terminal_psi::StructuralFieldType::ByteSequence(_)
            | terminal_psi::StructuralFieldType::PredicateByteSequence { .. } => return true,
            terminal_psi::StructuralFieldType::Structural(child) => pending.push(child),
            terminal_psi::StructuralFieldType::Scalar(_)
            | terminal_psi::StructuralFieldType::IeeeFloat(_)
            | terminal_psi::StructuralFieldType::Erased { .. } => {}
        }
    }
    false
}

// Returns true when a structural type contains references, byte sequences,
// sums, atomics, bounded/refined scalars, or fixed scalar arrays — meaning a
// bare opaque `TerminalEffectResult::Structural` cannot represent its custody
// and the host must supply materialized typed backing instead.
pub(crate) fn requires_materialized_host_custody(
    types: &crate::embedding::program::ProgramDeclarations<'_, StructuralTypeDeclaration>,
    root: StructuralTypeId,
) -> bool {
    let mut pending = Vec::new();
    if inspect_custody_declaration(types, root, &mut pending) {
        return true;
    }
    if pending.is_empty() {
        return false;
    }
    let mut visited = arena::IdSet::<StructuralTypeId>::new();
    visited.insert(root);
    while let Some(current) = pending.pop() {
        if !visited.insert(current) {
            continue;
        }
        if inspect_custody_declaration(types, current, &mut pending) {
            return true;
        }
    }
    false
}

impl TerminalExecution<'_> {
    pub(crate) fn commit_host_boundary_result(
        &mut self,
        boundary: &BoundaryMachineDeclaration,
        result: &OperationResult,
        returned: TerminalEffectResult,
    ) -> Result<(), TerminalInterpretError> {
        if matches!(
            &returned,
            TerminalEffectResult::Reference(TerminalReferenceResult {
                referent: TerminalReferencePayload::Resident { .. },
                ..
            })
        ) && !result
            .as_structural()
            .is_some_and(|result| self.supports_provider_reference_result(boundary, result))
        {
            return Err(malformed());
        }
        self.commit_boundary_result(result, &boundary.result, returned)
    }

    pub(crate) fn commit_boundary_result(
        &mut self,
        result: &OperationResult,
        expected: &BoundaryMachineResult,
        returned: TerminalEffectResult,
    ) -> Result<(), TerminalInterpretError> {
        match (result, expected, returned) {
            (
                OperationResult::Structural(declaration),
                BoundaryMachineResult::Structural(expected),
                TerminalEffectResult::ByteSequence(bytes),
            ) if declaration.structural_type == expected.structural_type
                && declaration.multiplicity == expected.multiplicity
                && expected.qualifications.is_empty()
                && expected.projected_qualifications.is_empty()
                && self.supports_byte_sequence_result(declaration) =>
            {
                if self.byte_sequence_values.contains_key(&declaration.place)
                    || self.structural_values.contains_key(&declaration.place)
                    || self.live_affine_discard_at(declaration.place).is_some()
                {
                    return Err(malformed());
                }
                let bytes = bytes.0.into_account(self.account.as_ref())?;
                let mut cursor = self.local_structural_identities.cursor();
                let value = TerminalStructuralValue::minted(
                    self.local_structural_identities
                        .allocate_staged(&mut cursor)?,
                    declaration.structural_type,
                    Vec::new(),
                );
                let mut staged_bytes = crate::storage::runtime_rows::RuntimeRows::from_rows(
                    self.account.as_ref(),
                    [(
                        declaration.place,
                        crate::storage::byte_sequences::binding::ByteSequenceBinding::Immutable(
                            bytes,
                        ),
                    )],
                )?;
                let mut staged_value = crate::storage::runtime_rows::RuntimeRows::from_rows(
                    self.account.as_ref(),
                    [(declaration.place, value)],
                )?;
                self.byte_sequence_values.validate_append(&staged_bytes)?;
                self.structural_values.validate_append(&staged_value)?;
                self.byte_sequence_values.append(&mut staged_bytes)?;
                self.structural_values.append(&mut staged_value)?;
                self.local_structural_identities.commit_cursor(cursor);
                self.track_affine_result(declaration);
            }
            (OperationResult::Unit, BoundaryMachineResult::Unit, TerminalEffectResult::Unit) => {}
            (
                OperationResult::Scalar(declaration),
                BoundaryMachineResult::Scalar(expected),
                TerminalEffectResult::Scalar(value),
            ) if declaration.value_type() == *expected
                && value.scalar_type() == expected.scalar_type
                && crate::engine::scalar_operations::terminal_scalar_belongs_to_type(&value) =>
            {
                self.values.insert(declaration.id, value)?;
            }
            (
                OperationResult::Structural(declaration),
                BoundaryMachineResult::Structural(expected),
                TerminalEffectResult::Aggregate(value),
            ) if declaration.structural_type == expected.structural_type
                && declaration.multiplicity == expected.multiplicity
                && declaration.qualifications == expected.qualifications
                && declaration.projected_qualifications.is_empty()
                && expected.projected_qualifications.is_empty()
                && self.supports_aggregate_result(declaration) =>
            {
                self.publish_aggregate(declaration, value)?;
            }
            (
                OperationResult::Structural(declaration),
                BoundaryMachineResult::Structural(expected),
                TerminalEffectResult::Structural(value),
            ) if declaration.structural_type == expected.structural_type
                && declaration.multiplicity == expected.multiplicity
                && declaration.qualifications == expected.qualifications
                && declaration.projected_qualifications.is_empty()
                && expected.projected_qualifications.is_empty()
                && value.structural_type == expected.structural_type
                && value.qualifications == expected.qualifications
                && value.path.is_empty()
                && !requires_materialized_host_custody(
                    &self.structural_types(),
                    declaration.structural_type,
                ) =>
            {
                if self.structural_values.contains_key(&declaration.place)
                    || self.live_affine_discard_at(declaration.place).is_some()
                {
                    return Err(malformed());
                }
                let atom_place = crate::boundary::values::StructuralRuntimePlace::from(&value);
                let atom_identity = value.opaque_identity;
                let mut staged_value = crate::storage::runtime_rows::RuntimeRows::from_rows(
                    self.account.as_ref(),
                    [(declaration.place, value)],
                )?;
                self.structural_values.validate_append(&staged_value)?;
                self.structural_host_atoms.insert(
                    atom_place,
                    crate::storage::structural_storage::HostStructuralPayload::Opaque(
                        atom_identity,
                    ),
                )?;
                self.structural_values.append(&mut staged_value)?;
                self.track_affine_result(declaration);
            }
            (
                OperationResult::Structural(declaration),
                BoundaryMachineResult::Structural(expected),
                TerminalEffectResult::Reference(supply),
            ) if declaration.structural_type == expected.structural_type
                && declaration.multiplicity == expected.multiplicity
                && declaration.qualifications == expected.qualifications
                && declaration.projected_qualifications.is_empty()
                && expected.projected_qualifications.is_empty()
                && declaration.claims.is_empty()
                && self.supports_host_reference_result(declaration) =>
            {
                self.publish_host_reference_result(declaration, supply)?;
            }
            _ => return Err(malformed()),
        }
        Ok(())
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::engine::calls::frames::tests::empty_program;
    use build_model::accounting::BuildEvaluationSponsor;
    use build_model::contracts::{
        BuildEvaluationSponsorLimits, EvaluationMeasurementIdentity,
        TerminalStorageScheduleIdentity,
    };
    use semantic_vocabulary::{PlaceId, StructuralTypeId};
    use std::sync::Arc;
    use terminal_psi::{
        BoundaryStructuralResultDeclaration, ByteSequenceCarrier, StructuralAccess,
    };

    #[test]
    fn immutable_host_bytes_retain_accounted_snapshot_until_last_copy_drops() {
        let measurement = EvaluationMeasurementIdentity::TerminalPsi {
            work_schedule: terminal_work::WorkSchedule::CURRENT.identity(),
            storage_schedule: TerminalStorageScheduleIdentity::CURRENT,
        };
        let sponsor = BuildEvaluationSponsor::new_with_measurement(
            BuildEvaluationSponsorLimits::new(100, 8, 2, 2, 100, 4, 100, 100).unwrap(),
            measurement,
        )
        .unwrap();
        let account = sponsor.begin_invocation(measurement, 100).unwrap();
        let mut input = *b"path";
        let bytes = TerminalByteSequenceValue::copy(&input, Some(&account)).unwrap();
        input[0] = b'X';
        assert_eq!(&input, b"Xath");
        let retained = bytes.clone();
        drop(bytes);
        assert_eq!(retained.0.bytes(), b"path");
        assert_eq!(sponsor.live_payload_bytes(), 4);
        assert!(TerminalByteSequenceValue::copy(b"x", Some(&account)).is_err());
        assert_eq!(sponsor.live_payload_bytes(), 4);
        drop(retained);
        assert_eq!(sponsor.live_payload_bytes(), 0);
        let unaccounted = TerminalByteSequenceValue::copy(b"path", None).unwrap();
        let adopted = unaccounted.0.into_account(Some(&account)).unwrap();
        assert_eq!(adopted.bytes(), b"path");
        assert_eq!(sponsor.live_payload_bytes(), 4);
        assert!(
            TerminalByteSequenceValue::copy(b"x", None)
                .unwrap()
                .0
                .into_account(Some(&account))
                .is_err()
        );
        drop(adopted);
        assert_eq!(sponsor.live_payload_bytes(), 0);
    }

    #[test]
    fn host_aggregate_results_require_complete_typed_backing_before_publication() {
        use crate::boundary::values::{
            StructuralByteSequenceRuntimeField, StructuralFieldNamespace, StructuralRuntimePlace,
            StructuralScalarRuntimeField,
        };
        use crate::{TerminalBoundaryStorageValue, TerminalStorageContents};
        use semantic_vocabulary::{
            CanonicalStructuralPathSegment as Path, IntegerSign, IntegerType, IntegerValue,
            ScalarType, StructuralFieldId,
        };
        use terminal_psi::{
            BindingRelevance, StructuralFieldDeclaration, StructuralFieldType,
            StructuralRecordStorage, TerminalIdentityIndex,
        };
        for invalid in 0..7 {
            let structural_type = StructuralTypeId::new(1).unwrap();
            let scalar_field = StructuralFieldId::new(1).unwrap();
            let byte_field = StructuralFieldId::new(2).unwrap();
            let integer = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
            let scalar_type = ScalarType::Integer(integer);
            let value = TerminalScalarValue::Integer {
                scalar_type: integer,
                value: IntegerValue::Unsigned(37),
            };
            let mut program = empty_program();
            Arc::get_mut(&mut program)
                .unwrap()
                .fixture_module_mut()
                .types
                .structural_types
                .push(StructuralTypeDeclaration {
                    declaration_identity: Default::default(),
                    requires: Vec::new(),
                    quotient_carrier: None,
                    id: structural_type,
                    identity: TerminalIdentityIndex(0),
                    owns_linear_claim: false,
                    multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                    no_code_affine_cleanup: true,
                    descriptor_cleanup: true,
                    has_erased_lifetimes: false,
                    nominal_cleanup: None,
                    shape: StructuralTypeShape::Record {
                        fields: [
                            (scalar_field, StructuralFieldType::Scalar(scalar_type)),
                            (
                                byte_field,
                                StructuralFieldType::ByteSequence(
                                    ByteSequenceCarrier::BorrowedView {
                                        access: Some(if invalid == 5 {
                                            StructuralAccess::MutableBorrow
                                        } else {
                                            StructuralAccess::SharedBorrow
                                        }),
                                    },
                                ),
                            ),
                        ]
                        .into_iter()
                        .map(|(id, field_type)| StructuralFieldDeclaration {
                            declaration_identity: Default::default(),
                            inline_carrier: None,
                            id,
                            identity: TerminalIdentityIndex(if id == scalar_field { 1 } else { 2 }),
                            relevance: BindingRelevance::Relevant,
                            field_type,
                            storage: None,
                        })
                        .collect(),
                        storage: StructuralRecordStorage::Packed,
                    },
                    scalar_restriction: None,
                });
            let mut execution = TerminalExecution::start_with_program(
                program,
                &[],
                crate::TerminalStructuralInputs::default(),
                None,
                None,
            )
            .unwrap();
            let declaration = terminal_psi::StructuralOperationResult {
                place: PlaceId::new(1).unwrap(),
                structural_type,
                multiplicity: StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
                additional_input_qualifications: Vec::new(),
                qualification_establishments: Vec::new(),
                claims: Vec::new(),
            };
            let expected = BoundaryMachineResult::Structural(BoundaryStructuralResultDeclaration {
                structural_type,
                multiplicity: declaration.multiplicity,
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
            });
            if invalid == 0 {
                let mut boundary =
                    crate::boundary::effects::boundary_predicates::tests::idle_boundary();
                boundary.result = expected.clone();
                let operation_result = OperationResult::Structural(Box::new(declaration.clone()));
                assert!(
                    execution
                        .preflight_boundary_result(&boundary, &operation_result)
                        .is_err(),
                    "a missing lifetime frontier is unavailable"
                );
                let lifetime = terminal_psi::DeclaredResultLifetime {
                    inputs: Vec::new(),
                    results: vec![vec![terminal_psi::StructuralPathSegment::Field(
                        TerminalIdentityIndex(2),
                    )]],
                };
                boundary.result_lifetimes = Some(vec![lifetime.clone()]);
                execution
                    .preflight_boundary_result(&boundary, &operation_result)
                    .unwrap();
                boundary.result_lifetimes = Some(Vec::new());
                assert!(
                    execution
                        .preflight_boundary_result(&boundary, &operation_result)
                        .is_err(),
                    "every borrowed result needs its declared lifetime"
                );
                boundary.result_lifetimes = Some(vec![terminal_psi::DeclaredResultLifetime {
                    inputs: Vec::new(),
                    results: vec![vec![terminal_psi::StructuralPathSegment::Field(
                        TerminalIdentityIndex(1),
                    )]],
                }]);
                assert!(
                    execution
                        .preflight_boundary_result(&boundary, &operation_result)
                        .is_err(),
                    "a sibling field cannot supply lifetime coverage"
                );
                boundary.result_lifetimes = Some(vec![lifetime]);
                boundary.result_reference_regions.push(
                    terminal_psi::TerminalDynamicReferenceRegion {
                        path: vec![terminal_psi::StructuralPathSegment::Field(
                            TerminalIdentityIndex(2),
                        )],
                        origin: terminal_psi::TerminalDynamicReferenceOrigin::Parameter {
                            argument_index: 0,
                        },
                        source_path: Vec::new(),
                        access: StructuralAccess::SharedBorrow,
                    },
                );
                assert!(
                    execution
                        .preflight_boundary_result(&boundary, &operation_result)
                        .is_err(),
                    "fresh immutable contents cannot replace a spatial input reference"
                );
            }
            let mut original: Arc<[u8]> = Arc::from(&b"selector"[..]);
            let mut fields = vec![
                TerminalBoundaryStorageValue {
                    path: vec![Path::Field(scalar_field)],
                    contents: TerminalStorageContents::Scalar {
                        value: value.clone(),
                        stored_scalar: scalar_type,
                    },
                },
                TerminalBoundaryStorageValue {
                    path: vec![Path::Field(byte_field)],
                    contents: TerminalStorageContents::Bytes(Arc::clone(&original)),
                },
            ];
            match invalid {
                1 => {
                    fields.pop();
                }
                2 => fields.push(fields[1].clone()),
                3 => {
                    fields[0].contents = TerminalStorageContents::Scalar {
                        value: value.clone(),
                        stored_scalar: ScalarType::Boolean,
                    };
                }
                4 => fields[1].path = vec![Path::Field(scalar_field)],
                _ => {}
            }
            let response = if invalid == 6 {
                TerminalEffectResult::Structural(TerminalStructuralValue::minted(
                    7,
                    structural_type,
                    Vec::new(),
                ))
            } else {
                TerminalEffectResult::Aggregate(TerminalAggregateValue {
                    structural_type,
                    result_case: None,
                    fields,
                })
            };
            let accepted = execution.commit_boundary_result(
                &OperationResult::Structural(Box::new(declaration.clone())),
                &expected,
                response,
            );
            assert_eq!(
                accepted.is_ok(),
                invalid == 0,
                "control {invalid}: {accepted:?}"
            );
            if invalid == 0 {
                let root = StructuralRuntimePlace::from(
                    execution.structural_values.get(&declaration.place).unwrap(),
                );
                assert_eq!(
                    execution
                        .structural_scalar_fields
                        .get(&StructuralScalarRuntimeField::member(
                            root.clone(),
                            scalar_field
                        ))
                        .map(|cell| cell.read().unwrap()),
                    Some(value.clone())
                );
                Arc::make_mut(&mut original)[0] = b'X';
                let bytes = execution
                    .structural_byte_sequence_fields
                    .get(&StructuralByteSequenceRuntimeField {
                        parent: root,
                        namespace: StructuralFieldNamespace::Member,
                        field: byte_field,
                    })
                    .unwrap();
                assert_eq!(bytes.immutable().unwrap().bytes(), b"selector");
            } else {
                assert!(!execution.structural_values.contains_key(&declaration.place));
                assert!(execution.structural_scalar_fields.keys().next().is_none());
            }
        }
    }

    #[test]
    fn host_byte_results_require_exact_shared_carrier_and_real_storage() {
        for access in [
            Some(StructuralAccess::SharedBorrow),
            Some(StructuralAccess::MutableBorrow),
            None,
        ] {
            for opaque in [false, true] {
                let structural_type = StructuralTypeId::new(1).unwrap();
                let mut program = empty_program();
                Arc::get_mut(&mut program)
                    .unwrap()
                    .fixture_module_mut()
                    .types
                    .structural_types
                    .push(StructuralTypeDeclaration {
                        declaration_identity: Default::default(),
                        requires: Vec::new(),
                        quotient_carrier: None,
                        id: structural_type,
                        identity: terminal_psi::TerminalIdentityIndex(0),
                        owns_linear_claim: false,
                        multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                        no_code_affine_cleanup: true,
                        descriptor_cleanup: true,
                        has_erased_lifetimes: false,
                        nominal_cleanup: None,
                        shape: StructuralTypeShape::ByteSequence(
                            ByteSequenceCarrier::BorrowedView { access },
                        ),
                        scalar_restriction: None,
                    });
                let mut execution = TerminalExecution::start_with_program(
                    program,
                    &[],
                    crate::TerminalStructuralInputs::default(),
                    None,
                    None,
                )
                .unwrap();
                let declaration = terminal_psi::StructuralOperationResult {
                    place: PlaceId::new(1).unwrap(),
                    structural_type,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    qualifications: Vec::new(),
                    projected_qualifications: Vec::new(),
                    additional_input_qualifications: Vec::new(),
                    qualification_establishments: Vec::new(),
                    claims: Vec::new(),
                };
                let expected =
                    BoundaryMachineResult::Structural(BoundaryStructuralResultDeclaration {
                        structural_type,
                        multiplicity: declaration.multiplicity,
                        qualifications: Vec::new(),
                        projected_qualifications: Vec::new(),
                    });
                let response = if opaque {
                    TerminalEffectResult::Structural(TerminalStructuralValue::minted(
                        7,
                        structural_type,
                        Vec::new(),
                    ))
                } else {
                    TerminalEffectResult::ByteSequence(
                        TerminalByteSequenceValue::copy(b"path", None).unwrap(),
                    )
                };
                let accepted = execution.commit_boundary_result(
                    &OperationResult::Structural(Box::new(declaration.clone())),
                    &expected,
                    response,
                );
                let valid = access == Some(StructuralAccess::SharedBorrow) && !opaque;
                assert_eq!(
                    accepted.is_ok(),
                    valid,
                    "access={access:?}, opaque={opaque}, result={accepted:?}"
                );
                assert_eq!(
                    execution
                        .byte_sequence_values
                        .contains_key(&declaration.place),
                    valid
                );
                assert_eq!(
                    execution.structural_values.contains_key(&declaration.place),
                    valid
                );
                if valid {
                    let bytes = execution
                        .byte_sequence_values
                        .get(&declaration.place)
                        .unwrap()
                        .immutable()
                        .unwrap();
                    assert_eq!(bytes.bytes(), b"path");
                    let repeated = TerminalEffectResult::ByteSequence(
                        TerminalByteSequenceValue::copy(b"other", None).unwrap(),
                    );
                    assert!(
                        execution
                            .commit_boundary_result(
                                &OperationResult::Structural(Box::new(declaration.clone())),
                                &expected,
                                repeated
                            )
                            .is_err()
                    );
                    assert_eq!(
                        execution
                            .byte_sequence_values
                            .get(&declaration.place)
                            .unwrap()
                            .immutable()
                            .unwrap()
                            .bytes(),
                        b"path"
                    );
                }
            }
        }
    }

    #[test]
    fn commit_boundary_result_rejects_out_of_range_scalars_and_is_transactional_under_storage_budget()
     {
        use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ScalarType, ValueId};
        use terminal_psi::ValueDeclaration;

        let u8_type = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let addr_type = IntegerType::address(64).unwrap();
        let mut execution = TerminalExecution::start_with_program(
            empty_program(),
            &[],
            crate::TerminalStructuralInputs::default(),
            None,
            None,
        )
        .unwrap();
        let u8_decl = ValueDeclaration {
            id: ValueId::new(1).unwrap(),
            scalar_type: ScalarType::Integer(u8_type),
            qualifications: Default::default(),
        };
        let u8_expected = BoundaryMachineResult::Scalar(u8_decl.value_type());
        assert!(
            execution
                .commit_boundary_result(
                    &OperationResult::Scalar(u8_decl),
                    &u8_expected,
                    TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
                        scalar_type: u8_type,
                        value: IntegerValue::Unsigned(300),
                    }),
                )
                .is_err()
        );
        assert!(execution.values.get(&u8_decl.id).is_none());

        let addr_decl = ValueDeclaration {
            id: ValueId::new(2).unwrap(),
            scalar_type: ScalarType::Integer(addr_type),
            qualifications: Default::default(),
        };
        let addr_expected = BoundaryMachineResult::Scalar(addr_decl.value_type());
        assert!(
            execution
                .commit_boundary_result(
                    &OperationResult::Scalar(addr_decl),
                    &addr_expected,
                    TerminalEffectResult::Scalar(TerminalScalarValue::HostAddress {
                        scalar_type: addr_type,
                        address: 0,
                    }),
                )
                .is_err()
        );
        assert!(execution.values.get(&addr_decl.id).is_none());

        // Positive control: valid u8 scalar commits cleanly.
        execution
            .commit_boundary_result(
                &OperationResult::Scalar(u8_decl),
                &u8_expected,
                TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
                    scalar_type: u8_type,
                    value: IntegerValue::Unsigned(200),
                }),
            )
            .unwrap();
        assert_eq!(
            execution.values.get(&u8_decl.id),
            Some(&TerminalScalarValue::Integer {
                scalar_type: u8_type,
                value: IntegerValue::Unsigned(200),
            })
        );

        // Transactionality under tight 1-cell storage budget: committing a host
        // opaque structural value requires 2 cells (atom + structural_values),
        // so failing on the second cell must leave both tables empty.
        let measurement = EvaluationMeasurementIdentity::TerminalPsi {
            work_schedule: terminal_work::WorkSchedule::CURRENT.identity(),
            storage_schedule: TerminalStorageScheduleIdentity::CURRENT,
        };
        let sponsor = BuildEvaluationSponsor::new_with_measurement(
            BuildEvaluationSponsorLimits::new(100, 8, 2, 2, 2, 100, 100, 100).unwrap(),
            measurement,
        )
        .unwrap();
        let account = sponsor.begin_invocation(measurement, 100).unwrap();
        let opaque_id = StructuralTypeId::new(1).unwrap();
        let mut program = empty_program();
        Arc::get_mut(&mut program)
            .unwrap()
            .fixture_module_mut()
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                requires: Vec::new(),
                quotient_carrier: None,
                id: opaque_id,
                identity: Default::default(),
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: true,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Opaque,
                scalar_restriction: None,
            });
        let mut bounded = TerminalExecution::start_with_program(
            program,
            &[],
            crate::TerminalStructuralInputs::default(),
            None,
            Some(account),
        )
        .unwrap();
        let baseline_cells = sponsor.live_storage_cells();
        assert_eq!(baseline_cells, 1);
        let place = PlaceId::new(1).unwrap();
        let result_decl = terminal_psi::StructuralOperationResult {
            place,
            structural_type: opaque_id,
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
            additional_input_qualifications: Vec::new(),
            claims: Vec::new(),
            qualification_establishments: Vec::new(),
        };
        let expected_opaque =
            BoundaryMachineResult::Structural(BoundaryStructuralResultDeclaration {
                structural_type: opaque_id,
                multiplicity: StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
            });
        assert!(
            bounded
                .commit_boundary_result(
                    &OperationResult::Structural(Box::new(result_decl)),
                    &expected_opaque,
                    TerminalEffectResult::Structural(TerminalStructuralValue {
                        opaque_identity: 99,
                        structural_type: opaque_id,
                        path: Vec::new(),
                        qualifications: Vec::new(),
                        projected_qualifications: Vec::new(),
                    }),
                )
                .is_err()
        );
        assert!(bounded.structural_host_atoms.is_empty());
        assert!(bounded.structural_values.is_empty());
        assert_eq!(sponsor.live_storage_cells(), baseline_cells);
    }

    #[test]
    fn mixed_sums_and_inline_atomic_fields_require_materialized_host_custody() {
        use semantic_vocabulary::{
            BoundedIntegerType, IntegerSign, IntegerType, IntegerValue, ScalarType,
            StructuralCaseId, StructuralFieldId,
        };
        use terminal_psi::{
            BindingRelevance, StructuralCaseDeclaration, StructuralFieldDeclaration,
            StructuralFieldType, StructuralRecordStorage, TerminalIdentityIndex,
        };

        let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let scalar_u64 = ScalarType::Integer(u64_type);
        let bounded = BoundedIntegerType::new(
            u64_type,
            IntegerValue::Unsigned(0),
            IntegerValue::Unsigned(100),
        )
        .unwrap();
        let make_field = |id, field_type| StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            inline_carrier: None,
            id: StructuralFieldId::new(id).unwrap(),
            identity: TerminalIdentityIndex(id as u32),
            relevance: BindingRelevance::Relevant,
            field_type,
            storage: None,
        };
        let make_decl = |id, shape| StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            requires: Vec::new(),
            quotient_carrier: None,
            id: StructuralTypeId::new(id).unwrap(),
            identity: TerminalIdentityIndex(id as u32),
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: true,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape,
            scalar_restriction: None,
        };

        let mut program = empty_program();
        let types = &mut Arc::get_mut(&mut program)
            .unwrap()
            .fixture_module_mut()
            .types
            .structural_types;
        // 1: Plain scalar record (does NOT require materialized custody).
        types.push(make_decl(
            1,
            StructuralTypeShape::Record {
                fields: vec![make_field(1, StructuralFieldType::Scalar(scalar_u64))],
                storage: StructuralRecordStorage::Packed,
            },
        ));
        // 2: Mixed sum with only plain scalar common/payload fields (MUST require custody).
        types.push(make_decl(
            2,
            StructuralTypeShape::Mixed {
                fields: vec![make_field(2, StructuralFieldType::Scalar(scalar_u64))],
                cases: vec![StructuralCaseDeclaration {
                    declaration_identity: Default::default(),
                    id: StructuralCaseId::new(1).unwrap(),
                    identity: TerminalIdentityIndex(10),
                    fields: vec![make_field(3, StructuralFieldType::Scalar(scalar_u64))],
                }],
            },
        ));
        // 3: Record with inline Atomic field (MUST require custody).
        types.push(make_decl(
            3,
            StructuralTypeShape::Record {
                fields: vec![make_field(4, StructuralFieldType::Atomic(scalar_u64))],
                storage: StructuralRecordStorage::Packed,
            },
        ));
        // 4: Record with inline AtomicBoundedInteger field (MUST require custody).
        types.push(make_decl(
            4,
            StructuralTypeShape::Record {
                fields: vec![make_field(
                    5,
                    StructuralFieldType::AtomicBoundedInteger(Box::new(bounded)),
                )],
                storage: StructuralRecordStorage::Packed,
            },
        ));

        let decls = program.structural_types();
        assert!(!requires_materialized_host_custody(
            &decls,
            StructuralTypeId::new(1).unwrap()
        ));
        assert!(requires_materialized_host_custody(
            &decls,
            StructuralTypeId::new(2).unwrap()
        ));
        assert!(requires_materialized_host_custody(
            &decls,
            StructuralTypeId::new(3).unwrap()
        ));
        assert!(requires_materialized_host_custody(
            &decls,
            StructuralTypeId::new(4).unwrap()
        ));

        // Verify commit_boundary_result accepts opaque Structural for plain record (1)
        // and rejects opaque Structural for Mixed (2), Atomic (3), and AtomicBoundedInteger (4).
        for (raw_id, should_accept) in [(1, true), (2, false), (3, false), (4, false)] {
            let ty = StructuralTypeId::new(raw_id).unwrap();
            let mut execution = TerminalExecution::start_with_program(
                Arc::clone(&program),
                &[],
                crate::TerminalStructuralInputs::default(),
                None,
                None,
            )
            .unwrap();
            let decl = terminal_psi::StructuralOperationResult {
                place: PlaceId::new(1).unwrap(),
                structural_type: ty,
                multiplicity: StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
                additional_input_qualifications: Vec::new(),
                claims: Vec::new(),
                qualification_establishments: Vec::new(),
            };
            let expected = BoundaryMachineResult::Structural(BoundaryStructuralResultDeclaration {
                structural_type: ty,
                multiplicity: StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
            });
            let result = execution.commit_boundary_result(
                &OperationResult::Structural(Box::new(decl)),
                &expected,
                TerminalEffectResult::Structural(TerminalStructuralValue::minted(
                    7,
                    ty,
                    Vec::new(),
                )),
            );
            assert_eq!(result.is_ok(), should_accept, "type {raw_id}: {result:?}");
        }
    }
}
