// Stages borrowed primitive-scalar arguments into `TerminalBoundaryScalarBuffer`s,
// enforces source field restrictions and owner qualifications, and commits writes.

use std::iter::once;
use std::sync::Arc;

use semantic_vocabulary::{CanonicalStructuralPathSegment, PlaceId, ScalarType};
use terminal_psi::{
    StructuralAccess, StructuralArgument, StructuralFieldType, StructuralMultiplicity,
    StructuralParameterDeclaration, StructuralTypeShape, reading_borrow_pair_pattern,
};

use super::original_storage::TerminalOriginalStorageLoan;
use crate::boundary::effects::TerminalEffectRejection;
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::{
    StructuralFieldNamespace, StructuralRuntimePlace, TerminalScalarValue, TerminalStructuralValue,
};
use crate::engine::execution::TerminalExecution;
use crate::engine::scalar_operations::terminal_scalar_belongs_to_type;
use crate::storage::primitive_storage::{
    PrimitiveStorage, PrimitiveStorageEncoding, PrimitiveStorageEndpoint,
};

#[derive(Debug)]
pub struct TerminalBoundaryScalarBuffer {
    pub(crate) original_storage: Option<TerminalOriginalStorageLoan>, // Set when original-residence mode exports the live cell directly.
    identity: Arc<()>, // Pointer-compared token pairing this buffer with its `ScalarLoanBinding`.
    argument_index: usize,
    field_path: Vec<CanonicalStructuralPathSegment>,
    access: StructuralAccess,
    value: TerminalScalarValue,
    restriction: Option<StructuralFieldType>, // Original field bounds/refinements that replacements must still satisfy.
    stored_scalar: Option<ScalarType>, // Narrower backing storage carrier when different from `value.scalar_type()`.
    encoding: Option<PrimitiveStorageEncoding>,
}

impl TerminalBoundaryScalarBuffer {
    pub(crate) fn capture_identity(&self) -> Arc<()> {
        Arc::clone(&self.identity)
    }

    pub fn original_storage(&self) -> Option<&TerminalOriginalStorageLoan> {
        self.original_storage.as_ref()
    }
    pub fn argument_index(&self) -> usize {
        self.argument_index
    }

    pub fn field_path(&self) -> &[CanonicalStructuralPathSegment] {
        &self.field_path
    }

    pub fn access(&self) -> StructuralAccess {
        self.access
    }

    pub fn value(&self) -> TerminalScalarValue {
        self.value.clone()
    }

    pub fn storage_scalar_type(&self) -> ScalarType {
        self.stored_scalar.unwrap_or(self.value.scalar_type())
    }

    pub fn replace(&mut self, value: TerminalScalarValue) -> Result<(), TerminalEffectRejection> {
        if !matches!(self.access, StructuralAccess::MutableBorrow)
            || value.scalar_type() != self.value.scalar_type()
            || !terminal_scalar_belongs_to_type(&value)
            || self.stored_scalar.is_some_and(|stored| {
                !crate::storage::primitive_storage::scalar_fits_storage(stored, &value)
            })
            || self
                .restriction
                .as_ref()
                .is_some_and(|field| !satisfies_source_restriction(&value, field, self.encoding))
        {
            return Err(TerminalEffectRejection::new(
                "boundary scalar replacement violates access, carrier or original field restriction",
            ));
        }
        self.value = value;
        Ok(())
    }
}

pub(crate) struct ScalarLoanBinding {
    identity: Arc<()>,
    pub(crate) argument_index: usize,
    field_path: Vec<CanonicalStructuralPathSegment>,
    pub(crate) access: StructuralAccess,
    pub(crate) source: PlaceId,
    pub(crate) storage: PrimitiveStorage,
    pub(crate) resident_storage: Option<PrimitiveStorage>, // Original-residence endpoint used when `direct_original` is true.
    pub(crate) direct_original: bool, // True when the host mutates the live resident backing directly instead of writing back from `buffer.value`.
    scalar_type: ScalarType,
    shared_view: bool,
    original: TerminalScalarValue,
    restriction: Option<StructuralFieldType>,
}

pub(crate) fn satisfies_source_restriction(
    value: &TerminalScalarValue,
    field: &StructuralFieldType,
    encoding: Option<PrimitiveStorageEncoding>,
) -> bool {
    match encoding {
        None => value.satisfies_field(field),
        Some(encoding) => field
            .scalar_type()
            .ok_or(malformed())
            .and_then(|scalar| encoding.source_value(value.clone(), scalar))
            .is_ok_and(|source| source.satisfies_field(field)),
    }
}

#[derive(Default)]
pub(crate) struct BoundaryScalarLoans {
    pub(crate) buffers: Vec<TerminalBoundaryScalarBuffer>,
    pub(crate) bindings: Vec<ScalarLoanBinding>,
}

impl BoundaryScalarLoans {
    pub(crate) fn is_empty(&self) -> bool {
        self.buffers.is_empty() && self.bindings.is_empty()
    }

    pub(crate) fn capture(
        &mut self,
        execution: &TerminalExecution,
        parameter: &StructuralParameterDeclaration,
        argument: &StructuralArgument,
        argument_index: usize,
        identity_cursor: &mut Option<u64>,
    ) -> Result<TerminalStructuralValue, TerminalInterpretError> {
        let StructuralTypeShape::PrimitiveScalar(expected) = execution
            .structural_declaration(parameter.structural_type)?
            .shape
        else {
            return Err(malformed());
        };
        if parameter.access != argument.access
            || !matches!(parameter.access, reading_borrow_pair_pattern!())
            || parameter.multiplicity != StructuralMultiplicity::Unrestricted
            || (parameter.access == StructuralAccess::MutableBorrow
                && (!parameter.qualifications.is_empty()
                    || !parameter.projected_qualifications.is_empty()))
        {
            return Err(malformed());
        }
        let loan = execution.capture_primitive_loan(parameter, argument, identity_cursor)?;
        let value = loan.referent;
        let storage = loan.storage;
        let scalar_type = loan.scalar_type;
        let shared_view = loan.shared_view;
        if scalar_type != expected {
            return Err(malformed());
        }
        self.capture_storage(
            execution,
            argument.place,
            storage,
            scalar_type,
            shared_view,
            parameter.access,
            argument_index,
            Vec::new(),
        )?;
        Ok(value)
    }

    fn capture_storage(
        &mut self,
        execution: &TerminalExecution,
        source: PlaceId,
        storage: PrimitiveStorage,
        scalar_type: ScalarType,
        shared_view: bool,
        access: StructuralAccess,
        argument_index: usize,
        field_path: Vec<CanonicalStructuralPathSegment>,
    ) -> Result<(), TerminalInterpretError> {
        if access == StructuralAccess::MutableBorrow {
            execution.validate_scalar_loan_qualifications(&storage)?;
        }
        let original = execution.read_primitive_storage(
            source,
            storage.clone(),
            scalar_type,
            scalar_type,
            shared_view,
        )?;
        let restriction = execution.captured_scalar_restriction(&storage, access, None)?;
        if let (Some(field), Some(encoding)) = (&restriction, storage.encoding) {
            let source_type = field.scalar_type().ok_or(malformed())?;
            let source_value = encoding.source_value(original.clone(), source_type)?;
            if source_value != execution.endpoint_scalar(source, &storage.endpoint)? {
                return Err(malformed());
            }
        }
        if restriction
            .as_ref()
            .is_some_and(|field| !satisfies_source_restriction(&original, field, storage.encoding))
        {
            return Err(malformed());
        }
        let identity = Arc::new(());
        self.buffers.push(TerminalBoundaryScalarBuffer {
            original_storage: None,
            identity: Arc::clone(&identity),
            argument_index,
            field_path: field_path.clone(),
            access,
            value: original.clone(),
            restriction: restriction.clone(),
            stored_scalar: storage.storage_scalar(),
            encoding: storage.encoding,
        });
        self.bindings.push(ScalarLoanBinding {
            direct_original: false,
            resident_storage: None,
            identity,
            argument_index,
            field_path,
            access,
            source,
            storage,
            scalar_type,
            shared_view,
            original,
            restriction,
        });
        Ok(())
    }

    pub(crate) fn validate_writeback(
        &self,
        execution: &TerminalExecution,
        buffers: &[&TerminalBoundaryScalarBuffer],
    ) -> Result<(), TerminalInterpretError> {
        if buffers.len() != self.bindings.len() {
            return Err(malformed());
        }
        for (buffer, binding) in buffers.iter().zip(&self.bindings) {
            if !Arc::ptr_eq(&buffer.identity, &binding.identity)
                || buffer.argument_index != binding.argument_index
                || buffer.field_path != binding.field_path
                || buffer.access != binding.access
                || buffer.value.scalar_type() != binding.scalar_type
                || !terminal_scalar_belongs_to_type(&buffer.value)
                || buffer.stored_scalar != binding.storage.storage_scalar()
                || buffer.encoding != binding.storage.encoding
                || binding.storage.storage_scalar().is_some_and(|stored| {
                    !crate::storage::primitive_storage::scalar_fits_storage(stored, &buffer.value)
                })
                || (binding.access == StructuralAccess::SharedBorrow
                    && buffer.value != binding.original)
                || binding.restriction.as_ref().is_some_and(|field| {
                    !satisfies_source_restriction(&buffer.value, field, binding.storage.encoding)
                })
            {
                return Err(malformed());
            }
            let current = execution.read_primitive_storage(
                binding.source,
                binding
                    .resident_storage
                    .clone()
                    .unwrap_or_else(|| binding.storage.clone()),
                binding.scalar_type,
                binding.scalar_type,
                binding.shared_view,
            )?;
            // For direct-original loans, the host wrote straight into the live
            // resident cell so it must match `buffer.value`; otherwise guest
            // storage must still hold the pre-call `original` value.
            let expected = if binding.direct_original {
                buffer.value.clone()
            } else {
                binding.original.clone()
            };
            if (binding.direct_original && buffer.original_storage.is_none()) || current != expected
            {
                return Err(malformed());
            }
        }
        Ok(())
    }

    pub(crate) fn commit(
        self,
        execution: &mut TerminalExecution,
        buffers: impl IntoIterator<Item = TerminalBoundaryScalarBuffer>,
    ) -> Result<(), TerminalInterpretError> {
        for (buffer, binding) in buffers.into_iter().zip(self.bindings) {
            if binding.access != StructuralAccess::SharedBorrow {
                if binding.direct_original {
                    execution.record_original_scalar_write(
                        binding
                            .resident_storage
                            .as_ref()
                            .unwrap_or(&binding.storage),
                    )?;
                } else {
                    execution.store_primitive_storage(
                        binding.source,
                        binding.storage,
                        binding.scalar_type,
                        buffer.value,
                    )?;
                }
            }
        }
        Ok(())
    }
}

impl TerminalExecution<'_> {
    pub(crate) fn validate_scalar_loan_qualifications(
        &self,
        storage: &PrimitiveStorage,
    ) -> Result<(), TerminalInterpretError> {
        let Some(target) = scalar_qualification_owner(storage) else {
            return Ok(());
        };
        self.validate_storage_loan_qualifications(target)
    }

    pub(crate) fn validate_scalar_loan_restoration(
        &self,
        storage: &PrimitiveStorage,
        owner: &StructuralRuntimePlace,
        normal: &[crate::boundary::effects::normal_qualifications::CapturedNormalQualification],
    ) -> Result<(), TerminalInterpretError> {
        let Some(target) = scalar_qualification_owner(storage) else {
            return Ok(());
        };
        self.validate_storage_loan_restoration_at(target, owner, normal)
    }

    pub(crate) fn validate_storage_loan_qualifications(
        &self,
        target: &StructuralRuntimePlace,
    ) -> Result<(), TerminalInterpretError> {
        self.validate_storage_loan_restoration(target, &[])
    }

    pub(crate) fn validate_storage_loan_restoration(
        &self,
        target: &StructuralRuntimePlace,
        normal: &[crate::boundary::effects::normal_qualifications::CapturedNormalQualification],
    ) -> Result<(), TerminalInterpretError> {
        self.validate_storage_loan_restoration_at(target, target, normal)
    }

    fn validate_storage_loan_restoration_at(
        &self,
        target: &StructuralRuntimePlace,
        owner: &StructuralRuntimePlace,
        normal: &[crate::boundary::effects::normal_qualifications::CapturedNormalQualification],
    ) -> Result<(), TerminalInterpretError> {
        if target.opaque_identity != owner.opaque_identity || !target.path.starts_with(&owner.path)
        {
            return Err(malformed());
        }
        let owns_target = |value: &TerminalStructuralValue| {
            value.opaque_identity == target.opaque_identity && target.path.starts_with(&value.path)
        };
        let covered =
            |value: &TerminalStructuralValue,
             qualifications: &[semantic_vocabulary::StructuralDomainId],
             projected: &[terminal_psi::StructuralPathQualification]| {
                self.normal_qualifications_cover(value, qualifications, projected, normal)
            };
        let unsupported = || {
            TerminalInterpretError::UnsupportedSemanticVariant(
                "mutable host storage has an uncovered original qualification or owner",
            )
        };
        for (machine_id, values) in once((self.current_machine, &self.structural_values)).chain(
            self.call_stack
                .values()
                .map(|frame| (frame.current_machine, &frame.structural_values)),
        ) {
            let (machine, body) = self.program.verified_machine_with_body(machine_id)?;
            for (place, value) in values.iter().filter(|(_, value)| owns_target(value)) {
                if !covered(
                    value,
                    &value.qualifications,
                    &value.projected_qualifications,
                )? {
                    return Err(unsupported());
                }
                for parameter in machine
                    .structural_parameters
                    .iter()
                    .filter(|parameter| parameter.place == *place)
                {
                    if !covered(
                        value,
                        &parameter.qualifications,
                        &parameter.projected_qualifications,
                    )? {
                        return Err(unsupported());
                    }
                }
                let mut block_param_error = None;
                body.for_each_block_structural_parameter(|parameter| {
                    if block_param_error.is_none() && parameter.place == *place {
                        match covered(
                            value,
                            &parameter.qualifications,
                            &parameter.projected_qualifications,
                        ) {
                            Ok(true) => {}
                            Ok(false) => block_param_error = Some(unsupported()),
                            Err(error) => block_param_error = Some(error),
                        }
                    }
                });
                if let Some(error) = block_param_error {
                    return Err(error);
                }
                let mut result_error = None;
                body.for_each_structural_result(|result| {
                    if result.place == *place {
                        match covered(
                            value,
                            &result.qualifications,
                            &result.projected_qualifications,
                        ) {
                            Ok(true) => std::ops::ControlFlow::Continue(()),
                            Ok(false) => {
                                result_error = Some(unsupported());
                                std::ops::ControlFlow::Break(())
                            }
                            Err(error) => {
                                result_error = Some(error);
                                std::ops::ControlFlow::Break(())
                            }
                        }
                    } else {
                        std::ops::ControlFlow::Continue(())
                    }
                });
                if let Some(error) = result_error {
                    return Err(error);
                }
            }
        }
        for reference in self
            .reference_referents
            .values()
            .filter(|reference| owns_target(&reference.view))
        {
            if !covered(
                &reference.view,
                &reference.view.qualifications,
                &reference.view.projected_qualifications,
            )? {
                return Err(unsupported());
            }
        }
        Ok(())
    }

    pub(crate) fn captured_scalar_restriction(
        &self,
        storage: &PrimitiveStorage,
        access: StructuralAccess,
        source_owner: Option<&TerminalStructuralValue>,
    ) -> Result<Option<StructuralFieldType>, TerminalInterpretError> {
        if let PrimitiveStorageEndpoint::Projection { fragments, .. } = &storage.endpoint {
            for fragment in fragments {
                if let Some(restriction) =
                    self.captured_scalar_restriction(&fragment.storage, access, source_owner)?
                {
                    let unrestricted = matches!(
                        restriction,
                        StructuralFieldType::Scalar(scalar)
                            if !matches!(scalar, semantic_vocabulary::ScalarType::BooleanBits(_))
                    ) || matches!(
                        restriction,
                        StructuralFieldType::IeeeFloat(_)
                    );
                    if access != StructuralAccess::SharedBorrow && !unrestricted {
                        return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                            "projected host scalar replacement requires its original field restrictions",
                        ));
                    }
                }
            }
            return Ok(None);
        }
        let PrimitiveStorageEndpoint::ScalarField(cell) = &storage.endpoint else {
            return Ok(None);
        };
        // Read-only selection can carry its authenticated retained backing
        // root, which is no longer a flat local. A different or malformed
        // supplied owner is an error, never a reason to try another owner.
        let parent_type = match source_owner {
            Some(owner) => self.actual_storage_type(owner, &cell.parent)?,
            None => self.actual_storage_type_from_owner(&cell.parent)?,
        };
        let declaration = self.structural_declaration(parent_type)?;
        let fields = if cell.namespace == StructuralFieldNamespace::CasePayload {
            let case = self.require_case(&cell.parent)?;
            if case.structural_type != declaration.id {
                return Err(malformed());
            }
            let cases = declaration.shape.sum_cases().ok_or(malformed())?;
            &terminal_psi::find_structural_case(cases, case.case)
                .ok_or(malformed())?
                .fields
        } else {
            match &declaration.shape {
                terminal_psi::record_or_mixed_shape_pattern!(fields) => fields,
                terminal_psi::StructuralTypeShape::Opaque
                | terminal_psi::StructuralTypeShape::BorrowingOpaque { .. }
                | terminal_psi::StructuralTypeShape::Reference { .. }
                | terminal_psi::StructuralTypeShape::PrimitiveScalar(_)
                | terminal_psi::StructuralTypeShape::ByteSequence(_)
                | terminal_psi::StructuralTypeShape::ElementView { .. }
                | terminal_psi::StructuralTypeShape::FixedArray { .. }
                | terminal_psi::StructuralTypeShape::Sum { .. }
                | terminal_psi::StructuralTypeShape::AtomicCell(_)
                | terminal_psi::StructuralTypeShape::TypeParameter => return Err(malformed()),
            }
        };
        let mut matching = fields.iter().filter(|field| field.id == cell.field);
        let (Some(field), None) = (matching.next(), matching.next()) else {
            return Err(malformed());
        };
        if field.relevance.is_erased()
            || field.field_type.scalar_type().is_none()
            || (matches!(
                field.field_type,
                StructuralFieldType::Atomic(_) | StructuralFieldType::AtomicBoundedInteger(_)
            ) && access != StructuralAccess::MutableBorrow)
        {
            return Err(malformed());
        }
        Ok(Some(field.field_type.clone()))
    }
}

pub(crate) fn captured_scalar_restoration_owner(
    storage: &PrimitiveStorage,
    presentation: StructuralRuntimePlace,
) -> Result<StructuralRuntimePlace, TerminalInterpretError> {
    let owner = scalar_qualification_owner(storage);
    if owner.is_none()
        && matches!(
            storage.endpoint,
            PrimitiveStorageEndpoint::Projection { .. }
        )
    {
        return Err(TerminalInterpretError::UnsupportedSemanticVariant(
            "mutable host scalar projection has no single original restoration owner",
        ));
    }
    Ok(match owner {
        Some(owner)
            if owner.opaque_identity != presentation.opaque_identity
                || !owner.path.starts_with(&presentation.path) =>
        {
            owner.clone()
        }
        _ => presentation,
    })
}

pub(crate) fn scalar_qualification_owner(
    storage: &PrimitiveStorage,
) -> Option<&StructuralRuntimePlace> {
    match &storage.endpoint {
        PrimitiveStorageEndpoint::Scalar(place) => Some(place),
        PrimitiveStorageEndpoint::ScalarField(field) => Some(&field.parent),
        PrimitiveStorageEndpoint::ArrayElement { array, .. } => Some(&array.referent),
        PrimitiveStorageEndpoint::Projection { fragments, .. } => {
            let owner = scalar_qualification_owner(&fragments.first()?.storage)?;
            fragments
                .iter()
                .all(|fragment| scalar_qualification_owner(&fragment.storage) == Some(owner))
                .then_some(owner)
        }
        PrimitiveStorageEndpoint::OwnedArrayElement { .. }
        | PrimitiveStorageEndpoint::RepresentationByte(_)
        | PrimitiveStorageEndpoint::CaseTagByte { .. }
        | PrimitiveStorageEndpoint::ViewByte { .. } => None,
    }
}
