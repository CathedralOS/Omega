/*
    Boundary storage loan capture, byte-view presentation, reference output
    binding, and original-residence writeback for external host effects.

    We snapshot primitive and active aggregate storage homes before host
    dispatch, verify staged host mutations against original access and type
    restrictions, and commit updates to the original backing.
*/

pub(crate) mod borrowed_completion;
pub(crate) mod byte_views;
pub(crate) mod original_residence;
pub(crate) mod reference_outputs;
pub(crate) mod reference_result;
pub(crate) mod structural_buffer;

use crate::boundary::effects::scalar_loans::{BoundaryScalarLoans, TerminalBoundaryScalarBuffer};
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::TerminalStructuralValue;
use crate::engine::execution::TerminalExecution;
use crate::storage::record::storage::{ConstructorStorage, PreparedConstructorReplacement};
use crate::storage::structural_storage::contents::{self, TerminalBoundaryStorageValue};
use std::sync::Arc;
use terminal_psi::{StructuralArgument, StructuralMultiplicity, StructuralParameterDeclaration};

pub use byte_views::TerminalBoundaryByteViewBuffer;
pub use structural_buffer::{TerminalBoundaryReferenceSelection, TerminalBoundaryStructuralBuffer};

#[derive(Debug)]
pub enum TerminalBoundaryStorageBuffer {
    Scalar(TerminalBoundaryScalarBuffer),
    Structural(TerminalBoundaryStructuralBuffer),
    ByteView(TerminalBoundaryByteViewBuffer),
}

impl TerminalBoundaryStorageBuffer {
    pub fn select_reference(
        &self,
        path: &[semantic_vocabulary::CanonicalStructuralPathSegment],
        access: terminal_psi::StructuralAccess,
    ) -> Result<TerminalBoundaryReferenceSelection, crate::boundary::effects::TerminalEffectRejection>
    {
        let (identity, argument_index, available) = match self {
            Self::ByteView(_) => {
                return Err(crate::boundary::effects::TerminalEffectRejection::new(
                    "byte-view input cannot select an untyped reference output",
                ));
            }
            Self::Scalar(buffer) => (
                buffer.capture_identity(),
                buffer.argument_index(),
                buffer.access(),
            ),
            Self::Structural(buffer) => (
                Arc::clone(&buffer.identity),
                buffer.argument_index,
                buffer.access,
            ),
        };
        if !crate::storage::reference::access_covers(available, access)
            || !matches!(
                access,
                terminal_psi::StructuralAccess::SharedBorrow
                    | terminal_psi::StructuralAccess::MutableBorrow
                    | terminal_psi::StructuralAccess::WriteOnlyBorrow
            )
        {
            return Err(crate::boundary::effects::TerminalEffectRejection::new(
                "reference selection exceeds captured input access",
            ));
        }
        Ok(TerminalBoundaryReferenceSelection {
            identity,
            argument_index,
            path: path.to_vec(),
            access,
        })
    }
}

pub(crate) struct StructuralLoanBinding {
    direct_original: bool,
    _view_lease: Option<build_model::accounting::EvaluationStorageLease>,
    identity: Arc<()>,
    argument_index: usize,
    source: semantic_vocabulary::PlaceId,
    source_path: Vec<terminal_psi::StructuralPathSegment>,
    access: terminal_psi::StructuralAccess,
    referent: TerminalStructuralValue,
    aggregate: Option<crate::storage::reference::AggregateBacking>,
    normal_qualifications:
        Vec<crate::boundary::effects::normal_qualifications::CapturedNormalQualification>,
    original: Vec<TerminalBoundaryStorageValue>,
    leaves: Vec<contents::StorageLeaf>,
    completed_leaves: Option<Vec<contents::StorageLeaf>>,
    scalars: Vec<contents::PinnedScalar>,
    replacement: Option<PreparedConstructorReplacement>,
    reference_replacement: Option<ConstructorStorage>,
    stores: Vec<(
        crate::storage::primitive_storage::PrimitiveStorage,
        semantic_vocabulary::ScalarType,
        crate::boundary::values::TerminalScalarValue,
    )>,
}

struct OwnedPayloadSnapshot {
    _byte_lease: Option<build_model::accounting::EvaluationStorageLease>,
    identity: Arc<()>,
    argument_index: usize,
    structural_type: semantic_vocabulary::StructuralTypeId,
    values: Vec<TerminalBoundaryStorageValue>,
}

#[derive(Default)]
pub(crate) struct BoundaryStorageInputs {
    pub(crate) buffers: Vec<TerminalBoundaryStorageBuffer>,
    scalars: BoundaryScalarLoans,
    structural: Vec<StructuralLoanBinding>,
    owned: Vec<OwnedPayloadSnapshot>,
    reference_inputs: Vec<CapturedReferenceInput>,
    byte_views: Vec<byte_views::BoundaryByteViewBinding>,
}

pub(crate) struct CapturedReferenceInput {
    identity: Arc<()>,
    argument_index: usize,
    source_argument: StructuralArgument,
    referent: TerminalStructuralValue,
    access: terminal_psi::StructuralAccess,
}

/// Present the selected byte-view interval as ordered immutable elements.
fn capture_byte_view_elements(
    execution: &TerminalExecution,
    argument: &StructuralArgument,
    view: &crate::storage::element_views::ElementView,
) -> Result<
    (
        crate::TerminalStorageContents,
        Option<build_model::accounting::EvaluationStorageLease>,
    ),
    TerminalInterpretError,
> {
    use semantic_vocabulary::CanonicalStructuralPathSegment as Path;
    let metadata_bytes = view
        .len()
        .checked_mul(
            std::mem::size_of::<TerminalBoundaryStorageValue>() + std::mem::size_of::<Path>(),
        )
        .ok_or_else(malformed)?;
    let size = u64::try_from(metadata_bytes).map_err(|_| malformed())?;
    let mut lease = execution
        .account
        .as_ref()
        .map(|account| account.reserve_storage(0, size))
        .transpose()
        .map_err(TerminalInterpretError::Storage)?;
    let mut values = Vec::new();
    values.try_reserve_exact(view.len()).map_err(|reason| {
        TerminalInterpretError::StorageAllocationFailed {
            requested_bytes: metadata_bytes,
            reason: reason.to_string(),
        }
    })?;
    let mut selected = argument.clone();
    for index in 0..view.len() {
        let index = u64::try_from(index).map_err(|_| malformed())?;
        let step = terminal_psi::StructuralPathSegment::FixedIndex(index);
        let (collection, suffix) = view.structural_projection(
            &execution.structural_types(),
            std::slice::from_ref(&step),
            false,
        )?;
        let home = crate::engine::custody::project_structural_value(
            &execution.structural_types(),
            &collection,
            &suffix,
        )?;
        selected.path.push(step);
        let bytes = execution
            .byte_descriptor_binding(&selected, &home)?
            .snapshot(execution)?;
        selected.path.pop();
        if let Some(lease) = &mut lease {
            lease
                .grow(
                    0,
                    u64::try_from(bytes.bytes().len()).map_err(|_| malformed())?,
                )
                .map_err(TerminalInterpretError::Storage)?;
        }
        values.push(TerminalBoundaryStorageValue {
            path: vec![Path::FixedIndex(index)],
            contents: crate::TerminalStorageContents::Bytes(Arc::from(bytes.bytes())),
        });
    }
    Ok((
        crate::TerminalStorageContents::Elements {
            length: view.len(),
            values: values.into(),
        },
        lease,
    ))
}

/// Preserve immutable view contents while the host owns an aggregate argument.
fn capture_owned_byte_views(
    execution: &TerminalExecution,
    leaves: &[contents::StorageLeaf],
    values: &mut Vec<TerminalBoundaryStorageValue>,
) -> Result<Option<build_model::accounting::EvaluationStorageLease>, TerminalInterpretError> {
    use contents::StorageLeafKind;
    let mut lease = None;
    for leaf in leaves {
        let readable = match &leaf.kind {
            StorageLeafKind::ByteField { declaration, .. } => declaration
                .byte_sequence_carrier()
                .is_some_and(|carrier| carrier.is_shared_readable_view()),
            StorageLeafKind::Opaque { declaration, .. } => execution
                .structural_declaration(*declaration)?
                .shape
                .is_shared_readable_byte_view(),
            _ => false,
        };
        if !readable {
            continue;
        }
        let view = leaf.read_byte_view(execution, &leaf.path, None)?;
        if let Some(account) = &execution.account {
            let size = u64::try_from(view.len()).map_err(|_| malformed())?;
            match &mut lease {
                Some(lease) => {
                    build_model::accounting::EvaluationStorageLease::grow(lease, 0, size)
                }
                None => account
                    .reserve_storage(0, size)
                    .map(|reserved| lease = Some(reserved)),
            }
            .map_err(TerminalInterpretError::Storage)?;
        }
        let mut bytes = Vec::new();
        bytes.try_reserve_exact(view.len()).map_err(|error| {
            TerminalInterpretError::StorageAllocationFailed {
                requested_bytes: view.len(),
                reason: error.to_string(),
            }
        })?;
        bytes.resize(view.len(), 0);
        view.copy_to(&mut bytes)?;
        values.push(TerminalBoundaryStorageValue {
            path: leaf.path.clone(),
            contents: crate::TerminalStorageContents::Bytes(bytes.into()),
        });
    }
    values.sort_by(|left, right| left.path.cmp(&right.path));
    Ok(lease)
}

impl BoundaryStorageInputs {
    pub(crate) fn is_empty(&self) -> bool {
        self.buffers.is_empty()
            && self.scalars.is_empty()
            && self.structural.is_empty()
            && self.owned.is_empty()
            && self.reference_inputs.is_empty()
            && self.byte_views.is_empty()
    }

    pub(crate) fn capture_scalar(
        &mut self,
        execution: &TerminalExecution,
        parameter: &StructuralParameterDeclaration,
        argument: &StructuralArgument,
        argument_index: usize,
        identity_cursor: &mut Option<u64>,
    ) -> Result<TerminalStructuralValue, TerminalInterpretError> {
        let referent = self.scalars.capture(
            execution,
            parameter,
            argument,
            argument_index,
            identity_cursor,
        )?;
        let buffer = self.scalars.buffers.pop().ok_or(malformed())?;
        self.buffers
            .push(TerminalBoundaryStorageBuffer::Scalar(buffer));
        Ok(referent)
    }

    pub(crate) fn capture_fields(
        &mut self,
        execution: &TerminalExecution,
        parameter: &StructuralParameterDeclaration,
        argument: &StructuralArgument,
        referent: &TerminalStructuralValue,
        array_loan: Option<&crate::storage::element_views::ElementView>,
        aggregate: Option<&crate::storage::reference::AggregateBacking>,
        argument_index: usize,
        normal_guarantees: &[terminal_psi::StructuralDomainRequirement],
    ) -> Result<(), TerminalInterpretError> {
        if parameter.access == terminal_psi::StructuralAccess::Owned {
            if argument.access != parameter.access
                || parameter.structural_type != referent.structural_type
            {
                return Err(malformed());
            }
            let leaves = contents::describe(execution, referent, parameter.access, None)?.leaves;
            let (mut values, _) = contents::capture(
                execution,
                argument.place,
                referent,
                array_loan,
                aggregate,
                parameter.access,
                &leaves,
                &[],
                None,
            )?;
            let byte_lease = capture_owned_byte_views(execution, &leaves, &mut values)?;
            let identity = Arc::new(());
            self.buffers.push(TerminalBoundaryStorageBuffer::Structural(
                TerminalBoundaryStructuralBuffer {
                    original_storage: None,
                    identity: Arc::clone(&identity),
                    argument_index,
                    access: parameter.access,
                    structural_type: referent.structural_type,
                    values: values.clone(),
                    references: Vec::new(),
                },
            ));
            self.owned.push(OwnedPayloadSnapshot {
                _byte_lease: byte_lease,
                identity,
                argument_index,
                structural_type: referent.structural_type,
                values,
            });
            return Ok(());
        }
        if parameter.access != argument.access
            || parameter.structural_type != referent.structural_type
            || parameter.multiplicity != StructuralMultiplicity::Unrestricted
        {
            return Err(malformed());
        }
        let promised = normal_guarantees
            .iter()
            .filter(|guarantee| guarantee.argument_index as usize == argument_index)
            .map(|guarantee| terminal_psi::StructuralPathQualification {
                path: guarantee.path.clone(),
                domain: guarantee.domain,
            })
            .collect::<Vec<_>>();
        let normal_qualifications = execution.capture_normal_qualifications(referent, &promised)?;
        if parameter.access == terminal_psi::StructuralAccess::MutableBorrow {
            if !execution.normal_qualifications_cover(
                referent,
                &parameter.qualifications,
                &parameter.projected_qualifications,
                &normal_qualifications,
            )? || !execution.normal_qualifications_cover(
                referent,
                &referent.qualifications,
                &referent.projected_qualifications,
                &normal_qualifications,
            )? {
                return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                    "mutable host storage lacks exact normal qualification preservation",
                ));
            }
            execution.validate_storage_loan_restoration(
                &crate::boundary::values::StructuralRuntimePlace::from(referent),
                &normal_qualifications,
            )?;
        }
        let leaves = contents::describe(execution, referent, parameter.access, None)?.leaves;
        let (mut original, scalars) = contents::capture(
            execution,
            argument.place,
            referent,
            array_loan,
            aggregate,
            parameter.access,
            &leaves,
            &normal_qualifications,
            None,
        )?;
        let mut view_lease = None;
        if parameter.access == terminal_psi::StructuralAccess::SharedBorrow
            && let terminal_psi::StructuralTypeShape::ElementView { element, .. } = &execution
                .structural_declaration(referent.structural_type)?
                .shape
            && execution
                .structural_declaration(*element)?
                .shape
                .is_borrowed_byte_carrier()
        {
            let view = match array_loan {
                Some(view) => view,
                None => execution.element_view_argument(argument, referent)?,
            };
            let (contents, lease) = capture_byte_view_elements(execution, argument, view)?;
            view_lease = lease;
            original.push(TerminalBoundaryStorageValue {
                path: Vec::new(),
                contents,
            });
        }
        let identity = Arc::new(());
        self.buffers.push(TerminalBoundaryStorageBuffer::Structural(
            TerminalBoundaryStructuralBuffer {
                original_storage: None,
                identity: Arc::clone(&identity),
                argument_index,
                access: parameter.access,
                structural_type: referent.structural_type,
                values: original.clone(),
                references: Vec::new(),
            },
        ));
        self.structural.push(StructuralLoanBinding {
            direct_original: false,
            _view_lease: view_lease,
            identity,
            argument_index,
            source: argument.place,
            source_path: argument.path.clone(),
            access: parameter.access,
            referent: referent.clone(),
            aggregate: aggregate.cloned(),
            normal_qualifications,
            original,
            leaves,
            completed_leaves: None,
            scalars,
            replacement: None,
            reference_replacement: None,
            stores: Vec::new(),
        });
        Ok(())
    }

    pub(crate) fn capture_reference_inputs(
        &mut self,
        declaration: &terminal_psi::BoundaryMachineDeclaration,
        arguments: &[StructuralArgument],
        values: &[TerminalStructuralValue],
    ) -> Result<(), TerminalInterpretError> {
        if declaration.reference_outputs.is_empty()
            && declaration.result_reference_regions.is_empty()
        {
            return Ok(());
        }
        if !self.reference_inputs.is_empty()
            || arguments.len() != declaration.structural_parameters.len()
            || values.len() != arguments.len()
        {
            return Err(malformed());
        }
        for buffer in &self.buffers {
            let (identity, argument_index, access) = match buffer {
                TerminalBoundaryStorageBuffer::ByteView(_) => {
                    return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                        "byte-view reference outputs require an exact descriptor lifetime contract",
                    ));
                }
                TerminalBoundaryStorageBuffer::Scalar(buffer) => (
                    buffer.capture_identity(),
                    buffer.argument_index(),
                    buffer.access(),
                ),
                TerminalBoundaryStorageBuffer::Structural(buffer) => (
                    Arc::clone(&buffer.identity),
                    buffer.argument_index,
                    buffer.access,
                ),
            };
            let parameter = declaration
                .structural_parameters
                .get(argument_index)
                .ok_or(malformed())?;
            let argument = arguments.get(argument_index).ok_or(malformed())?;
            let referent = values.get(argument_index).ok_or(malformed())?;
            if parameter.access != access
                || argument.access != access
                || parameter.structural_type != referent.structural_type
                || self
                    .reference_inputs
                    .iter()
                    .any(|capture| capture.argument_index == argument_index)
            {
                return Err(malformed());
            }
            self.reference_inputs.push(CapturedReferenceInput {
                identity,
                argument_index,
                source_argument: argument.clone(),
                referent: referent.clone(),
                access,
            });
        }
        Ok(())
    }

    pub(crate) fn validate_writeback(
        &mut self,
        execution: &TerminalExecution,
        declaration: &terminal_psi::BoundaryMachineDeclaration,
        identity_cursor: &mut Option<u64>,
    ) -> Result<(), TerminalInterpretError> {
        self.validate_byte_views(execution)?;
        let scalar_buffers: Vec<_> = self
            .buffers
            .iter()
            .filter_map(|buffer| match buffer {
                TerminalBoundaryStorageBuffer::Scalar(buffer) => Some(buffer),
                _ => None,
            })
            .collect();
        self.scalars
            .validate_writeback(execution, &scalar_buffers)?;
        let structural_buffers: Vec<_> = self
            .buffers
            .iter()
            .filter_map(|buffer| match buffer {
                TerminalBoundaryStorageBuffer::Structural(buffer)
                    if buffer.access != terminal_psi::StructuralAccess::Owned =>
                {
                    Some(buffer)
                }
                _ => None,
            })
            .collect();
        let owned_buffers: Vec<_> = self
            .buffers
            .iter()
            .filter_map(|buffer| match buffer {
                TerminalBoundaryStorageBuffer::Structural(buffer)
                    if buffer.access == terminal_psi::StructuralAccess::Owned =>
                {
                    Some(buffer)
                }
                _ => None,
            })
            .collect();
        if owned_buffers.len() != self.owned.len() {
            return Err(malformed());
        }
        for (buffer, original) in owned_buffers.into_iter().zip(&self.owned) {
            if !Arc::ptr_eq(&buffer.identity, &original.identity)
                || buffer.argument_index != original.argument_index
                || buffer.structural_type != original.structural_type
                || buffer.values != original.values
                || !buffer.references.is_empty()
            {
                return Err(malformed());
            }
        }
        if structural_buffers.len() != self.structural.len() {
            return Err(malformed());
        }
        for (buffer, binding) in structural_buffers.into_iter().zip(&mut self.structural) {
            borrowed_completion::stage(execution, buffer, binding)?;
        }
        reference_outputs::stage(
            execution,
            declaration,
            &self.buffers,
            &mut self.structural,
            &self.reference_inputs,
            identity_cursor,
        )?;
        Ok(())
    }

    pub(crate) fn commit(
        mut self,
        execution: &mut TerminalExecution,
    ) -> Result<(), TerminalInterpretError> {
        self.commit_byte_views(execution)?;
        let mut scalars = Vec::new();
        for buffer in self.buffers {
            match buffer {
                TerminalBoundaryStorageBuffer::Scalar(buffer) => scalars.push(buffer),
                TerminalBoundaryStorageBuffer::Structural(_)
                | TerminalBoundaryStorageBuffer::ByteView(_) => {}
            }
        }
        self.scalars.commit(execution, scalars)?;
        for binding in self.structural {
            borrowed_completion::commit(execution, binding)?;
        }
        Ok(())
    }
}
