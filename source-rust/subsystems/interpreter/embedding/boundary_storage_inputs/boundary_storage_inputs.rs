// Boundary storage loan capture, byte-view presentation, reference-output
// binding, and original-residence writeback for external host effects.
//
// Each host call that requests storage loans runs a four-step lifecycle through
// `BoundaryStorageInputs`:
// 1. Capture: snapshot primitive scalars (`capture_scalar`), active structural
//    aggregates (`capture_fields`), original byte views (`byte_views`), and
//    borrowed reference-input anchors (`capture_reference_inputs`) into
//    host-facing `TerminalBoundaryStorageBuffer` handles paired by `Arc<()>`
//    identity tokens.
// 2. Original residence (optional): when the handler requests direct backing,
//    `original_residence` exports the enclosing allocations via
//    `prepare_original_storage`, validates returned `TerminalScalarBacking`
//    residents, charges storage accounting before installing them, and flips
//    matching scalar/structural bindings into `direct_original` mode.
// 3. Validate writeback: after the host returns, `validate_writeback` checks
//    byte views, scalar loans, unchanged owned snapshots, borrowed structural
//    completions (`borrowed_completion::stage`), and declared reference outputs
//    (`reference_outputs::stage`) before mutating guest state. Captured
//    reference results are checked on demand by `reference_result`.
// 4. Commit: `commit` publishes validated writes into execution storage.

// Scope boundary: this module owns storage-cell and reference-loan staging for
// host boundary calls. Byte-buffer loans and effect-handler dispatch live in
// `boundary_effects`, and entry-time input installation lives in `boundary_inputs`.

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
    direct_original: bool, // True once `original_residence` has exported live resident cells directly to the host.
    _view_lease: Option<build_model::accounting::EvaluationStorageLease>, // Held for the call's lifetime to keep shared byte-view element metadata charged.
    identity: Arc<()>, // Pointer-compared token matching the corresponding `TerminalBoundaryStructuralBuffer`.
    argument_index: usize,
    source: semantic_vocabulary::PlaceId,
    source_path: Vec<terminal_psi::StructuralPathSegment>,
    access: terminal_psi::StructuralAccess,
    referent: TerminalStructuralValue,
    aggregate: Option<crate::storage::reference::AggregateBacking>,
    normal_qualifications:
        Vec<crate::boundary::effects::normal_qualifications::CapturedNormalQualification>,
    original: Arc<[TerminalBoundaryStorageValue]>,
    leaves: Vec<contents::StorageLeaf>,
    completed_leaves: Option<Vec<contents::StorageLeaf>>, // Populated by `borrowed_completion::stage` and read by `reference_outputs` / `reference_result`.
    scalars: Vec<contents::PinnedScalar>,
    replacement: Option<PreparedConstructorReplacement>, // Whole-subtree replacement staged when a sum discriminator changed.
    reference_replacement: Option<ConstructorStorage>, // Staged reference-output writes published after scalar/subtree commit.
    stores: Vec<(
        crate::storage::primitive_storage::PrimitiveStorage,
        semantic_vocabulary::ScalarType,
        crate::boundary::values::TerminalScalarValue,
    )>, // In-place scalar writes used when no sum discriminator changed.
    is_mutable_element_view: bool, // True when this binding captures a mutable `ElementView` whose elements live in `element_bindings`.
    element_bindings: Vec<StructuralLoanBinding>, // Per-element mutable loan bindings when `is_mutable_element_view` is true.
}

struct OwnedPayloadSnapshot {
    _byte_lease: Option<build_model::accounting::EvaluationStorageLease>, // Keeps immutable byte-view snapshots charged until the call ends.
    identity: Arc<()>,
    argument_index: usize,
    structural_type: semantic_vocabulary::StructuralTypeId,
    values: Arc<[TerminalBoundaryStorageValue]>, // Must remain unchanged on return because owned storage is passed by value.
}

#[derive(Default)]
pub(crate) struct BoundaryStorageInputs {
    pub(crate) buffers: Vec<TerminalBoundaryStorageBuffer>, // Host-visible buffers; order within each variant matches `scalars`, `structural`, `owned`, and `byte_views`.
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
            reason: reason.to_string().into(),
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
    let mut pushed = false;
    for leaf in leaves {
        let readable = match &leaf.kind {
            StorageLeafKind::ByteField { declaration, .. } => declaration
                .byte_sequence_carrier()
                .is_some_and(|carrier| carrier.is_shared_readable_view()),
            StorageLeafKind::Opaque { declaration, .. } => execution
                .structural_declaration(*declaration)?
                .shape
                .is_shared_readable_byte_view(),
            StorageLeafKind::Scalar { .. }
            | StorageLeafKind::Case { .. }
            | StorageLeafKind::ByteArray { .. }
            | StorageLeafKind::EmptyScalarArray { .. } => false,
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
                reason: error.to_string().into(),
            }
        })?;
        bytes.resize(view.len(), 0);
        view.copy_to(&mut bytes)?;
        values.push(TerminalBoundaryStorageValue {
            path: leaf.path.clone(),
            contents: crate::TerminalStorageContents::Bytes(bytes.into()),
        });
        pushed = true;
    }
    if pushed && !values.is_sorted_by(|left, right| left.path <= right.path) {
        values.sort_unstable_by(|left, right| left.path.cmp(&right.path));
    }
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
        boundary: &terminal_psi::BoundaryMachineDeclaration,
        argument: &StructuralArgument,
        referent: &TerminalStructuralValue,
        array_loan: Option<&crate::storage::element_views::ElementView>,
        aggregate: Option<&crate::storage::reference::AggregateBacking>,
        argument_index: usize,
    ) -> Result<(), TerminalInterpretError> {
        let parameter = boundary
            .structural_parameters
            .get(argument_index)
            .ok_or(malformed())?;
        if parameter.access == terminal_psi::StructuralAccess::Owned {
            if argument.access != parameter.access
                || parameter.structural_type != referent.structural_type
            {
                return Err(malformed());
            }
            let (values, byte_lease) = if array_loan.is_none() && aggregate.is_none() {
                contents::capture_owned_direct(
                    execution,
                    argument.place,
                    referent,
                    parameter.access,
                )?
            } else {
                let leaves =
                    contents::describe_for_owned_capture(execution, referent, parameter.access)?
                        .leaves;
                let mut values = contents::capture_values(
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
                (values, byte_lease)
            };
            let values: Arc<[TerminalBoundaryStorageValue]> = Arc::from(values);
            let identity = Arc::new(());
            self.buffers.push(TerminalBoundaryStorageBuffer::Structural(
                TerminalBoundaryStructuralBuffer {
                    original_storage: None,
                    identity: Arc::clone(&identity),
                    argument_index,
                    access: parameter.access,
                    structural_type: referent.structural_type,
                    values: Arc::clone(&values),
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
        let normal_qualifications = execution.capture_normal_qualifications(
            referent,
            parameter,
            boundary,
            argument_index,
        )?;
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
        if parameter.access == terminal_psi::StructuralAccess::MutableBorrow
            && let terminal_psi::StructuralTypeShape::ElementView { element, .. } = execution
                .structural_declaration(referent.structural_type)?
                .shape
            && !execution
                .structural_declaration(element)?
                .shape
                .is_borrowed_byte_carrier()
        {
            let view = match array_loan {
                Some(view) => view,
                None => execution.element_view_argument(argument, referent)?,
            };
            let element_count = view.len();
            let mut element_bindings = Vec::with_capacity(element_count);
            let mut combined_values = Vec::new();
            for element_index in 0..element_count {
                let index_u64 = u64::try_from(element_index).map_err(|_| malformed())?;
                let (collection, suffix) = view.structural_projection(
                    &execution.structural_types(),
                    &[terminal_psi::StructuralPathSegment::FixedIndex(index_u64)],
                    true,
                )?;
                let element_referent = crate::engine::custody::project_structural_value(
                    &execution.structural_types(),
                    &collection,
                    &suffix,
                )?;
                if element_referent.structural_type != element {
                    return Err(malformed());
                }
                let element_leaves = contents::describe(
                    execution,
                    &element_referent,
                    terminal_psi::StructuralAccess::MutableBorrow,
                    None,
                )?
                .leaves;
                let (element_original, element_scalars) = contents::capture(
                    execution,
                    argument.place,
                    &element_referent,
                    None,
                    None,
                    terminal_psi::StructuralAccess::MutableBorrow,
                    &element_leaves,
                    &[],
                    None,
                )?;
                for value in &element_original {
                    let mut prefixed_path = Vec::with_capacity(value.path.len() + 1);
                    prefixed_path.push(
                        semantic_vocabulary::CanonicalStructuralPathSegment::FixedIndex(index_u64),
                    );
                    prefixed_path.extend_from_slice(&value.path);
                    combined_values.push(TerminalBoundaryStorageValue {
                        path: prefixed_path,
                        contents: value.contents.clone(),
                    });
                }
                let element_original_arc: Arc<[TerminalBoundaryStorageValue]> =
                    Arc::from(element_original);
                element_bindings.push(StructuralLoanBinding {
                    direct_original: false,
                    _view_lease: None,
                    identity: Arc::new(()),
                    argument_index,
                    source: argument.place,
                    source_path: suffix,
                    access: terminal_psi::StructuralAccess::MutableBorrow,
                    referent: element_referent,
                    aggregate: None,
                    normal_qualifications: Vec::new(),
                    original: element_original_arc,
                    leaves: element_leaves,
                    completed_leaves: None,
                    scalars: element_scalars,
                    replacement: None,
                    reference_replacement: None,
                    stores: Vec::new(),
                    is_mutable_element_view: false,
                    element_bindings: Vec::new(),
                });
            }
            let original: Arc<[TerminalBoundaryStorageValue]> =
                Arc::from(vec![TerminalBoundaryStorageValue {
                    path: Vec::new(),
                    contents: crate::TerminalStorageContents::Elements {
                        length: element_count,
                        values: Arc::from(combined_values),
                    },
                }]);
            let identity = Arc::new(());
            self.buffers.push(TerminalBoundaryStorageBuffer::Structural(
                TerminalBoundaryStructuralBuffer {
                    original_storage: None,
                    identity: Arc::clone(&identity),
                    argument_index,
                    access: parameter.access,
                    structural_type: referent.structural_type,
                    values: Arc::clone(&original),
                    references: Vec::new(),
                },
            ));
            self.structural.push(StructuralLoanBinding {
                direct_original: false,
                _view_lease: None,
                identity,
                argument_index,
                source: argument.place,
                source_path: argument.path.to_vec(),
                access: parameter.access,
                referent: referent.clone(),
                aggregate: aggregate.cloned(),
                normal_qualifications,
                original,
                leaves: Vec::new(),
                completed_leaves: None,
                scalars: Vec::new(),
                replacement: None,
                reference_replacement: None,
                stores: Vec::new(),
                is_mutable_element_view: true,
                element_bindings,
            });
            return Ok(());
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
        let original: Arc<[TerminalBoundaryStorageValue]> = Arc::from(original);
        let identity = Arc::new(());
        self.buffers.push(TerminalBoundaryStorageBuffer::Structural(
            TerminalBoundaryStructuralBuffer {
                original_storage: None,
                identity: Arc::clone(&identity),
                argument_index,
                access: parameter.access,
                structural_type: referent.structural_type,
                values: Arc::clone(&original),
                references: Vec::new(),
            },
        ));
        self.structural.push(StructuralLoanBinding {
            direct_original: false,
            _view_lease: view_lease,
            identity,
            argument_index,
            source: argument.place,
            source_path: argument.path.to_vec(),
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
            is_mutable_element_view: false,
            element_bindings: Vec::new(),
        });
        Ok(())
    }

    pub(crate) fn capture_reference_inputs(
        &mut self,
        declaration: &terminal_psi::BoundaryMachineDeclaration,
        arguments: &[StructuralArgument],
        values: &[TerminalStructuralValue],
        captures_result: bool,
    ) -> Result<(), TerminalInterpretError> {
        if declaration.reference_outputs.is_empty() && !captures_result {
            return Ok(());
        }
        if !self.reference_inputs.is_empty()
            || arguments.len() != declaration.structural_parameters.len()
            || values.len() != arguments.len()
        {
            return Err(malformed());
        }
        self.reference_inputs.reserve(self.buffers.len());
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
        if self.is_empty() {
            return Ok(());
        }
        self.validate_byte_views(execution)?;
        let scalar_buffers: Vec<_> = self
            .buffers
            .iter()
            .filter_map(|buffer| match buffer {
                TerminalBoundaryStorageBuffer::Scalar(buffer) => Some(buffer),
                TerminalBoundaryStorageBuffer::Structural(_)
                | TerminalBoundaryStorageBuffer::ByteView(_) => None,
            })
            .collect();
        self.scalars
            .validate_writeback(execution, &scalar_buffers)?;
        let mut owned_buffers = self.buffers.iter().filter_map(|buffer| match buffer {
            TerminalBoundaryStorageBuffer::Structural(buffer)
                if buffer.access == terminal_psi::StructuralAccess::Owned =>
            {
                Some(buffer)
            }
            TerminalBoundaryStorageBuffer::Scalar(_)
            | TerminalBoundaryStorageBuffer::Structural(_)
            | TerminalBoundaryStorageBuffer::ByteView(_) => None,
        });
        for original in &self.owned {
            let buffer = owned_buffers.next().ok_or(malformed())?;
            if !Arc::ptr_eq(&buffer.identity, &original.identity)
                || buffer.argument_index != original.argument_index
                || buffer.structural_type != original.structural_type
                || !(Arc::ptr_eq(&buffer.values, &original.values)
                    || *buffer.values == *original.values)
                || !buffer.references.is_empty()
            {
                return Err(malformed());
            }
        }
        if owned_buffers.next().is_some() {
            return Err(malformed());
        }
        let mut structural_buffers = self.buffers.iter().filter_map(|buffer| match buffer {
            TerminalBoundaryStorageBuffer::Structural(buffer)
                if buffer.access != terminal_psi::StructuralAccess::Owned =>
            {
                Some(buffer)
            }
            TerminalBoundaryStorageBuffer::Scalar(_)
            | TerminalBoundaryStorageBuffer::Structural(_)
            | TerminalBoundaryStorageBuffer::ByteView(_) => None,
        });
        for binding in &mut self.structural {
            let buffer = structural_buffers.next().ok_or(malformed())?;
            borrowed_completion::stage(execution, buffer, binding)?;
        }
        if structural_buffers.next().is_some() {
            return Err(malformed());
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
        if self.is_empty() {
            return Ok(());
        }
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
