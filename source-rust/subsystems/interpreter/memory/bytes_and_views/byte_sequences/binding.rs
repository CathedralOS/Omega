// Models `ByteSequenceBinding` variants and resolves, validates, reborrows, and mutates live byte descriptors across frames, fields, and arrays.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::structural_inputs::byte_arrays::storage::ArrayStorage;
use crate::boundary::values::StructuralByteSequenceRuntimeField;
use crate::boundary::values::TerminalStructuralValue;
use crate::engine::execution::TerminalExecution;
use crate::engine::execution::frame_field_mut;
use crate::storage::byte_sequences::ByteSequenceView;
use semantic_vocabulary::{EdgeId, StructuralTypeId};
use terminal_psi::{
    ByteSequenceCarrier, StructuralAccess, StructuralArgument, StructuralMultiplicity,
    StructuralParameterDeclaration, StructuralPathSegment, StructuralTypeShape,
    live_field_by_identity,
};
use terminal_semantics::{borrowed_storage_parameter, borrowed_storage_reference_ceiling};
fn lookup_structural_domain(
    domains: &[terminal_psi::StructuralDomainDeclaration],
    identity: semantic_vocabulary::StructuralDomainId,
) -> Option<&terminal_psi::StructuralDomainDeclaration> {
    let first = domains.first()?;
    if identity < first.id {
        return None;
    }
    if identity == first.id {
        return Some(first);
    }
    let last_index = domains.len() - 1;
    if last_index == 0 {
        return None;
    }
    let last = &domains[last_index];
    if identity > last.id {
        return None;
    }
    if identity == last.id {
        return Some(last);
    }
    if last_index <= 1 {
        return None;
    }
    if let Ok(dense_index) = usize::try_from(identity.get() - 1)
        && let Some(candidate) = domains.get(dense_index)
        && candidate.id == identity
    {
        return Some(candidate);
    }
    domains[1..last_index]
        .binary_search_by_key(&identity, |domain| domain.id)
        .ok()
        .map(|offset| &domains[offset + 1])
}

fn contains_sorted_domain(
    qualifications: &[semantic_vocabulary::StructuralDomainId],
    identity: semantic_vocabulary::StructuralDomainId,
) -> bool {
    let Some(&first) = qualifications.first() else {
        return false;
    };
    if identity < first {
        return false;
    }
    if identity == first {
        return true;
    }
    let last_index = qualifications.len() - 1;
    if last_index == 0 {
        return false;
    }
    let last = qualifications[last_index];
    if identity > last {
        return false;
    }
    if identity == last {
        return true;
    }
    if last_index <= 1 {
        return false;
    }
    if let Ok(offset) = usize::try_from(identity.get() - first.get())
        && qualifications.get(offset) == Some(&identity)
    {
        return true;
    }
    qualifications[1..last_index]
        .binary_search(&identity)
        .is_ok()
}

#[derive(Clone)]
pub(crate) enum ByteSequenceBinding {
    Immutable(ByteSequenceView), // Shared/owned immutable byte slice or snapshot.
    Representation(std::sync::Arc<crate::storage::element_views::ElementView>), // Byte view backed by a representation element view.
    MutableArray {
        array: ArrayStorage,               // Backing byte-array storage coordinate.
        array_type: StructuralTypeId,      // Declared fixed-array type of `array`.
        offset: u64, // Start byte offset within `array`; `offset + length` must fit within array extent.
        length: u64, // Window byte length.
        referent: TerminalStructuralValue, // Referent home at `array` (optionally with trailing `FixedRange`).
        descriptor_home: Option<TerminalStructuralValue>, // Reborrowed descriptor home if distinct from `referent`.
    },
    MutableField {
        field: StructuralByteSequenceRuntimeField, // Live inline byte-sequence field key.
        capacity: u64,                             // Declared `BoundedOwned` capacity of `field`.
        parent_type: StructuralTypeId,             // Enclosing record/sum type containing `field`.
        referent: TerminalStructuralValue, // Referent path ending at the field's identity segment.
        descriptor_home: Option<TerminalStructuralValue>, // Reborrowed descriptor home if distinct from `referent`.
    },
    MutableOwner {
        home: ByteOwnerHome, // Frame local or structural storage place owning the bounded byte buffer.
        capacity: u64,       // Declared `BoundedOwned` capacity.
        referent: TerminalStructuralValue, // Referent home of the bounded byte owner.
        descriptor_home: Option<TerminalStructuralValue>, // Reborrowed descriptor home if distinct from `referent`.
    },
}

enum ByteDescriptorSource {
    Stored(ByteSequenceBinding),
    Field(ByteSequenceBinding, StructuralByteSequenceRuntimeField),
    CapturedReferent(ByteSequenceBinding),
}

#[derive(Clone, PartialEq, Eq)]
pub(crate) enum ByteOwnerHome {
    Frame {
        depth: usize, // Call-stack frame depth owning `place`; checked against `machine` before access.
        machine: semantic_vocabulary::MachineId, // Expected machine at `depth` to guard against stale frame reuse.
        place: semantic_vocabulary::PlaceId, // Place key in that frame's `byte_sequence_values`.
    },
    Storage(crate::boundary::values::StructuralRuntimePlace), // Inline byte storage entry in `structural_byte_storage`.
}

impl ByteSequenceBinding {
    pub(crate) fn access(&self) -> StructuralAccess {
        match self {
            Self::Immutable(_) => StructuralAccess::SharedBorrow,
            Self::Representation(view) => view.access(),
            Self::MutableArray { .. } | Self::MutableField { .. } | Self::MutableOwner { .. } => {
                StructuralAccess::MutableBorrow
            }
        }
    }

    pub(crate) fn descriptor_home(&self) -> Option<&TerminalStructuralValue> {
        match self {
            Self::Immutable(_) => None,
            Self::Representation(view) => view.descriptor_home(),
            Self::MutableArray {
                descriptor_home,
                referent,
                ..
            }
            | Self::MutableField {
                descriptor_home,
                referent,
                ..
            }
            | Self::MutableOwner {
                descriptor_home,
                referent,
                ..
            } => Some(descriptor_home.as_ref().unwrap_or(referent)),
        }
    }
    pub(crate) fn immutable_mut(
        &mut self,
    ) -> Result<&mut ByteSequenceView, TerminalInterpretError> {
        match self {
            Self::Immutable(view) => Ok(view),
            Self::Representation(_)
            | Self::MutableArray { .. }
            | Self::MutableField { .. }
            | Self::MutableOwner { .. } => Err(malformed()),
        }
    }

    pub(crate) fn with_descriptor_home(mut self, home: TerminalStructuralValue) -> Self {
        match &mut self {
            Self::Immutable(view) => view.descriptor_home = Some(home),
            Self::Representation(view) => {
                *view = std::sync::Arc::new(view.as_ref().clone().with_descriptor_home(home))
            }
            Self::MutableArray {
                descriptor_home, ..
            }
            | Self::MutableField {
                descriptor_home, ..
            }
            | Self::MutableOwner {
                descriptor_home, ..
            } => *descriptor_home = Some(home),
        }
        self
    }

    pub(crate) fn relocated_descriptor(
        &self,
        source: &crate::boundary::values::StructuralRuntimePlace,
        destination: &crate::boundary::values::StructuralRuntimePlace,
    ) -> Result<Self, TerminalInterpretError> {
        let home = match self {
            Self::Immutable(bytes) => bytes.descriptor_home(),
            binding @ Self::Representation(_)
            | binding @ Self::MutableArray { .. }
            | binding @ Self::MutableField { .. }
            | binding @ Self::MutableOwner { .. } => binding.descriptor_home(),
        }
        .ok_or(malformed())?;
        if crate::boundary::values::StructuralRuntimePlace::from(home) != *source {
            return Err(malformed());
        }
        let mut relocated = home.clone();
        relocated.opaque_identity = destination.opaque_identity;
        relocated.path = destination.path.clone();
        Ok(self.clone().with_descriptor_home(relocated))
    }
    pub(crate) fn immutable(&self) -> Result<&ByteSequenceView, TerminalInterpretError> {
        match self {
            Self::Immutable(view) => Ok(view),
            Self::Representation(_)
            | Self::MutableField { .. }
            | Self::MutableArray { .. }
            | Self::MutableOwner { .. } => Err(malformed()),
        }
    }

    pub(crate) fn snapshot(
        &self,
        execution: &TerminalExecution,
    ) -> Result<ByteSequenceView, TerminalInterpretError> {
        if let Self::Immutable(bytes) = self {
            return Ok(bytes.clone());
        }
        let read = self.read_view(execution)?;
        Ok(ByteSequenceView::new(
            read.snapshot(execution.account.as_ref())?,
        ))
    }

    pub(crate) fn read_view<'storage>(
        &'storage self,
        execution: &'storage TerminalExecution<'_>,
    ) -> Result<super::read::TerminalByteRead<'storage>, TerminalInterpretError> {
        match self {
            Self::Immutable(bytes) => Ok(super::read::TerminalByteRead::contiguous(bytes.bytes())),
            Self::Representation(view) => Ok(super::read::TerminalByteRead::representation(
                execution, view,
            )),
            Self::MutableArray { .. } | Self::MutableField { .. } | Self::MutableOwner { .. } => {
                Err(malformed())
            }
        }
    }

    pub(crate) fn matches_shared_home(&self, value: &TerminalStructuralValue) -> bool {
        match self {
            Self::Immutable(view) => view.matches_descriptor_home(value),
            Self::Representation(view) => view.matches_descriptor_home(value),
            Self::MutableArray { .. } | Self::MutableField { .. } | Self::MutableOwner { .. } => {
                false
            }
        }
    }

    pub(crate) fn owner_loan_referent(&self) -> Option<&TerminalStructuralValue> {
        match self {
            Self::MutableField { referent, .. } | Self::MutableOwner { referent, .. } => {
                Some(referent)
            }
            Self::Immutable(_) | Self::Representation(_) | Self::MutableArray { .. } => None,
        }
    }

    /// The input descriptor may have a fresh identity. Derive the
    /// writable window from its recorded original array, then attach
    /// the new descriptor to that exact window.
    pub(crate) fn exclusive_view_descriptor(
        &self,
        execution: &TerminalExecution<'_>,
        destination: &TerminalStructuralValue,
    ) -> Result<Self, TerminalInterpretError> {
        let Self::Immutable(bytes) = self else {
            return Err(malformed());
        };
        let window =
            bytes
                .original_array()
                .ok_or(TerminalInterpretError::UnsupportedSemanticVariant(
                    "upgrade_mutability requires the byte view's writable original storage",
                ))?;
        let mut referent = TerminalStructuralValue::minted(
            window.array.referent.opaque_identity,
            destination.structural_type,
            Vec::new(),
        );
        let start = u64::try_from(window.offset).map_err(|_| malformed())?;
        let end = start
            .checked_add(u64::try_from(window.length).map_err(|_| malformed())?)
            .ok_or(malformed())?;
        referent.path.clone_from(&window.array.referent.path);
        referent
            .path
            .push(StructuralPathSegment::FixedRange { start, end });
        let exclusive = self
            .exclusive_reborrow(execution, &referent)?
            .with_descriptor_home(destination.clone());
        exclusive.validate_mutable_referent(execution, destination)?;
        Ok(exclusive)
    }

    pub(crate) fn exclusive_reborrow(
        &self,
        execution: &TerminalExecution<'_>,
        referent: &TerminalStructuralValue,
    ) -> Result<Self, TerminalInterpretError> {
        match self {
            Self::Immutable(bytes) => {
                let Some(window) = bytes.original_array() else {
                    // An owned bounded buffer retains a live home even
                    // when its shared read descriptor holds a snapshot.
                    if execution
                        .structural_declaration(referent.structural_type)?
                        .shape
                        .is_bounded_owned_byte_sequence()
                        && bytes
                            .descriptor_home()
                            .is_some_and(|home| bytes.matches_bound_descriptor_home(home, referent))
                    {
                        return execution.lend_original_byte_owner(referent);
                    }
                    return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                        "upgrade_mutability requires writable backing for the byte window",
                    ));
                };
                let end = window
                    .offset
                    .checked_add(window.length)
                    .ok_or(malformed())?;
                if bytes.len() != window.length
                    || end > execution.stored_byte_array_length(&window.array)?
                {
                    return Err(malformed());
                }
                let exclusive = Self::MutableArray {
                    array: window.array.clone(),
                    array_type: window.array_type,
                    offset: u64::try_from(window.offset).map_err(|_| malformed())?,
                    length: u64::try_from(window.length).map_err(|_| malformed())?,
                    referent: referent.clone(),
                    descriptor_home: None,
                };
                exclusive.validate_mutable_referent(execution, referent)?;
                Ok(exclusive)
            }
            Self::Representation(_) => Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "upgrade_mutability requires a writable byte descriptor",
            )),
            Self::MutableArray { .. } | Self::MutableField { .. } | Self::MutableOwner { .. } => {
                self.validate_mutable_referent(execution, referent)?;
                Ok(self.clone())
            }
        }
    }

    pub(crate) fn validate_presented_referent(
        &self,
        execution: &TerminalExecution,
    ) -> Result<(), TerminalInterpretError> {
        self.validate_mutable_referent(execution, self.descriptor_home().ok_or(malformed())?)
    }

    pub(crate) fn validate_mutable_referent(
        &self,
        execution: &TerminalExecution,
        value: &TerminalStructuralValue,
    ) -> Result<(), TerminalInterpretError> {
        let structural_types = execution.structural_types();
        if let Self::Representation(view) = self {
            return if view.access() == StructuralAccess::MutableBorrow
                && view.matches_descriptor_home(value)
                && value.qualifications.is_empty()
                && value.projected_qualifications.is_empty()
            {
                Ok(())
            } else {
                Err(malformed())
            };
        }
        if let Self::MutableArray {
            array,
            array_type,
            offset,
            length,
            referent,
            descriptor_home,
        } = self
        {
            let (backing_path, exact_window) = match referent.path.split_last() {
                Some((StructuralPathSegment::FixedRange { start, end }, backing)) => (
                    backing,
                    *start == *offset && start.checked_add(*length) == Some(*end),
                ),
                _ => (
                    referent.path.as_slice(),
                    *offset == 0
                        && execution.checked_byte_array_extent(array, *array_type) == Some(*length),
                ),
            };
            return if value == descriptor_home.as_ref().unwrap_or(referent)
                && !descriptor_home.as_ref().is_some_and(|home| {
                    !(terminal_semantics::descriptor_reborrow_matches(
                        structural_types,
                        referent.structural_type,
                        StructuralAccess::MutableBorrow,
                        Some(StructuralAccess::MutableBorrow),
                        home.structural_type,
                        StructuralAccess::MutableBorrow,
                    ) && (home.qualifications.is_empty()
                        || home.qualifications == referent.qualifications)
                        && home.projected_qualifications.is_empty())
                })
                && array.referent.opaque_identity == referent.opaque_identity
                && array.referent.path == backing_path
                && exact_window
                && referent.projected_qualifications.is_empty()
                && terminal_semantics::byte_qualification_predicates_in(
                    execution.program.catalogs.types.structural_domains.iter(),
                    referent.structural_type,
                    &referent.qualifications,
                )
                .is_some()
                && execution
                    .checked_byte_array_extent(array, *array_type)
                    .is_some_and(|extent| {
                        offset.checked_add(*length).is_some_and(|end| end <= extent)
                    })
            {
                Ok(())
            } else {
                Err(malformed())
            };
        }
        if let Self::MutableOwner {
            home,
            capacity,
            referent,
            descriptor_home,
        } = self
        {
            let exact_home = match home {
                ByteOwnerHome::Frame { .. } => referent.path.is_empty(),
                ByteOwnerHome::Storage(home) => {
                    *home == crate::boundary::values::StructuralRuntimePlace::from(referent)
                        && execution.actual_storage_type_from_owner(home)?
                            == referent.structural_type
                }
            };
            return if value == descriptor_home.as_ref().unwrap_or(referent)
                && exact_home
                && structural_types
                    .get(&referent.structural_type)
                    .is_some_and(|declaration| {
                        declaration.shape
                            == StructuralTypeShape::ByteSequence(
                                ByteSequenceCarrier::BoundedOwned {
                                    capacity: *capacity,
                                },
                            )
                            || (matches!(home, ByteOwnerHome::Storage(_))
                                && referent.path.is_empty()
                                && matches!(
                                    declaration.shape,
                                    StructuralTypeShape::ByteSequence(
                                        ByteSequenceCarrier::BorrowedView {
                                            access: None | Some(StructuralAccess::MutableBorrow),
                                        }
                                    )
                                ))
                    })
            {
                Ok(())
            } else {
                Err(malformed())
            };
        }
        let Self::MutableField {
            field,
            capacity,
            parent_type,
            referent,
            descriptor_home,
        } = self
        else {
            return Err(malformed());
        };
        let Some((StructuralPathSegment::Field(identity), prefix)) = referent.path.split_last()
        else {
            return Err(malformed());
        };
        if value != descriptor_home.as_ref().unwrap_or(referent)
            || field.parent.opaque_identity != referent.opaque_identity
            || field.parent.path != prefix
            || (!referent.qualifications.is_empty()
                && !structural_types
                    .get(&referent.structural_type)
                    .is_some_and(|declaration| declaration.shape.is_bounded_owned_byte_sequence()))
        {
            return Err(malformed());
        }
        let case = match field.namespace {
            crate::boundary::values::StructuralFieldNamespace::Member => None,
            crate::boundary::values::StructuralFieldNamespace::CasePayload => {
                Some(execution.require_case(&field.parent)?.case)
            }
        };
        let (fields, _) = execution.active_field_declarations(*parent_type, &field.parent, case)?;
        if !fields.iter().any(|declaration| {
            declaration.id == field.field
                && declaration.identity == *identity
                && !declaration.relevance.is_erased()
                && declaration.field_type.byte_sequence_carrier()
                    == Some(ByteSequenceCarrier::BoundedOwned {
                        capacity: *capacity,
                    })
        }) {
            return Err(malformed());
        }
        Ok(())
    }
}

impl TerminalExecution<'_> {
    pub(crate) fn byte_binding_qualifications_hold(
        &self,
        binding: &ByteSequenceBinding,
        structural_type: StructuralTypeId,
        qualifications: &[semantic_vocabulary::StructuralDomainId],
    ) -> Result<bool, TerminalInterpretError> {
        if qualifications.is_empty() {
            return Ok(true);
        }
        let bytes = binding.snapshot(self)?;
        Ok(terminal_semantics::byte_literal_qualifications_hold_in(
            self.program.catalogs.types.structural_domains.iter(),
            structural_type,
            qualifications,
            bytes.bytes(),
        ))
    }

    /// Checked casts and calls carry ordinary domains on the exact
    /// descriptor. Only primitive predicates are runtime byte tests.
    fn byte_descriptor_qualifications_hold(
        &self,
        binding: &ByteSequenceBinding,
        value: &TerminalStructuralValue,
        qualifications: &[semantic_vocabulary::StructuralDomainId],
    ) -> Result<bool, TerminalInterpretError> {
        if qualifications.windows(2).any(|pair| pair[0] >= pair[1]) {
            return Ok(false);
        }
        let domains = &self.program.catalogs.types.structural_domains;
        let mut captured = None;
        for identity in qualifications {
            let domain = lookup_structural_domain(domains, *identity).ok_or_else(|| {
                malformed().in_argument_preparation("byte descriptor names an unknown domain")
            })?;
            if domain.carrier != value.structural_type {
                return Err(malformed()
                    .in_argument_preparation("byte descriptor domain has another carrier"));
            }
            if domain.byte_predicate.is_some() {
                if captured.is_none() {
                    captured = Some(binding.snapshot(self)?);
                }
                let Some(bytes) = &captured else {
                    return Err(malformed());
                };
                if !terminal_semantics::byte_literal_qualifications_hold_in(
                    std::iter::once(domain),
                    value.structural_type,
                    std::slice::from_ref(identity),
                    bytes.bytes(),
                ) {
                    return Ok(false);
                }
            } else if !contains_sorted_domain(&value.qualifications, *identity) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(crate) fn byte_field_read(
        &self,
        field: &StructuralByteSequenceRuntimeField,
    ) -> Result<super::read::TerminalByteRead<'_>, TerminalInterpretError> {
        use super::read::TerminalByteRead;
        let binding = self.structural_byte_sequence_fields.require(field)?;
        if let ByteSequenceBinding::Immutable(bytes) = binding {
            return Ok(TerminalByteRead::contiguous(bytes.bytes()));
        }
        if let ByteSequenceBinding::Representation(_) = binding {
            return binding.read_view(self);
        }
        binding.validate_presented_referent(self)?;
        match binding {
            ByteSequenceBinding::MutableArray {
                array,
                offset,
                length,
                ..
            } => self.stored_byte_array_read_view(
                array,
                usize::try_from(*offset).map_err(|_| malformed())?,
                usize::try_from(offset.checked_add(*length).ok_or(malformed())?)
                    .map_err(|_| malformed())?,
            ),
            ByteSequenceBinding::MutableField { field, .. } => {
                let bytes = self
                    .structural_byte_sequence_fields
                    .require(field)?
                    .immutable()?;
                Ok(TerminalByteRead::contiguous(bytes.bytes()))
            }
            ByteSequenceBinding::MutableOwner { home, .. } => Ok(TerminalByteRead::contiguous(
                self.byte_owner_bytes(home)?.bytes(),
            )),
            ByteSequenceBinding::Immutable(_) | ByteSequenceBinding::Representation(_) => {
                Err(malformed())
            }
        }
    }

    pub(crate) fn byte_field_length(
        &self,
        field: &StructuralByteSequenceRuntimeField,
    ) -> Result<u64, TerminalInterpretError> {
        let binding = self.structural_byte_sequence_fields.require(field)?;
        match binding {
            ByteSequenceBinding::Immutable(bytes) => {
                u64::try_from(bytes.len()).map_err(|_| malformed())
            }
            ByteSequenceBinding::Representation(_)
            | ByteSequenceBinding::MutableArray { .. }
            | ByteSequenceBinding::MutableField { .. }
            | ByteSequenceBinding::MutableOwner { .. } => {
                self.byte_descriptor_length(binding, binding.descriptor_home().ok_or(malformed())?)
            }
        }
    }

    pub(crate) fn byte_field_snapshot(
        &self,
        field: &StructuralByteSequenceRuntimeField,
    ) -> Result<ByteSequenceView, TerminalInterpretError> {
        let binding = self.structural_byte_sequence_fields.require(field)?;
        if let ByteSequenceBinding::Immutable(bytes) = binding {
            return Ok(bytes.clone());
        }
        self.reborrow_byte_sequence_binding(
            binding,
            binding.descriptor_home().ok_or(malformed())?,
            StructuralAccess::SharedBorrow,
        )?
        .snapshot(self)
    }

    pub(crate) fn declared_byte_owner(
        &self,
        argument: &StructuralArgument,
    ) -> Result<Option<TerminalStructuralValue>, TerminalInterpretError> {
        let root = self.structural_value(argument.place)?;
        let types = self.structural_types();
        if crate::engine::custody::inline_structural_field(
            &types,
            root.structural_type,
            &argument.path,
        )
        .is_some_and(|field| field.field_type.byte_sequence_carrier().is_some())
        {
            return Ok(None);
        }
        let selected =
            self.resolve_live_projection(argument.place, &argument.path, argument.access)?;
        Ok(types
            .get(&selected.structural_type)
            .is_some_and(|row| row.shape.is_bounded_owned_byte_sequence())
            .then_some(selected))
    }

    pub(crate) fn byte_descriptor_binding(
        &self,
        argument: &StructuralArgument,
        selected: &TerminalStructuralValue,
    ) -> Result<ByteSequenceBinding, TerminalInterpretError> {
        if let Some(source) = self.byte_descriptor_source(argument, selected, false)? {
            return match source {
                ByteDescriptorSource::Stored(binding) | ByteDescriptorSource::Field(binding, _) => {
                    Ok(binding)
                }
                ByteDescriptorSource::CapturedReferent(binding) => {
                    let access = match argument.access {
                        StructuralAccess::Owned => StructuralAccess::SharedBorrow,
                        access @ StructuralAccess::SharedBorrow
                        | access @ StructuralAccess::MutableBorrow
                        | access @ StructuralAccess::WriteOnlyBorrow => access,
                    };
                    self.reborrow_byte_sequence_binding(&binding, selected, access)
                }
            };
        }
        if let Some(bytes) = self.structural_byte_storage.get(
            &crate::boundary::values::StructuralRuntimePlace::from(selected),
        ) {
            return Ok(ByteSequenceBinding::Immutable(
                bytes
                    .copy_snapshot()?
                    .with_descriptor_home(selected.clone()),
            ));
        }
        let home = crate::boundary::values::StructuralRuntimePlace::from(selected);
        if self.initialized_empty_byte_array(&home)? {
            let storage =
                crate::boundary::structural_inputs::byte_arrays::storage::ArrayStorage::from(home);
            let bytes = self.stored_byte_array_snapshot(&storage, 0, 0)?;
            return Ok(ByteSequenceBinding::Immutable(
                bytes.with_descriptor_home(selected.clone()),
            ));
        }
        if let Some((_, length)) = self
            .array_initialization
            .zero_byte_array(&self.structural_types(), &home)?
        {
            let bytes = ByteSequenceView::new(
                crate::storage::byte_sequences::storage::ByteSequenceStorage::zeroed(
                    length,
                    self.account.as_ref(),
                )?,
            );
            return Ok(ByteSequenceBinding::Immutable(
                bytes.with_descriptor_home(selected.clone()),
            ));
        }
        Err(malformed())
    }

    pub(crate) fn readable_byte_descriptor(
        &self,
        argument: &StructuralArgument,
    ) -> Result<(TerminalStructuralValue, ByteSequenceBinding), TerminalInterpretError> {
        self.validate_descriptor_borrow(argument, StructuralAccess::SharedBorrow)?;
        let selected = self.resolve_live_projection(
            argument.place,
            &argument.path,
            StructuralAccess::SharedBorrow,
        )?;
        let binding = self.byte_descriptor_binding(argument, &selected)?;
        Ok((selected, binding))
    }

    pub(crate) fn retained_byte_descriptor_binding(
        &self,
        argument: &StructuralArgument,
        selected: &TerminalStructuralValue,
    ) -> Result<Option<ByteSequenceBinding>, TerminalInterpretError> {
        Ok(self
            .byte_descriptor_source(argument, selected, false)?
            .map(|source| match source {
                ByteDescriptorSource::Stored(binding)
                | ByteDescriptorSource::Field(binding, _)
                | ByteDescriptorSource::CapturedReferent(binding) => binding,
            }))
    }

    pub(crate) fn released_byte_descriptor_cell(
        &self,
        argument: &StructuralArgument,
        selected: &TerminalStructuralValue,
    ) -> Result<Option<StructuralByteSequenceRuntimeField>, TerminalInterpretError> {
        match self
            .byte_descriptor_source(argument, selected, true)?
            .ok_or(malformed())?
        {
            ByteDescriptorSource::Field(binding, cell) => {
                if binding.access() != StructuralAccess::SharedBorrow
                    && crate::engine::custody::place_is_claimed(&self.live_claims, argument.place)
                {
                    return Err(malformed());
                }
                Ok(Some(cell))
            }
            ByteDescriptorSource::Stored(_) | ByteDescriptorSource::CapturedReferent(_) => Ok(None),
        }
    }

    fn byte_descriptor_source(
        &self,
        argument: &StructuralArgument,
        selected: &TerminalStructuralValue,
        releasing: bool,
    ) -> Result<Option<ByteDescriptorSource>, TerminalInterpretError> {
        if argument.access == StructuralAccess::WriteOnlyBorrow
            || !self
                .structural_types()
                .get(&selected.structural_type)
                .is_some_and(|row| {
                    row.shape.is_borrowed_byte_carrier()
                        || row.shape.is_bounded_owned_byte_sequence()
                })
        {
            return Err(malformed());
        }
        let capture = |binding: &ByteSequenceBinding| match binding {
            ByteSequenceBinding::Immutable(bytes) => {
                ByteSequenceBinding::Immutable(bytes.clone().with_descriptor_home(selected.clone()))
            }
            ByteSequenceBinding::Representation(view) => ByteSequenceBinding::Representation(
                std::sync::Arc::new(view.as_ref().clone().with_descriptor_home(selected.clone())),
            ),
            binding @ ByteSequenceBinding::MutableArray { .. }
            | binding @ ByteSequenceBinding::MutableField { .. }
            | binding @ ByteSequenceBinding::MutableOwner { .. } => binding.clone(),
        };
        let matches = |binding: &ByteSequenceBinding, home: &TerminalStructuralValue| match binding
        {
            ByteSequenceBinding::Immutable(bytes) => {
                bytes.matches_bound_descriptor_home(home, selected)
            }
            ByteSequenceBinding::Representation(view) => {
                view.matches_bound_descriptor_home(home, selected)
            }
            ByteSequenceBinding::MutableArray { .. }
            | ByteSequenceBinding::MutableField { .. }
            | ByteSequenceBinding::MutableOwner { .. } => {
                home.opaque_identity == selected.opaque_identity
                    && home.path == selected.path
                    && home.structural_type == selected.structural_type
                    && binding.validate_mutable_referent(self, selected).is_ok()
            }
        };
        if let Some(binding) = self.activation_storage.claim_descriptors.get(
            &crate::boundary::values::StructuralRuntimePlace::from(selected),
        ) {
            if !self.is_live_activation_descriptor(binding, selected) {
                return Err(malformed());
            }
            return Ok(Some(ByteDescriptorSource::Stored(binding.clone())));
        }
        // A whole-place reborrow can present the caller's backing with
        // the callee's formal type. Its current-frame binding owns that
        // presentation even when the stored home has the same address.
        if argument.path.is_empty()
            && let Some(binding) = self.byte_sequence_values.get(&argument.place)
        {
            return self
                .structural_values
                .get(&argument.place)
                .filter(|home| matches(binding, home))
                .map(|_| capture(binding))
                .map(ByteDescriptorSource::Stored)
                .map(Some)
                .ok_or(malformed());
        }
        if let Some(binding) = self.structural_byte_descriptors.get(
            &crate::boundary::values::StructuralRuntimePlace::from(selected),
        ) {
            let home = match binding {
                ByteSequenceBinding::Immutable(bytes) => bytes.descriptor_home(),
                binding @ ByteSequenceBinding::Representation(_)
                | binding @ ByteSequenceBinding::MutableArray { .. }
                | binding @ ByteSequenceBinding::MutableField { .. }
                | binding @ ByteSequenceBinding::MutableOwner { .. } => binding.descriptor_home(),
            }
            .ok_or(malformed())?;
            return matches(binding, home)
                .then(|| capture(binding))
                .map(ByteDescriptorSource::Stored)
                .map(Some)
                .ok_or(malformed());
        }
        if let Some(binding) = self.captured_byte_owner_binding(selected) {
            if matches!(
                binding,
                ByteSequenceBinding::Immutable(_) | ByteSequenceBinding::Representation(_)
            ) {
                if !binding.matches_shared_home(selected) {
                    return Err(malformed());
                }
            } else {
                binding.validate_mutable_referent(self, selected)?;
            }
            return Ok(Some(ByteDescriptorSource::CapturedReferent(
                binding.clone(),
            )));
        }
        if let Some((StructuralPathSegment::Field(identity), prefix)) = argument.path.split_last() {
            let (parent_path, case) = match prefix.split_last() {
                Some((StructuralPathSegment::Case(case), parent)) => (parent, Some(*case)),
                _ => (prefix, None),
            };
            let parent = self.resolve_live_projection(
                argument.place,
                parent_path,
                StructuralAccess::SharedBorrow,
            )?;
            let (fields, _) = self.active_field_declarations(
                parent.structural_type,
                &crate::boundary::values::StructuralRuntimePlace::from(&parent),
                case,
            )?;
            let field = live_field_by_identity(fields, *identity).ok_or(malformed())?;
            if field.field_type.byte_sequence_carrier().is_some() {
                let (cell, _) = if releasing {
                    self.released_byte_field(argument.place, prefix, field.id)?
                } else {
                    self.readable_byte_field(argument.place, prefix, field.id)?
                };
                let bytes = self.structural_byte_sequence_fields.require(&cell)?;
                return Ok(Some(ByteDescriptorSource::Field(
                    bytes.clone().with_descriptor_home(selected.clone()),
                    cell,
                )));
            }
        }
        let home = crate::boundary::values::StructuralRuntimePlace::from(selected);
        if self.structural_byte_storage.contains_key(&home)
            || self.initialized_empty_byte_array(&home)?
            || self
                .array_initialization
                .zero_byte_array(&self.structural_types(), &home)?
                .is_some()
        {
            return Ok(None);
        }
        self.byte_sequence_values
            .iter()
            .find_map(|(place, binding)| {
                self.structural_values
                    .get(place)
                    .filter(|home| matches(binding, home))
                    .map(|_| capture(binding))
            })
            .or_else(|| {
                self.call_stack.values().find_map(|frame| {
                    frame
                        .byte_sequence_values
                        .iter()
                        .find_map(|(place, binding)| {
                            frame
                                .structural_values
                                .get(place)
                                .filter(|home| matches(binding, home))
                                .map(|_| capture(binding))
                        })
                })
            })
            .map(ByteDescriptorSource::Stored)
            .map(Some)
            .ok_or(malformed())
    }

    pub(crate) fn byte_descriptor_length(
        &self,
        binding: &ByteSequenceBinding,
        selected: &TerminalStructuralValue,
    ) -> Result<u64, TerminalInterpretError> {
        let length = match binding {
            ByteSequenceBinding::Representation(view) => {
                if !view.matches_descriptor_home(selected) {
                    return Err(malformed());
                }
                return u64::try_from(view.len()).map_err(|_| malformed());
            }
            ByteSequenceBinding::Immutable(bytes) => {
                if !bytes.matches_descriptor_home(selected) {
                    return Err(malformed());
                }
                return u64::try_from(bytes.len()).map_err(|_| malformed());
            }
            ByteSequenceBinding::MutableArray {
                array,
                array_type,
                offset,
                length,
                ..
            } => {
                binding.validate_mutable_referent(self, selected)?;
                let extent = self
                    .checked_byte_array_extent(array, *array_type)
                    .ok_or(malformed())?;
                if self.stored_byte_array_length(array)? as u128 != u128::from(extent)
                    || !offset.checked_add(*length).is_some_and(|end| end <= extent)
                {
                    return Err(malformed());
                }
                return Ok(*length);
            }
            ByteSequenceBinding::MutableField { .. } | ByteSequenceBinding::MutableOwner { .. } => {
                binding.validate_mutable_referent(self, selected)?;
                self.exclusive_owner_bytes(binding)?.0.len()
            }
        };
        u64::try_from(length).map_err(|_| malformed())
    }

    pub(crate) fn shared_byte_descriptor_binding(
        &self,
        argument: &StructuralArgument,
        value: &TerminalStructuralValue,
    ) -> Result<ByteSequenceBinding, TerminalInterpretError> {
        if !matches!(
            argument.access,
            StructuralAccess::Owned | StructuralAccess::SharedBorrow
        ) || !self
            .structural_types()
            .get(&value.structural_type)
            .is_some_and(|row| row.shape.is_shared_readable_byte_view())
        {
            return Err(malformed());
        }
        self.validate_descriptor_borrow(argument, StructuralAccess::SharedBorrow)?;
        let selected = self.resolve_live_projection(
            argument.place,
            &argument.path,
            StructuralAccess::SharedBorrow,
        )?;
        if selected != *value {
            return Err(malformed());
        }
        let binding = self.byte_descriptor_binding(argument, &selected)?;
        if !binding.matches_shared_home(&selected) {
            return Err(malformed());
        }
        self.reborrow_byte_sequence_binding(&binding, &selected, StructuralAccess::SharedBorrow)
    }

    pub(crate) fn prepare_owned_byte_descriptor_argument(
        &self,
        parameter: &StructuralParameterDeclaration,
        argument: &StructuralArgument,
        resolved: &TerminalStructuralValue,
        arrival: Option<EdgeId>,
    ) -> Result<Option<(TerminalStructuralValue, ByteSequenceBinding)>, TerminalInterpretError>
    {
        let Some(StructuralTypeShape::ByteSequence(carrier)) = self
            .structural_types()
            .get(&parameter.structural_type)
            .map(|declaration| &declaration.shape)
        else {
            return Ok(None);
        };
        if parameter.access != StructuralAccess::Owned || !carrier.is_borrowed() {
            return Ok(None);
        }
        let Some((access, capacity)) = (match *carrier {
            ByteSequenceCarrier::BorrowedView { access } => Some((access, None)),
            ByteSequenceCarrier::BoundedView { access, capacity } => Some((access, Some(capacity))),
            ByteSequenceCarrier::BoundedOwned { .. } => None,
        }) else {
            return Ok(None);
        };
        let selected =
            self.resolve_live_projection(argument.place, &argument.path, argument.access)?;
        let mut presented = self.present_owned_descriptor(
            selected.clone(),
            parameter.structural_type,
            parameter.multiplicity,
        )?;
        if let Some(edge) = arrival {
            presented = self.present_arrival_memberships(edge, parameter, argument, presented)?;
        }
        if presented != *resolved {
            return Err(malformed());
        }
        let owned_source = self.owned_source_for(
            argument.place,
            selected.structural_type,
            parameter.multiplicity,
        );
        let binding = self.byte_descriptor_binding(argument, &selected)?;
        let activation_claim = parameter.multiplicity == StructuralMultiplicity::Linear
            && self.is_live_activation_descriptor(&binding, &selected);
        if activation_claim {
            let claims =
                crate::engine::custody::projected_ownership_claims(&self.live_claims, argument)?;
            if claims.len() != 1 || !claims[0].1.path.is_empty() {
                return Err(malformed());
            }
        }
        if argument.access != StructuralAccess::Owned
            || (!argument.path.is_empty() && !activation_claim)
            || parameter.structural_type != resolved.structural_type
            || !parameter.projected_qualifications.is_empty()
            || !resolved.projected_qualifications.is_empty()
        {
            return Err(malformed());
        }
        let permission_matches = match &binding {
            ByteSequenceBinding::Representation(view)
                if view.access() == StructuralAccess::MutableBorrow =>
            {
                (parameter.multiplicity == StructuralMultiplicity::Affine || activation_claim)
                    && matches!(access, None | Some(StructuralAccess::MutableBorrow))
                    && (owned_source || activation_claim)
                    && parameter.qualifications.is_empty()
                    && resolved.qualifications.is_empty()
            }
            ByteSequenceBinding::Representation(_) | ByteSequenceBinding::Immutable(_) => {
                self.validate_descriptor_borrow(argument, StructuralAccess::SharedBorrow)?;
                parameter.multiplicity == StructuralMultiplicity::Unrestricted
                    && matches!(access, None | Some(StructuralAccess::SharedBorrow))
                    && self.byte_descriptor_qualifications_hold(
                        &binding,
                        &presented,
                        &parameter.qualifications,
                    )?
            }
            ByteSequenceBinding::MutableArray { .. }
            | ByteSequenceBinding::MutableField { .. }
            | ByteSequenceBinding::MutableOwner { .. } => {
                (parameter.multiplicity == StructuralMultiplicity::Affine || activation_claim)
                    && matches!(access, None | Some(StructuralAccess::MutableBorrow))
                    && (owned_source || activation_claim)
                    && parameter.qualifications.is_empty()
                    && resolved.qualifications.is_empty()
            }
        };
        let length = self.byte_descriptor_length(&binding, &selected)?;
        if !permission_matches || capacity.is_some_and(|capacity| length != capacity) {
            return Err(malformed());
        }
        Ok(Some((
            resolved.clone(),
            binding.with_descriptor_home(resolved.clone()),
        )))
    }

    pub(crate) fn prepare_byte_descriptor_argument(
        &self,
        parameter: &StructuralParameterDeclaration,
        argument: &StructuralArgument,
    ) -> Result<Option<(TerminalStructuralValue, ByteSequenceBinding)>, TerminalInterpretError>
    {
        let types = self.structural_types();
        let storage_ceiling = borrowed_storage_reference_ceiling(parameter, types);
        if borrowed_storage_parameter(parameter, types) && storage_ceiling.is_none() {
            return Ok(None);
        }
        if parameter.access == StructuralAccess::Owned {
            return Ok(None);
        }
        if !self.structural_values.contains_key(&argument.place) {
            return Ok(None);
        }
        let Ok(value) =
            self.resolve_live_projection(argument.place, &argument.path, argument.access)
        else {
            return Ok(None);
        };
        if !types
            .get(&value.structural_type)
            .is_some_and(|row| row.shape.is_borrowed_byte_carrier())
        {
            return Ok(None);
        }
        let claimed_elsewhere =
            crate::engine::custody::place_is_claimed(&self.live_claims, argument.place)
                && !self
                    .byte_descriptor_binding(argument, &value)
                    .is_ok_and(|binding| self.is_live_activation_descriptor(&binding, &value));
        if !(terminal_semantics::view_descriptor_parameter(parameter, types)
            || storage_ceiling.is_some())
            || argument.access != parameter.access
            || !parameter.projected_qualifications.is_empty()
            || claimed_elsewhere
        {
            return Err(malformed());
        }
        self.validate_descriptor_borrow(argument, parameter.access)
            .map_err(|error| error.in_argument_preparation("byte descriptor source permission"))?;
        let binding = self
            .byte_descriptor_binding(argument, &value)
            .map_err(|error| error.in_argument_preparation("byte descriptor backing relation"))?;
        let requested_access = storage_ceiling.unwrap_or(parameter.access);
        if !terminal_semantics::descriptor_reborrow_matches(
            types,
            value.structural_type,
            parameter.access,
            Some(binding.access()),
            parameter.structural_type,
            requested_access,
        ) {
            return Err(TerminalInterpretError::ReferenceFormation {
                stage: "byte descriptor geometry",
                detail: format!(
                    "source={:?} target={parameter:?} argument={argument:?} binding-access={:?}",
                    self.structural_types().get(&value.structural_type),
                    binding.access()
                )
                .into(),
            });
        }
        let binding = if requested_access == StructuralAccess::WriteOnlyBorrow {
            binding
        } else {
            self.reborrow_byte_sequence_binding(&binding, &value, requested_access)
                .map_err(|error| error.in_argument_preparation("byte descriptor reborrow"))?
        };
        let mut value = value;
        terminal_semantics::present_structural_memberships(
            self.structural_types(),
            self.program.catalogs.types.structural_domains.iter(),
            parameter.structural_type,
            &mut value.qualifications,
            &mut value.projected_qualifications,
        )
        .map_err(|reason| malformed().in_argument_preparation(reason))?;
        value.structural_type = parameter.structural_type;
        if matches!(
            requested_access,
            StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
        ) {
            if !parameter.qualifications.is_empty() || !value.qualifications.is_empty() {
                return Err(malformed());
            }
        } else if !self.byte_descriptor_qualifications_hold(
            &binding,
            &value,
            &parameter.qualifications,
        )? {
            return Err(malformed()
                .in_argument_preparation("byte descriptor lacks its declared qualifications"));
        }
        value.absorb_qualifications(&parameter.qualifications);
        let binding = binding.with_descriptor_home(value.clone());
        Ok(Some((value, binding)))
    }

    pub(crate) fn reborrow_byte_sequence_binding(
        &self,
        binding: &ByteSequenceBinding,
        value: &TerminalStructuralValue,
        access: StructuralAccess,
    ) -> Result<ByteSequenceBinding, TerminalInterpretError> {
        if !matches!(access, terminal_psi::reading_borrow_pair_pattern!()) {
            return Err(malformed());
        }
        if let ByteSequenceBinding::Representation(view) = binding {
            if !view.matches_descriptor_home(value) {
                return Err(malformed());
            }
            if !crate::storage::reference::access_covers(view.access(), access) {
                return Err(malformed());
            }
            if access == view.access() {
                return Ok(binding.clone());
            }
            let narrowed = view.subslice(0, view.len(), access).ok_or(malformed())?;
            return Ok(ByteSequenceBinding::Representation(std::sync::Arc::new(
                narrowed,
            )));
        }
        if matches!(binding, ByteSequenceBinding::Immutable(_)) {
            return if access == StructuralAccess::SharedBorrow && binding.matches_shared_home(value)
            {
                Ok(binding.clone())
            } else {
                Err(malformed())
            };
        }
        binding.validate_mutable_referent(self, value)?;
        if access == StructuralAccess::MutableBorrow {
            return Ok(binding.clone());
        }
        let snapshot = match binding {
            ByteSequenceBinding::MutableArray {
                array,
                array_type,
                offset,
                length,
                ..
            } => self
                .stored_byte_array_snapshot(
                    array,
                    usize::try_from(*offset).map_err(|_| malformed())?,
                    usize::try_from(offset.checked_add(*length).ok_or(malformed())?)
                        .map_err(|_| malformed())?,
                )?
                .with_original_array(crate::storage::byte_sequences::OriginalByteArrayWindow {
                    array: array.clone(),
                    array_type: *array_type,
                    offset: usize::try_from(*offset).map_err(|_| malformed())?,
                    length: usize::try_from(*length).map_err(|_| malformed())?,
                }),
            ByteSequenceBinding::MutableField { field, .. } => self
                .structural_byte_sequence_fields
                .require(field)?
                .immutable()?
                .clone(),
            ByteSequenceBinding::MutableOwner { home, .. } => self.byte_owner_bytes(home)?.clone(),
            ByteSequenceBinding::Immutable(_) | ByteSequenceBinding::Representation(_) => {
                unreachable!()
            }
        };
        Ok(ByteSequenceBinding::Immutable(
            snapshot.with_descriptor_home(value.clone()),
        ))
    }

    pub(crate) fn exclusive_owner_bytes(
        &self,
        binding: &ByteSequenceBinding,
    ) -> Result<(&ByteSequenceView, u64), TerminalInterpretError> {
        let (bytes, capacity) = match binding {
            ByteSequenceBinding::MutableField {
                field, capacity, ..
            } => (
                self.structural_byte_sequence_fields
                    .require(field)?
                    .immutable()?,
                *capacity,
            ),
            ByteSequenceBinding::MutableOwner { home, capacity, .. } => {
                (self.byte_owner_bytes(home)?, *capacity)
            }
            ByteSequenceBinding::Immutable(_)
            | ByteSequenceBinding::Representation(_)
            | ByteSequenceBinding::MutableArray { .. } => {
                return Err(malformed());
            }
        };
        if bytes.len() as u128 > u128::from(capacity) {
            return Err(malformed());
        }
        Ok((bytes, capacity))
    }

    pub(crate) fn byte_owner_bytes(
        &self,
        home: &ByteOwnerHome,
    ) -> Result<&ByteSequenceView, TerminalInterpretError> {
        let (depth, expected_machine, place) = match home {
            ByteOwnerHome::Frame {
                depth,
                machine,
                place,
            } => (depth, machine, place),
            ByteOwnerHome::Storage(home) => {
                return self
                    .structural_byte_storage
                    .get(home)
                    .and_then(|owner| owner.local_view())
                    .ok_or(TerminalInterpretError::UnsupportedSemanticVariant(
                        "bounded byte owner requires its byte-sequence storage representation",
                    ));
            }
        };
        let (machine, values, structural_values) = crate::storage_primitives::frame_fields!(
            self,
            *depth => current_machine, byte_sequence_values, structural_values
        );
        let bytes = values.get(place).ok_or(malformed())?.immutable()?;
        let value = structural_values.get(place).ok_or(malformed())?;
        if *machine != *expected_machine || !bytes.matches_descriptor_home(value) {
            return Err(malformed());
        }
        Ok(bytes)
    }

    pub(crate) fn byte_owner_bytes_mut(
        &mut self,
        home: &ByteOwnerHome,
    ) -> Result<&mut ByteSequenceView, TerminalInterpretError> {
        let (depth, place) = match home {
            ByteOwnerHome::Frame { depth, place, .. } => (depth, place),
            ByteOwnerHome::Storage(home) => {
                if !self.structural_byte_storage.contains_key(home) {
                    return Err(malformed());
                }
                self.require_guest_storage_mutation(home)?;
                self.invalidate_stored_provenance(home);
                return self.structural_byte_storage.get_mut(home).and_then(|owner| owner.local_view_mut())
            .ok_or(TerminalInterpretError::UnsupportedSemanticVariant("bounded byte owner requires its mutable byte-sequence storage representation"));
            }
        };
        let owner = self
            .byte_owner_bytes(home)?
            .descriptor_home()
            .ok_or(malformed())?;
        let changed = crate::boundary::values::StructuralRuntimePlace::from(owner);
        self.require_guest_storage_mutation(&changed)?;
        self.invalidate_stored_provenance(&changed);
        let values = frame_field_mut!(self, *depth, byte_sequence_values);
        match values.get_mut(place) {
            Some(ByteSequenceBinding::Immutable(bytes)) => Ok(bytes),
            _ => Err(malformed()),
        }
    }
}
