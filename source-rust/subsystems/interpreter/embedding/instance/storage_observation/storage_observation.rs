// Read-only storage observation over a `TerminalInstance` at normal return or
// a paused host call.
//
// Callers open a `TerminalStorageCursor` anchored at a `TerminalObservationRoot`
// (the structural return value, a borrowed entry argument after normal return,
// or a borrowed entry argument during a non-parked pending host call). From
// that cursor, `observe` resolves arbitrary canonical paths through
// `storage::structural_storage::contents`, and `sequence_length` /
// `descend_element` step through `ElementView` backings without re-walking
// outer homes. When no byte-region overlay, activation storage, or conflicting
// live owner can divert descendant lookups, `direct_walker` hands out a
// `TerminalStorageWalker` that pushes and pops `StructuralPathSegment`s on a
// single `StructuralRuntimePlace` to read scalar fields, sum tags, and
// primitive scalars directly.
//
// This module is strictly read-only: it never mutates guest storage, never
// mints host atoms, and refuses closed instances or mid-execution states where
// the selected observation root is not established.
//
// Unit tests live in `storage_observation/tests.rs`.

use super::TerminalInstance;
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::structural_inputs::byte_arrays::byte_array_length;
use crate::boundary::values::aggregates::result_cases;
use crate::boundary::values::{
    StructuralByteSequenceRuntimeField, StructuralFieldNamespace, StructuralRuntimePlace,
    StructuralScalarRuntimeField, TerminalStructuralValue,
};
use crate::engine::execution::TerminalExecution;
use crate::storage::byte_sequences::binding::ByteSequenceBinding;
use crate::storage::primitive_storage::{PrimitiveStorage, PrimitiveStorageEndpoint};
use crate::storage::structural_storage::contents::{self, StorageLeaf, StorageLeafKind};
use semantic_vocabulary::{
    AuthoredFieldStorage, CanonicalStructuralPathSegment as Path, IntegerSign, IntegerType,
    PlaceId, ScalarType, StructuralCaseId, StructuralTypeId,
};
use terminal_psi::{
    StructuralAccess, StructuralFieldDeclaration, StructuralFieldType, StructuralPathSegment,
    StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityIndex,
};

/// The interpreter establishes when each source of observable storage is available.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TerminalObservationRoot {
    Result,
    ReturnedArgument(u32),
    ArgumentAtHostCall(u32),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TerminalStorageObservationValue<'storage> {
    Storage(crate::TerminalStorageContents),
    Bytes(crate::TerminalByteRead<'storage>),
    /// Identity of an actual host-supplied value, without exposing
    /// its contents or permitting source code to construct one.
    Opaque(TerminalStructuralValue),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TerminalStorageObservationError {
    Closed,
    NormalReturnRequired,
    PendingHostComputationRequired,
    NotBorrowedEntryArgument { argument_index: u32 },
    NotStructuralResult,
    UnknownPath,
    OpaqueContents,
    Execution(TerminalInterpretError),
}

impl From<TerminalInterpretError> for TerminalStorageObservationError {
    fn from(error: TerminalInterpretError) -> Self {
        Self::Execution(error)
    }
}

enum CursorTarget {
    Structural {
        source: PlaceId,
        root_value: TerminalStructuralValue,
        value: TerminalStructuralValue,
    },
    ResultFallback,
}

/// A cursor positioned at a resolved structural value inside an active instance
/// so callers walking nested aggregates avoid re-traversing outer sequence homes.
pub struct TerminalStorageCursor<'instance, 'artifact> {
    execution: &'instance TerminalExecution<'artifact>,
    target: CursorTarget,
}

/// Direct top-down storage walker borrowed from a [`TerminalStorageCursor`].
///
/// Tracks the current runtime place as a caller descends a structural type tree
/// so each scalar leaf and sum tag is read directly from storage without
/// re-walking from the root or scanning live owners per leaf. Only constructed
/// when no byte-region overlay or conflicting live owner can divert lookups
/// inside the rooted value.
pub struct TerminalStorageWalker<'instance, 'artifact> {
    execution: &'instance TerminalExecution<'artifact>,
    source: PlaceId,
    place: StructuralRuntimePlace, // Mutated in place as the caller pushes/pops path segments.
    has_byte_storage: bool, // True if any byte-array backing or zeroed-array row exists under this root.
}

impl<'instance, 'artifact> TerminalStorageWalker<'instance, 'artifact> {
    pub fn push_field(&mut self, identity: TerminalIdentityIndex) {
        self.place.path.push(StructuralPathSegment::Field(identity));
    }

    pub fn push_case(&mut self, case: StructuralCaseId) {
        self.place.path.push(StructuralPathSegment::Case(case));
    }

    pub fn push_index(&mut self, index: u64) {
        self.place
            .path
            .push(StructuralPathSegment::FixedIndex(index));
    }

    pub fn pop(&mut self) {
        self.place.path.pop();
    }

    pub fn observe_sum_case(
        &self,
        expected_type: StructuralTypeId,
    ) -> Result<StructuralCaseId, TerminalStorageObservationError> {
        let contents = self.execution.require_case(&self.place)?;
        if contents.structural_type != expected_type {
            return Err(malformed().into());
        }
        Ok(contents.case)
    }

    /// Returns `Some(zero_case)` when the current array place is completely
    /// covered by an unmutated `ZeroedElements` initialization with no written
    /// case overrides anywhere inside the subtree, proving every element
    /// observes `zero_case`.
    pub fn uniform_zero_sum_case(
        &self,
        array_type: StructuralTypeId,
        element_type: StructuralTypeId,
    ) -> Option<StructuralCaseId> {
        if crate::storage::structural_storage::cells(&self.execution.structural_cases, &self.place)
            .next()
            .is_some()
        {
            return None;
        }
        if !self
            .execution
            .array_initialization
            .is_uniform_zeroed_subtree(&self.place)
        {
            return None;
        }
        let types = self.execution.structural_types();
        if self
            .execution
            .array_initialization
            .zero_element_type(&types, &self.place)
            .ok()?
            != Some(array_type)
        {
            return None;
        }
        let (selected, _) = types.get(&element_type)?.shape.zero_case()?;
        Some(selected.id)
    }

    pub fn observe_scalar_field(
        &self,
        fields: &[StructuralFieldDeclaration],
        field: &StructuralFieldDeclaration,
        payload: bool,
    ) -> Result<crate::TerminalStorageContents, TerminalStorageObservationError> {
        if field.relevance.is_erased()
            || matches!(
                field.field_type,
                StructuralFieldType::Erased { .. }
                    | StructuralFieldType::Atomic(_)
                    | StructuralFieldType::AtomicBoundedInteger(_)
            )
        {
            return Err(TerminalStorageObservationError::UnknownPath);
        }
        if matches!(field.storage, Some(AuthoredFieldStorage::Fragmented(_))) {
            return Err(malformed().into());
        }
        let Some(scalar) = field.field_type.scalar_type() else {
            return Err(malformed().into());
        };
        let mut field_matches = 0_usize;
        for candidate in fields {
            if candidate.id == field.id {
                field_matches += 1;
                if field_matches > 1 {
                    return Err(malformed().into());
                }
            }
        }
        if field_matches != 1 {
            return Err(malformed().into());
        }
        let cell = if payload {
            StructuralScalarRuntimeField::case_payload(self.place.clone(), field.id)
        } else {
            StructuralScalarRuntimeField::member(self.place.clone(), field.id)
        };
        let value = self.execution.read_primitive_storage(
            self.source,
            PrimitiveStorage::canonical(PrimitiveStorageEndpoint::ScalarField(cell)),
            scalar,
            scalar,
            true,
        )?;
        if !value.satisfies_field(&field.field_type) {
            return Err(malformed().into());
        }
        let stored_scalar = field
            .storage
            .as_ref()
            .and_then(|storage| storage.stored_scalar())
            .unwrap_or(scalar);
        Ok(crate::TerminalStorageContents::Scalar {
            value,
            stored_scalar,
        })
    }

    /// Reads a `PrimitiveScalar` leaf directly when positioned at an array
    /// element or standalone root. Returns `None` when positioned at a
    /// structural field so the caller falls back to full path observation.
    pub fn observe_primitive_scalar(
        &self,
        declaration: &StructuralTypeDeclaration,
        scalar: ScalarType,
    ) -> Option<Result<crate::TerminalStorageContents, TerminalStorageObservationError>> {
        if matches!(
            self.place.path.last(),
            Some(StructuralPathSegment::Field(_))
        ) {
            return None;
        }
        let endpoint = if self.has_byte_storage {
            if let Some((StructuralPathSegment::FixedIndex(index), parent_path)) =
                self.place.path.split_last()
            {
                let array = StructuralRuntimePlace {
                    opaque_identity: self.place.opaque_identity,
                    path: parent_path.to_vec(),
                };
                if let Some(length) = match self.execution.runtime_byte_array_length(&array) {
                    Ok(length) => length,
                    Err(error) => return Some(Err(error.into())),
                } {
                    let byte_type = match IntegerType::new(IntegerSign::Unsigned, 8) {
                        Ok(byte_type) => byte_type,
                        Err(_) => return Some(Err(malformed().into())),
                    };
                    let Ok(index) = usize::try_from(*index) else {
                        return Some(Err(malformed().into()));
                    };
                    if scalar != ScalarType::Integer(byte_type)
                        || index >= length
                        || self
                            .execution
                            .structural_primitive_storage
                            .contains_key(&self.place)
                    {
                        return Some(Err(malformed().into()));
                    }
                    PrimitiveStorageEndpoint::ArrayElement {
                        array: array.into(),
                        index,
                    }
                } else {
                    if StructuralRuntimePlace::has_prefix_in(
                        self.execution.structural_byte_storage.as_map(),
                        self.place.opaque_identity,
                        &self.place.path,
                    ) {
                        return Some(Err(malformed().into()));
                    }
                    PrimitiveStorageEndpoint::Scalar(self.place.clone())
                }
            } else {
                if StructuralRuntimePlace::has_prefix_in(
                    self.execution.structural_byte_storage.as_map(),
                    self.place.opaque_identity,
                    &self.place.path,
                ) {
                    return Some(Err(malformed().into()));
                }
                PrimitiveStorageEndpoint::Scalar(self.place.clone())
            }
        } else {
            PrimitiveStorageEndpoint::Scalar(self.place.clone())
        };
        let value = match self.execution.read_primitive_storage(
            self.source,
            PrimitiveStorage::canonical(endpoint),
            scalar,
            scalar,
            true,
        ) {
            Ok(value) => value,
            Err(error) => return Some(Err(error.into())),
        };
        if declaration
            .scalar_restriction
            .as_ref()
            .is_some_and(|field| !value.satisfies_field(field))
        {
            return Some(Err(malformed().into()));
        }
        Some(Ok(crate::TerminalStorageContents::Scalar {
            value,
            stored_scalar: scalar,
        }))
    }
}

impl<'instance, 'artifact> TerminalStorageCursor<'instance, 'artifact> {
    /// Returns a direct top-down walker rooted at `expected_root` when no
    /// byte-region overlay or conflicting live owner can divert descendant
    /// lookups. Callers fall back to [`Self::observe`] when this returns `None`.
    pub fn direct_walker(
        &self,
        expected_root: StructuralTypeId,
    ) -> Option<TerminalStorageWalker<'instance, 'artifact>> {
        let CursorTarget::Structural {
            source,
            root_value,
            value,
        } = &self.target
        else {
            return None;
        };
        if value.structural_type != expected_root {
            return None;
        }
        let has_byte_regions = self
            .execution
            .reference_referents
            .values()
            .any(|captured| captured.byte_region.is_some())
            || self
                .execution
                .aggregate_argument_backings
                .values()
                .any(|backing| backing.byte_region.is_some());
        if has_byte_regions {
            return None;
        }
        let is_backed_owner = value.opaque_identity != root_value.opaque_identity
            || value.path != root_value.path
            || value.structural_type != root_value.structural_type;
        if !is_backed_owner {
            if self
                .execution
                .activation_storage
                .owners
                .keys()
                .any(|home| home.opaque_identity == value.opaque_identity)
            {
                return None;
            }
            let mut matched = false;
            for owner in
                self.execution
                    .live_structural_values()
                    .chain(
                        self.execution
                            .borrowed_entry_storage
                            .iter()
                            .map(|(_, _, owner)| owner),
                    )
                    .chain(
                        self.execution.element_view_values.values().flat_map(
                            crate::storage::element_views::ElementView::immutable_elements,
                        ),
                    )
                    .chain(self.execution.call_stack.values().flat_map(|frame| {
                        frame.element_view_values.values().flat_map(
                            crate::storage::element_views::ElementView::immutable_elements,
                        )
                    }))
            {
                if owner.opaque_identity != value.opaque_identity {
                    continue;
                }
                if owner.path != value.path || owner.structural_type != value.structural_type {
                    return None;
                }
                matched = true;
            }
            if !matched {
                return None;
            }
        }
        let place = StructuralRuntimePlace::from(value);
        let has_byte_storage = self
            .execution
            .structural_byte_storage
            .keys()
            .any(|array| array.opaque_identity == value.opaque_identity)
            || self
                .execution
                .array_initialization
                .has_zeroed_elements(&place);
        Some(TerminalStorageWalker {
            execution: self.execution,
            source: *source,
            place,
            has_byte_storage,
        })
    }

    pub fn observe(
        &self,
        path: &[Path],
    ) -> Result<TerminalStorageObservationValue<'instance>, TerminalStorageObservationError> {
        match &self.target {
            CursorTarget::Structural {
                source,
                root_value,
                value,
            } => observe_leaf_with_root(self.execution, *source, root_value, value, path),
            CursorTarget::ResultFallback => match self.execution.result.as_ref() {
                Some(crate::TerminalExecutionResult::ScalarCase(returned)) => {
                    observe_case(self.execution, returned.value(), path)
                }
                Some(crate::TerminalExecutionResult::ScalarArray(returned)) => {
                    observe_array(self.execution, &returned.value, path)
                }
                _ => Err(TerminalStorageObservationError::NotStructuralResult),
            },
        }
    }

    pub fn sequence_length(&self, path: &[Path]) -> Result<u64, TerminalStorageObservationError> {
        let CursorTarget::Structural { value, .. } = &self.target else {
            return Err(TerminalStorageObservationError::NotStructuralResult);
        };
        let (_, leaf) = selected_leaf(self.execution, value, path)?;
        let StorageLeafKind::Opaque {
            destination,
            declaration,
        } = leaf.kind
        else {
            return Err(TerminalStorageObservationError::UnknownPath);
        };
        if !matches!(
            self.execution.structural_declaration(declaration)?.shape,
            StructuralTypeShape::ElementView { .. }
        ) {
            return Err(TerminalStorageObservationError::UnknownPath);
        }
        let descriptor = TerminalStructuralValue {
            opaque_identity: destination.opaque_identity,
            structural_type: declaration,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
            path: destination.path,
        };
        let view = self.execution.element_view_at_resolved_home(&descriptor)?;
        u64::try_from(view.len()).map_err(|_| malformed().into())
    }

    pub fn descend_element(
        &self,
        path: &[Path],
        index: u64,
    ) -> Result<Self, TerminalStorageObservationError> {
        let CursorTarget::Structural {
            source,
            root_value,
            value,
        } = &self.target
        else {
            return Err(TerminalStorageObservationError::NotStructuralResult);
        };
        let (_, leaf) = selected_leaf(self.execution, value, path)?;
        let StorageLeafKind::Opaque {
            destination,
            declaration,
        } = leaf.kind
        else {
            return Err(TerminalStorageObservationError::UnknownPath);
        };
        let StructuralTypeShape::ElementView { element, .. } =
            self.execution.structural_declaration(declaration)?.shape
        else {
            return Err(TerminalStorageObservationError::UnknownPath);
        };
        let descriptor = TerminalStructuralValue {
            opaque_identity: destination.opaque_identity,
            structural_type: declaration,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
            path: destination.path,
        };
        let view = self.execution.element_view_at_resolved_home(&descriptor)?;
        let index_usize = usize::try_from(index).map_err(|_| malformed())?;
        if index_usize >= view.len() {
            return Err(malformed().into());
        }
        let types = self.execution.structural_types();
        let (selected, suffix) = view.structural_projection(
            &types,
            &[terminal_psi::StructuralPathSegment::FixedIndex(index)],
            false,
        )?;
        let tip = terminal_semantics::runtime_structural_path_tip(
            types,
            selected.structural_type,
            &suffix,
        )
        .ok_or_else(malformed)?;
        if tip.id != element {
            return Err(malformed().into());
        }
        let actual =
            crate::engine::custody::project_structural_value(&types, &selected, &suffix)
                .map_err(|error| error.in_argument_preparation("retain selected backing source"))?;
        Ok(Self {
            execution: self.execution,
            target: CursorTarget::Structural {
                source: *source,
                root_value: root_value.clone(),
                value: actual,
            },
        })
    }
}

impl TerminalInstance<'_, '_> {
    pub fn observation_cursor(
        &self,
        root: TerminalObservationRoot,
    ) -> Result<TerminalStorageCursor<'_, '_>, TerminalStorageObservationError> {
        let execution = self
            .execution
            .as_ref()
            .ok_or(TerminalStorageObservationError::Closed)?;
        if let Some((place, value)) = borrowed_argument(execution, root)? {
            return Ok(TerminalStorageCursor {
                execution,
                target: CursorTarget::Structural {
                    source: place,
                    root_value: value.clone(),
                    value: value.clone(),
                },
            });
        }
        let result = execution
            .result
            .as_ref()
            .ok_or(TerminalStorageObservationError::NormalReturnRequired)?;
        match result {
            crate::TerminalExecutionResult::Structural(returned) => {
                let source = execution
                    .program
                    .machine(execution.current_machine)?
                    .result
                    .structural()
                    .ok_or_else(malformed)?
                    .place;
                let value = returned.observation_value().into_owned();
                Ok(TerminalStorageCursor {
                    execution,
                    target: CursorTarget::Structural {
                        source,
                        root_value: value.clone(),
                        value,
                    },
                })
            }
            crate::TerminalExecutionResult::ScalarCase(_)
            | crate::TerminalExecutionResult::ScalarArray(_) => Ok(TerminalStorageCursor {
                execution,
                target: CursorTarget::ResultFallback,
            }),
            crate::TerminalExecutionResult::Unit | crate::TerminalExecutionResult::Scalar(_) => {
                Err(TerminalStorageObservationError::NotStructuralResult)
            }
        }
    }

    /// Read the issued value at a borrowed empty record or inline field after
    /// normal return. A record constructed by the guest has no issued value.
    pub fn borrowed_entry_host_atom(
        &self,
        argument_index: u32,
        path: &[terminal_psi::StructuralPathSegment],
    ) -> Result<Option<TerminalStructuralValue>, TerminalInterpretError> {
        let execution = self.execution.as_ref().ok_or_else(malformed)?;
        if execution.result.is_none() {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "projected host identity observation requires normal return",
            ));
        }
        let (_, root) = borrowed_entry(execution, argument_index).ok_or_else(malformed)?;
        let types = execution.structural_types();
        let mut home = StructuralRuntimePlace::from(root);
        home.path.reserve(path.len());
        for (index, step) in path.iter().enumerate() {
            match step {
                terminal_psi::StructuralPathSegment::Field(_) => {}
                terminal_psi::StructuralPathSegment::Case(case) => {
                    let carrier = crate::engine::custody::resolve_structural_path_type(
                        &types,
                        root.structural_type,
                        &path[..index],
                    )?;
                    if !execution
                        .case_at(&home)
                        .is_some_and(|tag| tag.structural_type == carrier && tag.case == *case)
                    {
                        return Err(malformed());
                    }
                }
                terminal_psi::StructuralPathSegment::AllElements
                | terminal_psi::StructuralPathSegment::FixedIndex(_)
                | terminal_psi::StructuralPathSegment::FixedRange { .. }
                | terminal_psi::StructuralPathSegment::RuntimeIndex { .. }
                | terminal_psi::StructuralPathSegment::RepresentationView { .. }
                | terminal_psi::StructuralPathSegment::Referent => return Err(malformed()),
            }
            home.path.push(step.clone());
        }
        let mut selected = execution.inline_empty_host_value(root, path)?;
        let home = StructuralRuntimePlace::from(&selected);
        let Some(payload) = execution.structural_host_atoms.get(&home) else {
            return Ok(None);
        };
        match payload {
            crate::storage::structural_storage::HostStructuralPayload::Opaque(_) => {
                execution
                    .forward_host_atom(&mut selected)
                    .ok_or_else(malformed)?;
                Ok(Some(selected))
            }
            crate::storage::structural_storage::HostStructuralPayload::Activation(_)
            | crate::storage::structural_storage::HostStructuralPayload::Materialized(_)
            | crate::storage::structural_storage::HostStructuralPayload::Modified => {
                Err(malformed())
            }
        }
    }

    pub fn observe_storage(
        &self,
        root: TerminalObservationRoot,
        path: &[Path],
    ) -> Result<TerminalStorageObservationValue<'_>, TerminalStorageObservationError> {
        let execution = self
            .execution
            .as_ref()
            .ok_or(TerminalStorageObservationError::Closed)?;
        if let Some((place, value)) = borrowed_argument(execution, root)? {
            return observe_leaf(execution, place, value, path);
        }
        let result = execution
            .result
            .as_ref()
            .ok_or(TerminalStorageObservationError::NormalReturnRequired)?;
        match result {
            crate::TerminalExecutionResult::Structural(returned) => {
                let source = execution
                    .program
                    .machine(execution.current_machine)?
                    .result
                    .structural()
                    .ok_or(malformed())?
                    .place;
                observe_leaf(execution, source, &returned.observation_value(), path)
            }
            crate::TerminalExecutionResult::ScalarCase(returned) => {
                observe_case(execution, returned.value(), path)
            }
            crate::TerminalExecutionResult::ScalarArray(returned) => {
                observe_array(execution, &returned.value, path)
            }
            crate::TerminalExecutionResult::Unit | crate::TerminalExecutionResult::Scalar(_) => {
                Err(TerminalStorageObservationError::NotStructuralResult)
            }
        }
    }
}

fn borrowed_entry<'storage>(
    execution: &'storage TerminalExecution<'_>,
    argument_index: u32,
) -> Option<(PlaceId, &'storage TerminalStructuralValue)> {
    let entries = &execution.borrowed_entry_storage;
    let position = argument_index as usize;
    if let Some((index, place, value)) = entries.get(position)
        && *index == argument_index
    {
        return Some((*place, value));
    }

    // Direct probe at `argument_index` hits when all preceding arguments are
    // borrowed; skipping owned arguments can only shift a borrowed row earlier,
    // so binary search only needs the prefix up to `argument_index`.
    let prefix = &entries[..position.min(entries.len())];
    let slot = prefix
        .binary_search_by_key(&argument_index, |entry| entry.0)
        .ok()?;
    let (_, place, value) = &prefix[slot];
    Some((*place, value))
}

fn borrowed_argument<'a>(
    execution: &'a TerminalExecution<'_>,
    root: TerminalObservationRoot,
) -> Result<Option<(PlaceId, &'a TerminalStructuralValue)>, TerminalStorageObservationError> {
    let argument_index = match root {
        TerminalObservationRoot::Result => return Ok(None),
        TerminalObservationRoot::ReturnedArgument(_) if execution.result.is_none() => {
            return Err(TerminalStorageObservationError::NormalReturnRequired);
        }
        TerminalObservationRoot::ArgumentAtHostCall(_)
            if !execution
                .awaiting_effect
                .as_ref()
                .is_some_and(|call| call.park.is_none()) =>
        {
            return Err(TerminalStorageObservationError::PendingHostComputationRequired);
        }
        TerminalObservationRoot::ReturnedArgument(index)
        | TerminalObservationRoot::ArgumentAtHostCall(index) => index,
    };
    borrowed_entry(execution, argument_index)
        .map(Some)
        .ok_or(TerminalStorageObservationError::NotBorrowedEntryArgument { argument_index })
}

fn selected_leaf(
    execution: &TerminalExecution<'_>,
    value: &TerminalStructuralValue,
    path: &[Path],
) -> Result<(TerminalStructuralValue, StorageLeaf), TerminalStorageObservationError> {
    contents::select(execution, value, path)
        .map_err(|error| error.in_argument_preparation("select observed storage"))?
        .ok_or(TerminalStorageObservationError::UnknownPath)
}

fn observe_leaf<'storage>(
    execution: &'storage TerminalExecution<'_>,
    source: PlaceId,
    value: &TerminalStructuralValue,
    path: &[Path],
) -> Result<TerminalStorageObservationValue<'storage>, TerminalStorageObservationError> {
    observe_leaf_with_root(execution, source, value, value, path)
}

fn observe_leaf_with_root<'storage>(
    execution: &'storage TerminalExecution<'_>,
    source: PlaceId,
    root_value: &TerminalStructuralValue,
    value: &TerminalStructuralValue,
    path: &[Path],
) -> Result<TerminalStorageObservationValue<'storage>, TerminalStorageObservationError> {
    let (selected, leaf) = selected_leaf(execution, value, path)?;
    match &leaf.kind {
        StorageLeafKind::Opaque {
            destination,
            declaration,
        } if execution.structural_declaration(*declaration)?.shape
            == StructuralTypeShape::Opaque =>
        {
            let relative = destination
                .path
                .strip_prefix(selected.path.as_slice())
                .filter(|_| destination.opaque_identity == selected.opaque_identity)
                .ok_or(TerminalStorageObservationError::UnknownPath)?;
            let (qualifications, projected_qualifications) =
                terminal_psi::StructuralPathQualification::select(
                    &selected.qualifications,
                    &selected.projected_qualifications,
                    relative,
                );
            let mut actual = TerminalStructuralValue {
                opaque_identity: destination.opaque_identity,
                structural_type: *declaration,
                qualifications,
                projected_qualifications,
                path: destination.path.clone(),
            };
            if execution.forward_host_atom(&mut actual).is_none() {
                return Err(TerminalStorageObservationError::OpaqueContents);
            }
            Ok(TerminalStorageObservationValue::Opaque(actual))
        }
        StorageLeafKind::Scalar { .. } | StorageLeafKind::Case { .. } => {
            // Only a backing crossing supplies a retained original
            // owner. Inline/presented values keep ordinary owner lookup.
            let source_owner = (selected.opaque_identity != root_value.opaque_identity
                || selected.path != root_value.path
                || selected.structural_type != root_value.structural_type)
                .then_some(&selected);
            let mut values = contents::capture_values(
                execution,
                source,
                &selected,
                None,
                None,
                StructuralAccess::SharedBorrow,
                std::slice::from_ref(&leaf),
                &[],
                source_owner,
            )?;
            let observed = values
                .pop()
                .ok_or(TerminalStorageObservationError::UnknownPath)?;
            Ok(TerminalStorageObservationValue::Storage(observed.contents))
        }
        StorageLeafKind::ByteField { .. } => Ok(TerminalStorageObservationValue::Bytes(
            leaf.read_byte_view(execution, path, None)?,
        )),
        StorageLeafKind::EmptyScalarArray {
            destination,
            structural_type,
        } => {
            if byte_array_length(&execution.structural_types(), *structural_type) == Some(0)
                && execution.initialized_empty_scalar_array(destination, *structural_type)?
            {
                Ok(TerminalStorageObservationValue::Bytes(
                    crate::TerminalByteRead::contiguous(&[]),
                ))
            } else {
                Err(TerminalStorageObservationError::OpaqueContents)
            }
        }
        StorageLeafKind::ByteArray { destination, .. } => {
            if execution.initialized_empty_byte_array(destination)? {
                return Ok(TerminalStorageObservationValue::Bytes(
                    crate::TerminalByteRead::contiguous(&[]),
                ));
            }
            if let Some(bytes) = execution.structural_byte_storage.get(destination) {
                return Ok(TerminalStorageObservationValue::Bytes(bytes.read_view()?));
            }
            if let Some((_, length)) = execution
                .array_initialization
                .zero_byte_array(&execution.structural_types(), destination)?
            {
                return Ok(TerminalStorageObservationValue::Bytes(
                    crate::TerminalByteRead::zeroed(length),
                ));
            }
            Err(TerminalStorageObservationError::OpaqueContents)
        }
        StorageLeafKind::Opaque {
            destination,
            declaration,
        } if execution
            .structural_declaration(*declaration)?
            .shape
            .is_borrowed_byte_carrier() =>
        {
            if let Some(bytes) = execution.structural_byte_storage.get(destination)
                && matches!(
                    execution.structural_byte_descriptors.get(destination),
                    Some(ByteSequenceBinding::MutableOwner { .. })
                )
            {
                return Ok(TerminalStorageObservationValue::Bytes(bytes.read_view()?));
            }
            if execution
                .structural_declaration(*declaration)?
                .shape
                .is_shared_readable_byte_view()
            {
                Ok(TerminalStorageObservationValue::Bytes(
                    leaf.read_byte_view(execution, path, Some(value))?,
                ))
            } else {
                Err(TerminalStorageObservationError::OpaqueContents)
            }
        }
        StorageLeafKind::Opaque { .. } => Err(TerminalStorageObservationError::OpaqueContents),
    }
}

impl StorageLeaf {
    /// Read the descriptor at its actual storage home. Only a result observed at
    /// its root may use the return slot when there is no stored descriptor.
    pub(crate) fn read_byte_view<'execution>(
        &self,
        execution: &'execution TerminalExecution<'_>,
        path: &[Path],
        returned_root: Option<&TerminalStructuralValue>,
    ) -> Result<crate::TerminalByteRead<'execution>, TerminalInterpretError> {
        match &self.kind {
            StorageLeafKind::ByteField { parent, field, .. } => {
                let namespace = if matches!(path.iter().rev().nth(1), Some(Path::Case(_))) {
                    StructuralFieldNamespace::CasePayload
                } else {
                    StructuralFieldNamespace::Member
                };
                execution
                    .byte_field_read(&StructuralByteSequenceRuntimeField {
                        parent: parent.clone(),
                        namespace,
                        field: *field,
                    })
                    .map_err(|error| error.in_argument_preparation("read observed byte field"))
            }
            StorageLeafKind::Opaque {
                destination,
                declaration,
            } => {
                let unsupported = TerminalInterpretError::UnsupportedSemanticVariant;
                let binding = if let Some(binding) =
                    execution.structural_byte_descriptors.get(destination)
                {
                    let home = match binding {
                        ByteSequenceBinding::Immutable(bytes) => bytes.descriptor_home(),
                        binding @ ByteSequenceBinding::Representation(_)
                        | binding @ ByteSequenceBinding::MutableArray { .. }
                        | binding @ ByteSequenceBinding::MutableField { .. }
                        | binding @ ByteSequenceBinding::MutableOwner { .. } => {
                            binding.descriptor_home()
                        }
                    }
                    .ok_or_else(|| {
                        unsupported("observed byte field has no retained descriptor home")
                    })?;
                    if home.structural_type != *declaration
                        || home.opaque_identity != destination.opaque_identity
                        || home.path != destination.path
                        || !binding.matches_shared_home(home)
                    {
                        return Err(unsupported(
                            "observed byte field differs from its retained descriptor home",
                        ));
                    }
                    binding
                } else {
                    let value = returned_root
                        .filter(|root| {
                            path.is_empty()
                                && root.structural_type == *declaration
                                && root.opaque_identity == destination.opaque_identity
                                && root.path == destination.path
                        })
                        .ok_or_else(|| {
                            unsupported("observed byte field has no retained descriptor binding")
                        })?;
                    let binding = execution.returned_byte_sequence.as_ref().ok_or_else(|| {
                        unsupported("returned byte value has no retained descriptor binding")
                    })?;
                    if !binding.matches_shared_home(value) {
                        return Err(unsupported(
                            "returned byte binding differs from its actual result home",
                        ));
                    }
                    binding
                };
                binding.read_view(execution)
            }
            StorageLeafKind::Scalar { .. }
            | StorageLeafKind::Case { .. }
            | StorageLeafKind::ByteArray { .. }
            | StorageLeafKind::EmptyScalarArray { .. } => Err(malformed()),
        }
    }
}

fn observe_case(
    execution: &TerminalExecution<'_>,
    value: &crate::TerminalAggregateValue,
    path: &[Path],
) -> Result<TerminalStorageObservationValue<'static>, TerminalStorageObservationError> {
    let selected = value.result_case.ok_or(malformed())?;
    if path.is_empty() {
        return Ok(TerminalStorageObservationValue::Storage(
            crate::TerminalStorageContents::Case(selected),
        ));
    }
    let [Path::Case(case), Path::Field(field)] = path else {
        return Err(TerminalStorageObservationError::UnknownPath);
    };
    if *case != selected {
        return Err(TerminalStorageObservationError::UnknownPath);
    }
    let field_value = value
        .fields
        .iter()
        .find(|candidate| candidate.path.as_slice() == [Path::Field(*field)])
        .ok_or(TerminalStorageObservationError::UnknownPath)?;
    let crate::TerminalStorageContents::Scalar {
        value: scalar,
        stored_scalar: actual_stored,
    } = &field_value.contents
    else {
        return Err(malformed().into());
    };
    let actual_stored = *actual_stored;
    let declaration = execution.structural_declaration(value.structural_type)?;
    let cases = result_cases(&declaration.shape).ok_or(malformed())?;
    let declaration = terminal_psi::find_structural_case(cases, selected)
        .and_then(|case| case.fields.iter().find(|candidate| candidate.id == *field))
        .ok_or(malformed())?;
    let stored_scalar = declaration
        .storage
        .as_ref()
        .and_then(|storage| storage.stored_scalar())
        .unwrap_or(scalar.scalar_type());
    if actual_stored != stored_scalar {
        return Err(malformed().into());
    }
    Ok(TerminalStorageObservationValue::Storage(
        crate::TerminalStorageContents::Scalar {
            value: scalar.clone(),
            stored_scalar,
        },
    ))
}

fn observe_array(
    execution: &TerminalExecution<'_>,
    value: &crate::TerminalScalarArrayValue,
    path: &[Path],
) -> Result<TerminalStorageObservationValue<'static>, TerminalStorageObservationError> {
    let mut structural_type = value.structural_type;
    let mut remaining = value.len();
    let mut offset = 0usize;
    for segment in path {
        let Path::FixedIndex(index) = segment else {
            return Err(TerminalStorageObservationError::UnknownPath);
        };
        let declaration = execution.structural_declaration(structural_type)?;
        let StructuralTypeShape::FixedArray { element, length } = declaration.shape else {
            return Err(TerminalStorageObservationError::UnknownPath);
        };
        let length = length.literal().ok_or(malformed())?;
        if *index >= length {
            return Err(TerminalStorageObservationError::UnknownPath);
        }
        let length = usize::try_from(length).map_err(|_| malformed())?;
        if remaining.checked_rem(length) != Some(0) {
            return Err(malformed().into());
        }
        // Walk dimensions row-major: `remaining` shrinks to the stride of the
        // inner subarray at each `FixedIndex` step.
        remaining /= length;
        offset = offset
            .checked_add(
                usize::try_from(*index)
                    .map_err(|_| malformed())?
                    .checked_mul(remaining)
                    .ok_or(malformed())?,
            )
            .ok_or(malformed())?;
        structural_type = element;
    }
    let declaration = execution.structural_declaration(structural_type)?;
    let StructuralTypeShape::PrimitiveScalar(scalar_type) = declaration.shape else {
        return Err(TerminalStorageObservationError::UnknownPath);
    };
    if remaining != 1 {
        return Err(malformed().into());
    }
    let scalar = value.elements().get(offset).ok_or(malformed())?;
    if scalar.scalar_type() != scalar_type {
        return Err(malformed().into());
    }
    Ok(TerminalStorageObservationValue::Storage(
        crate::TerminalStorageContents::Scalar {
            value: scalar.clone(),
            stored_scalar: scalar_type,
        },
    ))
}

#[cfg(test)]
mod tests;
