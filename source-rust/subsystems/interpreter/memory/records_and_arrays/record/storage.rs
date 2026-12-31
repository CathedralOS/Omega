// Detached staging buffer (`ConstructorStorage`) and operand resolver
// (`ConstructorValue`) that relocate and publish composite subtrees atomically.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::{
    StructuralByteSequenceRuntimeField, StructuralRuntimePlace, StructuralScalarRuntimeField,
};
use crate::boundary::values::{TerminalScalarValue, TerminalStructuralValue};
use crate::engine::custody::{fixed_index_step, resolve_single_structural_argument};
use crate::engine::execution::TerminalExecution;
use crate::engine::scalar_operations::terminal_scalar_belongs_to_type;
use crate::storage::byte_sequences::ByteSequenceView;
use crate::storage::byte_sequences::storage::ByteSequenceStorage;
use crate::storage::runtime_rows::RuntimeRows;
use semantic_vocabulary::StructuralTypeId;
use terminal_psi::{StructuralPathSegment, StructuralTypeShape};

pub(crate) enum ConstructorValue<'execution> {
    Access(TerminalStructuralValue), // Value backed by `structural_values` and the per-identity storage tables.
    PackedScalars {
        structural_type: StructuralTypeId,
        elements: &'execution [crate::storage::scalar_storage::ScalarCell], // Flat slice projected from a `ScalarArrayBindings` entry.
        qualifications: Vec<semantic_vocabulary::StructuralDomainId>,
        projected_qualifications: Vec<terminal_psi::StructuralPathQualification>,
    },
}

impl<'execution> ConstructorValue<'execution> {
    pub(crate) fn resolve(
        execution: &'execution TerminalExecution,
        argument: &terminal_psi::StructuralArgument,
    ) -> Result<Self, TerminalInterpretError> {
        if let Some(array) = execution.scalar_array_values.get(&argument.place) {
            if execution.structural_values.contains_key(&argument.place) {
                return Err(malformed());
            }
            let types = execution.structural_types();
            let mut structural_type = array.structural_type;
            let mut elements = array.cells();
            for segment in &argument.path {
                let (element, index, length) = fixed_index_step(&types, structural_type, segment)?;
                let length = usize::try_from(length).map_err(|_| malformed())?;
                if elements.len() % length != 0 {
                    return Err(malformed());
                }
                let count = elements.len() / length;
                let start = usize::try_from(index)
                    .map_err(|_| malformed())?
                    .checked_mul(count)
                    .ok_or(malformed())?;
                elements = elements
                    .get(start..start.checked_add(count).ok_or(malformed())?)
                    .ok_or(malformed())?;
                structural_type = element;
            }
            let (qualifications, projected_qualifications) =
                terminal_psi::StructuralPathQualification::select(
                    &array.qualifications,
                    &array.projected_qualifications,
                    &argument.path,
                );
            return Ok(Self::PackedScalars {
                structural_type,
                elements,
                qualifications,
                projected_qualifications,
            });
        }
        resolve_single_structural_argument(
            &execution.structural_types(),
            &execution.structural_values,
            argument,
        )
        .map(Self::Access)
    }

    pub(crate) fn structural_type(&self) -> StructuralTypeId {
        match self {
            Self::Access(value) => value.structural_type,
            Self::PackedScalars {
                structural_type, ..
            } => *structural_type,
        }
    }

    pub(crate) fn replacement_writes(
        &self,
        execution: &TerminalExecution,
        source: &terminal_psi::StructuralArgument,
        destination: semantic_vocabulary::PlaceId,
        destination_path: &[StructuralPathSegment],
    ) -> Result<
        Option<crate::storage::primitive_storage::PrimitiveStorageWrites>,
        TerminalInterpretError,
    > {
        if execution
            .structural_types()
            .scalar_array_leaf_shape(self.structural_type())
            .is_some_and(|(_, count)| count == 0)
        {
            return Ok(None);
        }
        let mut writes = crate::storage::primitive_storage::PrimitiveStorageWrites::default();
        let mut path = destination_path.to_vec();
        let supported =
            self.visit_scalar_leaves(execution, source, |selectors, scalar_type, value| {
                path.truncate(destination_path.len());
                path.extend_from_slice(selectors);
                let (storage, actual, _) =
                    execution.primitive_replacement_access(destination, destination_path, &path)?;
                if actual != scalar_type {
                    return Err(malformed());
                }
                writes.stage(execution, destination, storage, scalar_type, value)
            })?;
        Ok(supported.map(|_| writes))
    }

    pub(crate) fn visit_scalar_leaves(
        &self,
        execution: &TerminalExecution,
        source: &terminal_psi::StructuralArgument,
        mut visit: impl FnMut(
            &[StructuralPathSegment],
            semantic_vocabulary::ScalarType,
            TerminalScalarValue,
        ) -> Result<(), TerminalInterpretError>,
    ) -> Result<Option<semantic_vocabulary::ScalarType>, TerminalInterpretError> {
        let types = execution.structural_types();
        let root = self.structural_type();
        let (scalar_type, count) = match types.declaration(&root)?.shape {
            StructuralTypeShape::PrimitiveScalar(scalar_type) => (scalar_type, 1),
            StructuralTypeShape::FixedArray { .. } => {
                let Some(shape) = types.scalar_array_leaf_shape(root) else {
                    return Ok(None);
                };
                shape
            }
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::ElementView { .. }
            | StructuralTypeShape::Record { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. }
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => return Ok(None),
        };
        if let Self::PackedScalars { elements, .. } = self
            && u64::try_from(elements.len()).ok() != Some(count)
        {
            return Err(malformed());
        }
        let mut dimensions = Vec::new();
        let mut current = root;
        while let StructuralTypeShape::FixedArray {
            element,
            length: terminal_psi::ArrayExtent::Literal(length),
        } = types.declaration(&current)?.shape
        {
            dimensions.push(length);
            current = element;
        }
        let mut path = vec![StructuralPathSegment::FixedIndex(0); dimensions.len()];
        for leaf_ordinal in 0..count {
            let mut remaining = leaf_ordinal;
            for (segment, length) in path.iter_mut().zip(&dimensions).rev() {
                *segment = StructuralPathSegment::FixedIndex(
                    remaining.checked_rem(*length).ok_or(malformed())?,
                );
                remaining = remaining.checked_div(*length).ok_or(malformed())?;
            }
            let value = match self {
                Self::PackedScalars { elements, .. } => elements
                    .get(usize::try_from(leaf_ordinal).map_err(|_| malformed())?)
                    .ok_or(malformed())?
                    .read()?,
                Self::Access(value) => {
                    execution.read_primitive_argument(source, value, &path, scalar_type)?
                }
            };
            if value.scalar_type() != scalar_type || !terminal_scalar_belongs_to_type(&value) {
                return Err(malformed());
            }
            visit(&path, scalar_type, value)?;
        }
        Ok(Some(scalar_type))
    }

    pub(crate) fn memberships(
        &self,
    ) -> (
        &[semantic_vocabulary::StructuralDomainId],
        &[terminal_psi::StructuralPathQualification],
    ) {
        match self {
            Self::Access(value) => (&value.qualifications, &value.projected_qualifications),
            Self::PackedScalars {
                qualifications,
                projected_qualifications,
                ..
            } => (qualifications, projected_qualifications),
        }
    }

    pub(crate) fn append_memberships(
        &self,
        prefix: &[StructuralPathSegment],
        destination: &mut Vec<terminal_psi::StructuralPathQualification>,
    ) {
        let (whole, projected) = self.memberships();
        terminal_psi::StructuralPathQualification::append_under(
            whole,
            projected,
            prefix,
            destination,
        );
    }
}

// Mirror of all identity-keyed tables in `TerminalExecution`, used to stage
// and pre-validate row reservations before appending into live execution state.
pub(crate) struct ConstructorStorage {
    account: Option<build_model::accounting::EvaluationInvocationAccount>,
    original_roots: RuntimeRows<
        StructuralRuntimePlace,
        crate::boundary::effects::original_storage::OriginalStorageAllocation,
    >,
    completed_profiles: RuntimeRows<
        StructuralRuntimePlace,
        crate::storage::provider_storage::profiles::CompletedResourceProfile,
    >,
    provider_descriptors: RuntimeRows<
        StructuralRuntimePlace,
        crate::storage::provider_storage::ProviderStorageBinding,
    >,
    activation_descriptors: RuntimeRows<
        StructuralRuntimePlace,
        crate::storage::byte_sequences::binding::ByteSequenceBinding,
    >,
    host_atoms: RuntimeRows<
        StructuralRuntimePlace,
        crate::storage::structural_storage::HostStructuralPayload,
    >,
    scalars: crate::storage::scalar_storage::ScalarStorageRows<StructuralScalarRuntimeField>,
    bytes: RuntimeRows<
        StructuralByteSequenceRuntimeField,
        crate::storage::byte_sequences::binding::ByteSequenceBinding,
    >,
    views: RuntimeRows<StructuralRuntimePlace, crate::storage::element_views::ElementView>,
    byte_descriptors: RuntimeRows<
        StructuralRuntimePlace,
        crate::storage::byte_sequences::binding::ByteSequenceBinding,
    >,
    references: RuntimeRows<StructuralRuntimePlace, crate::storage::reference::ReferenceReferent>,
    primitives: crate::storage::scalar_storage::ScalarStorageRows<StructuralRuntimePlace>,
    byte_arrays: RuntimeRows<
        StructuralRuntimePlace,
        crate::boundary::structural_inputs::byte_arrays::storage::StructuralByteArrayStorage,
    >,
    array_initialization: crate::storage::scalar_array::initialization::ArrayInitialization,
    owner_writes: Vec<(
        crate::storage::byte_sequences::binding::ByteOwnerHome,
        ByteSequenceView,
    )>,
    package_owner_storage: RuntimeRows<StructuralRuntimePlace, StructuralTypeId>,
    cases: RuntimeRows<
        StructuralRuntimePlace,
        crate::boundary::structural_inputs::case_membership::StructuralCaseContents,
    >,
}

// Proof-carrying wrapper guaranteeing `owner_writes` is empty so `install`
// only appends fresh cells and cannot mutate an existing byte owner in place.
pub(crate) struct DetachedConstructorStorage(ConstructorStorage);

struct ConstructorResidentWrites {
    scalars: crate::storage::scalar_storage::ResidentReplacementWrites<StructuralScalarRuntimeField>,
    primitives: crate::storage::scalar_storage::ResidentReplacementWrites<StructuralRuntimePlace>,
    byte_arrays: Vec<(
StructuralRuntimePlace,
crate::boundary::structural_inputs::byte_arrays::storage::PreparedStructuralByteArrayReplacement,
    )>,
}

impl ConstructorResidentWrites {
    fn commit(self, storage: &mut ConstructorStorage) -> Result<(), TerminalInterpretError> {
        self.scalars.commit(&mut storage.scalars)?;
        self.primitives.commit(&mut storage.primitives)?;
        for (home, replacement) in self.byte_arrays {
            *storage.byte_arrays.get_mut(&home).ok_or(malformed())? = replacement.commit()?;
        }
        Ok(())
    }
}

pub(crate) struct PreparedConstructorReplacement {
    retirement: crate::storage::scalar_array::initialization::ArrayRetirement,
    storage: ConstructorStorage,
    residents: ConstructorResidentWrites,
}

impl PreparedConstructorReplacement {
    pub(crate) fn publish(
        mut self,
        execution: &mut TerminalExecution<'_>,
    ) -> Result<(), TerminalInterpretError> {
        self.residents.commit(&mut self.storage)?;
        execution.prune_subtree(self.retirement)?;
        self.storage.publish(execution)
    }
}

impl DetachedConstructorStorage {
    pub(crate) fn install(
        self,
        execution: &mut TerminalExecution<'_>,
    ) -> Result<(), TerminalInterpretError> {
        self.0.publish_cells(execution)
    }
}

fn relocate_place(
    source: &StructuralRuntimePlace,
    destination: &StructuralRuntimePlace,
    home: &StructuralRuntimePlace,
) -> Option<StructuralRuntimePlace> {
    if home.opaque_identity != source.opaque_identity || !home.path.starts_with(&source.path) {
        return None;
    }
    let suffix = &home.path[source.path.len()..];
    let mut path = Vec::with_capacity(destination.path.len() + suffix.len());
    path.extend_from_slice(&destination.path);
    path.extend_from_slice(suffix);
    Some(StructuralRuntimePlace {
        opaque_identity: destination.opaque_identity,
        path,
    })
}

fn relocate_descriptor_home(
    descriptor: &TerminalStructuralValue,
    target: &StructuralRuntimePlace,
) -> TerminalStructuralValue {
    let mut relocated = descriptor.clone();
    relocated.opaque_identity = target.opaque_identity;
    relocated.path = target.path.clone();
    relocated
}

fn is_immutable_byte_binding(
    binding: &crate::storage::byte_sequences::binding::ByteSequenceBinding,
) -> bool {
    matches!(
        binding,
        crate::storage::byte_sequences::binding::ByteSequenceBinding::Immutable(_)
            | crate::storage::byte_sequences::binding::ByteSequenceBinding::Representation(_)
    )
}

fn insert_unique<K: Ord, V>(
    rows: &mut RuntimeRows<K, V>,
    key: K,
    value: V,
) -> Result<(), TerminalInterpretError> {
    if rows.insert(key, value)?.is_some() {
        return Err(malformed());
    }
    Ok(())
}

// Single source of truth pairing every `ConstructorStorage` staging table with
// its live `TerminalExecution` counterpart so replace, measure, validate, and
// append cannot silently drift out of sync.
macro_rules! for_constructor_tables {
    (@fields $mode:tt $($arg:tt)*) => {
        for_constructor_tables!($mode $($arg)*;
            (original_roots, original_storage_roots),
            (completed_profiles, provider_storage.completed_profiles),
            (provider_descriptors, provider_storage.descriptors),
            (activation_descriptors, activation_storage.claim_descriptors),
            (host_atoms, structural_host_atoms),
            (scalars, structural_scalar_fields),
            (bytes, structural_byte_sequence_fields),
            (views, structural_element_view_fields),
            (byte_descriptors, structural_byte_descriptors),
            (references, reference_referents),
            (primitives, structural_primitive_storage),
            (byte_arrays, structural_byte_storage),
            (array_initialization.rows, array_initialization.rows),
            (cases, structural_cases),
            (package_owner_storage, package_owner_storage),
        )
    };
    (@validate $self:expr, $exec:expr; $(($($l:ident).+, $($r:ident).+),)*) => {{
        $( if !$self.$($l).+.is_empty() { $exec.$($r).+.validate_append(&$self.$($l).+)?; } )*
    }};
    (@append $self:expr, $exec:expr; $(($($l:ident).+, $($r:ident).+),)*) => {{
        $( if !$self.$($l).+.is_empty() { $exec.$($r).+.append(&mut $self.$($l).+)?; } )*
    }};
}

impl ConstructorStorage {
    pub(crate) fn bind_overlay_subtree(
        &mut self,
        execution: &TerminalExecution,
        root: &TerminalStructuralValue,
    ) -> Result<(), TerminalInterpretError> {
        self.scalars.bind_overlay_subtree(execution, root)
    }

    pub(crate) fn publish_construction(
        mut self,
        execution: &mut TerminalExecution<'_>,
        result: &terminal_psi::StructuralOperationResult,
        value: TerminalStructuralValue,
        operands: &[(
            &terminal_psi::StructuralArgument,
            Vec<StructuralPathSegment>,
        )],
        mut frontier: Option<crate::SortedIdSet<terminal_psi::StructuralAffineDiscard>>,
        consumed: &[terminal_psi::StructuralArgument],
        constructor_fields: Option<(
            Option<semantic_vocabulary::StructuralCaseId>,
            &[terminal_psi::RecordFieldInitializer],
        )>,
    ) -> Result<(), TerminalInterpretError> {
        self.bind_overlay_subtree(execution, &value)?;
        let has_uninitialized = match constructor_fields {
            None => false,
            Some((_, fields)) => fields
                .iter()
                .any(|field| matches!(field.value, terminal_psi::RecordFieldValue::Uninitialized)),
        };
        if result.claims.is_empty()
            && execution.live_claims.is_empty()
            && frontier.is_none()
            && consumed.is_empty()
            && result.multiplicity == terminal_psi::StructuralMultiplicity::Affine
            && !has_uninitialized
            && crate::engine::custody::frontier_place_range(
                &execution.live_affine_frontier,
                result.place,
            )
            .is_empty()
        {
            self.publish(execution)?;
            let affine_discard =
                crate::engine::custody::whole_path_discard(result.place, result.structural_type);
            execution.structural_values.insert(result.place, value)?;
            execution.live_affine_frontier.insert(affine_discard);
            return Ok(());
        }
        let claims = if result.claims.is_empty()
            && execution.live_claims.is_empty()
            && result.multiplicity != terminal_psi::StructuralMultiplicity::Affine
        {
            None
        } else {
            let frontier_mut =
                frontier.get_or_insert_with(|| execution.live_affine_frontier.clone());
            let staged_claims = execution.stage_constructor_claims(
                super::ResultClaimOrigin::Construction,
                result,
                operands,
                frontier_mut,
                &|current| self.case_at_projection(execution, &value, &current.path),
            )?;
            if result.multiplicity == terminal_psi::StructuralMultiplicity::Affine
                && let Some(constructor) = constructor_fields
            {
                crate::engine::custody::exclude_uninitialized_fields(
                    &execution.structural_types(),
                    frontier_mut,
                    &terminal_psi::StructuralAffineDiscard {
                        place: result.place,
                        path: vec![],
                        structural_type: result.structural_type,
                    },
                    constructor,
                    &|current| self.case_at_projection(execution, &value, &current.path),
                )?;
            }
            Some(staged_claims)
        };
        let retirement =
            execution.prepare_constructor_operands_optional(frontier, consumed, claims)?;
        self.publish(execution)?;
        execution.structural_values.insert(result.place, value)?;
        retirement.commit(execution)
    }

    pub(crate) fn retain_storage(
        &self,
        retained: &mut crate::storage::structural_storage::StorageLoans,
    ) {
        for reference in self.references.values() {
            retained.reference(reference);
        }
        for view in self.views.values() {
            view.retain_storage(retained);
        }
        for binding in self
            .bytes
            .values()
            .chain(self.byte_descriptors.values())
            .chain(self.activation_descriptors.values())
        {
            retained.byte_binding(binding);
        }
    }

    pub(crate) fn new(
        account: Option<&build_model::accounting::EvaluationInvocationAccount>,
    ) -> Self {
        Self {
            account: account.cloned(),
            original_roots: RuntimeRows::new_detached(),
            completed_profiles: RuntimeRows::new_detached(),
            provider_descriptors: RuntimeRows::new_detached(),
            activation_descriptors: RuntimeRows::new_detached(),
            host_atoms: RuntimeRows::new_detached(),
            scalars: crate::storage::scalar_storage::ScalarStorageRows::new_detached(),
            bytes: RuntimeRows::new_detached(),
            views: RuntimeRows::new_detached(),
            byte_descriptors: RuntimeRows::new_detached(),
            references: RuntimeRows::new_detached(),
            primitives: crate::storage::scalar_storage::ScalarStorageRows::new_detached(),
            byte_arrays: RuntimeRows::new_detached(),
            array_initialization:
                crate::storage::scalar_array::initialization::ArrayInitialization::new_detached(),
            owner_writes: Vec::new(),
            cases: RuntimeRows::new_detached(),
            package_owner_storage: RuntimeRows::new_detached(),
        }
    }

    pub(super) fn stage_package_owner(
        &mut self,
        home: StructuralRuntimePlace,
        structural_type: StructuralTypeId,
    ) -> Result<(), TerminalInterpretError> {
        if !self.package_owner_storage.contains_key(&home) {
            self.package_owner_storage
                .attach_account(self.account.as_ref());
            self.package_owner_storage.insert(home, structural_type)?;
        }
        Ok(())
    }

    pub(crate) fn into_detached(
        self,
    ) -> Result<DetachedConstructorStorage, TerminalInterpretError> {
        if !self.owner_writes.is_empty() {
            return Err(
                crate::boundary::errors::TerminalInterpretError::ContentTransformationMismatch(
                    "detached value unexpectedly writes through an existing owner",
                ),
            );
        }
        Ok(DetachedConstructorStorage(self))
    }
    pub(crate) fn validate_projected_memberships<'r>(
        &self,
        execution: &TerminalExecution,
        root: &TerminalStructuralValue,
        required: impl IntoIterator<Item = &'r terminal_psi::StructuralPathQualification>,
    ) -> Result<(), TerminalInterpretError> {
        let types = execution.structural_types();
        for row in required {
            let active = crate::boundary::structural_inputs::case_membership::case_projection_with_checked_membership_is_active(
                &types,
                root.structural_type,
                &row.path,
                &|prefix| self.projected_membership_case(execution, root, prefix),
            )?;
            if active && !root.projected_qualifications.contains(row) {
                return Err(malformed());
            }
        }
        Ok(())
    }

    fn projected_membership_case(
        &self,
        execution: &TerminalExecution,
        root: &TerminalStructuralValue,
        path: &[StructuralPathSegment],
    ) -> Result<Option<semantic_vocabulary::StructuralCaseId>, TerminalInterpretError> {
        let Some(hop) = path
            .iter()
            .position(|step| *step == StructuralPathSegment::Referent)
        else {
            return Ok(self.case_at_projection(execution, root, path));
        };

        // The staged record owns the reference descriptor, but the tag
        // belongs to the backing it captured. Never publish just to read it.
        let types = execution.structural_types();
        let descriptor =
            crate::engine::custody::project_structural_value(&types, root, &path[..hop])?;
        let captured = self
            .references
            .get(&StructuralRuntimePlace::from(&descriptor))
            .ok_or_else(malformed)?;
        let carrier = execution.resolve_staged_case_carrier(&descriptor, captured, &path[hop..])?;
        Ok(execution.stored_case_at_value(&carrier, &[]))
    }

    pub(crate) fn case_at_projection(
        &self,
        execution: &TerminalExecution,
        root: &TerminalStructuralValue,
        path: &[StructuralPathSegment],
    ) -> Option<semantic_vocabulary::StructuralCaseId> {
        crate::boundary::structural_inputs::case_membership::stored_case_at_projection(
            &execution.structural_types(),
            root,
            self.cases.as_map(),
            path,
        )
    }

    pub(crate) fn stage_byte_field(
        &mut self,
        destination: StructuralByteSequenceRuntimeField,
        bytes: crate::storage::byte_sequences::binding::ByteSequenceBinding,
    ) -> Result<(), TerminalInterpretError> {
        self.bytes.attach_account(self.account.as_ref());
        self.bytes.insert(destination, bytes)?;
        Ok(())
    }

    /// Guest data can carry this identity only by moving an issued owner.
    pub(crate) fn stage_activation_owner(
        &mut self,
        home: StructuralRuntimePlace,
        token: u64,
    ) -> Result<(), TerminalInterpretError> {
        self.host_atoms.attach_account(self.account.as_ref());
        insert_unique(
            &mut self.host_atoms,
            home,
            crate::storage::structural_storage::HostStructuralPayload::Activation(token),
        )
    }

    pub(crate) fn stage_opaque_host_atom(
        &mut self,
        home: StructuralRuntimePlace,
        identity: u64,
    ) -> Result<(), TerminalInterpretError> {
        self.host_atoms.attach_account(self.account.as_ref());
        insert_unique(
            &mut self.host_atoms,
            home,
            crate::storage::structural_storage::HostStructuralPayload::Opaque(identity),
        )
    }

    pub(crate) fn stage_byte_descriptor(
        &mut self,
        destination: StructuralRuntimePlace,
        bytes: crate::storage::byte_sequences::binding::ByteSequenceBinding,
    ) -> Result<(), TerminalInterpretError> {
        self.byte_descriptors.attach_account(self.account.as_ref());
        insert_unique(&mut self.byte_descriptors, destination, bytes)
    }

    pub(crate) fn stage_element_view(
        &mut self,
        destination: StructuralRuntimePlace,
        view: crate::storage::element_views::ElementView,
    ) -> Result<(), TerminalInterpretError> {
        self.views.attach_account(self.account.as_ref());
        insert_unique(&mut self.views, destination, view)
    }

    pub(crate) fn stage_reference(
        &mut self,
        destination: StructuralRuntimePlace,
        referent: crate::storage::reference::ReferenceReferent,
    ) -> Result<(), TerminalInterpretError> {
        self.references.attach_account(self.account.as_ref());
        insert_unique(&mut self.references, destination, referent)
    }

    pub(crate) fn stage_byte_array(
        &mut self,
        destination: StructuralRuntimePlace,
        structural_type: StructuralTypeId,
        bytes: crate::storage::byte_sequences::storage::ByteSequenceStorage,
    ) -> Result<(), TerminalInterpretError> {
        self.primitives.retain(|home, _| {
            home.opaque_identity != destination.opaque_identity
                || !home.path.starts_with(&destination.path)
        });
        let account = bytes.account().cloned();
        self.byte_arrays.attach_account(self.account.as_ref());
        self.byte_arrays.insert(
    destination,
    crate::boundary::structural_inputs::byte_arrays::storage::StructuralByteArrayStorage::new(
        structural_type,
        ByteSequenceView::new(bytes),
        account.as_ref(),
    ),
)?;
        Ok(())
    }
    pub(crate) fn retain_replacement_subtree(
        &mut self,
        execution: &TerminalExecution,
        root: &StructuralRuntimePlace,
    ) -> Result<(), TerminalInterpretError> {
        self.stage_subtree(execution, root, root, true)
    }

    pub(crate) fn retain_byte_field(
        &mut self,
        execution: &TerminalExecution,
        parent: &StructuralRuntimePlace,
        field: semantic_vocabulary::StructuralFieldId,
        namespace: crate::boundary::values::StructuralFieldNamespace,
    ) -> Result<(), TerminalInterpretError> {
        let cell = StructuralByteSequenceRuntimeField {
            parent: parent.clone(),
            namespace,
            field,
        };
        let bytes = execution.structural_byte_sequence_fields.require(&cell)?;
        self.bytes.attach_account(self.account.as_ref());
        self.bytes.insert(cell, bytes.clone())?;
        Ok(())
    }

    pub(crate) fn stage_case(
        &mut self,
        destination: StructuralRuntimePlace,
        structural_type: StructuralTypeId,
        case: semantic_vocabulary::StructuralCaseId,
    ) -> Result<(), TerminalInterpretError> {
        self.cases.attach_account(self.account.as_ref());
        self.cases.insert(
            destination,
            crate::boundary::structural_inputs::case_membership::StructuralCaseContents {
                structural_type,
                case,
            },
        )?;
        Ok(())
    }

    pub(crate) fn install_resident_scalar(
        &mut self,
        destination: &crate::storage::primitive_storage::PrimitiveStorageEndpoint,
        resident: crate::storage::scalar_storage::ScalarCell,
        account: Option<&build_model::accounting::EvaluationInvocationAccount>,
    ) -> Result<(), TerminalInterpretError> {
        use crate::storage::primitive_storage::PrimitiveStorageEndpoint;
        match destination {
            PrimitiveStorageEndpoint::Scalar(home) => {
                if let Some(previous) = self.primitives.get(home) {
                    if previous.read()? != resident.read()? {
                        return Err(malformed());
                    }
                    self.primitives.insert_cell(home.clone(), resident)?;
                } else {
                    let mut parent = home.clone();
                    let Some(StructuralPathSegment::FixedIndex(index)) = parent.path.pop() else {
                        return Err(malformed());
                    };
                    let array = self.byte_arrays.get_mut(&parent).ok_or(malformed())?;
                    let index = usize::try_from(index).map_err(|_| malformed())?;
                    array.prepare_resident_install(index, &resident, account)?;
                    array.install_resident(index, resident)?;
                }
            }
            PrimitiveStorageEndpoint::ScalarField(field) => {
                if self.scalars.get(field).ok_or(malformed())?.read()? != resident.read()? {
                    return Err(malformed());
                }
                self.scalars.insert_cell(field.clone(), resident)?;
            }
            PrimitiveStorageEndpoint::CaseTagByte { .. }
            | PrimitiveStorageEndpoint::RepresentationByte(_)
            | PrimitiveStorageEndpoint::Projection { .. }
            | PrimitiveStorageEndpoint::ArrayElement { .. }
            | PrimitiveStorageEndpoint::OwnedArrayElement { .. }
            | PrimitiveStorageEndpoint::ViewByte { .. } => return Err(malformed()),
        }
        Ok(())
    }

    pub(crate) fn stage_scalar_endpoint(
        &mut self,
        destination: &crate::storage::primitive_storage::PrimitiveStorageEndpoint,
        value: TerminalScalarValue,
    ) -> Result<(), TerminalInterpretError> {
        match destination {
            crate::storage::primitive_storage::PrimitiveStorageEndpoint::Scalar(home) => {
                self.primitives.attach_account(self.account.as_ref());
                self.primitives.insert(home.clone(), value)?;
            }
            crate::storage::primitive_storage::PrimitiveStorageEndpoint::ScalarField(field) => {
                self.scalars.attach_account(self.account.as_ref());
                self.scalars.insert(field.clone(), value)?;
            }
            crate::storage::primitive_storage::PrimitiveStorageEndpoint::CaseTagByte { .. }
            | crate::storage::primitive_storage::PrimitiveStorageEndpoint::RepresentationByte(_)
            | crate::storage::primitive_storage::PrimitiveStorageEndpoint::Projection { .. }
            | crate::storage::primitive_storage::PrimitiveStorageEndpoint::ArrayElement {
                ..
            }
            | crate::storage::primitive_storage::PrimitiveStorageEndpoint::OwnedArrayElement {
                ..
            }
            | crate::storage::primitive_storage::PrimitiveStorageEndpoint::ViewByte { .. } => {
                return Err(malformed());
            }
        }
        Ok(())
    }

    pub(crate) fn stage_batched_contents(
        &mut self,
        scalars: Vec<(
            StructuralScalarRuntimeField,
            crate::storage::scalar_storage::ScalarCell,
        )>,
        primitives: Vec<(
            StructuralRuntimePlace,
            crate::storage::scalar_storage::ScalarCell,
        )>,
        cases: Vec<(
            StructuralRuntimePlace,
            crate::boundary::structural_inputs::case_membership::StructuralCaseContents,
        )>,
    ) -> Result<(), TerminalInterpretError> {
        if !scalars.is_empty() {
            self.scalars.attach_account(self.account.as_ref());
            self.scalars.extend_cells_batch(scalars)?;
        }
        if !primitives.is_empty() {
            self.primitives.attach_account(self.account.as_ref());
            self.primitives.extend_cells_batch(primitives)?;
        }
        if !cases.is_empty() {
            self.cases.attach_account(self.account.as_ref());
            self.cases.extend_batch(cases)?;
        }
        Ok(())
    }
    pub(crate) fn stage_atomic_field(
        &mut self,
        execution: &TerminalExecution<'_>,
        declaration: &terminal_psi::StructuralFieldDeclaration,
        argument: &terminal_psi::StructuralArgument,
        child: &ConstructorValue<'_>,
        destination: StructuralScalarRuntimeField,
        transfers_custody: bool,
    ) -> Result<(), TerminalInterpretError> {
        use crate::storage::primitive_storage::{
            PrimitiveStorageEndpoint, scalar_field_projection,
        };

        let expected = terminal_semantics::StructuralDeclarations::inline_carrier(
            &execution.structural_types(),
            declaration,
        )
        .ok_or(malformed())?;
        if !transfers_custody
            || argument.access != terminal_psi::StructuralAccess::Owned
            || child.structural_type() != expected.id
            || !matches!(expected.shape, StructuralTypeShape::AtomicCell(_))
        {
            return Err(malformed());
        }
        let (prefix, endpoint) =
            scalar_field_projection(&argument.path).unwrap_or((&argument.path, &[]));
        let (parent, view) = execution.resolve_live_view_projection(
            argument.place,
            prefix,
            terminal_psi::StructuralAccess::Owned,
        )?;
        let (source, scalar) = execution.atomic_cell_storage(&parent, view, endpoint)?;
        let resident =
            execution.read_primitive_storage(argument.place, source, scalar, scalar, false)?;
        if !resident.satisfies_field(&declaration.field_type) {
            return Err(malformed());
        }
        self.stage_scalar_endpoint(
            &PrimitiveStorageEndpoint::ScalarField(destination),
            resident,
        )
    }

    pub(crate) fn stage(
        &mut self,
        execution: &TerminalExecution,
        argument: &terminal_psi::StructuralArgument,
        child: &ConstructorValue<'_>,
        destination: &StructuralRuntimePlace,
        transfers_custody: bool,
    ) -> Result<(), TerminalInterpretError> {
        match child {
            ConstructorValue::Access(value) => {
                self.stage_access(execution, argument, value, destination, transfers_custody)
            }
            ConstructorValue::PackedScalars {
                structural_type,
                elements,
                ..
            } => {
                if transfers_custody {
                    return Err(malformed());
                }
                let types = execution.structural_types();
                if let Some(declaration) = types.get(structural_type)
                    && let StructuralTypeShape::FixedArray {
                        element,
                        length: terminal_psi::ArrayExtent::Literal(length),
                    } = declaration.shape
                    && u64::try_from(elements.len()).ok() == Some(length)
                    && length > 0
                    && types.get(&element).is_some_and(|row| {
                        matches!(
                            row.shape,
                            StructuralTypeShape::PrimitiveScalar(
                                semantic_vocabulary::ScalarType::Integer(carrier)
                            ) if carrier.bits() == Some(8)
                                && !carrier.is_address()
                                && carrier.sign() == semantic_vocabulary::IntegerSign::Unsigned
                        )
                    })
                {
                    let byte_type = semantic_vocabulary::IntegerType::new(
                        semantic_vocabulary::IntegerSign::Unsigned,
                        8,
                    )
                    .map_err(|_| malformed())?;
                    let expected_scalar = semantic_vocabulary::ScalarType::Integer(byte_type);
                    let values = elements.iter().map(|cell| {
                        let (scalar_type, value) = match cell {
                            crate::storage::scalar_storage::ScalarCell::Local(
                                TerminalScalarValue::Integer { scalar_type, value },
                            ) => (*scalar_type, *value),
                            crate::storage::scalar_storage::ScalarCell::Local(_)
                            | crate::storage::scalar_storage::ScalarCell::Resident { .. } => {
                                let read_value = cell.read()?;
                                let TerminalScalarValue::Integer { scalar_type, value } =
                                    read_value
                                else {
                                    return Err(malformed());
                                };
                                (scalar_type, value)
                            }
                        };
                        if semantic_vocabulary::ScalarType::Integer(scalar_type) != expected_scalar
                        {
                            return Err(malformed());
                        }
                        let semantic_vocabulary::IntegerValue::Unsigned(byte) = value else {
                            return Err(malformed());
                        };
                        u8::try_from(byte).map_err(|_| malformed())
                    });
                    let bytes = ByteSequenceStorage::from_values(
                        elements.len(),
                        values,
                        execution.account.as_ref(),
                    )?;
                    self.byte_arrays.attach_account(self.account.as_ref());
                    self.byte_arrays.insert(
                        destination.clone(),
                        crate::boundary::structural_inputs::byte_arrays::storage::StructuralByteArrayStorage::new(
                            *structural_type,
                            ByteSequenceView::new(bytes),
                            execution.account.as_ref(),
                        ),
                    )?;
                    return Ok(());
                }
                let values = elements
                    .iter()
                    .map(crate::storage::scalar_storage::ScalarCell::read)
                    .collect::<Result<Vec<_>, _>>()?;
                self.stage_array(execution, *structural_type, &values, destination)
            }
        }
    }

    pub(crate) fn stage_zeroed_elements(
        &mut self,
        home: StructuralRuntimePlace,
        array_type: StructuralTypeId,
    ) -> Result<(), TerminalInterpretError> {
        self.array_initialization
            .attach_account(self.account.as_ref());
        self.array_initialization
            .establish_zeroed_elements(home, array_type)
    }

    pub(crate) fn stage_array(
        &mut self,
        execution: &TerminalExecution,
        structural_type: StructuralTypeId,
        elements: &[TerminalScalarValue],
        destination: &StructuralRuntimePlace,
    ) -> Result<(), TerminalInterpretError> {
        self.stage_array_from(execution, structural_type, elements, destination, Ok)
    }

    // Read scalar leaves from the caller's slice, including boundary values
    // whose scalar payloads are interleaved with paths and storage metadata.
    pub(crate) fn stage_array_from<'a, T>(
        &mut self,
        execution: &TerminalExecution,
        structural_type: StructuralTypeId,
        elements: &'a [T],
        destination: &StructuralRuntimePlace,
        read_scalar: impl Fn(&'a T) -> Result<&'a TerminalScalarValue, TerminalInterpretError> + Copy,
    ) -> Result<(), TerminalInterpretError> {
        let declaration = execution.structural_declaration(structural_type)?;
        match declaration.shape {
            StructuralTypeShape::PrimitiveScalar(scalar_type) => {
                let [value] = elements else {
                    return Err(malformed());
                };
                let value = read_scalar(value)?;
                if value.scalar_type() != scalar_type || !terminal_scalar_belongs_to_type(value) {
                    return Err(malformed());
                }
                self.primitives.attach_account(self.account.as_ref());
                self.primitives.insert(destination.clone(), value.clone())?;
            }
            StructuralTypeShape::FixedArray {
                element,
                length: terminal_psi::ArrayExtent::Literal(length),
            } => {
                let types = execution.structural_types();
                let (scalar_type, leaf_count) = types
                    .scalar_array_leaf_shape(structural_type)
                    .ok_or(malformed())?;
                if u64::try_from(elements.len()).ok() != Some(leaf_count) {
                    return Err(malformed());
                }
                if leaf_count == 0 {
                    self.array_initialization
                        .attach_account(self.account.as_ref());
                    self.array_initialization.establish(
                        &types,
                        destination.clone(),
                        structural_type,
                    )?;
                    return Ok(());
                }
                let element_is_scalar = matches!(
                    types.get(&element).map(|row| &row.shape),
                    Some(StructuralTypeShape::PrimitiveScalar(_))
                );
                if element_is_scalar
                    && matches!(scalar_type, semantic_vocabulary::ScalarType::Integer(carrier)
                if carrier.bits() == Some(8) && !carrier.is_address()
                    && carrier.sign() == semantic_vocabulary::IntegerSign::Unsigned)
                {
                    let values = elements.iter().map(|element| {
                        let value = read_scalar(element)?;
                        if value.scalar_type() != scalar_type {
                            return Err(malformed());
                        }
                        let TerminalScalarValue::Integer {
                            value: semantic_vocabulary::IntegerValue::Unsigned(byte),
                            ..
                        } = value
                        else {
                            return Err(malformed());
                        };
                        u8::try_from(*byte).map_err(|_| malformed())
                    });
                    let bytes = ByteSequenceStorage::from_values(
                        elements.len(),
                        values,
                        execution.account.as_ref(),
                    )?;
                    self.byte_arrays.attach_account(self.account.as_ref());
                    self.byte_arrays
                .insert(destination.clone(), crate::boundary::structural_inputs::byte_arrays::storage::StructuralByteArrayStorage::new(structural_type, ByteSequenceView::new(bytes), execution.account.as_ref()))?;
                } else {
                    let element_count = if element_is_scalar {
                        1
                    } else {
                        types.scalar_array_leaf_shape(element).ok_or(malformed())?.1
                    };
                    let mut home_path = Vec::with_capacity(destination.path.len() + 1);
                    home_path.extend_from_slice(&destination.path);
                    home_path.push(StructuralPathSegment::FixedIndex(0));
                    let mut home = StructuralRuntimePlace {
                        opaque_identity: destination.opaque_identity,
                        path: home_path,
                    };
                    for element_index in 0..length {
                        let start = usize::try_from(
                            element_index
                                .checked_mul(element_count)
                                .ok_or(malformed())?,
                        )
                        .map_err(|_| malformed())?;
                        let end = start
                            .checked_add(usize::try_from(element_count).map_err(|_| malformed())?)
                            .ok_or(malformed())?;
                        *home.path.last_mut().expect("pushed element index") =
                            StructuralPathSegment::FixedIndex(element_index);
                        self.stage_array_from(
                            execution,
                            element,
                            elements.get(start..end).ok_or(malformed())?,
                            &home,
                            read_scalar,
                        )?;
                    }
                }
            }
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::ElementView { .. }
            | StructuralTypeShape::Record { .. }
            | StructuralTypeShape::FixedArray { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. }
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => return Err(malformed()),
        }
        Ok(())
    }

    fn stage_access(
        &mut self,
        execution: &TerminalExecution,
        argument: &terminal_psi::StructuralArgument,
        child: &TerminalStructuralValue,
        destination: &StructuralRuntimePlace,
        transfers_custody: bool,
    ) -> Result<(), TerminalInterpretError> {
        let types = execution.structural_types();
        let declaration = types.get(&child.structural_type);
        if declaration.is_some_and(|row| row.owns_linear_claim && row.shape.is_borrowed_byte_view())
        {
            let binding = execution.byte_descriptor_binding(argument, child)?;
            if !transfers_custody || !execution.is_live_activation_descriptor(&binding, child) {
                return Err(malformed());
            }
            self.activation_descriptors
                .attach_account(self.account.as_ref());
            self.activation_descriptors.insert(
                destination.clone(),
                binding.with_descriptor_home(relocate_descriptor_home(child, destination)),
            )?;
            return Ok(());
        }

        if let Some(declaration) = declaration
            && declaration.shape.is_borrowed_byte_carrier()
        {
            let shared = declaration.shape.is_shared_readable_byte_view();
            if !transfers_custody && !shared {
                return Err(malformed());
            }
            let binding = if shared {
                execution.shared_byte_descriptor_binding(argument, child)?
            } else {
                execution.byte_descriptor_binding(argument, child)?
            };
            self.byte_descriptors.attach_account(self.account.as_ref());
            self.byte_descriptors.insert(
                destination.clone(),
                binding.with_descriptor_home(relocate_descriptor_home(child, destination)),
            )?;
            return Ok(());
        }

        let child_place = StructuralRuntimePlace::from(child);
        if declaration
            .is_some_and(|row| matches!(row.shape, StructuralTypeShape::ElementView { .. }))
        {
            let view = execution.element_view_argument(argument, child)?;
            // Indexed descriptor storage is relocated once by the
            // shared subtree walk below. A root/frame binding lives in
            // another table, so capture that binding here instead.
            if !execution
                .structural_element_view_fields
                .contains_key(&child_place)
            {
                self.views.attach_account(self.account.as_ref());
                self.views.insert(
                    destination.clone(),
                    view.relocated_descriptor(&child_place, destination)?,
                )?;
            }
        }
        if declaration.is_some_and(|row| row.shape.is_bounded_owned_byte_sequence()) {
            let source = terminal_psi::StructuralArgument {
                access: terminal_psi::StructuralAccess::SharedBorrow,
                ..argument.clone()
            };
            let (_, bytes) = execution.bounded_owner_snapshot(&source)?;
            match execution.captured_byte_owner_binding_at(destination, child.structural_type) {
                Some(
                    crate::storage::byte_sequences::binding::ByteSequenceBinding::MutableField {
                        field,
                        ..
                    },
                ) => {
                    self.bytes.attach_account(self.account.as_ref());
                    self.bytes.insert(
                        field.clone(),
                        crate::storage::byte_sequences::binding::ByteSequenceBinding::Immutable(
                            bytes.owned_snapshot(),
                        ),
                    )?;
                }
                Some(
                    crate::storage::byte_sequences::binding::ByteSequenceBinding::MutableOwner {
                        home,
                        ..
                    },
                ) => {
                    execution.byte_owner_bytes(home)?;
                    self.owner_writes
                        .push((home.clone(), bytes.owned_snapshot()));
                }
                Some(_) => return Err(malformed()),
                None => {
                    self.byte_arrays.attach_account(self.account.as_ref());
                    self.byte_arrays.insert(
                        destination.clone(),
                        crate::boundary::structural_inputs::byte_arrays::storage::StructuralByteArrayStorage::new(
                            child.structural_type,
                            bytes.owned_snapshot(),
                            execution.account.as_ref(),
                        ),
                    )?;
                }
            }
        }
        if let [StructuralPathSegment::FixedIndex(index), suffix @ ..] = argument.path.as_slice()
            && let Some(view) = execution.element_view_values.get(&argument.place)
            && view.is_representation()
        {
            let index = usize::try_from(*index).map_err(|_| malformed())?;
            for leaf in execution.representation_element_leaves(view, index)? {
                let (path, scalar) = leaf?;
                let Some(relative) = path.strip_prefix(suffix) else {
                    continue;
                };
                let mut full_path = Vec::with_capacity(destination.path.len() + relative.len());
                full_path.extend_from_slice(&destination.path);
                full_path.extend_from_slice(relative);
                let mut home = StructuralRuntimePlace {
                    opaque_identity: destination.opaque_identity,
                    path: full_path,
                };
                let endpoint = if let Some(field) = terminal_semantics::runtime_structural_field(
                    types,
                    child.structural_type,
                    relative,
                ) && field.field_type.scalar_type().is_some()
                {
                    if !scalar.satisfies_field(&field.field_type) {
                        return Err(malformed());
                    }
                    home.path.pop();
                    crate::storage::primitive_storage::PrimitiveStorageEndpoint::ScalarField(
                        StructuralScalarRuntimeField::member(home, field.id),
                    )
                } else {
                    crate::storage::primitive_storage::PrimitiveStorageEndpoint::Scalar(home)
                };
                self.stage_scalar_endpoint(&endpoint, scalar)?;
            }
            return Ok(());
        }
        if let Ok(projection) = execution.resolve_live_storage_projection(
            argument.place,
            &argument.path,
            terminal_psi::StructuralAccess::SharedBorrow,
        ) && let Some(region) = &projection.byte_region
        {
            let bytes = execution.read_reference_byte_region_bytes(region)?;
            crate::memory::providers::value_image::decoding::restore_structure_into(
                execution,
                None,
                child.structural_type,
                &bytes,
                destination.clone(),
                self,
            )?;
            return Ok(());
        }
        self.stage_subtree(execution, &child_place, destination, transfers_custody)
    }

    pub(crate) fn stage_subtree(
        &mut self,
        execution: &TerminalExecution,
        source: &StructuralRuntimePlace,
        destination: &StructuralRuntimePlace,
        transfers_custody: bool,
    ) -> Result<(), TerminalInterpretError> {
        macro_rules! relocate_cells {
            ($table:expr, |$home:ident, $val:ident, $target:ident| $body:block) => {
                if !$table.is_empty() {
                    for ($home, $val) in crate::storage::structural_storage::cells(&$table, source)
                    {
                        if let Some($target) = relocate_place(source, destination, $home) {
                            $body
                        }
                    }
                }
            };
            (@field $table:expr, |$field:ident, $val:ident, $parent:ident| $body:block) => {
                if !$table.is_empty() {
                    for ($field, $val) in crate::storage::structural_storage::cells(&$table, source)
                    {
                        if let Some($parent) = relocate_place(source, destination, &$field.parent) {
                            $body
                        }
                    }
                }
            };
        }
        if transfers_custody {
            relocate_cells!(execution.original_storage_roots, |_h, original, target| {
                self.original_roots.attach_account(self.account.as_ref());
                self.original_roots.insert(target, *original)?;
            });
            relocate_cells!(
                execution.provider_storage.completed_profiles,
                |_h, profile, target| {
                    self.completed_profiles
                        .attach_account(self.account.as_ref());
                    self.completed_profiles.insert(target, profile.clone())?;
                }
            );
        }
        relocate_cells!(
            execution.provider_storage.descriptors,
            |home, binding, target| {
                if !transfers_custody || !execution.is_live_provider_descriptor(home, binding) {
                    return Err(
                    crate::boundary::errors::TerminalInterpretError::ContentTransformationMismatch(
                        "provider storage transport requires owned custody and live backing",
                    ),
                );
                }
                self.provider_descriptors
                    .attach_account(self.account.as_ref());
                self.provider_descriptors.insert(target, *binding)?;
            }
        );
        relocate_cells!(
            execution.activation_storage.claim_descriptors,
            |_h, binding, target| {
                let old = binding.descriptor_home().ok_or(malformed())?;
                if !transfers_custody || !execution.is_live_activation_descriptor(binding, old) {
                    return Err(malformed());
                }
                let descriptor = relocate_descriptor_home(old, &target);
                self.activation_descriptors
                    .attach_account(self.account.as_ref());
                self.activation_descriptors
                    .insert(target, binding.clone().with_descriptor_home(descriptor))?;
            }
        );
        relocate_cells!(
            execution.structural_byte_descriptors,
            |home, binding, target| {
                if !transfers_custody && !is_immutable_byte_binding(binding) {
                    return Err(malformed());
                }
                if !transfers_custody && target.path.is_empty() {
                    continue;
                }
                self.byte_descriptors.attach_account(self.account.as_ref());
                self.byte_descriptors
                    .insert(target.clone(), binding.relocated_descriptor(home, &target)?)?;
            }
        );
        relocate_cells!(
            execution.structural_element_view_fields,
            |home, descriptor, target| {
                self.views.attach_account(self.account.as_ref());
                self.views.insert(
                    target.clone(),
                    descriptor.relocated_descriptor(home, &target)?,
                )?;
            }
        );
        relocate_cells!(execution.reference_referents, |home, referent, target| {
            if !transfers_custody {
                let carrier_type = execution.actual_storage_type_from_owner(home)?;
                if !execution
                    .structural_types()
                    .get(&carrier_type)
                    .is_some_and(|declaration| {
                        matches!(
                            declaration.shape,
                            StructuralTypeShape::Reference {
                                access: terminal_psi::StructuralAccess::SharedBorrow,
                                ..
                            }
                        )
                    })
                {
                    return Err(malformed());
                }
            }
            self.references.attach_account(self.account.as_ref());
            self.references.insert(target, referent.clone())?;
        });
        let mut copied_groups = Vec::new();
        if !execution.structural_scalar_fields.is_empty() {
            let mut staged_scalars = Vec::new();
            for (field, scalar) in crate::storage::structural_storage::cells(
                &execution.structural_scalar_fields,
                source,
            ) {
                if let Some(parent) = relocate_place(source, destination, &field.parent) {
                    let cell = field.relocated(parent);
                    if !transfers_custody && let Some(member) = scalar.overlay_field() {
                        let group = execution
                            .program
                            .target_layouts
                            .as_ref()
                            .and_then(|layout| {
                                layout.overlay_fields.group(member.record, member.field)
                            })
                            .ok_or(malformed())?;
                        if group
                            .first()
                            .is_some_and(|first| first.field == member.field)
                        {
                            copied_groups.push((cell.clone(), group));
                        }
                    }
                    staged_scalars.push((cell, scalar.relocated(transfers_custody)?));
                }
            }
            if !staged_scalars.is_empty() {
                self.scalars.attach_account(self.account.as_ref());
                self.scalars.extend_cells_batch(staged_scalars)?;
            }
        }
        for (cell, group) in copied_groups {
            self.scalars.bind_overlay_group(&cell, group)?;
        }
        relocate_cells!(@field execution.structural_byte_sequence_fields, |field, bytes, parent| {
            if !transfers_custody && !is_immutable_byte_binding(bytes) {
                return Err(malformed());
            }
            self.bytes.attach_account(self.account.as_ref());
            self.bytes.insert(field.relocated(parent), bytes.clone())?;
        });
        if !execution.structural_primitive_storage.is_empty() {
            let mut staged_primitives = Vec::new();
            for (home, value) in crate::storage::structural_storage::cells(
                &execution.structural_primitive_storage,
                source,
            ) {
                if let Some(target) = relocate_place(source, destination, home) {
                    staged_primitives.push((target, value.relocated(transfers_custody)?));
                }
            }
            if !staged_primitives.is_empty() {
                self.primitives.attach_account(self.account.as_ref());
                self.primitives.extend_cells_batch(staged_primitives)?;
            }
        }
        relocate_cells!(execution.structural_byte_storage, |_h, bytes, target| {
            self.byte_arrays.attach_account(self.account.as_ref());
            self.byte_arrays
                .insert(target, bytes.relocated(transfers_custody)?)?;
        });
        if !execution.array_initialization.rows.is_empty() {
            self.array_initialization
                .attach_account(self.account.as_ref());
            self.array_initialization.stage_subtree(
                &execution.structural_types(),
                &execution.array_initialization,
                &execution.structural_byte_storage,
                source,
                destination,
            )?;
        }
        relocate_cells!(execution.structural_host_atoms, |_h, atom, target| {
            if matches!(
                atom,
                crate::storage::structural_storage::HostStructuralPayload::Activation(_)
            ) && !transfers_custody
            {
                return Err(TerminalInterpretError::ClaimTransferMismatch);
            }
            self.host_atoms.attach_account(self.account.as_ref());
            self.host_atoms.insert(target, *atom)?;
        });
        relocate_cells!(execution.package_owner_storage, |_h, ty, target| {
            self.package_owner_storage
                .attach_account(self.account.as_ref());
            self.package_owner_storage.insert(target, *ty)?;
        });
        if !execution.structural_cases.is_empty() {
            let mut staged_cases = Vec::new();
            for (home, case) in
                crate::storage::structural_storage::cells(&execution.structural_cases, source)
            {
                if let Some(target) = relocate_place(source, destination, home) {
                    staged_cases.push((target, *case));
                }
            }
            if !staged_cases.is_empty() {
                self.cases.attach_account(self.account.as_ref());
                self.cases.extend_batch(staged_cases)?;
            }
        }
        Ok(())
    }

    pub(crate) fn preserve_replaced_residents(
        &mut self,
        execution: &TerminalExecution<'_>,
        root: &StructuralRuntimePlace,
    ) -> Result<(), TerminalInterpretError> {
        self.preserve_original_roots(execution, root)?;
        self.prepare_resident_writes(execution, root)?.commit(self)
    }

    pub(crate) fn prepare_replacement(
        mut self,
        execution: &TerminalExecution<'_>,
        root: StructuralRuntimePlace,
    ) -> Result<PreparedConstructorReplacement, TerminalInterpretError> {
        self.preserve_original_roots(execution, &root)?;
        let residents = self.prepare_resident_writes(execution, &root)?;
        Ok(PreparedConstructorReplacement {
            retirement: execution.prepare_subtree_retirement(&root)?,
            storage: self,
            residents,
        })
    }

    fn preserve_original_roots(
        &mut self,
        execution: &TerminalExecution<'_>,
        root: &StructuralRuntimePlace,
    ) -> Result<(), TerminalInterpretError> {
        for (home, original) in
            crate::storage::structural_storage::cells(&execution.original_storage_roots, root)
        {
            if self
                .original_roots
                .get(home)
                .is_some_and(|incoming| incoming != original)
            {
                return Err(TerminalInterpretError::ResidentStorage(
                    crate::TerminalEffectRejection::new(
                        "replacement cannot substitute another original allocation",
                    ),
                ));
            }
            self.original_roots.attach_account(self.account.as_ref());
            self.original_roots.insert(home.clone(), *original)?;
        }
        Ok(())
    }

    fn prepare_resident_writes(
        &mut self,
        execution: &TerminalExecution<'_>,
        root: &StructuralRuntimePlace,
    ) -> Result<ConstructorResidentWrites, TerminalInterpretError> {
        // A resident cell belongs to its lender. Stage the write even
        // when the incoming array supplies zero from its declaration.
        if !self.array_initialization.rows.is_empty() {
            let types = execution.structural_types();
            for (field, cell) in
                crate::storage::structural_storage::cells(&execution.structural_scalar_fields, root)
            {
                if matches!(
                    cell,
                    crate::storage::scalar_storage::ScalarCell::Resident { .. }
                ) && !self.scalars.contains_key(field)
                    && let Some(scalar) =
                        self.array_initialization
                            .zero_element_field(&types, &self.cases, field)?
                {
                    self.scalars.attach_account(self.account.as_ref());
                    self.scalars.insert(
                        field.clone(),
                        TerminalScalarValue::zero(scalar).ok_or(malformed())?,
                    )?;
                }
            }
            for (home, cell) in crate::storage::structural_storage::cells(
                &execution.structural_primitive_storage,
                root,
            ) {
                if matches!(
                    cell,
                    crate::storage::scalar_storage::ScalarCell::Resident { .. }
                ) && !self.primitives.contains_key(home)
                    && let Some(zero) = self.array_initialization.zero_primitive(&types, home)?
                {
                    self.primitives.attach_account(self.account.as_ref());
                    self.primitives.insert(home.clone(), zero)?;
                }
            }
            for (home, original) in
                crate::storage::structural_storage::cells(&execution.structural_byte_storage, root)
            {
                if original.has_residents()
                    && !self.byte_arrays.contains_key(home)
                    && let Some((structural_type, length)) =
                        self.array_initialization.zero_byte_array(&types, home)?
                {
                    let view = crate::storage::byte_sequences::ByteSequenceView::new(
                        crate::storage::byte_sequences::storage::ByteSequenceStorage::zeroed(
                            length,
                            execution.account.as_ref(),
                        )?,
                    );
                    self.byte_arrays.attach_account(self.account.as_ref());
                    self.byte_arrays.insert(
                        home.clone(),
                        crate::boundary::structural_inputs::byte_arrays::storage::StructuralByteArrayStorage::new(
                            structural_type,
                            view,
                            execution.account.as_ref(),
                        ),
                    )?;
                }
            }
        }
        self.validate_publication(execution)?;
        let scalars = self
            .scalars
            .prepare_resident_replacement(&execution.structural_scalar_fields, Some(root))?;
        let primitives = self
            .primitives
            .prepare_resident_replacement(&execution.structural_primitive_storage, Some(root))?;
        let mut byte_arrays = Vec::new();
        for (home, original) in
            crate::storage::structural_storage::cells(&execution.structural_byte_storage, root)
        {
            if original.has_residents() {
                let incoming = self.byte_arrays.get(home).ok_or(malformed())?;
                if let Some(replacement) = original.prepare_replacement(incoming)? {
                    byte_arrays.push((home.clone(), replacement));
                }
            }
        }
        for (home, _) in &self.owner_writes {
            execution.byte_owner_bytes(home)?;
        }
        Ok(ConstructorResidentWrites {
            scalars,
            primitives,
            byte_arrays,
        })
    }

    pub(crate) fn publish(
        mut self,
        execution: &mut TerminalExecution,
    ) -> Result<(), TerminalInterpretError> {
        if self.owner_writes.is_empty() {
            return self.publish_cells(execution);
        }
        self.validate_publication(execution)?;
        for (home, _) in &self.owner_writes {
            execution.byte_owner_bytes(home)?;
        }
        for (home, bytes) in std::mem::take(&mut self.owner_writes) {
            execution
                .byte_owner_bytes_mut(&home)?
                .replace_contents(bytes);
        }
        if !execution.byte_storage_may_have_residents
            && self.byte_arrays.values().any(|array| array.has_residents())
        {
            execution.byte_storage_may_have_residents = true;
        }
        for_constructor_tables!(@fields @append self, execution);
        Ok(())
    }

    fn validate_publication(
        &self,
        execution: &TerminalExecution<'_>,
    ) -> Result<(), TerminalInterpretError> {
        for_constructor_tables!(@fields @validate self, execution);
        Ok(())
    }

    fn publish_cells(
        mut self,
        execution: &mut TerminalExecution<'_>,
    ) -> Result<(), TerminalInterpretError> {
        self.validate_publication(execution)?;
        if !execution.byte_storage_may_have_residents
            && self.byte_arrays.values().any(|array| array.has_residents())
        {
            execution.byte_storage_may_have_residents = true;
        }
        for_constructor_tables!(@fields @append self, execution);
        Ok(())
    }
}
