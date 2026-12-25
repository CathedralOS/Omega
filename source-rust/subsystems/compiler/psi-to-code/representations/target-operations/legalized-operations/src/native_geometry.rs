// Prepared native layout resolvers and lazily indexed function inputs shared across lowering queries.
//
// `NativeGeometry` pairs a physical `calling_conventions::terminal_layout::NativeGeometry`
// with the selected target's `TargetCarrierLayout` so storage-view queries
// (alignment limits, storage regions, byte-window recasts) resolve against
// concrete target carriers without re-deriving layouts on each call.
// `NativeGeometries` deduplicates identical `(declarations, StorageLayoutInputs)`
// pairs across a plan's functions by slice pointer/length identity, preparing
// each distinct catalog once. `NativeInput` / `NativeFunction` bundle a
// legalized function with its prepared `NativeGeometry` and a lazily built
// `PlaceId`-sorted index of structural-result producers.

// Scope boundary: `NativeGeometry` consumes closed native declarations only.
// Unresolved scalar extents and deferred target-layout realizations return
// explicit `StorageGeometryError` refusals rather than falling back to
// earlier-stage publications.

use arena::NonDenseIdentities;
use calling_conventions::terminal_layout::{
    NativeGeometry as PhysicalGeometry, StorageLayoutInputs,
};
use semantic_vocabulary::{ScalarApplicationId, ScalarType, StructuralTypeId, TargetCarrierLayout};
use target::NativeTarget;
use terminal_psi::{StructuralFieldType, StructuralPathSegment, StructuralTypeDeclaration};
use terminal_semantics::{ReferenceStorageRegion, StorageGeometryError};

/// The current physical resolver and the selected target needed by the shared
/// storage-view judgment. A declaration slice alone cannot supply sum tags or
/// distinguish physical reference and sequence carriers from source layouts.
pub struct NativeGeometry<'a> {
    physical: PhysicalGeometry<'a>,
    carriers: TargetCarrierLayout,
}

impl<'a> NativeGeometry<'a> {
    pub fn new(
        declarations: &'a [StructuralTypeDeclaration],
        target: NativeTarget,
    ) -> Result<Self, NonDenseIdentities> {
        Self::with_storage_inputs(declarations, StorageLayoutInputs::default(), target)
    }

    pub fn with_storage_inputs(
        declarations: &'a [StructuralTypeDeclaration],
        inputs: StorageLayoutInputs<'a>,
        target: NativeTarget,
    ) -> Result<Self, NonDenseIdentities> {
        Ok(Self {
            physical: PhysicalGeometry::with_storage_inputs(declarations, inputs)?,
            carriers: runtime_abi::target_carrier_layout(target),
        })
    }

    fn storage_geometry(
        &self,
    ) -> terminal_semantics::ReferenceStorageGeometry<
        std::slice::Iter<'_, StructuralTypeDeclaration>,
        fn(ScalarApplicationId) -> Result<u64, StorageGeometryError>,
        &Self,
    > {
        terminal_semantics::ReferenceStorageGeometry::new(
            self.iter(),
            unresolved_extent as fn(_) -> _,
        )
        .with_target_carriers(Some(self.carriers))
        .with_record_storage(self)
    }

    pub fn location_alignment_limit(
        &self,
        root: StructuralTypeId,
        path: &[StructuralPathSegment],
    ) -> Option<u64> {
        self.storage_geometry().location_alignment_limit(root, path)
    }

    pub fn storage_region(
        &self,
        root: StructuralTypeId,
        path: &[StructuralPathSegment],
    ) -> Option<ReferenceStorageRegion> {
        self.storage_geometry().region(root, path)
    }

    pub fn byte_window_recast(
        &self,
        source: StructuralTypeId,
        path: &[StructuralPathSegment],
        reference: StructuralTypeId,
    ) -> Option<terminal_semantics::ReferenceByteWindow> {
        self.storage_geometry()
            .byte_window_recast(source, path, reference)
    }

    pub fn storage_view_source_compatible(
        &self,
        source: StructuralTypeId,
        path: &[StructuralPathSegment],
        reference: StructuralTypeId,
        stored: Option<ScalarType>,
    ) -> bool {
        self.storage_geometry()
            .view_source_compatible(source, path, reference, stored)
    }
}

impl<'a> std::ops::Deref for NativeGeometry<'a> {
    type Target = PhysicalGeometry<'a>;
    fn deref(&self) -> &Self::Target {
        &self.physical
    }
}

impl terminal_semantics::RecordStorageResolver for &NativeGeometry<'_> {
    fn carrier_layout(
        &self,
        owner: StructuralTypeId,
        carrier: &StructuralFieldType,
    ) -> Result<Option<(u64, u64)>, StorageGeometryError> {
        let shape = self.physical.field_shape(carrier, owner).map_err(|error| {
            use calling_conventions::terminal_layout::TerminalLayoutError as Native;
            match error {
                Native::UnknownStructuralType(id) => StorageGeometryError::MissingType(id),
                Native::RecursiveStructuralType(id) => StorageGeometryError::RecursiveType(id),
                Native::StructuralTypeTooLarge(_) => StorageGeometryError::Overflow,
                Native::UnclosedScalarType(scalar) => {
                    StorageGeometryError::UnsupportedScalar(scalar)
                }
                Native::UnclosedArrayExtent(id)
                | Native::UnclosedOwnedSequence(id)
                | Native::UnclosedTargetLayout(id)
                | Native::ReentrantLayoutQuery(id) => StorageGeometryError::UnresolvedLayout(id),
                Native::InvalidStorageGeometry(id) => {
                    StorageGeometryError::InvalidRecordStorage(id)
                }
                Native::UnclosedOpaqueRepresentation(id)
                | Native::UnsupportedStructuralSum(id)
                | Native::EmptyStructuralType(id) => StorageGeometryError::UnsupportedType(id),
            }
        })?;
        Ok(Some((
            u64::from(shape.byte_size),
            u64::from(shape.alignment),
        )))
    }

    fn realization(
        &self,
        record: StructuralTypeId,
        _application: terminal_psi::LayoutApplicationId,
    ) -> Result<&terminal_psi::TargetLayoutRealization, StorageGeometryError> {
        // This owner consumes closed native declarations, not an earlier
        // module's publication. Missing physical layout remains a refusal.
        Err(StorageGeometryError::UnresolvedLayout(record))
    }
}

fn unresolved_extent(application: ScalarApplicationId) -> Result<u64, StorageGeometryError> {
    Err(StorageGeometryError::UnresolvedExtent(application))
}

/// Function contracts normally borrow one shared catalog. Prepare that catalog
/// once, while still accepting separately retained catalogs in received plans.
/// Slice identity is only a scratch-sharing key; layout lookup uses semantic IDs.
pub struct NativeGeometries<'a> {
    catalogs: Vec<NativeGeometry<'a>>, // Sorted and deduplicated by `Self::key` (slice pointer/length + x86 vector flag).
}

impl crate::LegalizedScalarFunction {
    pub fn native_layout_inputs(&self) -> (&[StructuralTypeDeclaration], StorageLayoutInputs<'_>) {
        self.structural
            .as_ref()
            .map_or((&[], StorageLayoutInputs::default()), |contract| {
                (
                    contract.structural_types.as_slice(),
                    contract.structural_types.storage_inputs(),
                )
            })
    }
}

impl<'a> NativeGeometries<'a> {
    pub fn new(
        declarations: impl Iterator<Item = (&'a [StructuralTypeDeclaration], StorageLayoutInputs<'a>)>,
        target: NativeTarget,
    ) -> Result<Self, NonDenseIdentities> {
        let mut catalogs: Vec<(&'a [StructuralTypeDeclaration], StorageLayoutInputs<'a>)> =
            Vec::new();
        for (rows, bounds) in declarations {
            let key = Self::key(rows, bounds);
            if catalogs
                .last()
                .is_some_and(|(prev_rows, prev_bounds)| Self::key(prev_rows, *prev_bounds) == key)
            {
                continue;
            }
            catalogs.push((rows, bounds));
        }
        if catalogs.len() > 1
            && !catalogs
                .windows(2)
                .all(|pair| Self::key(pair[0].0, pair[0].1) < Self::key(pair[1].0, pair[1].1))
        {
            if !catalogs.is_sorted_by_key(|(rows, bounds)| Self::key(rows, *bounds)) {
                catalogs.sort_unstable_by_key(|(rows, bounds)| Self::key(rows, *bounds));
            }
            catalogs.dedup_by_key(|(rows, bounds)| Self::key(rows, *bounds));
        }
        Ok(Self {
            catalogs: catalogs
                .into_iter()
                .map(|(rows, bounds)| NativeGeometry::with_storage_inputs(rows, bounds, target))
                .collect::<Result<_, _>>()?,
        })
    }

    // Key catalogs by borrowed slice pointer/length so functions sharing one
    // declaration buffer reuse one `NativeGeometry`; layout lookups inside
    // each geometry still use semantic `StructuralTypeId`s.
    fn key(
        rows: &[StructuralTypeDeclaration],
        inputs: StorageLayoutInputs<'_>,
    ) -> ([(usize, usize); 4], bool) {
        (
            [
                (rows.as_ptr() as usize, rows.len()),
                (
                    inputs.owned_sequences.as_ptr() as usize,
                    inputs.owned_sequences.len(),
                ),
                (
                    inputs.package_witnesses.as_ptr() as usize,
                    inputs.package_witnesses.len(),
                ),
                (
                    inputs.execution_owners.as_ptr() as usize,
                    inputs.execution_owners.len(),
                ),
            ],
            inputs.disable_x86_64_internal_vector128,
        )
    }

    pub fn get(
        &self,
        declarations: &[StructuralTypeDeclaration],
        inputs: StorageLayoutInputs<'_>,
    ) -> Option<&NativeGeometry<'a>> {
        let key = Self::key(declarations, inputs);
        if let [only] = self.catalogs.as_slice() {
            return (Self::key(only, only.storage_inputs()) == key).then_some(only);
        }
        let position = self
            .catalogs
            .binary_search_by_key(&key, |geometry| {
                Self::key(geometry, geometry.storage_inputs())
            })
            .ok()?;
        self.catalogs.get(position)
    }
}

/// An exact integer cast is native when both carriers fit a register shape
/// and the checking rules admit the conversion.
pub fn exact_cast_has_native_carriers(
    source: semantic_vocabulary::IntegerType,
    target: semantic_vocabulary::IntegerType,
) -> bool {
    use semantic_vocabulary::ScalarType;
    calling_conventions::ValueShape::for_internal_scalar(ScalarType::Integer(source)).is_some()
        && calling_conventions::ValueShape::for_internal_scalar(ScalarType::Integer(target))
            .is_some()
        && source.can_exact_cast_to(target)
}

/// A plan input together with the layouts prepared for its structural
/// declarations. It carries no type membership: every scalar a consumer
/// needs is already closed on the value, parameter or operation it types.
pub struct NativeInput<'a, T> {
    source: &'a T,
    geometry: &'a NativeGeometry<'a>,
    structural_results: std::sync::OnceLock<Vec<StructuralProducer>>, // Lazily populated and sorted by `place` on first `structural_result_instructions` call.
    operation_index: std::sync::OnceLock<Vec<OperationProducer>>, // Lazily populated and sorted by `operation` on first `instructions_by_operation` call.
    structural_places_index: std::sync::OnceLock<Vec<(semantic_vocabulary::PlaceId, usize)>>, // Sorted `(place, index into signature.structural_places)`.
    structural_params_index: std::sync::OnceLock<Vec<StructuralParamEntry>>, // Sorted by `place`.
    descriptor_use_candidates: std::sync::OnceLock<Vec<semantic_vocabulary::PlaceId>>, // Sorted superset of places that may require a materialized descriptor.
}

struct StructuralProducer {
    place: semantic_vocabulary::PlaceId,
    block: usize,    // Index into `source.blocks`.
    position: usize, // Index into `source.blocks[block].instructions`.
}

struct OperationProducer {
    operation: semantic_vocabulary::OperationId,
    block: usize,
    position: usize,
}

struct StructuralParamEntry {
    place: semantic_vocabulary::PlaceId,
    block: Option<usize>, // `None` for entry `signature.parameters`, `Some(idx)` for `source.blocks[idx].structural_parameters`.
    position: usize,
}

impl<'a, T> NativeInput<'a, T> {
    pub fn new(source: &'a T, geometry: &'a NativeGeometry<'a>) -> Self {
        Self {
            source,
            geometry,
            structural_results: std::sync::OnceLock::new(),
            operation_index: std::sync::OnceLock::new(),
            structural_places_index: std::sync::OnceLock::new(),
            structural_params_index: std::sync::OnceLock::new(),
            descriptor_use_candidates: std::sync::OnceLock::new(),
        }
    }

    pub const fn geometry(&self) -> &'a NativeGeometry<'a> {
        self.geometry
    }

    pub const fn declarations(&self) -> NativeDeclarations<'a> {
        NativeDeclarations(self.geometry)
    }
}

impl<T> std::ops::Deref for NativeInput<'_, T> {
    type Target = T;

    fn deref(&self) -> &Self::Target {
        self.source
    }
}

pub type NativeFunction<'a> = NativeInput<'a, crate::LegalizedScalarFunction>;

impl<'a> NativeFunction<'a> {
    /// Every producer for this place, including duplicates in malformed inputs.
    pub fn structural_result_instructions(
        &self,
        place: semantic_vocabulary::PlaceId,
    ) -> impl Iterator<Item = &'a crate::LegalizedScalarInstruction> + '_ {
        let rows = self.structural_results.get_or_init(|| {
            let mut rows = Vec::new();
            for (block, body) in self.source.blocks.iter().enumerate() {
                for (position, row) in body.instructions.iter().enumerate() {
                    if let Some(result) = row.kind.get_structural_result() {
                        rows.push(StructuralProducer {
                            place: result.place,
                            block,
                            position,
                        });
                    }
                }
            }
            if !rows.is_sorted_by_key(|row| row.place) {
                rows.sort_unstable_by_key(|row| row.place);
            }
            rows
        });
        let first = rows.partition_point(|row| row.place < place);
        let source = self.source;
        rows[first..]
            .iter()
            .take_while(move |row| row.place == place)
            .map(move |row| &source.blocks[row.block].instructions[row.position])
    }

    /// Every instruction with this `OperationId`, in block/instruction order, including duplicates.
    pub fn instructions_by_operation(
        &self,
        operation: semantic_vocabulary::OperationId,
    ) -> impl Iterator<Item = &'a crate::LegalizedScalarInstruction> + '_ {
        let rows = self.operation_index.get_or_init(|| {
            let mut rows = Vec::new();
            for (block, body) in self.source.blocks.iter().enumerate() {
                for (position, row) in body.instructions.iter().enumerate() {
                    rows.push(OperationProducer {
                        operation: row.operation,
                        block,
                        position,
                    });
                }
            }
            if !rows.is_sorted_by_key(|row| (row.operation, row.block, row.position)) {
                rows.sort_unstable_by_key(|row| (row.operation, row.block, row.position));
            }
            rows
        });
        let first = rows.partition_point(|row| row.operation < operation);
        let source = self.source;
        rows[first..]
            .iter()
            .take_while(move |row| row.operation == operation)
            .map(move |row| &source.blocks[row.block].instructions[row.position])
    }

    /// Every `StructuralPlaceDeclaration` for `place`, preserving duplicates for fail-closed checks.
    pub fn structural_place_declarations(
        &self,
        place: semantic_vocabulary::PlaceId,
    ) -> impl Iterator<Item = &'a terminal_psi::StructuralPlaceDeclaration> + '_ {
        let rows = self.structural_places_index.get_or_init(|| {
            let Some(signature) = self.source.structural.as_ref() else {
                return Vec::new();
            };
            let mut rows: Vec<_> = signature
                .structural_places
                .iter()
                .enumerate()
                .map(|(index, declaration)| (declaration.id, index))
                .collect();
            if !rows.is_sorted_by_key(|&(id, index)| (id, index)) {
                rows.sort_unstable_by_key(|&(id, index)| (id, index));
            }
            rows
        });
        let first = rows.partition_point(|&(id, _)| id < place);
        let structural = self.source.structural.as_ref();
        rows[first..]
            .iter()
            .take_while(move |&(id, _)| *id == place)
            .filter_map(move |&(_, index)| structural.map(|sig| &sig.structural_places[index]))
    }

    /// Every entry or block structural parameter declaring `place`, preserving duplicates for fail-closed checks.
    pub fn structural_parameters_for_place(
        &self,
        place: semantic_vocabulary::PlaceId,
    ) -> impl Iterator<
        Item = (
            Option<semantic_vocabulary::BlockId>,
            &'a terminal_psi::StructuralParameterDeclaration,
        ),
    > + '_ {
        let rows = self.structural_params_index.get_or_init(|| {
            let mut rows = Vec::new();
            if let Some(signature) = self.source.structural.as_ref() {
                for (position, parameter) in signature.parameters.iter().enumerate() {
                    rows.push(StructuralParamEntry {
                        place: parameter.semantic.place,
                        block: None,
                        position,
                    });
                }
            }
            for (block, body) in self.source.blocks.iter().enumerate() {
                for (position, parameter) in body.structural_parameters.iter().enumerate() {
                    rows.push(StructuralParamEntry {
                        place: parameter.place,
                        block: Some(block),
                        position,
                    });
                }
            }
            if !rows.is_sorted_by_key(|row| row.place) {
                rows.sort_unstable_by_key(|row| row.place);
            }
            rows
        });
        let first = rows.partition_point(|row| row.place < place);
        let source = self.source;
        rows[first..]
            .iter()
            .take_while(move |row| row.place == place)
            .filter_map(move |entry| match entry.block {
                None => source
                    .structural
                    .as_ref()
                    .map(|sig| (None, &sig.parameters[entry.position].semantic)),
                Some(block_idx) => {
                    let body = &source.blocks[block_idx];
                    Some((Some(body.id), &body.structural_parameters[entry.position]))
                }
            })
    }

    /// Conservative sorted superset of places that may require a materialized
    /// view descriptor (matches every arm of `established_view_input::requires_descriptor`).
    pub fn may_require_descriptor(&self, place: semantic_vocabulary::PlaceId) -> bool {
        let places = self.descriptor_use_candidates.get_or_init(|| {
            let mut out = Vec::new();
            let push_arg = |out: &mut Vec<semantic_vocabulary::PlaceId>,
                            argument: &crate::LegalizedScalarArgument| {
                if let crate::LegalizedScalarArgument::Structural {
                    semantic, target, ..
                } = argument
                    && (!semantic.path.is_empty() || target.shape == target.destination.shape)
                {
                    out.push(semantic.place);
                }
            };
            for block in &self.source.blocks {
                match &block.terminator {
                    crate::LegalizedScalarTerminator::Jump { successor, .. } => {
                        for binding in &successor.structural_bindings {
                            out.push(binding.semantic.argument.place);
                        }
                    }
                    crate::LegalizedScalarTerminator::Conditional {
                        when_true,
                        when_false,
                        ..
                    } => {
                        for binding in when_true
                            .structural_bindings
                            .iter()
                            .chain(when_false.structural_bindings.iter())
                        {
                            out.push(binding.semantic.argument.place);
                        }
                    }
                    crate::LegalizedScalarTerminator::InvokeNoNormal { call, .. } => {
                        for argument in &call.arguments {
                            push_arg(&mut out, argument);
                        }
                    }
                    crate::LegalizedScalarTerminator::Return(returned)
                    | crate::LegalizedScalarTerminator::ReturnCleanup { returned, .. } => {
                        #[allow(
                            clippy::wildcard_enum_match_arm,
                            reason = "only SharedDescriptor and OperationResult variants require a descriptor"
                        )]
                        match &returned.value {
                            crate::LegalizedScalarReturnValue::SharedDescriptor { place } => {
                                out.push(*place);
                            }
                            crate::LegalizedScalarReturnValue::Structural {
                                source:
                                    crate::LegalizedStructuralCaseSource::OperationResult {
                                        result, ..
                                    },
                            } => {
                                out.push(result.place);
                            }
                            _ => {}
                        }
                    }
                    crate::LegalizedScalarTerminator::EliminateEmpty { .. }
                    | crate::LegalizedScalarTerminator::Crash { .. }
                    | crate::LegalizedScalarTerminator::PrivilegeExit { .. }
                    | crate::LegalizedScalarTerminator::ExternalCompletion { .. }
                    | crate::LegalizedScalarTerminator::StructuralCase { .. } => {}
                }
                for row in &block.instructions {
                    #[allow(
                        clippy::wildcard_enum_match_arm,
                        reason = "subset query over full 110+ variant LegalizedScalarInstructionKind catalog for view descriptor uses"
                    )]
                    match &row.kind {
                        crate::LegalizedScalarInstructionKind::Call(call) => {
                            for argument in &call.arguments {
                                push_arg(&mut out, argument);
                            }
                        }
                        crate::LegalizedScalarInstructionKind::NormalizedForeignCall(call) => {
                            for argument in &call.structural_arguments {
                                out.push(argument.place);
                            }
                        }
                        crate::LegalizedScalarInstructionKind::EstablishReference {
                            source: argument,
                            ..
                        }
                        | crate::LegalizedScalarInstructionKind::UpgradeMutability {
                            source: argument,
                            ..
                        }
                        | crate::LegalizedScalarInstructionKind::EstablishAccessReference {
                            source: argument,
                            ..
                        } => out.push(argument.place),
                        crate::LegalizedScalarInstructionKind::ByteSequenceLength {
                            source, ..
                        }
                        | crate::LegalizedScalarInstructionKind::ElementViewLength {
                            source, ..
                        }
                        | crate::LegalizedScalarInstructionKind::ByteSequenceSubslice {
                            source,
                            ..
                        }
                        | crate::LegalizedScalarInstructionKind::ElementViewSubslice {
                            source,
                            ..
                        }
                        | crate::LegalizedScalarInstructionKind::StructuralScalarFieldRead {
                            source,
                            ..
                        }
                        | crate::LegalizedScalarInstructionKind::StructuralByteSequenceFieldLength {
                            source,
                            ..
                        }
                        | crate::LegalizedScalarInstructionKind::StructuralByteSequenceFieldRead {
                            source,
                            ..
                        } => {
                            if !source.path.is_empty() {
                                out.push(source.place);
                            }
                        }
                        crate::LegalizedScalarInstructionKind::ActivateTaskRegister {
                            gdt,
                            task_state,
                            scratch,
                            ..
                        } => {
                            for argument in [gdt, task_state, scratch] {
                                if !argument.path.is_empty() {
                                    out.push(argument.place);
                                }
                            }
                        }
                        crate::LegalizedScalarInstructionKind::ReloadSegmentDescriptors {
                            gdt,
                            scratch,
                            ..
                        } => {
                            for argument in [gdt, scratch] {
                                if !argument.path.is_empty() {
                                    out.push(argument.place);
                                }
                            }
                        }
                        crate::LegalizedScalarInstructionKind::ObserveStorageLocation {
                            source,
                            path,
                            ..
                        }
                        | crate::LegalizedScalarInstructionKind::GlobalDescriptorTable {
                            source,
                            path,
                            ..
                        }
                        | crate::LegalizedScalarInstructionKind::FxState {
                            source,
                            path,
                            ..
                        }
                        | crate::LegalizedScalarInstructionKind::PrimitiveScalarRead {
                            source,
                            path,
                            ..
                        } => {
                            if !path.is_empty() {
                                out.push(*source);
                            }
                        }
                        crate::LegalizedScalarInstructionKind::EstablishRecord { fields, .. }
                        | crate::LegalizedScalarInstructionKind::EstablishCase { fields, .. } => {
                            for field in fields {
                                if let terminal_psi::RecordFieldValue::Structural(argument) =
                                    &field.value
                                {
                                    out.push(argument.place);
                                }
                            }
                        }
                        crate::LegalizedScalarInstructionKind::EstablishStructuralArray {
                            elements,
                            ..
                        } => {
                            for argument in elements {
                                out.push(argument.place);
                            }
                        }
                        crate::LegalizedScalarInstructionKind::StructuralByteViewFieldStore {
                            source,
                            ..
                        }
                        | crate::LegalizedScalarInstructionKind::StructuralLeafCopy {
                            source,
                            ..
                        } => out.push(*source),
                        crate::LegalizedScalarInstructionKind::PackedIntegerUnary {
                            source, ..
                        }
                        | crate::LegalizedScalarInstructionKind::PackedFloatUnary {
                            source, ..
                        } => out.push(source.place),
                        crate::LegalizedScalarInstructionKind::PackedIntegerBinary {
                            left,
                            right,
                            ..
                        }
                        | crate::LegalizedScalarInstructionKind::PackedFloatBinary {
                            left,
                            right,
                            ..
                        } => {
                            out.push(left.place);
                            out.push(right.place);
                        }
                        crate::LegalizedScalarInstructionKind::PackedIntegerTernary {
                            a: first_operand,
                            b: second_operand,
                            c: third_operand,
                            ..
                        }
                        | crate::LegalizedScalarInstructionKind::PackedFloatTernary {
                            a: first_operand,
                            b: second_operand,
                            c: third_operand,
                            ..
                        } => {
                            out.push(first_operand.place);
                            out.push(second_operand.place);
                            out.push(third_operand.place);
                        }
                        crate::LegalizedScalarInstructionKind::StoreStructuralField {
                            value,
                            ..
                        } => out.push(*value),
                        _ => {}
                    }
                }
            }
            if !out.is_sorted() {
                out.sort_unstable();
            }
            out.dedup();
            out
        });
        places.binary_search(&place).is_ok()
    }
}

/// O(1) `StructuralDeclarations` adapter backed by `NativeGeometry::declaration`.
#[derive(Clone, Copy)]
pub struct NativeDeclarations<'a>(pub &'a NativeGeometry<'a>);

impl<'a> terminal_semantics::StructuralDeclarations<'a> for NativeDeclarations<'a> {
    fn find_declaration(&self, id: StructuralTypeId) -> Option<&'a StructuralTypeDeclaration> {
        self.0.declaration(id).ok()
    }

    fn any_with_id(
        &self,
        id: StructuralTypeId,
        predicate: impl Fn(&StructuralTypeDeclaration) -> bool,
    ) -> bool {
        self.0.declaration(id).ok().is_some_and(predicate)
    }

    fn unique(&self, id: StructuralTypeId) -> Option<&'a StructuralTypeDeclaration> {
        self.0.declaration(id).ok()
    }

    fn representation_view(
        &self,
        view: StructuralTypeId,
        stored: Option<ScalarType>,
    ) -> Option<&'a StructuralTypeDeclaration> {
        let declaration = self.0.declaration(view).ok()?;
        terminal_semantics::representation_view_declaration(
            std::iter::once(declaration),
            view,
            stored,
        )
    }

    fn inline_carrier(
        &self,
        field: &terminal_psi::StructuralFieldDeclaration,
    ) -> Option<&'a StructuralTypeDeclaration> {
        if field.relevance.is_erased() {
            return None;
        }
        let carrier = self.0.declaration(field.inline_carrier?).ok()?;
        terminal_semantics::inline_carrier_declaration(std::iter::once(carrier), field)
    }

    fn leaf_declaration(
        &self,
        field_type: &StructuralFieldType,
    ) -> Option<&'a StructuralTypeDeclaration> {
        if let StructuralFieldType::Structural(id) = field_type {
            return self.0.declaration(*id).ok();
        }
        field_type.leaf_declaration(self.0.iter())
    }
}

#[cfg(test)]
mod tests;
