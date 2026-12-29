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

    /// Native layout construction rejects duplicate IDs. Projection walks can
    /// therefore resolve each path segment through the same dense table.
    pub const fn indexed(&self) -> NativeDeclarations<'_> {
        NativeDeclarations(self)
    }

    fn storage_geometry(
        &self,
    ) -> terminal_semantics::ReferenceStorageGeometry<
        NativeDeclarations<'_>,
        fn(ScalarApplicationId) -> Result<u64, StorageGeometryError>,
        &Self,
    > {
        terminal_semantics::ReferenceStorageGeometry::new(
            self.indexed(),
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
    structural_results: std::sync::OnceLock<KeyedMultiIndex<BlockPosition>>, // Lazily populated on first `structural_result_instructions` call.
    operation_index: std::sync::OnceLock<KeyedMultiIndex<BlockPosition>>, // Lazily populated on first `instructions_by_operation` call.
    structural_places_index: std::sync::OnceLock<KeyedMultiIndex<u32>>, // Maps `PlaceId` to indices into `signature.structural_places`.
    structural_params_index: std::sync::OnceLock<KeyedMultiIndex<StructuralParamSlot>>, // Maps `PlaceId` to entry or block structural parameter slots.
    descriptor_use_candidates: std::sync::OnceLock<arena::FlatFnvMap<u64, ()>>, // Superset of places that may require a materialized descriptor.
}

struct KeyedMultiIndex<V> {
    rows: arena::FlatFnvMap<u64, u32>,
    entries: arena::CsrTable<V>,
}

impl<V: Copy + Default> KeyedMultiIndex<V> {
    fn from_pairs(pairs: Vec<(u64, V)>) -> Self {
        let mut rows: arena::FlatFnvMap<u64, u32> = arena::FlatFnvMap::with_capacity(pairs.len());
        let mut mapped: Vec<(u32, V)> = Vec::with_capacity(pairs.len());
        for (key, value) in pairs {
            let row = if let Some(&existing) = rows.get(key) {
                existing
            } else {
                let next = u32::try_from(rows.len()).expect("keyed multi-index row overflow");
                rows.insert(key, next);
                next
            };
            mapped.push((row, value));
        }
        let mut builder = arena::CsrBuilder::new(
            u32::try_from(rows.len()).expect("keyed multi-index row count fits in u32"),
        );
        for &(row, _) in &mapped {
            builder.count(row).expect("counted row within bounds");
        }
        let mut fill = builder
            .start_fill::<V>()
            .expect("keyed multi-index item count fits in u32");
        for (row, value) in mapped {
            fill.push(row, value).expect("scatter matches count pass");
        }
        let entries = fill
            .finish()
            .expect("scatter fills every counted multi-index entry");
        Self { rows, entries }
    }

    #[inline]
    fn get(&self, key: u64) -> &[V] {
        self.rows.get(key).map_or(&[], |&row| self.entries.row(row))
    }
}

#[derive(Clone, Copy, Default)]
struct BlockPosition {
    block: u32,    // Index into `source.blocks`.
    position: u32, // Index into `source.blocks[block].instructions`.
}

#[derive(Clone, Copy, Default)]
struct StructuralParamSlot {
    block_plus_one: u32, // `0` for entry `signature.parameters`, `idx + 1` for `source.blocks[idx].structural_parameters`.
    position: u32,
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
        self.geometry.indexed()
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
        let index = self.structural_results.get_or_init(|| {
            let mut rows = Vec::new();
            for (block, body) in self.source.blocks.iter().enumerate() {
                let block = u32::try_from(block).expect("block count fits in u32");
                for (position, row) in body.instructions.iter().enumerate() {
                    if let Some(result) = row.kind.get_structural_result() {
                        rows.push((
                            result.place.get(),
                            BlockPosition {
                                block,
                                position: u32::try_from(position)
                                    .expect("instruction count fits in u32"),
                            },
                        ));
                    }
                }
            }
            KeyedMultiIndex::from_pairs(rows)
        });
        let source = self.source;
        index
            .get(place.get())
            .iter()
            .map(move |row| &source.blocks[row.block as usize].instructions[row.position as usize])
    }

    /// Every instruction with this `OperationId`, in block/instruction order, including duplicates.
    pub fn instructions_by_operation(
        &self,
        operation: semantic_vocabulary::OperationId,
    ) -> impl Iterator<Item = &'a crate::LegalizedScalarInstruction> + '_ {
        let index = self.operation_index.get_or_init(|| {
            let mut rows = Vec::new();
            for (block, body) in self.source.blocks.iter().enumerate() {
                let block = u32::try_from(block).expect("block count fits in u32");
                for (position, row) in body.instructions.iter().enumerate() {
                    rows.push((
                        row.operation.get(),
                        BlockPosition {
                            block,
                            position: u32::try_from(position)
                                .expect("instruction count fits in u32"),
                        },
                    ));
                }
            }
            KeyedMultiIndex::from_pairs(rows)
        });
        let source = self.source;
        index
            .get(operation.get())
            .iter()
            .map(move |row| &source.blocks[row.block as usize].instructions[row.position as usize])
    }

    /// Every `StructuralPlaceDeclaration` for `place`, preserving duplicates for fail-closed checks.
    pub fn structural_place_declarations(
        &self,
        place: semantic_vocabulary::PlaceId,
    ) -> impl Iterator<Item = &'a terminal_psi::StructuralPlaceDeclaration> + '_ {
        let index = self.structural_places_index.get_or_init(|| {
            let Some(signature) = self.source.structural.as_ref() else {
                return KeyedMultiIndex::from_pairs(Vec::new());
            };
            let rows: Vec<_> = signature
                .structural_places
                .iter()
                .enumerate()
                .map(|(slot, declaration)| {
                    (
                        declaration.id.get(),
                        u32::try_from(slot).expect("structural place count fits in u32"),
                    )
                })
                .collect();
            KeyedMultiIndex::from_pairs(rows)
        });
        let structural = self.source.structural.as_ref();
        index
            .get(place.get())
            .iter()
            .filter_map(move |&slot| structural.map(|sig| &sig.structural_places[slot as usize]))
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
        let index = self.structural_params_index.get_or_init(|| {
            let mut rows = Vec::new();
            if let Some(signature) = self.source.structural.as_ref() {
                for (position, parameter) in signature.parameters.iter().enumerate() {
                    rows.push((
                        parameter.semantic.place.get(),
                        StructuralParamSlot {
                            block_plus_one: 0,
                            position: u32::try_from(position)
                                .expect("entry parameter count fits in u32"),
                        },
                    ));
                }
            }
            for (block, body) in self.source.blocks.iter().enumerate() {
                let block_plus_one =
                    u32::try_from(block + 1).expect("block count plus one fits in u32");
                for (position, parameter) in body.structural_parameters.iter().enumerate() {
                    rows.push((
                        parameter.place.get(),
                        StructuralParamSlot {
                            block_plus_one,
                            position: u32::try_from(position)
                                .expect("block parameter count fits in u32"),
                        },
                    ));
                }
            }
            KeyedMultiIndex::from_pairs(rows)
        });
        let source = self.source;
        index.get(place.get()).iter().filter_map(move |entry| {
            match entry.block_plus_one.checked_sub(1) {
                None => source
                    .structural
                    .as_ref()
                    .map(|sig| (None, &sig.parameters[entry.position as usize].semantic)),
                Some(block_idx) => {
                    let body = &source.blocks[block_idx as usize];
                    Some((
                        Some(body.id),
                        &body.structural_parameters[entry.position as usize],
                    ))
                }
            }
        })
    }

    /// Conservative superset of places that may require a materialized
    /// view descriptor (matches every arm of `established_view_input::requires_descriptor`).
    pub fn may_require_descriptor(&self, place: semantic_vocabulary::PlaceId) -> bool {
        let places = self.descriptor_use_candidates.get_or_init(|| {
            let mut out = arena::FlatFnvMap::new();
            let push_arg = |out: &mut arena::FlatFnvMap<u64, ()>,
                            argument: &crate::LegalizedScalarArgument| {
                if let crate::LegalizedScalarArgument::Structural {
                    semantic, target, ..
                } = argument
                    && (!semantic.path.is_empty() || target.shape == target.destination.shape)
                {
                    out.insert(semantic.place.get(), ());
                }
            };
            for block in &self.source.blocks {
                match &block.terminator {
                    crate::LegalizedScalarTerminator::Jump { successor, .. } => {
                        for binding in &successor.structural_bindings {
                            out.insert(binding.semantic.argument.place.get(), ());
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
                            out.insert(binding.semantic.argument.place.get(), ());
                        }
                    }
                    crate::LegalizedScalarTerminator::InvokeNoNormal { call, .. } => {
                        for argument in call.arguments.iter() {
                            push_arg(&mut out, argument);
                        }
                    }
                    crate::LegalizedScalarTerminator::Return(returned)
                    | crate::LegalizedScalarTerminator::ReturnCleanup { returned, .. } => {
                        match &returned.value {
                            crate::LegalizedScalarReturnValue::SharedDescriptor { place } => {
                                out.insert(place.get(), ());
                            }
                            crate::LegalizedScalarReturnValue::Structural {
                                source:
                                    crate::LegalizedStructuralCaseSource::OperationResult {
                                        result, ..
                                    },
                            } => {
                                out.insert(result.place.get(), ());
                            }
                            crate::LegalizedScalarReturnValue::Unit | crate::LegalizedScalarReturnValue::StructuralParameter { .. } | crate::LegalizedScalarReturnValue::Structural { .. } | crate::LegalizedScalarReturnValue::Value { .. } => {}
                        }
                    }
                    crate::LegalizedScalarTerminator::EliminateEmpty { .. }
                    | crate::LegalizedScalarTerminator::Crash { .. }
                    | crate::LegalizedScalarTerminator::PrivilegeExit { .. }
                    | crate::LegalizedScalarTerminator::ExternalCompletion { .. }
                    | crate::LegalizedScalarTerminator::StructuralCase { .. } => {}
                }
                for row in &block.instructions {
                    match &row.kind {
                        crate::LegalizedScalarInstructionKind::Call(call) => {
                            for argument in call.arguments.iter() {
                                push_arg(&mut out, argument);
                            }
                        }
                        crate::LegalizedScalarInstructionKind::NormalizedForeignCall(call) => {
                            for argument in call.structural_arguments.iter() {
                                out.insert(argument.place.get(), ());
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
                        } => {
                            out.insert(argument.place.get(), ());
                        }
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
                                out.insert(source.place.get(), ());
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
                                    out.insert(argument.place.get(), ());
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
                                    out.insert(argument.place.get(), ());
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
                                out.insert(source.get(), ());
                            }
                        }
                        crate::LegalizedScalarInstructionKind::EstablishRecord { fields, .. }
                        | crate::LegalizedScalarInstructionKind::EstablishCase { fields, .. } => {
                            for field in fields.iter() {
                                if let terminal_psi::RecordFieldValue::Structural(argument) =
                                    &field.value
                                {
                                    out.insert(argument.place.get(), ());
                                }
                            }
                        }
                        crate::LegalizedScalarInstructionKind::EstablishStructuralArray {
                            elements,
                            ..
                        } => {
                            for argument in elements.iter() {
                                out.insert(argument.place.get(), ());
                            }
                        }
                        crate::LegalizedScalarInstructionKind::StructuralByteViewFieldStore {
                            source,
                            ..
                        }
                        | crate::LegalizedScalarInstructionKind::StructuralLeafCopy {
                            source,
                            ..
                        } => {
                            out.insert(source.get(), ());
                        }
                        crate::LegalizedScalarInstructionKind::PackedIntegerUnary {
                            source, ..
                        }
                        | crate::LegalizedScalarInstructionKind::PackedFloatUnary {
                            source, ..
                        } => {
                            out.insert(source.place.get(), ());
                        }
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
                            out.insert(left.place.get(), ());
                            out.insert(right.place.get(), ());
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
                            out.insert(first_operand.place.get(), ());
                            out.insert(second_operand.place.get(), ());
                            out.insert(third_operand.place.get(), ());
                        }
                        crate::LegalizedScalarInstructionKind::StoreStructuralField {
                            value,
                            ..
                        } => {
                            out.insert(value.get(), ());
                        }
                        crate::LegalizedScalarInstructionKind::InstallStaticInterrupt { .. }
                        | crate::LegalizedScalarInstructionKind::StaticInterrupt { .. }
                        | crate::LegalizedScalarInstructionKind::AccessLifecycle { .. }
                        | crate::LegalizedScalarInstructionKind::EstablishActivationClaim { .. }
                        | crate::LegalizedScalarInstructionKind::ReleaseActivationClaim { .. }
                        | crate::LegalizedScalarInstructionKind::SplitActivationClaim { .. }
                        | crate::LegalizedScalarInstructionKind::MergeActivationClaim { .. }
                        | crate::LegalizedScalarInstructionKind::CoreResidentStore { .. }
                        | crate::LegalizedScalarInstructionKind::CoreResidentLoad { .. }
                        | crate::LegalizedScalarInstructionKind::CoreResidentProject { .. }
                        | crate::LegalizedScalarInstructionKind::EstablishNativeCodeLayout { .. }
                        | crate::LegalizedScalarInstructionKind::ProgramImageAddress { .. }
                        | crate::LegalizedScalarInstructionKind::MachineAddress { .. }
                        | crate::LegalizedScalarInstructionKind::ReadSegmentSelector { .. }
                        | crate::LegalizedScalarInstructionKind::ReadTaskRegister { .. }
                        | crate::LegalizedScalarInstructionKind::RegisterAccess { .. }
                        | crate::LegalizedScalarInstructionKind::PortWrite { .. }
                        | crate::LegalizedScalarInstructionKind::AccessorScalarAccess { .. }
                        | crate::LegalizedScalarInstructionKind::AtomicFence { .. }
                        | crate::LegalizedScalarInstructionKind::SelectMachine { .. }
                        | crate::LegalizedScalarInstructionKind::FloatResultPolicy { .. }
                        | crate::LegalizedScalarInstructionKind::AtomicAccess { .. }
                        | crate::LegalizedScalarInstructionKind::IeeeFloatCompare { .. }
                        | crate::LegalizedScalarInstructionKind::IeeeFloatClassify { .. }
                        | crate::LegalizedScalarInstructionKind::NearestIeeeFloatArithmetic { .. }
                        | crate::LegalizedScalarInstructionKind::EstablishByteSequenceConcatenation { .. }
                        | crate::LegalizedScalarInstructionKind::EstablishScalarArray { .. }
                        | crate::LegalizedScalarInstructionKind::EstablishZeroedStructural { .. }
                        | crate::LegalizedScalarInstructionKind::EstablishStructuralLocal { .. }
                        | crate::LegalizedScalarInstructionKind::ElementViewFixedArray { .. }
                        | crate::LegalizedScalarInstructionKind::BorrowAt { .. }
                        | crate::LegalizedScalarInstructionKind::ReleaseReference { .. }
                        | crate::LegalizedScalarInstructionKind::EstablishPrimitiveLocal { .. }
                        | crate::LegalizedScalarInstructionKind::PrimitiveLocalStore { .. }
                        | crate::LegalizedScalarInstructionKind::ByteSequenceStore { .. }
                        | crate::LegalizedScalarInstructionKind::StructuralByteSequenceFieldStore { .. }
                        | crate::LegalizedScalarInstructionKind::StructuralByteSequenceFieldByteStore { .. }
                        | crate::LegalizedScalarInstructionKind::StructuralCaseMembership { .. }
                        | crate::LegalizedScalarInstructionKind::DecomposeStructuralValue { .. }
                        | crate::LegalizedScalarInstructionKind::EstablishTrivialAffineLocal { .. }
                        | crate::LegalizedScalarInstructionKind::WriteOnlyPrimitiveStore { .. }
                        | crate::LegalizedScalarInstructionKind::HostedWriteByteI32 { .. }
                        | crate::LegalizedScalarInstructionKind::AlphaConsoleReadByte { .. }
                        | crate::LegalizedScalarInstructionKind::AlphaConsoleWriteByte { .. }
                        | crate::LegalizedScalarInstructionKind::StructuralScalarFieldStore { .. }
                        | crate::LegalizedScalarInstructionKind::EstablishByteSequenceLiteral { .. }
                        | crate::LegalizedScalarInstructionKind::ByteSequenceWrite { .. }
                        | crate::LegalizedScalarInstructionKind::ByteSequenceRead { .. }
                        | crate::LegalizedScalarInstructionKind::ByteSequencePredicate { .. }
                        | crate::LegalizedScalarInstructionKind::ByteSequenceEqual { .. }
                        | crate::LegalizedScalarInstructionKind::EstablishElementView { .. }
                        | crate::LegalizedScalarInstructionKind::ElementViewWrite { .. }
                        | crate::LegalizedScalarInstructionKind::ElementViewRead { .. }
                        | crate::LegalizedScalarInstructionKind::Constant(_)
                        | crate::LegalizedScalarInstructionKind::BooleanNot { .. }
                        | crate::LegalizedScalarInstructionKind::IntegerWiden { .. }
                        | crate::LegalizedScalarInstructionKind::ScalarRepresentationView { .. }
                        | crate::LegalizedScalarInstructionKind::IntegerExactCast { .. }
                        | crate::LegalizedScalarInstructionKind::BoundarySettlement(_)
                        | crate::LegalizedScalarInstructionKind::SaturatingBinary { .. }
                        | crate::LegalizedScalarInstructionKind::TrappingBinary { .. }
                        | crate::LegalizedScalarInstructionKind::TrappingConvert { .. }
                        | crate::LegalizedScalarInstructionKind::WrappingRemainder { .. }
                        | crate::LegalizedScalarInstructionKind::WrappingDivide { .. }
                        | crate::LegalizedScalarInstructionKind::WrappingAdd { .. }
                        | crate::LegalizedScalarInstructionKind::WrappingSubtract { .. }
                        | crate::LegalizedScalarInstructionKind::WrappingMultiply { .. }
                        | crate::LegalizedScalarInstructionKind::WrappingShiftLeft { .. }
                        | crate::LegalizedScalarInstructionKind::WrappingShiftRight { .. }
                        | crate::LegalizedScalarInstructionKind::ExactShiftLeft { .. }
                        | crate::LegalizedScalarInstructionKind::ExactShiftRight { .. }
                        | crate::LegalizedScalarInstructionKind::ExactBinary { .. }
                        | crate::LegalizedScalarInstructionKind::BitwiseAnd { .. }
                        | crate::LegalizedScalarInstructionKind::BitwiseOr { .. }
                        | crate::LegalizedScalarInstructionKind::BitwiseXor { .. }
                        | crate::LegalizedScalarInstructionKind::BitwiseNot { .. }
                        | crate::LegalizedScalarInstructionKind::BitOp { .. }
                        | crate::LegalizedScalarInstructionKind::Compare { .. } => {}
                    }
                }
            }
            out
        });
        places.contains_key(place.get())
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
