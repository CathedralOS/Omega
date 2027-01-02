// Prepared native layout resolvers and lazily indexed function inputs shared across lowering queries.
//
// `NativeGeometry` pairs a physical `calling_conventions::terminal_layout::NativeGeometry`
// with the selected target's `TargetCarrierLayout` so storage-view queries
// (alignment limits, storage regions, byte-window recasts) resolve against
// concrete target carriers without re-deriving layouts on each call.
// `NativeGeometries` deduplicates identical `(declarations, StorageLayoutInputs)`
// pairs across a plan's functions by slice pointer/length identity, preparing
// each distinct catalog once. For selection, `FrozenNativeGeometries` records
// the results and errors of those queries before workers start. Recursive
// resolver scratch is local to preparation and concrete ABI queries.
// `NativeFunction` bundles a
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
    declarations: &'a [StructuralTypeDeclaration],
    inputs: StorageLayoutInputs<'a>,
    frozen: Option<&'a FrozenLayout>,
    physical: Option<PhysicalGeometry<'a>>,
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
            declarations,
            inputs,
            frozen: None,
            physical: Some(PhysicalGeometry::with_storage_inputs(declarations, inputs)?),
            carriers: runtime_abi::target_carrier_layout(target),
        })
    }

    pub fn declaration(
        &self,
        id: StructuralTypeId,
    ) -> Result<&'a StructuralTypeDeclaration, TerminalLayoutError> {
        if let Some(layout) = self.frozen {
            let row = layout
                .rows
                .get(id)
                .ok_or(TerminalLayoutError::UnknownStructuralType(id))?;
            return Ok(&self.declarations[row.position]);
        }
        self.physical().declaration(id)
    }

    pub fn shape(
        &self,
        id: StructuralTypeId,
    ) -> Result<calling_conventions::ValueShape, TerminalLayoutError> {
        if let Some(layout) = self.frozen {
            return layout
                .rows
                .get(id)
                .ok_or(TerminalLayoutError::UnknownStructuralType(id))?
                .shape;
        }
        self.physical().shape(id)
    }

    pub fn internal_borrow_shape(&self, root: StructuralTypeId) -> Option<ValueShape> {
        if let Some(layout) = self.frozen {
            return layout.rows.get(root)?.internal;
        }
        calling_conventions::terminal_layout::internal_borrow_shape(root, &self.physical())
    }
    pub fn owned_sequence(
        &self,
        root: StructuralTypeId,
    ) -> Result<OwnedSequenceLayout, TerminalLayoutError> {
        if let Some(layout) = self.frozen {
            return layout
                .rows
                .get(root)
                .ok_or(TerminalLayoutError::UnknownStructuralType(root))?
                .sequence;
        }
        self.physical().owned_sequence(root)
    }
    pub fn scalar_storage_type(&self, root: StructuralTypeId) -> Option<ScalarType> {
        if let Some(layout) = self.frozen {
            return layout.rows.get(root)?.scalar;
        }
        self.physical().scalar_storage_type(root)
    }
    pub fn formal_storage_shape(
        &self,
        root: StructuralTypeId,
        access: terminal_psi::StructuralAccess,
    ) -> Result<ValueShape, TerminalLayoutError> {
        if let Some(layout) = self.frozen {
            let row = layout
                .rows
                .get(root)
                .ok_or(TerminalLayoutError::UnknownStructuralType(root))?;
            return if access == terminal_psi::StructuralAccess::Owned {
                row.shape
            } else {
                row.borrowed
            };
        }
        self.physical().formal_storage_shape(root, access)
    }
    pub fn internal_owned_value_shape(
        &self,
        root: StructuralTypeId,
        policy: calling_conventions::CallingPolicy,
        referent: ValueShape,
    ) -> ValueShape {
        if self.frozen.is_none() {
            return self
                .physical()
                .internal_owned_value_shape(root, policy, referent);
        }
        let allowed = calling_conventions::terminal_layout::supports_internal_vector128(policy)
            && !(policy == calling_conventions::CallingPolicy::SystemVAMD64
                && self.inputs.disable_x86_64_internal_vector128);
        if allowed && referent.byte_size == 16 && self.is_internal_vector128_type(root) {
            ValueShape::vector128(referent.alignment)
        } else {
            referent
        }
    }
    pub fn sum_layout(
        &self,
        root: StructuralTypeId,
    ) -> Result<calling_conventions::ConventionalSumLayout, TerminalLayoutError> {
        if let Some(layout) = self.frozen {
            let row = layout
                .rows
                .get(root)
                .ok_or(TerminalLayoutError::UnknownStructuralType(root))?;
            let index = row
                .sum
                .ok_or(TerminalLayoutError::UnsupportedStructuralSum(root))?;
            return Ok(layout.sums[index].as_ref().map_err(|error| *error)?.clone());
        }
        self.physical().sum_layout(root)
    }

    fn authored_field(
        &self,
        owner: StructuralTypeId,
        field: &terminal_psi::StructuralFieldDeclaration,
    ) -> Option<&FrozenField> {
        let layout = self.frozen?;
        let range = layout.rows.get(owner)?.authored.clone();
        layout.fields[range]
            .iter()
            .find(|entry| entry.address == std::ptr::from_ref(field) as usize)
    }
    pub fn field_placement(
        &self,
        field: &terminal_psi::StructuralFieldDeclaration,
        owner: StructuralTypeId,
        conventional_offset: u32,
    ) -> Result<calling_conventions::terminal_layout::NativeFieldPlacement, TerminalLayoutError>
    {
        if self.frozen.is_some() && field.storage.is_none() {
            use calling_conventions::terminal_layout::{
                NativeFieldPlacement, checked_align_up_u32,
            };
            let shape = self.field_shape(&field.field_type, owner)?;
            let invalid = TerminalLayoutError::InvalidStorageGeometry(owner);
            let byte_offset = checked_align_up_u32(conventional_offset, u32::from(shape.alignment))
                .ok_or(invalid)?;
            if byte_offset.checked_add(shape.byte_size).ok_or(invalid)?
                > self.shape(owner)?.byte_size
            {
                return Err(invalid);
            }
            return Ok(NativeFieldPlacement {
                shape,
                byte_offset,
                element_stride: None,
            });
        }
        if let Some(entry) = self.authored_field(owner, field) {
            return entry.placement;
        }
        self.physical()
            .field_placement(field, owner, conventional_offset)
    }
    pub fn field_storage_shape(
        &self,
        field: &terminal_psi::StructuralFieldDeclaration,
        owner: StructuralTypeId,
    ) -> Result<calling_conventions::ValueShape, TerminalLayoutError> {
        if field.storage.is_none() {
            return self.field_shape(&field.field_type, owner);
        }
        if let Some(entry) = self.authored_field(owner, field) {
            return entry.storage;
        }
        self.physical().field_storage_shape(field, owner)
    }
    pub fn is_internal_vector128_type(&self, root: StructuralTypeId) -> bool {
        if let Some(layout) = self.frozen {
            return layout.rows.get(root).is_some_and(|row| row.vector);
        }
        self.physical().is_internal_vector128_type(root)
    }
    pub fn package_reference_field(
        &self,
        public: &StructuralFieldType,
        actual: &StructuralFieldType,
    ) -> Option<bool> {
        let terminal_psi::StructuralTypeShape::Reference { referent, access } =
            self.declaration(public.as_structural()?).ok()?.shape
        else {
            return None;
        };
        self.inputs.is_package_witness(referent).then(||actual.as_structural().and_then(|id|self.declaration(id).ok()).is_some_and(|declaration|matches!(declaration.shape,terminal_psi::StructuralTypeShape::Reference{access:supplied,..} if supplied==access)))
    }
    pub fn storage_inputs(&self) -> StorageLayoutInputs<'a> {
        self.inputs
    }

    pub fn iter(&self) -> std::slice::Iter<'a, StructuralTypeDeclaration> {
        self.declarations.iter()
    }

    // Some ABI queries require the concrete calling-conventions resolver.
    // Its recursive scratch is thread-local to this borrow, never shared.
    pub fn physical(&self) -> PhysicalInput<'_, 'a> {
        match &self.physical {
            Some(physical) => PhysicalInput::Borrowed(physical),
            None => PhysicalInput::Owned(
                PhysicalGeometry::with_storage_inputs(self.declarations, self.inputs)
                    .expect("validated native catalog"),
            ),
        }
    }

    pub fn field_shape(
        &self,
        field: &StructuralFieldType,
        owner: StructuralTypeId,
    ) -> Result<calling_conventions::ValueShape, TerminalLayoutError> {
        if let StructuralFieldType::Structural(id) = field {
            return self.shape(*id);
        }
        // Scalar fields cannot follow declaration handles.
        thread_local! {static SCALARS:PhysicalGeometry<'static>=PhysicalGeometry::new(&[]).expect("empty scalar catalog");}
        SCALARS.with(|scalar| scalar.field_shape(field, owner))
    }

    /// Native layout construction rejects duplicate IDs. Projection walks can
    /// therefore resolve each path segment through the same dense table.
    pub fn indexed(&self) -> NativeDeclarations<'_> {
        NativeDeclarations {
            declarations: self.declarations,
            frozen: self.frozen,
            physical: self.physical.as_ref(),
        }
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
    type Target = [StructuralTypeDeclaration];
    fn deref(&self) -> &Self::Target {
        self.declarations
    }
}
pub enum PhysicalInput<'borrow, 'a> {
    Borrowed(&'borrow PhysicalGeometry<'a>),
    Owned(PhysicalGeometry<'a>),
}
impl<'a> std::ops::Deref for PhysicalInput<'_, 'a> {
    type Target = PhysicalGeometry<'a>;
    fn deref(&self) -> &Self::Target {
        match self {
            Self::Borrowed(layout) => layout,
            Self::Owned(layout) => layout,
        }
    }
}

impl terminal_semantics::RecordStorageResolver for &NativeGeometry<'_> {
    fn carrier_layout(
        &self,
        owner: StructuralTypeId,
        carrier: &StructuralFieldType,
    ) -> Result<Option<(u64, u64)>, StorageGeometryError> {
        let shape = self.field_shape(carrier, owner).map_err(|error| {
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

use calling_conventions::{
    ValueShape,
    terminal_layout::{OwnedSequenceLayout, TerminalLayoutError},
};

struct FrozenRow {
    position: usize,
    shape: Result<ValueShape, TerminalLayoutError>,
    borrowed: Result<ValueShape, TerminalLayoutError>,
    internal: Option<ValueShape>,
    scalar: Option<ScalarType>,
    vector: bool,
    sequence: Result<OwnedSequenceLayout, TerminalLayoutError>,
    sum: Option<usize>,
    authored: std::ops::Range<usize>,
}

// Authored offsets never depend on the traversal's conventional offset.
struct FrozenField {
    address: usize,
    storage: Result<ValueShape, TerminalLayoutError>,
    placement:
        Result<calling_conventions::terminal_layout::NativeFieldPlacement, TerminalLayoutError>,
}

type CatalogKey = ([(usize, usize); 4], bool);

struct FrozenLayout {
    key: CatalogKey,
    rows: arena::IdTable<StructuralTypeId, FrozenRow>,
    fields: Box<[FrozenField]>,
    sums: Box<[Result<calling_conventions::ConventionalSumLayout, TerminalLayoutError>]>,
}

/// The selection session keeps the catalogs alive. Store positions instead
/// of references so moving the session cannot invalidate its layout tables.
pub struct FrozenNativeGeometries {
    layouts: Box<[FrozenLayout]>,
    carriers: TargetCarrierLayout,
}

impl FrozenNativeGeometries {
    pub fn new<'a>(
        catalogs: impl Iterator<Item = (&'a [StructuralTypeDeclaration], StorageLayoutInputs<'a>)>,
        target: NativeTarget,
    ) -> Result<Self, NonDenseIdentities> {
        Self::new_parallel::<crate::function_ranges::SingleRange>(catalogs, target)
    }

    pub fn new_parallel<'a, Workers: crate::function_ranges::FunctionRanges>(
        catalogs: impl Iterator<Item = (&'a [StructuralTypeDeclaration], StorageLayoutInputs<'a>)>,
        target: NativeTarget,
    ) -> Result<Self, NonDenseIdentities> {
        let mut catalogs: Vec<_> = catalogs.collect();
        catalogs.sort_unstable_by_key(|(declarations, inputs)| {
            NativeGeometries::key(declarations, *inputs)
        });
        catalogs
            .dedup_by_key(|(declarations, inputs)| NativeGeometries::key(declarations, *inputs));
        let freeze = |position: usize| {
            let (declarations, inputs) = catalogs[position];
            let layouts =
                calling_conventions::terminal_layout::StructuralLayouts::with_storage_inputs(
                    declarations,
                    inputs,
                )?;
            Self::freeze::<Workers>(declarations, inputs, &layouts)
        };
        let layouts = if catalogs.len() == 1 {
            Box::new([freeze(0)?]) as Box<[_]>
        } else {
            crate::function_ranges::map_ranges::<Workers, _>(catalogs.len(), |range| {
                range.map(freeze).collect::<Vec<_>>()
            })
            .into_iter()
            .flatten()
            .collect::<Result<_, NonDenseIdentities>>()?
        };
        Ok(Self {
            layouts,
            carriers: runtime_abi::target_carrier_layout(target),
        })
    }

    /// Freeze disjoint rows from the same materialized catalog used for signatures.
    /// The caller keeps the declarations and storage inputs alive through lowering.
    pub fn from_layouts<Workers: crate::function_ranges::FunctionRanges>(
        declarations: &[StructuralTypeDeclaration],
        inputs: StorageLayoutInputs<'_>,
        target: NativeTarget,
        layouts: &calling_conventions::terminal_layout::StructuralLayouts<'_>,
    ) -> Result<Self, NonDenseIdentities> {
        Ok(Self {
            layouts: Box::new([Self::freeze::<Workers>(declarations, inputs, layouts)?]),
            carriers: runtime_abi::target_carrier_layout(target),
        })
    }

    fn freeze<Workers: crate::function_ranges::FunctionRanges>(
        declarations: &[StructuralTypeDeclaration],
        inputs: StorageLayoutInputs<'_>,
        layouts: &calling_conventions::terminal_layout::StructuralLayouts<'_>,
    ) -> Result<FrozenLayout, NonDenseIdentities> {
        let (parts, authored) = Workers::join(
            || {
                crate::function_ranges::map_ranges::<Workers, _>(declarations.len(), |range| {
                    range
                        .map(|position| {
                            let row = &declarations[position];
                            let id = row.id;
                            let scalar = layouts.scalar_storage_type(id);
                            let shape = layouts.shape(id);
                            // Match terminal_layout::internal_borrow_shape using the already
                            // materialized referent instead of recursively resolving it again.
                            let internal = if matches!(
                                row.shape,
                                terminal_psi::StructuralTypeShape::ElementView { access: None, .. }
                            ) {
                                Some(ValueShape::borrowed_reference(16, 8))
                            } else if scalar.is_some() {
                                Some(ValueShape::borrowed_scalar_reference())
                            } else {
                                shape.ok().map(|value| {
                                    ValueShape::borrowed_reference(value.byte_size, value.alignment)
                                })
                            };
                            let sum = row
                                .shape
                                .sum_members()
                                .is_some()
                                .then(|| layouts.sum_layout(id));
                            (
                                id,
                                FrozenRow {
                                    position,
                                    shape,
                                    internal,
                                    scalar,
                                    borrowed: layouts.formal_storage_shape(
                                        id,
                                        terminal_psi::StructuralAccess::SharedBorrow,
                                    ),
                                    vector: layouts.is_internal_vector128_type(id),
                                    sequence: layouts.owned_sequence(id),
                                    sum: None,
                                    authored: 0..0,
                                },
                                sum,
                            )
                        })
                        .collect::<Vec<_>>()
                })
            },
            || {
                // Only authored fields need the physical placement resolver.
                let mut physical = None;
                let mut fields = Vec::new();
                let mut offsets = Vec::with_capacity(declarations.len());
                for row in declarations {
                    let start = fields.len();
                    for field in row.shape.fields().filter(|field| field.storage.is_some()) {
                        if physical.is_none() {
                            physical =
                                Some(PhysicalGeometry::with_storage_inputs(declarations, inputs)?);
                        }
                        let resolver = physical.as_ref().expect("authored field resolver");
                        fields.push(FrozenField {
                            address: std::ptr::from_ref(field) as usize,
                            storage: resolver.field_storage_shape(field, row.id),
                            placement: resolver.field_placement(field, row.id, 0),
                        });
                    }
                    offsets.push(start..fields.len());
                }
                Ok::<_, NonDenseIdentities>((fields, offsets))
            },
        );
        let (fields, offsets) = authored?;
        let mut sums = Vec::new();
        let rows = arena::IdTable::from_rows(parts.into_iter().flatten().zip(offsets).map(
            |((id, mut row, sum), range)| {
                row.authored = range;
                row.sum = sum.map(|layout| {
                    sums.push(layout);
                    sums.len() - 1
                });
                (id, row)
            },
        ))?;
        Ok(FrozenLayout {
            key: NativeGeometries::key(declarations, inputs),
            rows,
            fields: fields.into_boxed_slice(),
            sums: sums.into_boxed_slice(),
        })
    }

    /// Worker-local views share all frozen columns. Concrete ABI resolvers
    /// contain mutable recursive scratch and must stay on the worker.
    pub fn worker<'a>(
        &'a self,
        catalogs: impl Iterator<Item = (&'a [StructuralTypeDeclaration], StorageLayoutInputs<'a>)>,
    ) -> Option<NativeGeometries<'a>> {
        let mut catalogs = catalogs
            .map(|(rows, inputs)| self.get(rows, inputs))
            .collect::<Option<Vec<_>>>()?;
        catalogs.sort_unstable_by_key(|geometry| {
            NativeGeometries::key(geometry.declarations, geometry.inputs)
        });
        Some(NativeGeometries { catalogs })
    }

    pub fn get<'a>(
        &'a self,
        declarations: &'a [StructuralTypeDeclaration],
        inputs: StorageLayoutInputs<'a>,
    ) -> Option<NativeGeometry<'a>> {
        let key = NativeGeometries::key(declarations, inputs);
        let slot = self
            .layouts
            .binary_search_by_key(&key, |layout| layout.key)
            .ok()?;
        Some(NativeGeometry {
            declarations,
            inputs,
            frozen: Some(&self.layouts[slot]),
            physical: None,
            carriers: self.carriers,
        })
    }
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

    pub fn for_selection(&mut self, slab: &crate::LegalizedSlab) -> Option<&NativeGeometry<'a>> {
        let (rows, inputs) = slab.header().native_layout_inputs();
        let key = Self::key(rows, inputs);
        let position = self
            .catalogs
            .binary_search_by_key(&key, |geometry| {
                Self::key(geometry.declarations, geometry.inputs)
            })
            .ok()?;
        let geometry = &mut self.catalogs[position];
        if geometry.physical.is_none()
            && slab.cold_foreign_calls.iter().any(|call| {
                !call.structural_arguments.is_empty() || call.result.structural_home().is_some()
            })
        {
            geometry.physical = Some(
                PhysicalGeometry::with_storage_inputs(geometry.declarations, geometry.inputs)
                    .ok()?,
            );
        }
        Some(geometry)
    }

    pub fn get(
        &self,
        declarations: &[StructuralTypeDeclaration],
        inputs: StorageLayoutInputs<'_>,
    ) -> Option<&NativeGeometry<'a>> {
        let key = Self::key(declarations, inputs);
        if let [only] = self.catalogs.as_slice() {
            return (Self::key(only.declarations, only.storage_inputs()) == key).then_some(only);
        }
        let position = self
            .catalogs
            .binary_search_by_key(&key, |geometry| {
                Self::key(geometry.declarations, geometry.storage_inputs())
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
pub use crate::control_flow::slab::{NativeRow, NativeRows};

pub struct NativeBlock<'a> {
    header: &'a crate::LegalizedScalarBlock,
    pub instructions: NativeRows<'a>,
}
impl std::ops::Deref for NativeBlock<'_> {
    type Target = crate::LegalizedScalarBlock;
    fn deref(&self) -> &Self::Target {
        self.header
    }
}

pub struct NativeBody<'a> {
    header: &'a crate::LegalizedScalarFunction,
    secret_values: &'a operation_operands::values::SecretValues,
    pub blocks: Box<[NativeBlock<'a>]>,
}
impl std::ops::Deref for NativeBody<'_> {
    type Target = crate::LegalizedScalarFunction;
    fn deref(&self) -> &Self::Target {
        self.header
    }
}
impl<'a> NativeBody<'a> {
    pub fn from_slab(slab: &'a crate::LegalizedSlab) -> Self {
        let header = slab.header();
        Self {
            header,
            secret_values: &slab.secret_values,
            blocks: header
                .blocks
                .iter()
                .enumerate()
                .map(|(index, block)| NativeBlock {
                    header: block,
                    instructions: slab.rows(index),
                })
                .collect(),
        }
    }
    pub fn instructions(&self) -> impl Iterator<Item = NativeRow<'a>> + '_ {
        self.blocks
            .iter()
            .flat_map(|block| block.instructions.iter())
    }
    pub fn block(&self, id: semantic_vocabulary::BlockId) -> Option<&NativeBlock<'a>> {
        self.block_index(id).map(|index| &self.blocks[index])
    }
}

pub struct NativeFunction<'a> {
    source: NativeBody<'a>,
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

impl<'a> NativeFunction<'a> {
    pub fn new(source: &'a crate::LegalizedSlab, geometry: &'a NativeGeometry<'a>) -> Self {
        Self::with_body(NativeBody::from_slab(source), geometry)
    }
    pub fn with_body(source: NativeBody<'a>, geometry: &'a NativeGeometry<'a>) -> Self {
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

    pub fn declarations(&self) -> NativeDeclarations<'a> {
        self.geometry.indexed()
    }

    pub fn secret_values(&self) -> &'a [semantic_vocabulary::ValueId] {
        &self.source.secret_values.scalars
    }

    pub fn entry_aarch64_features_bits(&self) -> u32 {
        self.source.secret_values.entry_aarch64_features_bits
    }

    pub fn secret_packed_type(&self, ty: StructuralTypeId) -> bool {
        self.source
            .secret_values
            .packed_types
            .binary_search(&ty)
            .is_ok()
    }
}

impl<'a> std::ops::Deref for NativeFunction<'a> {
    type Target = NativeBody<'a>;

    fn deref(&self) -> &Self::Target {
        &self.source
    }
}

impl<'a> NativeFunction<'a> {
    /// Every producer for this place, including duplicates in malformed inputs.
    pub fn structural_result_instructions(
        &self,
        place: semantic_vocabulary::PlaceId,
    ) -> impl Iterator<Item = NativeRow<'a>> + '_ {
        let index = self.structural_results.get_or_init(|| {
            let mut rows = Vec::new();
            for (block, body) in self.source.blocks.iter().enumerate() {
                let block = u32::try_from(block).expect("block count fits in u32");
                for (position, row) in body.instructions.iter().enumerate() {
                    if let Some(result) = row.structural_result() {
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
        let source = &self.source;
        index.get(place.get()).iter().map(move |row| {
            source.blocks[row.block as usize]
                .instructions
                .at(row.position as usize)
        })
    }

    /// Every instruction with this `OperationId`, in block/instruction order, including duplicates.
    pub fn instructions_by_operation(
        &self,
        operation: semantic_vocabulary::OperationId,
    ) -> impl Iterator<Item = NativeRow<'a>> + '_ {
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
        let source = &self.source;
        index.get(operation.get()).iter().map(move |row| {
            source.blocks[row.block as usize]
                .instructions
                .at(row.position as usize)
        })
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
        let structural = self.source.header.structural.as_ref();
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
        let source = self.source.header;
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
                for row in block.instructions.iter() {
                    match &*row.kind() {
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
                        | crate::LegalizedScalarInstructionKind::WideIntegerConstant { .. }
                        | crate::LegalizedScalarInstructionKind::BooleanNot { .. }
                        | crate::LegalizedScalarInstructionKind::IntegerWiden { .. }
                        | crate::LegalizedScalarInstructionKind::ScalarRepresentationView { .. }
                        | crate::LegalizedScalarInstructionKind::ScalarSelect { .. }
                        | crate::LegalizedScalarInstructionKind::ScalarClassify { .. }
                        | crate::LegalizedScalarInstructionKind::ScalarDeclassify { .. }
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
pub struct NativeDeclarations<'a> {
    declarations: &'a [StructuralTypeDeclaration],
    frozen: Option<&'a FrozenLayout>,
    physical: Option<&'a PhysicalGeometry<'a>>,
}
impl<'a> NativeDeclarations<'a> {
    fn declaration(
        &self,
        id: StructuralTypeId,
    ) -> Result<&'a StructuralTypeDeclaration, TerminalLayoutError> {
        if let Some(layout) = self.frozen {
            return layout
                .rows
                .get(id)
                .map(|row| &self.declarations[row.position])
                .ok_or(TerminalLayoutError::UnknownStructuralType(id));
        }
        self.physical.expect("prepared geometry").declaration(id)
    }
}

impl<'a> terminal_semantics::StructuralDeclarations<'a> for NativeDeclarations<'a> {
    fn find_declaration(&self, id: StructuralTypeId) -> Option<&'a StructuralTypeDeclaration> {
        self.declaration(id).ok()
    }

    fn any_with_id(
        &self,
        id: StructuralTypeId,
        predicate: impl Fn(&StructuralTypeDeclaration) -> bool,
    ) -> bool {
        self.declaration(id).ok().is_some_and(predicate)
    }

    fn unique(&self, id: StructuralTypeId) -> Option<&'a StructuralTypeDeclaration> {
        self.declaration(id).ok()
    }

    fn representation_view(
        &self,
        view: StructuralTypeId,
        stored: Option<ScalarType>,
    ) -> Option<&'a StructuralTypeDeclaration> {
        let declaration = self.declaration(view).ok()?;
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
        let carrier = self.declaration(field.inline_carrier?).ok()?;
        terminal_semantics::inline_carrier_declaration(std::iter::once(carrier), field)
    }

    fn leaf_declaration(
        &self,
        field_type: &StructuralFieldType,
    ) -> Option<&'a StructuralTypeDeclaration> {
        if let StructuralFieldType::Structural(id) = field_type {
            return self.declaration(*id).ok();
        }
        field_type.leaf_declaration(self.declarations.iter())
    }
}

#[cfg(test)]
mod tests;
