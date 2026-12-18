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
}

struct StructuralProducer {
    place: semantic_vocabulary::PlaceId,
    block: usize,    // Index into `source.blocks`.
    position: usize, // Index into `source.blocks[block].instructions`.
}

impl<'a, T> NativeInput<'a, T> {
    pub fn new(source: &'a T, geometry: &'a NativeGeometry<'a>) -> Self {
        Self {
            source,
            geometry,
            structural_results: std::sync::OnceLock::new(),
        }
    }

    pub const fn geometry(&self) -> &'a NativeGeometry<'a> {
        self.geometry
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
}

#[cfg(test)]
mod tests;
