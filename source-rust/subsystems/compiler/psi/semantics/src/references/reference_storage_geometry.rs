// Computes physical byte sizes, alignments, field offsets, byte windows, and
// storage-recast compatibility for structural types and projection paths.

use semantic_vocabulary::{
    AuthoredFieldStorage, ScalarApplicationId, ScalarType, StructuralTypeId, TargetCarrierLayout,
};
use terminal_psi::{
    LayoutApplicationId, StructuralFieldDeclaration, StructuralFieldType, StructuralPathSegment,
    StructuralRecordStorage, StructuralTypeDeclaration, StructuralTypeShape,
    TargetLayoutRealization,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ReferenceStorageProjection {
    pub byte_offset: u64,           // Byte offset from the enclosing root storage.
    pub logical_scalar: ScalarType, // Declared scalar type presented to the program.
    pub stored_scalar: ScalarType, // Physical scalar codec stored at `byte_offset` (may differ from `logical_scalar` under authored storage).
}

pub enum ReferenceScalarStorage<'recipe> {
    Contiguous(ReferenceStorageProjection),
    Fragmented {
        byte_offset: u64, // Base offset of the record containing the bit fragments.
        logical_scalar: ScalarType,
        fragments: &'recipe semantic_vocabulary::AuthoredBitFragments,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ReferenceStorageRegion {
    pub byte_offset: u64, // Static byte offset from the enclosing root.
    pub byte_length: u64, // Contiguous footprint in bytes.
    pub scalar: Option<ReferenceStorageProjection>, // Present when the path terminates at a contiguous scalar cell.
    pub array: Option<ReferenceArrayWindow>, // Present when the path terminates at a `FixedRange` slice of a fixed array.
}

impl ReferenceStorageRegion {
    /// A base divisible by `base_alignment` and shifted by `byte_offset`
    /// retains the smaller of their powers of two. Offset zero keeps the
    /// entire base guarantee, including for the first field of a record.
    pub fn alignment_at(&self, base_alignment: u64) -> Option<u64> {
        base_alignment.is_power_of_two().then(|| {
            1u64 << base_alignment
                .trailing_zeros()
                .min(self.byte_offset.trailing_zeros())
        })
    }
}

/// Byte indices that can present one reference in a contiguous array field.
/// The base allocation supplies the alignment; the field offset determines
/// the required residue of a start measured from the field.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ReferenceByteWindow {
    pub(crate) extent: u64, // Total byte length of the backing `[u8; extent]` array.
    pub(crate) target_size: u64, // Exact byte size required for `end - start`.
    pub(crate) target_alignment: u64, // Required power-of-two alignment of the recast target.
    pub(crate) start_residue: u64, // Required `start % target_alignment` so `field_offset + start` is aligned.
}

impl ReferenceByteWindow {
    /// Every start allowed by the proved layout must also work on this target.
    pub fn covers(&self, proved: &Self) -> bool {
        self.extent >= proved.extent
            && self.target_size == proved.target_size
            && self.target_alignment.is_power_of_two()
            && proved.target_alignment.is_power_of_two()
            && proved.target_alignment >= self.target_alignment
            && proved.start_residue % self.target_alignment == self.start_residue
    }

    pub fn accepts(&self, start: u64, end: u64) -> bool {
        end <= self.extent
            && end.checked_sub(start) == Some(self.target_size)
            && start.checked_rem(self.target_alignment) == Some(self.start_residue)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ReferenceArrayWindow {
    pub declaration: StructuralTypeId,
    pub byte_offset: u64,
    pub byte_length: u64,
}

fn align(offset: u64, alignment: u64) -> Option<u64> {
    offset
        .checked_add(alignment.checked_sub(1)?)
        .map(|value| value / alignment * alignment)
}

fn scalar_geometry(scalar: ScalarType) -> Option<(u64, u64)> {
    let width = u64::from(crate::reference_storage_byte_width(scalar)?);
    Some((width, width))
}

// Placement follows the existing native default, not the stricter
// byte-view codec query. Address placement remains target-owned.
fn primitive_scalar_geometry(
    scalar: ScalarType,
    carriers: Option<TargetCarrierLayout>,
) -> Result<(u64, u64), StorageGeometryError> {
    scalar_placement(
        scalar,
        carriers,
        layout_planning::standalone_integer_geometry,
    )
}

fn scalar_placement(
    scalar: ScalarType,
    carriers: Option<TargetCarrierLayout>,
    integer_geometry: fn(u16) -> Option<layout_plans::StorageGeometry>,
) -> Result<(u64, u64), StorageGeometryError> {
    match scalar {
        ScalarType::Integer(integer) if integer.is_address() => {
            let carriers = carriers.ok_or(StorageGeometryError::MissingCarrierLayout)?;
            carrier_geometry(carriers.pointer_byte_size, carriers.pointer_byte_alignment)
        }
        ScalarType::Integer(integer) => {
            let layout = semantic_vocabulary::ClosedIntegerType::try_from(integer)
                .ok()
                .and_then(|closed| integer_geometry(closed.bits()))
                .ok_or(StorageGeometryError::UnsupportedScalar(scalar))?;
            Ok((layout.byte_size, layout.byte_alignment))
        }
        ScalarType::UnsizedBoolean => Err(StorageGeometryError::UnsupportedScalar(scalar)),
        ScalarType::BooleanBits(width) => integer_geometry(width.bits())
            .map(|geometry| (geometry.byte_size, geometry.byte_alignment))
            .ok_or(StorageGeometryError::UnsupportedScalar(scalar)),
        ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary32) => Ok((4, 4)),
        ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary64) => Ok((8, 8)),
        ScalarType::Callable(_) => Ok((8, 8)),
    }
}

/// Physical record-field geometry before the layout policy places the field.
pub fn scalar_field_storage_geometry(
    scalar: ScalarType,
    carriers: Option<TargetCarrierLayout>,
) -> Result<(u64, u64), StorageGeometryError> {
    scalar_placement(scalar, carriers, layout_planning::field_integer_geometry)
}

// Borrow the extent lookup across the recursive walk. Its closure type varies
// by caller but does not change how fields, arrays and sums are laid out.
fn field_geometry<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    owner: StructuralTypeId,
    field: &StructuralFieldDeclaration,
    storage: Option<&AuthoredFieldStorage>,
    active: &mut Vec<StructuralTypeId>,
    carriers: Option<TargetCarrierLayout>,
    records: &impl RecordStorageResolver,
    extents: &mut impl FnMut(ScalarApplicationId) -> Result<Option<u64>, StorageGeometryError>,
) -> Result<Option<(u64, u64)>, StorageGeometryError> {
    if let Some(scalar) = field.field_type.scalar_type() {
        return scalar_field_storage_geometry(
            storage
                .and_then(AuthoredFieldStorage::stored_scalar)
                .unwrap_or(scalar),
            carriers,
        )
        .map(Some);
    }
    if let Some(carrier) = field.field_type.byte_sequence_carrier() {
        if let Some(layout) = physical_carrier_geometry(records, owner, &field.field_type)? {
            return Ok(Some(layout));
        }
        return byte_sequence_geometry(carrier, carriers).map(Some);
    }
    match field.field_type {
        StructuralFieldType::Structural(child) => {
            geometry(types, child, active, carriers, records, extents)
        }
        // Callers skip erased-relevance fields before requesting physical
        // layout; a live field carrying `Erased` storage is malformed.
        StructuralFieldType::Erased { .. } => {
            Err(StorageGeometryError::InvalidRecordStorage(owner))
        }
        StructuralFieldType::Scalar(_)
        | StructuralFieldType::Atomic(_)
        | StructuralFieldType::AtomicBoundedInteger(_)
        | StructuralFieldType::BoundedInteger(_)
        | StructuralFieldType::RefinedScalar(_)
        | StructuralFieldType::IeeeFloat(_)
        | StructuralFieldType::ByteSequence(_)
        | StructuralFieldType::PredicateByteSequence { .. } => {
            unreachable!("scalar and byte sequence fields are handled above")
        }
    }
}

pub use terminal_psi::layouts::record_storage::{RecordStorageResolver, StorageGeometryError};

pub struct UnselectedRecordStorage;

impl RecordStorageResolver for UnselectedRecordStorage {
    fn realization(
        &self,
        record: StructuralTypeId,
        _application: LayoutApplicationId,
    ) -> Result<&TargetLayoutRealization, StorageGeometryError> {
        Err(StorageGeometryError::UnresolvedLayout(record))
    }
}

/// Source bits an explicit fragment recipe must cover. A refinement limits
/// the admissible values of its declared scalar carrier and preserves its width.
pub(crate) fn reference_field_representation_width<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    field: &StructuralFieldType,
) -> Option<u64> {
    let scalar = field.scalar_type().or_else(|| {
        let identity = field.as_structural()?;
        let StructuralTypeShape::PrimitiveScalar(scalar) =
            crate::structural_declaration(types, identity)?.shape
        else {
            return None;
        };
        Some(scalar)
    })?;
    match scalar {
        // Code references keep their contract and custody; numeric fragments
        // cannot represent that association. Unsized Booleans have no storage width.
        ScalarType::UnsizedBoolean | ScalarType::Callable(_) => None,
        ScalarType::BooleanBits(width) => Some(u64::from(width.bits())),
        ScalarType::Integer(integer) => Some(u64::from(integer.bits()?)),
        ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary32) => Some(32),
        ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary64) => Some(64),
    }
}

/// Compute and check a retained storage recipe against its actual field.
/// The caller supplies child geometry from its own immutable target and
/// selected-layout context; foreign validation keeps its boundary policy.
pub fn authored_field_storage_extent<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    field: &terminal_psi::StructuralFieldDeclaration,
    storage: &AuthoredFieldStorage,
    record_size: u64,
    mut child_layout: impl FnMut(StructuralTypeId) -> Option<(u64, u64)>,
) -> Result<Option<(u64, u64)>, &'static str> {
    use semantic_vocabulary::AuthoredFieldStorage;

    let scalar = field
        .field_type
        .scalar_type()
        .or_else(|| field.field_type.atomic_scalar_type());
    let mut declared_layout = || {
        if let Some(scalar) = scalar {
            let width = u64::from(crate::reference_storage_byte_width(scalar)?);
            return Some((width, width));
        }
        let child = field.field_type.as_structural()?;
        child_layout(child)
    };
    let (offset, extent) = match storage {
        AuthoredFieldStorage::Fragmented(recipe) => {
            validate_storage_fragments(types.clone(), field, recipe, record_size)?;
            return Ok(None);
        }
        AuthoredFieldStorage::Scalar {
            byte_offset,
            stored_scalar: Some(stored),
        } => {
            let logical = scalar
                .or_else(|| {
                    let id = field.field_type.as_structural()?;
                    match crate::structural_declaration(types.clone(), id)?.shape {
                        StructuralTypeShape::PrimitiveScalar(scalar) => Some(scalar),
                        _ => None,
                    }
                })
                .ok_or("encoded field requires a scalar referent")?;
            let width = crate::reference_storage_byte_width(*stored)
                .ok_or("encoded field has no contiguous scalar footprint")?;
            if matches!(logical, ScalarType::Integer(_)) && logical != *stored {
                return Err("whole integer field storage must match its declared type");
            }
            if !crate::reference_storage_view_is_compatible(*stored, logical) {
                return Err("encoded field footprint or interpretation is incompatible");
            }
            (byte_offset, Some(u64::from(width)))
        }
        AuthoredFieldStorage::Scalar {
            byte_offset,
            stored_scalar: None,
        }
        | AuthoredFieldStorage::Direct { byte_offset } => {
            (byte_offset, declared_layout().map(|(size, _)| size))
        }
        AuthoredFieldStorage::Repeated {
            byte_offset,
            element_stride,
        } => {
            let Some(array) = field.field_type.as_structural() else {
                return Err("repeated field requires a fixed array");
            };
            let Some(StructuralTypeShape::FixedArray { element, length }) =
                crate::structural_declaration(types.clone(), array)
                    .map(|declaration| &declaration.shape)
            else {
                return Err("repeated field requires a fixed array");
            };
            if let Some((size, alignment)) = child_layout(*element)
                && (alignment == 0
                    || *element_stride < size
                    || *element_stride % alignment != 0
                    || *byte_offset % alignment != 0)
            {
                return Err("repeated field stride overlaps or misaligns its elements");
            }
            let length = length
                .literal()
                .ok_or("authored repeated storage requires a closed array extent")?;
            let extent = length
                .checked_mul(*element_stride)
                .ok_or("repeated field extent overflows")?;
            (byte_offset, Some(extent))
        }
    };
    if extent.is_some_and(|extent| {
        !offset
            .checked_add(extent)
            .is_some_and(|end| !(end > record_size))
    }) {
        return Err("authored field extent exceeds its record storage");
    }
    Ok(extent.map(|extent| (*offset, extent)))
}

fn validate_storage_fragments<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    field: &terminal_psi::StructuralFieldDeclaration,
    recipe: &semantic_vocabulary::AuthoredBitFragments,
    record_size: u64,
) -> Result<(), &'static str> {
    let source_width = reference_field_representation_width(types, &field.field_type)
        .ok_or("fragmented field requires a known scalar representation width")?;
    recipe.validate(source_width, record_size)
}

/// Classify the representation source of one field. This describes
/// geometry only; an explicit child still needs the caller's exact
/// selected realization and supplies no storage or access permission.
pub fn schema_field_layout_source(
    module: &terminal_psi::TerminalModule,
    field: &terminal_psi::StructuralFieldType,
    records: &impl RecordStorageResolver,
) -> Result<terminal_psi::TargetLayoutFieldLayoutSource, StorageGeometryError> {
    use terminal_psi::{ByteSequenceCarrier, TargetLayoutFieldLayoutSource};
    if field.scalar_type().is_some()
        || matches!(
            field.byte_sequence_carrier(),
            Some(ByteSequenceCarrier::BoundedOwned { .. })
        )
    {
        return Ok(TargetLayoutFieldLayoutSource::Scalar);
    }
    let Some(mut identity) = field.as_structural() else {
        return Ok(TargetLayoutFieldLayoutSource::Default);
    };
    // Each step follows one array child. A chain longer than the
    // declaration roster repeats a type, without whole-module scratch.
    let mut remaining = module.types.structural_types.len();
    loop {
        let declaration = module
            .structural_type(identity)
            .ok_or(StorageGeometryError::MissingType(identity))?;
        if remaining == 0 {
            return Err(StorageGeometryError::RecursiveType(identity));
        }
        remaining -= 1;
        match &declaration.shape {
            StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedOwned { .. }) => {
                return Ok(TargetLayoutFieldLayoutSource::Scalar);
            }
            StructuralTypeShape::FixedArray { element, length } if length.literal().is_some() => {
                identity = *element;
            }
            StructuralTypeShape::Record {
                storage: StructuralRecordStorage::TargetLayout(application),
                ..
            }
            | StructuralTypeShape::TargetSum {
                storage: terminal_psi::StructuralSumStorage::Target(application),
                ..
            } => {
                records.realization(identity, *application)?;
                return Ok(TargetLayoutFieldLayoutSource::Explicit);
            }
            _ => break,
        }
    }
    Ok(TargetLayoutFieldLayoutSource::Default)
}

pub struct ReferenceRecordField<'storage> {
    pub declaration: &'storage StructuralFieldDeclaration,
    pub storage: Option<&'storage AuthoredFieldStorage>,
    pub byte_offset: Option<u64>,
    pub byte_size: u64,
    pub byte_alignment: u64,
    pub repeated: Option<ReferenceRepeatedField>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ReferenceRepeatedField {
    pub element_size: u64,
    pub element_count: u64,
    pub element_stride: u64,
}

enum StorageRegionStep<'p> {
    Region(StructuralTypeId, &'p [StructuralPathSegment]),
    ByteElement,
}

// Merge by (start, end) so an empty span precedes a live span at the same offset.
fn sum_spans_cover_storage<'spans>(
    mut shared: &'spans [(u64, u64)],
    mut payload: &'spans [(u64, u64)],
    storage_size: u64,
) -> bool {
    let mut cursor = 0;
    while !shared.is_empty() || !payload.is_empty() {
        let spans = if payload.is_empty() || (!shared.is_empty() && shared[0] <= payload[0]) {
            &mut shared
        } else {
            &mut payload
        };
        let (start, end) = spans[0];
        if start != cursor {
            return false;
        }
        cursor = end;
        *spans = &spans[1..];
    }
    cursor == storage_size
}

pub struct ReferenceStorageGeometry<Types, Extents, Records = UnselectedRecordStorage> {
    types: Types,
    extents: Extents, // Resolves `ArrayExtent::Application` extents on demand.
    carriers: Option<TargetCarrierLayout>, // Target pointer/descriptor/tag sizes; `None` rejects target-dependent shapes.
    records: Records, // Resolves `TargetLayout` record realizations and optional physical carrier overrides.
}

impl<'types, Types, Extents> ReferenceStorageGeometry<Types, Extents, UnselectedRecordStorage>
where
    Types: crate::StructuralDeclarations<'types>,
    Extents: FnMut(ScalarApplicationId) -> Result<u64, StorageGeometryError>,
{
    pub fn new(types: Types, extents: Extents) -> Self {
        Self {
            types,
            extents,
            carriers: None,
            records: UnselectedRecordStorage,
        }
    }
}

impl<'types, Types, Extents, Records> ReferenceStorageGeometry<Types, Extents, Records>
where
    Types: crate::StructuralDeclarations<'types>,
    Extents: FnMut(ScalarApplicationId) -> Result<u64, StorageGeometryError>,
    Records: RecordStorageResolver,
{
    pub fn with_record_storage<Selected: RecordStorageResolver>(
        self,
        records: Selected,
    ) -> ReferenceStorageGeometry<Types, Extents, Selected> {
        ReferenceStorageGeometry {
            types: self.types,
            extents: self.extents,
            carriers: self.carriers,
            records,
        }
    }

    pub fn with_target_carriers(mut self, carriers: Option<TargetCarrierLayout>) -> Self {
        self.carriers = carriers;
        self
    }

    pub fn dependencies(
        &self,
        root: StructuralTypeId,
    ) -> Result<Vec<ScalarApplicationId>, StorageGeometryError> {
        let mut dependencies = Vec::new();
        geometry(
            self.types.clone(),
            root,
            &mut Vec::new(),
            self.carriers,
            &self.records,
            &mut |application| {
                if !dependencies.contains(&application) {
                    dependencies.push(application);
                }
                Ok(None)
            },
        )?;
        Ok(dependencies)
    }

    pub fn layout(&mut self, root: StructuralTypeId) -> Result<(u64, u64), StorageGeometryError> {
        geometry(
            self.types.clone(),
            root,
            &mut Vec::new(),
            self.carriers,
            &self.records,
            &mut |application| (self.extents)(application).map(Some),
        )?
        .ok_or(StorageGeometryError::UnresolvedLayout(root))
    }

    pub fn sum_layout(
        &mut self,
        root: StructuralTypeId,
    ) -> Result<layout_plans::ConventionalSumGeometry, StorageGeometryError> {
        let declaration = crate::structural_declaration(self.types.clone(), root)
            .ok_or(StorageGeometryError::MissingType(root))?;
        let (fields, cases) = match &declaration.shape {
            StructuralTypeShape::Sum { cases } => (&[][..], cases),
            StructuralTypeShape::Mixed { fields, cases }
            | StructuralTypeShape::TargetSum { fields, cases, .. } => (fields.as_slice(), cases),
            _ => return Err(StorageGeometryError::UnsupportedType(root)),
        };
        sum_layout(
            self.types.clone(),
            root,
            fields,
            cases,
            &mut vec![root],
            self.carriers,
            &self.records,
            &mut |application| (self.extents)(application).map(Some),
        )?
        .ok_or(StorageGeometryError::UnresolvedLayout(root))
    }

    pub fn region(
        &mut self,
        root: StructuralTypeId,
        path: &[StructuralPathSegment],
    ) -> Option<ReferenceStorageRegion> {
        self.region_from_steps(root, path)
    }

    pub(crate) fn region_from_steps<'path>(
        &mut self,
        root: StructuralTypeId,
        path: impl IntoIterator<Item = &'path StructuralPathSegment>,
    ) -> Option<ReferenceStorageRegion> {
        storage_region(
            self.types.clone(),
            root,
            path,
            &self.records,
            self.carriers,
            &mut self.extents,
        )
    }

    fn step_to_storage_region<'p>(
        &self,
        mut region: StructuralTypeId,
        path: &'p [StructuralPathSegment],
    ) -> Option<StorageRegionStep<'p>> {
        let mut start = 0;
        for (position, segment) in path.iter().enumerate() {
            if !matches!(
                segment,
                StructuralPathSegment::Referent
                    | StructuralPathSegment::FixedIndex(_)
                    | StructuralPathSegment::RuntimeIndex { .. }
            ) {
                continue;
            }
            let parent = crate::runtime_structural_path_tip(
                self.types.clone(),
                region,
                &path[start..position],
            )?;
            match (&parent.shape, segment) {
                (
                    StructuralTypeShape::Reference { referent, .. },
                    StructuralPathSegment::Referent,
                ) => region = *referent,
                (
                    StructuralTypeShape::ElementView { element, .. },
                    StructuralPathSegment::FixedIndex(_)
                    | StructuralPathSegment::RuntimeIndex { .. },
                ) => region = *element,
                (
                    shape,
                    StructuralPathSegment::FixedIndex(_)
                    | StructuralPathSegment::RuntimeIndex { .. },
                ) if shape.is_borrowed_byte_carrier() => {
                    return Some(StorageRegionStep::ByteElement);
                }
                (_, StructuralPathSegment::Referent) => return None,
                (
                    StructuralTypeShape::Opaque
                    | StructuralTypeShape::BorrowingOpaque { .. }
                    | StructuralTypeShape::Reference { .. }
                    | StructuralTypeShape::PrimitiveScalar(..)
                    | StructuralTypeShape::ByteSequence(..)
                    | StructuralTypeShape::ElementView { .. }
                    | StructuralTypeShape::Record { .. }
                    | StructuralTypeShape::FixedArray { .. }
                    | StructuralTypeShape::Sum { .. }
                    | StructuralTypeShape::Mixed { .. }
                    | StructuralTypeShape::TargetSum { .. }
                    | StructuralTypeShape::AtomicCell(..)
                    | StructuralTypeShape::TypeParameter,
                    StructuralPathSegment::AllElements
                    | StructuralPathSegment::Case(..)
                    | StructuralPathSegment::Field(..)
                    | StructuralPathSegment::FixedIndex(..)
                    | StructuralPathSegment::FixedRange { .. }
                    | StructuralPathSegment::RuntimeIndex { .. }
                    | StructuralPathSegment::RepresentationView { .. },
                ) => continue,
            }
            start = position + 1;
        }
        Some(StorageRegionStep::Region(region, &path[start..]))
    }

    /// Limit an observation to the geometry of its declared storage region.
    /// Following a pointer starts a new region. A slice's first element
    /// belongs to its backing allocation; the descriptor layout says nothing
    /// about that element's address. This limit alone proves no alignment.
    pub fn location_alignment_limit(
        &mut self,
        region: StructuralTypeId,
        path: &[StructuralPathSegment],
    ) -> Option<u64> {
        let (region, path) = match self.step_to_storage_region(region, path)? {
            StorageRegionStep::ByteElement => return Some(1),
            StorageRegionStep::Region(region, path) => (region, path),
        };
        let (_, base) = self.layout(region).ok()?;
        let projected = self
            .region(region, path)
            .and_then(|region| region.alignment_at(base));
        let leaf = match crate::primitive_read_projection_type(self.types.clone(), region, path) {
            Some(scalar) => primitive_scalar_geometry(scalar, self.carriers).ok()?.1,
            None => {
                let leaf = crate::runtime_structural_path_tip(self.types.clone(), region, path)?;
                self.layout(leaf.id).ok()?.1
            }
        };
        Some(leaf.min(projected.unwrap_or(base)))
    }

    /// Guaranteed alignment of `(region, path)` implied by its enclosing
    /// storage type layout and static byte offset, without clamping to a
    /// smaller leaf type alignment (for example, a `[u8; 512]` field at offset
    /// 0 of a 16-byte-aligned `LayoutStorage`).
    pub fn guaranteed_storage_alignment(
        &mut self,
        region: StructuralTypeId,
        path: &[StructuralPathSegment],
    ) -> Option<u64> {
        let (region, path) = match self.step_to_storage_region(region, path)? {
            StorageRegionStep::ByteElement => return Some(1),
            StorageRegionStep::Region(region, path) => (region, path),
        };
        let (_, base) = self.layout(region).ok()?;
        self.region(region, path)?.alignment_at(base)
    }

    pub(crate) fn source_compatible(
        &mut self,
        source: StructuralTypeId,
        reference: StructuralTypeId,
        stored: Option<ScalarType>,
    ) -> bool {
        self.source_representation_compatible(source, reference, stored, false)
    }

    fn source_representation_compatible(
        &mut self,
        source: StructuralTypeId,
        reference: StructuralTypeId,
        stored: Option<ScalarType>,
        captured_geometry_matches: bool,
    ) -> bool {
        let Some(StructuralTypeShape::Reference { referent, access }) =
            crate::structural_shape(self.types.clone(), reference)
        else {
            return false;
        };
        let Some(source_shape) = crate::structural_shape(self.types.clone(), source) else {
            return false;
        };
        let byte_endpoint = matches!(source_shape, StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(integer))
        if !integer.is_address() && integer.bits() == Some(8)
            && integer.sign() == semantic_vocabulary::IntegerSign::Unsigned);
        let Some(target) = crate::structural_shape(self.types.clone(), *referent) else {
            return false;
        };
        match (stored, target) {
            (Some(stored), StructuralTypeShape::PrimitiveScalar(logical)) => {
                let StructuralTypeShape::PrimitiveScalar(source) = source_shape else {
                    return false;
                };
                Self::scalar_source_representation_compatible(*source, *logical, stored)
            }
            (None, terminal_psi::record_or_fixed_array_shape_pattern!())
            | (None, StructuralTypeShape::Sum { .. }) => {
                use crate::references::reference_views::{
                    is_byte_scalar, plain_storage, storage_scalars_satisfy,
                };

                if !plain_storage(self.types.clone(), *referent, &mut Vec::new()) {
                    return false;
                }
                if byte_endpoint {
                    return true;
                }
                let mut target_byte_scalars: Option<bool> = None;
                let mut is_target_byte_scalars = |types: Types| {
                    *target_byte_scalars.get_or_insert_with(|| {
                        storage_scalars_satisfy(types, *referent, &mut Vec::new(), &is_byte_scalar)
                    })
                };
                let readable_bytes = source != *referent
                    && matches!(access, terminal_psi::reading_borrow_pair_pattern!())
                    && is_target_byte_scalars(self.types.clone());
                let coverage = if readable_bytes {
                    self.fragmented_record_bytes_are_initialized(source)
                } else {
                    None
                };
                if coverage == Some(false) {
                    return false;
                }
                let shared_fragments = *access == terminal_psi::StructuralAccess::SharedBorrow
                    && coverage == Some(true);
                let readable_sum = *access == terminal_psi::StructuralAccess::SharedBorrow
                    && self.sum_bytes_are_initialized(source) == Some(true);
                if !shared_fragments
                    && !readable_sum
                    && !plain_storage(self.types.clone(), source, &mut Vec::new())
                {
                    return false;
                }
                if let (Ok(source_layout), Ok(target_layout)) =
                    (self.layout(source), self.layout(*referent))
                    && (source_layout == target_layout
                        || (source_layout.0 == target_layout.0
                            && target_layout.1 != 0
                            && source_layout.1.is_multiple_of(target_layout.1)
                            && is_target_byte_scalars(self.types.clone())))
                {
                    if readable_bytes
                        && !shared_fragments
                        && !readable_sum
                        && self.tight_readable_structural_byte_extent(source, &mut Vec::new())
                            != Some(source_layout.0)
                    {
                        return false;
                    }
                    return true;
                }
                // The captured address may be more aligned than its type.
                // Every byte must still belong to the source representation.
                captured_geometry_matches
                    && crate::representation_element_layout(self.types.clone(), source)
                        .is_some_and(|layout| layout.is_tightly_tiled())
            }
            _ => false,
        }
    }

    /// Every possible case must initialize the complete region before a reader
    /// may observe it as plain bytes. Padding or an inactive payload cannot
    /// supply missing bytes in a different case.
    pub(super) fn sum_bytes_are_initialized(&mut self, owner: StructuralTypeId) -> Option<bool> {
        let value_type = crate::structural_declaration(self.types.clone(), owner)?;
        let StructuralTypeShape::TargetSum {
            fields,
            cases,
            storage,
        } = &value_type.shape
        else {
            return None;
        };
        let realized;
        let layout = match storage {
            terminal_psi::StructuralSumStorage::Resolved(layout) => layout.as_ref(),
            terminal_psi::StructuralSumStorage::Target(_) => {
                realized = self.sum_layout(owner).ok()?;
                &realized
            }
        };
        let size_of = |field: &StructuralFieldDeclaration| {
            // Ordinary shared reads cannot observe an atomic cell through its bytes.
            if matches!(
                field.field_type,
                StructuralFieldType::Atomic(_) | StructuralFieldType::AtomicBoundedInteger(_)
            ) {
                return None;
            }
            if let Some(scalar) = field.field_type.scalar_type() {
                return crate::reference_storage_byte_width(scalar).map(u64::from);
            }
            let child = field.field_type.as_structural()?;
            let layout = crate::representation_element_layout(self.types.clone(), child)?;
            layout.is_tightly_tiled().then_some(layout.size)
        };
        let write_spans = |fields: &[StructuralFieldDeclaration],
                           offsets: &[u64],
                           spans: &mut [(u64, u64)]|
         -> Option<()> {
            let mut live = fields.iter().filter(|field| !field.relevance.is_erased());
            for (&offset, span) in offsets.iter().zip(spans) {
                *span = (offset, offset.checked_add(size_of(live.next()?)?)?);
            }
            live.next().is_none().then_some(())
        };

        // Keep the tag and shared fields sorted across cases. Only the widest
        // live payload needs room after them, even when cases share offsets.
        let shared_len = layout.common_field_offsets.len() + 1;
        let widest = layout
            .case_field_offsets
            .iter()
            .take(cases.len())
            .map(Vec::len)
            .max()
            .unwrap_or(0);
        let count = shared_len + widest;
        let mut inline = [(0, 0); 8];
        let mut large;
        let scratch = if count <= inline.len() {
            &mut inline[..count]
        } else {
            large = vec![(0, 0); count];
            &mut large[..]
        };
        let (shared, payload) = scratch.split_at_mut(shared_len);
        shared[0] = (
            layout.tag_byte_offset,
            layout.tag_byte_offset.checked_add(layout.tag.byte_size)?,
        );
        write_spans(fields, &layout.common_field_offsets, &mut shared[1..])?;
        shared.sort_unstable();

        for (ordinal, case) in cases.iter().enumerate() {
            let offsets = layout.case_field_offsets.get(ordinal)?;
            let spans = &mut payload[..offsets.len()];
            write_spans(&case.fields, offsets, spans)?;
            spans.sort_unstable();
            if !sum_spans_cover_storage(shared, spans, layout.storage.byte_size) {
                return Some(false);
            }
        }
        Some(true)
    }

    /// A shared byte view can read a packed scalar even when its width is less
    /// than one byte. Every bit in the selected record must have a readable owner.
    pub(super) fn fragmented_record_bytes_are_initialized(
        &mut self,
        source: StructuralTypeId,
    ) -> Option<bool> {
        let mut visited = Vec::new();
        self.fragmented_record_bytes_are_initialized_inner(source, &mut visited)
    }

    fn tight_readable_structural_byte_extent(
        &mut self,
        child: StructuralTypeId,
        visited: &mut Vec<StructuralTypeId>,
    ) -> Option<u64> {
        if visited.contains(&child) {
            return None;
        }
        if let Some(layout) = crate::representation_element_layout(self.types.clone(), child)
            .filter(|layout| layout.is_tightly_tiled())
        {
            return Some(layout.size);
        }
        let value_type = crate::structural_declaration(self.types.clone(), child)?;
        visited.push(child);
        let extent = match &value_type.shape {
            StructuralTypeShape::Sum { .. } => terminal_psi::sum_zero_sentinel_total_integer_by(
                |id| self.types.find_declaration(id),
                value_type,
            )
            .and_then(|integer| crate::reference_storage_byte_width(ScalarType::Integer(integer)))
            .map(u64::from),
            StructuralTypeShape::Record { fields, storage } => {
                if self.fragmented_record_bytes_are_initialized_inner(child, visited) == Some(true)
                {
                    self.layout(child).ok().map(|(size, _)| size)
                } else {
                    self.direct_record_tight_byte_extent(child, fields, storage, visited)
                }
            }
            StructuralTypeShape::FixedArray {
                element,
                length: terminal_psi::ArrayExtent::Literal(count),
            } => {
                let element_extent = self.tight_readable_structural_byte_extent(*element, visited);
                let element_layout = self.layout(*element).ok();
                match (element_extent, element_layout) {
                    (Some(extent), Some((size, align)))
                        if size == extent && align != 0 && extent.is_multiple_of(align) =>
                    {
                        extent.checked_mul(*count)
                    }
                    _ => None,
                }
            }
            _ => None,
        };
        visited.pop();
        extent
    }

    fn direct_record_tight_byte_extent(
        &mut self,
        source: StructuralTypeId,
        fields: &'types [StructuralFieldDeclaration],
        storage: &StructuralRecordStorage,
        visited: &mut Vec<StructuralTypeId>,
    ) -> Option<u64> {
        let (size, selected_fields) = match storage {
            StructuralRecordStorage::TargetLayout(id) => {
                let realization = self.records.realization(source, *id).ok()?;
                (
                    realization.storage.byte_size,
                    Some(realization.fields.clone()),
                )
            }
            StructuralRecordStorage::Authored(record) => (record.byte_size, None),
            StructuralRecordStorage::Packed | StructuralRecordStorage::FiniteFamily => {
                let (size, _) = self.layout(source).ok()?;
                (size, None)
            }
            _ => return None,
        };
        let mut occupied = Vec::new();
        let mut default_offset = 0u64;
        for field in fields.iter().filter(|field| !field.relevance.is_erased()) {
            let (offset, stored_scalar) = match selected_fields.as_ref() {
                Some(rows) => {
                    let row = rows.iter().find(|row| row.field == field.id)?;
                    if matches!(
                        row.storage,
                        AuthoredFieldStorage::Fragmented(_) | AuthoredFieldStorage::Repeated { .. }
                    ) {
                        return None;
                    }
                    (row.storage.byte_offset()?, row.storage.stored_scalar())
                }
                None => match field.storage.as_ref() {
                    Some(authored) => {
                        if matches!(
                            authored,
                            AuthoredFieldStorage::Fragmented(_)
                                | AuthoredFieldStorage::Repeated { .. }
                        ) {
                            return None;
                        }
                        (authored.byte_offset()?, authored.stored_scalar())
                    }
                    None => {
                        let (field_size, field_align) =
                            if let Some(scalar) = field.field_type.scalar_type() {
                                let width = u64::from(crate::reference_storage_byte_width(scalar)?);
                                (width, width)
                            } else {
                                let child = field.field_type.as_structural()?;
                                self.layout(child).ok()?
                            };
                        if field_align == 0 || !field_align.is_power_of_two() {
                            return None;
                        }
                        let remainder = default_offset % field_align;
                        let aligned = if remainder == 0 {
                            default_offset
                        } else {
                            default_offset.checked_add(field_align - remainder)?
                        };
                        default_offset = aligned.checked_add(field_size)?;
                        (aligned, None)
                    }
                },
            };
            let extent = if let Some(scalar) = field.field_type.scalar_type() {
                crate::reference_storage_byte_width(stored_scalar.unwrap_or(scalar))
                    .map(u64::from)?
            } else {
                let child = field.field_type.as_structural()?;
                self.tight_readable_structural_byte_extent(child, visited)?
            };
            if extent != 0 {
                occupied.push((offset, offset.checked_add(extent)?));
            }
        }
        if !occupied.is_sorted() {
            occupied.sort_unstable();
        }
        let mut end = 0u64;
        for (start, next) in occupied {
            if start != end {
                return None;
            }
            end = next;
        }
        (end == size).then_some(size)
    }

    fn fragmented_record_bytes_are_initialized_inner(
        &mut self,
        source: StructuralTypeId,
        visited: &mut Vec<StructuralTypeId>,
    ) -> Option<bool> {
        let value_type = crate::structural_declaration(self.types.clone(), source)?;
        let StructuralTypeShape::Record { fields, storage } = &value_type.shape else {
            return None;
        };
        let (size, selected_fields, little_endian) = match storage {
            StructuralRecordStorage::TargetLayout(id) => {
                let realization = self.records.realization(source, *id).ok()?;
                (
                    realization.storage.byte_size,
                    Some(realization.fields.clone()),
                    realization.little_endian,
                )
            }
            StructuralRecordStorage::Authored(record) => (record.byte_size, None, true),
            _ => return None,
        };
        let recipe = |field: &'types StructuralFieldDeclaration| match selected_fields.as_ref() {
            Some(rows) => rows
                .iter()
                .find(|row| row.field == field.id)
                .map(|row| &row.storage),
            None => field.storage.as_ref(),
        };
        if !fields
            .iter()
            .any(|field| matches!(recipe(field), Some(AuthoredFieldStorage::Fragmented(_))))
        {
            return None;
        }
        // A fragment changes numeric placement, never the observation rules
        // for its siblings, including atomic cells nested inside whole fields.
        if !crate::references::reference_views::storage_scalars_satisfy(
            self.types.clone(),
            source,
            &mut Vec::new(),
            &|scalar| match scalar {
                ScalarType::BooleanBits(_) | ScalarType::IeeeFloat(_) => true,
                ScalarType::Integer(integer) => !integer.is_address(),
                ScalarType::UnsizedBoolean | ScalarType::Callable(_) => false,
            },
        ) {
            return Some(false);
        }
        let mut occupied = Vec::new();
        for field in fields.iter().filter(|field| !field.relevance.is_erased()) {
            let Some(storage) = recipe(field) else {
                return Some(false);
            };
            if let AuthoredFieldStorage::Fragmented(fragments) = storage {
                for fragment in fragments.fragments() {
                    let Some(ranges) = fragment.destination_intervals(little_endian) else {
                        return Some(false);
                    };
                    occupied.extend(ranges);
                }
                continue;
            }
            if matches!(storage, AuthoredFieldStorage::Repeated { .. }) {
                return Some(false);
            }
            let extent = if let Some(scalar) = field.field_type.scalar_type() {
                crate::reference_storage_byte_width(storage.stored_scalar().unwrap_or(scalar))
                    .map(u64::from)
            } else {
                field
                    .field_type
                    .as_structural()
                    .and_then(|child| self.tight_readable_structural_byte_extent(child, visited))
            };
            let (Some(offset), Some(extent)) = (storage.byte_offset(), extent) else {
                return Some(false);
            };
            if extent != 0 {
                let start = u128::from(offset) * 8;
                occupied.push((start, start + u128::from(extent) * 8));
            }
        }
        if !occupied.is_sorted() {
            occupied.sort_unstable();
        }
        let mut end = 0;
        for (start, next) in occupied {
            if start != end {
                return Some(false);
            }
            end = next;
        }
        Some(end == u128::from(size) * 8)
    }

    fn scalar_source_representation_compatible(
        source: ScalarType,
        logical: ScalarType,
        stored: ScalarType,
    ) -> bool {
        let byte_endpoint = matches!(
            source,
            ScalarType::Integer(integer)
                if !integer.is_address()
                    && integer.bits() == Some(8)
                    && integer.sign() == semantic_vocabulary::IntegerSign::Unsigned
        );
        (byte_endpoint
            || source == logical
            || crate::scalar_reference_view_is_total(source, logical))
            && crate::reference_storage_view_is_compatible(stored, logical)
    }

    /// Realize a region after reference formation has proved its backing.
    /// A verified reborrow addresses the scalar cell, not the descriptor.
    /// The machine-level check independently verifies the original region.
    pub fn view_source_compatible(
        &mut self,
        source: StructuralTypeId,
        path: &[StructuralPathSegment],
        reference: StructuralTypeId,
        stored: Option<ScalarType>,
    ) -> bool {
        if matches!(path.last(), Some(StructuralPathSegment::FixedRange { .. })) {
            return self.region_source_compatible(source, path, reference, stored);
        }
        let (source, path) = if let [StructuralPathSegment::Referent] = path {
            let Some(StructuralTypeShape::Reference { referent, access }) =
                crate::structural_shape(self.types.clone(), source)
            else {
                return false;
            };
            if !matches!(crate::structural_shape(self.types.clone(), reference),
                Some(StructuralTypeShape::Reference { access: child, .. }) if child.admits_referent(*access))
                || !matches!(
                    crate::structural_shape(self.types.clone(), *referent),
                    Some(StructuralTypeShape::PrimitiveScalar(_))
                )
            {
                return false;
            }
            (*referent, &[][..])
        } else {
            (source, path)
        };
        let Some(region) = self.region(source, path) else {
            return false;
        };
        let Some(StructuralTypeShape::Reference { referent, .. }) =
            crate::structural_shape(self.types.clone(), reference)
        else {
            return false;
        };
        let Ok((target_size, target_align)) = self.layout(*referent) else {
            return false;
        };
        let Ok((_, source_align)) = self.layout(source) else {
            return false;
        };
        let width = match stored {
            Some(stored) => {
                if !region
                    .scalar
                    .is_some_and(|scalar| !(scalar.stored_scalar != stored))
                {
                    return false;
                }
                match crate::reference_storage_byte_width(stored) {
                    Some(width) => u64::from(width),
                    None => return false,
                }
            }
            None => target_size,
        };
        if region.byte_length != width
            || target_align == 0
            || !region
                .alignment_at(source_align)
                .is_some_and(|alignment| alignment.is_multiple_of(target_align))
        {
            return false;
        }
        let tip = crate::runtime_structural_path_tip(self.types.clone(), source, path)
            .map(|row| row.id)
            .or_else(|| crate::primitive_projection_declaration(self.types.clone(), source, path));
        // The checked root and byte offset establish this address's
        // alignment even when the selected field has a lower minimum.
        if let Some(tip) = tip {
            return self.source_representation_compatible(tip, reference, stored, true);
        }
        if let Some(stored) = stored
            && let Some(scalar) = region.scalar
            && let Some(StructuralTypeShape::PrimitiveScalar(logical)) =
                crate::structural_shape(self.types.clone(), *referent)
        {
            return Self::scalar_source_representation_compatible(
                scalar.logical_scalar,
                *logical,
                stored,
            );
        }
        false
    }

    /// Recover the extent and alignment requirements before the program
    /// supplies its byte indices. An array with gaps has no contiguous byte
    /// address for its element indices.
    pub fn byte_window_recast(
        &mut self,
        source: StructuralTypeId,
        backing: &[StructuralPathSegment],
        reference: StructuralTypeId,
    ) -> Option<ReferenceByteWindow> {
        let array = crate::runtime_structural_path_tip(self.types.clone(), source, backing)?;
        let StructuralTypeShape::FixedArray {
            element,
            length: terminal_psi::ArrayExtent::Literal(extent),
        } = array.shape
        else {
            return None;
        };
        if !matches!(crate::structural_shape(self.types.clone(), element)?, StructuralTypeShape::PrimitiveScalar(scalar) if super::reference_views::is_byte_scalar(*scalar))
        {
            return None;
        }
        let StructuralTypeShape::Reference { referent, .. } =
            *crate::structural_shape(self.types.clone(), reference)?
        else {
            return None;
        };
        if !matches!(
            crate::structural_shape(self.types.clone(), referent)?,
            StructuralTypeShape::Record { .. } | StructuralTypeShape::PrimitiveScalar(_)
        ) {
            return None;
        }
        if !crate::references::reference_views::plain_storage(
            self.types.clone(),
            array.id,
            &mut Vec::new(),
        ) || !crate::references::reference_views::plain_storage(
            self.types.clone(),
            referent,
            &mut Vec::new(),
        ) {
            return None;
        }
        let region = self.region(source, backing)?;
        let (root_size, root_alignment) = self.layout(source).ok()?;
        let (target_size, target_alignment) = self.layout(referent).ok()?;
        if region.byte_length != extent
            || region.byte_offset.checked_add(extent)? > root_size
            || target_size > extent
            || !target_alignment.is_power_of_two()
            || !root_alignment.is_power_of_two()
            || root_alignment < target_alignment
        {
            return None;
        }
        // We need `(region.byte_offset + start) % target_alignment == 0`, so
        // `start % target_alignment` must equal `(-region.byte_offset) mod target_alignment`.
        Some(ReferenceByteWindow {
            extent,
            target_size,
            target_alignment,
            start_residue: region.byte_offset.wrapping_neg() % target_alignment,
        })
    }

    pub(crate) fn region_source_compatible(
        &mut self,
        source: StructuralTypeId,
        path: &[StructuralPathSegment],
        reference: StructuralTypeId,
        stored: Option<ScalarType>,
    ) -> bool {
        if stored.is_some() {
            return false;
        }
        let Some(region) = self.region(source, path) else {
            return false;
        };
        let Some(array) = region.array else {
            return false;
        };
        let Some(StructuralTypeShape::Reference { referent, .. }) =
            crate::structural_shape(self.types.clone(), reference)
        else {
            return false;
        };
        if matches!(
            crate::structural_shape(self.types.clone(), *referent),
            Some(StructuralTypeShape::PrimitiveScalar(_))
        ) {
            let Some((StructuralPathSegment::FixedRange { start, end }, backing)) =
                path.split_last()
            else {
                return false;
            };
            return self
                .byte_window_recast(source, backing, reference)
                .is_some_and(|window| window.accepts(*start, *end));
        }
        if !crate::references::reference_views::plain_storage(
            self.types.clone(),
            array.declaration,
            &mut Vec::new(),
        ) || !crate::references::reference_views::plain_storage(
            self.types.clone(),
            *referent,
            &mut Vec::new(),
        ) {
            return false;
        }
        let (Ok((source_size, source_align)), Ok((target_size, target_align))) =
            (self.layout(source), self.layout(*referent))
        else {
            return false;
        };
        target_align != 0
            && region
                .alignment_at(source_align)
                .is_some_and(|alignment| alignment.is_multiple_of(target_align))
            && region.byte_length == target_size
            && region
                .byte_offset
                .checked_add(region.byte_length)
                .is_some_and(|end| end <= source_size)
    }

    pub fn record_fields<'storage>(
        &'storage mut self,
        root: StructuralTypeId,
    ) -> Result<Vec<ReferenceRecordField<'storage>>, StorageGeometryError>
    where
        'types: 'storage,
    {
        let declaration = crate::structural_declaration(self.types.clone(), root)
            .ok_or(StorageGeometryError::MissingType(root))?;
        let StructuralTypeShape::Record { fields, storage } = &declaration.shape else {
            return Err(StorageGeometryError::UnsupportedType(root));
        };
        let selected = match storage {
            StructuralRecordStorage::TargetLayout(application) => {
                Some(self.records.realization(root, *application)?)
            }
            StructuralRecordStorage::Packed
            | StructuralRecordStorage::FiniteFamily
            | StructuralRecordStorage::Authored(_) => None,
            StructuralRecordStorage::AccessView(_) | StructuralRecordStorage::Accessor(_) => {
                return Err(StorageGeometryError::UnsupportedType(root));
            }
        };
        let mut output = Vec::with_capacity(fields.len());
        let mut packed_offset = 0;
        for field in fields.iter().filter(|field| !field.relevance.is_erased()) {
            let field_storage = match selected {
                Some(realization) => Some(
                    &realization
                        .fields
                        .iter()
                        .find(|row| row.field == field.id)
                        .ok_or(StorageGeometryError::MissingFieldStorage(root, field.id))?
                        .storage,
                ),
                None => field.storage.as_ref(),
            };
            let (byte_size, byte_alignment) = field_geometry(
                self.types.clone(),
                root,
                field,
                field_storage,
                &mut Vec::new(),
                self.carriers,
                &self.records,
                &mut |application| (self.extents)(application).map(Some),
            )?
            .ok_or(StorageGeometryError::UnresolvedLayout(root))?;
            let repeated = match field_storage {
                Some(AuthoredFieldStorage::Repeated { element_stride, .. }) => {
                    let array = field
                        .field_type
                        .as_structural()
                        .ok_or(StorageGeometryError::InvalidRecordStorage(root))?;
                    let StructuralTypeShape::FixedArray { element, length } =
                        &crate::structural_declaration(self.types.clone(), array)
                            .ok_or(StorageGeometryError::MissingType(array))?
                            .shape
                    else {
                        return Err(StorageGeometryError::InvalidRecordStorage(root));
                    };
                    let element_count = match length {
                        terminal_psi::ArrayExtent::Parameter { .. } => {
                            return Err(StorageGeometryError::UnresolvedLayout(array));
                        }
                        terminal_psi::ArrayExtent::Literal(count) => *count,
                        terminal_psi::ArrayExtent::Application(application) => {
                            (self.extents)(*application)?
                        }
                    };
                    let element_size = geometry(
                        self.types.clone(),
                        *element,
                        &mut Vec::new(),
                        self.carriers,
                        &self.records,
                        &mut |application| (self.extents)(application).map(Some),
                    )?
                    .ok_or(StorageGeometryError::UnresolvedLayout(*element))?
                    .0;
                    Some(ReferenceRepeatedField {
                        element_size,
                        element_count,
                        element_stride: *element_stride,
                    })
                }
                _ => None,
            };
            let byte_offset = match storage {
                StructuralRecordStorage::Packed | StructuralRecordStorage::FiniteFamily => {
                    packed_offset = align(packed_offset, byte_alignment)
                        .ok_or(StorageGeometryError::Overflow)?;
                    let offset = packed_offset;
                    packed_offset = packed_offset
                        .checked_add(byte_size)
                        .ok_or(StorageGeometryError::Overflow)?;
                    Some(offset)
                }
                _ => field_storage
                    .ok_or(StorageGeometryError::MissingFieldStorage(root, field.id))?
                    .byte_offset(),
            };
            output.push(ReferenceRecordField {
                declaration: field,
                storage: field_storage,
                byte_offset,
                byte_size,
                byte_alignment,
                repeated,
            });
        }
        Ok(output)
    }
}

#[cfg(test)]
pub(crate) fn reference_storage_dependencies<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    root: StructuralTypeId,
) -> Result<Vec<ScalarApplicationId>, StorageGeometryError> {
    ReferenceStorageGeometry::new(types, |application| {
        Err(StorageGeometryError::UnresolvedExtent(application))
    })
    .dependencies(root)
}

fn geometry<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    root: StructuralTypeId,
    active: &mut Vec<StructuralTypeId>,
    carriers: Option<TargetCarrierLayout>,
    records: &impl RecordStorageResolver,
    extents: &mut impl FnMut(ScalarApplicationId) -> Result<Option<u64>, StorageGeometryError>,
) -> Result<Option<(u64, u64)>, StorageGeometryError> {
    if active.len() >= 128 {
        return Err(StorageGeometryError::NestingLimit);
    }
    if active.contains(&root) {
        return Err(StorageGeometryError::RecursiveType(root));
    }
    let shape = &crate::structural_declaration(types.clone(), root)
        .ok_or(StorageGeometryError::MissingType(root))?
        .shape;
    if matches!(
        shape,
        StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::ElementView { .. }
    ) && let Some(layout) =
        physical_carrier_geometry(records, root, &StructuralFieldType::Structural(root))?
    {
        return Ok(Some(layout));
    }
    active.push(root);
    let result = (|| match shape {
        StructuralTypeShape::Reference { .. } => {
            let carriers = carriers.ok_or(StorageGeometryError::MissingCarrierLayout)?;
            carrier_geometry(carriers.pointer_byte_size, carriers.pointer_byte_alignment).map(Some)
        }
        StructuralTypeShape::ByteSequence(carrier) => {
            byte_sequence_geometry(*carrier, carriers).map(Some)
        }
        StructuralTypeShape::ElementView { .. } => {
            let carriers = carriers.ok_or(StorageGeometryError::MissingCarrierLayout)?;
            carrier_geometry(
                carriers.descriptor_byte_size,
                carriers.descriptor_byte_alignment,
            )
            .map(Some)
        }
        StructuralTypeShape::AtomicCell(cell) => scalar_geometry(cell.scalar_type())
            .map(Some)
            .ok_or(StorageGeometryError::UnsupportedScalar(cell.scalar_type())),
        StructuralTypeShape::PrimitiveScalar(scalar) => {
            primitive_scalar_geometry(*scalar, carriers).map(Some)
        }
        StructuralTypeShape::Record {
            storage: StructuralRecordStorage::TargetLayout(application),
            ..
        } => {
            let selected = records.realization(root, *application)?;
            Ok(Some((
                selected.storage.byte_size,
                selected.storage.byte_alignment,
            )))
        }
        StructuralTypeShape::Record {
            storage: StructuralRecordStorage::Authored(storage),
            ..
        } => Ok(Some((storage.byte_size, storage.byte_alignment))),
        StructuralTypeShape::Record {
            fields,
            storage: StructuralRecordStorage::Packed | StructuralRecordStorage::FiniteFamily,
        } => {
            let mut size = Some(0);
            let mut alignment = 1;
            for field in fields.iter().filter(|field| !field.relevance.is_erased()) {
                let child = field_geometry(
                    types.clone(),
                    root,
                    field,
                    field.storage.as_ref(),
                    active,
                    carriers,
                    records,
                    extents,
                )?;
                let Some((child_size, child_alignment)) = child else {
                    size = None;
                    continue;
                };
                if let Some(current) = size {
                    size = Some(
                        align(current, child_alignment)
                            .and_then(|offset| offset.checked_add(child_size))
                            .ok_or(StorageGeometryError::Overflow)?,
                    );
                }
                alignment = alignment.max(child_alignment);
            }
            size.map(|size| {
                Ok((
                    align(size, alignment).ok_or(StorageGeometryError::Overflow)?,
                    alignment,
                ))
            })
            .transpose()
        }
        StructuralTypeShape::FixedArray { element, length } => {
            let length = match length {
                terminal_psi::ArrayExtent::Parameter { .. } => None,
                terminal_psi::ArrayExtent::Literal(length) => Some(*length),
                terminal_psi::ArrayExtent::Application(application) => extents(*application)?,
            };
            let element = geometry(types.clone(), *element, active, carriers, records, extents)?;
            let (Some(length), Some((size, alignment))) = (length, element) else {
                return Ok(None);
            };
            let size = align(size, alignment)
                .and_then(|stride| stride.checked_mul(length))
                .ok_or(StorageGeometryError::Overflow)?;
            Ok(Some((size, alignment)))
        }
        StructuralTypeShape::Sum { cases } => {
            sum_geometry(types, root, &[], cases, active, carriers, records, extents)
        }
        StructuralTypeShape::Mixed { fields, cases }
        | StructuralTypeShape::TargetSum { fields, cases, .. } => sum_geometry(
            types, root, fields, cases, active, carriers, records, extents,
        ),
        StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::TypeParameter
        | StructuralTypeShape::Record {
            storage: StructuralRecordStorage::AccessView(_) | StructuralRecordStorage::Accessor(_),
            ..
        } => Err(StorageGeometryError::UnsupportedType(root)),
    })();
    active.pop();
    result
}

fn physical_carrier_geometry(
    records: &impl RecordStorageResolver,
    owner: StructuralTypeId,
    carrier: &StructuralFieldType,
) -> Result<Option<(u64, u64)>, StorageGeometryError> {
    let Some((size, alignment)) = records.carrier_layout(owner, carrier)? else {
        return Ok(None);
    };
    // A native inline carrier can end before its trailing alignment (a
    // bounded byte value is one). The enclosing walk rounds placements;
    // requiring size to be an alignment multiple would invent padding.
    if size == 0 || !alignment.is_power_of_two() {
        return Err(StorageGeometryError::InvalidCarrierLayout);
    }
    Ok(Some((size, alignment)))
}

fn sum_geometry<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    owner: StructuralTypeId,
    common_fields: &[StructuralFieldDeclaration],
    cases: &[terminal_psi::StructuralCaseDeclaration],
    active: &mut Vec<StructuralTypeId>,
    carriers: Option<TargetCarrierLayout>,
    records: &impl RecordStorageResolver,
    extents: &mut impl FnMut(ScalarApplicationId) -> Result<Option<u64>, StorageGeometryError>,
) -> Result<Option<(u64, u64)>, StorageGeometryError> {
    Ok(sum_layout(
        types,
        owner,
        common_fields,
        cases,
        active,
        carriers,
        records,
        extents,
    )?
    .map(|geometry| (geometry.storage.byte_size, geometry.storage.byte_alignment)))
}

fn sum_layout<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    owner: StructuralTypeId,
    common_fields: &[StructuralFieldDeclaration],
    cases: &[terminal_psi::StructuralCaseDeclaration],
    active: &mut Vec<StructuralTypeId>,
    carriers: Option<TargetCarrierLayout>,
    records: &impl RecordStorageResolver,
    extents: &mut impl FnMut(ScalarApplicationId) -> Result<Option<u64>, StorageGeometryError>,
) -> Result<Option<layout_plans::ConventionalSumGeometry>, StorageGeometryError> {
    if let Some(declaration) = crate::structural_declaration(types.clone(), owner)
        && let StructuralTypeShape::TargetSum { storage, .. } = &declaration.shape
    {
        return match storage {
            terminal_psi::StructuralSumStorage::Target(application) => records
                .realization(owner, *application)?
                .sum_geometry(common_fields, cases)
                .map(Some)
                .map_err(|_| StorageGeometryError::InvalidRecordStorage(owner)),
            terminal_psi::StructuralSumStorage::Resolved(geometry) => {
                Ok(Some((**geometry).clone()))
            }
        };
    }
    let mut unresolved = false;
    let mut collect_fields = |fields: &[StructuralFieldDeclaration], unresolved: &mut bool| {
        let mut resolved = Vec::with_capacity(fields.len());
        for field in fields.iter().filter(|field| !field.relevance.is_erased()) {
            match field_geometry(
                types.clone(),
                owner,
                field,
                field.storage.as_ref(),
                active,
                carriers,
                records,
                extents,
            )? {
                Some(pair) => {
                    if !*unresolved {
                        resolved.push(pair);
                    }
                }
                None => *unresolved = true,
            }
        }
        Ok::<_, StorageGeometryError>(resolved)
    };
    let common = collect_fields(common_fields, &mut unresolved)?;
    let mut payloads = Vec::with_capacity(cases.len());
    for case in cases {
        let case_fields = collect_fields(&case.fields, &mut unresolved)?;
        if !unresolved {
            payloads.push(case_fields);
        }
    }
    if unresolved {
        return Ok(None);
    }
    let shape = |(byte_size, byte_alignment)| layout_plans::StorageGeometry {
        byte_size,
        byte_alignment,
    };
    let use_zero_sentinel = common.is_empty()
        && payloads.len() == 2
        && payloads[0].is_empty()
        && payloads[1].len() == 1
        && types.find_declaration(owner).is_some_and(|decl| {
            terminal_psi::sum_uses_zero_sentinel_by(|id| types.find_declaration(id), decl)
        });
    let geometry = if use_zero_sentinel {
        layout_plans::packing::zero_sentinel_sum_geometry(shape(payloads[1][0]))
    } else {
        let carriers = carriers.ok_or(StorageGeometryError::MissingCarrierLayout)?;
        let tag = carrier_geometry(
            carriers.case_tag_byte_size,
            carriers.case_tag_byte_alignment,
        )?;
        layout_plans::packing::conventional_sum_geometry(
            shape(tag),
            common.into_iter().map(shape),
            payloads
                .into_iter()
                .map(|fields| fields.into_iter().map(shape)),
        )
    }
    .map_err(StorageGeometryError::AggregateLayout)?;
    Ok(Some(geometry))
}

fn carrier_geometry(size: u64, alignment: u64) -> Result<(u64, u64), StorageGeometryError> {
    if size == 0 || !alignment.is_power_of_two() || !size.is_multiple_of(alignment) {
        return Err(StorageGeometryError::InvalidCarrierLayout);
    }
    Ok((size, alignment))
}

fn byte_sequence_geometry(
    carrier: terminal_psi::ByteSequenceCarrier,
    carriers: Option<TargetCarrierLayout>,
) -> Result<(u64, u64), StorageGeometryError> {
    use terminal_psi::ByteSequenceCarrier;
    let carriers = carriers.ok_or(StorageGeometryError::MissingCarrierLayout)?;
    match carrier {
        ByteSequenceCarrier::BorrowedView { .. } => carrier_geometry(
            carriers.descriptor_byte_size,
            carriers.descriptor_byte_alignment,
        ),
        ByteSequenceCarrier::BoundedView { .. } => {
            carrier_geometry(carriers.pointer_byte_size, carriers.pointer_byte_alignment)
        }
        ByteSequenceCarrier::BoundedOwned { .. } => {
            Err(StorageGeometryError::UnsupportedByteSequence(carrier))
        }
    }
}

pub fn reference_storage_size<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    root: StructuralTypeId,
) -> Option<u64> {
    reference_storage_layout(types, root).map(|(size, _)| size)
}

pub fn reference_storage_layout<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    root: StructuralTypeId,
) -> Option<(u64, u64)> {
    ReferenceStorageGeometry::new(types, |application| {
        Err(StorageGeometryError::UnresolvedExtent(application))
    })
    .layout(root)
    .ok()
}

pub fn reference_storage_projection<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Option<ReferenceStorageProjection> {
    reference_storage_region(types, root, path)?.scalar
}

pub fn reference_storage_region<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Option<ReferenceStorageRegion> {
    crate::ReferenceStorageGeometry::new(types, |application| {
        Err(StorageGeometryError::UnresolvedExtent(application))
    })
    .region(root, path)
}

fn storage_region<'types, 'path>(
    types: impl crate::StructuralDeclarations<'types>,
    root: StructuralTypeId,
    path: impl IntoIterator<Item = &'path StructuralPathSegment>,
    records: &impl RecordStorageResolver,
    carriers: Option<TargetCarrierLayout>,
    extents: &mut impl FnMut(ScalarApplicationId) -> Result<u64, StorageGeometryError>,
) -> Option<ReferenceStorageRegion> {
    let projection = storage_path(types.clone(), root, path, records, carriers, extents)?;
    if projection.fragments.is_some() {
        return None;
    }
    if let Some(stride) = projection.repeated_stride {
        let StructuralTypeShape::FixedArray { element, .. } =
            crate::structural_shape(types.clone(), projection.carrier)?
        else {
            return None;
        };
        let (size, alignment) =
            selected_storage_layout(types.clone(), *element, records, carriers, extents)?;
        if stride != align(size, alignment)? {
            return None;
        }
    }
    let size = match (projection.window, projection.scalar) {
        (Some(window), _) => window.byte_length,
        (None, Some((_, stored))) => scalar_geometry(stored)?.0,
        (None, None) => {
            selected_storage_layout(types, projection.carrier, records, carriers, extents)?.0
        }
    };
    Some(ReferenceStorageRegion {
        byte_offset: projection.byte_offset,
        byte_length: size,
        scalar: projection.scalar.map(|(logical_scalar, stored_scalar)| {
            ReferenceStorageProjection {
                byte_offset: projection.byte_offset,
                logical_scalar,
                stored_scalar,
            }
        }),
        array: projection.window,
    })
}

fn selected_storage_layout<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    root: StructuralTypeId,
    records: &impl RecordStorageResolver,
    carriers: Option<TargetCarrierLayout>,
    extents: &mut impl FnMut(ScalarApplicationId) -> Result<u64, StorageGeometryError>,
) -> Option<(u64, u64)> {
    geometry(
        types,
        root,
        &mut Vec::new(),
        carriers,
        records,
        &mut |application| extents(application).map(Some),
    )
    .ok()?
}

pub fn reference_scalar_storage<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Option<ReferenceScalarStorage<'types>> {
    let projection = storage_path(
        types,
        root,
        path,
        &UnselectedRecordStorage,
        None,
        &mut |application| Err(StorageGeometryError::UnresolvedExtent(application)),
    )?;
    let (logical_scalar, stored_scalar) = projection.scalar?;
    Some(match projection.fragments {
        Some(fragments) => ReferenceScalarStorage::Fragmented {
            byte_offset: projection.byte_offset,
            logical_scalar,
            fragments,
        },
        None => ReferenceScalarStorage::Contiguous(ReferenceStorageProjection {
            byte_offset: projection.byte_offset,
            logical_scalar,
            stored_scalar,
        }),
    })
}

struct StoragePathProjection<'recipe> {
    byte_offset: u64,
    carrier: StructuralTypeId,
    scalar: Option<(ScalarType, ScalarType)>,
    fragments: Option<&'recipe semantic_vocabulary::AuthoredBitFragments>,
    repeated_stride: Option<u64>,
    window: Option<ReferenceArrayWindow>,
}

fn storage_path<'types, 'storage, 'path>(
    types: impl crate::StructuralDeclarations<'types>,
    root: StructuralTypeId,
    path: impl IntoIterator<Item = &'path StructuralPathSegment>,
    records: &'storage impl RecordStorageResolver,
    carriers: Option<TargetCarrierLayout>,
    extents: &mut impl FnMut(ScalarApplicationId) -> Result<u64, StorageGeometryError>,
) -> Option<StoragePathProjection<'storage>>
where
    'types: 'storage,
{
    let mut carrier = root;
    let mut byte_offset = 0_u64;
    let mut repeated_stride = None;
    let mut selected_storage = None;
    let mut selected_scalar = None;
    let mut fragments = None;
    let mut window: Option<ReferenceArrayWindow> = None;
    let mut segments = path.into_iter();
    while let Some(segment) = segments.next() {
        if let StructuralPathSegment::RepresentationView {
            structural_type,
            stored_scalar,
        } = segment
        {
            if fragments.is_some() {
                return None;
            }
            let source_size = if let Some(window) = window {
                window.byte_length
            } else {
                match selected_scalar {
                    Some(logical) => scalar_geometry(selected_storage.unwrap_or(logical))?.0,
                    None => match *crate::structural_shape(types.clone(), carrier)? {
                        StructuralTypeShape::PrimitiveScalar(logical) => {
                            scalar_geometry(selected_storage.unwrap_or(logical))?.0
                        }
                        _ => {
                            selected_storage_layout(
                                types.clone(),
                                carrier,
                                records,
                                carriers,
                                extents,
                            )?
                            .0
                        }
                    },
                }
            };
            let view = types.representation_view(*structural_type, *stored_scalar)?;
            let view_size = match stored_scalar {
                Some(scalar) => scalar_geometry(*scalar)?.0,
                None => {
                    selected_storage_layout(types.clone(), view.id, records, carriers, extents)?.0
                }
            };
            if source_size != view_size {
                return None;
            }
            carrier = view.id;
            selected_storage = *stored_scalar;
            selected_scalar = None;
            repeated_stride = None;
            window = None;
            continue;
        }
        if window.is_some() {
            return None;
        }
        if selected_scalar.is_some() {
            return None;
        }
        let shape = &crate::structural_shape(types.clone(), carrier)?;
        match (shape, segment) {
            (
                StructuralTypeShape::Sum { .. }
                | StructuralTypeShape::Mixed { .. }
                | StructuralTypeShape::TargetSum { .. },
                StructuralPathSegment::Field(_) | StructuralPathSegment::Case(_),
            ) => {
                let (common, cases) = match shape {
                    StructuralTypeShape::Sum { cases } => (&[][..], cases),
                    StructuralTypeShape::Mixed { fields, cases }
                    | StructuralTypeShape::TargetSum { fields, cases, .. } => {
                        (fields.as_slice(), cases)
                    }
                    _ => return None,
                };
                let layout = sum_layout(
                    types.clone(),
                    carrier,
                    common,
                    cases,
                    &mut vec![carrier],
                    carriers,
                    records,
                    &mut |application| extents(application).map(Some),
                )
                .ok()??;
                let (field, offset) = match segment {
                    StructuralPathSegment::Field(identity) => {
                        let (ordinal, field) = terminal_psi::live_field_entry(common, *identity)?;
                        (field, *layout.common_field_offsets.get(ordinal)?)
                    }
                    StructuralPathSegment::Case(case) => {
                        let (ordinal, selected) =
                            cases.iter().enumerate().find(|(_, row)| row.id == *case)?;
                        let StructuralPathSegment::Field(identity) = segments.next()? else {
                            return None;
                        };
                        let (field_ordinal, field) =
                            terminal_psi::live_field_entry(&selected.fields, *identity)?;
                        (
                            field,
                            *layout.case_field_offsets.get(ordinal)?.get(field_ordinal)?,
                        )
                    }
                    _ => return None,
                };
                let recipe = field.storage.as_ref();
                if matches!(recipe, Some(AuthoredFieldStorage::Fragmented(_))) {
                    return None;
                }
                byte_offset = byte_offset.checked_add(offset)?;
                selected_storage = recipe.and_then(AuthoredFieldStorage::stored_scalar);
                repeated_stride = recipe.and_then(AuthoredFieldStorage::element_stride);
                if let Some(logical_scalar) = field.field_type.scalar_type() {
                    selected_scalar = Some(logical_scalar);
                    continue;
                }
                carrier = field.field_type.as_structural()?;
            }
            (
                StructuralTypeShape::Record { fields, storage },
                StructuralPathSegment::Field(identity),
            ) => {
                let field = terminal_psi::live_field_by_identity(fields, *identity)?;
                let recipe = match storage {
                    StructuralRecordStorage::TargetLayout(application) => Some(
                        &records
                            .realization(carrier, *application)
                            .ok()?
                            .fields
                            .iter()
                            .find(|row| row.field == field.id)?
                            .storage,
                    ),
                    _ => field.storage.as_ref(),
                };
                let offset = match storage {
                    terminal_psi::StructuralRecordStorage::AccessView(_)
                    | terminal_psi::StructuralRecordStorage::Accessor(_) => return None,
                    StructuralRecordStorage::TargetLayout(_)
                    | StructuralRecordStorage::Authored(_) => match recipe? {
                        AuthoredFieldStorage::Fragmented(recipe) => {
                            fragments = Some(recipe);
                            0
                        }
                        storage => storage.byte_offset()?,
                    },
                    StructuralRecordStorage::Packed | StructuralRecordStorage::FiniteFamily => {
                        let mut offset = 0;
                        for candidate in fields.iter().filter(|field| !field.relevance.is_erased())
                        {
                            let (size, alignment) = field_geometry(
                                types.clone(),
                                carrier,
                                candidate,
                                candidate.storage.as_ref(),
                                &mut Vec::new(),
                                carriers,
                                records,
                                &mut |application| extents(application).map(Some),
                            )
                            .ok()??;
                            offset = align(offset, alignment)?;
                            if candidate.id == field.id {
                                break;
                            }
                            offset = offset.checked_add(size)?;
                        }
                        offset
                    }
                };
                byte_offset = byte_offset.checked_add(offset)?;
                selected_storage = recipe.and_then(AuthoredFieldStorage::stored_scalar);
                repeated_stride = recipe.and_then(AuthoredFieldStorage::element_stride);
                if let Some(logical_scalar) = field.field_type.scalar_type() {
                    selected_scalar = Some(logical_scalar);
                    continue;
                }
                let child = field.field_type.as_structural()?;
                carrier = child;
            }
            (
                StructuralTypeShape::FixedArray {
                    element,
                    length: terminal_psi::ArrayExtent::Literal(length),
                },
                StructuralPathSegment::FixedIndex(index),
            ) if index < length => {
                let (size, alignment) =
                    selected_storage_layout(types.clone(), *element, records, carriers, extents)?;
                let stride = repeated_stride.take().unwrap_or(align(size, alignment)?);
                byte_offset = byte_offset.checked_add(index.checked_mul(stride)?)?;
                carrier = *element;
                selected_storage = None;
            }
            (
                StructuralTypeShape::FixedArray {
                    element,
                    length: terminal_psi::ArrayExtent::Literal(length),
                },
                StructuralPathSegment::FixedRange { start, end },
            ) if start <= end && end <= length => {
                let (size, alignment) =
                    selected_storage_layout(types.clone(), *element, records, carriers, extents)?;
                let stride = repeated_stride.take().unwrap_or(align(size, alignment)?);
                if stride < size {
                    return None;
                }
                let array_offset = start.checked_mul(stride)?;
                byte_offset = byte_offset.checked_add(array_offset)?;
                let count = end.checked_sub(*start)?;
                let byte_length = if count == 0 {
                    0
                } else {
                    count
                        .checked_sub(1)?
                        .checked_mul(stride)?
                        .checked_add(size)?
                };
                window = Some(ReferenceArrayWindow {
                    declaration: carrier,
                    byte_offset: array_offset,
                    byte_length,
                });
                selected_storage = None;
            }
            _ => return None,
        }
    }
    let scalar = match selected_scalar {
        Some(logical) => Some((logical, selected_storage.unwrap_or(logical))),
        None => match *crate::structural_shape(types.clone(), carrier)? {
            StructuralTypeShape::PrimitiveScalar(logical) => {
                Some((logical, selected_storage.unwrap_or(logical)))
            }
            _ => None,
        },
    };
    Some(StoragePathProjection {
        byte_offset,
        carrier,
        scalar,
        fragments,
        repeated_stride,
        window,
    })
}

/// Report whether a structural type's physical layout depends on an
/// uninstantiated generic parameter (a type parameter, symbolic array extent,
/// or symbolic integer width). Pointer and view descriptors have fixed
/// descriptor geometry independent of their pointee or element type.
pub fn layout_is_symbolic(types: &[StructuralTypeDeclaration], root: StructuralTypeId) -> bool {
    // Published catalogs are ordered. Only unfinished, unordered catalogs
    // need the index to preserve first-match lookup for duplicate identities.
    if !types.is_sorted_by_key(|declaration| declaration.id) {
        let index = crate::descriptor_lifetimes::StructuralTypeIndex::new(types);
        return layout_is_symbolic_indexed(&index, root);
    }
    symbolic_layout_by(types, root, |identity| {
        terminal_psi::types::structural_type_position(types, identity)
    })
}

pub(crate) fn layout_is_symbolic_indexed(
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    root: StructuralTypeId,
) -> bool {
    symbolic_layout_by(types.types(), root, |identity| types.position(identity))
}

fn symbolic_layout_by(
    declarations: &[StructuralTypeDeclaration],
    root: StructuralTypeId,
    position: impl Fn(StructuralTypeId) -> Option<usize>,
) -> bool {
    use crate::slot_worklist::SlotWorklist;

    fn scalar_is_symbolic(scalar: ScalarType) -> bool {
        matches!(
            scalar,
            ScalarType::Integer(integer) if integer.bits().is_none() && !integer.is_address()
        )
    }

    // Only reachability matters. A backedge cannot introduce a parameter
    // on its own, and each live field still contributes its own scalar width.
    let Some(root_slot) = position(root) else {
        return true;
    };
    let enqueue = |pending: &mut SlotWorklist, identity| {
        let Some(slot) = position(identity) else {
            return false;
        };
        if slot != root_slot {
            pending.enqueue_slot(slot);
        }
        true
    };
    let mut pending = SlotWorklist::default();
    let mut slot = root_slot;
    loop {
        let shape = &declarations[slot].shape;
        match shape {
            StructuralTypeShape::TypeParameter | StructuralTypeShape::BorrowingOpaque { .. } => {
                return true;
            }
            StructuralTypeShape::PrimitiveScalar(scalar) => {
                if scalar_is_symbolic(*scalar) {
                    return true;
                }
            }
            StructuralTypeShape::FixedArray { element, length } => {
                if matches!(length, terminal_psi::ArrayExtent::Parameter { .. })
                    || !enqueue(&mut pending, *element)
                {
                    return true;
                }
            }
            StructuralTypeShape::Record { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. } => {
                for field in shape.fields().filter(|field| !field.relevance.is_erased()) {
                    match field.field_type {
                        StructuralFieldType::Scalar(scalar) if scalar_is_symbolic(scalar) => {
                            return true;
                        }
                        StructuralFieldType::Structural(child) if !enqueue(&mut pending, child) => {
                            return true;
                        }
                        StructuralFieldType::Scalar(_)
                        | StructuralFieldType::Atomic(_)
                        | StructuralFieldType::AtomicBoundedInteger(_)
                        | StructuralFieldType::BoundedInteger(_)
                        | StructuralFieldType::RefinedScalar(_)
                        | StructuralFieldType::IeeeFloat(_)
                        | StructuralFieldType::ByteSequence(_)
                        | StructuralFieldType::PredicateByteSequence { .. }
                        | StructuralFieldType::Structural(_)
                        | StructuralFieldType::Erased { .. } => {}
                    }
                }
            }
            StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::ElementView { .. }
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::Opaque => {}
        }
        let Some(next) = pending.pop() else {
            return false;
        };
        slot = next;
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod audit_tests {
    use super::*;
    use semantic_vocabulary::{
        AtomicCellType, AuthoredRecordStorage, CallableContractId, IeeeFloatFormat, IntegerSign,
        IntegerType, MachineId, StructuralFieldId, ValueId, WidthParameter,
    };
    use terminal_psi::{BindingRelevance, TerminalIdentityIndex};

    fn id(raw: u64) -> StructuralTypeId {
        StructuralTypeId::new(raw).unwrap()
    }

    fn decl(raw: u64, shape: StructuralTypeShape) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id: id(raw),
            identity: TerminalIdentityIndex(raw as u32),
            shape,
            requires: Vec::new(),
            quotient_carrier: None,
            owns_linear_claim: false,
            no_code_affine_cleanup: true,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
        }
    }

    fn check_symbolic_layout(
        types: &[StructuralTypeDeclaration],
        root: StructuralTypeId,
        expected: bool,
    ) {
        let index = crate::descriptor_lifetimes::StructuralTypeIndex::new(types);
        assert_eq!(layout_is_symbolic(types, root), expected);
        assert_eq!(layout_is_symbolic_indexed(&index, root), expected);
    }

    #[test]
    fn symbolic_layout_handles_deep_arrays_and_sparse_backedges() {
        let depth = 4096;
        let distant = (1u64 << 48) + 1;
        let array = |element| StructuralTypeShape::FixedArray {
            element: id(element),
            length: terminal_psi::ArrayExtent::Literal(1),
        };
        let mut types: Vec<_> = (1..=depth)
            .map(|identity| {
                decl(
                    identity,
                    array(if identity == depth {
                        distant
                    } else {
                        identity + 1
                    }),
                )
            })
            .collect();
        check_symbolic_layout(&types, id(1), true);
        types.push(decl(distant, array(1)));
        check_symbolic_layout(&types, id(1), false);
        types.last_mut().unwrap().shape = StructuralTypeShape::TypeParameter;
        check_symbolic_layout(&types, id(1), true);
    }

    #[test]
    fn symbolic_layout_checks_case_fields_after_repeated_children() {
        let field = |ordinal: u32, field_type, relevance| StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            inline_carrier: None,
            id: StructuralFieldId::new(u64::from(ordinal)).unwrap(),
            identity: TerminalIdentityIndex(ordinal),
            field_type,
            relevance,
            storage: None,
        };
        let child = StructuralFieldType::Structural(id(2));
        let width = StructuralFieldType::Scalar(ScalarType::Integer(IntegerType::parameterized(
            IntegerSign::Unsigned,
            WidthParameter {
                owner: MachineId::new(1).unwrap(),
                value: ValueId::new(1).unwrap(),
            },
        )));
        let mut types = [
            decl(
                2,
                StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                )),
            ),
            decl(
                1,
                StructuralTypeShape::Mixed {
                    fields: vec![field(1, child.clone(), BindingRelevance::Relevant)],
                    cases: vec![terminal_psi::StructuralCaseDeclaration {
                        declaration_identity: Default::default(),
                        id: semantic_vocabulary::StructuralCaseId::new(1).unwrap(),
                        identity: TerminalIdentityIndex(1),
                        fields: vec![
                            field(2, child, BindingRelevance::Relevant),
                            field(3, width, BindingRelevance::Erased),
                        ],
                    }],
                },
            ),
            decl(2, StructuralTypeShape::TypeParameter),
        ];
        check_symbolic_layout(&types, id(1), false);
        types[1].shape.fields_mut().last().unwrap().relevance = BindingRelevance::Relevant;
        check_symbolic_layout(&types, id(1), true);
    }

    #[test]
    fn scalar_placement_covers_all_concrete_scalar_variants_and_refuses_unbounded_or_symbolic() {
        let carriers = Some(TargetCarrierLayout {
            pointer_byte_size: 8,
            pointer_byte_alignment: 8,
            descriptor_byte_size: 16,
            descriptor_byte_alignment: 8,
            case_tag_byte_size: 4,
            case_tag_byte_alignment: 4,
        });
        assert_eq!(
            scalar_field_storage_geometry(
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                carriers
            ),
            Ok((1, 1))
        );
        assert_eq!(
            scalar_field_storage_geometry(
                ScalarType::IeeeFloat(IeeeFloatFormat::Binary32),
                carriers
            ),
            Ok((4, 4))
        );
        assert_eq!(
            scalar_field_storage_geometry(
                ScalarType::IeeeFloat(IeeeFloatFormat::Binary64),
                carriers
            ),
            Ok((8, 8))
        );
        assert_eq!(
            scalar_field_storage_geometry(
                ScalarType::Callable(CallableContractId::new(1).unwrap()),
                carriers
            ),
            Ok((8, 8))
        );
        let unbounded = ScalarType::Integer(IntegerType::unbounded(IntegerSign::Signed));
        assert_eq!(
            scalar_field_storage_geometry(unbounded, carriers),
            Err(StorageGeometryError::UnsupportedScalar(unbounded))
        );
        let symbolic = ScalarType::Integer(IntegerType::parameterized(
            IntegerSign::Unsigned,
            WidthParameter {
                owner: MachineId::new(1).unwrap(),
                value: ValueId::new(1).unwrap(),
            },
        ));
        assert_eq!(
            scalar_field_storage_geometry(symbolic, carriers),
            Err(StorageGeometryError::UnsupportedScalar(symbolic))
        );
    }

    #[test]
    fn live_erased_field_reports_invalid_record_storage_and_unplaced_shapes_stay_refused() {
        let malformed_record = decl(
            1,
            StructuralTypeShape::Record {
                storage: StructuralRecordStorage::Packed,
                fields: vec![StructuralFieldDeclaration {
                    declaration_identity: Default::default(),
                    inline_carrier: None,
                    id: StructuralFieldId::new(1).unwrap(),
                    identity: TerminalIdentityIndex(1),
                    relevance: BindingRelevance::Relevant,
                    field_type: StructuralFieldType::Erased {
                        type_identity: TerminalIdentityIndex(2),
                        scalar: None,
                    },
                    storage: None,
                }],
            },
        );
        let access_view = decl(
            2,
            StructuralTypeShape::Record {
                storage: StructuralRecordStorage::AccessView(AuthoredRecordStorage {
                    byte_size: 4,
                    byte_alignment: 4,
                }),
                fields: Vec::new(),
            },
        );
        let opaque = decl(3, StructuralTypeShape::Opaque);
        let unsupported_atomic = decl(
            4,
            StructuralTypeShape::AtomicCell(AtomicCellType::Integer(
                IntegerType::new(IntegerSign::Unsigned, 13).unwrap(),
            )),
        );
        let types = [malformed_record, access_view, opaque, unsupported_atomic];
        let mut geometry = ReferenceStorageGeometry::new(types.iter(), |application| {
            Err(StorageGeometryError::UnresolvedExtent(application))
        });
        assert_eq!(
            geometry.layout(id(1)),
            Err(StorageGeometryError::InvalidRecordStorage(id(1)))
        );
        assert_eq!(
            geometry.layout(id(2)),
            Err(StorageGeometryError::UnsupportedType(id(2)))
        );
        assert_eq!(
            geometry.record_fields(id(2)).err(),
            Some(StorageGeometryError::UnsupportedType(id(2)))
        );
        assert_eq!(
            geometry.record_fields(id(3)).err(),
            Some(StorageGeometryError::UnsupportedType(id(3)))
        );
        assert_eq!(
            geometry.sum_layout(id(3)),
            Err(StorageGeometryError::UnsupportedType(id(3)))
        );
        assert_eq!(
            geometry.layout(id(3)),
            Err(StorageGeometryError::UnsupportedType(id(3)))
        );
        assert_eq!(
            geometry.layout(id(4)),
            Err(StorageGeometryError::UnsupportedScalar(
                ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 13).unwrap())
            ))
        );
    }
}
