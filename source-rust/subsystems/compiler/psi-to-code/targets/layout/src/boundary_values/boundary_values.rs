// We construct bounded native boundary-value signature graphs (`BoundaryValueLayout`)
// and short-lived Terminal storage projections (`TerminalBoundaryRecipes`) from
// retained structural types and closed realization inputs. `TerminalBoundaryRecipes`
// walks `TerminalModule` declarations into arena-backed `BoundaryValueRecipes`,
// memoizing closed structural types and rejecting by-value recursion via an explicit
// `visiting` stack. `BoundaryValueLayout` then lowers those recipes for a concrete
// `NativeTarget` into flat `shapes` and `fields` tables (each capped at 256 entries so
// graph indices fit in `u16`), classifies homogeneous float aggregates (1..=4 contiguous
// same-width floats with matching record size and alignment), and records exact
// per-occurrence opaque selection coordinates.
//
// We intentionally do not choose opaque representations or authorize boundary crossings
// here. Opaque types lacking a pre-selected carrier, generic type parameters, rigid
// array extents, zero-sized records, recursive by-value records, and sums with payload storage are
// refused at recipe or layout construction rather than approximated.

use arena::Handle;
use calling_conventions::{
    BoundaryValueClass, BoundaryValueField, BoundaryValueGraph, BoundaryValueShape, ValueClass,
    ValueShape,
};
mod recipes;
use recipes::{
    BoundaryFieldRecipe, BoundaryRecordStorage, BoundaryValueRecipe, BoundaryValueRecipes,
};
use semantic_vocabulary::{
    ClosedScalarType, ScalarApplicationId, ScalarType, StructuralFieldId, StructuralTypeId,
};
use target::NativeTarget;
use terminal_psi::layouts::record_storage::{
    StorageGeometryError, foreign_opaque_carrier, foreign_record_storage, foreign_sum_storage,
};
use terminal_psi::{
    StructuralCaseDeclaration, StructuralFieldDeclaration, StructuralFieldType,
    StructuralRecordStorage, StructuralSumStorage, StructuralTypeShape, TerminalModule,
};

pub const BOUNDARY_VALUE_SHAPE_CAPACITY: usize = 256;
pub const BOUNDARY_VALUE_FIELD_CAPACITY: usize = 256;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryOpaqueOccurrence {
    pub selection_ordinal: usize, // Index into the module's foreign opaque carrier selection roster.
    pub shape_root: u16, // Index into `BoundaryValueLayout::shapes` for this specific occurrence.
}

pub struct BoundaryValueLayout {
    target: NativeTarget,
    shapes: Vec<BoundaryValueShape>, // Bounded by `BOUNDARY_VALUE_SHAPE_CAPACITY` (256) so roots fit `u16`.
    fields: Vec<BoundaryValueField>, // Bounded by `BOUNDARY_VALUE_FIELD_CAPACITY` (256).
    opaque_occurrences: Vec<BoundaryOpaqueOccurrence>,
}

impl BoundaryValueLayout {
    pub fn new(target: impl Into<crate::layout::LayoutTarget>) -> Self {
        let (target, _) = target.into().into_parts();
        Self {
            target,
            shapes: Vec::new(),
            fields: Vec::new(),
            opaque_occurrences: Vec::new(),
        }
    }

    pub fn graph(&self) -> BoundaryValueGraph<'_> {
        BoundaryValueGraph {
            shapes: &self.shapes,
            fields: &self.fields,
        }
    }

    /// Compares one published value to its canonical layout, independent of
    /// its indices in the signature. Each field keeps its offset and carrier.
    #[cfg(test)]
    pub fn matches_value(&self, expected: u16, actual: &BoundaryValueGraph<'_>, root: u16) -> bool {
        self.matches_value_internal(expected, actual, root, None)
    }

    /// Compares one published value to its canonical layout and appends each
    /// matched opaque occurrence rewritten to its actual shape root in `actual`.
    pub fn matches_value_with_opaque_occurrences(
        &self,
        expected: u16,
        actual: &BoundaryValueGraph<'_>,
        root: u16,
        matched_opaques: &mut Vec<BoundaryOpaqueOccurrence>,
    ) -> bool {
        let initial_len = matched_opaques.len();
        if self.matches_value_internal(expected, actual, root, Some(matched_opaques)) {
            true
        } else {
            matched_opaques.truncate(initial_len);
            false
        }
    }

    fn matches_value_internal(
        &self,
        expected: u16,
        actual: &BoundaryValueGraph<'_>,
        root: u16,
        mut matched_opaques: Option<&mut Vec<BoundaryOpaqueOccurrence>>,
    ) -> bool {
        let (Some(expected_shape), Some(published)) = (
            self.shapes.get(usize::from(expected)),
            actual.shapes.get(usize::from(root)),
        ) else {
            return false;
        };
        if expected_shape.byte_size != published.byte_size
            || expected_shape.alignment != published.alignment
        {
            return false;
        }
        // Recursion follows the bounded, acyclic value tree built by this
        // layout. A published child index alone cannot drive traversal.
        let children_match = match (expected_shape.class, published.class) {
            (
                BoundaryValueClass::FixedArray {
                    element,
                    length,
                    element_stride,
                },
                BoundaryValueClass::FixedArray {
                    element: other_element,
                    length: other_length,
                    element_stride: other_stride,
                },
            ) => {
                length == other_length
                    && element_stride == other_stride
                    && self.matches_value_internal(
                        element,
                        actual,
                        other_element,
                        matched_opaques.as_deref_mut(),
                    )
            }
            (
                BoundaryValueClass::Record {
                    first_field,
                    field_count,
                },
                BoundaryValueClass::Record {
                    first_field: other_first,
                    field_count: other_count,
                },
            ) => {
                let length = usize::from(field_count);
                let first = usize::from(first_field);
                let other_first = usize::from(other_first);
                field_count == other_count
                    && actual
                        .fields
                        .get(other_first..other_first + length)
                        .is_some_and(|fields| {
                            self.fields[first..first + length].iter().zip(fields).all(
                                |(expected_field, published_field)| {
                                    expected_field.byte_offset == published_field.byte_offset
                                        && self.matches_value_internal(
                                            expected_field.shape,
                                            actual,
                                            published_field.shape,
                                            matched_opaques.as_deref_mut(),
                                        )
                                },
                            )
                        })
            }
            _ => expected_shape.class == published.class,
        };
        if !children_match {
            return false;
        }
        if let Some(matched) = matched_opaques
            && !self.opaque_occurrences.is_empty()
        {
            for occurrence in self
                .opaque_occurrences
                .iter()
                .filter(|occurrence| occurrence.shape_root == expected)
            {
                let remapped = BoundaryOpaqueOccurrence {
                    selection_ordinal: occurrence.selection_ordinal,
                    shape_root: root,
                };
                if !matched.contains(&remapped) {
                    matched.push(remapped);
                }
            }
        }
        true
    }

    pub fn into_parts(
        self,
    ) -> (
        Vec<BoundaryValueShape>,
        Vec<BoundaryValueField>,
        Vec<BoundaryOpaqueOccurrence>,
    ) {
        (self.shapes, self.fields, self.opaque_occurrences)
    }

    pub fn value_type(
        &mut self,
        recipes: &BoundaryValueRecipes,
        recipe: Handle<BoundaryValueRecipe>,
    ) -> Result<(ValueShape, u16), String> {
        let recipe = recipes.values.get(recipe);
        match recipe {
            BoundaryValueRecipe::Absent => Err("boundary value recipe is absent".into()),
            BoundaryValueRecipe::Integer { byte_size } => {
                let shape = ValueShape::integer(u32::from(*byte_size), (*byte_size).clamp(1, 8));
                self.append_abi(BoundaryValueClass::Integer, shape)
            }
            BoundaryValueRecipe::Float { byte_size } => {
                self.append_abi(BoundaryValueClass::Float, ValueShape::float(*byte_size))
            }
            BoundaryValueRecipe::Reference { descriptor } => {
                let layout = if *descriptor {
                    crate::layout::fat_descriptor_layout(self.target)
                } else {
                    crate::layout::pointer_layout(self.target)
                };
                let byte_size = u16::try_from(layout.size).map_err(|_| {
                    "target pointer-shaped extent exceeds boundary shape range".to_owned()
                })?;
                let alignment = u16::try_from(layout.alignment).map_err(|_| {
                    "target pointer-shaped extent exceeds boundary shape range".to_owned()
                })?;
                self.append_abi(
                    BoundaryValueClass::Reference,
                    ValueShape::integer(u32::from(byte_size), alignment),
                )
            }
            BoundaryValueRecipe::FixedArray {
                element,
                length,
                element_stride,
            } => {
                let (element, element_root) = self.value_type(recipes, *element)?;
                let stride = match *element_stride {
                    Some(stride) => {
                        let element_size = u64::from(element.byte_size);
                        let element_alignment = u64::from(element.alignment);
                        if stride < element_size {
                            return Err(format!(
                                "fixed-array element stride {stride} is smaller than element size {element_size}"
                            ));
                        }
                        if element_alignment == 0 || stride % element_alignment != 0 {
                            return Err(format!(
                                "fixed-array element stride {stride} is not a multiple of element alignment {element_alignment}"
                            ));
                        }
                        stride
                    }
                    None => u64::from(element.byte_size),
                };
                let stride_u16 = u16::try_from(stride)
                    .map_err(|_| "fixed-array element stride exceeds 65535 bytes".to_owned())?;
                let stored_stride = element_stride.map(|_| stride_u16);
                let size = stride
                    .checked_mul(*length)
                    .ok_or_else(|| "fixed-array boundary shape overflows".to_owned())?;
                let alignment = if *length == 0 { 1 } else { element.alignment };
                // Strided arrays (and fixed arrays in general) are emitted as integer
                // aggregates here so padding between float elements poisons HFA candidacy.
                let shape = ValueShape::integer(
                    u32::try_from(size)
                        .map_err(|_| "fixed-array boundary shape exceeds 65535 bytes".to_owned())?,
                    alignment,
                );
                let root = abi_boundary_shape(
                    &mut self.shapes,
                    BoundaryValueClass::FixedArray {
                        element: element_root,
                        length: u16::try_from(*length).map_err(|_| {
                            "fixed-array boundary length exceeds 65535 elements".to_owned()
                        })?,
                        element_stride: stored_stride,
                    },
                    &shape,
                )?;
                Ok((shape, root))
            }
            BoundaryValueRecipe::Record {
                name,
                fields,
                storage,
            } => {
                let fields = recipes.fields.span_or_empty(*fields);
                self.record(recipes, name, fields, storage.as_ref())
            }
            BoundaryValueRecipe::TargetSum {
                name,
                tag_byte_offset,
                tag_byte_size,
                fields,
                storage,
            } => {
                let fields = recipes.fields.span_or_empty(*fields);
                self.target_sum(
                    recipes,
                    name,
                    *tag_byte_offset,
                    *tag_byte_size,
                    fields,
                    storage,
                )
            }
            BoundaryValueRecipe::Opaque {
                name,
                carrier_name,
                selection_ordinal,
                carrier,
            } => {
                let (shape, shape_root) = self.value_type(recipes, *carrier).map_err(|reason| format!("selected carrier `{carrier_name}` cannot represent boundary-opaque `{name}` by value: {reason}"))?;
                let use_ = BoundaryOpaqueOccurrence {
                    selection_ordinal: *selection_ordinal,
                    shape_root,
                };
                if !self.opaque_occurrences.contains(&use_) {
                    self.opaque_occurrences.push(use_);
                }
                Ok((shape, shape_root))
            }
        }
    }

    fn append_abi(
        &mut self,
        class: BoundaryValueClass,
        shape: ValueShape,
    ) -> Result<(ValueShape, u16), String> {
        let root = abi_boundary_shape(&mut self.shapes, class, &shape)?;
        Ok((shape, root))
    }

    fn record(
        &mut self,
        recipes: &BoundaryValueRecipes,
        name: &str,
        fields: &[BoundaryFieldRecipe],
        storage: Option<&BoundaryRecordStorage>,
    ) -> Result<(ValueShape, u16), String> {
        let mut size = 0u64;
        let mut alignment = 1u64;
        let mut float_member_size = None;
        let mut float_members = 0usize;
        let mut record_fields = Vec::with_capacity(fields.len());
        for field in fields {
            let (shape, field_root) = self.value_type(recipes, field.value)?;
            let field_alignment = u64::from(shape.alignment);
            let field_offset = field
                .byte_offset
                .unwrap_or_else(|| align_up(size, field_alignment));
            size = size.max(
                field_offset
                    .checked_add(u64::from(shape.byte_size))
                    .ok_or_else(|| format!("data `{name}` boundary layout overflows"))?,
            );
            record_fields.push(BoundaryValueField {
                shape: field_root,
                byte_offset: u16::try_from(field_offset)
                    .map_err(|_| format!("data `{name}` field offset exceeds 65535 bytes"))?,
            });
            alignment = alignment.max(field_alignment);
            // `usize::MAX` poisons HFA candidacy once any non-float or mismatched-width
            // float field appears, so later float fields cannot re-enable HFA classification.
            match shape.class {
                ValueClass::Float
                    if float_members != usize::MAX
                        && float_member_size.is_none_or(|prior| prior == shape.byte_size) =>
                {
                    float_member_size = Some(shape.byte_size);
                    float_members += 1;
                }
                ValueClass::Float
                | ValueClass::Integer
                | ValueClass::IntegerAggregate
                | ValueClass::Vector128
                | ValueClass::BorrowedReference
                | ValueClass::BorrowedScalarReference
                | ValueClass::HomogeneousFloatAggregate { .. }
                | ValueClass::SystemVAggregate { .. } => float_members = usize::MAX,
            }
        }
        if let Some(storage) = storage {
            if size > storage.byte_size {
                return Err(format!(
                    "data `{name}` field extent ({size} bytes) exceeds authored record storage size ({} bytes)",
                    storage.byte_size
                ));
            }
            size = storage.byte_size;
            alignment = storage.byte_alignment;
        } else {
            size = align_up(size, alignment);
        }
        if size == 0 {
            return Err(format!(
                "zero-sized data `{name}` cannot cross a boundary by value"
            ));
        }
        let size = u16::try_from(size)
            .map_err(|_| format!("data `{name}` boundary shape exceeds 65535 bytes"))?;
        let alignment = u16::try_from(alignment)
            .map_err(|_| format!("data `{name}` boundary alignment exceeds 65535 bytes"))?;
        let abi = if (1..=4).contains(&float_members)
            && float_member_size.is_some_and(|member_size| {
                u64::from(size) == u64::from(member_size) * float_members as u64
                    && u32::from(alignment) == member_size
                    && record_fields.iter().enumerate().all(|(ordinal, field)| {
                        u64::from(field.byte_offset) == ordinal as u64 * u64::from(member_size)
                    })
            }) {
            ValueShape::homogeneous_float_aggregate(
                u16::try_from(float_member_size.expect("float member count has size"))
                    .map_err(|_| "float member size exceeds boundary shape range".to_owned())?,
                u8::try_from(float_members).expect("HFA member count fits u8"),
            )
        } else {
            ValueShape::integer(u32::from(size), alignment)
        };
        if self.fields.len().saturating_add(record_fields.len()) > BOUNDARY_VALUE_FIELD_CAPACITY {
            return Err(format!(
                "boundary signature exceeds the normalized field capacity of {BOUNDARY_VALUE_FIELD_CAPACITY}"
            ));
        }
        let first_field =
            u16::try_from(self.fields.len()).expect("boundary field capacity fits u16");
        let field_count = u16::try_from(record_fields.len())
            .map_err(|_| format!("data `{name}` has more than 65535 boundary fields"))?;
        self.fields.extend(record_fields);
        let root = abi_boundary_shape(
            &mut self.shapes,
            BoundaryValueClass::Record {
                first_field,
                field_count,
            },
            &abi,
        )?;
        Ok((abi, root))
    }

    fn target_sum(
        &mut self,
        recipes: &BoundaryValueRecipes,
        name: &str,
        tag_byte_offset: u64,
        tag_byte_size: u64,
        fields: &[BoundaryFieldRecipe],
        storage: &BoundaryRecordStorage,
    ) -> Result<(ValueShape, u16), String> {
        if storage.byte_size == 0 {
            return Err(format!(
                "zero-sized data `{name}` cannot cross a boundary by value"
            ));
        }
        if storage.byte_alignment == 0 || !storage.byte_alignment.is_power_of_two() {
            return Err(format!(
                "data `{name}` boundary alignment ({}) is not a nonzero power of two",
                storage.byte_alignment
            ));
        }
        if !(1..=8).contains(&tag_byte_size)
            || tag_byte_offset
                .checked_add(tag_byte_size)
                .is_none_or(|end| end > storage.byte_size)
        {
            return Err(format!(
                "data `{name}` tag placement exceeds its boundary storage"
            ));
        }
        let size = u16::try_from(storage.byte_size)
            .map_err(|_| format!("data `{name}` boundary shape exceeds 65535 bytes"))?;
        let alignment = u16::try_from(storage.byte_alignment)
            .map_err(|_| format!("data `{name}` boundary alignment exceeds 65535 bytes"))?;
        let tag_offset = u16::try_from(tag_byte_offset)
            .map_err(|_| format!("data `{name}` tag offset exceeds 65535 bytes"))?;
        let tag_size_u16 = u16::try_from(tag_byte_size)
            .map_err(|_| format!("data `{name}` tag size exceeds 65535 bytes"))?;
        let (_, tag_root) = self.append_abi(
            BoundaryValueClass::Integer,
            ValueShape::integer(u32::from(tag_size_u16), tag_size_u16.clamp(1, 8)),
        )?;
        let mut record_fields = Vec::with_capacity(fields.len() + 1);
        // Emit the integer tag first so HFA candidacy is unconditionally poisoned
        // and overlapping case fields merge per target psABI eightbyte rules.
        record_fields.push(BoundaryValueField {
            shape: tag_root,
            byte_offset: tag_offset,
        });
        for field in fields {
            let field_offset = field.byte_offset.ok_or_else(|| {
                format!("data `{name}` target sum field requires an explicit byte offset")
            })?;
            let (shape, field_root) = self.value_type(recipes, field.value)?;
            let field_end = field_offset
                .checked_add(u64::from(shape.byte_size))
                .ok_or_else(|| format!("data `{name}` boundary layout overflows"))?;
            if field_end > storage.byte_size {
                return Err(format!(
                    "data `{name}` field extent ({field_end} bytes) exceeds authored sum storage size ({} bytes)",
                    storage.byte_size
                ));
            }
            record_fields.push(BoundaryValueField {
                shape: field_root,
                byte_offset: u16::try_from(field_offset)
                    .map_err(|_| format!("data `{name}` field offset exceeds 65535 bytes"))?,
            });
        }
        // Tagged sums carry an integer tag and overlaid case payloads, so they
        // never classify as a homogeneous float aggregate.
        let abi = ValueShape::integer(u32::from(size), alignment);
        if self.fields.len().saturating_add(record_fields.len()) > BOUNDARY_VALUE_FIELD_CAPACITY {
            return Err(format!(
                "boundary signature exceeds the normalized field capacity of {BOUNDARY_VALUE_FIELD_CAPACITY}"
            ));
        }
        let first_field =
            u16::try_from(self.fields.len()).expect("boundary field capacity fits u16");
        let field_count = u16::try_from(record_fields.len())
            .map_err(|_| format!("data `{name}` has more than 65535 boundary fields"))?;
        self.fields.extend(record_fields);
        let root = abi_boundary_shape(
            &mut self.shapes,
            BoundaryValueClass::Record {
                first_field,
                field_count,
            },
            &abi,
        )?;
        Ok((abi, root))
    }
}

pub fn append_boundary_value_shape(
    shapes: &mut Vec<BoundaryValueShape>,
    shape: BoundaryValueShape,
) -> Result<u16, String> {
    if shapes.len() >= BOUNDARY_VALUE_SHAPE_CAPACITY {
        return Err(format!(
            "boundary signature exceeds the normalized shape capacity of {BOUNDARY_VALUE_SHAPE_CAPACITY}"
        ));
    }
    let index = u16::try_from(shapes.len()).expect("boundary shape capacity fits u16");
    shapes.push(shape);
    Ok(index)
}

fn abi_boundary_shape(
    shapes: &mut Vec<BoundaryValueShape>,
    class: BoundaryValueClass,
    abi: &ValueShape,
) -> Result<u16, String> {
    append_boundary_value_shape(
        shapes,
        BoundaryValueShape {
            class,
            byte_size: u16::try_from(abi.byte_size)
                .map_err(|_| "boundary shape exceeds 65535 bytes".to_owned())?,
            alignment: abi.alignment,
        },
    )
}

// Saturate to `u64::MAX` on overflow so callers' `checked_add` / `u16::try_from`
// checks fail closed instead of wrapping to a small valid-looking offset.
fn align_up(value: u64, alignment: u64) -> u64 {
    value
        .checked_add(alignment.saturating_sub(1))
        .map(|value| value / alignment * alignment)
        .unwrap_or(u64::MAX)
}

pub struct TerminalBoundaryRecipes<
    'module,
    Extents,
    ScalarProjection = fn(ScalarType) -> Option<ClosedScalarType>,
> {
    module: &'module TerminalModule,
    target: &'module str,
    extents: Extents,
    scalar_projection: Option<ScalarProjection>, // `Some` for publication-backed modules; `None` only for standalone raw metadata.
    // Internal traversal state:
    visiting: Vec<StructuralTypeId>, // Active recursion stack to detect cyclic by-value records.
    closed: Vec<(StructuralTypeId, Handle<BoundaryValueRecipe>)>, // Memoized recipes per structural type.
    fields: Vec<(StructuralTypeId, StructuralFieldId, usize)>, // Maps live `(record, field)` to its packed recipe ordinal.
    recipes: BoundaryValueRecipes,
}

impl<'module, Extents> TerminalBoundaryRecipes<'module, Extents>
where
    Extents: Fn(ScalarApplicationId) -> Result<u64, StorageGeometryError>,
{
    pub fn new(module: &'module TerminalModule, target: &'module str, extents: Extents) -> Self {
        Self {
            module,
            target,
            extents,
            scalar_projection: None,
            visiting: Vec::new(),
            closed: Vec::new(),
            fields: Vec::new(),
            recipes: BoundaryValueRecipes::default(),
        }
    }
}

impl<'module, Extents, ScalarProjection> TerminalBoundaryRecipes<'module, Extents, ScalarProjection>
where
    Extents: Fn(ScalarApplicationId) -> Result<u64, StorageGeometryError>,
    ScalarProjection: Fn(ScalarType) -> Option<ClosedScalarType>,
{
    /// Actual publication-backed recipes borrow their owner's closed catalog.
    /// A missing descriptor refuses; only independent raw metadata uses `new`.
    pub fn with_closed_scalars(
        module: &'module TerminalModule,
        target: &'module str,
        extents: Extents,
        scalar_projection: ScalarProjection,
    ) -> Self {
        Self {
            module,
            target,
            extents,
            scalar_projection: Some(scalar_projection),
            visiting: Vec::new(),
            closed: Vec::new(),
            fields: Vec::new(),
            recipes: BoundaryValueRecipes::default(),
        }
    }

    pub fn recipes(&self) -> &BoundaryValueRecipes {
        &self.recipes
    }

    pub fn record_field(
        &mut self,
        record: StructuralTypeId,
        field: StructuralFieldId,
    ) -> Result<(Handle<BoundaryValueRecipe>, usize), String> {
        let recipe = self.value(record)?;
        let ordinal = self
            .fields
            .iter()
            .find(|(owner, candidate, _)| *owner == record && *candidate == field)
            .map(|(_, _, ordinal)| *ordinal)
            .ok_or("boundary record has no exact live field recipe")?;
        Ok((recipe, ordinal))
    }

    pub fn scalar(&mut self, scalar: ScalarType) -> Result<Handle<BoundaryValueRecipe>, String> {
        let closed = match &self.scalar_projection {
            Some(project) => {
                project(scalar).ok_or("boundary scalar is not retained by its closed module")?
            }
            None => ClosedScalarType::try_from(scalar)
                .map_err(|reason| format!("boundary scalar is not closed: {reason}"))?,
        };
        if closed.as_checking() != scalar {
            return Err("boundary scalar projection changes its supplied type".into());
        }
        let recipe = match closed {
            ClosedScalarType::Callable(_) => {
                return Err("local machine value requires an admitted boundary proxy".into());
            }
            ClosedScalarType::UnsizedBoolean => {
                return Err(
                    "boundary Boolean requires an explicit storage width; use a sized Boolean such as `bool8`"
                        .into(),
                );
            }
            ClosedScalarType::BooleanBits(width) => BoundaryValueRecipe::Integer {
                byte_size: width.bytes(),
            },
            ClosedScalarType::Integer(integer) if integer.bits() % 8 == 0 => {
                BoundaryValueRecipe::Integer {
                    byte_size: integer.bits() / 8,
                }
            }
            ClosedScalarType::Integer(_) => {
                return Err("boundary integer has no fixed byte width".into());
            }
            ClosedScalarType::IeeeFloat(format) => BoundaryValueRecipe::Float {
                byte_size: format.byte_size(),
            },
        };
        Ok(self.recipes.values.insert(recipe))
    }

    pub fn reference(
        &mut self,
        referent: StructuralTypeId,
    ) -> Result<Handle<BoundaryValueRecipe>, String> {
        let descriptor = self
            .module
            .foreign_reference_descriptor(referent)
            .ok_or("referent has no retained foreign reference representation")?;
        Ok(self
            .recipes
            .values
            .insert(BoundaryValueRecipe::Reference { descriptor }))
    }

    pub fn value(
        &mut self,
        structural_type: StructuralTypeId,
    ) -> Result<Handle<BoundaryValueRecipe>, String> {
        if let Some((_, recipe)) = self
            .closed
            .iter()
            .find(|(candidate, _)| *candidate == structural_type)
        {
            return Ok(*recipe);
        }
        if self.visiting.contains(&structural_type) {
            return Err("recursive by-value Terminal data has no finite boundary shape".into());
        }
        self.visiting.push(structural_type);
        let result = self.value_recipe(structural_type);
        self.visiting.pop();
        let recipe = result?;
        self.closed.push((structural_type, recipe));
        Ok(recipe)
    }

    fn value_recipe(
        &mut self,
        structural_type: StructuralTypeId,
    ) -> Result<Handle<BoundaryValueRecipe>, String> {
        let declaration = self
            .module
            .structural_type(structural_type)
            .ok_or("boundary value has no canonical storage declaration")?;
        if let Some((selection_ordinal, selected)) =
            foreign_opaque_carrier(self.module, declaration)?
        {
            let carrier = self.value(selected.carrier)?;
            return Ok(self.recipes.values.insert(BoundaryValueRecipe::Opaque {
                name: std::sync::Arc::from(&*selected.application.opaque_identity),
                carrier_name: std::sync::Arc::from(&*selected.application.carrier_identity),
                selection_ordinal,
                carrier,
            }));
        }
        let recipe = match &declaration.shape {
            StructuralTypeShape::TypeParameter => {
                return Err(
                    "generic boundary value needs a closed application before ABI planning".into(),
                );
            }
            StructuralTypeShape::Opaque | StructuralTypeShape::BorrowingOpaque { .. } => {
                return Err(
                    "opaque boundary value needs its selected representation before ABI planning"
                        .into(),
                );
            }
            StructuralTypeShape::PrimitiveScalar(scalar) => {
                return self.scalar(*scalar);
            }
            StructuralTypeShape::AtomicCell(cell) => {
                return self.scalar(cell.scalar_type());
            }
            StructuralTypeShape::Reference { referent, .. } => {
                return self.reference(*referent);
            }
            StructuralTypeShape::ByteSequence(_) | StructuralTypeShape::ElementView { .. } => {
                BoundaryValueRecipe::Reference { descriptor: true }
            }
            StructuralTypeShape::FixedArray { element, length } => {
                BoundaryValueRecipe::FixedArray {
                    element: self.value(*element)?,
                    length: match length {
                        terminal_psi::ArrayExtent::Parameter { .. } => {
                            return Err("an array extent is still a rigid const input".into());
                        }
                        terminal_psi::ArrayExtent::Literal(count) => *count,
                        terminal_psi::ArrayExtent::Application(application) => {
                            (self.extents)(*application).map_err(|error| error.to_string())?
                        }
                    },
                    element_stride: None,
                }
            }
            StructuralTypeShape::Record { fields, storage } => {
                self.record(structural_type, declaration.identity, fields, *storage)?
            }
            StructuralTypeShape::TargetSum {
                fields,
                cases,
                storage,
            } => self.target_sum(
                structural_type,
                declaration.identity,
                fields,
                cases,
                storage,
            )?,
            StructuralTypeShape::Sum { .. } | StructuralTypeShape::Mixed { .. } => {
                // The tag is storage supplied by the sum representation.
                // It need not occur as a declared scalar in this program.
                let Some(ScalarType::Integer(tag)) = declaration
                    .shape
                    .sole_case_tag(|id| self.module.structural_type(id))
                else {
                    return Err(
                        "case data is not yet classifiable as a boundary value; pass it by reference"
                            .into(),
                    );
                };
                BoundaryValueRecipe::Integer {
                    byte_size: tag.bits().ok_or("sum has no fixed tag width")? / 8,
                }
            }
        };
        Ok(self.recipes.values.insert(recipe))
    }

    fn is_zero_sized_record(&self, recipe: Handle<BoundaryValueRecipe>) -> bool {
        match self.recipes.values.get(recipe) {
            BoundaryValueRecipe::Record {
                fields,
                storage: None,
                ..
            } => fields.is_empty(),
            BoundaryValueRecipe::Absent
            | BoundaryValueRecipe::Record { .. }
            | BoundaryValueRecipe::TargetSum { .. }
            | BoundaryValueRecipe::Integer { .. }
            | BoundaryValueRecipe::Float { .. }
            | BoundaryValueRecipe::Reference { .. }
            | BoundaryValueRecipe::FixedArray { .. }
            | BoundaryValueRecipe::Opaque { .. } => false,
        }
    }

    fn field_value_recipe(
        &mut self,
        field: &StructuralFieldDeclaration,
        storage: Option<&semantic_vocabulary::AuthoredFieldStorage>,
        skip_unstored_zero_sized: bool,
    ) -> Result<Option<Handle<BoundaryValueRecipe>>, String> {
        let value = match storage.and_then(|storage| storage.stored_scalar()) {
            Some(scalar) => self.scalar(scalar)?,
            None => match &field.field_type {
                StructuralFieldType::Structural(child) => {
                    let child_recipe = self.value(*child)?;
                    if skip_unstored_zero_sized
                        && storage.is_none()
                        && self.is_zero_sized_record(child_recipe)
                    {
                        return Ok(None);
                    }
                    child_recipe
                }
                StructuralFieldType::Scalar(_)
                | StructuralFieldType::Atomic(_)
                | StructuralFieldType::AtomicBoundedInteger(_)
                | StructuralFieldType::BoundedInteger(_)
                | StructuralFieldType::RefinedScalar(_)
                | StructuralFieldType::IeeeFloat(_) => self.scalar(
                    field
                        .field_type
                        .scalar_type()
                        .ok_or("boundary scalar field lost its carrier")?,
                )?,
                StructuralFieldType::ByteSequence(_)
                | StructuralFieldType::PredicateByteSequence { .. } => self
                    .recipes
                    .values
                    .insert(BoundaryValueRecipe::Reference { descriptor: true }),
                StructuralFieldType::Erased { .. } => {
                    return Err("boundary field has no executable storage recipe".into());
                }
            },
        };
        let value = if let Some(element_stride) =
            storage.and_then(|storage| storage.element_stride())
        {
            match self.recipes.values.get(value) {
                BoundaryValueRecipe::FixedArray {
                    element, length, ..
                } => {
                    let element = *element;
                    let length = *length;
                    self.recipes.values.insert(BoundaryValueRecipe::FixedArray {
                        element,
                        length,
                        element_stride: Some(element_stride),
                    })
                }
                BoundaryValueRecipe::Absent
                | BoundaryValueRecipe::Integer { .. }
                | BoundaryValueRecipe::Float { .. }
                | BoundaryValueRecipe::Reference { .. }
                | BoundaryValueRecipe::Record { .. }
                | BoundaryValueRecipe::TargetSum { .. }
                | BoundaryValueRecipe::Opaque { .. } => {
                    return Err(
                        "authored repeated-field stride applies only to fixed-array fields".into(),
                    );
                }
            }
        } else {
            value
        };
        Ok(Some(value))
    }

    fn record(
        &mut self,
        record: StructuralTypeId,
        identity: terminal_psi::TerminalIdentityIndex,
        fields: &[StructuralFieldDeclaration],
        storage: StructuralRecordStorage,
    ) -> Result<BoundaryValueRecipe, String> {
        let selected = foreign_record_storage(self.module, record, storage, self.target)?;
        let mut recipes = Vec::with_capacity(fields.len());
        for field in fields.iter().filter(|field| !field.relevance.is_erased()) {
            let storage = selected.field_ref(field)?;
            let Some(value) = self.field_value_recipe(field, storage, true)? else {
                continue;
            };
            let byte_offset = storage
                .map(|storage| {
                    storage
                        .byte_offset()
                        .ok_or("fragmented field has no single foreign boundary offset")
                })
                .transpose()?;
            self.fields.push((record, field.id, recipes.len()));
            recipes.push(BoundaryFieldRecipe { value, byte_offset });
        }
        Ok(BoundaryValueRecipe::Record {
            name: self
                .module
                .identities
                .text(identity)
                .ok_or("boundary record lost its declaration identity")?
                .into(),
            fields: self.recipes.fields.insert_many(recipes),
            storage: selected.storage.map(|storage| BoundaryRecordStorage {
                byte_size: storage.byte_size,
                byte_alignment: storage.byte_alignment,
            }),
        })
    }

    fn target_sum(
        &mut self,
        sum: StructuralTypeId,
        identity: terminal_psi::TerminalIdentityIndex,
        fields: &[StructuralFieldDeclaration],
        cases: &[StructuralCaseDeclaration],
        storage: &StructuralSumStorage,
    ) -> Result<BoundaryValueRecipe, String> {
        let selected = foreign_sum_storage(self.module, sum, storage, self.target)?;
        let total_fields = fields.len() + cases.iter().map(|case| case.fields.len()).sum::<usize>();
        let mut recipes = Vec::with_capacity(total_fields);
        for (ordinal, field) in fields
            .iter()
            .filter(|field| !field.relevance.is_erased())
            .enumerate()
        {
            let (byte_offset, field_storage) =
                selected.common_field_offset_and_storage(ordinal, field)?;
            let value = self
                .field_value_recipe(field, field_storage, false)?
                .ok_or("target sum common field has no boundary recipe")?;
            recipes.push(BoundaryFieldRecipe {
                value,
                byte_offset: Some(byte_offset),
            });
        }
        for (case_ordinal, case) in cases.iter().enumerate() {
            for (field_ordinal, field) in case
                .fields
                .iter()
                .filter(|field| !field.relevance.is_erased())
                .enumerate()
            {
                let (byte_offset, field_storage) =
                    selected.case_field_offset_and_storage(case_ordinal, field_ordinal, field)?;
                let value = self
                    .field_value_recipe(field, field_storage, false)?
                    .ok_or("target sum case field has no boundary recipe")?;
                recipes.push(BoundaryFieldRecipe {
                    value,
                    byte_offset: Some(byte_offset),
                });
            }
        }
        Ok(BoundaryValueRecipe::TargetSum {
            name: self
                .module
                .identities
                .text(identity)
                .ok_or("boundary sum lost its declaration identity")?
                .into(),
            tag_byte_offset: selected.tag_byte_offset,
            tag_byte_size: selected.tag_byte_size,
            fields: self.recipes.fields.insert_many(recipes),
            storage: BoundaryRecordStorage {
                byte_size: selected.storage.byte_size,
                byte_alignment: selected.storage.byte_alignment,
            },
        })
    }
}

#[cfg(test)]
mod tests {
    use super::{
        BOUNDARY_VALUE_SHAPE_CAPACITY, BoundaryValueLayout, BoundaryValueRecipe,
        TerminalBoundaryRecipes, append_boundary_value_shape,
    };
    use calling_conventions::{
        BoundaryValueClass, BoundaryValueGraph, BoundaryValueShape, ValueShape,
    };
    use semantic_vocabulary::{
        IeeeFloatFormat, IntegerSign, IntegerType, ScalarApplicationId, ScalarType,
        StructuralFieldId, StructuralTypeId,
    };
    use terminal_psi::layouts::record_storage::StorageGeometryError;
    use terminal_psi::{
        ArrayExtent, BindingRelevance, ByteSequenceCarrier, StructuralAccess,
        StructuralFieldDeclaration, StructuralFieldType, StructuralRecordStorage,
        StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityTableBuilder,
        TerminalModule,
    };

    #[test]
    fn scalar_recipes_require_the_exact_closed_projection() {
        use semantic_vocabulary::{
            ClosedIntegerType, ClosedScalarType, IntegerSign, IntegerType, MachineId, ScalarType,
            ValueId, WidthParameter,
        };
        let module = terminal_psi::TerminalModule::declarations();
        let extents = |id| Err(StorageGeometryError::UnresolvedExtent(id));
        let scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 24).unwrap());
        let closed = ClosedScalarType::try_from(scalar).unwrap();
        let project = |requested| (requested == scalar).then_some(closed);
        let mut recipes = TerminalBoundaryRecipes::with_closed_scalars(
            &module,
            "macos_arm64",
            &extents,
            &project,
        );
        let recipe = recipes.scalar(scalar).unwrap();
        assert!(matches!(
            recipes.recipes().values.get(recipe),
            BoundaryValueRecipe::Integer { byte_size: 3 }
        ));
        let other = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
        assert!(recipes.scalar(other).unwrap_err().contains("not retained"));
        let wrong = |_| {
            Some(ClosedScalarType::Integer(
                ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
            ))
        };
        let mut mismatched =
            TerminalBoundaryRecipes::with_closed_scalars(&module, "macos_arm64", &extents, &wrong);
        assert!(
            mismatched
                .scalar(scalar)
                .unwrap_err()
                .contains("changes its supplied type")
        );
        let mut independent = TerminalBoundaryRecipes::new(&module, "macos_arm64", &extents);
        let symbolic = IntegerType::parameterized(
            IntegerSign::Unsigned,
            WidthParameter {
                owner: MachineId::new(1).unwrap(),
                value: ValueId::new(2).unwrap(),
            },
        );
        assert!(
            independent
                .scalar(ScalarType::Integer(symbolic))
                .unwrap_err()
                .contains("not closed")
        );
        let non_byte = IntegerType::new(IntegerSign::Unsigned, 13).unwrap();
        assert!(
            independent
                .scalar(ScalarType::Integer(non_byte))
                .unwrap_err()
                .contains("no fixed byte width")
        );
    }

    #[test]
    fn canonical_array_recipes_consume_only_completed_extent_inputs() {
        use semantic_vocabulary::{ScalarApplicationId, ScalarType, StructuralTypeId};
        use terminal_psi::{
            ArrayExtent, StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityIndex,
        };
        let mut module = terminal_psi::TerminalModule::declarations();
        let element = StructuralTypeId::new(1).unwrap();
        let array = StructuralTypeId::new(2).unwrap();
        let application = ScalarApplicationId::new(1).unwrap();
        for (id, shape) in [
            (
                element,
                StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                )),
            ),
            (
                array,
                StructuralTypeShape::FixedArray {
                    element,
                    length: ArrayExtent::Application(application),
                },
            ),
        ] {
            module
                .types
                .structural_types
                .push(StructuralTypeDeclaration {
                    declaration_identity: Default::default(),
                    requires: Vec::new(),
                    quotient_carrier: None,
                    id,
                    identity: TerminalIdentityIndex::ABSENT,
                    owns_linear_claim: false,
                    multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                    no_code_affine_cleanup: true,
                    descriptor_cleanup: false,
                    has_erased_lifetimes: false,
                    nominal_cleanup: None,
                    shape,
                    scalar_restriction: None,
                });
        }
        for count in [2, 5] {
            let extent = |requested| {
                assert_eq!(requested, application);
                Ok(count)
            };
            let mut recipes = TerminalBoundaryRecipes::new(&module, "macos_arm64", &extent);
            let recipe = recipes.value(array).unwrap();
            let mut layout =
                BoundaryValueLayout::new(target::TargetProfile::MacosArm64.native_target());
            let (shape, _) = layout.value_type(recipes.recipes(), recipe).unwrap();
            assert_eq!(u64::from(shape.byte_size), count);
            assert_eq!(shape.alignment, 1);
        }
        let mut pending = TerminalBoundaryRecipes::new(&module, "macos_arm64", &|requested| {
            Err(StorageGeometryError::UnresolvedExtent(requested))
        });
        assert!(
            pending
                .value(array)
                .unwrap_err()
                .contains("UnresolvedExtent")
        );
    }

    #[test]
    fn identity_only_reference_transport_closes_geometry_but_not_owned_storage() {
        for descriptor in [false, true] {
            let referent = semantic_vocabulary::StructuralTypeId::new(1).unwrap();
            let mut module = terminal_psi::TerminalModule::declarations();
            module
                .types
                .structural_referents
                .push(terminal_psi::StructuralReferentIdentity {
                    id: referent,
                    identity: terminal_psi::TerminalIdentityIndex::ABSENT,
                    foreign_descriptor: descriptor,
                    abstract_opaque: false,
                });
            let mut recipes =
                TerminalBoundaryRecipes::new(&module, "macos_arm64", &|application| {
                    Err(StorageGeometryError::UnresolvedExtent(application))
                });
            let recipe = recipes
                .reference(referent)
                .expect("explicit transport role");
            let mut layout =
                BoundaryValueLayout::new(target::TargetProfile::MacosArm64.native_target());
            let (shape, _) = layout
                .value_type(recipes.recipes(), recipe)
                .expect("target geometry");
            assert_eq!(
                shape,
                ValueShape::integer(if descriptor { 16 } else { 8 }, 8)
            );
            let error = recipes
                .value(referent)
                .expect_err("transport supplied owned storage");
            assert!(
                error.contains("no canonical storage declaration"),
                "{error}"
            );
            let unknown = semantic_vocabulary::StructuralTypeId::new(2).unwrap();
            assert!(
                recipes
                    .reference(unknown)
                    .unwrap_err()
                    .contains("no retained foreign reference representation")
            );
        }
    }

    /// Geometry tests start at the same retained storage declarations as native
    /// realization, not a second recipe producer that reopens typed source.
    struct StorageTypes {
        module: TerminalModule,
        identities: TerminalIdentityTableBuilder,
        field_count: u64,
    }

    impl StorageTypes {
        fn new() -> Self {
            Self {
                module: TerminalModule::declarations(),
                identities: TerminalIdentityTableBuilder::default(),
                field_count: 0,
            }
        }

        fn insert(&mut self, name: &str, shape: StructuralTypeShape) -> StructuralTypeId {
            let id = StructuralTypeId::new(self.module.types.structural_types.len() as u64 + 1)
                .expect("fixture type");
            self.module
                .types
                .structural_types
                .push(StructuralTypeDeclaration {
                    declaration_identity: Default::default(),
                    requires: Vec::new(),
                    quotient_carrier: None,
                    id,
                    identity: self.identities.intern(name),
                    owns_linear_claim: false,
                    multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                    no_code_affine_cleanup: true,
                    descriptor_cleanup: false,
                    has_erased_lifetimes: false,
                    nominal_cleanup: None,
                    shape,
                    scalar_restriction: None,
                });
            id
        }

        fn record(
            &mut self,
            name: &str,
            fields: impl IntoIterator<Item = (&'static str, StructuralFieldType)>,
        ) -> StructuralTypeId {
            let fields = fields
                .into_iter()
                .map(|(field_name, field_type)| {
                    self.field_count += 1;
                    StructuralFieldDeclaration {
                        declaration_identity: Default::default(),
                        inline_carrier: None,
                        id: StructuralFieldId::new(self.field_count).expect("fixture field"),
                        identity: self.identities.intern(&format!("{name}::{field_name}")),
                        relevance: BindingRelevance::Relevant,
                        field_type,
                        storage: None,
                    }
                })
                .collect();
            self.insert(
                name,
                StructuralTypeShape::Record {
                    fields,
                    storage: StructuralRecordStorage::Packed,
                },
            )
        }

        fn finish(mut self) -> TerminalModule {
            self.module.identities = self.identities.build();
            self.module
        }
    }

    fn unsigned(bits: u16) -> ScalarType {
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, bits).unwrap())
    }

    fn no_extent(application: ScalarApplicationId) -> Result<u64, StorageGeometryError> {
        Err(StorageGeometryError::UnresolvedExtent(application))
    }

    #[test]
    fn records_preserve_padding_float_classification_and_distinct_occurrences() {
        let mut types = StorageTypes::new();
        let padded = types.record(
            "Padded",
            [
                ("tag", StructuralFieldType::Scalar(unsigned(8))),
                ("value", StructuralFieldType::Scalar(unsigned(64))),
            ],
        );
        let floats = types.record(
            "Floats",
            [
                (
                    "left",
                    StructuralFieldType::IeeeFloat(IeeeFloatFormat::Binary32),
                ),
                (
                    "right",
                    StructuralFieldType::IeeeFloat(IeeeFloatFormat::Binary32),
                ),
            ],
        );
        let module = types.finish();
        let mut recipes = TerminalBoundaryRecipes::new(&module, "macos_arm64", &no_extent);
        let roots = [padded, floats, padded].map(|subject| recipes.value(subject).unwrap());
        let tag = StructuralFieldId::new(1).unwrap();
        assert_eq!(recipes.record_field(padded, tag).unwrap(), (roots[0], 0));
        assert!(
            recipes
                .record_field(floats, tag)
                .unwrap_err()
                .contains("no exact live field"),
            "a field from another record cannot match by ordinal"
        );
        let mut values =
            BoundaryValueLayout::new(target::TargetProfile::MacosArm64.native_target());
        let (padded, padded_root) = values
            .value_type(recipes.recipes(), roots[0])
            .expect("padded");
        assert_eq!(padded, ValueShape::integer(16, 8));
        let (floats, floats_root) = values
            .value_type(recipes.recipes(), roots[1])
            .expect("floats");
        assert_eq!(floats, ValueShape::homogeneous_float_aggregate(4, 2));
        let (_, repeated_root) = values
            .value_type(recipes.recipes(), roots[2])
            .expect("repeated");
        assert_ne!(padded_root, repeated_root);
        let graph = values.graph();
        assert!(values.matches_value(padded_root, &graph, repeated_root));
        for (root, offsets) in [
            (padded_root, [0, 8]),
            (floats_root, [0, 4]),
            (repeated_root, [0, 8]),
        ] {
            let BoundaryValueClass::Record {
                first_field,
                field_count,
            } = graph.shapes[usize::from(root)].class
            else {
                panic!("record root");
            };
            assert_eq!(field_count, 2);
            let fields = &graph.fields[usize::from(first_field)..usize::from(first_field) + 2];
            assert_eq!([fields[0].byte_offset, fields[1].byte_offset], offsets);
        }
        let field = graph.fields.len() - 1;
        let mut shapes = graph.shapes.to_vec();
        let mut fields = graph.fields.to_vec();
        let carrier = usize::from(fields[field].shape);
        shapes[carrier].class = BoundaryValueClass::Float;
        let wrong_carrier = BoundaryValueGraph {
            shapes: &shapes,
            fields: graph.fields,
        };
        assert!(!values.matches_value(padded_root, &wrong_carrier, repeated_root));
        fields[field].byte_offset = 4;
        let wrong_offset = BoundaryValueGraph {
            shapes: graph.shapes,
            fields: &fields,
        };
        assert!(!values.matches_value(padded_root, &wrong_offset, repeated_root));
    }

    #[test]
    fn arrays_and_unsized_references_retain_their_structural_classes() {
        let mut types = StorageTypes::new();
        let word = types.insert("u16", StructuralTypeShape::PrimitiveScalar(unsigned(16)));
        let words = types.insert(
            "[u16; 3]",
            StructuralTypeShape::FixedArray {
                element: word,
                length: ArrayExtent::Literal(3),
            },
        );
        let view = StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
            access: Some(StructuralAccess::SharedBorrow),
        });
        let bytes = types.insert("ByteSlice", view.clone());
        let text = types.insert("TextView", view);
        let scalar = types.insert("u64", StructuralTypeShape::PrimitiveScalar(unsigned(64)));
        let scalar = types.insert(
            "@u64",
            StructuralTypeShape::Reference {
                referent: scalar,
                access: StructuralAccess::SharedBorrow,
            },
        );
        let values = types.record(
            "Values",
            [
                ("words", StructuralFieldType::Structural(words)),
                ("slice", StructuralFieldType::Structural(bytes)),
                ("text", StructuralFieldType::Structural(text)),
                ("scalar", StructuralFieldType::Structural(scalar)),
            ],
        );
        let module = types.finish();
        let mut recipes = TerminalBoundaryRecipes::new(&module, "uefi_x64", &no_extent);
        let root = recipes.value(values).unwrap();
        let mut values = BoundaryValueLayout::new(target::TargetProfile::UefiX64.native_target());
        let (shape, root) = values.value_type(recipes.recipes(), root).expect("values");
        assert_eq!(shape, ValueShape::integer(48, 8));
        let graph = values.graph();
        let BoundaryValueClass::Record { first_field, .. } = graph.shapes[usize::from(root)].class
        else {
            panic!("record");
        };
        let fields = &graph.fields[usize::from(first_field)..];
        let array = graph.shapes[usize::from(fields[0].shape)];
        let BoundaryValueClass::FixedArray {
            element,
            length,
            element_stride,
        } = array.class
        else {
            panic!("array");
        };
        assert_eq!(length, 3);
        assert_eq!(element_stride, None);
        assert_eq!(array.byte_size, 6);
        assert_eq!(graph.shapes[usize::from(element)].byte_size, 2);
        for (field, expected_size) in fields[1..].iter().zip([16, 16, 8]) {
            let child = graph.shapes[usize::from(field.shape)];
            assert_eq!(child.class, BoundaryValueClass::Reference);
            assert_eq!(child.byte_size, expected_size);
        }
    }

    #[test]
    fn unsupported_by_value_carriers_fail_at_layout_construction() {
        for (name, reason) in [
            ("Recursive", "recursive by-value"),
            ("TooWide", "exceeds 65535 bytes"),
            ("Empty", "zero-sized"),
            ("Opaque", "needs its selected representation"),
        ] {
            let mut types = StorageTypes::new();
            let subject = match name {
                "Recursive" => types.record(
                    name,
                    [(
                        "next",
                        StructuralFieldType::Structural(StructuralTypeId::new(1).unwrap()),
                    )],
                ),
                "TooWide" => {
                    let word =
                        types.insert("u64", StructuralTypeShape::PrimitiveScalar(unsigned(64)));
                    let words = types.insert(
                        "[u64; 8192]",
                        StructuralTypeShape::FixedArray {
                            element: word,
                            length: ArrayExtent::Literal(8192),
                        },
                    );
                    types.record(name, [("words", StructuralFieldType::Structural(words))])
                }
                "Empty" => types.record(name, []),
                "Opaque" => types.insert(name, StructuralTypeShape::Opaque),
                _ => unreachable!("listed unsupported carrier"),
            };
            let module = types.finish();
            let mut recipes = TerminalBoundaryRecipes::new(&module, "uefi_x64", &no_extent);
            let error = recipes
                .value(subject)
                .and_then(|root| {
                    BoundaryValueLayout::new(target::TargetProfile::UefiX64.native_target())
                        .value_type(recipes.recipes(), root)
                })
                .expect_err("unsupported carrier");
            assert!(error.contains(reason), "{name}: {error}");
        }
    }

    #[test]
    fn shape_capacity_is_checked_before_publishing_an_out_of_range_root() {
        let shape = BoundaryValueShape {
            class: BoundaryValueClass::Integer,
            byte_size: 8,
            alignment: 8,
        };
        let mut shapes = vec![shape; BOUNDARY_VALUE_SHAPE_CAPACITY - 1];
        assert_eq!(
            append_boundary_value_shape(&mut shapes, shape).expect("last shape"),
            255
        );
        let error = append_boundary_value_shape(&mut shapes, shape).expect_err("capacity");
        assert!(error.contains("normalized shape capacity of 256"));
        assert_eq!(shapes.len(), BOUNDARY_VALUE_SHAPE_CAPACITY);
    }

    #[test]
    fn opaque_recipes_keep_exact_roster_coordinates_through_nested_occurrences() {
        use super::recipes::{BoundaryFieldRecipe, BoundaryValueRecipe, BoundaryValueRecipes};
        let mut recipes = BoundaryValueRecipes::default();
        let word = recipes
            .values
            .insert(BoundaryValueRecipe::Integer { byte_size: 8 });
        let opaque = recipes.values.insert(BoundaryValueRecipe::Opaque {
            name: "Token".into(),
            carrier_name: "TokenBytes".into(),
            selection_ordinal: 41,
            carrier: word,
        });
        let array = recipes.values.insert(BoundaryValueRecipe::FixedArray {
            element: opaque,
            length: 3,
            element_stride: None,
        });
        let fields = recipes.fields.insert_many([
            BoundaryFieldRecipe {
                value: opaque,
                byte_offset: None,
            },
            BoundaryFieldRecipe {
                value: array,
                byte_offset: None,
            },
        ]);
        let record = recipes.values.insert(BoundaryValueRecipe::Record {
            name: "Envelope".into(),
            fields,
            storage: None,
        });
        let mut values =
            BoundaryValueLayout::new(target::TargetProfile::MacosArm64.native_target());
        let (shape, _) = values
            .value_type(&recipes, record)
            .expect("nested occurrence geometry");
        assert_eq!(shape, ValueShape::integer(32, 8));
        values
            .value_type(&recipes, opaque)
            .expect("another top-level occurrence");
        let (shapes, _, occurrences) = values.into_parts();
        assert_eq!(occurrences.len(), 3);
        for occurrence in &occurrences {
            assert_eq!(occurrence.selection_ordinal, 41);
            assert_eq!(shapes[usize::from(occurrence.shape_root)].byte_size, 8);
        }
        assert!(
            occurrences
                .windows(2)
                .all(|pair| pair[0].shape_root != pair[1].shape_root)
        );
    }

    #[test]
    fn matches_value_with_opaque_occurrences_remaps_shifted_roots_and_rolls_back_on_mismatch() {
        use super::recipes::{BoundaryFieldRecipe, BoundaryValueRecipe, BoundaryValueRecipes};
        let mut recipes = BoundaryValueRecipes::default();
        let word = recipes
            .values
            .insert(BoundaryValueRecipe::Integer { byte_size: 4 });
        let opaque = recipes.values.insert(BoundaryValueRecipe::Opaque {
            name: "InternetAddress".into(),
            carrier_name: "AddressWord".into(),
            selection_ordinal: 7,
            carrier: word,
        });
        let fields = recipes.fields.insert_many([
            BoundaryFieldRecipe {
                value: opaque,
                byte_offset: None,
            },
            BoundaryFieldRecipe {
                value: opaque,
                byte_offset: None,
            },
        ]);
        let pair = recipes.values.insert(BoundaryValueRecipe::Record {
            name: "AddressPair".into(),
            fields,
            storage: None,
        });
        let target = target::TargetProfile::WindowsX64.native_target();
        let mut expected = BoundaryValueLayout::new(target);
        let (_, expected_root) = expected.value_type(&recipes, pair).unwrap();

        // Build a published layout where an extra leading scalar shifts every
        // shape index by 1.
        let mut published = BoundaryValueLayout::new(target);
        published.value_type(&recipes, word).unwrap();
        let (_, published_root) = published.value_type(&recipes, pair).unwrap();
        let (pub_shapes, pub_fields, pub_occurrences) = published.into_parts();
        let actual = BoundaryValueGraph {
            shapes: &pub_shapes,
            fields: &pub_fields,
        };

        let mut matched = Vec::new();
        assert!(expected.matches_value_with_opaque_occurrences(
            expected_root,
            &actual,
            published_root,
            &mut matched
        ));
        assert_eq!(matched, pub_occurrences);
        assert_ne!(matched[0].shape_root, 0);

        // A width mismatch in the second field must fail and roll back any
        // partial opaque matches recorded before the failure.
        let mut wrong_shapes = pub_shapes.clone();
        wrong_shapes[usize::from(pub_occurrences[1].shape_root)].byte_size = 8;
        let wrong = BoundaryValueGraph {
            shapes: &wrong_shapes,
            fields: &pub_fields,
        };
        let mut rolled_back = vec![super::BoundaryOpaqueOccurrence {
            selection_ordinal: 99,
            shape_root: 0,
        }];
        assert!(!expected.matches_value_with_opaque_occurrences(
            expected_root,
            &wrong,
            published_root,
            &mut rolled_back
        ));
        assert_eq!(rolled_back.len(), 1);
        assert_eq!(rolled_back[0].selection_ordinal, 99);
    }

    #[test]
    fn strided_repeated_fields_retain_stride_and_reject_invalid_geometry() {
        use semantic_vocabulary::{AuthoredFieldStorage, AuthoredRecordStorage};

        let mut types = StorageTypes::new();
        let word = types.insert("u32", StructuralTypeShape::PrimitiveScalar(unsigned(32)));
        let float = types.insert(
            "f32",
            StructuralTypeShape::PrimitiveScalar(ScalarType::IeeeFloat(IeeeFloatFormat::Binary32)),
        );
        let words = types.insert(
            "[u32; 2]",
            StructuralTypeShape::FixedArray {
                element: word,
                length: ArrayExtent::Literal(2),
            },
        );
        let floats = types.insert(
            "[f32; 2]",
            StructuralTypeShape::FixedArray {
                element: float,
                length: ArrayExtent::Literal(2),
            },
        );
        let four_floats = types.insert(
            "[f32; 4]",
            StructuralTypeShape::FixedArray {
                element: float,
                length: ArrayExtent::Literal(4),
            },
        );

        let insert_authored = |types: &mut StorageTypes,
                               name: &str,
                               byte_size: u64,
                               byte_alignment: u64,
                               field_type: StructuralFieldType,
                               field_storage: AuthoredFieldStorage| {
            types.field_count += 1;
            let field = StructuralFieldDeclaration {
                declaration_identity: Default::default(),
                inline_carrier: None,
                id: StructuralFieldId::new(types.field_count).expect("fixture field"),
                identity: types.identities.intern(&format!("{name}::items")),
                relevance: BindingRelevance::Relevant,
                field_type,
                storage: Some(field_storage),
            };
            types.insert(
                name,
                StructuralTypeShape::Record {
                    fields: vec![field],
                    storage: StructuralRecordStorage::Authored(AuthoredRecordStorage {
                        byte_size,
                        byte_alignment,
                    }),
                },
            )
        };

        let strided_words = insert_authored(
            &mut types,
            "StridedWords",
            16,
            4,
            StructuralFieldType::Structural(words),
            AuthoredFieldStorage::Repeated {
                byte_offset: 0,
                element_stride: 8,
            },
        );
        let contiguous_words = types.record(
            "ContiguousWords",
            [("items", StructuralFieldType::Structural(words))],
        );
        let strided_floats = insert_authored(
            &mut types,
            "StridedFloats",
            16,
            4,
            StructuralFieldType::Structural(floats),
            AuthoredFieldStorage::Repeated {
                byte_offset: 0,
                element_stride: 8,
            },
        );
        let strided_four_floats = insert_authored(
            &mut types,
            "StridedFourFloats",
            32,
            4,
            StructuralFieldType::Structural(four_floats),
            AuthoredFieldStorage::Repeated {
                byte_offset: 0,
                element_stride: 8,
            },
        );
        // Negative 1: Repeated stride on non-FixedArray field.
        let stride_on_scalar = insert_authored(
            &mut types,
            "StrideOnScalar",
            8,
            4,
            StructuralFieldType::Scalar(unsigned(32)),
            AuthoredFieldStorage::Repeated {
                byte_offset: 0,
                element_stride: 8,
            },
        );
        // Negative 2a: stride < element.byte_size.
        let undersized_stride = insert_authored(
            &mut types,
            "UndersizedStride",
            16,
            4,
            StructuralFieldType::Structural(words),
            AuthoredFieldStorage::Repeated {
                byte_offset: 0,
                element_stride: 2,
            },
        );
        // Negative 2b: stride % element.alignment != 0.
        let unaligned_stride = insert_authored(
            &mut types,
            "UnalignedStride",
            16,
            4,
            StructuralFieldType::Structural(words),
            AuthoredFieldStorage::Repeated {
                byte_offset: 0,
                element_stride: 6,
            },
        );
        // Negative 3a: length * stride overflows u16.
        let overflowing_stride = insert_authored(
            &mut types,
            "OverflowingStride",
            16,
            4,
            StructuralFieldType::Structural(words),
            AuthoredFieldStorage::Repeated {
                byte_offset: 0,
                element_stride: 40000,
            },
        );
        // Negative 3b: length * stride exceeds owner storage.byte_size.
        let exceeds_owner = insert_authored(
            &mut types,
            "ExceedsOwner",
            12,
            4,
            StructuralFieldType::Structural(words),
            AuthoredFieldStorage::Repeated {
                byte_offset: 0,
                element_stride: 8,
            },
        );

        let module = types.finish();
        let target = target::TargetProfile::MacosArm64.native_target();
        let mut recipes = TerminalBoundaryRecipes::new(&module, "macos_arm64", &no_extent);

        // Positive twins: strided `[u32; 2]` and `[f32; 2]` retain stride = Some(8),
        // contiguous `[u32; 2]` stays None (memoization is not corrupted), and
        // strided `[f32; 4]` stays integer (poisons HFA).
        let strided_words_recipe = recipes.value(strided_words).unwrap();
        let contiguous_words_recipe = recipes.value(contiguous_words).unwrap();
        let strided_floats_recipe = recipes.value(strided_floats).unwrap();
        let strided_four_floats_recipe = recipes.value(strided_four_floats).unwrap();

        let mut layout = BoundaryValueLayout::new(target);
        let (sw_shape, sw_root) = layout
            .value_type(recipes.recipes(), strided_words_recipe)
            .unwrap();
        assert_eq!(sw_shape, ValueShape::integer(16, 4));
        let (cw_shape, cw_root) = layout
            .value_type(recipes.recipes(), contiguous_words_recipe)
            .unwrap();
        assert_eq!(cw_shape, ValueShape::integer(8, 4));
        let (sf_shape, sf_root) = layout
            .value_type(recipes.recipes(), strided_floats_recipe)
            .unwrap();
        assert_eq!(sf_shape, ValueShape::integer(16, 4));
        let (s4f_shape, _) = layout
            .value_type(recipes.recipes(), strided_four_floats_recipe)
            .unwrap();
        assert_eq!(s4f_shape, ValueShape::integer(32, 4));

        let graph = layout.graph();
        assert!(!layout.matches_value(sw_root, &graph, cw_root));
        for root in [sw_root, sf_root] {
            let BoundaryValueClass::Record { first_field, .. } =
                graph.shapes[usize::from(root)].class
            else {
                panic!("record");
            };
            let array_shape =
                graph.shapes[usize::from(graph.fields[usize::from(first_field)].shape)];
            assert_eq!(array_shape.byte_size, 16);
            assert_eq!(array_shape.alignment, 4);
            assert!(matches!(
                array_shape.class,
                BoundaryValueClass::FixedArray {
                    length: 2,
                    element_stride: Some(8),
                    ..
                }
            ));
        }

        // Negative twins must all fail closed.
        assert!(
            recipes
                .value(stride_on_scalar)
                .unwrap_err()
                .contains("applies only to fixed-array fields")
        );
        for (subject, expected_fragment) in [
            (undersized_stride, "smaller than element size"),
            (unaligned_stride, "not a multiple of element alignment"),
            (overflowing_stride, "exceeds 65535 bytes"),
            (exceeds_owner, "exceeds authored record storage size"),
        ] {
            let mut local_recipes =
                TerminalBoundaryRecipes::new(&module, "macos_arm64", &no_extent);
            let error = local_recipes
                .value(subject)
                .and_then(|root| {
                    BoundaryValueLayout::new(target).value_type(local_recipes.recipes(), root)
                })
                .expect_err("invalid strided repeated field must fail closed");
            assert!(
                error.contains(expected_fragment),
                "expected `{expected_fragment}` in `{error}`"
            );
        }
    }

    #[test]
    fn laid_out_target_sum_recipes_classify_across_abis_and_reject_invalid_forms() {
        use calling_conventions::{CallingPolicy, SystemVEightbyteClass, ValueClass};
        use semantic_vocabulary::{
            AuthoredBitFragment, AuthoredBitFragments, AuthoredFieldStorage, AuthoredRecordStorage,
            StructuralCaseId,
        };
        use terminal_psi::{
            LayoutApplicationId, StructuralCaseDeclaration, StructuralSumStorage,
            TargetLayoutApplication, TargetLayoutFieldStorage, TargetLayoutRealization,
            TargetLayoutSchemaArgument, TargetTaggedLayout,
        };

        let mut types = StorageTypes::new();
        let make_field = |types: &mut StorageTypes,
                          name: &str,
                          field_type: StructuralFieldType,
                          storage: Option<AuthoredFieldStorage>| {
            types.field_count += 1;
            StructuralFieldDeclaration {
                declaration_identity: Default::default(),
                inline_carrier: None,
                id: StructuralFieldId::new(types.field_count).expect("field id"),
                identity: types.identities.intern(name),
                relevance: BindingRelevance::Relevant,
                field_type,
                storage,
            }
        };

        let make_case = |types: &mut StorageTypes,
                         id: u64,
                         name: &str,
                         fields: Vec<StructuralFieldDeclaration>| {
            StructuralCaseDeclaration {
                declaration_identity: Default::default(),
                id: StructuralCaseId::new(id).unwrap(),
                identity: types.identities.intern(name),
                fields,
            }
        };

        // 1. 8B TargetSum: u8 tag at 0, f32 payload at 4 (eightbyte 0 -> INTEGER on SysV, never HFA).
        let f32_field = make_field(
            &mut types,
            "Sum8::val",
            StructuralFieldType::IeeeFloat(IeeeFloatFormat::Binary32),
            Some(AuthoredFieldStorage::Direct { byte_offset: 4 }),
        );
        let sum8_geom = layout_plans::ConventionalSumGeometry {
            tag_byte_offset: 0,
            tag: layout_plans::StorageGeometry {
                byte_size: 1,
                byte_alignment: 1,
            },
            storage: layout_plans::StorageGeometry {
                byte_size: 8,
                byte_alignment: 4,
            },
            common_field_offsets: Vec::new(),
            payload_byte_offset: 4,
            case_field_offsets: vec![Vec::new(), vec![4]],
            discriminant: layout_plans::SumDiscriminantEncoding::Tagged,
            case_tag_values: Some(vec![0, 1]),
        };
        let sum8_cases = vec![
            make_case(&mut types, 1, "Sum8::Empty", Vec::new()),
            make_case(&mut types, 2, "Sum8::Float", vec![f32_field]),
        ];
        let sum8 = types.insert(
            "Sum8",
            StructuralTypeShape::TargetSum {
                fields: Vec::new(),
                cases: sum8_cases,
                storage: StructuralSumStorage::Resolved(std::sync::Arc::new(sum8_geom)),
            },
        );

        // 2. 16B TargetSum (Target realization): u8 tag at 0, f64 payload at 8 -> [INTEGER, SSE] on SysV!
        let f64_field = make_field(
            &mut types,
            "Sum16Float::val",
            StructuralFieldType::IeeeFloat(IeeeFloatFormat::Binary64),
            None,
        );
        let f64_field_id = f64_field.id;
        let sum16_float_cases = vec![
            make_case(&mut types, 1, "Sum16Float::None", Vec::new()),
            make_case(&mut types, 2, "Sum16Float::Some", vec![f64_field]),
        ];
        let sum16_float = types.insert(
            "Sum16Float",
            StructuralTypeShape::TargetSum {
                fields: Vec::new(),
                cases: sum16_float_cases,
                storage: StructuralSumStorage::Target(LayoutApplicationId(1)),
            },
        );

        // 3. 16B TargetSum with overlaid f64 and u64 at offset 8 -> INTEGER dominates SSE on SysV.
        let mixed_f64 = make_field(
            &mut types,
            "Sum16Mixed::f",
            StructuralFieldType::IeeeFloat(IeeeFloatFormat::Binary64),
            Some(AuthoredFieldStorage::Direct { byte_offset: 8 }),
        );
        let mixed_u64 = make_field(
            &mut types,
            "Sum16Mixed::u",
            StructuralFieldType::Scalar(unsigned(64)),
            Some(AuthoredFieldStorage::Direct { byte_offset: 8 }),
        );
        let sum16_mixed_geom = layout_plans::ConventionalSumGeometry {
            tag_byte_offset: 0,
            tag: layout_plans::StorageGeometry {
                byte_size: 1,
                byte_alignment: 1,
            },
            storage: layout_plans::StorageGeometry {
                byte_size: 16,
                byte_alignment: 8,
            },
            common_field_offsets: Vec::new(),
            payload_byte_offset: 8,
            case_field_offsets: vec![vec![8], vec![8]],
            discriminant: layout_plans::SumDiscriminantEncoding::Tagged,
            case_tag_values: Some(vec![0, 1]),
        };
        let sum16_mixed_cases = vec![
            make_case(&mut types, 1, "Sum16Mixed::F", vec![mixed_f64]),
            make_case(&mut types, 2, "Sum16Mixed::U", vec![mixed_u64]),
        ];
        let sum16_mixed = types.insert(
            "Sum16Mixed",
            StructuralTypeShape::TargetSum {
                fields: Vec::new(),
                cases: sum16_mixed_cases,
                storage: StructuralSumStorage::Resolved(std::sync::Arc::new(sum16_mixed_geom)),
            },
        );

        // Negative 1: bare Sum with payload still rejects.
        let bare_payload = make_field(
            &mut types,
            "BareSum::x",
            StructuralFieldType::Scalar(unsigned(32)),
            None,
        );
        let bare_sum_cases = vec![
            make_case(&mut types, 1, "BareSum::A", Vec::new()),
            make_case(&mut types, 2, "BareSum::B", vec![bare_payload]),
        ];
        let bare_sum = types.insert(
            "BareSum",
            StructuralTypeShape::Sum {
                cases: bare_sum_cases,
            },
        );

        // Negative 2: TargetSum missing target realization rejects.
        let missing_sum = types.insert(
            "MissingSum",
            StructuralTypeShape::TargetSum {
                fields: Vec::new(),
                cases: Vec::new(),
                storage: StructuralSumStorage::Target(LayoutApplicationId(99)),
            },
        );

        // Negative 3: TargetSum with Fragmented payload field rejects.
        let frag_field = make_field(
            &mut types,
            "FragSum::x",
            StructuralFieldType::Scalar(unsigned(16)),
            Some(AuthoredFieldStorage::Fragmented(AuthoredBitFragments::new(
                [AuthoredBitFragment {
                    container_byte_offset: 2,
                    container_width_bits: 8,
                    destination_lsb: 0,
                    source_lsb: 0,
                    width: 8,
                }],
            ))),
        );
        let frag_geom = layout_plans::ConventionalSumGeometry {
            tag_byte_offset: 0,
            tag: layout_plans::StorageGeometry {
                byte_size: 1,
                byte_alignment: 1,
            },
            storage: layout_plans::StorageGeometry {
                byte_size: 8,
                byte_alignment: 4,
            },
            common_field_offsets: Vec::new(),
            payload_byte_offset: 2,
            case_field_offsets: vec![vec![2]],
            discriminant: layout_plans::SumDiscriminantEncoding::Tagged,
            case_tag_values: Some(vec![0]),
        };
        let frag_cases = vec![make_case(&mut types, 1, "FragSum::A", vec![frag_field])];
        let frag_sum = types.insert(
            "FragSum",
            StructuralTypeShape::TargetSum {
                fields: Vec::new(),
                cases: frag_cases,
                storage: StructuralSumStorage::Resolved(std::sync::Arc::new(frag_geom)),
            },
        );

        // Negative 4: recursive by-value TargetSum rejects.
        let recursive_id =
            StructuralTypeId::new(types.module.types.structural_types.len() as u64 + 1).unwrap();
        let rec_field = make_field(
            &mut types,
            "RecSum::self_ref",
            StructuralFieldType::Structural(recursive_id),
            Some(AuthoredFieldStorage::Direct { byte_offset: 8 }),
        );
        let rec_geom = layout_plans::ConventionalSumGeometry {
            tag_byte_offset: 0,
            tag: layout_plans::StorageGeometry {
                byte_size: 1,
                byte_alignment: 1,
            },
            storage: layout_plans::StorageGeometry {
                byte_size: 16,
                byte_alignment: 8,
            },
            common_field_offsets: Vec::new(),
            payload_byte_offset: 8,
            case_field_offsets: vec![vec![8]],
            discriminant: layout_plans::SumDiscriminantEncoding::Tagged,
            case_tag_values: Some(vec![0]),
        };
        let rec_cases = vec![make_case(&mut types, 1, "RecSum::A", vec![rec_field])];
        let rec_sum = types.insert(
            "RecSum",
            StructuralTypeShape::TargetSum {
                fields: Vec::new(),
                cases: rec_cases,
                storage: StructuralSumStorage::Resolved(std::sync::Arc::new(rec_geom)),
            },
        );

        let mut module = types.finish();
        module
            .layouts
            .target_layout_applications
            .push(TargetLayoutApplication {
                id: LayoutApplicationId(1),
                record: sum16_float,
                schema: sum16_float,
                policy_identity: Default::default(),
                plan_identity: Default::default(),
                target_inputs: Vec::new(),
                realizations: vec![TargetLayoutRealization {
                    schema_argument: TargetLayoutSchemaArgument {
                        abi_version: 1,
                        fields: Vec::new(),
                        retired_field_identities: Vec::new(),
                    },
                    target: "linux_x86_64".into(),
                    pointer_size: 8,
                    pointer_alignment: 8,
                    case_tag_size: 1,
                    case_tag_alignment: 1,
                    little_endian: true,
                    storage: AuthoredRecordStorage {
                        byte_size: 16,
                        byte_alignment: 8,
                    },
                    fields: vec![TargetLayoutFieldStorage {
                        field: f64_field_id,
                        storage: AuthoredFieldStorage::Direct { byte_offset: 8 },
                    }],
                    tagged: Some(TargetTaggedLayout {
                        tag_byte_offset: 0,
                        tag_byte_size: 1,
                        cases: Vec::new(),
                    }),
                    overlay_members: Vec::new(),
                }],
            });

        let mut recipes = TerminalBoundaryRecipes::new(&module, "linux_x86_64", &no_extent);
        let r_sum8 = recipes.value(sum8).unwrap();
        let r_sum16_float = recipes.value(sum16_float).unwrap();
        let r_sum16_mixed = recipes.value(sum16_mixed).unwrap();

        let mut layout = BoundaryValueLayout::new(target::TargetProfile::LinuxX64.native_target());
        let (_, root_sum8) = layout.value_type(recipes.recipes(), r_sum8).unwrap();
        let (_, root_sum16_float) = layout.value_type(recipes.recipes(), r_sum16_float).unwrap();
        let (_, root_sum16_mixed) = layout.value_type(recipes.recipes(), r_sum16_mixed).unwrap();
        let graph = layout.graph();

        // Sum8: tag(0,1) + f32(4,4) -> INTEGER on SysV/Win64/AAPCS64, IntegerAggregate on DarwinAapcs64.
        assert_eq!(
            graph
                .classify(root_sum8, CallingPolicy::SystemVAMD64)
                .unwrap(),
            ValueShape::integer(8, 4)
        );
        assert_eq!(
            graph.classify(root_sum8, CallingPolicy::Aapcs64).unwrap(),
            ValueShape::integer(8, 4)
        );
        assert_eq!(
            graph
                .classify(root_sum8, CallingPolicy::DarwinAapcs64)
                .unwrap(),
            ValueShape::integer_aggregate(8, 4)
        );
        assert_eq!(
            graph
                .classify(root_sum8, CallingPolicy::MicrosoftX64)
                .unwrap(),
            ValueShape::integer(8, 4)
        );

        // Sum16Float: tag(0,1) + f64(8,8) -> [INTEGER, SSE] on SysV, never HFA on AAPCS64!
        assert_eq!(
            graph
                .classify(root_sum16_float, CallingPolicy::SystemVAMD64)
                .unwrap(),
            ValueShape {
                class: ValueClass::SystemVAggregate {
                    first: SystemVEightbyteClass::Integer,
                    second: SystemVEightbyteClass::Sse,
                },
                byte_size: 16,
                alignment: 8,
            }
        );
        assert_eq!(
            graph
                .classify(root_sum16_float, CallingPolicy::Aapcs64)
                .unwrap(),
            ValueShape::integer(16, 8)
        );
        assert_eq!(
            graph
                .classify(root_sum16_float, CallingPolicy::MicrosoftX64)
                .unwrap(),
            ValueShape::integer(16, 8)
        );

        // Sum16Mixed: tag(0,1) + f64(8,8) + u64(8,8) -> INTEGER on SysV.
        assert_eq!(
            graph
                .classify(root_sum16_mixed, CallingPolicy::SystemVAMD64)
                .unwrap(),
            ValueShape::integer(16, 8)
        );

        // Negative twins fail closed.
        for (subject, expected_fragment) in [
            (bare_sum, "case data is not yet classifiable"),
            (missing_sum, "no exact target layout application"),
            (frag_sum, "fragmented"),
            (rec_sum, "recursive by-value"),
        ] {
            let mut local = TerminalBoundaryRecipes::new(&module, "linux_x86_64", &no_extent);
            let error = local.value(subject).unwrap_err();
            assert!(
                error.contains(expected_fragment),
                "expected `{expected_fragment}` in `{error}`"
            );
        }
    }
}
