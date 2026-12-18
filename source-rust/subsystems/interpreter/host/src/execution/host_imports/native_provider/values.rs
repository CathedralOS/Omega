// We admit, encode, and decode scalar-leaf and reference-slot record codecs
// shared by native value transport and borrowed views.

use super::super::borrowed_storage::geometry::expand_coordinates;
use super::super::scalar_codec::{decode, encode, scalar_extent};
use super::original_homes::{exact_layout, rejection};
use runtime_abi::NativeBorrowedStorageLayout;
use semantic_vocabulary::{CanonicalStructuralPathSegment as Path, ScalarType, StructuralTypeId};
use std::cell::OnceCell;
use terminal_interpreter::{
    TerminalAggregateValue, TerminalBoundaryStorageValue, TerminalEffectRejection, TerminalProgram,
    TerminalStorageContents,
};
use terminal_psi::{StructuralTypeDeclaration, StructuralTypeShape};

pub(super) struct ScalarField {
    pub path: Vec<Path>,
    pub offset: usize,
    pub logical: ScalarType,
    pub stored: ScalarType,
}

pub(super) struct ReferenceField {
    pub path: Vec<Path>,
    pub offset: usize,
    pub referent: StructuralTypeId,
    pub access: terminal_psi::StructuralAccess,
}

pub(super) struct StorageCodec {
    pub structural_type: StructuralTypeId,
    pub extent: usize, // Non-zero total byte size from the retained target layout.
    pub alignment: usize, // Power-of-two target alignment in bytes.
    pub fields: Vec<ScalarField>,
    pub references: Vec<ReferenceField>,
}

/// A native import can receive references into caller-owned storage. Build the
/// codec for an actual reference when it is first used, using the same resolved
/// declarations and target layouts that were in effect when the import was bound.
pub(super) struct ReferenceCodecs {
    pub layouts: Vec<NativeBorrowedStorageLayout>,
    types: Vec<ReferenceStorageType>, // Sorted by StructuralTypeId; codecs are initialized lazily on first use.
}

struct ReferenceStorageType {
    declaration: StructuralTypeDeclaration,
    codec: OnceCell<Option<StorageCodec>>,
}

impl ReferenceCodecs {
    pub fn new<'types>(
        declarations: impl Iterator<Item = &'types StructuralTypeDeclaration>,
        layouts: &[NativeBorrowedStorageLayout],
    ) -> Self {
        let mut types: Vec<_> = declarations
            .cloned()
            .map(|declaration| ReferenceStorageType {
                declaration,
                codec: OnceCell::new(),
            })
            .collect();
        if !types.is_sorted_by_key(|row| row.declaration.id) {
            types.sort_unstable_by_key(|row| row.declaration.id);
        }
        Self {
            types,
            layouts: layouts.to_vec(),
        }
    }

    fn storage_type(&self, id: StructuralTypeId) -> Option<&ReferenceStorageType> {
        let position = lookup_sorted_by(&self.types, |row| row.declaration.id.cmp(&id))?;
        self.types.get(position)
    }

    pub fn get(&self, id: &StructuralTypeId) -> Option<&StorageCodec> {
        self.storage_type(*id)?
            .codec
            .get_or_init(|| {
                StorageCodec::from_declarations(
                    |ty| self.storage_type(ty).map(|row| &row.declaration),
                    &self.layouts,
                    *id,
                )
                .ok()
            })
            .as_ref()
    }
}

fn lookup_sorted_by<T>(
    entries: &[T],
    mut compare: impl FnMut(&T) -> std::cmp::Ordering,
) -> Option<usize> {
    let first = entries.first()?;
    match compare(first) {
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = entries.len() - 1;
    if last_index == 0 {
        return None;
    }
    match compare(&entries[last_index]) {
        std::cmp::Ordering::Equal => return Some(last_index),
        std::cmp::Ordering::Less => return None,
        std::cmp::Ordering::Greater => {}
    }
    if last_index <= 1 {
        return None;
    }
    entries[1..last_index]
        .binary_search_by(compare)
        .ok()
        .map(|offset| offset + 1)
}

impl StorageCodec {
    pub fn admit(
        program: &TerminalProgram,
        layouts: &[NativeBorrowedStorageLayout],
        structural_type: StructuralTypeId,
    ) -> Result<Self, TerminalEffectRejection> {
        Self::from_declarations(|id| program.structural_type(id), layouts, structural_type)
    }

    fn from_declarations<'types>(
        declaration_for: impl Fn(StructuralTypeId) -> Option<&'types StructuralTypeDeclaration>,
        layouts: &[NativeBorrowedStorageLayout],
        structural_type: StructuralTypeId,
    ) -> Result<Self, TerminalEffectRejection> {
        let layout = exact_layout(layouts, structural_type)?;
        if layout.discriminators().next().is_some() {
            return Err(rejection(
                "native import needs a resident tag or opaque-region codec",
            ));
        }
        let declaration = declaration_for(structural_type)
            .ok_or_else(|| rejection("native codec has no semantic structural declaration"))?;
        if declaration.quotient_carrier.is_some() {
            return Err(rejection("native import needs its exact quotient codec"));
        }
        if let StructuralTypeShape::PrimitiveScalar(logical) = declaration.shape {
            let [recipe] = layout.fields() else {
                return Err(rejection("native primitive lost its one scalar recipe"));
            };
            if layout.field_path(recipe).len() != 0
                || !layout.field_repetitions(recipe).is_empty()
                || recipe.byte_offset != 0
                || recipe.logical_scalar != logical
                || scalar_extent(recipe.stored_scalar)? != layout.byte_size as usize
            {
                return Err(rejection(
                    "native primitive recipe changes its scalar owner",
                ));
            }
        }
        if !matches!(
            &declaration.shape,
            StructuralTypeShape::Record { .. }
                | StructuralTypeShape::FixedArray { .. }
                | StructuralTypeShape::PrimitiveScalar(_)
                | StructuralTypeShape::Reference { .. }
        ) {
            return Err(rejection(
                "native import needs a supported complete scalar record codec",
            ));
        }
        let mut placements = Vec::new();
        for recipe in layout.fields() {
            expand_coordinates(
                layout.field_path(recipe).collect(),
                recipe.byte_offset as usize,
                layout.field_repetitions(recipe),
                &mut |path, offset| {
                    placements.push(ScalarField {
                        path,
                        offset,
                        logical: recipe.logical_scalar,
                        stored: recipe.stored_scalar,
                    });
                    Ok(())
                },
            )?;
        }
        let semantic = super::record_fields::fields(declaration_for, structural_type)?;
        let layout_byte_size = layout.byte_size as usize;
        if layout_byte_size == 0 || !layout.alignment.is_power_of_two() {
            return Err(rejection(
                "native record does not cover its complete scalar layout",
            ));
        }
        if placements.len() > 1 && !placements.is_sorted_by(|left, right| left.path <= right.path) {
            placements.sort_unstable_by(|left, right| left.path.cmp(&right.path));
        }
        if placements
            .windows(2)
            .any(|pair| pair[0].path == pair[1].path)
        {
            return Err(rejection(
                "native record field recipe changes its semantic carrier",
            ));
        }
        let mut occupied_intervals =
            Vec::with_capacity(semantic.scalars.len() + semantic.references.len());
        let mut fields = Vec::with_capacity(semantic.scalars.len());
        for field in semantic.scalars {
            let path = field.path;
            let logical = field.logical;
            let placement_index = lookup_sorted_by(&placements, |recipe| recipe.path.cmp(&path))
                .ok_or_else(|| rejection("native record lost a semantic field's layout"))?;
            let recipe = &placements[placement_index];
            if recipe.logical != logical {
                return Err(rejection(
                    "native record field recipe changes its semantic carrier",
                ));
            }
            let offset = recipe.offset;
            let extent = scalar_extent(recipe.stored)?;
            let Some(end) = offset.checked_add(extent) else {
                return Err(rejection(
                    "native record field geometry overlaps or exceeds storage",
                ));
            };
            if end > layout_byte_size {
                return Err(rejection(
                    "native record field geometry overlaps or exceeds storage",
                ));
            }
            occupied_intervals.push((offset, end));
            fields.push(ScalarField {
                path,
                offset,
                logical,
                stored: recipe.stored,
            });
        }
        let mut opaque = Vec::new();
        for recipe in layout.opaque_regions() {
            expand_coordinates(
                layout.opaque_region_path(recipe).collect(),
                recipe.byte_offset as usize,
                layout.opaque_region_repetitions(recipe),
                &mut |path, offset| {
                    opaque.push((path, offset, recipe.byte_size));
                    Ok(())
                },
            )?;
        }
        if opaque.len() > 1 && !opaque.is_sorted_by(|left, right| left.0 <= right.0) {
            opaque.sort_unstable_by(|left, right| left.0.cmp(&right.0));
        }
        if opaque.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err(rejection(
                "native reference slot is not one distinct produced pointer word",
            ));
        }
        let mut references = Vec::with_capacity(semantic.references.len());
        for field in semantic.references {
            let opaque_index = lookup_sorted_by(&opaque, |(path, _, _)| path.cmp(&field.path))
                .ok_or_else(|| rejection("native reference lost its produced slot recipe"))?;
            let (_, offset, size) = &opaque[opaque_index];
            let Some(end) = offset.checked_add(8) else {
                return Err(rejection(
                    "native reference slot is not one distinct produced pointer word",
                ));
            };
            if *size != 8 || offset % 8 != 0 || end > layout_byte_size {
                return Err(rejection(
                    "native reference slot is not one distinct produced pointer word",
                ));
            }
            occupied_intervals.push((*offset, end));
            references.push(ReferenceField {
                path: field.path,
                offset: *offset,
                referent: field.referent,
                access: field.access,
            });
        }
        if occupied_intervals.len() > 1
            && !occupied_intervals.is_sorted_by_key(|(start, end)| (*start, *end))
        {
            occupied_intervals.sort_unstable_by_key(|(start, end)| (*start, *end));
        }
        if occupied_intervals
            .windows(2)
            .any(|pair| pair[0].1 > pair[1].0)
        {
            return Err(rejection(
                "native record field geometry overlaps or exceeds storage",
            ));
        }
        if references.len() != opaque.len() {
            return Err(rejection(
                "native import needs its exact non-reference opaque codec",
            ));
        }
        if fields.len() != placements.len() {
            return Err(rejection(
                "native record does not cover its complete scalar layout",
            ));
        }
        Ok(Self {
            structural_type,
            extent: layout_byte_size,
            alignment: usize::from(layout.alignment),
            fields,
            references,
        })
    }

    pub fn encode(
        &self,
        values: &[TerminalBoundaryStorageValue],
    ) -> Result<Vec<u8>, TerminalEffectRejection> {
        if !self.references.is_empty() {
            return Err(rejection(
                "native owned reference transport needs its exact value codec",
            ));
        }
        if values.len() != self.fields.len() {
            return Err(rejection(
                "native record payload has an incomplete field roster",
            ));
        }
        let mut bytes = vec![0; self.extent];
        let values_strictly_sorted = values.windows(2).all(|pair| pair[0].path < pair[1].path);
        let fields_strictly_sorted = values_strictly_sorted
            && self
                .fields
                .windows(2)
                .all(|pair| pair[0].path < pair[1].path);
        let sorted_indices = if values_strictly_sorted {
            None
        } else {
            let mut order: Vec<usize> = (0..values.len()).collect();
            order.sort_unstable_by(|left, right| values[*left].path.cmp(&values[*right].path));
            if order
                .windows(2)
                .any(|pair| values[pair[0]].path == values[pair[1]].path)
            {
                return Err(rejection(
                    "native record field changes its exact scalar codec",
                ));
            }
            Some(order)
        };
        for (field_index, field) in self.fields.iter().enumerate() {
            let value = if fields_strictly_sorted {
                let candidate = &values[field_index];
                if candidate.path != field.path {
                    return Err(rejection("native record field is absent"));
                }
                candidate
            } else {
                match &sorted_indices {
                    None => {
                        let position =
                            lookup_sorted_by(values, |candidate| candidate.path.cmp(&field.path))
                                .ok_or_else(|| rejection("native record field is absent"))?;
                        &values[position]
                    }
                    Some(order) => {
                        let position = lookup_sorted_by(order, |candidate_index| {
                            values[*candidate_index].path.cmp(&field.path)
                        })
                        .ok_or_else(|| rejection("native record field is absent"))?;
                        &values[order[position]]
                    }
                }
            };
            let TerminalStorageContents::Scalar {
                value,
                stored_scalar,
            } = &value.contents
            else {
                return Err(rejection("native record field is not scalar"));
            };
            if *stored_scalar != field.stored || value.scalar_type() != field.logical {
                return Err(rejection(
                    "native record field changes its exact scalar codec",
                ));
            }
            let encoded = encode(value.clone(), field.stored)?;
            let size = scalar_extent(field.stored)?;
            bytes[field.offset..field.offset + size].copy_from_slice(&encoded[..size]);
        }
        Ok(bytes)
    }

    pub fn decode_fields(
        &self,
        bytes: &[u8],
    ) -> Result<Vec<TerminalBoundaryStorageValue>, TerminalEffectRejection> {
        if bytes.len() != self.extent {
            return Err(rejection(
                "native result changed its declared record extent",
            ));
        }
        self.fields
            .iter()
            .map(|field| {
                let size = scalar_extent(field.stored)?;
                Ok(TerminalBoundaryStorageValue {
                    path: field.path.clone(),
                    contents: TerminalStorageContents::Scalar {
                        value: decode(
                            &bytes[field.offset..field.offset + size],
                            field.stored,
                            field.logical,
                        )?,
                        stored_scalar: field.stored,
                    },
                })
            })
            .collect()
    }

    pub fn aggregate(
        &self,
        bytes: &[u8],
    ) -> Result<TerminalAggregateValue, TerminalEffectRejection> {
        if !self.references.is_empty() {
            return Err(rejection(
                "native owned reference result needs its exact value codec",
            ));
        }
        Ok(TerminalAggregateValue {
            structural_type: self.structural_type,
            result_case: None,
            fields: self.decode_fields(bytes)?,
        })
    }
}
