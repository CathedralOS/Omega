// Native record layout measurement and padding analysis (`layout.padding`).
// `Layouts::new` queries `calling_conventions::terminal_layout::NativeGeometry`
// once per module so both `layout.padding` and `access.sparse_fields` share the
// exact same field footprints, offsets, and record sizes. Measured records are
// stored in a flat `records` table indexed by `owner.get() - first` (relying on
// dense `StructuralTypeId`s), with all field placements packed into a single
// contiguous `fields` vector sliced by `Range<usize>`. Only
// `StructuralRecordStorage::Packed` records without per-field storage overrides
// are measured; non-packed or unresolved shapes remain `None`. `findings` then
// filters out declarations whose layout is fixed by external or ABI contracts
// (`constraints::declarations`) and checks each remaining packed record against
// the theoretical lower bound `align_up(storage, alignment)` before asking
// `ordering::candidate` for a concrete field permutation.

// Scope boundary: record analysis requires a hosted native target (`Linux`,
// `Macos`, or `Windows`); Wasm and non-hosted targets return an error from
// `Layouts::new`. We never guess layouts for non-packed, overridden, or
// externally constrained records.

// Provenance: ordering optimality tests (including the `u24` gap
// counterexample) and standalone-Psi padding tests live in `layout/tests.rs`.

use std::ops::Range;

use calling_conventions::terminal_layout::{
    NativeGeometry, StorageLayoutInputs, checked_align_up_u32,
};
use semantic_vocabulary::{StructuralFieldId, StructuralTypeId};
use target::{TargetPlatformFamily, TargetProfile};
use terminal_psi::{
    Psi, StructuralFieldType, StructuralRecordStorage, StructuralTypeDeclaration,
    StructuralTypeShape,
};

use super::{
    Confidence, Config, Evidence, Field, Finding, Origins, Padding, field_name, record_name,
};

mod constraints;
mod ordering;

pub(super) struct Layouts<'module> {
    first: u64, // Lowest StructuralTypeId in `module`; offsets `records`.
    records: Vec<Option<Record<'module>>>, // Dense by `id - first`; `None` for non-packed/unmeasured types.
    fields: Vec<Placement>,                // Contiguous field table indexed by `Record::fields`.
}

struct Record<'module> {
    declaration: &'module StructuralTypeDeclaration,
    size: u32,
    alignment: u32,
    fields: Range<usize>, // Slice into `Layouts::fields` covering live fields in declaration order.
}

struct Placement {
    id: StructuralFieldId,
    ordinal: usize, // Index in the declaration's full field list (for display-name lookup).
    offset: u32,
    size: u32,
    alignment: u32,
}

impl<'module> Layouts<'module> {
    pub(super) fn new(module: &'module Psi, target: TargetProfile) -> Result<Self, String> {
        if !matches!(
            target.platform_family(),
            TargetPlatformFamily::Linux
                | TargetPlatformFamily::Macos
                | TargetPlatformFamily::Ios
                | TargetPlatformFamily::Windows
        ) {
            return Err(format!(
                "record analysis requires a hosted native target, got {}",
                target.target_name()
            ));
        }
        let declarations = &module.types.structural_types;
        let witnesses = module.execution.packages.abstract_witnesses();
        let geometry = NativeGeometry::with_storage_inputs(
            declarations,
            StorageLayoutInputs {
                package_witnesses: &witnesses,
                ..Default::default()
            },
        )
        .map_err(|_| "native geometry requires dense structural type identities")?;

        let mut fields = Vec::new();
        let mut records = Vec::with_capacity(declarations.len());
        for declaration in declarations {
            let start = fields.len();
            let record = measure(&geometry, declaration, &mut fields);
            if record.is_none() {
                fields.truncate(start);
            }
            records.push(record);
        }
        Ok(Self {
            first: declarations.first().map_or(0, |record| record.id.get()),
            records,
            fields,
        })
    }

    fn record(&self, owner: StructuralTypeId) -> Option<&Record<'module>> {
        let row = self
            .records
            .get(usize::try_from(owner.get().checked_sub(self.first)?).ok()?)?
            .as_ref()?;
        (row.declaration.id == owner).then_some(row)
    }

    pub(super) fn size(&self, owner: StructuralTypeId) -> Option<u32> {
        Some(self.record(owner)?.size)
    }

    pub(super) fn field_size(
        &self,
        owner: StructuralTypeId,
        field: StructuralFieldId,
    ) -> Option<u32> {
        let range = self.record(owner)?.fields.clone();
        Some(
            self.fields[range]
                .iter()
                .find(|entry| entry.id == field)?
                .size,
        )
    }
}

fn measure<'module>(
    geometry: &NativeGeometry<'_>,
    declaration: &'module StructuralTypeDeclaration,
    placements: &mut Vec<Placement>,
) -> Option<Record<'module>> {
    let StructuralTypeShape::Record {
        fields,
        storage: StructuralRecordStorage::Packed,
    } = &declaration.shape
    else {
        return None;
    };
    let shape = geometry.shape(declaration.id).ok()?;
    let start = placements.len();
    let mut end = 0;
    for (ordinal, field) in fields.iter().enumerate() {
        if field.relevance.is_erased()
            || matches!(field.field_type, StructuralFieldType::Erased { .. })
        {
            continue;
        }
        if field.storage.is_some() {
            return None;
        }
        let placement = geometry.field_placement(field, declaration.id, end).ok()?;
        end = placement
            .byte_offset
            .checked_add(placement.shape.byte_size)?;
        placements.push(Placement {
            id: field.id,
            ordinal,
            offset: placement.byte_offset,
            size: placement.shape.byte_size,
            alignment: u32::from(placement.shape.alignment),
        });
    }
    Some(Record {
        declaration,
        size: shape.byte_size,
        alignment: u32::from(shape.alignment),
        fields: start..placements.len(),
    })
}

pub(super) fn findings(
    module: &Psi,
    layouts: &Layouts<'_>,
    origins: &dyn Origins,
    config: &Config,
    output: &mut Vec<Finding>,
    peak: &mut usize,
) {
    let constrained = constraints::declarations(module, peak);
    let mut order_peak = 0;
    for record in layouts.records.iter().flatten() {
        let declaration = record.declaration;
        if declaration.declaration_identity.is_absent()
            || constrained
                .get(declaration.declaration_identity.0 as usize)
                .copied()
                .unwrap_or(true)
        {
            continue;
        }
        let fields = &layouts.fields[record.fields.clone()];
        let Some(evidence) = padding(record, fields, config, &mut order_peak, |ordinal| {
            field_name(module, declaration, ordinal, origins)
        }) else {
            continue;
        };
        output.push(Finding {
            subject_id: declaration.id.get(),
            subject: record_name(module, declaration, origins),
            location: origins.record_location(declaration.id),
            observation: Confidence::Established,
            advice: Confidence::Opportunity,
            evidence: Evidence::Padding(evidence),
        });
    }
    *peak = (*peak).max(super::timings::bytes(&constrained) + order_peak);
}

fn padding(
    record: &Record<'_>,
    fields: &[Placement],
    config: &Config,
    order_peak: &mut usize,
    name: impl Fn(usize) -> String,
) -> Option<Padding> {
    let size = record.size;
    let alignment = record.alignment;
    let storage = fields
        .iter()
        .try_fold(0_u32, |total, field| total.checked_add(field.size))?;
    let meets_threshold = |candidate: u32| {
        let savings = size.saturating_sub(candidate);
        savings > 0
            && savings >= config.min_padding
            // Cross-multiply in u64 to avoid integer-division truncation.
            && 100 * u64::from(savings) >= u64::from(config.min_padding_percent) * u64::from(size)
    };
    // Short-circuit before running `ordering::candidate`: no field permutation
    // can beat `align_up(sum(field.size), record.alignment)`.
    let lower_bound = checked_align_up_u32(storage, alignment)?;
    if !meets_threshold(lower_bound) {
        return None;
    }
    let (alternative, order) = ordering::candidate(fields, alignment, lower_bound, order_peak)?;
    if !meets_threshold(alternative) {
        return None;
    }
    let last = fields.last()?;
    let end = last.offset.checked_add(last.size)?;
    let trailing = size.checked_sub(end)?;
    let interior = size.checked_sub(storage)?.checked_sub(trailing)?;
    Some(Padding {
        size,
        alignment,
        storage,
        interior,
        trailing,
        alternative,
        fields: fields
            .iter()
            .map(|field| Field {
                name: name(field.ordinal),
                offset: field.offset,
                size: field.size,
                alignment: field.alignment,
            })
            .collect(),
        order,
    })
}

#[cfg(test)]
mod tests;
