//! Join the fields of one evaluated policy with their represented and semantic
//! coordinates. Payload members are looked up inside their declaring case.
use super::{Coordinates, ScopeCoordinates, malformed};
use crate::source_state::{PlanLaidLayout, PlanLaidTargetLayout};
use semantic_vocabulary::{
    AuthoredFieldStorage, AuthoredRecordStorage, MachineId, StructuralFieldId,
};
use symbols::SymbolHandle;
use terminal_check_tables::Checked;
use terminal_psi::{
    TargetLayoutFieldLayoutSource, TargetLayoutFieldStorage, TargetLayoutInput,
    TargetLayoutRealization, TargetLayoutSchemaArgument, TargetLayoutSchemaField,
    TargetLayoutSchemaFieldKind,
};

pub(super) fn field_coordinates(
    symbols: &[SymbolHandle],
    fields: &[crate::body::RecordField],
    machine: MachineId,
) -> Checked<Vec<(SymbolHandle, StructuralFieldId)>> {
    if symbols.len() != fields.len() {
        return Err(malformed(machine, "layout source and field rosters differ"));
    }
    if symbols.is_empty() {
        return Ok(Vec::new());
    }
    if symbols.len() == 1 {
        return Ok(vec![(symbols[0], fields[0].id)]);
    }
    let key = |symbol: SymbolHandle| (symbol.arena_index(), symbol.generation());
    let mut coordinates = Vec::with_capacity(symbols.len());
    let mut strictly_sorted = true;
    let mut previous_key = None;
    for (&symbol, field) in symbols.iter().zip(fields) {
        let current_key = key(symbol);
        if let Some(prev) = previous_key
            && prev >= current_key
        {
            strictly_sorted = false;
        }
        previous_key = Some(current_key);
        coordinates.push((symbol, field.id));
    }
    if !strictly_sorted {
        coordinates.sort_unstable_by_key(|(symbol, _)| key(*symbol));
        if coordinates.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err(malformed(machine, "layout source field is duplicated"));
        }
    }
    Ok(coordinates)
}

fn field(
    coordinates: &[(SymbolHandle, StructuralFieldId)],
    symbol: SymbolHandle,
    machine: MachineId,
) -> Checked<StructuralFieldId> {
    coordinates
        .binary_search_by_key(
            &(symbol.arena_index(), symbol.generation()),
            |(symbol, _)| (symbol.arena_index(), symbol.generation()),
        )
        .ok()
        .map(|index| coordinates[index].1)
        .ok_or_else(|| malformed(machine, "layout field has no exact source correspondence"))
}

pub(super) fn realization(
    typed: &crate::source_state::TypedTrees,
    plan: &PlanLaidLayout,
    member: &PlanLaidTargetLayout,
    coordinates: &Coordinates<'_>,
    input: &TargetLayoutInput,
    machine: MachineId,
) -> Checked<TargetLayoutRealization> {
    let schema = member
        .schema_argument
        .ok_or_else(|| malformed(machine, "layout target lost its evaluated schema"))?;
    let source = typed
        .plan_laid_schema_fields
        .span(schema.fields)
        .ok_or_else(|| malformed(machine, "layout schema fields are unavailable"))?;
    let retired = typed
        .plan_laid_retired_identities
        .span(schema.retired_identities)
        .ok_or_else(|| malformed(machine, "layout retired identities are unavailable"))?;
    let extent = member
        .geometry
        .validated_layout
        .extent()
        .ok_or_else(|| malformed(machine, "layout has no fixed complete extent"))?;
    let mut placements = Vec::with_capacity(coordinates.common.fields.len());
    let (arguments, tagged) = match &member.geometry.validated_layout {
        crate::source_state::FixedStoragePlan::Record(record)
        | crate::source_state::FixedStoragePlan::Overlay { record, .. } => {
            if !coordinates.represented.cases().is_empty() || !schema.cases.is_empty() {
                return Err(malformed(machine, "record policy lost its sum cases"));
            }
            if source.len() != plan.field_symbols.len()
                || source
                    .iter()
                    .map(|field| field.schema_field)
                    .ne(plan.schema_field_symbols.iter().copied())
            {
                return Err(malformed(
                    machine,
                    "layout fields differ from their semantic declarations",
                ));
            }
            let mut arguments = Vec::with_capacity(coordinates.common.fields.len());
            for (field, &symbol) in source.iter().zip(&plan.field_symbols) {
                let storage = field
                    .record_storage(record, typed.symbols.name(field.schema_field))
                    .map_err(|reason| malformed(machine, reason))?;
                push_published_field(
                    field,
                    symbol,
                    storage,
                    coordinates.common,
                    &mut arguments,
                    &mut placements,
                    machine,
                )?;
            }
            if arguments.len() != coordinates.common.fields.len()
                || arguments.len() != coordinates.common.schema_fields.len()
            {
                return Err(malformed(
                    machine,
                    "layout does not cover the exact represented fields",
                ));
            }
            (arguments, None)
        }
        crate::source_state::FixedStoragePlan::Tagged(sum) => {
            let fields = publish_sum_fields(
                source,
                &sum.common,
                coordinates.common,
                &mut placements,
                machine,
            )?;
            let schema_cases = typed
                .plan_laid_schema_cases
                .span(schema.cases)
                .ok_or_else(|| malformed(machine, "sum layout lost its case roster"))?;
            if schema_cases.len() != sum.cases.len()
                || sum.cases.len() != coordinates.represented.cases().len()
                || sum.cases.len() != coordinates.semantic.cases().len()
            {
                return Err(malformed(
                    machine,
                    "layout and semantic case rosters differ",
                ));
            }
            let mut cases = Vec::with_capacity(sum.cases.len());
            for row in schema_cases {
                let ordinal = row.ordinal as usize;
                let (represented, source_fields) = case_scope(
                    coordinates.represented,
                    coordinates.source,
                    row.symbol,
                    ordinal,
                    machine,
                )?;
                let (semantic, semantic_fields) = case_scope(
                    coordinates.semantic,
                    coordinates.schema_source,
                    row.symbol,
                    ordinal,
                    machine,
                )?;
                let case = sum
                    .cases
                    .get(ordinal)
                    .ok_or_else(|| malformed(machine, "layout case ordinal is outside the sum"))?;
                let payload = typed
                    .plan_laid_schema_fields
                    .span(row.fields)
                    .ok_or_else(|| malformed(machine, "layout lost its case payload fields"))?;
                let fields = publish_sum_fields(
                    payload,
                    &case.payload,
                    ScopeCoordinates {
                        fields: &source_fields,
                        schema_fields: &semantic_fields,
                    },
                    &mut placements,
                    machine,
                )?;
                let retired = typed
                    .plan_laid_retired_identities
                    .span(row.retired)
                    .ok_or_else(|| {
                        malformed(machine, "layout lost its retired case payload identities")
                    })?;
                cases.push(terminal_psi::TargetSumCase {
                    record_case: represented,
                    schema_case: semantic,
                    key: row.key,
                    identity: row.identity,
                    ordinal: row.ordinal,
                    tag: case.tag,
                    fields,
                    retired_payload_identities: retired.iter().map(|row| row.identity).collect(),
                });
            }
            (
                fields,
                Some(terminal_psi::TargetTaggedLayout {
                    tag_byte_offset: sum.tag.offset,
                    tag_byte_size: sum.tag.geometry.byte_size,
                    cases,
                }),
            )
        }
    };
    if placements.len() > 1 {
        placements.sort_unstable_by_key(|placement| placement.field);
    }
    let mut overlay_members = Vec::new();
    if let crate::source_state::FixedStoragePlan::Overlay { members, .. } =
        &member.geometry.validated_layout
    {
        overlay_members.reserve_exact(members.len());
        for &(key, group) in members {
            let field = arguments
                .iter()
                .find(|field| field.key == key)
                .ok_or_else(|| malformed(machine, "overlay field has no represented field"))?;
            overlay_members.push(terminal_psi::TargetOverlayMember {
                field: field.record_field,
                group,
            });
        }
        if overlay_members.len() > 1 {
            overlay_members.sort_unstable_by_key(|member| member.field);
        }
    }
    Ok(TargetLayoutRealization {
        overlay_members,
        tagged,
        schema_argument: TargetLayoutSchemaArgument {
            abi_version: schema.abi_version,
            fields: arguments,
            retired_field_identities: retired.iter().map(|field| field.identity).collect(),
        },
        target: input.target.clone(),
        pointer_size: input.pointer_size,
        pointer_alignment: input.pointer_alignment,
        case_tag_size: input.case_tag_size,
        case_tag_alignment: input.case_tag_alignment,
        little_endian: input.little_endian,
        storage: AuthoredRecordStorage {
            byte_size: extent.byte_size,
            byte_alignment: extent.byte_alignment,
        },
        fields: placements,
    })
}

type CaseScope = (
    semantic_vocabulary::StructuralCaseId,
    Vec<(SymbolHandle, StructuralFieldId)>,
);

fn case_scope(
    record: &crate::body::RecordType,
    source: &crate::read::places::RecordSource,
    symbol: SymbolHandle,
    ordinal: usize,
    machine: MachineId,
) -> Checked<CaseScope> {
    let (case, (actual, fields)) = record
        .cases()
        .get(ordinal)
        .zip(source.cases.get(ordinal))
        .ok_or_else(|| malformed(machine, "layout case has no semantic correspondence"))?;
    if *actual != symbol {
        return Err(malformed(
            machine,
            "layout case belongs to a different declaration",
        ));
    }
    Ok((case.id, field_coordinates(fields, &case.fields, machine)?))
}

fn publish_sum_fields(
    fields: arena::RootRows<'_, crate::source_state::PlanLaidSchemaField>,
    regions: &[layout_plans::tagged::FieldRegion],
    coordinates: ScopeCoordinates<'_>,
    placements: &mut Vec<TargetLayoutFieldStorage>,
    machine: MachineId,
) -> Checked<Vec<TargetLayoutSchemaField>> {
    if fields.len() != regions.len() {
        return Err(malformed(
            machine,
            "layout payload region roster differs from its fields",
        ));
    }
    if fields.is_empty() {
        return publish_fields(std::iter::empty(), coordinates, placements, machine);
    }
    if fields.len() == 1
        && let Some(field) = fields.iter().next()
    {
        return publish_fields(
            std::iter::once((
                field,
                field.schema_field,
                AuthoredFieldStorage::Direct {
                    byte_offset: regions[0].offset,
                },
            )),
            coordinates,
            placements,
            machine,
        );
    }
    let mut ordered = Vec::with_capacity(fields.len());
    let mut sorted_by_pos = true;
    let mut previous_pos = None;
    let mut has_identity = false;
    for field in fields.iter() {
        if let Some(prev) = previous_pos
            && prev > field.declaration_position
        {
            sorted_by_pos = false;
        }
        previous_pos = Some(field.declaration_position);
        if field.identity.is_some() {
            has_identity = true;
        }
        ordered.push(field);
    }
    if !sorted_by_pos {
        ordered.sort_unstable_by_key(|field| field.declaration_position);
    }
    let mut pairs = ordered
        .into_iter()
        .zip(regions)
        .map(|(field, region)| {
            (
                field,
                field.schema_field,
                AuthoredFieldStorage::Direct {
                    byte_offset: region.offset,
                },
            )
        })
        .collect::<Vec<_>>();
    if has_identity {
        pairs.sort_unstable_by_key(|(field, _, _)| field.identity);
    }
    publish_fields(pairs, coordinates, placements, machine)
}

fn push_published_field(
    source: &crate::source_state::PlanLaidSchemaField,
    record_symbol: SymbolHandle,
    storage: AuthoredFieldStorage,
    coordinates: ScopeCoordinates<'_>,
    arguments: &mut Vec<TargetLayoutSchemaField>,
    placements: &mut Vec<TargetLayoutFieldStorage>,
    machine: MachineId,
) -> Checked<()> {
    let record_field = field(coordinates.fields, record_symbol, machine)?;
    arguments.push(TargetLayoutSchemaField {
        record_field,
        schema_field: field(coordinates.schema_fields, source.schema_field, machine)?,
        key: source.key,
        identity: source.identity,
        byte_size: source.byte_size,
        byte_alignment: source.byte_alignment,
        kind: match source.kind {
            crate::source_state::PlanLaidSchemaFieldKind::Scalar => {
                TargetLayoutSchemaFieldKind::Scalar
            }
            crate::source_state::PlanLaidSchemaFieldKind::Nested => {
                TargetLayoutSchemaFieldKind::Nested
            }
            crate::source_state::PlanLaidSchemaFieldKind::Repeated => {
                TargetLayoutSchemaFieldKind::Repeated
            }
        },
        layout_source: match source.layout_source {
            crate::source_state::PlanLaidFieldLayoutSource::Default => {
                TargetLayoutFieldLayoutSource::Default
            }
            crate::source_state::PlanLaidFieldLayoutSource::Scalar => {
                TargetLayoutFieldLayoutSource::Scalar
            }
            crate::source_state::PlanLaidFieldLayoutSource::Explicit => {
                TargetLayoutFieldLayoutSource::Explicit
            }
        },
    });
    placements.push(TargetLayoutFieldStorage {
        field: record_field,
        storage,
    });
    Ok(())
}

fn publish_fields<'a>(
    entries: impl IntoIterator<
        Item = (
            &'a crate::source_state::PlanLaidSchemaField,
            SymbolHandle,
            AuthoredFieldStorage,
        ),
    >,
    coordinates: ScopeCoordinates<'_>,
    placements: &mut Vec<TargetLayoutFieldStorage>,
    machine: MachineId,
) -> Checked<Vec<TargetLayoutSchemaField>> {
    let mut arguments = Vec::with_capacity(coordinates.fields.len());
    for (source, record_symbol, storage) in entries {
        push_published_field(
            source,
            record_symbol,
            storage,
            coordinates,
            &mut arguments,
            placements,
            machine,
        )?;
    }
    if arguments.len() != coordinates.fields.len()
        || arguments.len() != coordinates.schema_fields.len()
    {
        return Err(malformed(
            machine,
            "layout does not cover the exact represented fields",
        ));
    }
    Ok(arguments)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::body::{RecordType, StorageShape};
    use crate::read::places::RecordSource;
    use crate::source_state::{
        PlanLaidGeometry, PlanLaidRealizations, PlanLaidSchemaArgument, TypedTrees,
    };
    use arena::HandleSpan;
    use terminal_check_tables::RefusalReason;
    use terminal_psi::StructuralMultiplicity;

    #[test]
    fn realization_refuses_missing_validated_extent_as_foreign_identity() {
        let typed = TypedTrees::default();
        let record = RecordType {
            multiplicity: StructuralMultiplicity::Unrestricted,
            cleanup: None,
            identity: "Box".to_string(),
            shape: StorageShape::Record(Vec::new()),
            requires: Vec::new(),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: Vec::new(),
        };
        let source = RecordSource {
            constant_input_owner: None,
            declaration: SymbolHandle::invalid(),
            application: None,
            cleanup: None,
            region_owner: SymbolHandle::invalid(),
            fields: Vec::new(),
            cases: Vec::new(),
            erased: Vec::new(),
        };
        let coordinates = Coordinates {
            common: ScopeCoordinates {
                fields: &[],
                schema_fields: &[],
            },
            represented: &record,
            semantic: &record,
            source: &source,
            schema_source: &source,
        };
        let plan = PlanLaidLayout {
            application: crate::source_state::types::TypeReferenceHandle::invalid(),
            semantic_type: crate::source_state::types::TypeReferenceHandle::invalid(),
            target_inputs: Vec::new(),
            data_name: "Box".to_string(),
            data_symbol: SymbolHandle::invalid(),
            field_symbols: Vec::new(),
            schema_symbol: SymbolHandle::invalid(),
            schema_field_symbols: Vec::new(),
            policy_symbol: SymbolHandle::invalid(),
            policy_plan_machine_symbol: SymbolHandle::invalid(),
            schema_argument: None,
            realizations: PlanLaidRealizations::Invariant(PlanLaidGeometry::default()),
        };
        let member = PlanLaidTargetLayout {
            schema_argument: Some(PlanLaidSchemaArgument {
                abi_version: 1,
                fields: HandleSpan::default(),
                cases: HandleSpan::default(),
                retired_identities: HandleSpan::default(),
            }),
            geometry: PlanLaidGeometry::default(),
            ..PlanLaidTargetLayout::default()
        };
        let input = TargetLayoutInput {
            target: "linux_x86_64".to_string(),
            pointer_size: 8,
            pointer_alignment: 8,
            case_tag_size: 8,
            case_tag_alignment: 8,
            little_endian: true,
        };
        let refusal = realization(
            &typed,
            &plan,
            &member,
            &coordinates,
            &input,
            MachineId::new(1).unwrap(),
        )
        .unwrap_err();
        assert_eq!(refusal.reason, RefusalReason::ForeignIdentity);
        assert_eq!(refusal.detail, "layout has no fixed complete extent");
    }
}
