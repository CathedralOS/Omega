//! Keeps the policy's evaluated placements when records enter Terminal Psi.
//! The semantic schema and represented record have separate identities and
//! field namespaces; the checker and native emission both use this same
//! layout application, before the module gets a verdict.
use crate::read::unavailable;

use crate::source_state::{PlanLaidLayout, PlanLaidRealizations, PlanLaidTargetLayout};
use semantic_vocabulary::{
    AuthoredFieldStorage, AuthoredRecordStorage, MachineId, StructuralFieldId,
};
use symbols::SymbolHandle;
use terminal_check_tables::{Checked, Construct};
use terminal_psi::{
    LayoutApplicationId, NativeLayoutCatalog, NativeLayoutFieldIdentity, NativeLayoutRealization,
    StructuralRecordStorage, StructuralTypeShape, TargetLayoutApplication,
    TargetLayoutFieldLayoutSource, TargetLayoutFieldStorage, TargetLayoutInput,
    TargetLayoutRealization, TargetLayoutSchemaArgument, TargetLayoutSchemaField,
    TargetLayoutSchemaFieldKind, TerminalModule,
};

use super::{Program, malformed};

impl Program<'_> {
    pub(crate) fn publish_record_layouts(
        &self,
        machine: MachineId,
        module: &mut TerminalModule,
    ) -> Checked<()> {
        let typed = self.typed;
        for (_, source) in self.record_sources.iter() {
            if let Some(application) = &source.application
                && let Some(plan) = typed.plan_laid_layout_for_type(application.reference)
                && plan.geometries(typed).any(|geometry| {
                    matches!(
                        &geometry.validated_layout,
                        crate::source_state::FixedStoragePlan::Tagged(_)
                    )
                })
            {
                return Err(unavailable(
                    machine,
                    "runtime tagged layout requires the selected case and payload placements",
                ));
            }
        }
        if typed.plan_laid_layouts.is_empty()
            && !self
                .records
                .iter()
                .any(|(_, record)| record.authored_layout)
        {
            return Ok(());
        }
        // Only actual applications participate in these joins. Prepare their
        // ordered coordinates once instead of scanning every plan per record.
        let plans = &self.shared.layout_plans;
        if plans.len() != typed.plan_laid_layouts.len() {
            return Err(malformed(machine, "layout plan has no application"));
        }
        if plans.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err(malformed(
                machine,
                "one storage application has multiple layouts",
            ));
        }
        let mut schemas = self
            .record_sources
            .iter()
            .filter_map(|(record, source)| {
                source.application.as_ref().map(|application| {
                    (
                        typed.normalized_type_identity(application.reference),
                        record,
                    )
                })
            })
            .collect::<Vec<_>>();
        schemas.sort_unstable_by_key(|(identity, _)| *identity);
        let mut identities = std::mem::take(&mut module.identities).into_builder();
        let previous = std::mem::take(&mut module.layouts.native_layouts);
        let mut native = NativeLayoutCatalog::default();
        let mut applications = Vec::new();
        for old in previous.records() {
            let source = terminal_check_tables::row(
                &self.record_sources,
                old.record,
                machine,
                Construct::Machine,
            )?;
            let storage = source
                .application
                .as_ref()
                .and_then(|application| typed.layout_storage_arguments(application.reference));
            let Some(storage) = storage else {
                let data_identity =
                    if old.data_identity.is_absent() && source.declaration.is_valid() {
                        typed
                            .normalized_hermetic_symbol_identity(source.declaration)
                            .ok()
                            .map_or(old.data_identity, |identity| identities.intern(&identity))
                    } else {
                        old.data_identity
                    };
                let old_fields = previous
                    .fields(old)
                    .map_err(|reason| unavailable(machine, reason))?;
                let fields: Vec<NativeLayoutFieldIdentity> = if old_fields.len()
                    == source.fields.len()
                {
                    old_fields
                        .iter()
                        .zip(&source.fields)
                        .map(|(field, symbol)| {
                            let declaration_identity =
                                if field.declaration_identity.is_absent() && symbol.is_valid() {
                                    typed
                                        .normalized_hermetic_symbol_identity(*symbol)
                                        .ok()
                                        .map_or(field.declaration_identity, |identity| {
                                            identities.intern(&identity)
                                        })
                                } else {
                                    field.declaration_identity
                                };
                            NativeLayoutFieldIdentity {
                                field: field.field,
                                declaration_identity,
                            }
                        })
                        .collect()
                } else {
                    old_fields.to_vec()
                };
                native.insert(
                    old.record,
                    data_identity,
                    old.policy_identity,
                    old.semantic_identity,
                    fields,
                    previous
                        .realizations(old)
                        .map_err(|reason| unavailable(machine, reason))?
                        .iter()
                        .cloned(),
                );
                continue;
            };
            // The declaration must select a policy for this exact semantic
            // type even when no target has asked the policy to run.
            let owner = storage.argument_owner(typed, storage.policy);
            storage.plan_requirement(typed, owner).map_err(|issue| {
                use crate::source_state::layout_storage::LayoutPolicyError;
                match issue {
                    LayoutPolicyError::MissingEvidence(reason) => malformed(machine, reason),
                    LayoutPolicyError::WrongSemanticType => {
                        let span = owner
                            .is_valid()
                            .then(|| typed.symbols.symbol_source_span(owner))
                            .flatten();
                        crate::reject(
                            machine,
                            crate::SourceOrigin::of(span.unwrap_or_default()),
                            issue.message(),
                        )
                    }
                }
            })?;
            let selected = plans
                .binary_search_by_key(
                    &typed.normalized_type_identity(storage.application),
                    |(identity, _)| *identity,
                )
                .ok()
                .map(|position| &typed.plan_laid_layouts[plans[position].1]);
            let data = typed
                .closed_data_definition(storage.semantic_type)
                .ok_or_else(|| malformed(machine, "layout lost its semantic declaration"))?;
            if data.symbol != source.declaration
                || selected.is_some_and(|plan| {
                    plan.data_symbol != data.symbol
                        || plan.schema_symbol != data.symbol
                        || typed.normalized_type_identity(plan.semantic_type)
                            != typed.normalized_type_identity(storage.semantic_type)
                })
            {
                return Err(malformed(
                    machine,
                    "layout changed its retained semantic owner",
                ));
            }
            let semantic_application = typed.normalized_type_identity(storage.semantic_type);
            let first = schemas.partition_point(|(identity, _)| *identity < semantic_application);
            let last = schemas.partition_point(|(identity, _)| *identity <= semantic_application);
            if last - first != 1 {
                return Err(malformed(
                    machine,
                    "layout lost its unique retained semantic schema",
                ));
            }
            let schema = schemas[first].1;
            let record =
                terminal_check_tables::row(&self.records, old.record, machine, Construct::Machine)?;
            let schema_record =
                terminal_check_tables::row(&self.records, schema, machine, Construct::Machine)?;
            let schema_source = terminal_check_tables::row(
                &self.record_sources,
                schema,
                machine,
                Construct::Machine,
            )?;
            let fields = field_coordinates(&source.fields, record.fields(), machine)?;
            let schema_fields =
                field_coordinates(&schema_source.fields, schema_record.fields(), machine)?;
            let policy = storage
                .native_policy_identity(typed)
                .map_err(|reason| unavailable(machine, reason))?;
            let semantic = storage
                .native_semantic_identity(typed)
                .map_err(|reason| unavailable(machine, reason))?;
            let data_identity = storage
                .native_data_identity(typed, data, &policy)
                .map_err(|reason| unavailable(machine, reason))?;
            let policy_identity = identities.intern(&policy);
            // The complete storage application retains both the semantic type
            // and selected policy tuple; a bare member name would lose them.
            let plan_identity = identities.intern(&record.identity);
            let ordinal = u32::try_from(applications.len())
                .ok()
                .and_then(|index| index.checked_add(1))
                .ok_or_else(|| malformed(machine, "layout application identity overflows"))?;
            let id = LayoutApplicationId(ordinal);
            let geometry = match selected {
                Some(plan) => target_geometry(typed, plan, &fields, &schema_fields, machine)?,
                None => TargetGeometry::default(),
            };
            let mut nominal = Vec::with_capacity(source.fields.len());
            for (field, symbol) in record.fields().iter().zip(&source.fields) {
                let identity = typed
                    .normalized_hermetic_symbol_identity(*symbol)
                    .map_err(|reason| unavailable(machine, reason))?;
                nominal.push(NativeLayoutFieldIdentity {
                    field: field.id,
                    declaration_identity: identities.intern(&identity),
                });
            }
            native.insert(
                old.record,
                identities.intern(&data_identity),
                policy_identity,
                identities.intern(&semantic),
                nominal,
                geometry.reports,
            );
            let position = usize::try_from(old.record.get() - 1)
                .map_err(|_| malformed(machine, "record coordinate exceeds host storage"))?;
            let declaration = module
                .types
                .structural_types
                .get_mut(position)
                .filter(|declaration| declaration.id == old.record)
                .ok_or_else(|| {
                    malformed(machine, "layout record is outside its structural owner")
                })?;
            let StructuralTypeShape::Record { storage, .. } = &mut declaration.shape else {
                return Err(malformed(machine, "layout application is not a record"));
            };
            *storage = StructuralRecordStorage::TargetLayout(id);
            applications.push(TargetLayoutApplication {
                id,
                record: old.record,
                schema,
                policy_identity,
                plan_identity,
                target_inputs: geometry.inputs,
                realizations: geometry.realizations,
            });
        }
        applications.sort_unstable_by_key(|application| application.id);
        module.identities = identities.build();
        module.layouts.native_layouts = native;
        module.layouts.target_layout_applications = applications;
        Ok(())
    }
}

#[derive(Default)]
struct TargetGeometry {
    inputs: Vec<TargetLayoutInput>,
    realizations: Vec<TargetLayoutRealization>,
    reports: Vec<NativeLayoutRealization>,
}

/// Every concrete placement is paired with the immutable target facts used
/// for its producing invocation. A plan claiming evaluation must have receipts.
fn target_geometry(
    typed: &crate::source_state::TypedTrees,
    plan: &PlanLaidLayout,
    fields: &[(SymbolHandle, StructuralFieldId)],
    schema_fields: &[(SymbolHandle, StructuralFieldId)],
    machine: MachineId,
) -> Checked<TargetGeometry> {
    let PlanLaidRealizations::TargetInputs(span) = plan.realizations else {
        return Err(unavailable(
            machine,
            "layout has no retained target input roster",
        ));
    };
    let mut members = typed
        .plan_laid_target_layouts
        .span(span)
        .ok_or_else(|| malformed(machine, "layout target members are unavailable"))?
        .iter()
        .collect::<Vec<_>>();
    members.sort_unstable_by(|left, right| left.target.as_str().cmp(right.target.as_str()));
    let mut inputs = plan
        .target_inputs
        .iter()
        .map(|facts| TargetLayoutInput {
            target: facts.profile.clone(),
            pointer_size: facts.pointer_size,
            pointer_alignment: facts.pointer_alignment,
            case_tag_size: facts.case_tag_size,
            case_tag_alignment: facts.case_tag_alignment,
            little_endian: facts.little_endian,
        })
        .collect::<Vec<_>>();
    inputs.sort_unstable_by(|left, right| left.target.cmp(&right.target));
    if inputs.is_empty()
        || inputs.len() != members.len()
        || inputs
            .windows(2)
            .any(|pair| pair[0].target == pair[1].target)
    {
        return Err(malformed(
            machine,
            "layout target roster is absent or duplicated",
        ));
    }
    let mut realizations = Vec::with_capacity(members.len());
    let mut reports = Vec::with_capacity(members.len());
    for (input, member) in inputs.iter().zip(members) {
        if member.target.as_str() != input.target
            || member.target_facts.profile != input.target
            || member.target_facts.pointer_size != input.pointer_size
            || member.target_facts.pointer_alignment != input.pointer_alignment
            || member.target_facts.case_tag_size != input.case_tag_size
            || member.target_facts.case_tag_alignment != input.case_tag_alignment
            || member.target_facts.little_endian != input.little_endian
        {
            return Err(malformed(
                machine,
                "layout target member changed its producing inputs",
            ));
        }
        realizations.push(realization(
            typed,
            plan,
            member,
            fields,
            schema_fields,
            input,
            machine,
        )?);
        reports.push(NativeLayoutRealization {
            target: Some(input.clone()),
            report: member
                .geometry
                .native_layout_report()
                .map_err(|reason| unavailable(machine, reason))?,
        });
    }
    Ok(TargetGeometry {
        inputs,
        realizations,
        reports,
    })
}

fn field_coordinates(
    symbols: &[SymbolHandle],
    fields: &[crate::body::RecordField],
    machine: MachineId,
) -> Checked<Vec<(SymbolHandle, StructuralFieldId)>> {
    if symbols.len() != fields.len() {
        return Err(malformed(machine, "layout source and field rosters differ"));
    }
    let mut coordinates = symbols
        .iter()
        .copied()
        .zip(fields.iter().map(|field| field.id))
        .collect::<Vec<_>>();
    coordinates.sort_unstable_by_key(|(symbol, _)| (symbol.arena_index(), symbol.generation()));
    if coordinates.windows(2).any(|pair| pair[0].0 == pair[1].0) {
        return Err(malformed(machine, "layout source field is duplicated"));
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

fn realization(
    typed: &crate::source_state::TypedTrees,
    plan: &PlanLaidLayout,
    member: &PlanLaidTargetLayout,
    fields: &[(SymbolHandle, StructuralFieldId)],
    schema_fields: &[(SymbolHandle, StructuralFieldId)],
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
    let offsets = member
        .geometry
        .validated_layout
        .record()
        .map_err(|reason| unavailable(machine, reason))?
        .offsets
        .as_ref()
        .ok_or_else(|| unavailable(machine, "layout has no complete fixed field placements"))?;
    if source.len() != fields.len()
        || offsets.len() != source.len()
        || plan.field_symbols.len() != source.len()
        || plan.schema_field_symbols.len() != source.len()
    {
        return Err(malformed(
            machine,
            "layout placements and semantic fields differ",
        ));
    }
    let mut arguments = Vec::with_capacity(source.len());
    let mut placements = Vec::with_capacity(source.len());
    for ((source, offset), (record_symbol, schema_symbol)) in source
        .iter()
        .zip(offsets)
        .zip(plan.field_symbols.iter().zip(&plan.schema_field_symbols))
    {
        if source.schema_field != *schema_symbol {
            return Err(malformed(machine, "layout key changed its schema field"));
        }
        let record_field = field(fields, *record_symbol, machine)?;
        arguments.push(TargetLayoutSchemaField {
            record_field,
            schema_field: field(schema_fields, *schema_symbol, machine)?,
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
            storage: AuthoredFieldStorage::Direct {
                byte_offset: *offset,
            },
        });
    }
    placements.sort_unstable_by_key(|placement| placement.field);
    let mut expected_fields = fields.iter().map(|(_, field)| *field).collect::<Vec<_>>();
    expected_fields.sort_unstable();
    if placements
        .iter()
        .map(|placement| placement.field)
        .ne(expected_fields)
    {
        return Err(malformed(
            machine,
            "layout does not cover the exact represented fields",
        ));
    }
    Ok(TargetLayoutRealization {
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
            byte_size: member
                .geometry
                .validated_layout
                .record()
                .map_err(|reason| unavailable(machine, reason))?
                .size
                .ok_or_else(|| unavailable(machine, "layout has no fixed complete extent"))?,
            byte_alignment: member
                .geometry
                .validated_layout
                .record()
                .map_err(|reason| unavailable(machine, reason))?
                .align,
        },
        fields: placements,
    })
}
