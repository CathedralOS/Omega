//! Publish a selected layout once for its represented type. The source schema
//! and represented storage have separate identities. The target roster retains
//! the exact inputs used to produce each realization.
mod realization;

use realization::{field_coordinates, realization};

use crate::source_state::{PlanLaidLayout, PlanLaidRealizations};
use semantic_vocabulary::{MachineId, StructuralFieldId};
use symbols::SymbolHandle;
use terminal_check_tables::{Checked, Construct};
use terminal_psi::{
    LayoutApplicationId, NativeLayoutCatalog, NativeLayoutFieldIdentity, NativeLayoutRealization,
    StructuralRecordStorage, StructuralTypeShape, TargetLayoutApplication, TargetLayoutInput,
    TargetLayoutRealization, TerminalModule,
};

use super::{Program, malformed};

impl Program<'_> {
    pub(crate) fn publish_record_layouts(
        &self,
        machine: MachineId,
        module: &mut TerminalModule,
    ) -> Checked<()> {
        let typed = self.typed;
        if typed.plan_laid_layouts.is_empty()
            && !self
                .records
                .iter()
                .any(|(_, record)| record.authored_layout.is_some())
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
        let mut schemas: Option<Vec<_>> = None;
        let mut identities = std::mem::take(&mut module.identities).into_builder();
        let previous = std::mem::take(&mut module.layouts.native_layouts);
        let mut native = NativeLayoutCatalog::default();
        let mut applications = Vec::new();
        let sum_records = self
            .records
            .iter()
            .filter(|(_, record)| record.authored_layout.is_some() && !record.cases().is_empty());
        let candidates = previous
            .records()
            .map(|old| (old.record, Some(old)))
            .chain(sum_records.map(|(id, _)| (id, None)));
        for (record_id, old) in candidates {
            let source = terminal_check_tables::row(
                &self.record_sources,
                record_id,
                machine,
                Construct::Machine,
            )?;
            let storage = source
                .application
                .as_ref()
                .and_then(|application| typed.layout_storage_arguments(application.reference));
            let Some(storage) = storage else {
                let old = old.ok_or_else(|| {
                    malformed(machine, "authored sum lost its layout application")
                })?;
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
                    .map_err(|reason| malformed(machine, reason))?;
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
                    record_id,
                    data_identity,
                    old.policy_identity,
                    old.semantic_identity,
                    fields,
                    previous
                        .realizations(old)
                        .map_err(|reason| malformed(machine, reason))?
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
                .data_application_definition(storage.semantic_type)
                .or_else(|| typed.closed_data_definition(storage.semantic_type))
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
            let schemas = schemas.get_or_insert_with(|| {
                let mut rows = self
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
                rows.sort_unstable_by_key(|(identity, _)| *identity);
                rows
            });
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
                terminal_check_tables::row(&self.records, record_id, machine, Construct::Machine)?;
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
                .map_err(|reason| malformed(machine, reason))?;
            let semantic = storage
                .native_semantic_identity(typed)
                .map_err(|reason| malformed(machine, reason))?;
            let data_identity = storage
                .native_data_identity(typed, data, &policy)
                .map_err(|reason| malformed(machine, reason))?;
            let policy_identity = identities.intern(&policy);
            // The complete storage application retains both the semantic type
            // and selected policy tuple; a bare member name would lose them.
            let plan_identity = identities.intern(&record.identity);
            let ordinal = u32::try_from(applications.len())
                .ok()
                .and_then(|index| index.checked_add(1))
                .ok_or_else(|| malformed(machine, "layout application identity overflows"))?;
            let id = LayoutApplicationId(ordinal);
            let coordinates = Coordinates {
                common: ScopeCoordinates {
                    fields: &fields,
                    schema_fields: &schema_fields,
                },
                represented: record,
                semantic: schema_record,
                source,
                schema_source,
            };
            let geometry = match selected {
                Some(plan) => target_geometry(typed, plan, &coordinates, machine)?,
                None => TargetGeometry::default(),
            };
            if old.is_some() {
                let mut nominal = Vec::with_capacity(source.fields.len());
                for (field, symbol) in record.fields().iter().zip(&source.fields) {
                    let identity = typed
                        .normalized_hermetic_symbol_identity(*symbol)
                        .map_err(|reason| malformed(machine, reason))?;
                    nominal.push(NativeLayoutFieldIdentity {
                        field: field.id,
                        declaration_identity: identities.intern(&identity),
                    });
                }
                native.insert(
                    record_id,
                    identities.intern(&data_identity),
                    policy_identity,
                    identities.intern(&semantic),
                    nominal,
                    geometry.reports,
                );
            }
            let position = usize::try_from(record_id.get() - 1)
                .map_err(|_| malformed(machine, "record coordinate exceeds host storage"))?;
            let declaration = module
                .types
                .structural_types
                .get_mut(position)
                .filter(|declaration| declaration.id == record_id)
                .ok_or_else(|| {
                    malformed(machine, "layout record is outside its structural owner")
                })?;
            match &mut declaration.shape {
                StructuralTypeShape::Record { storage, .. } => {
                    *storage = StructuralRecordStorage::TargetLayout(id)
                }
                StructuralTypeShape::Sum { cases } => {
                    declaration.shape = StructuralTypeShape::TargetSum {
                        storage: terminal_psi::StructuralSumStorage::Target(id),
                        fields: Vec::new(),
                        cases: std::mem::take(cases),
                    };
                }
                StructuralTypeShape::Mixed { fields, cases } => {
                    declaration.shape = StructuralTypeShape::TargetSum {
                        storage: terminal_psi::StructuralSumStorage::Target(id),
                        fields: std::mem::take(fields),
                        cases: std::mem::take(cases),
                    };
                }
                _ => {
                    return Err(malformed(
                        machine,
                        "layout application has no supported declared shape",
                    ));
                }
            }
            applications.push(TargetLayoutApplication {
                id,
                record: record_id,
                schema,
                policy_identity,
                plan_identity,
                target_inputs: geometry.inputs,
                realizations: geometry.realizations,
            });
        }
        debug_assert!(applications.windows(2).all(|pair| pair[0].id < pair[1].id));
        module.identities = identities.build();
        module.layouts.native_layouts = native;
        module.layouts.target_layout_applications = applications;
        Ok(())
    }
}

#[derive(Clone, Copy)]
struct ScopeCoordinates<'a> {
    fields: &'a [(SymbolHandle, StructuralFieldId)],
    schema_fields: &'a [(SymbolHandle, StructuralFieldId)],
}

struct Coordinates<'a> {
    common: ScopeCoordinates<'a>,
    represented: &'a crate::body::RecordType,
    semantic: &'a crate::body::RecordType,
    source: &'a crate::read::places::RecordSource,
    schema_source: &'a crate::read::places::RecordSource,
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
    coordinates: &Coordinates<'_>,
    machine: MachineId,
) -> Checked<TargetGeometry> {
    let PlanLaidRealizations::TargetInputs(span) = plan.realizations else {
        return Err(malformed(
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
    if members.len() > 1 {
        members.sort_unstable_by(|left, right| left.target.as_str().cmp(right.target.as_str()));
    }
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
    if inputs.len() > 1 {
        inputs.sort_unstable_by(|left, right| left.target.cmp(&right.target));
    }
    if inputs.is_empty()
        || inputs.len() != members.len()
        || (inputs.len() > 1
            && inputs
                .windows(2)
                .any(|pair| pair[0].target == pair[1].target))
    {
        return Err(malformed(
            machine,
            "layout target roster is absent or duplicated",
        ));
    }
    let mut realizations = Vec::with_capacity(members.len());
    let mut reports = if coordinates.represented.cases().is_empty() {
        Vec::with_capacity(members.len())
    } else {
        Vec::new()
    };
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
            coordinates,
            input,
            machine,
        )?);
        if coordinates.represented.cases().is_empty() {
            reports.push(NativeLayoutRealization {
                target: Some(input.clone()),
                report: member
                    .geometry
                    .native_layout_report()
                    .map_err(|reason| malformed(machine, reason))?,
            });
        }
    }
    Ok(TargetGeometry {
        inputs,
        realizations,
        reports,
    })
}
