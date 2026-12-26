// Post-emission activation steps, specialized/disambiguated boundaries,
// opaque representations, target layouts, and indexed theorem laws.

use super::*;

pub(super) fn publish_layouts_and_theorems(
    context: &mut SideTableContext<'_>,
    entry: MachineId,
    is_declaration_product: bool,
    publication: terminal_codec::TerminalPublication,
    elaboration: &mut Elaboration,
) -> Checked<Vec<(semantic_vocabulary::BoundaryMachineId, MachineId)>> {
    let activation_steps = activation::publish(context, &mut elaboration.module)
        .map_err(|reason| refuse(entry, Construct::Machine, Unserved::Machine(reason)))?;
    for method in &context.specialized_boundary_methods {
        let is_core_task_start = context
            .item_for_symbol(method.requirement.owner.raw())
            .is_some_and(|item| match context.syntax.items.item(item) {
                syntax_trees::item::Item::Trait(trait_def)
                    if context.sources.and_then(|sources| {
                        sources.bundled_core_file(trait_def.name.source_span().source_id)
                    }) == Some(language_core::bundled_files::BundledFile::CoreTask)
                        && trait_def.name.as_str(context.syntax) == "TaskRuntime" =>
                {
                    let name = context
                        .syntax
                        .items
                        .state_signature(method.requirement.signature)
                        .name
                        .as_str(context.syntax);
                    matches!(name, "start" | "try_start")
                }
                _ => false,
            });
        if !is_core_task_start {
            continue;
        }
        let Some(&worker_arg) = method.type_args.get(2) else {
            continue;
        };
        let Some(worker_id) = context.callback_machine(worker_arg, &method.type_args) else {
            continue;
        };
        let Some((identity, contract_commitment)) = elaboration
            .module
            .machine(worker_id)
            .and_then(|machine| machine.declaration.as_ref())
            .map(|decl| (decl.semantic_declaration, decl.contract))
        else {
            continue;
        };
        if let Some(declaration) = elaboration
            .module
            .interfaces
            .boundary_machines
            .iter_mut()
            .find(|boundary| boundary.id == method.boundary_id)
            .and_then(|boundary| boundary.declaration.as_mut())
            && declaration.method_arguments.is_empty()
        {
            declaration
                .method_arguments
                .push(terminal_psi::ClosedReachArgument::Machine {
                    identity,
                    contract_commitment,
                });
        }
    }
    contracts::finalize_delegated_boundaries(context, &mut elaboration.module);
    if !context.disambiguated_boundaries.is_empty() {
        use application_identity::conformance_identity::{
            MachineOperandSelectionIdentity, requirement_application_commitment,
        };
        use terminal_psi::{CheckedBoundaryExecution, CheckedMachineSpecialization};
        let mut identities = std::mem::take(&mut elaboration.module.identities).into_builder();
        for (boundary_id, base_callable) in &context.disambiguated_boundaries {
            let Some(boundary) = elaboration
                .module
                .interfaces
                .boundary_machines
                .iter_mut()
                .find(|row| row.id == *boundary_id)
            else {
                continue;
            };
            let Some(declaration) = boundary.declaration.as_mut() else {
                continue;
            };
            if declaration.source.specialization.is_some()
                || !matches!(
                    declaration.execution,
                    CheckedBoundaryExecution::CoreResident(_)
                        | CheckedBoundaryExecution::CoreResidentPinnedFieldMut { .. }
                        | CheckedBoundaryExecution::CoreEach(_)
                        | CheckedBoundaryExecution::AccessView
                )
            {
                continue;
            }
            let template_callable = identities.intern(base_callable);
            let commitment = requirement_application_commitment(
                base_callable,
                &[MachineOperandSelectionIdentity::Const(
                    boundary_id.get().to_string().into(),
                )],
            )
            .unwrap_or([1; 32]);
            declaration.source.specialization = Some(CheckedMachineSpecialization {
                capture: None,
                template: declaration.source.machine.clone(),
                template_entry: declaration.source.state.clone(),
                template_callable,
                template_semantic_declaration: declaration.source.semantic_declaration,
                commitment,
            });
        }
        elaboration.module.identities = identities.build();
    }
    context.populate_elaboration_boundary_diagnostics(elaboration);
    if !context.layout_observations.is_empty() {
        let u64_scalar = semantic_vocabulary::ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .expect("u64"),
        );
        for (index, entry_row) in context.layout_observations.iter().enumerate() {
            let expected_id = u64::try_from(index + 1)
                .ok()
                .and_then(semantic_vocabulary::ScalarApplicationId::new)
                .ok_or_else(|| {
                    refuse(
                        entry,
                        Construct::Machine,
                        Unserved::Declaration("scalar application identity overflow"),
                    )
                })?;
            let app = match *entry_row {
                context::ScalarAppEntry::LayoutObservation(subject, measurement) => {
                    terminal_psi::ScalarApplication::LayoutObservation {
                        subject,
                        measurement,
                        semantics_version: terminal_psi::LayoutMeasurement::SEMANTICS_VERSION,
                        scalar_type: u64_scalar,
                    }
                }
                context::ScalarAppEntry::Evaluate(machine_id)
                | context::ScalarAppEntry::UnboundExtent(machine_id) => {
                    terminal_psi::ScalarApplication::Evaluate {
                        entry: terminal_psi::TargetMachineCallable::Machine(machine_id),
                        scalar_type: u64_scalar,
                    }
                }
            };
            let inserted = elaboration.module.scalars.scalar_applications.insert(app);
            if inserted != Ok(expected_id) {
                return Err(refuse(
                    entry,
                    Construct::Machine,
                    Unserved::Declaration("layout observation application identity mismatch"),
                ));
            }
        }
    }
    if !context.opaque_representations.is_empty() {
        let mut pairs = std::mem::take(&mut context.opaque_representations);
        pairs.sort_by_key(|(opaque, ..)| *opaque);
        pairs.dedup_by_key(|(opaque, ..)| *opaque);
        let mut next_field_id = elaboration
            .module
            .types
            .structural_types
            .iter()
            .flat_map(|row| row.shape.fields())
            .map(|field| field.id.get())
            .max()
            .unwrap_or(0);
        let mut next_case_id = elaboration
            .module
            .types
            .structural_types
            .iter()
            .filter_map(|row| row.shape.sum_cases())
            .flatten()
            .map(|case| case.id.get())
            .max()
            .unwrap_or(0);
        let mut fresh_field_id = || {
            next_field_id += 1;
            semantic_vocabulary::StructuralFieldId::new(next_field_id)
                .expect("nonzero structural field id")
        };
        let mut fresh_case_id = || {
            next_case_id += 1;
            semantic_vocabulary::StructuralCaseId::new(next_case_id)
                .expect("nonzero structural case id")
        };
        for (opaque, carrier, application) in pairs {
            let (carrier_storage_identity, mut cloned_shape, carrier_restriction) = elaboration
                .module
                .structural_type(carrier)
                .map(|row| {
                    (
                        row.identity,
                        row.shape.clone(),
                        row.scalar_restriction.clone(),
                    )
                })
                .ok_or_else(|| {
                    refuse(
                        entry,
                        Construct::Machine,
                        Unserved::Declaration("opaque representation lost its carrier storage"),
                    )
                })?;
            let mut remapped_record_fields: Vec<semantic_vocabulary::StructuralFieldId> =
                Vec::new();
            match &mut cloned_shape {
                terminal_psi::StructuralTypeShape::Record { fields, .. } => {
                    for field in fields.iter_mut() {
                        field.id = fresh_field_id();
                        remapped_record_fields.push(field.id);
                    }
                }
                terminal_psi::StructuralTypeShape::Sum { cases } => {
                    for case in cases.iter_mut() {
                        case.id = fresh_case_id();
                        for field in case.fields.iter_mut() {
                            field.id = fresh_field_id();
                        }
                    }
                }
                terminal_psi::StructuralTypeShape::Mixed { fields, cases } => {
                    for field in fields.iter_mut() {
                        field.id = fresh_field_id();
                        remapped_record_fields.push(field.id);
                    }
                    for case in cases.iter_mut() {
                        case.id = fresh_case_id();
                        for field in case.fields.iter_mut() {
                            field.id = fresh_field_id();
                        }
                    }
                }
                _ => {}
            }
            let opaque_index = elaboration
                .module
                .types
                .structural_types
                .binary_search_by_key(&opaque, |row| row.id)
                .map_err(|_| {
                    refuse(
                        entry,
                        Construct::Machine,
                        Unserved::Declaration("opaque representation lost its opaque storage"),
                    )
                })?;
            let opaque_storage_identity =
                elaboration.module.types.structural_types[opaque_index].identity;
            elaboration.module.types.structural_types[opaque_index].shape = cloned_shape;
            elaboration.module.types.structural_types[opaque_index].scalar_restriction =
                carrier_restriction;
            let carrier_native_layout = {
                let layouts = &elaboration.module.layouts.native_layouts;
                if let Some(carrier_layout) = layouts.records().find(|row| row.record == carrier) {
                    let fields: Vec<terminal_psi::NativeLayoutFieldIdentity> = layouts
                        .fields(carrier_layout)
                        .map_err(|_| {
                            refuse(
                                entry,
                                Construct::Machine,
                                Unserved::Declaration(
                                    "opaque carrier lost its native layout fields",
                                ),
                            )
                        })?
                        .iter()
                        .zip(remapped_record_fields.iter().copied())
                        .map(|(source_field, remapped_id)| {
                            terminal_psi::NativeLayoutFieldIdentity {
                                field: remapped_id,
                                declaration_identity: source_field.declaration_identity,
                            }
                        })
                        .collect();
                    let realizations: Vec<terminal_psi::NativeLayoutRealization> = layouts
                        .realizations(carrier_layout)
                        .map_err(|_| {
                            refuse(
                                entry,
                                Construct::Machine,
                                Unserved::Declaration(
                                    "opaque carrier lost its native layout realizations",
                                ),
                            )
                        })?
                        .to_vec();
                    Some((
                        carrier_layout.data_identity,
                        carrier_layout.policy_identity,
                        carrier_layout.semantic_identity,
                        fields,
                        realizations,
                    ))
                } else {
                    None
                }
            };
            if let Some((data_identity, policy_identity, semantic_identity, fields, realizations)) =
                carrier_native_layout
            {
                elaboration.module.layouts.native_layouts.insert(
                    opaque,
                    data_identity,
                    policy_identity,
                    semantic_identity,
                    fields,
                    realizations,
                );
            }
            elaboration.module.types.opaque_representations.push(
                terminal_psi::TerminalOpaqueRepresentation {
                    opaque,
                    carrier,
                    opaque_storage_identity,
                    carrier_storage_identity,
                    application,
                },
            );
        }
    }
    // Opaque records acquire their carrier fields after ordinary records
    // have been laid out. Their original type IDs can precede later records.
    // Repack only out-of-order catalogs, retaining every field and target row.
    let layouts = &mut elaboration.module.layouts.native_layouts;
    if !layouts.records().is_sorted_by_key(|layout| layout.record) {
        let mut records: Vec<_> = layouts.records().collect();
        records.sort_unstable_by_key(|layout| layout.record);
        let mut ordered = terminal_psi::NativeLayoutCatalog::default();
        let invalid = |_| {
            refuse(
                entry,
                Construct::Machine,
                Unserved::Declaration("opaque representation has stale native layout storage"),
            )
        };
        for layout in records {
            ordered.insert(
                layout.record,
                layout.data_identity,
                layout.policy_identity,
                layout.semantic_identity,
                layouts.fields(layout).map_err(invalid)?.iter().cloned(),
                layouts
                    .realizations(layout)
                    .map_err(invalid)?
                    .iter()
                    .cloned(),
            );
        }
        *layouts = ordered;
    }
    for group in context.finite_contracts.chunk_by(|a, b| a.0 == b.0) {
        let record = group[0].0;
        let declarations = &mut elaboration.module.types.structural_types;
        let missing = || {
            refuse(
                entry,
                Construct::Machine,
                Unserved::Declaration("missing finite callable family record"),
            )
        };
        let index = declarations
            .binary_search_by_key(&record, |declaration| declaration.id)
            .map_err(|_| missing())?;
        let terminal_psi::StructuralTypeShape::Record { storage, .. } =
            &mut declarations[index].shape
        else {
            return Err(missing());
        };
        if *storage != terminal_psi::StructuralRecordStorage::Packed {
            return Err(missing());
        }
        *storage = terminal_psi::StructuralRecordStorage::FiniteFamily;
    }
    for layout_row in &context.layout_storage_records {
        let mut matching_entries: Vec<_> = context
            .prepared
            .fixed_layouts
            .iter()
            .filter(|entry| {
                entry.value_symbol_id == layout_row.value_symbol_id
                    && entry.policy_symbol_id == layout_row.policy_symbol_id
                    && entry.policy_const_args.as_slice() == layout_row.policy_const_args.as_ref()
            })
            .collect();
        // On an executable product, uncalled primary-file helpers lowered only for
        // source checking may carry undemanded layouts; do not attach an unclosed
        // `TargetLayoutApplication` that target realization would reject. On a
        // declaration product (entryless library), emit a pending application with
        // empty `target_inputs` and `realizations`.
        if matching_entries.is_empty() && !is_declaration_product {
            continue;
        }
        // Terminal Psi wire validation and `admit_target_layouts` binary search
        // require `target_inputs` and `realizations` in strictly increasing
        // target-profile order.
        matching_entries.sort_by(|left, right| left.target_name.cmp(&right.target_name));
        matching_entries.dedup_by(|left, right| left.target_name == right.target_name);
        let app_id = terminal_psi::LayoutApplicationId(
            (elaboration.module.layouts.target_layout_applications.len() + 1) as u32,
        );
        let (policy_name, plan_name) = if let Some(first) = matching_entries.first() {
            (first.policy_identity.clone(), first.plan_identity.clone())
        } else {
            let alias = context
                .item_for_symbol(layout_row.policy_symbol_id)
                .and_then(|item| {
                    let syntax_trees::item::Item::Conformance(conformance) =
                        context.syntax.items.item(item)
                    else {
                        return None;
                    };
                    conformance
                        .alias
                        .as_ref()
                        .map(|id| id.as_str(context.syntax).to_owned())
                })
                .unwrap_or_else(|| format!("policy@{}", layout_row.policy_symbol_id));
            let plan = format!("{alias}::plan");
            (alias.into_boxed_str(), plan.into_boxed_str())
        };
        let mut identities = std::mem::take(&mut elaboration.module.identities).into_builder();
        let policy_identity = identities.intern(&policy_name);
        let plan_identity = identities.intern(&plan_name);
        elaboration.module.identities = identities.build();
        let mut target_inputs = Vec::with_capacity(matching_entries.len());
        let mut realizations = Vec::with_capacity(matching_entries.len());
        for entry in &matching_entries {
            let target: std::sync::Arc<str> = entry.target_name.as_ref().into();
            target_inputs.push(terminal_psi::TargetLayoutInput {
                target: std::sync::Arc::clone(&target),
                pointer_size: entry.pointer_size,
                pointer_alignment: entry.pointer_alignment,
                case_tag_size: entry.case_tag_size,
                case_tag_alignment: entry.case_tag_alignment,
                little_endian: entry.little_endian,
            });
            let mut schema_fields = Vec::with_capacity(entry.schema_fields.len());
            for sf in &entry.schema_fields {
                let Some(&(record_field, schema_field)) =
                    layout_row.field_pairs.get(sf.declaration_position as usize)
                else {
                    continue;
                };
                let kind = match sf.kind {
                    typed_trees::PlanLaidSchemaFieldKind::Scalar => {
                        terminal_psi::TargetLayoutSchemaFieldKind::Scalar
                    }
                    typed_trees::PlanLaidSchemaFieldKind::Nested => {
                        terminal_psi::TargetLayoutSchemaFieldKind::Nested
                    }
                    typed_trees::PlanLaidSchemaFieldKind::Repeated => {
                        terminal_psi::TargetLayoutSchemaFieldKind::Repeated
                    }
                };
                let layout_source = match sf.layout_source {
                    typed_trees::PlanLaidFieldLayoutSource::Default => {
                        terminal_psi::TargetLayoutFieldLayoutSource::Default
                    }
                    typed_trees::PlanLaidFieldLayoutSource::Scalar => {
                        terminal_psi::TargetLayoutFieldLayoutSource::Scalar
                    }
                    typed_trees::PlanLaidFieldLayoutSource::Explicit => {
                        terminal_psi::TargetLayoutFieldLayoutSource::Explicit
                    }
                };
                schema_fields.push(terminal_psi::TargetLayoutSchemaField {
                    record_field,
                    schema_field,
                    key: sf.key,
                    identity: sf.identity,
                    byte_size: sf.byte_size,
                    byte_alignment: sf.byte_alignment,
                    kind,
                    layout_source,
                });
            }
            let mut fields: Vec<_> = entry
                .field_storages
                .iter()
                .filter_map(|fp| {
                    let &(record_field, _) = layout_row
                        .field_pairs
                        .get(fp.declaration_position as usize)?;
                    Some(terminal_psi::TargetLayoutFieldStorage {
                        field: record_field,
                        storage: fp.storage.clone(),
                    })
                })
                .collect();
            let tagged = entry.tagged.as_ref().map(|prepared_tagged| {
                let mut sum_cases = Vec::with_capacity(prepared_tagged.cases.len());
                for prepared_case in &prepared_tagged.cases {
                    let Some(case_pair) = layout_row.case_pairs.get(prepared_case.ordinal as usize)
                    else {
                        continue;
                    };
                    let mut case_schema_fields = Vec::with_capacity(prepared_case.fields.len());
                    for sf in &prepared_case.fields {
                        let Some(&(record_field, schema_field)) = case_pair
                            .payload_field_pairs
                            .get(sf.declaration_position as usize)
                        else {
                            continue;
                        };
                        let kind = match sf.kind {
                            typed_trees::PlanLaidSchemaFieldKind::Scalar => {
                                terminal_psi::TargetLayoutSchemaFieldKind::Scalar
                            }
                            typed_trees::PlanLaidSchemaFieldKind::Nested => {
                                terminal_psi::TargetLayoutSchemaFieldKind::Nested
                            }
                            typed_trees::PlanLaidSchemaFieldKind::Repeated => {
                                terminal_psi::TargetLayoutSchemaFieldKind::Repeated
                            }
                        };
                        let layout_source = match sf.layout_source {
                            typed_trees::PlanLaidFieldLayoutSource::Default => {
                                terminal_psi::TargetLayoutFieldLayoutSource::Default
                            }
                            typed_trees::PlanLaidFieldLayoutSource::Scalar => {
                                terminal_psi::TargetLayoutFieldLayoutSource::Scalar
                            }
                            typed_trees::PlanLaidFieldLayoutSource::Explicit => {
                                terminal_psi::TargetLayoutFieldLayoutSource::Explicit
                            }
                        };
                        case_schema_fields.push(terminal_psi::TargetLayoutSchemaField {
                            record_field,
                            schema_field,
                            key: sf.key,
                            identity: sf.identity,
                            byte_size: sf.byte_size,
                            byte_alignment: sf.byte_alignment,
                            kind,
                            layout_source,
                        });
                    }
                    for fp in &prepared_case.field_storages {
                        if let Some(&(record_field, _)) = case_pair
                            .payload_field_pairs
                            .get(fp.declaration_position as usize)
                        {
                            fields.push(terminal_psi::TargetLayoutFieldStorage {
                                field: record_field,
                                storage: fp.storage.clone(),
                            });
                        }
                    }
                    sum_cases.push(terminal_psi::TargetSumCase {
                        record_case: case_pair.record_case,
                        schema_case: case_pair.schema_case,
                        key: prepared_case.key,
                        identity: prepared_case.identity,
                        ordinal: prepared_case.ordinal,
                        tag: prepared_case.tag,
                        fields: case_schema_fields,
                        retired_payload_identities: prepared_case
                            .retired_payload_identities
                            .clone(),
                    });
                }
                terminal_psi::TargetTaggedLayout {
                    tag_byte_offset: prepared_tagged.tag_byte_offset,
                    tag_byte_size: prepared_tagged.tag_byte_size,
                    cases: sum_cases,
                }
            });
            fields.sort_unstable_by_key(|field_entry| field_entry.field);
            let mut overlay_members: Vec<_> = entry
                .overlay_members
                .iter()
                .filter_map(|&(field_position, group)| {
                    let &(record_field, _) = layout_row.field_pairs.get(field_position as usize)?;
                    Some(terminal_psi::TargetOverlayMember {
                        field: record_field,
                        group,
                    })
                })
                .collect();
            overlay_members.sort_unstable_by_key(|member| member.field);
            realizations.push(terminal_psi::TargetLayoutRealization {
                schema_argument: terminal_psi::TargetLayoutSchemaArgument {
                    // ABI 4 = plain record, ABI 5 = tagged sum, ABI 6 = overlay record.
                    abi_version: if tagged.is_some() {
                        5
                    } else if !overlay_members.is_empty() {
                        6
                    } else {
                        4
                    },
                    fields: schema_fields,
                    retired_field_identities: entry.retired_field_identities.clone(),
                },
                target,
                pointer_size: entry.pointer_size,
                pointer_alignment: entry.pointer_alignment,
                case_tag_size: entry.case_tag_size,
                case_tag_alignment: entry.case_tag_alignment,
                little_endian: entry.little_endian,
                storage: semantic_vocabulary::AuthoredRecordStorage {
                    byte_size: entry.byte_size,
                    byte_alignment: entry.byte_alignment,
                },
                fields,
                tagged,
                overlay_members,
            });
        }
        let all_tagged = !realizations.is_empty()
            && realizations
                .iter()
                .all(|realization| realization.tagged.is_some());
        let declarations = &mut elaboration.module.types.structural_types;
        let attached = if let Ok(index) =
            declarations.binary_search_by_key(&layout_row.record_id, |declaration| declaration.id)
        {
            match &mut declarations[index].shape {
                terminal_psi::StructuralTypeShape::Record { storage, .. }
                    if *storage == terminal_psi::StructuralRecordStorage::Packed =>
                {
                    *storage = terminal_psi::StructuralRecordStorage::TargetLayout(app_id);
                    Some(declarations[index].identity)
                }
                terminal_psi::StructuralTypeShape::Sum { cases } if all_tagged => {
                    let cases = std::mem::take(cases);
                    declarations[index].shape = terminal_psi::StructuralTypeShape::TargetSum {
                        storage: terminal_psi::StructuralSumStorage::Target(app_id),
                        fields: Vec::new(),
                        cases,
                    };
                    Some(declarations[index].identity)
                }
                terminal_psi::StructuralTypeShape::Mixed { fields, cases } if all_tagged => {
                    let fields = std::mem::take(fields);
                    let cases = std::mem::take(cases);
                    declarations[index].shape = terminal_psi::StructuralTypeShape::TargetSum {
                        storage: terminal_psi::StructuralSumStorage::Target(app_id),
                        fields,
                        cases,
                    };
                    Some(declarations[index].identity)
                }
                _ => None,
            }
        } else {
            None
        };
        if let Some(data_identity) = attached {
            if all_tagged
                && let Ok(schema_index) = declarations
                    .binary_search_by_key(&layout_row.schema_record_id, |declaration| {
                        declaration.id
                    })
                && let Ok(record_index) = declarations
                    .binary_search_by_key(&layout_row.record_id, |declaration| declaration.id)
            {
                let schema_case_identities: Vec<(
                    terminal_psi::TerminalIdentityIndex,
                    Vec<terminal_psi::TerminalIdentityIndex>,
                )> = declarations[schema_index]
                    .shape
                    .sum_members()
                    .map(|(_, cases)| {
                        cases
                            .iter()
                            .map(|case| {
                                (
                                    case.declaration_identity,
                                    case.fields
                                        .iter()
                                        .map(|field| field.declaration_identity)
                                        .collect(),
                                )
                            })
                            .collect()
                    })
                    .unwrap_or_default();
                if let terminal_psi::StructuralTypeShape::TargetSum { cases, .. } =
                    &mut declarations[record_index].shape
                {
                    for (case, (case_ident, field_idents)) in
                        cases.iter_mut().zip(&schema_case_identities)
                    {
                        case.declaration_identity = *case_ident;
                        for (field, field_ident) in case.fields.iter_mut().zip(field_idents) {
                            field.declaration_identity = *field_ident;
                        }
                    }
                }
            }
            let native_realizations: Vec<_> = target_inputs
                .iter()
                .zip(&realizations)
                .map(
                    |(target_input, realization)| terminal_psi::NativeLayoutRealization {
                        target: Some(target_input.clone()),
                        report: layout_plans::NativeLayoutPlanReport {
                            layout: layout_plans::LayoutPlanReport {
                                schema_report_fingerprint: 0,
                                entries: Vec::new(),
                                offsets: None,
                                size: Some(realization.storage.byte_size),
                                align: realization.storage.byte_alignment,
                            },
                            private_callback_demands: Vec::new(),
                        },
                    },
                )
                .collect();
            elaboration.module.layouts.native_layouts.set_target_layout(
                layout_row.record_id,
                data_identity,
                policy_identity,
                data_identity,
                native_realizations,
            );
            elaboration.module.layouts.target_layout_applications.push(
                terminal_psi::TargetLayoutApplication {
                    id: app_id,
                    record: layout_row.record_id,
                    schema: layout_row.schema_record_id,
                    policy_identity,
                    plan_identity,
                    target_inputs,
                    realizations,
                },
            );
        }
    }
    for (record, _) in context.records.iter() {
        if let Some(owner) = context
            .record_metadata_for(record)
            .and_then(|metadata| metadata.owner)
            && let Some(handle) = context.item_for_symbol(owner.raw())
            && let syntax_trees::item::Item::Data(definition) = context.syntax.items.item(handle)
        {
            elaboration
                .record_spans
                .push((record, definition.name.source_span()));
            if publication == terminal_codec::TerminalPublication::Invocation
                && context.record_for_symbol(owner.raw()) == Some(record)
            {
                elaboration
                    .build_record_names
                    .push((record, Box::from(definition.name.as_str(context.syntax))));
            }
        }
    }
    elaboration.data_type_requires_origins =
        std::mem::take(&mut context.data_type_requires_origins);
    if publication == terminal_codec::TerminalPublication::Invocation {
        elaboration.build_protocol_boundaries = std::mem::take(&mut context.build_protocols);
        elaboration.build_request_boundaries = context
            .build_requests
            .iter()
            .map(|&(boundary, _, operation)| (boundary, operation))
            .collect();
    }
    if !context.indexed.theorems.is_empty() {
        // Associate a kernel law only with the very contract from which it
        // was built. A routed contract can have different premises or goals.
        for machine in &elaboration.module.machines {
            let id = machine.id;
            context
                .machine_plans
                .get(id.get() as usize - 1)
                .filter(|plan| plan.machine_id == id)
                .ok_or_else(|| {
                    refuse(
                        id,
                        Construct::Machine,
                        Unserved::Machine("missing source plan for indexed law"),
                    )
                })?;
            elaboration.machines.push(indexed::machine_symbol(id));
            if let Some((_, _, _, theorem)) =
                context.indexed.theorems.iter().find(|row| row.0 == id)
            {
                let tables = elaboration.tables.machines.get_mut(id).ok_or_else(|| {
                    refuse(
                        id,
                        Construct::Machine,
                        Unserved::Machine("missing induction tables"),
                    )
                })?;
                tables.has_body_law_contract = machine.contract.requires.is_empty()
                    && machine.contract.source_checked_requires.is_empty()
                    && machine.contract.membership_requires.is_empty()
                    && machine
                        .contract
                        .ensures
                        .iter()
                        .map(|clause| &clause.proposition)
                        .eq(&theorem.ensures);
            }
        }
    }
    Ok(activation_steps)
}
