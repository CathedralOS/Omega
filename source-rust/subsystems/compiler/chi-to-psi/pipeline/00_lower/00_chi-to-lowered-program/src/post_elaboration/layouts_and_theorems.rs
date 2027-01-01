// Post-emission activation steps, specialized/disambiguated boundaries,
// opaque representations, target layouts, and indexed theorem laws.

use super::*;

pub(super) fn publish_layouts_and_theorems(
    detached: &mut DetachedSideTableContext,
    pre: &mut PreExtractedPostElaboration,
    entry: MachineId,
    publication: terminal_codec::TerminalPublication,
    elaboration: &mut Elaboration,
) -> Checked<Vec<(semantic_vocabulary::BoundaryMachineId, MachineId)>> {
    let activation_steps = activation_publish::publish(
        &detached.activation_applications,
        &pre.activation,
        &mut elaboration.module,
    )
    .map_err(|reason| Unserved::Machine(reason).at_machine(entry))?;
    for &(boundary_id, worker_id) in &pre.task_runtime_workers {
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
            .find(|boundary| boundary.id == boundary_id)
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
    delegated_boundaries::finalize_delegated_boundaries(
        &detached.delegated_boundaries,
        &pre.delegated_boundary_workers,
        &mut elaboration.module,
    );
    if !detached.disambiguated_boundaries.is_empty() {
        use application_identity::conformance_identity::{
            MachineOperandSelectionIdentity, requirement_application_commitment,
        };
        use terminal_psi::{CheckedBoundaryExecution, CheckedMachineSpecialization};
        let mut identities = std::mem::take(&mut elaboration.module.identities).into_builder();
        for (boundary_id, base_callable) in &detached.disambiguated_boundaries {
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
    detached.populate_elaboration_boundary_diagnostics(elaboration);
    if !detached.layout_observations.is_empty() {
        let u64_scalar = semantic_vocabulary::ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .expect("u64"),
        );
        for (index, entry_row) in detached.layout_observations.iter().enumerate() {
            let expected_id = u64::try_from(index + 1)
                .ok()
                .and_then(semantic_vocabulary::ScalarApplicationId::new)
                .ok_or_else(|| {
                    Unserved::Declaration("scalar application identity overflow").at_machine(entry)
                })?;
            let app = match *entry_row {
                ScalarAppEntry::LayoutObservation(subject, measurement) => {
                    terminal_psi::ScalarApplication::LayoutObservation {
                        subject,
                        measurement,
                        semantics_version: terminal_psi::LayoutMeasurement::SEMANTICS_VERSION,
                        scalar_type: u64_scalar,
                    }
                }
                ScalarAppEntry::Evaluate(machine_id)
                | ScalarAppEntry::UnboundExtent(machine_id) => {
                    terminal_psi::ScalarApplication::Evaluate {
                        entry: terminal_psi::TargetMachineCallable::Machine(machine_id),
                        scalar_type: u64_scalar,
                    }
                }
            };
            let inserted = elaboration.module.scalars.scalar_applications.insert(app);
            if inserted != Ok(expected_id) {
                return Err(Unserved::Declaration(
                    "layout observation application identity mismatch",
                )
                .at_machine(entry));
            }
        }
    }
    if !detached.opaque_representations.is_empty() {
        let mut pairs = std::mem::take(&mut detached.opaque_representations);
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
                    Unserved::Declaration("opaque representation lost its carrier storage")
                        .at_machine(entry)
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
                terminal_psi::StructuralTypeShape::Opaque
                | terminal_psi::StructuralTypeShape::BorrowingOpaque { .. }
                | terminal_psi::StructuralTypeShape::Reference { .. }
                | terminal_psi::StructuralTypeShape::PrimitiveScalar(_)
                | terminal_psi::StructuralTypeShape::ByteSequence(_)
                | terminal_psi::StructuralTypeShape::ElementView { .. }
                | terminal_psi::StructuralTypeShape::FixedArray { .. }
                | terminal_psi::StructuralTypeShape::TargetSum { .. }
                | terminal_psi::StructuralTypeShape::AtomicCell(_)
                | terminal_psi::StructuralTypeShape::TypeParameter => {}
            }
            let opaque_index = elaboration
                .module
                .types
                .structural_types
                .binary_search_by_key(&opaque, |row| row.id)
                .map_err(|_| {
                    Unserved::Declaration("opaque representation lost its opaque storage")
                        .at_machine(entry)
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
                            Unserved::Declaration("opaque carrier lost its native layout fields")
                                .at_machine(entry)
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
                            Unserved::Declaration(
                                "opaque carrier lost its native layout realizations",
                            )
                            .at_machine(entry)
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
            Unserved::Declaration("opaque representation has stale native layout storage")
                .at_machine(entry)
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
    for group in detached
        .finite_contracts
        .chunk_by(|left_contract, right_contract| left_contract.0 == right_contract.0)
    {
        let record = group[0].0;
        let declarations = &mut elaboration.module.types.structural_types;
        let missing =
            || Unserved::Declaration("missing finite callable family record").at_machine(entry);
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
    for (layout_row, extracted_layout) in detached
        .layout_storage_records
        .iter()
        .zip(pre.layout_applications.iter_mut())
    {
        let Some(extracted) = extracted_layout.take() else {
            continue;
        };
        let app_id = terminal_psi::LayoutApplicationId(
            (elaboration.module.layouts.target_layout_applications.len() + 1) as u32,
        );
        let mut identities = std::mem::take(&mut elaboration.module.identities).into_builder();
        let policy_identity = identities.intern(&extracted.policy_name);
        let plan_identity = identities.intern(&extracted.plan_name);
        elaboration.module.identities = identities.build();
        let target_inputs = extracted.target_inputs;
        let realizations = extracted.realizations;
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
            let semantic = elaboration
                .module
                .identities
                .text(data_identity)
                .ok_or_else(|| {
                    Unserved::Declaration("missing layout data identity").at_machine(entry)
                })?;
            let native_realizations: Vec<_> = target_inputs
                .iter()
                .zip(&realizations)
                .zip(extracted.destinations)
                .map(|((target_input, realization), source)| {
                    Ok(terminal_psi::NativeLayoutRealization {
                        target: Some(target_input.clone()),
                        report: layout_plans::NativeLayoutPlanReport {
                            layout: layout_plans::LayoutPlanReport {
                                schema_report_fingerprint: 0,
                                entries: Vec::new(),
                                offsets: None,
                                size: Some(realization.storage.byte_size),
                                align: realization.storage.byte_alignment,
                            },
                            private_callback_demands: private_destinations::demands(
                                source,
                                semantic,
                                &extracted.policy_name,
                            ),
                        },
                    })
                })
                .collect::<Checked<Vec<_>>>()?;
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
    if !pre.interrupts.selections.is_empty() {
        private_destinations::bind_paths(&mut elaboration.module)
            .map_err(|reason| Unserved::Declaration(reason).at_machine(entry))?;
    }
    elaboration.record_spans = std::mem::take(&mut pre.record_spans);
    elaboration.build_record_names = std::mem::take(&mut pre.build_record_names);
    elaboration.data_type_requires_origins =
        std::mem::take(&mut detached.data_type_requires_origins);
    if publication == terminal_codec::TerminalPublication::Invocation {
        elaboration.build_protocol_boundaries = std::mem::take(&mut detached.build_protocols);
        elaboration.build_request_boundaries = detached
            .build_requests
            .iter()
            .map(|&(boundary, _, operation)| (boundary, operation))
            .collect();
    }
    if !detached.indexed.theorems.is_empty() {
        // Associate a kernel law only with the very contract from which it
        // was built. A routed contract can have different premises or goals.
        for machine in &elaboration.module.machines {
            let id = machine.id;
            detached
                .planned_machine_ids
                .get(id.get() as usize - 1)
                .filter(|&&planned_id| planned_id == id)
                .ok_or_else(|| {
                    Unserved::Machine("missing source plan for indexed law").at_machine(id)
                })?;
            elaboration.machines.push(indexed_machine_symbol(id));
            if let Some((_, _, _, theorem)) =
                detached.indexed.theorems.iter().find(|row| row.0 == id)
            {
                let tables =
                    elaboration.tables.machines.get_mut(id).ok_or_else(|| {
                        Unserved::Machine("missing induction tables").at_machine(id)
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
