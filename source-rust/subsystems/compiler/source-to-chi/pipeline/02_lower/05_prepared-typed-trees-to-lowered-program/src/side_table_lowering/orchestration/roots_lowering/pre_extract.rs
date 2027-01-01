// Pre-extraction of all remaining frontend-dependent metadata at the end of
// Stage 05a (`extract_side_table_bodies`), BEFORE `SideTableContext::into_detached`.
//
// Once this runs, `finish_extracted_side_table_bodies` (the Chi -> Psi lowering
// & post-elaboration handoff) consumes zero `SyntaxTrees`, `DenseSyntaxIndex`,
// `ResolvedSideTable`, `TypedSideTable`, or `PreparedSideTable` references.

use super::*;
use semantic_vocabulary::{
    BoundaryMachineId, MachineId, PackageKeyIdentity, ServiceId, StructuralTypeId,
};
use std::sync::Arc;
use terminal_check_tables::Checked;

pub(super) struct PreExtractedLayoutApplication {
    pub(super) policy_name: Box<str>,
    pub(super) plan_name: Box<str>,
    pub(super) target_inputs: Vec<terminal_psi::TargetLayoutInput>,
    pub(super) realizations: Vec<terminal_psi::TargetLayoutRealization>,
}

pub(super) struct PreExtractedMachineEnvelopeMeta {
    pub(super) eligible_private_decl: bool,
    pub(super) open_conformance_error: bool,
    pub(super) infer_entries: bool,
    pub(super) infer_parameters: bool,
    pub(super) authored_invocations: Option<Checked<Vec<terminal_psi::TerminalCallableInvocation>>>,
}

pub(super) struct PreExtractedServiceDecl {
    pub(super) name: Box<str>,
    pub(super) revision_opt: Option<[u8; 32]>,
    pub(super) parents: Vec<ServiceId>,
    pub(super) parent_names: Vec<Box<str>>,
    pub(super) package_owner: Option<PackageKeyIdentity>,
    pub(super) core_revision: Option<[u8; 32]>,
    pub(super) build_companion: bool,
}

pub(super) struct PreExtractedProviderRoots {
    pub(super) has_entry_specialization: bool,
    pub(super) extra_root_machines: Vec<(u32, MachineId)>,
    pub(super) policy_machines: Vec<(
        u32,
        MachineId,
        Option<terminal_check_tables::program::CallingOrigin>,
    )>,
    pub(super) machine_sources: arena::IdTable<MachineId, Option<source_text::SourceId>>,
    pub(super) boundary_sources: Vec<(BoundaryMachineId, source_text::SourceId)>,
    pub(super) conformance_members: Vec<SideTableLoweredConformanceMember>,
    pub(super) specialized_boundary_operands: Vec<(
        BoundaryMachineId,
        Vec<(semantic_vocabulary::CallingOperandKind, Arc<str>)>,
    )>,
    pub(super) native_callbacks: Vec<context::LoweredNativeCallback>,
    pub(super) private_helpers: Vec<MachineId>,
    pub(super) indexed_helpers: Vec<IndexedHelper>,
}

pub(super) struct PreExtractedPostElaboration {
    pub(super) activation: activation::PreExtractedActivation,
    pub(super) task_runtime_workers: Vec<(BoundaryMachineId, MachineId)>,
    pub(super) delegated_boundary_workers: Vec<Vec<Option<MachineId>>>,
    pub(super) layout_applications: Vec<Option<PreExtractedLayoutApplication>>,
    pub(super) record_spans: Vec<(StructuralTypeId, source_text::SourceSpan)>,
    pub(super) build_record_names: Vec<(StructuralTypeId, Box<str>)>,
    pub(super) inferred_service_machines: arena::IdSet<MachineId>,
    pub(super) machine_envelopes_meta: arena::IdTable<MachineId, PreExtractedMachineEnvelopeMeta>,
    pub(super) callback_plan_candidates: Vec<CallbackPlan>,
    pub(super) service_decls: Vec<Option<PreExtractedServiceDecl>>,
    pub(super) conformers: Vec<access::PreExtractedConformer>,
    pub(super) views: views::PreExtractedViews,
    pub(super) provider_roots: PreExtractedProviderRoots,
    pub(super) post_storage_sources: post_storage::PreExtractedPostStorageSources,
}

pub(super) fn pre_extract_post_elaboration(
    context: &mut context::SideTableContext<'_>,
    signatures: &arena::IdTable<MachineId, crate::body::Signature>,
    input: SideTableLoweringInput<'_>,
    sources: Option<&source_symbol_table::source_inputs::SourceMap>,
    selections: &SideTableRootSelections<'_>,
    entry: MachineId,
    is_declaration_product: bool,
    publication: terminal_codec::TerminalPublication,
) -> Checked<PreExtractedPostElaboration> {
    let activation = activation::pre_extract(context);

    let mut task_runtime_workers = Vec::new();
    for method in &context.specialized_boundary_methods {
        let is_core_task_start = context
            .item_for_symbol(method.requirement.owner.raw())
            .is_some_and(|item| match context.syntax.items.item(item) {
                syntax_trees::item::Item::Trait(trait_def)
                    if context.sources.and_then(|files| {
                        files.bundled_core_file(trait_def.name.source_span().source_id)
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
        if let Some(worker_id) = context.callback_machine(worker_arg, &method.type_args) {
            task_runtime_workers.push((method.boundary_id, worker_id));
        }
    }

    let delegated_boundary_workers = contracts::pre_extract_delegated_boundaries(context);

    let mut layout_applications = Vec::with_capacity(context.layout_storage_records.len());
    for layout_row in &context.layout_storage_records {
        let mut matching_entries: Vec<_> = context
            .prepared
            .fixed_layouts
            .iter()
            .filter(|entry_item| {
                entry_item.value_symbol_id == layout_row.value_symbol_id
                    && entry_item.policy_symbol_id == layout_row.policy_symbol_id
                    && entry_item.policy_const_args.as_slice()
                        == layout_row.policy_const_args.as_ref()
            })
            .collect();
        if matching_entries.is_empty() && !is_declaration_product {
            layout_applications.push(None);
            continue;
        }
        matching_entries.sort_by(|left, right| left.target_name.cmp(&right.target_name));
        matching_entries.dedup_by(|left, right| left.target_name == right.target_name);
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
        let mut target_inputs = Vec::with_capacity(matching_entries.len());
        let mut realizations = Vec::with_capacity(matching_entries.len());
        for layout_entry in &matching_entries {
            let target: Arc<str> = layout_entry.target_name.as_ref().into();
            target_inputs.push(terminal_psi::TargetLayoutInput {
                target: Arc::clone(&target),
                pointer_size: layout_entry.pointer_size,
                pointer_alignment: layout_entry.pointer_alignment,
                case_tag_size: layout_entry.case_tag_size,
                case_tag_alignment: layout_entry.case_tag_alignment,
                little_endian: layout_entry.little_endian,
            });
            let mut schema_fields = Vec::with_capacity(layout_entry.schema_fields.len());
            for sf in &layout_entry.schema_fields {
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
            let mut fields: Vec<_> = layout_entry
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
            let tagged = layout_entry.tagged.as_ref().map(|prepared_tagged| {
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
            let mut overlay_members: Vec<_> = layout_entry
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
                    abi_version: if tagged.is_some() {
                        5
                    } else if !overlay_members.is_empty() {
                        6
                    } else {
                        4
                    },
                    fields: schema_fields,
                    retired_field_identities: layout_entry.retired_field_identities.clone(),
                },
                target,
                pointer_size: layout_entry.pointer_size,
                pointer_alignment: layout_entry.pointer_alignment,
                case_tag_size: layout_entry.case_tag_size,
                case_tag_alignment: layout_entry.case_tag_alignment,
                little_endian: layout_entry.little_endian,
                storage: semantic_vocabulary::AuthoredRecordStorage {
                    byte_size: layout_entry.byte_size,
                    byte_alignment: layout_entry.byte_alignment,
                },
                fields,
                tagged,
                overlay_members,
            });
        }
        layout_applications.push(Some(PreExtractedLayoutApplication {
            policy_name,
            plan_name,
            target_inputs,
            realizations,
        }));
    }

    let mut record_spans = Vec::new();
    let mut build_record_names = Vec::new();
    for (record, _) in context.records.iter() {
        if let Some(owner) = context
            .record_metadata_for(record)
            .and_then(|metadata| metadata.owner)
            && let Some(handle) = context.item_for_symbol(owner.raw())
            && let syntax_trees::item::Item::Data(definition) = context.syntax.items.item(handle)
        {
            record_spans.push((record, definition.name.source_span()));
            if publication == terminal_codec::TerminalPublication::Invocation
                && context.record_for_symbol(owner.raw()) == Some(record)
            {
                build_record_names
                    .push((record, Box::from(definition.name.as_str(context.syntax))));
            }
        }
    }

    let mut planned_conformance_items: arena::FlatFnvMap<(u32, u32), ()> = arena::FlatFnvMap::new();
    let mut inferred_service_machines = arena::IdSet::new();
    for plan in &context.machine_plans {
        if let Some(conf_item) = plan.source.conformance() {
            planned_conformance_items.insert((conf_item.arena_index(), conf_item.generation()), ());
        }
        if matches!(plan.source, context::MachineSource::Item(_))
            && let Some(decl) = context.machine_decl(plan.source)
            && !decl.bodyless
            && !decl.boundary
            && decl.service_reaches.is_empty()
            && decl.service_reach_keyword_source_spans.is_empty()
        {
            inferred_service_machines.insert(plan.machine_id);
        }
    }

    let mut machine_envelopes_meta: arena::IdTable<MachineId, PreExtractedMachineEnvelopeMeta> =
        arena::IdTable::default();
    for (machine_id, signature) in signatures.iter() {
        let mut eligible_private_decl = false;
        let mut open_conformance_error = false;
        let mut infer_entries = false;
        let mut infer_parameters = false;
        let mut authored_invocations = None;
        if let Some(plan) = context.machine_plan(machine_id).copied()
            && let Some(machine_decl) = context.machine_decl(plan.source)
        {
            eligible_private_decl = !machine_decl.is_public
                && !machine_decl.bodyless
                && !machine_decl.boundary
                && machine_decl.terminates_guarantee;
            if !machine_decl.service_reach_keyword_source_spans.is_empty() {
                open_conformance_error = context
                    .syntax
                    .items
                    .type_parameters(machine_decl.type_parameters)
                    .iter()
                    .enumerate()
                    .any(|(ordinal, param)| {
                        let syntax_trees::item::TypeParameterKind::Const { type_reference } =
                            param.kind
                        else {
                            return false;
                        };
                        if !type_reference.is_valid() {
                            return false;
                        }
                        let Some(owner) = context
                            .resolved
                            .type_symbol(context.dense_index, type_reference)
                        else {
                            return false;
                        };
                        let Some(trait_handle) = context.item_for_symbol(owner.raw()) else {
                            return false;
                        };
                        let syntax_trees::item::Item::Trait(trait_def) =
                            context.syntax.items.item(trait_handle)
                        else {
                            return false;
                        };
                        if trait_def.machines.is_empty()
                            && trait_def.parents.is_empty()
                            && trait_def.refines.is_none()
                        {
                            return false;
                        }
                        let Some(&argument) = context.plan_type_args(&plan).get(ordinal) else {
                            return true;
                        };
                        if context.static_machine_source(argument).is_some() {
                            return false;
                        }
                        let Some(item) = context.service_implementation(argument, type_reference)
                        else {
                            return true;
                        };
                        let syntax_trees::item::Item::Conformance(record) =
                            context.syntax.root_item(item)
                        else {
                            return true;
                        };
                        let conf_symbol = context
                            .resolved
                            .item_symbol(context.dense_index, item)
                            .map(symbol_resolved_trees::side_table::SymbolId::raw);
                        let has_planned_member = planned_conformance_items
                            .contains_key((item.arena_index(), item.generation()))
                            || conf_symbol.is_some_and(|conf_sym| {
                                context
                                    .syntax
                                    .items
                                    .conformance_members(record.members)
                                    .iter()
                                    .enumerate()
                                    .any(|(ord, member)| {
                                        matches!(
                                            member,
                                            syntax_trees::item::ConformanceMember::Selection { .. }
                                        ) && context
                                            .resolved
                                            .conformance_member_symbol(conf_sym, ord)
                                            .and_then(|ms| context.resolved.selected_machine(ms))
                                            .is_some()
                                    })
                            });
                        !record.type_parameters.is_empty()
                            || !context.conformance_satisfies_trait(item, owner)
                            || !has_planned_member
                    });
            }
            infer_entries = machine_decl.invokes.is_empty() && !machine_decl.bodyless;
            infer_parameters = infer_entries
                && !machine_decl.boundary
                && matches!(plan.source, context::MachineSource::Item(_));
            if !machine_decl.invokes.is_empty() {
                let parameters = context
                    .machine_state(plan.source, plan.state_index)
                    .map(|state| state.parameters);
                let invokes = machine_decl.invokes;
                let resolved_invocations = parameters
                    .and_then(|params| context.authored_invocations(invokes, params))
                    .ok_or_else(|| {
                        Unserved::Contract("synchronous service invocation entry in invokes clause")
                            .at_machine(machine_id)
                    })
                    .map(|entries| {
                        let mut list = context
                            .parameter_invocations(&signature.parameters, entries.parameters);
                        list.extend(
                            entries
                                .services
                                .into_iter()
                                .map(terminal_psi::TerminalCallableInvocation::Service),
                        );
                        list
                    });
                authored_invocations = Some(resolved_invocations);
            }
        }
        machine_envelopes_meta.push(PreExtractedMachineEnvelopeMeta {
            eligible_private_decl,
            open_conformance_error,
            infer_entries,
            infer_parameters,
            authored_invocations,
        });
    }

    let callback_plan_candidates =
        callbacks_and_closed_reach::pre_extract_callback_plan_candidates(context);

    // Transitively close and pre-extract every ServiceKey so `publish_services_and_primitives`
    // never needs to intern new ServiceKeys or inspect syntax items.
    context.pre_evaluate_trait_parent_const_args();
    let mut service_decls: Vec<Option<PreExtractedServiceDecl>> = Vec::new();
    let mut service_index = 0usize;
    while service_index < context.service_keys.len() {
        let key = context.service_keys[service_index].clone();
        service_index += 1;
        let extracted = match &key {
            context::ServiceKey::Declaration(owner) => {
                context.item_for_symbol(owner.raw()).and_then(|item| {
                    let syntax_trees::item::Item::Trait(definition) =
                        context.syntax.items.item(item)
                    else {
                        return None;
                    };
                    let name = definition.name.as_str(context.syntax).to_owned();
                    let revision_opt = context.sources.and_then(|files| {
                        core_marker_revision(files, definition.name.source_span().source_id, &name)
                    });
                    let trait_param_names: Vec<&str> = context
                        .syntax
                        .items
                        .type_parameters(definition.type_parameters)
                        .iter()
                        .map(|param| param.name.as_str(context.syntax))
                        .collect();
                    let parent_keys: Vec<_> = context
                        .syntax
                        .type_references
                        .type_reference_handles(definition.parents)
                        .iter()
                        .filter_map(|&parent_ref| {
                            context.parent_service_key(parent_ref, &trait_param_names, &[])
                        })
                        .collect();
                    let package_owner = context
                        .sources
                        .and_then(|files| files.get(definition.name.source_span().source_id))
                        .and_then(|file| file.package_identity);
                    let core_revision = context
                        .sources
                        .and_then(|files| {
                            files.bundled_core_file(definition.name.source_span().source_id)
                        })
                        .and_then(|file| file.core_revision_digest());
                    let build_companion = context.sources.is_some_and(|files| {
                        files
                            .build_companion_file(definition.name.source_span().source_id)
                            .is_some()
                    });
                    let mut parents = Vec::with_capacity(parent_keys.len());
                    let mut parent_names = Vec::new();
                    for (parent_sym, parent_key) in parent_keys {
                        let parent_id = context.intern_service_key(parent_key);
                        parents.push(parent_id);
                        if let Some(parent_item) = context.item_for_symbol(parent_sym.raw())
                            && let syntax_trees::item::Item::Trait(parent_trait) =
                                context.syntax.items.item(parent_item)
                        {
                            parent_names.push(Box::from(parent_trait.name.as_str(context.syntax)));
                        }
                    }
                    parents.sort_unstable();
                    parents.dedup();
                    Some(PreExtractedServiceDecl {
                        name: name.into_boxed_str(),
                        revision_opt: revision_opt.copied(),
                        parents,
                        parent_names,
                        package_owner,
                        core_revision: core_revision.copied(),
                        build_companion,
                    })
                })
            }
            context::ServiceKey::Applied(owner, type_args) => {
                context.item_for_symbol(owner.raw()).and_then(|item| {
                    let syntax_trees::item::Item::Trait(definition) =
                        context.syntax.items.item(item)
                    else {
                        return None;
                    };
                    let base_name = definition.name.as_str(context.syntax);
                    let args_suffix = type_args
                        .iter()
                        .map(|arg| arg.identity_fragment())
                        .collect::<Vec<_>>()
                        .join(",");
                    let name = format!("{base_name}<{args_suffix}>");
                    let trait_param_names: Vec<&str> = context
                        .syntax
                        .items
                        .type_parameters(definition.type_parameters)
                        .iter()
                        .map(|param| param.name.as_str(context.syntax))
                        .collect();
                    let parent_keys: Vec<_> = context
                        .syntax
                        .type_references
                        .type_reference_handles(definition.parents)
                        .iter()
                        .filter_map(|&parent_ref| {
                            context.parent_service_key(parent_ref, &trait_param_names, type_args)
                        })
                        .collect();
                    let package_owner = context
                        .sources
                        .and_then(|files| files.get(definition.name.source_span().source_id))
                        .and_then(|file| file.package_identity);
                    let mut parents = Vec::with_capacity(parent_keys.len());
                    let mut parent_names = Vec::new();
                    for (parent_sym, parent_key) in parent_keys {
                        let parent_id = context.intern_service_key(parent_key);
                        parents.push(parent_id);
                        if let Some(parent_item) = context.item_for_symbol(parent_sym.raw())
                            && let syntax_trees::item::Item::Trait(parent_trait) =
                                context.syntax.items.item(parent_item)
                        {
                            parent_names.push(Box::from(parent_trait.name.as_str(context.syntax)));
                        }
                    }
                    parents.sort_unstable();
                    parents.dedup();
                    Some(PreExtractedServiceDecl {
                        name: name.into_boxed_str(),
                        revision_opt: None,
                        parents,
                        parent_names,
                        package_owner,
                        core_revision: None,
                        build_companion: false,
                    })
                })
            }
            context::ServiceKey::Intrinsic(service) => Some(PreExtractedServiceDecl {
                name: Box::from(service.name()),
                revision_opt: match service {
                    context::IntrinsicService::Declassification => {
                        language_core::bundled_files::BundledFile::CoreSecret
                            .core_revision_digest()
                            .copied()
                    }
                    context::IntrinsicService::MachineControl
                    | context::IntrinsicService::PortIo
                    | context::IntrinsicService::InterruptControl => {
                        language_core::bundled_files::BundledFile::CoreAssembly
                            .core_revision_digest()
                            .copied()
                    }
                },
                parents: Vec::new(),
                parent_names: Vec::new(),
                package_owner: None,
                core_revision: None,
                build_companion: false,
            }),
            context::ServiceKey::Unresolved(_) => None,
        };
        service_decls.push(extracted);
    }

    let conformers = access::pre_extract_conformers(context)?;
    let views = views::pre_extract(context);

    // Pre-extract all provider-roots metadata and finalize `context.lowered_requirements`
    // constants/callbacks before detaching frontend references.
    let extra_root_machines: Vec<(u32, MachineId)> = selections
        .extra_root_symbols
        .iter()
        .copied()
        .filter_map(|symbol_id| {
            let source = context.machine_source_for_symbol(symbol_id)?;
            context
                .plans_for_source(source)
                .find(|plan| plan.state_index == 0)
                .map(|plan| (symbol_id, plan.machine_id))
        })
        .collect();

    let policy_machines: Vec<(
        u32,
        MachineId,
        Option<terminal_check_tables::program::CallingOrigin>,
    )> = selections
        .calling_policy_specs
        .iter()
        .filter_map(|spec| {
            let source = context.machine_source_for_symbol(spec.policy_member_symbol.raw())?;
            let specialized = context.plans_for_source(source).find(|plan| {
                plan.state_index == 0
                    && plan.synthetic_spec.is_some_and(|spec_index| {
                        context
                            .synthetic_conformance_specs
                            .get(spec_index)
                            .is_some_and(|synth| {
                                synth.calling_policy_owner_trait == Some(spec.owner_trait_symbol)
                            })
                    })
            });
            let matched = specialized.or_else(|| {
                context
                    .plans_for_source(source)
                    .find(|plan| plan.state_index == 0)
            })?;
            Some((
                spec.owner_trait_symbol,
                matched.machine_id,
                sources.and_then(|files| spec.origin(files)),
            ))
        })
        .collect();

    let mut machine_sources: arena::IdTable<MachineId, Option<source_text::SourceId>> =
        arena::IdTable::default();
    if sources.is_some() || !extra_root_machines.is_empty() || !policy_machines.is_empty() {
        for plan in &context.machine_plans {
            let source = context
                .machine_decl(plan.source)
                .map(|declaration| declaration.name.source_span().source_id);
            let stored = machine_sources.push(source);
            if stored != plan.machine_id {
                return Err(Unserved::Machine("policy declaration source order").at_machine(entry));
            }
        }
    }
    let boundary_sources: Vec<(BoundaryMachineId, source_text::SourceId)> = context
        .lowered_requirements
        .iter()
        .map(|row| {
            let source_id = context
                .syntax
                .items
                .state_signature(row.requirement.signature)
                .name
                .source_span()
                .source_id;
            (row.boundary, source_id)
        })
        .collect();

    let mut conformance_members: Vec<SideTableLoweredConformanceMember> = context
        .machine_plans
        .iter()
        .filter(|plan| plan.state_index == 0)
        .filter_map(|plan| {
            let conformance_item = plan.source.conformance()?;
            let conformance_symbol = context
                .resolved
                .item_symbol(context.dense_index, conformance_item)?;
            let method_name = context
                .machine_decl(plan.source)?
                .name
                .as_str(context.syntax);
            let requirement = match plan.source {
                context::MachineSource::ConformanceMember { member_index, .. } => context
                    .boundary_requirement_for_member(
                        conformance_item,
                        conformance_symbol.raw(),
                        member_index,
                        method_name,
                    ),
                context::MachineSource::Item(_) | context::MachineSource::TraitDefault { .. } => {
                    context.boundary_requirement(conformance_item, method_name)
                }
            };
            if plan.synthetic_spec.is_some_and(|spec_index| {
                context
                    .synthetic_conformance_specs
                    .get(spec_index)
                    .is_some_and(|spec| !spec.symbolic_const_params.is_empty())
            }) {
                return None;
            }
            let boundary_id = plan.synthetic_spec.and_then(|spec_index| {
                context
                    .synthetic_conformance_specs
                    .get(spec_index)
                    .and_then(|spec| spec.boundary_id)
            });
            Some(SideTableLoweredConformanceMember {
                conformance_symbol_id: conformance_symbol.raw(),
                requirement,
                machine_id: plan.machine_id,
                boundary_id,
            })
        })
        .collect();

    for method in &context.selected_provider_methods {
        let mut added_specialized = false;
        for plan in context.plans_for_source(context::MachineSource::Item(method.implementation)) {
            if plan.state_index == 0
                && let Some(spec_index) = plan.synthetic_spec
                && let Some(spec) = context.synthetic_conformance_specs.get(spec_index)
                && spec.symbolic_const_params.is_empty()
                && let Some(boundary_id) = spec.boundary_id
            {
                conformance_members.push(SideTableLoweredConformanceMember {
                    conformance_symbol_id: method.conformance.raw(),
                    requirement: Some(method.requirement),
                    machine_id: plan.machine_id,
                    boundary_id: Some(boundary_id),
                });
                added_specialized = true;
            }
        }
        if !added_specialized
            && let Some(machine_id) = context.machine_for_item_handle(method.implementation)
        {
            conformance_members.push(SideTableLoweredConformanceMember {
                conformance_symbol_id: method.conformance.raw(),
                requirement: Some(method.requirement),
                machine_id,
                boundary_id: None,
            });
        }
    }

    for sel in context.prepared_provider_selections {
        if sel.member_overrides.is_empty() {
            continue;
        }
        for (method_name, target_sym) in &sel.member_overrides {
            let Some(source) = context.machine_source_for_symbol(*target_sym) else {
                continue;
            };
            let Some(machine_id) = context
                .plans_for_source(source)
                .find_map(|plan| (plan.state_index == 0).then_some(plan.machine_id))
            else {
                continue;
            };
            for method in &sel.methods {
                if method.method_name == *method_name {
                    conformance_members.push(SideTableLoweredConformanceMember {
                        conformance_symbol_id: sel.conformance_symbol_id,
                        requirement: Some(method.requirement),
                        machine_id,
                        boundary_id: None,
                    });
                }
            }
        }
    }

    let specialized_boundary_operands = context
        .specialized_boundary_methods
        .iter()
        .filter_map(|method| {
            let operands = boundary_method_operands(
                &context.typed.type_pool,
                &method.type_args,
                &method.const_overrides,
            )?
            .into_iter()
            .map(|(kind, text)| (kind, Arc::from(text)))
            .collect();
            Some((method.boundary_id, operands))
        })
        .collect();

    let mut native_callbacks = Vec::new();
    let mut inbound_boundary_members: Option<
        arena::FlatFnvMap<
            u32,
            (
                u32,
                syntax_trees::item::ItemHandle,
                syntax_trees::item::StateSignatureHandle,
            ),
        >,
    > = None;
    for method in &context.specialized_boundary_methods {
        let state_sig = context
            .syntax
            .items
            .state_signature(method.requirement.signature);
        if state_sig.native_callback_parameters.is_empty() {
            continue;
        }
        let (registrar_owner_name, trait_param_count) = context
            .item_for_symbol(method.requirement.owner.raw())
            .and_then(|item| match context.syntax.items.item(item) {
                syntax_trees::item::Item::Trait(trait_def) => Some((
                    trait_def.name.as_str(context.syntax).to_owned(),
                    trait_def.type_parameters.len(),
                )),
                _ => None,
            })
            .unwrap_or_else(|| (String::new(), 0));
        let mut static_machine_ordinal = 0u32;
        for (method_param_index, parameter) in context
            .syntax
            .items
            .type_parameters(state_sig.type_parameters)
            .iter()
            .enumerate()
        {
            let binder_name = parameter.name.as_str(context.syntax);
            let inbound_member_symbol = match parameter.kind {
                syntax_trees::item::TypeParameterKind::Const { type_reference } => context
                    .resolved
                    .type_symbol(context.dense_index, type_reference)
                    .filter(|symbol| context.resolved.trait_method(*symbol).is_some()),
                syntax_trees::item::TypeParameterKind::Machine {
                    contract: Some(syntax_trees::item::MachineParameterContract::Nominal { .. }),
                } => context
                    .resolved
                    .parameter_symbol(parameter.name.source_span())
                    .and_then(|param_symbol| {
                        context
                            .resolved
                            .nominal_contracts
                            .iter()
                            .find(|&&(candidate, _)| candidate == param_symbol)
                            .map(|&(_, target)| target)
                    }),
                _ => None,
            };
            let Some(inbound_member_symbol) = inbound_member_symbol else {
                continue;
            };
            let ordinal = static_machine_ordinal;
            static_machine_ordinal = static_machine_ordinal.saturating_add(1);
            let Some(native_callback) = state_sig
                .native_callback_parameters
                .iter()
                .find(|candidate| candidate.binder.as_str(context.syntax) == binder_name)
            else {
                continue;
            };
            let Some(inbound_boundary) = context.boundary_for_symbol(inbound_member_symbol.raw())
            else {
                continue;
            };
            let boundary_member_index = inbound_boundary_members.get_or_insert_with(|| {
                let mut map = arena::FlatFnvMap::new();
                for &item_handle in context.syntax.root_item_handles() {
                    let syntax_trees::item::Item::Trait(trait_def) =
                        context.syntax.items.item(item_handle)
                    else {
                        continue;
                    };
                    let Some(owner_sym) = context
                        .resolved
                        .item_symbol(context.dense_index, item_handle)
                    else {
                        continue;
                    };
                    for &signature_handle in
                        context.syntax.items.state_signatures(trait_def.machines)
                    {
                        if let Some(member_symbol) =
                            context.resolved.boundary_member(signature_handle)
                            && !map.contains_key(member_symbol.raw())
                        {
                            map.insert(
                                member_symbol.raw(),
                                (owner_sym.raw(), item_handle, signature_handle),
                            );
                        }
                    }
                }
                map
            });
            let Some(&(inbound_trait_symbol, trait_item_handle, signature_handle)) =
                boundary_member_index.get(inbound_member_symbol.raw())
            else {
                continue;
            };
            let syntax_trees::item::Item::Trait(inbound_trait_def) =
                context.syntax.items.item(trait_item_handle)
            else {
                continue;
            };
            let inbound_owner_name = inbound_trait_def.name.as_str(context.syntax).to_owned();
            let inbound_method_name = context
                .syntax
                .items
                .state_signature(signature_handle)
                .name
                .as_str(context.syntax)
                .to_owned();
            let argument_slot = trait_param_count + method_param_index;
            let Some(&raw_arg) = method.type_args.get(argument_slot) else {
                continue;
            };
            let Some(body_machine) = context.callback_machine(raw_arg, &method.type_args) else {
                continue;
            };
            let binder_id = semantic_vocabulary::nominal_callback_binder_id(
                &registrar_owner_name,
                ordinal,
                binder_name,
            );
            let body_span = context
                .machine_plan(body_machine)
                .filter(|plan| plan.state_index == 0)
                .and_then(|plan| context.machine_decl(plan.source))
                .map(|decl| decl.name.source_span());
            native_callbacks.push(context::LoweredNativeCallback {
                registrar_boundary: method.boundary_id,
                generic_formal_ordinal: method_param_index as u32,
                static_machine_ordinal: ordinal,
                binder_id,
                native_ordinal: native_callback.native_ordinal,
                inbound_boundary,
                inbound_trait_symbol,
                inbound_owner_name: Arc::from(inbound_owner_name),
                inbound_method_name: Arc::from(inbound_method_name),
                body_machine,
                body_span,
            });
        }
    }

    let mut boundary_method_index: Vec<(BoundaryMachineId, usize)> = context
        .specialized_boundary_methods
        .iter()
        .enumerate()
        .map(|(method_slot, method)| (method.boundary_id, method_slot))
        .collect();
    boundary_method_index.sort_unstable();
    let mut native_callback_index: Vec<(BoundaryMachineId, usize)> = native_callbacks
        .iter()
        .enumerate()
        .map(|(callback_slot, callback)| (callback.registrar_boundary, callback_slot))
        .collect();
    native_callback_index.sort_unstable();
    for row in &mut context.lowered_requirements {
        let method_pos =
            boundary_method_index.partition_point(|&(boundary_id, _)| boundary_id < row.boundary);
        if let Some(&(_, method_slot)) = boundary_method_index
            .get(method_pos)
            .filter(|&&(boundary_id, _)| boundary_id == row.boundary)
        {
            let method = &context.specialized_boundary_methods[method_slot];
            row.constants.clear();
            row.constants.extend_from_slice(&method.const_overrides);
            for (slot, &argument) in method.type_args.iter().enumerate() {
                if !row.constants.iter().any(|&(index, _)| index == slot)
                    && let Some(ty) = typed_trees::side_table::TypeId::new(argument)
                    && let Some(value) = context.typed.type_pool.const_u64_value(ty)
                {
                    row.constants.push((slot, value));
                }
            }
        }
        let mut callback_pos = native_callback_index
            .partition_point(|&(registrar_boundary, _)| registrar_boundary < row.boundary);
        while let Some(&(registrar_boundary, callback_slot)) =
            native_callback_index.get(callback_pos)
        {
            if registrar_boundary != row.boundary {
                break;
            }
            let callback = &native_callbacks[callback_slot];
            if let Some(span) = callback.body_span {
                row.callbacks
                    .push((callback.generic_formal_ordinal as usize, span));
            }
            callback_pos += 1;
        }
    }

    let mut conformance_member_machines = arena::IdSet::new();
    for member in &conformance_members {
        conformance_member_machines.insert(member.machine_id);
    }
    let private_helpers: Vec<MachineId> = context
        .machine_plans
        .iter()
        .filter_map(|plan| {
            let context::MachineSource::Item(_) = plan.source else {
                return None;
            };
            let declaration = context.machine_decl(plan.source)?;
            (!declaration.is_public
                && !declaration.boundary
                && !declaration.bodyless
                && !conformance_member_machines.contains(plan.machine_id))
            .then_some(plan.machine_id)
        })
        .collect();
    let indexed_helpers = indexed_helpers(context);

    let post_storage_sources = post_storage::pre_extract_post_storage_sources(
        context,
        &callback_plan_candidates,
        &native_callbacks,
        &conformance_members,
        sources,
    );

    Ok(PreExtractedPostElaboration {
        activation,
        task_runtime_workers,
        delegated_boundary_workers,
        layout_applications,
        record_spans,
        build_record_names,
        inferred_service_machines,
        machine_envelopes_meta,
        callback_plan_candidates,
        service_decls,
        conformers,
        views,
        provider_roots: PreExtractedProviderRoots {
            has_entry_specialization: input.entry_specialization.is_some(),
            extra_root_machines,
            policy_machines,
            machine_sources,
            boundary_sources,
            conformance_members,
            specialized_boundary_operands,
            native_callbacks,
            private_helpers,
            indexed_helpers,
        },
        post_storage_sources,
    })
}
