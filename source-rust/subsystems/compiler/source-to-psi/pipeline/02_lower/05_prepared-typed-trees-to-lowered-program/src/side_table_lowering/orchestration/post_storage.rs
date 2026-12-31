// Owned post-storage metadata extracted from `SideTableContext` at the end of
// Stage 05a so `SyntaxTrees` and Stages 02–04 side-tables can drop before
// Stage 05b (`finish_side_table_storage` and post-storage finalization).

use super::*;
use semantic_vocabulary::{BoundaryMachineId, MachineId, PackageKeyIdentity, ServiceId};
use std::collections::VecDeque;
use std::sync::Arc;
use terminal_check_tables::Checked;
use terminal_check_tables::contracts::{
    CallableHeader, StaticCallableEnvelope, StaticConformanceQuestion, StaticImplementation,
    StaticProviderCandidate, StaticServiceCeiling,
};
use terminal_check_tables::program::{CallingOrigin, Elaboration};
use terminal_psi::{
    CheckedMachineSpecialization, ClosedReachApplication, ClosedReachCall,
    ClosedReachMachineBinding, ClosedReachParameter, ContractDependency,
    NominalDeclarationIdentity,
};

pub(in crate::side_table_lowering) struct OwnedProviderPolicyMethod {
    pub boundary_id: Option<BoundaryMachineId>,
    pub requirement_owner: Arc<str>,
    pub requirement_name: Arc<str>,
    pub physical_entry: Option<PhysicalEntry>,
}

pub(in crate::side_table_lowering) struct OwnedProviderPolicySelection {
    pub calling_origin: Option<CallingOrigin>,
    pub composition_mode: semantic_vocabulary::source_selections::CompositionMode,
    pub schema_name: Arc<str>,
    pub schema_application: Option<Arc<str>>,
    pub package: Option<PackageKeyIdentity>,
    pub calling_policy: Option<MachineId>,
    pub selected: bool,
    pub exported: bool,
    pub methods: Vec<OwnedProviderPolicyMethod>,
}

pub(in crate::side_table_lowering) struct PreExtractedNativeCallback {
    pub callback: context::LoweredNativeCallback,
    pub conformance_symbol_id: u32,
    pub provider_name: Box<str>,
    pub package: Option<PackageKeyIdentity>,
}

pub(in crate::side_table_lowering) struct PreExtractedStaticCallbackBound {
    pub owner_machine: MachineId,
    pub owner_span: source_text::SourceSpan,
    pub owner_name: Box<str>,
    pub param_name: Box<str>,
    pub param_index: u32,
    pub callee: MachineId,
    pub service_reach_closed: bool,
    pub suspends: bool,
    pub blocks: bool,
    pub terminates_guarantee: bool,
    pub queue_conformance: bool,
}

pub(in crate::side_table_lowering) enum PreExtractedCallbackParameter {
    Type,
    Machine {
        callee: MachineId,
        bound_suspends_blocks: Option<(bool, bool)>,
    },
}

pub(in crate::side_table_lowering) struct PreExtractedCallbackPlan {
    pub owner_machine: MachineId,
    pub machine_name: Box<str>,
    pub type_args_end: Option<usize>,
    pub parameters: Vec<PreExtractedCallbackParameter>,
}

pub(in crate::side_table_lowering) struct PreExtractedBoundarySlotSpec {
    pub machine_id: MachineId,
    pub template_name: Box<str>,
    pub parameter_kinds: Vec<u8>,
    pub telescope: Vec<ClosedReachParameter>,
}

pub(in crate::side_table_lowering) struct PreExtractedPostStorage {
    pub policy_selections: Vec<OwnedProviderPolicySelection>,
    pub native_boundaries: Vec<BoundaryMachineId>,
    pub wasm_members: Vec<wasm_providers::Member>,
    pub native_callbacks: Vec<PreExtractedNativeCallback>,
    pub static_callback_bounds: Vec<PreExtractedStaticCallbackBound>,
    pub callback_plans: VecDeque<PreExtractedCallbackPlan>,
    pub callback_slot_ends: Vec<(MachineId, usize)>,
    pub callback_dependencies: declarations::CallbackDependencies,
    pub boundary_slot_specs: Vec<PreExtractedBoundarySlotSpec>,
}

fn callback_rows<Key: Ord, Value>(rows: &[(Key, Value)], key: Key) -> &[(Key, Value)] {
    let start = rows.partition_point(|row| row.0 < key);
    let tail = &rows[start..];
    &tail[..tail.partition_point(|row| row.0 == key)]
}

fn resolve_callable_signature_handle(
    context: &context::SideTableContext<'_>,
    type_reference: syntax_trees::types::TypeReferenceHandle,
) -> Option<syntax_trees::item::StateSignatureHandle> {
    use syntax_trees::item::Item;
    use syntax_trees::types::TypeReferenceNode;
    match context
        .syntax
        .type_references
        .type_reference(type_reference)
    {
        TypeReferenceNode::Callable { signature } => Some(*signature),
        TypeReferenceNode::Named(_) | TypeReferenceNode::Generic { .. } => context
            .resolved
            .type_symbol(context.dense_index, type_reference)
            .and_then(|sym| context.item_for_symbol(sym.raw()))
            .and_then(|item| match context.syntax.items.item(item) {
                Item::TypeAlias(alias) => {
                    let target_ref = if alias.expansion.is_valid() {
                        alias.expansion
                    } else {
                        alias.authored_expansion
                    };
                    match context.syntax.type_references.type_reference(target_ref) {
                        TypeReferenceNode::Callable { signature } => Some(*signature),
                        _ => None,
                    }
                }
                _ => None,
            }),
        _ => None,
    }
}

pub(in crate::side_table_lowering) struct PreExtractedPostStorageSources {
    pub native_callbacks: Vec<PreExtractedNativeCallback>,
    pub candidate_static_callback_bounds: Vec<(MachineId, Vec<PreExtractedStaticCallbackBound>)>,
    pub always_static_callback_bounds: Vec<PreExtractedStaticCallbackBound>,
    pub candidate_callback_plans: Vec<(MachineId, PreExtractedCallbackPlan)>,
    pub boundary_slot_specs: Vec<PreExtractedBoundarySlotSpec>,
}

pub(in crate::side_table_lowering) fn pre_extract_post_storage_sources(
    context: &context::SideTableContext<'_>,
    candidate_callback_plans: &[CallbackPlan],
    native_callbacks: &[context::LoweredNativeCallback],
    conformance_members: &[SideTableLoweredConformanceMember],
    sources: Option<&source_symbol_table::source_inputs::SourceMap>,
) -> PreExtractedPostStorageSources {
    use syntax_trees::item::{Item, TypeParameterKind};

    let conformance_member_index: Vec<(MachineId, usize)> = if native_callbacks.is_empty() {
        Vec::new()
    } else {
        let mut rows: Vec<(MachineId, usize)> = conformance_members
            .iter()
            .enumerate()
            .map(|(member_slot, member)| (member.machine_id, member_slot))
            .collect();
        rows.sort_unstable();
        rows
    };
    let extracted_native_callbacks = native_callbacks
        .iter()
        .map(|callback| {
            let position = conformance_member_index
                .partition_point(|&(machine_id, _)| machine_id < callback.body_machine);
            let member_info = conformance_member_index
                .get(position)
                .filter(|&&(machine_id, _)| machine_id == callback.body_machine)
                .map(|&(_, member_slot)| &conformance_members[member_slot]);
            let (conformance_symbol_id, provider_name, package) = if let Some(member) = member_info
            {
                let conformance_name = context
                    .item_for_symbol(member.conformance_symbol_id)
                    .and_then(|handle| match context.syntax.items.item(handle) {
                        Item::Conformance(conformance) => conformance
                            .alias
                            .as_ref()
                            .map(|alias| alias.as_str(context.syntax).to_owned()),
                        _ => None,
                    })
                    .unwrap_or_else(|| format!("{}Provider", callback.inbound_owner_name));
                let package = context
                    .item_for_symbol(member.conformance_symbol_id)
                    .and_then(|handle| match context.syntax.items.item(handle) {
                        Item::Conformance(conformance) => {
                            let source_id = conformance
                                .alias
                                .as_ref()
                                .unwrap_or(&conformance.trait_name)
                                .source_span()
                                .source_id;
                            sources
                                .and_then(|map| map.get(source_id))
                                .and_then(|file| file.package_identity)
                        }
                        _ => None,
                    });
                (member.conformance_symbol_id, conformance_name, package)
            } else {
                (
                    callback.body_machine.get() as u32,
                    format!("{}Provider", callback.inbound_owner_name),
                    None,
                )
            };
            PreExtractedNativeCallback {
                callback: callback.clone(),
                conformance_symbol_id,
                provider_name: provider_name.into_boxed_str(),
                package,
            }
        })
        .collect();

    // Pre-extract all static callback conformance bound checks across direct
    // callback plan candidates, synthetic provider specializations, and polymorphic binders.
    let mut candidate_static_callback_bounds = Vec::with_capacity(candidate_callback_plans.len());
    for plan in candidate_callback_plans {
        let Some(declaration) = context.machine_decl(plan.owner.source) else {
            continue;
        };
        let type_parameters = context
            .syntax
            .items
            .type_parameters(declaration.type_parameters);
        let owner_name = declaration.name.as_str(context.syntax);
        let owner_span = declaration.name.source_span();
        let mut bounds = Vec::new();
        for (index, maybe_callee) in plan.parameters.iter().enumerate() {
            let Some(callee) = *maybe_callee else {
                continue;
            };
            let Some(param) = type_parameters.get(index) else {
                continue;
            };
            let TypeParameterKind::Const { type_reference } = param.kind else {
                continue;
            };
            let Some(sig_handle) = resolve_callable_signature_handle(context, type_reference)
            else {
                continue;
            };
            let state_signature = context.syntax.items.state_signature(sig_handle);
            if !state_signature.contracts.is_empty() {
                continue;
            }
            let service_reach_closed = !state_signature
                .service_reach_keyword_source_spans
                .is_empty()
                && state_signature.service_reaches.is_empty();
            bounds.push(PreExtractedStaticCallbackBound {
                owner_machine: plan.owner.machine_id,
                owner_span,
                owner_name: Box::from(owner_name),
                param_name: Box::from(param.name.as_str(context.syntax)),
                param_index: index as u32,
                callee,
                service_reach_closed,
                suspends: state_signature.suspends,
                blocks: state_signature.blocks,
                terminates_guarantee: state_signature.terminates_guarantee,
                queue_conformance: true,
            });
        }
        candidate_static_callback_bounds.push((plan.owner.machine_id, bounds));
    }
    let mut static_callback_bounds = Vec::new();
    for plan in &context.machine_plans {
        if plan.state_index != 0 || plan.synthetic_spec.is_none() {
            continue;
        }
        let arguments = context.plan_type_args(plan);
        let Some(declaration) = context.machine_decl(plan.source) else {
            continue;
        };
        let type_parameters = context
            .syntax
            .items
            .type_parameters(declaration.type_parameters);
        let owner_span = declaration.name.source_span();
        for (index, param) in type_parameters.iter().enumerate() {
            let TypeParameterKind::Const { type_reference } = param.kind else {
                continue;
            };
            let Some(&raw_arg) = arguments.get(index) else {
                continue;
            };
            let Some(callee) = context.callback_machine(raw_arg, arguments) else {
                continue;
            };
            let Some(sig_handle) = resolve_callable_signature_handle(context, type_reference)
            else {
                continue;
            };
            let state_signature = context.syntax.items.state_signature(sig_handle);
            if !state_signature.contracts.is_empty() {
                continue;
            }
            let service_reach_closed = !state_signature
                .service_reach_keyword_source_spans
                .is_empty()
                && state_signature.service_reaches.is_empty();
            if service_reach_closed {
                static_callback_bounds.push(PreExtractedStaticCallbackBound {
                    owner_machine: plan.machine_id,
                    owner_span,
                    owner_name: Box::from(""),
                    param_name: Box::from(""),
                    param_index: index as u32,
                    callee,
                    service_reach_closed: true,
                    suspends: state_signature.suspends,
                    blocks: state_signature.blocks,
                    terminates_guarantee: state_signature.terminates_guarantee,
                    queue_conformance: false,
                });
            }
        }
    }
    // The plan index breaks ties in original publication order.
    let mut targets: Vec<(u32, usize)> = context
        .machine_plans
        .iter()
        .enumerate()
        .filter(|(_, plan)| plan.state_index == 0)
        .filter_map(|(index, plan)| {
            let entry = context.prepared.specialization(plan.spec_id?)?;
            Some((entry.declaration_symbol_id, index))
        })
        .collect();
    targets.sort_unstable();
    let mut visitors: Vec<_> = context
        .prepared
        .record_visitors
        .iter()
        .filter_map(|&(visit, visitor)| {
            let entry = context.prepared.specialization(visitor)?;
            Some(((visit, entry.declaration_symbol_id), visitor))
        })
        .collect();
    visitors.sort_unstable();
    visitors.dedup();
    // Mark only selected specializations, so testing each candidate is constant time.
    let mut selected_specs = if visitors.is_empty() {
        Vec::new()
    } else {
        vec![false; context.prepared.specialization_count()]
    };
    for owner_plan in &context.machine_plans {
        if owner_plan.state_index != 0 {
            continue;
        }
        let Some(spec_id) = owner_plan.spec_id else {
            continue;
        };
        let Some(declaration) = context.machine_decl(owner_plan.source) else {
            continue;
        };
        let type_parameters = context
            .syntax
            .items
            .type_parameters(declaration.type_parameters);
        let spec_arguments = context.prepared.specialization_type_args(spec_id);
        let owner_name = declaration.name.as_str(context.syntax);
        let owner_span = declaration.name.source_span();
        for (index, (param, &raw_arg)) in type_parameters
            .iter()
            .zip(spec_arguments.iter())
            .enumerate()
        {
            let TypeParameterKind::Const { type_reference } = param.kind else {
                continue;
            };
            let Some(poly_sym) = prepared_source::side_table::decode_spec_symbol(raw_arg) else {
                continue;
            };
            let Some(sig_handle) = resolve_callable_signature_handle(context, type_reference)
            else {
                continue;
            };
            let state_signature = context.syntax.items.state_signature(sig_handle);
            if !state_signature.contracts.is_empty() {
                continue;
            }
            let selected = callback_rows(&visitors, (spec_id, poly_sym));
            for &(_, visitor) in selected {
                selected_specs[visitor.zero_based_index()] = true;
            }
            let service_reach_closed = !state_signature
                .service_reach_keyword_source_spans
                .is_empty()
                && state_signature.service_reaches.is_empty();
            for &(_, target_index) in callback_rows(&targets, poly_sym) {
                let target_plan = &context.machine_plans[target_index];
                if !selected.is_empty()
                    && !selected_specs[target_plan
                        .spec_id
                        .expect("indexed specialization")
                        .zero_based_index()]
                {
                    continue;
                }
                static_callback_bounds.push(PreExtractedStaticCallbackBound {
                    owner_machine: owner_plan.machine_id,
                    owner_span,
                    owner_name: Box::from(owner_name),
                    param_name: Box::from(param.name.as_str(context.syntax)),
                    param_index: index as u32,
                    callee: target_plan.machine_id,
                    service_reach_closed,
                    suspends: state_signature.suspends,
                    blocks: state_signature.blocks,
                    terminates_guarantee: state_signature.terminates_guarantee,
                    queue_conformance: true,
                });
            }
            for &(_, visitor) in selected {
                selected_specs[visitor.zero_based_index()] = false;
            }
        }
    }

    // Pre-extract closed-reach callback plans and per-machine `type_args` end slots.
    let mut extracted_callback_plans = Vec::with_capacity(candidate_callback_plans.len());
    for callback in candidate_callback_plans {
        let plan = callback.owner;
        let Some(machine_decl) = context.machine_decl(plan.source) else {
            continue;
        };
        let type_parameters = context.syntax.items.type_parameters(
            context.effective_machine_type_parameters(Some(plan.source), machine_decl),
        );
        let type_args_end = plan
            .spec_id
            .and_then(|spec| context.prepared.specialization(spec))
            .map(|entry| entry.type_args.as_usize_range().end);
        let parameters = callback
            .parameters
            .iter()
            .enumerate()
            .map(|(index, &selection)| match selection {
                Some(callee) => {
                    let bound_suspends_blocks = type_parameters.get(index).and_then(|parameter| {
                        let TypeParameterKind::Const { type_reference } = parameter.kind else {
                            return None;
                        };
                        declarations::resolve_callback_bound_signature(context, type_reference)
                            .map(|signature| (signature.suspends, signature.blocks))
                    });
                    PreExtractedCallbackParameter::Machine {
                        callee,
                        bound_suspends_blocks,
                    }
                }
                None => PreExtractedCallbackParameter::Type,
            })
            .collect();
        extracted_callback_plans.push((
            plan.machine_id,
            PreExtractedCallbackPlan {
                owner_machine: plan.machine_id,
                machine_name: Box::from(machine_decl.name.as_str(context.syntax)),
                type_args_end,
                parameters,
            },
        ));
    }

    // Pre-extract boundary-slot specialization telescopes.
    let mut boundary_slot_specs = Vec::new();
    for plan in &context.machine_plans {
        if plan.state_index != 0 {
            continue;
        }
        let Some(spec_id) = plan.spec_id else {
            continue;
        };
        let spec_arguments = context.prepared.specialization_type_args(spec_id);
        if spec_arguments.is_empty() {
            continue;
        }
        let has_boundary_slot_argument = spec_arguments.iter().any(|&raw_arg| {
            prepared_source::side_table::decode_spec_symbol(raw_arg)
                .and_then(|sym| context.item_for_symbol(sym))
                .is_some_and(|item| {
                    matches!(
                        context.syntax.items.item(item),
                        Item::Trait(trait_def) if trait_def.is_boundary
                    )
                })
        });
        if !has_boundary_slot_argument {
            continue;
        }
        let Some(machine_decl) = context.machine_decl(plan.source) else {
            continue;
        };
        let template_name = machine_decl.name.as_str(context.syntax);
        let type_parameters = context
            .syntax
            .items
            .type_parameters(machine_decl.type_parameters);
        let mut parameter_kinds = Vec::with_capacity(type_parameters.len());
        let mut telescope = Vec::with_capacity(type_parameters.len());
        let mut built_ok = true;
        for (param, &raw_arg) in type_parameters.iter().zip(spec_arguments.iter()) {
            match param.kind {
                TypeParameterKind::Type => {
                    let argument_text =
                        if let Some(ty) = typed_trees::side_table::TypeId::new(raw_arg) {
                            if let Some(name) = context.typed.type_pool.scalar_name(ty) {
                                name.to_owned()
                            } else if let Some(row) = context.typed.type_pool.row(ty)
                                && row.kind == typed_trees::side_table::TypeKind::Data
                                && let Some(item) = context.item_for_symbol(row.data_first)
                                && let Item::Data(data_def) = context.syntax.items.item(item)
                            {
                                data_def.name.as_str(context.syntax).to_owned()
                            } else {
                                format!("type#{raw_arg}")
                            }
                        } else {
                            format!("type#{raw_arg}")
                        };
                    parameter_kinds.push(0u8);
                    telescope.push(ClosedReachParameter::Type {
                        argument: argument_text.into(),
                    });
                }
                TypeParameterKind::Const { .. } => {
                    let argument_name = if let Some(sym) =
                        prepared_source::side_table::decode_spec_symbol(raw_arg)
                        && let Some(item) = context.item_for_symbol(sym)
                        && let Item::Trait(trait_def) = context.syntax.items.item(item)
                    {
                        format!("boundary_trait::{}", trait_def.name.as_str(context.syntax))
                    } else {
                        format!("const#{raw_arg}")
                    };
                    let Some(const_value) =
                        application_identity::const_value::CanonicalConstValue::from_decoded(
                            &application_identity::const_value::DecodedCanonicalConstValue::Record {
                                type_name: argument_name.as_str().into(),
                                fields: Vec::new(),
                            },
                            argument_name,
                        )
                    else {
                        built_ok = false;
                        break;
                    };
                    parameter_kinds.push(1u8);
                    telescope.push(ClosedReachParameter::Const {
                        argument: const_value,
                    });
                }
                _ => {
                    built_ok = false;
                    break;
                }
            }
        }
        if !built_ok || telescope.len() != type_parameters.len() {
            continue;
        }
        boundary_slot_specs.push(PreExtractedBoundarySlotSpec {
            machine_id: plan.machine_id,
            template_name: Box::from(template_name),
            parameter_kinds,
            telescope,
        });
    }

    PreExtractedPostStorageSources {
        native_callbacks: extracted_native_callbacks,
        candidate_static_callback_bounds,
        always_static_callback_bounds: static_callback_bounds,
        candidate_callback_plans: extracted_callback_plans,
        boundary_slot_specs,
    }
}

pub(in crate::side_table_lowering) fn assemble_post_storage(
    pre: PreExtractedPostStorageSources,
    surviving_callback_plans: &VecDeque<CallbackPlan>,
    wasm_members: Vec<wasm_providers::Member>,
    callback_dependencies: declarations::CallbackDependencies,
    policy_selections: Vec<OwnedProviderPolicySelection>,
    native_boundaries: Vec<BoundaryMachineId>,
) -> PreExtractedPostStorage {
    let mut surviving_owners = arena::IdSet::new();
    for plan in surviving_callback_plans {
        surviving_owners.insert(plan.owner.machine_id);
    }
    let mut static_callback_bounds = Vec::new();
    for (owner_machine, bounds) in pre.candidate_static_callback_bounds {
        if surviving_owners.contains(owner_machine) {
            static_callback_bounds.extend(bounds);
        }
    }
    static_callback_bounds.extend(pre.always_static_callback_bounds);

    let mut callback_plans = VecDeque::with_capacity(surviving_callback_plans.len());
    let mut callback_slot_ends = Vec::with_capacity(surviving_callback_plans.len());
    for (owner_machine, plan) in pre.candidate_callback_plans {
        if surviving_owners.contains(owner_machine) {
            if let Some(end) = plan.type_args_end {
                callback_slot_ends.push((owner_machine, end));
            }
            callback_plans.push_back(plan);
        }
    }
    callback_slot_ends.sort_unstable_by_key(|&(machine, _)| machine);

    PreExtractedPostStorage {
        policy_selections,
        native_boundaries,
        wasm_members,
        native_callbacks: pre.native_callbacks,
        static_callback_bounds,
        callback_plans,
        callback_slot_ends,
        callback_dependencies,
        boundary_slot_specs: pre.boundary_slot_specs,
    }
}

pub(in crate::side_table_lowering) fn attach_owned_provider_policies(
    elaboration: &mut Elaboration,
    selections: &[OwnedProviderPolicySelection],
    native_boundaries: &[BoundaryMachineId],
) -> Result<(), &'static str> {
    let total_methods: usize = selections.iter().map(|sel| sel.methods.len()).sum();
    let mut flat_methods: Vec<SideTableProviderMethodInput<'_>> = Vec::with_capacity(total_methods);
    let mut ranges: Vec<(usize, usize)> = Vec::with_capacity(selections.len());
    let dummy_machine = MachineId::new(1).expect("nonzero machine id");
    for selection in selections {
        let start = flat_methods.len();
        for method in &selection.methods {
            flat_methods.push(SideTableProviderMethodInput {
                physical_entry: method.physical_entry.as_ref(),
                method_name: "",
                requirement_owner: method.requirement_owner.as_ref(),
                requirement_name: method.requirement_name.as_ref(),
                candidate_machine: dummy_machine,
                boundary_id: method.boundary_id,
                parameter_types: &[],
                result_type: None,
            });
        }
        ranges.push((start, flat_methods.len()));
    }
    let borrowed: Vec<SideTableProviderSelectionInput<'_>> = selections
        .iter()
        .zip(ranges.iter())
        .map(|(sel, &(start, end))| SideTableProviderSelectionInput {
            calling_origin: sel.calling_origin.clone(),
            composition_mode: sel.composition_mode,
            target_name: "",
            schema_name: sel.schema_name.as_ref(),
            schema_application: sel.schema_application.as_deref(),
            trait_symbol_id: 0,
            provider_name: "",
            provider_application: None,
            conformance_symbol_id: 0,
            package: sel.package,
            custody: semantic_vocabulary::compiler_evaluation::DeclarationCustody::Missing,
            calling_policy: sel.calling_policy,
            selected: sel.selected,
            exported: sel.exported,
            methods: &flat_methods[start..end],
        })
        .collect();
    attach_provider_policies(elaboration, &borrowed, native_boundaries)
}

pub(in crate::side_table_lowering) fn apply_post_storage(
    entry: MachineId,
    elaboration: &mut Elaboration,
    prepared_provider_selections: &[PreparedProviderSelection],
    post_storage: PreExtractedPostStorage,
) -> Checked<()> {
    let unsupported = |reason| Unserved::Declaration(reason).at_machine(entry);
    let PreExtractedPostStorage {
        policy_selections,
        native_boundaries,
        wasm_members,
        native_callbacks,
        static_callback_bounds,
        callback_plans,
        callback_slot_ends,
        callback_dependencies,
        boundary_slot_specs,
    } = post_storage;

    attach_owned_provider_policies(elaboration, &policy_selections, &native_boundaries)
        .map_err(unsupported)?;
    wasm_providers::attach(elaboration, prepared_provider_selections, &wasm_members)
        .map_err(unsupported)?;
    queue_pre_extracted_native_callback_conformances(elaboration, &native_callbacks)?;
    apply_pre_extracted_static_callback_bounds(elaboration, &static_callback_bounds);
    let mut identities = std::mem::take(&mut elaboration.module.identities).into_builder();
    apply_pre_extracted_closed_reach_applications(
        callback_plans,
        &callback_slot_ends,
        &callback_dependencies,
        &mut elaboration.module,
        &mut identities,
    )?;
    apply_pre_extracted_boundary_slot_specs(
        &boundary_slot_specs,
        &mut elaboration.module,
        &mut identities,
    );
    elaboration.module.identities = identities.build();
    Ok(())
}

fn queue_pre_extracted_native_callback_conformances(
    elaboration: &mut Elaboration,
    callbacks: &[PreExtractedNativeCallback],
) -> Checked<()> {
    if callbacks.is_empty() {
        return Ok(());
    }
    let mut identities = std::mem::take(&mut elaboration.module.identities).into_builder();
    let mut queued_provider_conformances: arena::FlatFnvMap<(u64, u64), ()> =
        arena::FlatFnvMap::with_capacity(elaboration.static_conformances.len());
    for question in &elaboration.static_conformances {
        if let StaticImplementation::Machine(machine_id) = question.implementation
            && let Some(provider) = question.provider.as_ref()
        {
            queued_provider_conformances.insert((machine_id.get(), provider.boundary.get()), ());
        }
    }
    for entry in callbacks {
        let callback = &entry.callback;
        let boundary_id = callback.inbound_boundary;
        let Some(boundary) = elaboration.module.boundary_machine(boundary_id) else {
            continue;
        };
        let provider_declaration = identities.intern(&entry.provider_name);
        let already_queued = queued_provider_conformances
            .contains_key((callback.body_machine.get(), boundary_id.get()));
        if already_queued {
            continue;
        }
        let scalar_parameters: Vec<terminal_psi::ValueDeclaration> = boundary
            .scalar_parameters
            .iter()
            .enumerate()
            .map(|(index, &scalar_type)| terminal_psi::ValueDeclaration {
                id: semantic_vocabulary::ValueId::new((index as u64) + 1)
                    .expect("nonzero value id"),
                scalar_type,
                qualifications: semantic_vocabulary::ScalarQualificationSetId::ZERO,
                secrecy: semantic_vocabulary::ScalarSecrecy::Public,
            })
            .collect();
        let result = match &boundary.result {
            terminal_psi::BoundaryMachineResult::Unit => terminal_psi::TerminalMachineResult::Unit,
            terminal_psi::BoundaryMachineResult::Scalar(qualified_scalar) => {
                terminal_psi::TerminalMachineResult::Scalar(terminal_psi::ValueDeclaration {
                    id: semantic_vocabulary::ValueId::new((scalar_parameters.len() as u64) + 1)
                        .expect("nonzero result value id"),
                    scalar_type: qualified_scalar.scalar_type,
                    qualifications: qualified_scalar.qualifications,
                    secrecy: semantic_vocabulary::ScalarSecrecy::Public,
                })
            }
            terminal_psi::BoundaryMachineResult::Structural(structural) => {
                terminal_psi::TerminalMachineResult::Structural(
                    terminal_psi::StructuralResultDeclaration {
                        place: semantic_vocabulary::PlaceId::new(
                            (boundary.structural_parameters.len() as u64) + 1,
                        )
                        .expect("nonzero result place id"),
                        structural_type: structural.structural_type,
                        multiplicity: structural.multiplicity,
                        qualifications: (structural.qualifications.clone()).into(),
                        projected_qualifications: (structural.projected_qualifications.clone())
                            .into(),
                        reference_sources: terminal_psi::ThinList::new(),
                    },
                )
            }
        };
        let mut ensures: Vec<terminal_psi::ContractClause> = boundary
            .scalar_ensures
            .iter()
            .enumerate()
            .map(|(index, proposition)| terminal_psi::ContractClause {
                obligation: semantic_vocabulary::ObligationId::new((index as u64) + 1)
                    .expect("nonzero obligation id"),
                proposition: proposition.clone(),
            })
            .collect();
        for guarantee in &boundary.content_guarantees {
            if let terminal_psi::BoundaryContentGuarantee::Conservation(conservation) = guarantee {
                let next_id = (ensures.len() as u64) + 1;
                ensures.push(terminal_psi::ContractClause {
                    obligation: semantic_vocabulary::ObligationId::new(next_id)
                        .expect("nonzero obligation id"),
                    proposition: semantic_vocabulary::Proposition::ContentConservation(
                        conservation.conservation.clone(),
                    ),
                });
            }
        }
        let proof = terminal_psi::MachineContract {
            id: semantic_vocabulary::ContractId::new(1).expect("nonzero contract id"),
            declaration: None,
            selected_application: Default::default(),
            parameters: scalar_parameters.clone(),
            parameter_order: boundary.parameter_order.clone(),
            structural_parameters: boundary.structural_parameters.clone(),
            result: result.clone(),
            result_lifetimes: None,
            entry_claims: Vec::new(),
            declared_service_reach: None,
            declared_synchronous_entries: None,
            declared_crash_routes: None,
            declared_suspension: None,
            declared_blocking: None,
            declared_must_suspend: false,
            declared_must_block: false,
            declared_must_crash: false,
            published_may_suspend: boundary
                .declaration
                .as_ref()
                .is_some_and(|decl| decl.source.published_may_suspend),
            published_may_block: boundary
                .declaration
                .as_ref()
                .is_some_and(|decl| decl.source.published_may_block),
            closed_reach_application: Default::default(),
            published_service_ceiling: boundary.published_service_ceiling.clone(),
            published_synchronous_entries: boundary.published_synchronous_entries.clone(),
            published_writes: None,
            termination: if boundary.unconditional_termination {
                semantic_vocabulary::Termination::Terminates
            } else {
                semantic_vocabulary::Termination::NoGuarantee
            },
            content_entry_claims: Vec::new(),
            crash_routes: boundary.crash_routes.clone(),
            erased_scalar_formals: Vec::new(),
            erased_proof_formals: Vec::new(),
            membership_requires: boundary.membership_requires.clone(),
            membership_ensures: boundary.membership_ensures.clone(),
            termination_premises: Vec::new(),
            requires: boundary.scalar_requires.clone(),
            source_checked_requires: Vec::new(),
            ensures,
            outcome_specific_ensures: Vec::new(),
        };
        let required = CallableHeader {
            scalar_parameters,
            parameter_order: boundary.parameter_order.clone(),
            structural_parameters: boundary.structural_parameters.clone(),
            result,
            proof,
            crash_policy: semantic_vocabulary::CallableCrashPolicy::Closed,
        };
        let invocations = elaboration
            .module
            .execution
            .callables
            .boundary_envelope(boundary_id)
            .map(|envelope| envelope.invocations.clone())
            .unwrap_or_else(|| {
                boundary
                    .published_synchronous_entries
                    .iter()
                    .copied()
                    .map(terminal_psi::TerminalCallableInvocation::Service)
                    .collect()
            });
        let envelope = StaticCallableEnvelope {
            service_reach: StaticServiceCeiling::Closed(boundary.published_service_ceiling.clone()),
            invocations,
            suspends: boundary
                .declaration
                .as_ref()
                .is_some_and(|decl| decl.source.published_may_suspend),
            blocks: boundary
                .declaration
                .as_ref()
                .is_some_and(|decl| decl.source.published_may_block),
            termination: if boundary.unconditional_termination {
                terminal_psi::TerminalCallableTermination::Terminates {
                    premises: Vec::new(),
                }
            } else {
                terminal_psi::TerminalCallableTermination::NotGuaranteed
            },
        };
        let declaration_handle =
            symbols::SymbolHandle::from_parts(entry.conformance_symbol_id.max(1), 1);
        let requirement_handle =
            symbols::SymbolHandle::from_parts(callback.inbound_trait_symbol.max(1), 1);
        let source_requirement = format!(
            "{}::{}",
            callback.inbound_owner_name, callback.inbound_method_name
        );
        let source_candidate = format!("{}::{}", entry.provider_name, callback.inbound_method_name);
        queued_provider_conformances.insert((callback.body_machine.get(), boundary_id.get()), ());
        elaboration
            .static_conformances
            .push(StaticConformanceQuestion {
                declaration: declaration_handle,
                requirement: requirement_handle,
                application: Box::from(callback.inbound_owner_name.as_ref()),
                implementation: StaticImplementation::Machine(callback.body_machine),
                captured_scalars: Vec::new(),
                required,
                envelope,
                provider: Some(StaticProviderCandidate {
                    boundary: boundary_id,
                    declaration: NominalDeclarationIdentity::new(provider_declaration),
                    provider_identity: entry.provider_name.clone(),
                    source_requirement: source_requirement.into_boxed_str(),
                    source_candidate: source_candidate.into_boxed_str(),
                    package: entry.package,
                }),
            });
    }
    elaboration.module.identities = identities.build();
    Ok(())
}

fn apply_pre_extracted_static_callback_bounds(
    elaboration: &mut Elaboration,
    bounds: &[PreExtractedStaticCallbackBound],
) {
    let mut queued_plain_conformances: arena::FlatFnvMap<u64, ()> =
        arena::FlatFnvMap::with_capacity(elaboration.static_conformances.len());
    for question in &elaboration.static_conformances {
        if question.provider.is_none()
            && let StaticImplementation::Machine(machine_id) = question.implementation
        {
            queued_plain_conformances.insert(machine_id.get(), ());
        }
    }
    for bound in bounds {
        let Some(callee_machine) = elaboration.module.machine(bound.callee) else {
            continue;
        };
        let service_reach = if bound.service_reach_closed {
            StaticServiceCeiling::Closed(Vec::new())
        } else {
            StaticServiceCeiling::Open
        };
        let service_reach_restricted =
            bound.service_reach_closed && !callee_machine.published_service_ceiling.is_empty();
        if !bound.queue_conformance {
            if service_reach_restricted {
                elaboration.callback_bound_violations.push((
                    bound.owner_machine,
                    Some(bound.owner_span),
                    Box::from(
                        "implementation exceeds the static requirement's authored service ceiling",
                    ),
                ));
            }
            continue;
        }
        if callee_machine.blocks.is_empty()
            || (callee_machine.contract.requires.is_empty()
                && callee_machine.contract.crash_routes.is_empty()
                && !service_reach_restricted)
        {
            continue;
        }
        if service_reach_restricted {
            elaboration.callback_bound_violations.push((
                bound.owner_machine,
                Some(bound.owner_span),
                Box::from(
                    "implementation exceeds the static requirement's authored service ceiling",
                ),
            ));
        }
        if queued_plain_conformances.contains_key(bound.callee.get()) {
            continue;
        }
        let mut proof = callee_machine.contract.clone();
        proof.requires.clear();
        proof.source_checked_requires.clear();
        proof.membership_requires.clear();
        proof.ensures.clear();
        proof.outcome_specific_ensures.clear();
        proof.membership_ensures.clear();
        proof.crash_routes.clear();
        proof.declared_crash_routes = Some(Vec::new());
        let required = CallableHeader {
            parameter_order: callee_machine.parameter_order.clone(),
            scalar_parameters: callee_machine.parameters.clone(),
            structural_parameters: callee_machine.structural_parameters.clone(),
            result: callee_machine.result.clone(),
            proof,
            crash_policy: semantic_vocabulary::CallableCrashPolicy::Closed,
        };
        let envelope = StaticCallableEnvelope {
            service_reach,
            invocations: Vec::new(),
            suspends: bound.suspends,
            blocks: bound.blocks,
            termination: if bound.terminates_guarantee {
                terminal_psi::TerminalCallableTermination::Terminates {
                    premises: Vec::new(),
                }
            } else {
                terminal_psi::TerminalCallableTermination::NotGuaranteed
            },
        };
        let declaration_handle = symbols::SymbolHandle::from_parts(bound.callee.get() as u32, 1);
        let req_handle = symbols::SymbolHandle::from_parts(bound.param_index + 1, 1);
        queued_plain_conformances.insert(bound.callee.get(), ());
        elaboration
            .static_conformances
            .push(StaticConformanceQuestion {
                declaration: declaration_handle,
                requirement: req_handle,
                application: format!("{}::{}", bound.owner_name, bound.param_name).into_boxed_str(),
                implementation: StaticImplementation::Machine(bound.callee),
                captured_scalars: Vec::new(),
                required,
                envelope,
                provider: None,
            });
    }
}

fn apply_pre_extracted_closed_reach_applications(
    mut pending: VecDeque<PreExtractedCallbackPlan>,
    callback_slot_ends: &[(MachineId, usize)],
    callback_dependencies: &declarations::CallbackDependencies,
    module: &mut terminal_psi::TerminalModule,
    identities: &mut terminal_psi::TerminalIdentityTableBuilder,
) -> Checked<()> {
    if pending.is_empty() {
        return Ok(());
    }

    let mut remaining = pending.len();
    let mut allow_idle = false;
    while !pending.is_empty() {
        if remaining == 0 {
            if allow_idle {
                break;
            }
            allow_idle = true;
            remaining = pending.len();
        }
        let Some(callback) = pending.pop_front() else {
            break;
        };
        remaining -= 1;
        let owner_machine = callback.owner_machine;
        let parameters = &callback.parameters;
        let mut parameter_kinds: Vec<u8> = Vec::with_capacity(parameters.len());
        let mut telescope = Vec::with_capacity(parameters.len());
        for (index, parameter) in parameters.iter().enumerate() {
            match *parameter {
                PreExtractedCallbackParameter::Machine {
                    callee: selected_id,
                    bound_suspends_blocks,
                } => {
                    let (selected, declaration) = module
                        .machine(selected_id)
                        .and_then(|machine| {
                            machine
                                .declaration
                                .as_ref()
                                .map(|declaration| (machine, declaration))
                        })
                        .ok_or_else(|| {
                            Unserved::Machine("selected callback lost its declaration")
                                .at_machine(owner_machine)
                        })?;
                    parameter_kinds.push(3);
                    telescope.push(ClosedReachParameter::Machine(ClosedReachMachineBinding {
                        nominal_requirement: None,
                        requirement_parameter_kinds: Vec::new(),
                        requirement_arguments: Vec::new(),
                        upper_bound: None,
                        upper_bound_may_suspend: bound_suspends_blocks
                            .map_or(declaration.published_may_suspend, |(suspends, _)| suspends),
                        upper_bound_may_block: bound_suspends_blocks
                            .map_or(declaration.published_may_block, |(_, blocks)| blocks),
                        upper_bound_crashes: [true, true],
                        upper_bound_terminates: false,
                        selected_may_suspend: declaration.published_may_suspend,
                        selected_may_block: declaration.published_may_block,
                        selected_crashes: terminal_semantics::static_reach::crash_flags(
                            &selected.crash_routes,
                        ),
                        selected_terminates: selected.contract.termination
                            == semantic_vocabulary::Termination::Terminates,
                        selected_identity: declaration.semantic_declaration,
                        selected_contract_commitment: declaration.contract,
                        selected_reach: selected.published_service_ceiling.clone(),
                        selected_writes: selected.contract.published_writes.clone(),
                        callee: Some(selected_id),
                        schema: None,
                    }));
                }
                PreExtractedCallbackParameter::Type => {
                    parameter_kinds.push(0);
                    telescope.push(ClosedReachParameter::Type {
                        argument: format!("arg_{index}").into(),
                    });
                }
            }
        }
        let Some(machine_index) = module.machine_position(owner_machine) else {
            continue;
        };

        let mut calls: Vec<ClosedReachCall> = Vec::new();
        let mut called_binders: Vec<u32> = Vec::new();
        let mut concrete_services: Vec<ServiceId> = Vec::new();
        for block in &module.machines[machine_index].blocks {
            for operation in &block.operations {
                let Some(callee_id) = operation.kind.direct_callee() else {
                    continue;
                };
                if let Some(binder) = operation.static_reach_binding {
                    calls.push(ClosedReachCall {
                        site: semantic_vocabulary::InvocationSite::Operation(operation.id),
                        binder,
                        application: None,
                    });
                    if !called_binders.contains(&binder) {
                        called_binders.push(binder);
                    }
                } else if callee_id != owner_machine
                    && let Some(callee) = module.machine(callee_id)
                    && callee.declaration.is_some()
                {
                    for &service_id in &callee.published_service_ceiling {
                        if !concrete_services.contains(&service_id) {
                            concrete_services.push(service_id);
                        }
                    }
                }
            }
        }

        let mut forwarded_calls = Vec::new();
        for invocation in module.machines[machine_index].module_invocations() {
            if invocation.static_reach_binding.is_some() {
                continue;
            }
            let callee = invocation.inputs.callee;
            let Some(application) = module
                .machine(callee)
                .and_then(|callee| callee.closed_reach_application.as_ref())
            else {
                continue;
            };
            let Some(target_slots_end) = callback_slot_ends
                .binary_search_by_key(&callee, |&(machine, _)| machine)
                .ok()
                .map(|idx| callback_slot_ends[idx].1)
            else {
                continue;
            };
            let Some(caller_slots_end) = callback.type_args_end else {
                continue;
            };
            let mut bindings = Vec::new();
            let mut callee_binders: Vec<u32> = application.reach_dependency.parameters.clone();
            callee_binders.extend_from_slice(&application.suspension_dependency.parameters);
            callee_binders.extend_from_slice(&application.blocking_dependency.parameters);
            callee_binders.extend_from_slice(&application.crash_dependencies[0].parameters);
            callee_binders.extend_from_slice(&application.crash_dependencies[1].parameters);
            callee_binders.extend_from_slice(&application.termination_dependency.parameters);
            callee_binders.sort_unstable();
            callee_binders.dedup();
            for binder in callee_binders {
                let Some(ClosedReachParameter::Machine(selection)) = application.parameter(binder)
                else {
                    continue;
                };
                let Some(destination) = target_slots_end
                    .checked_sub(application.telescope.len())
                    .and_then(|first| first.checked_add(binder as usize))
                else {
                    continue;
                };
                let Some(first) = caller_slots_end.checked_sub(parameters.len()) else {
                    continue;
                };
                let in_reach = application
                    .reach_dependency
                    .parameters
                    .binary_search(&binder)
                    .is_ok();
                for (owner, param) in parameters.iter().enumerate() {
                    if let PreExtractedCallbackParameter::Machine {
                        callee: selected, ..
                    } = *param
                        && Some(selected) == selection.callee
                        && callback_dependencies.forwarded_slot(first + owner, destination)
                    {
                        bindings.push((binder, owner as u32));
                        if in_reach {
                            called_binders.push(owner as u32);
                        }
                        break;
                    }
                }
            }
            if !bindings.is_empty() {
                bindings.sort_unstable_by_key(|&(callee_binder, _)| callee_binder);
                bindings.dedup_by_key(|&mut (callee_binder, _)| callee_binder);
                let site = match invocation.site {
                    semantic_vocabulary::InvocationSite::Operation(id) => {
                        terminal_psi::CallSite::Operation(id)
                    }
                    semantic_vocabulary::InvocationSite::ExternalCompletion(id)
                    | semantic_vocabulary::InvocationSite::InvokeNoNormal(id)
                    | semantic_vocabulary::InvocationSite::Cleanup { edge: id, .. } => {
                        terminal_psi::CallSite::Edge(id)
                    }
                };
                forwarded_calls.push(terminal_psi::ClosedForwardedCall {
                    site,
                    callee,
                    bindings,
                });
            }
        }
        forwarded_calls.sort_unstable_by_key(|call| call.site);

        let mut forwarded_boundary_calls = Vec::new();
        for invocation in module.machines[machine_index].boundary_invocations() {
            let Some(boundary) = module.boundary_machine(invocation.boundary) else {
                continue;
            };
            let Some(checked) = boundary.declaration.as_ref() else {
                continue;
            };
            let Some(deps) = checked.operational_dependencies.as_deref() else {
                continue;
            };
            let mut delegated_args: Vec<u32> = deps
                .iter()
                .flat_map(|dep| dep.parameters.iter().copied())
                .collect();
            delegated_args.sort_unstable();
            delegated_args.dedup();
            let mut bindings = Vec::new();
            for boundary_arg in delegated_args {
                let Some(terminal_psi::ClosedReachArgument::Machine {
                    identity: target_identity,
                    contract_commitment: target_commitment,
                }) = checked.method_arguments.get(boundary_arg as usize)
                else {
                    continue;
                };
                if let Some((owner, _)) = parameters.iter().enumerate().find(|(_, param)| {
                    matches!(
                        **param,
                        PreExtractedCallbackParameter::Machine { callee: selected_id, .. }
                            if module
                                .machine(selected_id)
                                .and_then(|machine| machine.declaration.as_ref())
                                .is_some_and(|declaration| {
                                    declaration.semantic_declaration == *target_identity
                                        && declaration.contract == *target_commitment
                                })
                    )
                }) {
                    bindings.push((boundary_arg, owner as u32));
                }
            }
            if !bindings.is_empty() {
                let site = match invocation.site {
                    semantic_vocabulary::InvocationSite::Operation(id) => {
                        terminal_psi::CallSite::Operation(id)
                    }
                    semantic_vocabulary::InvocationSite::ExternalCompletion(id)
                    | semantic_vocabulary::InvocationSite::InvokeNoNormal(id)
                    | semantic_vocabulary::InvocationSite::Cleanup { edge: id, .. } => {
                        terminal_psi::CallSite::Edge(id)
                    }
                };
                forwarded_boundary_calls.push(terminal_psi::ClosedForwardedBoundaryCall {
                    site,
                    boundary: invocation.boundary,
                    bindings,
                });
            }
        }
        forwarded_boundary_calls.sort_unstable_by_key(|call| call.site);

        if calls.is_empty()
            && forwarded_calls.is_empty()
            && forwarded_boundary_calls.is_empty()
            && !allow_idle
        {
            pending.push_back(callback);
            continue;
        }
        called_binders.sort_unstable();
        called_binders.dedup();
        concrete_services.sort_unstable();
        concrete_services.dedup();

        let mut total_reach = concrete_services.clone();
        for &binder in &called_binders {
            if let Some(ClosedReachParameter::Machine(binding)) = telescope.get(binder as usize) {
                for &service_id in &binding.selected_reach {
                    if !total_reach.contains(&service_id) {
                        total_reach.push(service_id);
                    }
                }
            }
        }
        total_reach.sort_unstable();
        total_reach.dedup();

        let existing_ceiling = &module.machines[machine_index].published_service_ceiling;
        if total_reach
            .iter()
            .any(|service| !existing_ceiling.contains(service))
        {
            for block in &mut module.machines[machine_index].blocks {
                for operation in &mut block.operations {
                    operation.static_reach_binding = None;
                }
            }
            continue;
        }
        concrete_services.extend(
            existing_ceiling
                .iter()
                .copied()
                .filter(|service| total_reach.binary_search(service).is_err()),
        );
        concrete_services.sort_unstable();

        let machine_name = callback.machine_name.as_ref();
        let template_identity = identities.intern(&format!("template::{machine_name}"));
        let template_entry_id = identities.intern(machine_name);
        let template_callable = identities.intern(&format!("callable::{machine_name}"));

        let machine = &module.machines[machine_index];
        let Some(decl) = machine.declaration.as_ref() else {
            continue;
        };
        let base_commitment = decl.contract;
        let invalid_dependency = |detail| {
            terminal_check_tables::Refusal::at(
                terminal_check_tables::RefusalReason::ForeignIdentity,
                machine.id.into(),
                detail,
            )
        };
        let [
            suspension_dependency,
            blocking_dependency,
            trap,
            abort,
            termination_dependency,
        ] = terminal_semantics::calls::operational_dependencies::direct_with_forwarded(
            module,
            machine,
            &forwarded_calls,
            &forwarded_boundary_calls,
            |position| telescope.get(position as usize),
        )
        .map_err(invalid_dependency)?;
        let crash_dependencies = [trap, abort];
        let write_frame_dependency = terminal_semantics::closed_reach::body_write_dependency(
            module,
            machine,
            &forwarded_calls,
        )
        .map_err(invalid_dependency)?;

        module.identities = std::mem::take(identities).build();
        let template_commitment = terminal_psi::closed_reach_template_commitment(
            base_commitment,
            &telescope,
            &suspension_dependency,
            &blocking_dependency,
            &crash_dependencies,
            &termination_dependency,
            &write_frame_dependency,
            |service_id| {
                module
                    .service(service_id)
                    .and_then(|service| module.identities.text(service.identity))
            },
            |formal, fields| {
                terminal_semantics::borrowed_storage::portable_write_path(
                    module,
                    &module.machines[machine_index].contract,
                    formal,
                    fields,
                )
            },
        );
        *identities = std::mem::take(&mut module.identities).into_builder();
        let Ok(template_commitment) = template_commitment else {
            continue;
        };

        let mut specialization_commitment = template_commitment;
        let raw_id = owner_machine.get().to_le_bytes();
        for byte_index in 0..8 {
            specialization_commitment[byte_index] ^= raw_id[byte_index];
        }
        specialization_commitment[31] |= 0x01;

        if let Some(decl) = module.machines[machine_index].declaration.as_mut() {
            decl.specialization = Some(CheckedMachineSpecialization {
                capture: None,
                template: NominalDeclarationIdentity::new(template_identity),
                template_entry: NominalDeclarationIdentity::new(template_entry_id),
                template_callable,
                template_semantic_declaration: template_identity,
                commitment: specialization_commitment,
            });
        }
        module.machines[machine_index].closed_reach_application =
            terminal_psi::SlabOption::some(ClosedReachApplication {
                template_identity,
                template_base_commitment: base_commitment,
                template_commitment,
                suspension_dependency,
                blocking_dependency,
                crash_dependencies,
                termination_dependency,
                write_frame_dependency,
                specialization_commitment,
                parameter_kinds,
                telescope,
                capture: None,
                reach_dependency: ContractDependency {
                    concrete: concrete_services,
                    parameters: called_binders,
                },
                calls,
                forwarded_calls,
                forwarded_boundary_calls,
            });
        if !allow_idle {
            remaining = pending.len();
        }
    }
    Ok(())
}

fn apply_pre_extracted_boundary_slot_specs(
    specs: &[PreExtractedBoundarySlotSpec],
    module: &mut terminal_psi::TerminalModule,
    identities: &mut terminal_psi::TerminalIdentityTableBuilder,
) {
    if specs.is_empty() {
        return;
    }
    for spec in specs {
        let Some(machine_index) = module.machine_position(spec.machine_id) else {
            continue;
        };
        if module.machines[machine_index]
            .declaration
            .as_ref()
            .is_none_or(|decl| decl.specialization.is_some())
            || module.machines[machine_index]
                .closed_reach_application
                .is_some()
        {
            continue;
        }
        let template_name = spec.template_name.as_ref();
        let template_identity = identities.intern(template_name);
        let template_entry_id = identities.intern(&format!("{template_name}::entry"));

        let machine = &module.machines[machine_index];
        let Some(decl) = machine.declaration.as_ref() else {
            continue;
        };
        let template_callable = decl.callable;
        let Some(callable_text) = identities.text(template_callable).map(str::to_owned) else {
            continue;
        };

        let Ok(mut app_commitment) =
            application_identity::conformance_identity::MachineApplicationCommitment::new(
                &callable_text,
            )
        else {
            continue;
        };
        let mut built_ok = true;
        for parameter in &spec.telescope {
            match parameter {
                ClosedReachParameter::Type { argument } => {
                    if app_commitment.type_argument(argument).is_err() {
                        built_ok = false;
                        break;
                    }
                }
                ClosedReachParameter::Const { argument } => {
                    if app_commitment.const_argument(argument).is_err() {
                        built_ok = false;
                        break;
                    }
                }
                ClosedReachParameter::Machine(_) | ClosedReachParameter::Proposition { .. } => {
                    built_ok = false;
                    break;
                }
            }
        }
        if !built_ok {
            continue;
        }
        let specialization_commitment = app_commitment.finish();

        let mut base_hasher = wire::crypto::blake3::Hasher::new();
        base_hasher.update(b"omega.boundary_slot_template.v1\0");
        base_hasher.update(template_name.as_bytes());
        let mut base_commitment: [u8; 32] = *base_hasher.finalize().as_bytes();
        base_commitment[31] |= 0x01;

        let published_may_suspend = decl.published_may_suspend;
        let published_may_block = decl.published_may_block;
        let published_crashes =
            terminal_semantics::static_reach::crash_flags(&machine.crash_routes);
        let published_may_diverge =
            machine.contract.termination != semantic_vocabulary::Termination::Terminates;
        let concrete_services = machine.published_service_ceiling.clone();
        let suspension_dependency = ContractDependency {
            concrete: published_may_suspend,
            parameters: Vec::new(),
        };
        let blocking_dependency = ContractDependency {
            concrete: published_may_block,
            parameters: Vec::new(),
        };
        let crash_dependencies = [
            ContractDependency {
                concrete: published_crashes[0],
                parameters: Vec::new(),
            },
            ContractDependency {
                concrete: published_crashes[1],
                parameters: Vec::new(),
            },
        ];
        let termination_dependency = ContractDependency {
            concrete: published_may_diverge,
            parameters: Vec::new(),
        };
        let Ok(write_frame_dependency) =
            terminal_semantics::closed_reach::body_write_dependency(module, machine, &[])
        else {
            continue;
        };
        module.identities = std::mem::take(identities).build();
        let template_commitment = terminal_psi::closed_reach_template_commitment(
            base_commitment,
            &spec.telescope,
            &suspension_dependency,
            &blocking_dependency,
            &crash_dependencies,
            &termination_dependency,
            &write_frame_dependency,
            |service_id| {
                module
                    .service(service_id)
                    .and_then(|service| module.identities.text(service.identity))
            },
            |formal, fields| {
                terminal_semantics::borrowed_storage::portable_write_path(
                    module,
                    &module.machines[machine_index].contract,
                    formal,
                    fields,
                )
            },
        );
        *identities = std::mem::take(&mut module.identities).into_builder();
        let Ok(template_commitment) = template_commitment else {
            continue;
        };

        if let Some(decl_mut) = module.machines[machine_index].declaration.as_mut() {
            decl_mut.specialization = Some(CheckedMachineSpecialization {
                capture: None,
                template: NominalDeclarationIdentity::new(template_identity),
                template_entry: NominalDeclarationIdentity::new(template_entry_id),
                template_callable,
                template_semantic_declaration: template_identity,
                commitment: specialization_commitment,
            });
        }
        module.machines[machine_index].closed_reach_application =
            terminal_psi::SlabOption::some(ClosedReachApplication {
                template_identity,
                template_base_commitment: base_commitment,
                template_commitment,
                suspension_dependency,
                blocking_dependency,
                crash_dependencies,
                termination_dependency,
                write_frame_dependency,
                specialization_commitment,
                parameter_kinds: spec.parameter_kinds.clone(),
                telescope: spec.telescope.clone(),
                capture: None,
                reach_dependency: ContractDependency {
                    concrete: concrete_services,
                    parameters: Vec::new(),
                },
                calls: Vec::new(),
                forwarded_calls: Vec::new(),
                forwarded_boundary_calls: Vec::new(),
            });
    }
}

#[test]
fn static_callback_bounds_follow_linear_binder_and_plan_order() {
    use crate::side_table_lowering::test_inputs::*;
    use prepared_source::side_table::encode_spec_symbol;
    use syntax_trees::item::{StateSignature, TypeParameterKind};
    use syntax_trees::types::TypeReferenceNode;
    let mut syntax = syntax_trees::SyntaxTrees::new(source_text::SourceId(1));
    let result = make_named_type(&mut syntax, "u64");
    let signature = syntax.items.insert_state_signature(&StateSignature {
        name: make_identifier("apply", 1),
        return_type: result,
        ..Default::default()
    });
    let type_reference = syntax
        .type_references
        .insert(TypeReferenceNode::Callable { signature });
    let binder = TypeParameterKind::Const { type_reference };
    let mut owner = total_machine(make_identifier("owner", 10));
    owner.type_parameters = push_type_parameters(
        &mut syntax,
        &[("first", 20, binder.clone()), ("second", 30, binder)],
    );
    let owner_item = push_machine(
        &mut syntax,
        owner,
        Default::default(),
        result,
        Default::default(),
    );
    let target_item = push_machine(
        &mut syntax,
        total_machine(make_identifier("target", 40)),
        Default::default(),
        result,
        Default::default(),
    );
    let mut bundle = SideTableBundle::new(&syntax, 16);
    let arguments = [9, 4].map(|symbol| encode_spec_symbol(symbol).unwrap());
    let owner_spec = bundle
        .prepared
        .register_specialization(1, 0, false, &arguments, 0, 0)
        .unwrap();
    let symbols = [9, 4, 9, 4, 9];
    let specs: Vec<_> = symbols
        .iter()
        .enumerate()
        .map(|(index, &symbol)| {
            bundle
                .prepared
                .register_specialization(symbol, 1, false, &[index as u32 + 1], 0, 0)
                .unwrap()
        })
        .collect();
    bundle.prepared.record_visitors.extend([
        (owner_spec, specs[4]),
        (owner_spec, specs[0]),
        (owner_spec, specs[4]),
    ]);
    let mut context = bundle.context(&syntax);
    for (slot, spec) in std::iter::once(owner_spec)
        .chain(specs.iter().copied())
        .enumerate()
    {
        context.push_machine_plan(context::LoweredMachinePlan {
            machine_id: MachineId::new(slot as u64 + 1).unwrap(),
            spec_id: Some(spec),
            synthetic_spec: None,
            source: context::MachineSource::Item(if slot == 0 { owner_item } else { target_item }),
            state_index: 0,
            next_slot_for_source: None,
        });
    }
    let mut linear = Vec::new();
    for (binder, symbol) in [9, 4].into_iter().enumerate() {
        let selected = |spec| {
            bundle
                .prepared
                .record_visitors
                .contains(&(owner_spec, spec))
        };
        let restricted = specs
            .iter()
            .zip(symbols)
            .any(|(&spec, candidate)| candidate == symbol && selected(spec));
        for (slot, (&spec, candidate)) in specs.iter().zip(symbols).enumerate() {
            if candidate == symbol && (!restricted || selected(spec)) {
                linear.push((binder as u32, slot as u64 + 2));
            }
        }
    }
    let pre_sources = pre_extract_post_storage_sources(&context, &[], &[], &[], None);
    let output = assemble_post_storage(
        pre_sources,
        &VecDeque::new(),
        Vec::new(),
        std::mem::take(&mut context.callback_dependencies),
        Vec::new(),
        Vec::new(),
    );
    let indexed: Vec<_> = output
        .static_callback_bounds
        .iter()
        .map(|bound| (bound.param_index, bound.callee.get()))
        .collect();
    assert_eq!(linear, [(0, 2), (0, 6), (1, 3), (1, 5)]);
    assert_eq!(indexed, linear);
}

#[test]
fn sorted_conformance_member_index_preserves_first_match_order() {
    use crate::side_table_lowering::test_inputs::*;
    let syntax = syntax_trees::SyntaxTrees::new(source_text::SourceId(1));
    let bundle = SideTableBundle::new(&syntax, 8);
    let mut context = bundle.context(&syntax);
    let machine_first = MachineId::new(2).unwrap();
    let machine_second = MachineId::new(5).unwrap();
    let conformance_members = [
        SideTableLoweredConformanceMember {
            conformance_symbol_id: 50,
            requirement: None,
            machine_id: machine_second,
            boundary_id: None,
        },
        SideTableLoweredConformanceMember {
            conformance_symbol_id: 21,
            requirement: None,
            machine_id: machine_first,
            boundary_id: None,
        },
        SideTableLoweredConformanceMember {
            conformance_symbol_id: 29,
            requirement: None,
            machine_id: machine_first,
            boundary_id: None,
        },
    ];
    let make_callback = |body_machine| context::LoweredNativeCallback {
        registrar_boundary: BoundaryMachineId::new(1).unwrap(),
        generic_formal_ordinal: 0,
        static_machine_ordinal: 0,
        binder_id: semantic_vocabulary::StaticMachineBinderId::new(1).unwrap(),
        native_ordinal: 0,
        inbound_boundary: BoundaryMachineId::new(2).unwrap(),
        inbound_trait_symbol: 1,
        inbound_owner_name: std::sync::Arc::from("Inbound"),
        inbound_method_name: std::sync::Arc::from("handle"),
        body_machine,
        body_span: None,
    };
    let callbacks = [
        make_callback(machine_first),
        make_callback(machine_second),
        make_callback(MachineId::new(9).unwrap()),
    ];
    let pre_sources =
        pre_extract_post_storage_sources(&context, &[], &callbacks, &conformance_members, None);
    let output = assemble_post_storage(
        pre_sources,
        &VecDeque::new(),
        Vec::new(),
        std::mem::take(&mut context.callback_dependencies),
        Vec::new(),
        Vec::new(),
    );
    let resolved: Vec<u32> = output
        .native_callbacks
        .iter()
        .map(|entry| entry.conformance_symbol_id)
        .collect();
    assert_eq!(resolved, [21, 50, 9]);
}
