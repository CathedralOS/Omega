// Pre-extraction of post-storage sources before dropping frontend tables.

use super::*;
pub(in crate::side_table_lowering) use chi_internal::handoff::{
    PreExtractedBoundarySlotSpec, PreExtractedCallbackParameter, PreExtractedCallbackPlan,
    PreExtractedNativeCallback, PreExtractedPostStorageSources, PreExtractedStaticCallbackBound,
};
use semantic_vocabulary::MachineId;
use terminal_psi::ClosedReachParameter;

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
        let Some(machine_plan) = context.machine_plan(plan.owner_machine) else {
            continue;
        };
        let Some(declaration) = context.machine_decl(machine_plan.source) else {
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
                owner_machine: plan.owner_machine,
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
        candidate_static_callback_bounds.push((plan.owner_machine, bounds));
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
        let Some(&plan) = context.machine_plan(callback.owner_machine) else {
            continue;
        };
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
    let output = chi_to_lowered_program::assemble_post_storage(
        pre_sources,
        &std::collections::VecDeque::new(),
        Vec::new(),
        Vec::new(),
        std::mem::take(&mut context.callback_dependencies).into_handoff(),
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
        registrar_boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
        generic_formal_ordinal: 0,
        static_machine_ordinal: 0,
        binder_id: semantic_vocabulary::StaticMachineBinderId::new(1).unwrap(),
        native_ordinal: Some(0),
        inbound_boundary: semantic_vocabulary::BoundaryMachineId::new(2).unwrap(),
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
    let output = chi_to_lowered_program::assemble_post_storage(
        pre_sources,
        &std::collections::VecDeque::new(),
        Vec::new(),
        Vec::new(),
        std::mem::take(&mut context.callback_dependencies).into_handoff(),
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
