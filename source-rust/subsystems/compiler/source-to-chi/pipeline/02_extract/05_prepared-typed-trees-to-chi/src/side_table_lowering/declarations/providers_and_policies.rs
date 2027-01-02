// Support file for `side_table_lowering::declarations`: indexes selected provider conformance methods and plans specialized provider and calling-policy member machines.

use super::*;

pub(super) fn index_selected_provider_methods(
    context: &mut SideTableContext<'_>,
    bootstrap_machine: MachineId,
    providers: &[(u32, bool)],
) -> Checked<()> {
    let invalid =
        || Unserved::Machine("unresolved provider member selection").at_machine(bootstrap_machine);
    for &(symbol, explicit) in providers {
        let conformance = SymbolId::new(symbol).ok_or_else(invalid)?;
        let item = context.item_for_symbol(symbol).ok_or_else(invalid)?;
        let Item::Conformance(provider) = context.syntax.items.item(item) else {
            return Err(invalid());
        };
        let members = context.syntax.items.conformance_members(provider.members);
        for (ordinal, member) in members.iter().enumerate() {
            let ConformanceMember::Selection { requirement, .. } = member else {
                continue;
            };
            let requirement = context
                .boundary_requirement_for_member(
                    item,
                    symbol,
                    ordinal,
                    requirement.as_str(context.syntax),
                )
                .ok_or_else(invalid)?;
            let target = context
                .resolved
                .conformance_member_symbol(symbol, ordinal)
                .and_then(|member| context.resolved.selected_machine(member))
                .and_then(|machine| context.machine_source_for_symbol(machine.raw()));
            let Some(MachineSource::Item(implementation)) = target else {
                return Err(invalid());
            };
            context
                .selected_provider_methods
                .push(super::super::context::SelectedProviderMethod {
                    conformance,
                    requirement,
                    implementation,
                    explicit,
                });
        }
    }
    Ok(())
}

impl SideTableContext<'_> {
    pub(in crate::side_table_lowering) fn provider_arguments_match(
        &self,
        mapped_type_arguments: &[u32],
        mapped_const_overrides: &[(usize, u64)],
        spec_arguments: &[u32],
    ) -> bool {
        if mapped_type_arguments.len() != spec_arguments.len() {
            return false;
        }
        mapped_type_arguments
            .iter()
            .zip(spec_arguments.iter())
            .enumerate()
            .all(|(position, (&mapped, &actual))| {
                // Preparation encodes literal arguments as constant IDs.
                // Boundary inference can intern the same extent as a type
                // or retain only its override. Compare the resolved value
                // before treating an empty type slot as unconstrained.
                if let Some(&(_, extent)) = mapped_const_overrides
                    .iter()
                    .find(|&&(index, _)| index == position)
                {
                    return self.resolve_raw_const_arg_u64(actual) == Some(extent);
                }
                mapped == 0
                    || mapped == actual
                    || prepared_source::side_table::decode_spec_symbol(mapped).is_some_and(
                        |symbol| {
                            TypeId::new(actual)
                                .and_then(|ty| self.typed.type_pool.row(ty))
                                .is_some_and(|row| {
                                    matches!(
                                        row.kind,
                                        typed_trees::side_table::TypeKind::Data
                                            | typed_trees::side_table::TypeKind::GenericInstance
                                    ) && row.data_first == symbol
                                })
                        },
                    )
            })
    }
}

pub(super) fn plan_specialized_provider_conformance_members(
    context: &mut SideTableContext<'_>,
    signatures: &mut IdTable<MachineId, Signature>,
    machine_sources: &[(u32, MachineSource)],
    provider_conformance_symbols: &[(u32, bool)],
) -> Checked<()> {
    if provider_conformance_symbols.is_empty() || context.specialized_boundary_methods.is_empty() {
        return Ok(());
    }
    let specialized_boundaries = context.specialized_boundary_methods.clone();
    let mut conformance_members_by_item: arena::FlatFnvMap<(u32, u32), Vec<(u32, MachineSource)>> =
        arena::FlatFnvMap::new();
    for &(symbol, candidate) in machine_sources {
        if let MachineSource::ConformanceMember {
            conformance_item, ..
        } = candidate
        {
            let key = (
                conformance_item.arena_index(),
                conformance_item.generation(),
            );
            if let Some(entries) = conformance_members_by_item.get_mut(key) {
                entries.push((symbol, candidate));
            } else {
                conformance_members_by_item.insert(key, vec![(symbol, candidate)]);
            }
        }
    }
    let mut planned_by_source: arena::FlatFnvMap<
        MachineSource,
        Vec<semantic_vocabulary::BoundaryMachineId>,
    > = arena::FlatFnvMap::new();
    for plan in &context.machine_plans {
        if let Some(spec_index) = plan.synthetic_spec
            && let Some(boundary_id) = context.synthetic_conformance_specs[spec_index].boundary_id
        {
            if let Some(entries) = planned_by_source.get_mut(plan.source) {
                entries.push(boundary_id);
            } else {
                planned_by_source.insert(plan.source, vec![boundary_id]);
            }
        }
    }
    for &(conformance_symbol, _) in provider_conformance_symbols {
        let Some(conformance_item) = context.item_for_symbol(conformance_symbol) else {
            continue;
        };
        let Item::Conformance(conformance_def) = context.syntax.items.item(conformance_item) else {
            continue;
        };
        let conformance_type_parameters = context
            .syntax
            .items
            .type_parameters(conformance_def.type_parameters);
        let conformance_trait_arguments = context
            .syntax
            .type_references
            .type_reference_handles(conformance_def.trait_arguments);
        let Some(owner) = context.conformance_owner(conformance_item) else {
            continue;
        };
        let trait_param_count = context
            .item_for_symbol(owner.raw())
            .and_then(|item| match context.syntax.items.item(item) {
                Item::Trait(trait_def) => Some(trait_def.type_parameters.len()),
                _ => None,
            })
            .unwrap_or(0);
        for boundary_spec in &specialized_boundaries {
            if boundary_spec.requirement.owner != owner {
                continue;
            }
            let matching_member = conformance_members_by_item
                .get((
                    conformance_item.arena_index(),
                    conformance_item.generation(),
                ))
                .into_iter()
                .flatten()
                .copied()
                .find(|&(_, candidate)| {
                    context.machine_decl(candidate).is_some_and(|decl| {
                        let resolved_req = match candidate {
                            MachineSource::ConformanceMember { member_index, .. } => context
                                .boundary_requirement_for_member(
                                    conformance_item,
                                    conformance_symbol,
                                    member_index,
                                    decl.name.as_str(context.syntax),
                                ),
                            MachineSource::Item(_)
                            | MachineSource::TraitDefault { .. }
                            | MachineSource::MathematicalEquation { .. } => context
                                .boundary_requirement(
                                    conformance_item,
                                    decl.name.as_str(context.syntax),
                                ),
                        };
                        resolved_req == Some(boundary_spec.requirement)
                            && (!decl.type_parameters.is_empty()
                                || !conformance_type_parameters.is_empty())
                    })
                })
                .or_else(|| {
                    context
                        .selected_provider_methods
                        .iter()
                        .find(|method| {
                            method.conformance.raw() == conformance_symbol
                                && (method.requirement == boundary_spec.requirement
                                    || method.requirement.signature
                                        == boundary_spec.requirement.signature)
                        })
                        .and_then(|method| {
                            let candidate = MachineSource::Item(method.implementation);
                            let sym = context
                                .resolved
                                .item_symbol(context.dense_index, method.implementation)?;
                            context
                                .machine_decl(candidate)
                                .is_some_and(|decl| {
                                    !decl.type_parameters.is_empty()
                                        || !conformance_type_parameters.is_empty()
                                })
                                .then_some((sym.raw(), candidate))
                        })
                });
            let Some((member_symbol, member_source)) = matching_member else {
                continue;
            };
            let already_planned = planned_by_source
                .get(member_source)
                .is_some_and(|boundaries| boundaries.contains(&boundary_spec.boundary_id));
            if already_planned {
                continue;
            }
            let method_param_count = context
                .machine_decl(member_source)
                .map_or(0, |decl| decl.type_parameters.len());
            let matching_provider_selection =
                context.prepared_provider_selections.iter().find(|sel| {
                    sel.conformance_symbol_id == conformance_symbol
                        && sel.trait_symbol_id == owner.raw()
                        && (sel.subject_type_args.is_empty()
                            || (boundary_spec.type_args.len() >= sel.subject_type_args.len()
                                && boundary_spec.type_args[..sel.subject_type_args.len()]
                                    == sel.subject_type_args[..]
                                && (sel.subject_type_arg_domains.len()
                                    != sel.subject_type_args.len()
                                    || boundary_spec.type_arg_domains.len()
                                        >= sel.subject_type_arg_domains.len()
                                        && boundary_spec.type_arg_domains
                                            [..sel.subject_type_arg_domains.len()]
                                            .iter()
                                            .zip(sel.subject_type_arg_domains.iter())
                                            .all(|(lhs, rhs)| lhs.as_ref() == rhs.as_slice()))))
                });
            let has_applied_selection_for_conformance =
                context.prepared_provider_selections.iter().any(|sel| {
                    sel.conformance_symbol_id == conformance_symbol
                        && sel.trait_symbol_id == owner.raw()
                        && !sel.subject_type_args.is_empty()
                });
            if has_applied_selection_for_conformance && matching_provider_selection.is_none() {
                continue;
            }
            let (mapped_type_args, mapped_type_arg_refs, mapped_const_overrides) =
                if conformance_type_parameters.is_empty() && trait_param_count == 0 {
                    (
                        boundary_spec.type_args.to_vec(),
                        boundary_spec.type_arg_refs.to_vec(),
                        boundary_spec.const_overrides.to_vec(),
                    )
                } else {
                    // Boundary specializations index arguments by `[trait_params..., method_params...]`,
                    // while conformance members index by `[conformance_params..., method_params...]`.
                    // Match trait arguments to conformance parameters by name, fill any extra
                    // conformance parameters from the Build-selected provider application, then shift method args.
                    let conf_param_count = conformance_type_parameters.len();
                    let mut mapped_types = vec![0u32; conf_param_count + method_param_count];
                    let mut mapped_refs = vec![
                        syntax_trees::types::TypeReferenceHandle::invalid();
                        conf_param_count + method_param_count
                    ];
                    let mut mapped_consts: Vec<(usize, u64)> = Vec::new();
                    for (trait_idx, &arg_ref) in conformance_trait_arguments.iter().enumerate() {
                        if let syntax_trees::types::TypeReferenceNode::Named(ident) =
                            context.syntax.type_references.type_reference(arg_ref)
                        {
                            let arg_name = ident.as_str(context.syntax);
                            if let Some(conf_idx) = conformance_type_parameters
                                .iter()
                                .position(|param| param.name.as_str(context.syntax) == arg_name)
                            {
                                if let Some(&raw_ty) = boundary_spec.type_args.get(trait_idx)
                                    && raw_ty != 0
                                {
                                    mapped_types[conf_idx] = raw_ty;
                                }
                                if let Some(&arg_ref_handle) =
                                    boundary_spec.type_arg_refs.get(trait_idx)
                                    && arg_ref_handle.is_valid()
                                {
                                    mapped_refs[conf_idx] = arg_ref_handle;
                                }
                                if let Some(&(_, value)) = boundary_spec
                                    .const_overrides
                                    .iter()
                                    .find(|&&(param_index, _)| param_index == trait_idx)
                                    && !mapped_consts
                                        .iter()
                                        .any(|&(param_index, _)| param_index == conf_idx)
                                {
                                    mapped_consts.push((conf_idx, value));
                                }
                            }
                        }
                    }
                    if let Some(sel) = matching_provider_selection {
                        for conf_idx in 0..conf_param_count {
                            if mapped_types[conf_idx] == 0
                                && let Some(&raw_ty) = sel.provider_type_args.get(conf_idx)
                                && raw_ty != 0
                            {
                                mapped_types[conf_idx] = raw_ty;
                            }
                            if !mapped_refs[conf_idx].is_valid()
                                && let Some(&arg_ref_handle) =
                                    sel.provider_type_arg_refs.get(conf_idx)
                                && arg_ref_handle.is_valid()
                            {
                                mapped_refs[conf_idx] = arg_ref_handle;
                            }
                        }
                    }
                    for method_index in 0..method_param_count {
                        let src_idx = trait_param_count + method_index;
                        let destination_index = conf_param_count + method_index;
                        if let Some(&raw_ty) = boundary_spec.type_args.get(src_idx) {
                            mapped_types[destination_index] = raw_ty;
                        }
                        if let Some(&arg_ref_handle) = boundary_spec.type_arg_refs.get(src_idx)
                            && arg_ref_handle.is_valid()
                        {
                            mapped_refs[destination_index] = arg_ref_handle;
                        }
                        if let Some(&(_, value)) = boundary_spec
                            .const_overrides
                            .iter()
                            .find(|&&(param_index, _)| param_index == src_idx)
                            && !mapped_consts
                                .iter()
                                .any(|&(param_index, _)| param_index == destination_index)
                        {
                            mapped_consts.push((destination_index, value));
                        }
                    }
                    (mapped_types, mapped_refs, mapped_consts)
                };
            let matching_spec_id = (0..context.prepared.specialization_count()).find_map(|index| {
                let spec_id = SpecId::from_zero_based(index);
                let header = context.prepared.specialization(spec_id)?;
                let matches_member = header.declaration_symbol_id == member_symbol
                    || context.machine_source_for_symbol(header.declaration_symbol_id)
                        == Some(member_source);
                if !matches_member {
                    return None;
                }
                // Do not reuse a specialization plan already bound to a distinct boundary call.
                let already_claimed = context
                    .plans_for_source(member_source)
                    .any(|plan| plan.spec_id == Some(spec_id) && plan.synthetic_spec.is_some());
                if already_claimed {
                    return None;
                }
                let spec_arguments = context.prepared.specialization_type_args(spec_id);
                let compatible = context.provider_arguments_match(
                    &mapped_type_args,
                    &mapped_const_overrides,
                    spec_arguments,
                );
                compatible.then_some(spec_id)
            });
            let has_valid_arg_refs = mapped_type_arg_refs.iter().any(|handle| handle.is_valid());
            let synth_index = context.synthetic_conformance_specs.len();
            let mut symbolic_const_ordinals: Vec<usize> = Vec::new();
            let symbolic_const_params: Vec<(String, semantic_vocabulary::IntegerType)> =
                conformance_type_parameters
                    .iter()
                    .enumerate()
                    .filter_map(|(conf_idx, param)| {
                        let syntax_trees::item::TypeParameterKind::Const { type_reference } =
                            param.kind
                        else {
                            return None;
                        };
                        let pinned_in_override = mapped_const_overrides
                            .iter()
                            .any(|&(param_index, _)| param_index == conf_idx);
                        let pinned_in_type_argument = mapped_type_args
                            .get(conf_idx)
                            .copied()
                            .and_then(typed_trees::side_table::TypeId::new)
                            .and_then(|ty| context.typed.type_pool.row(ty))
                            .is_some_and(|row| {
                                row.kind == typed_trees::side_table::TypeKind::ConstInteger
                            });
                        if !pinned_in_override && !pinned_in_type_argument {
                            return None;
                        }
                        let integer_type = match context
                            .syntax
                            .type_references
                            .type_reference(type_reference)
                        {
                            syntax_trees::types::TypeReferenceNode::Named(ident) => {
                                match ident.as_str(context.syntax) {
                                    "u8" => semantic_vocabulary::IntegerType::new(
                                        semantic_vocabulary::IntegerSign::Unsigned,
                                        8,
                                    )
                                    .ok()?,
                                    "u16" => semantic_vocabulary::IntegerType::new(
                                        semantic_vocabulary::IntegerSign::Unsigned,
                                        16,
                                    )
                                    .ok()?,
                                    "u32" => semantic_vocabulary::IntegerType::new(
                                        semantic_vocabulary::IntegerSign::Unsigned,
                                        32,
                                    )
                                    .ok()?,
                                    "u64" => semantic_vocabulary::IntegerType::new(
                                        semantic_vocabulary::IntegerSign::Unsigned,
                                        64,
                                    )
                                    .ok()?,
                                    "i8" => semantic_vocabulary::IntegerType::new(
                                        semantic_vocabulary::IntegerSign::Signed,
                                        8,
                                    )
                                    .ok()?,
                                    "i16" => semantic_vocabulary::IntegerType::new(
                                        semantic_vocabulary::IntegerSign::Signed,
                                        16,
                                    )
                                    .ok()?,
                                    "i32" => semantic_vocabulary::IntegerType::new(
                                        semantic_vocabulary::IntegerSign::Signed,
                                        32,
                                    )
                                    .ok()?,
                                    "i64" => semantic_vocabulary::IntegerType::new(
                                        semantic_vocabulary::IntegerSign::Signed,
                                        64,
                                    )
                                    .ok()?,
                                    _ => return None,
                                }
                            }
                            _ => return None,
                        };
                        symbolic_const_ordinals.push(conf_idx);
                        Some((param.name.as_str(context.syntax).to_owned(), integer_type))
                    })
                    .collect();
            let mut symbolic_type_arguments = mapped_type_args.clone();
            for ord in symbolic_const_ordinals {
                if let Some(slot) = symbolic_type_arguments.get_mut(ord) {
                    *slot = 0;
                }
            }
            let symbolic_type_arg_refs = mapped_type_arg_refs.clone();
            let symbolic_method_consts: Vec<(usize, u64)> = mapped_const_overrides
                .iter()
                .copied()
                .filter(|&(param_index, _)| param_index >= conformance_type_parameters.len())
                .collect();
            context.synthetic_conformance_specs.push(
                super::super::context::SyntheticConformanceSpec {
                    type_args: std::sync::Arc::from(mapped_type_args),
                    type_arg_refs: std::sync::Arc::from(mapped_type_arg_refs),
                    const_overrides: std::sync::Arc::from(mapped_const_overrides.as_slice()),
                    boundary_id: Some(boundary_spec.boundary_id),
                    calling_policy_owner_trait: None,
                    symbolic_const_params: std::sync::Arc::from([]),
                },
            );
            if let Some(entries) = planned_by_source.get_mut(member_source) {
                entries.push(boundary_spec.boundary_id);
            } else {
                planned_by_source.insert(member_source, vec![boundary_spec.boundary_id]);
            }
            if !has_valid_arg_refs
                && let Some(existing_plan) = matching_spec_id.and_then(|spec_id| {
                    context.machine_plans.iter_mut().find(|plan| {
                        plan.source == member_source
                            && plan.spec_id == Some(spec_id)
                            && plan.synthetic_spec.is_none()
                    })
                })
            {
                existing_plan.synthetic_spec = Some(synth_index);
            } else {
                // Temporarily install this specialization's const overrides so state planning
                // evaluates dependent extents without leaking overrides into sibling plans.
                let prev_overrides =
                    std::mem::replace(&mut context.active_const_overrides, mapped_const_overrides);
                let plan_result = plan_machine_states(
                    context,
                    signatures,
                    member_source,
                    matching_spec_id,
                    Some(synth_index),
                    member_symbol,
                    false,
                );
                context.active_const_overrides = prev_overrides;
                plan_result?;
            }
            if !symbolic_const_params.is_empty() {
                let already_symbolic = context.plans_for_source(member_source).any(|plan| {
                    plan.synthetic_spec.is_some_and(|spec_index| {
                        !context.synthetic_conformance_specs[spec_index]
                            .symbolic_const_params
                            .is_empty()
                    })
                });
                if !already_symbolic {
                    let symbol_index = context.synthetic_conformance_specs.len();
                    context.synthetic_conformance_specs.push(
                        super::super::context::SyntheticConformanceSpec {
                            type_args: std::sync::Arc::from(symbolic_type_arguments),
                            type_arg_refs: std::sync::Arc::from(symbolic_type_arg_refs),
                            const_overrides: std::sync::Arc::from(
                                symbolic_method_consts.as_slice(),
                            ),
                            boundary_id: None,
                            calling_policy_owner_trait: None,
                            symbolic_const_params: symbolic_const_params
                                .into_iter()
                                .map(|(name, ty)| (std::sync::Arc::from(name), ty))
                                .collect(),
                        },
                    );
                    let prev_overrides = std::mem::replace(
                        &mut context.active_const_overrides,
                        symbolic_method_consts,
                    );
                    let symbol_result = plan_machine_states(
                        context,
                        signatures,
                        member_source,
                        None,
                        Some(symbol_index),
                        member_symbol,
                        false,
                    );
                    context.active_const_overrides = prev_overrides;
                    symbol_result?;
                }
            }
        }
    }
    Ok(())
}

pub(super) fn evaluate_calling_policy_const_argument(
    context: &SideTableContext<'_>,
    argument_ref: syntax_trees::types::TypeReferenceHandle,
) -> Option<u64> {
    match context.syntax.type_references.type_reference(argument_ref) {
        syntax_trees::types::TypeReferenceNode::ConstExpression(expr_handle) => {
            context.evaluate_const_u64_expression(*expr_handle, false, 0)
        }
        syntax_trees::types::TypeReferenceNode::Named(ident) => {
            // Stage 02 may not record a type symbol for a bare const name inside a policy
            // type argument; fall back to matching a root `Item::Const` in the same source file.
            let symbol = context
                .resolved
                .type_symbol(context.dense_index, argument_ref)
                .map(|id| id.raw())
                .or_else(|| {
                    let name = ident.as_str(context.syntax);
                    let source_id = ident.source_span().source_id;
                    context
                        .syntax
                        .root_item_handles()
                        .iter()
                        .find_map(|&handle| {
                            let Item::Const(constant) = context.syntax.root_item(handle) else {
                                return None;
                            };
                            if constant.name.as_str(context.syntax) == name
                                && constant.name.source_span().source_id == source_id
                            {
                                context
                                    .resolved
                                    .item_symbol(context.dense_index, handle)
                                    .map(|id| id.raw())
                            } else {
                                None
                            }
                        })
                })?;
            let item = context.item_for_symbol(symbol)?;
            let Item::Const(constant) = context.syntax.items.item(item) else {
                return None;
            };
            context.evaluate_const_u64_expression(constant.value(), false, 0)
        }
        _ => None,
    }
}

pub(super) fn plan_specialized_calling_policy_members(
    context: &mut SideTableContext<'_>,
    signatures: &mut IdTable<MachineId, Signature>,
    machine_sources: &[(u32, MachineSource)],
    calling_policy_specs: &[super::super::SideTableCallingPolicySpec],
) -> Checked<()> {
    if calling_policy_specs.is_empty() {
        return Ok(());
    }
    let bootstrap_machine = MachineId::new(1).expect("entry machine id");
    for spec in calling_policy_specs {
        let Some(conformance_item) = context.item_for_symbol(spec.policy_conformance_symbol) else {
            continue;
        };
        let Item::Conformance(conformance_def) = context.syntax.items.item(conformance_item) else {
            continue;
        };
        let conformance_type_parameters = context
            .syntax
            .items
            .type_parameters(conformance_def.type_parameters);
        if conformance_type_parameters.is_empty() {
            continue;
        }
        let Some((_, member_source)) = machine_sources
            .iter()
            .copied()
            .find(|&(sym, _)| sym == spec.policy_member_symbol.raw())
        else {
            continue;
        };
        let already_planned = context.plans_for_source(member_source).any(|plan| {
            plan.synthetic_spec.is_some_and(|spec_index| {
                context.synthetic_conformance_specs[spec_index].calling_policy_owner_trait
                    == Some(spec.owner_trait_symbol)
            })
        });
        if already_planned {
            continue;
        }
        let syntax_trees::types::TypeReferenceNode::Generic { arguments, .. } = context
            .syntax
            .type_references
            .type_reference(spec.policy_argument)
        else {
            return Err(Unserved::Machine(
                "generic CallingPolicy requires explicit type/const arguments",
            )
            .at_machine(bootstrap_machine));
        };
        let policy_arguments = context
            .syntax
            .type_references
            .type_reference_handles(*arguments);
        if policy_arguments.len() != conformance_type_parameters.len() {
            return Err(
                Unserved::Machine("generic CallingPolicy argument count mismatch")
                    .at_machine(bootstrap_machine),
            );
        }
        let mut mapped_types = vec![0u32; conformance_type_parameters.len()];
        let mut mapped_consts: Vec<(usize, u64)> = Vec::new();
        for (param_idx, (param, &arg_ref)) in conformance_type_parameters
            .iter()
            .zip(policy_arguments.iter())
            .enumerate()
        {
            match param.kind {
                syntax_trees::item::TypeParameterKind::Const { .. } => {
                    let Some(value) = evaluate_calling_policy_const_argument(context, arg_ref)
                    else {
                        return Err(Unserved::Machine(
                            "generic CallingPolicy const argument could not be evaluated",
                        )
                        .at_machine(bootstrap_machine));
                    };
                    mapped_consts.push((param_idx, value));
                }
                syntax_trees::item::TypeParameterKind::Type
                | syntax_trees::item::TypeParameterKind::SomeType => {
                    if let Some(slot) = context.dense_index.type_reference_slot(arg_ref)
                        && let Some(ty) = context.typed.type_reference_type(slot)
                    {
                        mapped_types[param_idx] = ty.raw();
                    }
                }
                _ => {
                    return Err(Unserved::Machine(
                        "unsupported generic CallingPolicy parameter kind",
                    )
                    .at_machine(bootstrap_machine));
                }
            }
        }
        let synth_index = context.synthetic_conformance_specs.len();
        context
            .synthetic_conformance_specs
            .push(super::super::context::SyntheticConformanceSpec {
                type_args: std::sync::Arc::from(mapped_types),
                type_arg_refs: std::sync::Arc::from([]),
                const_overrides: std::sync::Arc::from(mapped_consts.as_slice()),
                boundary_id: None,
                calling_policy_owner_trait: Some(spec.owner_trait_symbol),
                symbolic_const_params: std::sync::Arc::from([]),
            });
        let prev_overrides = std::mem::replace(&mut context.active_const_overrides, mapped_consts);
        let plan_result = plan_machine_states(
            context,
            signatures,
            member_source,
            None,
            Some(synth_index),
            spec.policy_member_symbol.raw(),
            false,
        );
        context.active_const_overrides = prev_overrides;
        plan_result?;
    }
    Ok(())
}
