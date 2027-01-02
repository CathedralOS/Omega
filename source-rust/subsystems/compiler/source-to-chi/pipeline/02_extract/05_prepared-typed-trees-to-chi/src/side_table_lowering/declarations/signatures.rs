// Multi-state machine planning, parameter/result signature lowering, generic parameter substitution, and recursive proof-data detection.

use super::*;

pub(super) fn plan_machine_states(
    context: &mut SideTableContext<'_>,
    signatures: &mut IdTable<MachineId, Signature>,
    source: MachineSource,
    spec_id: Option<SpecId>,
    synthetic_spec: Option<usize>,
    declaration_symbol_id: u32,
    is_monomorphic: bool,
) -> Checked<()> {
    let Some(machine_decl) = context.machine_decl(source) else {
        return Ok(());
    };
    if machine_decl.bodyless || machine_decl.boundary {
        return Ok(());
    }
    let record_erased_private = |context: &mut SideTableContext<'_>| {
        context.record_erased_private_machine(declaration_symbol_id);
    };
    let compiling_plan_entry = context
        .explicit_entry_spec
        .and_then(|entry| context.prepared.specialization(entry))
        .and_then(|entry| context.machine_source_for_symbol(entry.declaration_symbol_id))
        .is_some_and(|entry_source| super::super::views::is_plan(context, entry_source));
    if super::super::contracts::content::is_projection(context, machine_decl)
        || (super::super::views::is_plan(context, source) && !compiling_plan_entry)
    {
        record_erased_private(context);
        return Ok(());
    }
    let is_equation = matches!(source, MachineSource::MathematicalEquation { .. });
    if let MachineSource::MathematicalEquation { index } = source {
        let equation = &context.equations[index];
        let state = &equation.state;
        let mut visiting = Vec::new();
        let has_math_only_return = state.return_type.is_valid()
            && context
                .type_reference_type(state.return_type)
                .is_some_and(|ty| type_is_mathematical_only(context, ty, &mut visiting, 0));
        let has_math_only_param = context
            .syntax
            .items
            .state_parameters(state.parameters)
            .iter()
            .any(|&handle| {
                let formal = context.syntax.items.state_parameter(handle);
                if formal.relevance == language_core::BindingRelevance::Erased {
                    return false;
                }
                visiting.clear();
                formal.type_reference.is_valid()
                    && context
                        .type_reference_type(formal.type_reference)
                        .is_some_and(|ty| type_is_mathematical_only(context, ty, &mut visiting, 0))
            });
        if equation.has_non_ordinary_return
            || equation.has_non_ordinary_param
            || has_math_only_return
            || has_math_only_param
        {
            return Err(crate::reject(
                MachineId::new((signatures.len() + 1) as u64).expect("nonzero machine id"),
                crate::SourceOrigin::of(machine_decl.name.source_span()),
                format!(
                    "transparent machine equation `{}` has no executable realization",
                    machine_decl.name.as_str(context.syntax)
                ),
            ));
        }
    }
    let states = context.syntax.items.state_handles(machine_decl.states);
    if !is_equation
        && super::super::structural_laws::lower(
            context,
            machine_decl,
            declaration_symbol_id,
            MachineId::new((signatures.len() + 1) as u64).expect("nonzero machine id"),
        )?
    {
        record_erased_private(context);
        return Ok(());
    }
    if !is_equation && is_mathematical_proof_only_machine(context, machine_decl) {
        record_erased_private(context);
        return Ok(());
    }
    let state_count = states.len().max(1);
    let machine_name = machine_decl.name.as_str(context.syntax).to_owned();

    for state_index in 0..state_count {
        let machine_id = MachineId::new((signatures.len() + 1) as u64).expect("nonzero machine id");
        let state = context.machine_state(source, state_index);
        let plan = LoweredMachinePlan {
            machine_id,
            spec_id,
            synthetic_spec,
            source,
            state_index,
            next_slot_for_source: None,
        };
        let mut signature = lower_machine_signature(
            context,
            MachineSignatureRequest {
                plan: Some(plan),
                ..MachineSignatureRequest::new(
                    machine_id,
                    declaration_symbol_id,
                    machine_decl,
                    state,
                )
            },
        )?;

        if let Some(conformance_item) = source.conformance() {
            restrict_conformance_member_crash_ceiling(
                context,
                machine_id,
                conformance_item,
                &machine_name,
                &mut signature.crashes,
                crate::SourceOrigin::of(machine_decl.name.source_span()),
            )?;
            let member_requirement = match source {
                MachineSource::ConformanceMember { member_index, .. } => context
                    .resolved
                    .item_symbol(context.dense_index, conformance_item)
                    .and_then(|conf_sym| {
                        context.boundary_requirement_for_member(
                            conformance_item,
                            conf_sym.raw(),
                            member_index,
                            &machine_name,
                        )
                    })
                    .or_else(|| context.boundary_requirement(conformance_item, &machine_name)),
                MachineSource::Item(_)
                | MachineSource::TraitDefault { .. }
                | MachineSource::MathematicalEquation { .. } => {
                    context.boundary_requirement(conformance_item, &machine_name)
                }
            };
            if let Some(requirement) = member_requirement {
                let state_signature = context.syntax.items.state_signature(requirement.signature);
                let reaches_span = state_signature.service_reaches;
                // An installation-bound row is an upper bound. The
                // implementation's explicit selection, including reaches
                // none, supplies the actual effects replayed at settlement.
                if !reaches_span.is_empty()
                    && !(state_signature.service_reach_is_installation_bound
                        && !machine_decl.service_reach_keyword_source_spans.is_empty())
                {
                    let mut trait_param_names: Vec<&str> = Vec::new();
                    if let Some(trait_item) = context.item_for_symbol(requirement.owner.raw())
                        && let Item::Trait(trait_def) = context.syntax.items.item(trait_item)
                    {
                        trait_param_names.extend(
                            context
                                .syntax
                                .items
                                .type_parameters(trait_def.type_parameters)
                                .iter()
                                .map(|param| param.name.as_str(context.syntax)),
                        );
                    }
                    trait_param_names.extend(
                        context
                            .syntax
                            .items
                            .type_parameters(state_signature.type_parameters)
                            .iter()
                            .map(|param| param.name.as_str(context.syntax)),
                    );
                    let spec_type_arguments: Vec<u32> = if let Some(id) = spec_id {
                        context.prepared.specialization_type_args(id).to_vec()
                    } else if let Some(spec_index) = synthetic_spec {
                        context
                            .synthetic_conformance_specs
                            .get(spec_index)
                            .map(|spec| spec.type_args.to_vec())
                            .unwrap_or_default()
                    } else {
                        Vec::new()
                    };
                    let mut services = context.lower_service_reaches_in_scope(
                        reaches_span,
                        &trait_param_names,
                        &spec_type_arguments,
                    );
                    match &mut signature.reaches {
                        Ceiling::Authored(existing) => {
                            for service in services {
                                if !existing.contains(&service) {
                                    existing.push(service);
                                }
                            }
                        }
                        Ceiling::Inferred => {
                            services.sort_unstable();
                            services.dedup();
                            signature.reaches = Ceiling::Authored(services);
                        }
                    }
                }
            }
        }
        // The sealed overload establishes carrier eligibility. Prove the
        // count and representability at the use of the exact primitive.
        if let Some(spec) = spec_id
            && context.explicit_entry_spec != Some(spec)
            && let Some(operation) = exact_core_shift(context, machine_decl, &signature)
            && let &[value, count] = signature.parameters.as_ref()
        {
            context.exact_shifts.push((spec, operation, [value, count]));
            record_erased_private(context);
            return Ok(());
        }
        commit_planned_machine_state(
            context,
            signatures,
            plan,
            declaration_symbol_id,
            is_monomorphic,
            signature,
            None,
        );
    }
    Ok(())
}

pub(super) fn commit_planned_machine_state(
    context: &mut SideTableContext<'_>,
    signatures: &mut IdTable<MachineId, Signature>,
    plan: LoweredMachinePlan,
    declaration_symbol_id: u32,
    is_monomorphic: bool,
    signature: Signature,
    contract_output: Option<super::super::contracts::MachineContractOutput>,
) {
    let pushed_id = signatures.push(signature);
    debug_assert_eq!(pushed_id, plan.machine_id);
    if let Some((clause_calls, aligned_requires_texts, aligned_ensures_texts)) = contract_output {
        if !clause_calls.is_empty() {
            context.clause_calls.extend(clause_calls);
        }
        if !aligned_requires_texts.is_empty() || !aligned_ensures_texts.is_empty() {
            context.set_machine_contract_texts(
                plan.machine_id,
                aligned_requires_texts,
                aligned_ensures_texts,
            );
        }
    }
    if plan.state_index == 0 {
        if let Some(spec) = plan.spec_id {
            context.bind_spec_machine(spec, plan.machine_id);
        }
        if is_monomorphic && declaration_symbol_id != 0 {
            context.bind_symbol_machine(declaration_symbol_id, plan.machine_id);
        }
        if is_monomorphic && let MachineSource::Item(item_handle) = plan.source {
            context.bind_item_machine(item_handle, plan.machine_id);
        }
        // Inherited bodies are addressable only through their closed
        // specialization. They do not introduce a free machine name.
        if is_monomorphic
            && let MachineSource::ConformanceMember {
                conformance_item,
                member_index,
            } = plan.source
            && let Some(owner) = context
                .resolved
                .item_symbol(context.dense_index, conformance_item)
            && let Some(member) = context
                .resolved
                .conformance_member_symbol(owner.raw(), member_index)
        {
            context.bind_symbol_machine(member.raw(), plan.machine_id);
        }
    }
    context.push_machine_plan(plan);
}

pub(super) fn is_core_numeric_shift_candidate(
    context: &SideTableContext<'_>,
    declaration: &Machine,
) -> bool {
    use language_core::{OperatorSpelling, bundled_files::BundledFile};
    matches!(
        declaration.spelling,
        Some(OperatorSpelling::ShiftLeft | OperatorSpelling::ShiftRight)
    ) && context.sources.is_some_and(|sources| {
        sources.bundled_core_file(declaration.name.source_span().source_id)
            == Some(BundledFile::CoreNumericPolicy)
    })
}

pub(super) fn try_lower_planned_machine_state_read_only(
    context: &SideTableContext<'_>,
    plan: LoweredMachinePlan,
    declaration_symbol_id: u32,
    machine_decl: &Machine,
    state: Option<&State>,
    spec_type_args: &[u32],
) -> Checked<Option<(Signature, super::super::contracts::MachineContractOutput)>> {
    if plan.synthetic_spec.is_some()
        || spec_type_args
            .iter()
            .any(|&raw_arg| (raw_arg & 0x4000_0000) != 0)
    {
        return Ok(None);
    }
    let machine_id = plan.machine_id;
    let active_tparams =
        Some(context.effective_machine_type_parameters(Some(plan.source), machine_decl));
    let active_arg_refs = context.plan_type_arg_refs(Some(plan));
    let mut parameters = Vec::new();
    let mut erased = Vec::new();
    let mut borrowed = Vec::new();

    if let Some(state) = state {
        let equation_index = match plan.source {
            MachineSource::MathematicalEquation { index } => Some(index),
            MachineSource::Item(_)
            | MachineSource::ConformanceMember { .. }
            | MachineSource::TraitDefault { .. } => None,
        };
        let parameter_handles = context.syntax.items.state_parameters(state.parameters);
        for (param_index, &param_handle) in parameter_handles.iter().enumerate() {
            let parameter = context.syntax.items.state_parameter(param_handle);
            if super::super::indexed::family(context, parameter.type_reference).is_some()
                || (parameter.relevance == language_core::BindingRelevance::Erased
                    && !parameter.type_reference.is_valid()
                    && equation_index.is_some_and(|eq_index| {
                        context
                            .erased_equation_identity_endpoints(eq_index, param_index)
                            .is_some()
                    }))
            {
                if parameter.relevance != language_core::BindingRelevance::Erased {
                    return Err(Unserved::Parameter("runtime use of indexed evidence")
                        .at_machine(machine_id));
                }
                erased.push(parameters.len());
                parameters.push(crate::body::ValueType::plain(
                    semantic_vocabulary::ScalarType::BooleanBits(
                        semantic_vocabulary::BooleanWidth::BYTE,
                    ),
                ));
                continue;
            }
            let raw_type_id = context
                .type_reference_type(parameter.type_reference)
                .ok_or_else(|| {
                    Unserved::Parameter("parameter missing TypeId in TypedSideTable")
                        .at_machine(machine_id)
                })?;
            let concrete_type_id = resolve_machine_type_param_reference_in_scope(
                context,
                machine_decl,
                parameter.type_reference,
                raw_type_id,
                spec_type_args,
                active_tparams,
            );
            let Some(lowered_carrier) = context.lookup_parameter_carrier_read_only(
                machine_id,
                parameter.type_reference,
                concrete_type_id,
                spec_type_args,
                active_tparams,
                &active_arg_refs,
            )?
            else {
                return Ok(None);
            };
            let Some(mut value_type) = lowered_carrier else {
                continue;
            };
            if let crate::body::ValueType::Scalar(_, ref mut qualification) = value_type
                && qualification.policy.is_none()
                && let Some(policy) = context.policy_for_type_reference(parameter.type_reference)
            {
                qualification.policy = Some(policy);
            }
            let position = parameters.len();
            let syntax_ref_info = match context
                .syntax
                .type_references
                .type_reference(parameter.type_reference)
            {
                syntax_trees::types::TypeReferenceNode::Reference {
                    access, referee, ..
                } => {
                    let referent = if matches!(
                        context.syntax.type_references.type_reference(*referee),
                        syntax_trees::types::TypeReferenceNode::Slice { .. }
                    ) {
                        BorrowedReferent::Slice
                    } else {
                        BorrowedReferent::Value
                    };
                    Some((*access, referent))
                }
                _ => None,
            };
            let ref_info = syntax_ref_info.or_else(|| {
                context
                    .reference_access(concrete_type_id)
                    .map(|access| (access, BorrowedReferent::Value))
                    .or_else(|| {
                        context
                            .slice_reference_access(concrete_type_id)
                            .map(|access| (access, BorrowedReferent::Slice))
                    })
            });
            if let Some((access, referent)) = ref_info {
                let home = if referent == BorrowedReferent::Slice {
                    None
                } else {
                    match value_type {
                        crate::body::ValueType::Scalar(scalar, qualification) => {
                            if context
                                .lookup_scalar_element_record(scalar, qualification)
                                .is_none()
                            {
                                return Ok(None);
                            }
                            Some(context.scalar_home_identity(scalar, qualification))
                        }
                        crate::body::ValueType::Record(..) => None,
                    }
                };
                borrowed.push(Borrowed {
                    position,
                    proof_fields: std::sync::Arc::from(
                        reference_observations(context, parameter.relevance, access, value_type)
                            .ok_or_else(|| {
                                Unserved::Parameter(
                                    "erased reference requires shared scalar observations",
                                )
                                .at_machine(machine_id)
                            })?,
                    ),
                    access,
                    referent,
                    regions: Regions::NONE,
                    home,
                });
            }
            if parameter.relevance == language_core::BindingRelevance::Erased {
                erased.push(position);
            }
            parameters.push(value_type);
        }
        let type_parameters = context
            .syntax
            .items
            .type_parameters(machine_decl.type_parameters);
        for type_param in type_parameters {
            let syntax_trees::item::TypeParameterKind::Value { type_reference } = type_param.kind
            else {
                continue;
            };
            if super::super::contracts::is_theorem_type_parameter(context, type_param) {
                continue;
            }
            let raw_type_id = context.type_reference_type(type_reference).ok_or_else(|| {
                Unserved::Parameter("runtime value type parameter missing TypeId in TypedSideTable")
                    .at_machine(machine_id)
            })?;
            let concrete_type_id = resolve_machine_type_param_reference_in_scope(
                context,
                machine_decl,
                type_reference,
                raw_type_id,
                spec_type_args,
                active_tparams,
            );
            let Some(lowered_value) = context.lookup_type_for_reference_read_only(
                machine_id,
                type_reference,
                concrete_type_id,
                spec_type_args,
                active_tparams,
                &active_arg_refs,
            )?
            else {
                return Ok(None);
            };
            if let Some(mut value_type) = lowered_value {
                if let crate::body::ValueType::Scalar(_, ref mut qualification) = value_type
                    && qualification.policy.is_none()
                    && let Some(policy) = context.policy_for_type_reference(type_reference)
                {
                    qualification.policy = Some(policy);
                }
                parameters.push(value_type);
            }
        }
    } else if declaration_symbol_id != 0
        && let Some(machine_type_id) = context.typed.symbol_type(declaration_symbol_id - 1)
        && let Some(row) = context.typed.type_pool.row(machine_type_id)
        && row.kind == typed_trees::side_table::TypeKind::Machine
    {
        let raw_parameters = context
            .typed
            .type_pool
            .arguments_slice(row.data_first, row.data_second);
        for &raw_parameter_type in raw_parameters {
            if let Some(param_ty) = TypeId::new(raw_parameter_type) {
                let concrete = substitute_generic_param_in_scope(
                    context,
                    param_ty,
                    spec_type_args,
                    active_tparams,
                );
                let Some(lowered) = context.lookup_type_read_only(
                    machine_id,
                    concrete,
                    spec_type_args,
                    active_tparams,
                )?
                else {
                    return Ok(None);
                };
                if let Some(value_type) = lowered {
                    parameters.push(value_type);
                }
            }
        }
    }

    let result = if let Some(state) = state {
        if state.return_type.is_valid() {
            let raw_return_type =
                context
                    .type_reference_type(state.return_type)
                    .ok_or_else(|| {
                        Unserved::Type("machine return type missing TypeId in TypedSideTable")
                            .at_machine(machine_id)
                    })?;
            let concrete = resolve_machine_type_param_reference_in_scope(
                context,
                machine_decl,
                state.return_type,
                raw_return_type,
                spec_type_args,
                active_tparams,
            );
            let Some(mut return_type) = context.lookup_type_for_reference_read_only(
                machine_id,
                state.return_type,
                concrete,
                spec_type_args,
                active_tparams,
                &active_arg_refs,
            )?
            else {
                return Ok(None);
            };
            if let Some(crate::body::ValueType::Scalar(_, ref mut qualification)) = return_type
                && qualification.policy.is_none()
                && let Some(policy) = context.policy_for_type_reference(state.return_type)
            {
                qualification.policy = Some(policy);
            }
            let is_slice_or_ref_record = matches!(
                return_type,
                Some(crate::body::ValueType::Record(rec_id, _, _))
                    if matches!(
                        context.records.get(rec_id).map(|rec| &rec.shape),
                        Some(
                            StorageShape::ByteSequence(
                                terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                            ) | StorageShape::ElementView { .. }
                                | StorageShape::Reference { .. }
                        )
                    )
            );
            let syntax_return_ref_access = match context
                .syntax
                .type_references
                .type_reference(state.return_type)
            {
                syntax_trees::types::TypeReferenceNode::Reference {
                    access, referee, ..
                } if !matches!(
                    context.syntax.type_references.type_reference(*referee),
                    syntax_trees::types::TypeReferenceNode::Slice { .. }
                ) =>
                {
                    Some(*access)
                }
                _ => None,
            };
            if !is_slice_or_ref_record
                && let Some(referent_ty) = return_type
                && let Some(ref_access) =
                    syntax_return_ref_access.or_else(|| context.reference_access(concrete))
            {
                let structural_access = match ref_access {
                    language_core::ReferenceAccess::Shared => {
                        terminal_psi::StructuralAccess::SharedBorrow
                    }
                    language_core::ReferenceAccess::Mutable => {
                        terminal_psi::StructuralAccess::MutableBorrow
                    }
                    language_core::ReferenceAccess::WriteOnly => {
                        terminal_psi::StructuralAccess::WriteOnlyBorrow
                    }
                };
                let Some(ref_record_id) =
                    context.lookup_reference_record(machine_id, referent_ty, structural_access)?
                else {
                    return Ok(None);
                };
                return_type = Some(crate::body::ValueType::Record(
                    ref_record_id,
                    referent_ty.qualification(),
                    Regions::NONE,
                ));
            }
            return_type
        } else {
            None
        }
    } else {
        None
    };

    let crashes = if machine_decl.declares_no_crash_route || machine_decl.is_public {
        CrashCeiling::Authored(Vec::new())
    } else {
        CrashCeiling::Inferred
    };

    let dependencies = context.callback_dependencies.for_plan(context, Some(plan));
    let base_terminates = machine_decl.terminates_guarantee
        || !machine_decl.ranking_subjects.is_empty()
        || dependencies.terminates_premise;
    let has_unmet_callback_term_premise = context
        .callback_dependencies
        .has_unmet_termination_premise_for_plan(context, Some(plan));
    let termination = if base_terminates && !has_unmet_callback_term_premise {
        Termination::Promised
    } else {
        Termination::Silent
    };
    let operational = OperationalCeilings {
        suspension: (!dependencies.suspends || !machine_decl.suspends)
            .then_some(machine_decl.suspends),
        blocking: (!dependencies.blocks || !machine_decl.blocks).then_some(machine_decl.blocks),
        must_suspend: machine_decl.suspend_modality == language_core::OperationalModality::Must,
        must_block: machine_decl.block_modality == language_core::OperationalModality::Must,
        must_crash: false,
    };

    // Authored invocations intern service keys, so they lower serially.
    let invokes = if !machine_decl.invokes.is_empty() {
        return Ok(None);
    } else if machine_decl.bodyless || machine_decl.boundary {
        Ceiling::Authored(Vec::new())
    } else {
        Ceiling::Inferred
    };

    let reaches = if !machine_decl.service_reaches.is_empty() {
        let mut param_names: Vec<&str> = Vec::new();
        if let Some(conformance_item) = plan.source.conformance()
            && let Item::Conformance(conformance_def) = context.syntax.items.item(conformance_item)
        {
            param_names.extend(
                context
                    .syntax
                    .items
                    .type_parameters(conformance_def.type_parameters)
                    .iter()
                    .map(|parameter| parameter.name.as_str(context.syntax)),
            );
        }
        param_names.extend(
            context
                .syntax
                .items
                .type_parameters(machine_decl.type_parameters)
                .iter()
                .map(|parameter| parameter.name.as_str(context.syntax)),
        );
        let Some(services) = context.lookup_service_reaches_in_scope(
            machine_decl.service_reaches,
            &param_names,
            spec_type_args,
        ) else {
            return Ok(None);
        };
        Ceiling::Authored(services)
    } else if !machine_decl.service_reach_keyword_source_spans.is_empty()
        || (machine_decl.is_public && (machine_decl.bodyless || machine_decl.boundary))
    {
        Ceiling::Authored(Vec::new())
    } else {
        Ceiling::Inferred
    };

    let mut signature = Signature {
        operational,
        parameters: std::sync::Arc::from(parameters),
        erased: std::sync::Arc::from(erased),
        borrowed: std::sync::Arc::from(borrowed),
        result,
        membership_requires: std::sync::Arc::from([]),
        membership_ensures: std::sync::Arc::from([]),
        termination_premises: std::sync::Arc::from([]),
        content_ensures: std::sync::Arc::from([]),
        requires: std::sync::Arc::from([]),
        ensures: std::sync::Arc::from([]),
        crashes,
        reaches,
        invokes,
        termination,
        ranking: None,
    };

    let Some(contract_output) = lower_machine_contracts_read_only(
        context,
        None,
        super::super::contracts::MachineContractTarget {
            machine_id,
            conformance: plan.source.conformance(),
            spec_type_args,
            machine_decl,
            state,
            equation_index: match plan.source {
                MachineSource::MathematicalEquation { index } => Some(index),
                MachineSource::Item(_)
                | MachineSource::ConformanceMember { .. }
                | MachineSource::TraitDefault { .. } => None,
            },
        },
        &mut signature,
    )?
    else {
        return Ok(None);
    };

    if let Some(conformance_item) = plan.source.conformance() {
        let machine_name = machine_decl.name.as_str(context.syntax);
        restrict_conformance_member_crash_ceiling(
            context,
            machine_id,
            conformance_item,
            machine_name,
            &mut signature.crashes,
            crate::SourceOrigin::of(machine_decl.name.source_span()),
        )?;
        let member_requirement = match plan.source {
            MachineSource::ConformanceMember { member_index, .. } => context
                .resolved
                .item_symbol(context.dense_index, conformance_item)
                .and_then(|conf_sym| {
                    context.boundary_requirement_for_member(
                        conformance_item,
                        conf_sym.raw(),
                        member_index,
                        machine_name,
                    )
                })
                .or_else(|| context.boundary_requirement(conformance_item, machine_name)),
            MachineSource::Item(_)
            | MachineSource::TraitDefault { .. }
            | MachineSource::MathematicalEquation { .. } => {
                context.boundary_requirement(conformance_item, machine_name)
            }
        };
        if let Some(requirement) = member_requirement {
            let state_signature = context.syntax.items.state_signature(requirement.signature);
            let reaches_span = state_signature.service_reaches;
            if !reaches_span.is_empty() {
                let mut trait_param_names: Vec<&str> = Vec::new();
                if let Some(trait_item) = context.item_for_symbol(requirement.owner.raw())
                    && let Item::Trait(trait_def) = context.syntax.items.item(trait_item)
                {
                    trait_param_names.extend(
                        context
                            .syntax
                            .items
                            .type_parameters(trait_def.type_parameters)
                            .iter()
                            .map(|param| param.name.as_str(context.syntax)),
                    );
                }
                trait_param_names.extend(
                    context
                        .syntax
                        .items
                        .type_parameters(state_signature.type_parameters)
                        .iter()
                        .map(|param| param.name.as_str(context.syntax)),
                );
                let Some(mut services) = context.lookup_service_reaches_in_scope(
                    reaches_span,
                    &trait_param_names,
                    spec_type_args,
                ) else {
                    return Ok(None);
                };
                match &mut signature.reaches {
                    Ceiling::Authored(existing) => {
                        for service in services {
                            if !existing.contains(&service) {
                                existing.push(service);
                            }
                        }
                    }
                    Ceiling::Inferred => {
                        services.sort_unstable();
                        services.dedup();
                        signature.reaches = Ceiling::Authored(services);
                    }
                }
            }
        }
    }

    Ok(Some((signature, contract_output)))
}

fn exact_core_shift(
    context: &SideTableContext<'_>,
    declaration: &Machine,
    signature: &Signature,
) -> Option<crate::body::Strict> {
    use language_core::{OperatorSpelling, bundled_files::BundledFile};
    use semantic_vocabulary::{ClosedIntegerType, Proposition, ScalarType};
    let spelling = declaration.spelling?;
    let &[value, count] = signature.parameters.as_ref() else {
        return None;
    };
    if context
        .sources?
        .bundled_core_file(declaration.name.source_span().source_id)
        != Some(BundledFile::CoreNumericPolicy)
        || value.qualification() != crate::body::Qualification::NONE
        || signature.result != Some(value)
        || !signature
            .requires
            .iter()
            .all(|clause| matches!(clause, Proposition::Truth))
        || !signature.ensures.is_empty()
    {
        return None;
    }
    for operand in [value, count] {
        let ScalarType::Integer(carrier) = operand.scalar()? else {
            return None;
        };
        ClosedIntegerType::try_from(carrier).ok()?;
    }
    match spelling {
        OperatorSpelling::ShiftLeft => Some(crate::body::Strict::ShiftLeft),
        OperatorSpelling::ShiftRight => Some(crate::body::Strict::ShiftRight),
        _ => None,
    }
}

pub(super) fn lower_signature_result(
    context: &mut SideTableContext<'_>,
    machine_id: MachineId,
    type_reference: syntax_trees::types::TypeReferenceHandle,
    concrete: TypeId,
    type_arguments: &[u32],
) -> Checked<Option<crate::body::ValueType>> {
    let mut return_type =
        context.lower_type_for_reference(machine_id, type_reference, concrete, type_arguments)?;
    if let Some(crate::body::ValueType::Scalar(_, ref mut qualification)) = return_type
        && qualification.policy.is_none()
        && let Some(policy) = context.policy_for_type_reference(type_reference)
    {
        qualification.policy = Some(policy);
    }
    let is_slice_or_ref_record = matches!(
        return_type,
        Some(crate::body::ValueType::Record(rec_id, _, _))
            if matches!(
                context.records.get(rec_id).map(|rec| &rec.shape),
                Some(
                    StorageShape::ByteSequence(
                        terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                    ) | StorageShape::ElementView { .. }
                        | StorageShape::Reference { .. }
                )
            )
    );
    let syntax_return_ref_access = match context
        .syntax
        .type_references
        .type_reference(type_reference)
    {
        syntax_trees::types::TypeReferenceNode::Reference {
            access, referee, ..
        } if !matches!(
            context.syntax.type_references.type_reference(*referee),
            syntax_trees::types::TypeReferenceNode::Slice { .. }
        ) =>
        {
            Some(*access)
        }
        _ => None,
    };
    if !is_slice_or_ref_record
        && let Some(referent_ty) = return_type
        && let Some(ref_access) =
            syntax_return_ref_access.or_else(|| context.reference_access(concrete))
    {
        let structural_access = match ref_access {
            language_core::ReferenceAccess::Shared => terminal_psi::StructuralAccess::SharedBorrow,
            language_core::ReferenceAccess::Mutable => {
                terminal_psi::StructuralAccess::MutableBorrow
            }
            language_core::ReferenceAccess::WriteOnly => {
                terminal_psi::StructuralAccess::WriteOnlyBorrow
            }
        };
        let ref_record_id =
            context.intern_reference_record(machine_id, referent_ty, structural_access)?;
        return_type = Some(crate::body::ValueType::Record(
            ref_record_id,
            referent_ty.qualification(),
            Regions::NONE,
        ));
    }
    Ok(return_type)
}

pub(super) type ProofField = (
    Option<semantic_vocabulary::StructuralFieldId>,
    semantic_vocabulary::ScalarType,
);

// The checker numbers proof scalars consecutively in declaration order.
// Never omit an unsupported field, which would shift later observations.
pub(super) fn reference_observations(
    context: &SideTableContext<'_>,
    relevance: language_core::BindingRelevance,
    access: language_core::ReferenceAccess,
    value_type: crate::body::ValueType,
) -> Option<Vec<ProofField>> {
    if relevance != language_core::BindingRelevance::Erased {
        return Some(Vec::new());
    }
    if access != language_core::ReferenceAccess::Shared {
        return None;
    }
    match value_type {
        crate::body::ValueType::Scalar(scalar, _) => Some(vec![(None, scalar)]),
        crate::body::ValueType::Record(record, ..) => {
            let StorageShape::Record(fields) = &context.records.get(record)?.shape else {
                return None;
            };
            fields
                .iter()
                .map(|field| Some((Some(field.id), field.value_type.scalar()?)))
                .collect()
        }
    }
}

pub(in crate::side_table_lowering) fn register_specialized_boundary_machine(
    context: &mut SideTableContext<'_>,
    machine_id: MachineId,
    symbol_id: u32,
    machine_declaration: &Machine,
    spec_type_arguments: &[u32],
    spec_type_arg_refs: &[syntax_trees::types::TypeReferenceHandle],
) -> Checked<semantic_vocabulary::BoundaryMachineId> {
    let prev_active_arg_refs = std::mem::replace(
        &mut context.active_spec_type_arg_refs,
        spec_type_arg_refs.to_vec(),
    );
    let states = context
        .syntax
        .items
        .state_handles(machine_declaration.states);
    let first_state = states
        .first()
        .map(|&state_handle| context.syntax.items.state(state_handle));
    let result = lower_machine_signature(
        context,
        MachineSignatureRequest {
            explicit_type_args: Some(spec_type_arguments),
            ..MachineSignatureRequest::new(machine_id, symbol_id, machine_declaration, first_state)
        },
    );
    context.active_spec_type_arg_refs = prev_active_arg_refs;
    let mut signature = result?;
    if matches!(signature.crashes, CrashCeiling::Inferred) {
        signature.crashes = CrashCeiling::DeclaredNone;
    }
    let lifecycle_op = match machine_declaration.name.as_str(context.syntax) {
        "view_backing_from_profile" | "view_backing_mut_from_profile" => {
            Some(terminal_psi::TerminalAccessLifecycleOperation::View)
        }
        _ => None,
    };
    let is_core_access = context.sources.and_then(|sources| {
        sources.bundled_core_file(machine_declaration.name.source_span().source_id)
    }) == Some(language_core::bundled_files::BundledFile::CoreAccess);
    let lifecycle_info = if let Some(operation) = lifecycle_op
        && is_core_access
        && let Some(crate::body::ValueType::Record(extent_carrier, ..)) =
            signature.parameters.first().copied()
        && let Some(crate::body::ValueType::Record(profile_carrier, ..)) =
            signature.parameters.last().copied()
    {
        let extent_carrier = match context.records.get(extent_carrier).map(|row| &row.shape) {
            Some(StorageShape::Reference { referent, .. }) => *referent,
            _ => extent_carrier,
        };
        let profile_carrier = match context.records.get(profile_carrier).map(|row| &row.shape) {
            Some(StorageShape::Reference { referent, .. }) => *referent,
            _ => profile_carrier,
        };
        let view_ref = spec_type_arg_refs.first().copied().unwrap_or_default();
        if matches!(spec_type_arguments.len(), 2 | 3)
            && let Some(view_ty_id) = typed_trees::side_table::TypeId::new(spec_type_arguments[0])
            && let Some(crate::body::ValueType::Record(view_carrier, ..)) =
                context.lower_type_for_reference(machine_id, view_ref, view_ty_id, &[])?
        {
            Some((
                operation,
                extent_carrier,
                profile_carrier,
                view_carrier,
                spec_type_arguments[1],
            ))
        } else {
            None
        }
    } else {
        None
    };
    let boundary_name = machine_declaration.name.as_str(context.syntax).to_owned();
    let boundary_id = context.register_boundary(
        symbol_id,
        None,
        boundary_name,
        signature,
        crate::declare::boundary_sources::BoundaryOrigin::Authored(
            machine_declaration.name.source_span(),
        ),
    );
    let has_lifecycle_plan = lifecycle_info.is_some();
    if let Some((operation, extent_carrier, profile_carrier, schema, role_type)) = lifecycle_info
        && !context
            .access_lifecycles
            .iter()
            .any(|existing| existing.boundary == boundary_id)
    {
        context
            .access_lifecycles
            .push(crate::read::access_views::ReadAccessLifecycle {
                boundary: boundary_id,
                operation,
                target: crate::read::access_views::ReadAccessLifecycleTarget::Resident {
                    extent_carrier,
                    schema,
                },
                profile_carrier,
                role_types: vec![role_type],
            });
    }
    if let Some(state) = first_state {
        let syntax = context.syntax;
        let lifetime_inputs = boundary_result_lifetime_inputs(
            syntax,
            syntax.items.state_parameters(state.parameters),
            state.return_type,
        );
        if let Some(boundary) = context.boundaries.rows.get_mut(boundary_id) {
            boundary.result_lifetime_inputs = lifetime_inputs;
        }
    }
    if let Some(intrinsic) = SymbolId::new(symbol_id)
        .and_then(|symbol| context.resolved.sealed_boundary_intrinsic(symbol))
        && let Some(execution) =
            super::boundary_methods::checked_boundary_execution_from_intrinsic(intrinsic, None)
        && (has_lifecycle_plan
            || !matches!(
                execution,
                terminal_psi::CheckedBoundaryExecution::AccessView
            ))
        && let Some(boundary) = context.boundaries.rows.get_mut(boundary_id)
    {
        boundary.execution = Some(execution);
    }
    if machine_declaration.terminates_guarantee
        && let Some(boundary) = context.boundaries.rows.get_mut(boundary_id)
    {
        boundary.envelope.termination = terminal_psi::TerminalCallableTermination::Terminates {
            premises: Vec::new(),
        };
    }
    Ok(boundary_id)
}

pub(crate) struct MachineSignatureRequest<'a> {
    pub(crate) machine_id: MachineId,
    pub(crate) declaration_symbol_id: u32,
    pub(crate) machine_decl: &'a Machine,
    pub(crate) state: Option<&'a State>,
    pub(crate) plan: Option<LoweredMachinePlan>,
    pub(crate) signatures: Option<&'a arena::IdTable<MachineId, Signature>>,
    pub(crate) explicit_type_args: Option<&'a [u32]>,
}

impl<'a> MachineSignatureRequest<'a> {
    pub(crate) fn new(
        machine_id: MachineId,
        declaration_symbol_id: u32,
        machine_decl: &'a Machine,
        state: Option<&'a State>,
    ) -> Self {
        Self {
            machine_id,
            declaration_symbol_id,
            machine_decl,
            state,
            plan: None,
            signatures: None,
            explicit_type_args: None,
        }
    }
}

pub(crate) fn lower_machine_signature(
    context: &mut SideTableContext<'_>,
    request: MachineSignatureRequest<'_>,
) -> Checked<Signature> {
    let MachineSignatureRequest {
        machine_id,
        declaration_symbol_id,
        machine_decl,
        state,
        plan,
        signatures,
        explicit_type_args,
    } = request;
    let prev_active_tparams = context.active_type_parameters;
    let prev_active_arg_refs = if explicit_type_args.is_none() {
        let next_arg_refs = context.plan_type_arg_refs(plan);
        Some(std::mem::replace(
            &mut context.active_spec_type_arg_refs,
            next_arg_refs,
        ))
    } else {
        None
    };
    let source = plan
        .map(|plan| plan.source)
        .or_else(|| context.machine_source_for_symbol(declaration_symbol_id));
    let prev_active_machine_tparams = context.active_machine_type_parameters;
    context.active_type_parameters =
        Some(context.effective_machine_type_parameters(source, machine_decl));
    context.active_machine_type_parameters = context.active_type_parameters;
    let spec_id = plan.and_then(|plan| plan.spec_id);
    let synthetic_spec = plan.and_then(|plan| plan.synthetic_spec);
    let spec_type_arguments: Vec<u32> = if let Some(explicit) = explicit_type_args {
        explicit.to_vec()
    } else if let Some(id) = spec_id {
        context.prepared.specialization_type_args(id).to_vec()
    } else if let Some(synth_idx) = synthetic_spec {
        context
            .synthetic_conformance_specs
            .get(synth_idx)
            .map(|spec| spec.type_args.to_vec())
            .unwrap_or_default()
    } else {
        Vec::new()
    };
    let result = lower_machine_signature_body(
        context,
        signatures,
        MachineSignatureTarget {
            machine_id,
            machine_decl,
            declaration_symbol_id,
            state,
        },
        plan,
        spec_type_arguments,
    );
    context.active_type_parameters = prev_active_tparams;
    context.active_machine_type_parameters = prev_active_machine_tparams;
    if let Some(prev) = prev_active_arg_refs {
        context.active_spec_type_arg_refs = prev;
    }
    result
}

#[derive(Clone, Copy)]
struct MachineSignatureTarget<'a> {
    machine_id: MachineId,
    machine_decl: &'a Machine,
    declaration_symbol_id: u32,
    state: Option<&'a State>,
}

fn lower_machine_signature_body(
    context: &mut SideTableContext<'_>,
    signatures: Option<&arena::IdTable<MachineId, Signature>>,
    target: MachineSignatureTarget<'_>,
    plan: Option<LoweredMachinePlan>,
    spec_type_args: Vec<u32>,
) -> Checked<Signature> {
    let MachineSignatureTarget {
        machine_id,
        machine_decl,
        declaration_symbol_id,
        state,
    } = target;
    let mut parameters = Vec::new();
    let mut erased = Vec::new();
    let mut borrowed = Vec::new();

    if let Some(state) = state {
        let equation_index = plan.and_then(|plan| match plan.source {
            MachineSource::MathematicalEquation { index } => Some(index),
            MachineSource::Item(_)
            | MachineSource::ConformanceMember { .. }
            | MachineSource::TraitDefault { .. } => None,
        });
        let parameter_handles = context.syntax.items.state_parameters(state.parameters);
        for (param_index, &param_handle) in parameter_handles.iter().enumerate() {
            let parameter = context.syntax.items.state_parameter(param_handle);
            // Value-indexed mathematical families have no runtime storage: erased formals
            // occupy a placeholder `bool` slot in `erased`, and runtime uses fail closed.
            if super::super::indexed::family(context, parameter.type_reference).is_some()
                || (parameter.relevance == language_core::BindingRelevance::Erased
                    && !parameter.type_reference.is_valid()
                    && equation_index.is_some_and(|eq_index| {
                        context
                            .erased_equation_identity_endpoints(eq_index, param_index)
                            .is_some()
                    }))
            {
                if parameter.relevance != language_core::BindingRelevance::Erased {
                    return Err(Unserved::Parameter("runtime use of indexed evidence")
                        .at_machine(machine_id));
                }
                erased.push(parameters.len());
                parameters.push(crate::body::ValueType::plain(
                    semantic_vocabulary::ScalarType::BooleanBits(
                        semantic_vocabulary::BooleanWidth::BYTE,
                    ),
                ));
                continue;
            }
            let raw_type_id = context
                .type_reference_type(parameter.type_reference)
                .ok_or_else(|| {
                    Unserved::Parameter("parameter missing TypeId in TypedSideTable")
                        .at_machine(machine_id)
                })?;
            let concrete_type_id = resolve_machine_type_param_reference(
                context,
                machine_decl,
                parameter.type_reference,
                raw_type_id,
                &spec_type_args,
            );
            let Some(mut value_type) = context.lower_parameter_carrier(
                machine_id,
                parameter.type_reference,
                concrete_type_id,
                &spec_type_args,
            )?
            else {
                // Zero-sized unit parameter (`()`) carries no runtime storage slot
                // (e.g. reflection compiler primitives `callable(declaration: ())`).
                continue;
            };
            if let crate::body::ValueType::Scalar(_, ref mut qualification) = value_type
                && qualification.policy.is_none()
                && let Some(policy) = context.policy_for_type_reference(parameter.type_reference)
            {
                qualification.policy = Some(policy);
            }
            let position = parameters.len();
            let syntax_ref_info = match context
                .syntax
                .type_references
                .type_reference(parameter.type_reference)
            {
                syntax_trees::types::TypeReferenceNode::Reference {
                    access, referee, ..
                } => {
                    let referent = if matches!(
                        context.syntax.type_references.type_reference(*referee),
                        syntax_trees::types::TypeReferenceNode::Slice { .. }
                    ) {
                        BorrowedReferent::Slice
                    } else {
                        BorrowedReferent::Value
                    };
                    Some((*access, referent))
                }
                _ => None,
            };
            let ref_info = syntax_ref_info.or_else(|| {
                context
                    .reference_access(concrete_type_id)
                    .map(|access| (access, BorrowedReferent::Value))
                    .or_else(|| {
                        context
                            .slice_reference_access(concrete_type_id)
                            .map(|access| (access, BorrowedReferent::Slice))
                    })
            });
            if let Some((access, referent)) = ref_info {
                let home = if referent == BorrowedReferent::Slice {
                    None
                } else {
                    match value_type {
                        crate::body::ValueType::Scalar(scalar, qualification) => {
                            // Recursive transfers locate the borrowed home by structural ID.
                            context.intern_scalar_element_record(scalar, qualification);
                            Some(context.scalar_home_identity(scalar, qualification))
                        }
                        crate::body::ValueType::Record(..) => None,
                    }
                };
                borrowed.push(Borrowed {
                    position,
                    proof_fields: std::sync::Arc::from(
                        reference_observations(context, parameter.relevance, access, value_type)
                            .ok_or_else(|| {
                                Unserved::Parameter(
                                    "erased reference requires shared scalar observations",
                                )
                                .at_machine(machine_id)
                            })?,
                    ),
                    access,
                    referent,
                    regions: Regions::NONE,
                    home,
                });
            }
            if parameter.relevance == language_core::BindingRelevance::Erased {
                erased.push(position);
            }
            parameters.push(value_type);
        }
        // Append runtime `TypeParameterKind::Value` binders (e.g. `machine read_at<Index: u32>`)
        // as trailing runtime formals so callers pass runtime locals/fields/literals and Stage 06
        // checks `requires`/`ensures` contracts over the exact runtime parameter slot.
        let type_parameters = context
            .syntax
            .items
            .type_parameters(machine_decl.type_parameters);
        for type_param in type_parameters {
            let syntax_trees::item::TypeParameterKind::Value { type_reference } = type_param.kind
            else {
                continue;
            };
            if super::super::contracts::is_theorem_type_parameter(context, type_param) {
                continue;
            }
            let raw_type_id = context.type_reference_type(type_reference).ok_or_else(|| {
                Unserved::Parameter("runtime value type parameter missing TypeId in TypedSideTable")
                    .at_machine(machine_id)
            })?;
            let concrete_type_id = resolve_machine_type_param_reference(
                context,
                machine_decl,
                type_reference,
                raw_type_id,
                &spec_type_args,
            );
            if let Some(mut value_type) = context.lower_type_for_reference(
                machine_id,
                type_reference,
                concrete_type_id,
                &spec_type_args,
            )? {
                if let crate::body::ValueType::Scalar(_, ref mut qualification) = value_type
                    && qualification.policy.is_none()
                    && let Some(policy) = context.policy_for_type_reference(type_reference)
                {
                    qualification.policy = Some(policy);
                }
                parameters.push(value_type);
            }
        }
        if let Some(spec_index) = plan.and_then(|plan| plan.synthetic_spec)
            && let Some(spec) = context.synthetic_conformance_specs.get(spec_index)
            && !spec.symbolic_const_params.is_empty()
        {
            for &(_, int_ty) in spec.symbolic_const_params.iter() {
                parameters.push(crate::body::ValueType::plain(
                    semantic_vocabulary::ScalarType::Integer(int_ty),
                ));
            }
        }
    } else if declaration_symbol_id != 0
        && let Some(machine_type_id) = context.typed.symbol_type(declaration_symbol_id - 1)
        && let Some(row) = context.typed.type_pool.row(machine_type_id)
        && row.kind == typed_trees::side_table::TypeKind::Machine
    {
        let raw_parameters: Vec<u32> = context
            .typed
            .type_pool
            .arguments_slice(row.data_first, row.data_second)
            .to_vec();
        for raw_parameter_type in raw_parameters {
            if let Some(param_ty) = TypeId::new(raw_parameter_type) {
                let concrete = substitute_generic_param_type(context, param_ty, &spec_type_args);
                if let Some(value_type) =
                    context.lower_type(machine_id, concrete, &spec_type_args)?
                {
                    parameters.push(value_type);
                }
            }
        }
    }

    let result = if let Some(state) = state {
        if state.return_type.is_valid() {
            let raw_return_type =
                context
                    .type_reference_type(state.return_type)
                    .ok_or_else(|| {
                        Unserved::Type("machine return type missing TypeId in TypedSideTable")
                            .at_machine(machine_id)
                    })?;
            let concrete = resolve_machine_type_param_reference(
                context,
                machine_decl,
                state.return_type,
                raw_return_type,
                &spec_type_args,
            );
            lower_signature_result(
                context,
                machine_id,
                state.return_type,
                concrete,
                &spec_type_args,
            )?
        } else {
            None
        }
    } else {
        None
    };

    let crashes = if machine_decl.declares_no_crash_route || machine_decl.is_public {
        CrashCeiling::Authored(Vec::new())
    } else {
        CrashCeiling::Inferred
    };

    check_static_callback_reach_bounds(context, machine_id, machine_decl, &spec_type_args);

    let dependencies = context.callback_dependencies.for_plan(context, plan);
    let base_terminates = machine_decl.terminates_guarantee
        || !machine_decl.ranking_subjects.is_empty()
        || dependencies.terminates_premise;
    let has_unmet_callback_term_premise = context
        .callback_dependencies
        .has_unmet_termination_premise_for_plan(context, plan);
    let termination = if base_terminates && !has_unmet_callback_term_premise {
        Termination::Promised
    } else {
        Termination::Silent
    };
    let operational = OperationalCeilings {
        suspension: (!dependencies.suspends || !machine_decl.suspends)
            .then_some(machine_decl.suspends),
        blocking: (!dependencies.blocks || !machine_decl.blocks).then_some(machine_decl.blocks),
        must_suspend: machine_decl.suspend_modality == language_core::OperationalModality::Must,
        must_block: machine_decl.block_modality == language_core::OperationalModality::Must,
        must_crash: false,
    };

    let invokes = if !machine_decl.invokes.is_empty() {
        let entries = context
            .authored_invocations(
                machine_decl.invokes,
                state.map_or(arena::HandleSpan::empty(), |state| state.parameters),
            )
            .ok_or_else(|| {
                Unserved::Contract("synchronous service invocation entry in invokes clause")
                    .at_machine(machine_id)
            })?;
        Ceiling::Authored(entries.services)
    } else if machine_decl.bodyless || machine_decl.boundary {
        Ceiling::Authored(Vec::new())
    } else {
        Ceiling::Inferred
    };

    // An exported body publishes the reach inferred from its calls. Only an
    // explicit `reaches none` or a closed public declaration fixes an empty row.
    let reaches = if !machine_decl.service_reaches.is_empty() {
        let mut param_names: Vec<&str> = Vec::new();
        if let Some(conformance_item) =
            plan.and_then(|active_plan| active_plan.source.conformance())
            && let Item::Conformance(conformance_def) = context.syntax.items.item(conformance_item)
        {
            param_names.extend(
                context
                    .syntax
                    .items
                    .type_parameters(conformance_def.type_parameters)
                    .iter()
                    .map(|parameter| parameter.name.as_str(context.syntax)),
            );
        }
        param_names.extend(
            context
                .syntax
                .items
                .type_parameters(machine_decl.type_parameters)
                .iter()
                .map(|parameter| parameter.name.as_str(context.syntax)),
        );
        Ceiling::Authored(context.lower_service_reaches_in_scope(
            machine_decl.service_reaches,
            &param_names,
            &spec_type_args,
        ))
    } else if !machine_decl.service_reach_keyword_source_spans.is_empty()
        || (machine_decl.is_public && (machine_decl.bodyless || machine_decl.boundary))
    {
        Ceiling::Authored(Vec::new())
    } else {
        Ceiling::Inferred
    };

    let mut signature = Signature {
        operational,
        parameters: std::sync::Arc::from(parameters),
        erased: std::sync::Arc::from(erased),
        borrowed: std::sync::Arc::from(borrowed),
        result,
        membership_requires: std::sync::Arc::from([]),
        membership_ensures: std::sync::Arc::from([]),
        termination_premises: std::sync::Arc::from([]),
        content_ensures: std::sync::Arc::from([]),
        requires: std::sync::Arc::from([]),
        ensures: std::sync::Arc::from([]),
        crashes,
        reaches,
        invokes,
        termination,
        ranking: None,
    };
    lower_machine_contracts(
        context,
        signatures,
        super::super::contracts::MachineContractTarget {
            machine_id,
            conformance: plan.and_then(|plan| plan.source.conformance()),
            spec_type_args: &spec_type_args,
            machine_decl,
            state,
            equation_index: plan.and_then(|plan| match plan.source {
                MachineSource::MathematicalEquation { index } => Some(index),
                MachineSource::Item(_)
                | MachineSource::ConformanceMember { .. }
                | MachineSource::TraitDefault { .. } => None,
            }),
        },
        &mut signature,
    )?;
    Ok(signature)
}

// Extracts an authored arithmetic policy (`Wrapping`, `Saturating`) from a
// `TypeReferenceNode::Constrained` annotation, excluding `Trapping` because
// trapping is the default checked behavior rather than a wrapping/saturating qualifier.
pub(crate) fn policy_for_type_reference_qualified(
    context: &SideTableContext<'_>,
    type_reference: syntax_trees::types::TypeReferenceHandle,
) -> Option<crate::body::Policy> {
    context
        .policy_for_type_reference(type_reference)
        .filter(|policy| *policy != crate::body::Policy::Trapping)
}

/// Resolves a machine parameter or return `TypeReferenceHandle` against the machine's
/// own declared `type_parameters` and `spec_type_args`.
///
/// Stage 03 currently interns every `TypeKind::GenericParam` with `data_second = 0`
/// (storing the symbol id in `data_first`), so positional indexing by `data_second`
/// aliases every generic parameter (`Context`, `B`, ...) onto `spec_type_args[0]`.
/// Matching the written parameter name against `machine_decl.type_parameters` recovers
/// the exact ordinal for both direct (`Context`) and borrowed (`@Context` / `@mutable Context`)
/// formal references before falling back to `substitute_generic_param_type`.
pub(super) fn resolve_machine_type_param_reference(
    context: &SideTableContext<'_>,
    machine_declaration: &Machine,
    type_reference: syntax_trees::types::TypeReferenceHandle,
    raw_type_id: TypeId,
    spec_type_arguments: &[u32],
) -> TypeId {
    resolve_machine_type_param_reference_in_scope(
        context,
        machine_declaration,
        type_reference,
        raw_type_id,
        spec_type_arguments,
        context.active_type_parameters,
    )
}

fn resolve_machine_type_param_reference_in_scope(
    context: &SideTableContext<'_>,
    machine_declaration: &Machine,
    type_reference: syntax_trees::types::TypeReferenceHandle,
    raw_type_id: TypeId,
    spec_type_arguments: &[u32],
    active_type_parameters: Option<arena::HandleSpan<syntax_trees::item::TypeParameter>>,
) -> TypeId {
    if !spec_type_arguments.is_empty() && type_reference.is_valid() {
        let machine_tparams = context
            .syntax
            .items
            .type_parameters(machine_declaration.type_parameters);
        if !machine_tparams.is_empty() {
            // The lexical prefix precedes local arguments in every prepared
            // specialization, including a nested helper shadowing a trait binder.
            let method_arguments = &spec_type_arguments[spec_type_arguments
                .len()
                .saturating_sub(machine_tparams.len())..];
            let target_ref = match context
                .syntax
                .type_references
                .type_reference(type_reference)
            {
                syntax_trees::types::TypeReferenceNode::Reference { referee, .. } => *referee,
                _ => type_reference,
            };
            if let syntax_trees::types::TypeReferenceNode::Named(ident) =
                context.syntax.type_references.type_reference(target_ref)
            {
                let name = ident.as_str(context.syntax);
                if let Some(ordinal) = machine_tparams.iter().position(|tp| {
                    matches!(tp.kind, syntax_trees::item::TypeParameterKind::Type)
                        && tp.name.as_str(context.syntax) == name
                }) && let Some(&raw_arg) = method_arguments.get(ordinal)
                    && let Some(arg_type) = TypeId::new(raw_arg)
                {
                    return arg_type;
                }
            }
        }
    }
    substitute_generic_param_in_scope(
        context,
        raw_type_id,
        spec_type_arguments,
        active_type_parameters,
    )
}

/// Substitutes a `TypeKind::GenericParam` row using the specialization's concrete `type_args`
/// when available (0-based parameter ordinal stored in `data_second`).
pub(crate) fn substitute_generic_param_type(
    context: &SideTableContext<'_>,
    type_id: TypeId,
    spec_type_arguments: &[u32],
) -> TypeId {
    substitute_generic_param_in_scope(
        context,
        type_id,
        spec_type_arguments,
        context.active_type_parameters,
    )
}

pub(crate) fn substitute_generic_param_in_scope(
    context: &SideTableContext<'_>,
    type_id: TypeId,
    spec_type_arguments: &[u32],
    parameters: Option<arena::HandleSpan<syntax_trees::item::TypeParameter>>,
) -> TypeId {
    if spec_type_arguments.is_empty() {
        return type_id;
    }
    let Some(row) = context.typed.type_pool.row(type_id) else {
        return type_id;
    };
    if row.kind == typed_trees::side_table::TypeKind::GenericParam {
        let spec_index = context
            .match_generic_param_in_scope(None, row, spec_type_arguments.len(), parameters)
            .unwrap_or(row.data_second as usize);
        if let Some(&raw_arg) = spec_type_arguments.get(spec_index)
            && let Some(arg_type) = TypeId::new(raw_arg)
        {
            return arg_type;
        }
    }
    type_id
}

/// Returns `true` for proof-only directly recursive inductive types (such as `core/math/nat.omg`'s
/// `data Nat { case Zero; case Succ(prev: Nat); }`) that have no runtime Terminal Psi layout.
pub(in crate::side_table_lowering) fn is_directly_recursive_proof_data(
    context: &SideTableContext<'_>,
    data_symbol_id: u32,
    definition: &syntax_trees::item::DataDefinition,
) -> bool {
    let mut visited = vec![data_symbol_id];
    let mut stack = vec![definition];
    while let Some(current_def) = stack.pop() {
        let members = context.syntax.items.data_members(current_def.members);
        for member in members {
            let fields = match member {
                syntax_trees::item::DataMember::Field(field) => std::slice::from_ref(field),
                syntax_trees::item::DataMember::Variant(variant) => {
                    context.syntax.items.data_payload_fields(variant.payload)
                }
                syntax_trees::item::DataMember::Retired { .. } => continue,
            };
            for field in fields {
                let reference = field.type_reference;
                if !reference.is_valid() {
                    continue;
                }
                // Follow declarations, not spellings: a nested field can name an
                // unrelated record with the same local name as the root.
                let target = match context
                    .type_reference_type(reference)
                    .and_then(|ty| context.typed.type_pool.row(ty))
                {
                    Some(row) => (row.kind == typed_trees::side_table::TypeKind::Data)
                        .then_some(row.data_first),
                    // Mathematical references can have a resolved symbol but no runtime type.
                    None if matches!(
                        context.syntax.type_references.type_reference(reference),
                        syntax_trees::types::TypeReferenceNode::Named(_)
                    ) =>
                    {
                        context
                            .resolved
                            .type_symbol(context.dense_index, reference)
                            .map(|symbol| symbol.raw())
                    }
                    None => None,
                };
                if target == Some(data_symbol_id) {
                    return true;
                }
                if let Some(target_symbol) = target
                    && !visited.contains(&target_symbol)
                    && let Some(item_handle) = context.item_for_symbol(target_symbol)
                    && let syntax_trees::item::Item::Data(target_def) =
                        context.syntax.items.item(item_handle)
                {
                    visited.push(target_symbol);
                    stack.push(target_def);
                }
            }
        }
    }
    false
}

pub(in super::super) fn data_references_any_symbol(
    context: &SideTableContext<'_>,
    definition: &syntax_trees::item::DataDefinition,
    symbols: &[u32],
) -> bool {
    if symbols.is_empty() {
        return false;
    }
    fn type_id_hits(
        context: &SideTableContext<'_>,
        type_id: TypeId,
        symbols: &[u32],
        depth: usize,
    ) -> bool {
        if depth > 16 {
            return false;
        }
        let pool = &context.typed.type_pool;
        let Some(row) = pool.row(type_id) else {
            return false;
        };
        match row.kind {
            typed_trees::side_table::TypeKind::Data => symbols.contains(&row.data_first),
            typed_trees::side_table::TypeKind::GenericInstance => {
                symbols.contains(&row.data_first)
                    || pool
                        .arguments_slice(row.data_second, row.data_third)
                        .iter()
                        .any(|&raw| {
                            TypeId::new(raw)
                                .is_some_and(|arg| type_id_hits(context, arg, symbols, depth + 1))
                        })
            }
            typed_trees::side_table::TypeKind::Machine => {
                TypeId::new(row.data_third)
                    .is_some_and(|ret| type_id_hits(context, ret, symbols, depth + 1))
                    || pool
                        .arguments_slice(row.data_first, row.data_second)
                        .iter()
                        .any(|&raw| {
                            TypeId::new(raw).is_some_and(|param| {
                                type_id_hits(context, param, symbols, depth + 1)
                            })
                        })
            }
            typed_trees::side_table::TypeKind::Reference
            | typed_trees::side_table::TypeKind::Slice
            | typed_trees::side_table::TypeKind::Array => TypeId::new(row.data_first)
                .is_some_and(|inner| type_id_hits(context, inner, symbols, depth + 1)),
            typed_trees::side_table::TypeKind::Tuple => pool
                .arguments_slice(row.data_first, row.data_second)
                .iter()
                .any(|&raw| {
                    TypeId::new(raw)
                        .is_some_and(|elem| type_id_hits(context, elem, symbols, depth + 1))
                }),
            _ => false,
        }
    }
    let type_ref_hits = |type_ref: syntax_trees::types::TypeReferenceHandle| -> bool {
        if !type_ref.is_valid() {
            return false;
        }
        context
            .type_reference_type(type_ref)
            .is_some_and(|type_id| type_id_hits(context, type_id, symbols, 0))
    };
    if let Some(quotient) = &definition.quotient
        && type_ref_hits(quotient.carrier)
    {
        return true;
    }
    for member in context.syntax.items.data_members(definition.members) {
        match member {
            syntax_trees::item::DataMember::Field(field) => {
                if type_ref_hits(field.type_reference) {
                    return true;
                }
            }
            syntax_trees::item::DataMember::Variant(variant) => {
                for field in context.syntax.items.data_payload_fields(variant.payload) {
                    if type_ref_hits(field.type_reference) {
                        return true;
                    }
                }
            }
            syntax_trees::item::DataMember::Retired { .. } => {}
        }
    }
    false
}
