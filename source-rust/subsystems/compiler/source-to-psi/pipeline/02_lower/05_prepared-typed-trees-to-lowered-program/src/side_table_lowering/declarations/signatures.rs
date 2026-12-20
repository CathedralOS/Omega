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
        if !context
            .erased_private_machines
            .contains(&declaration_symbol_id)
        {
            context.erased_private_machines.push(declaration_symbol_id);
        }
    };
    if super::super::contracts::content::is_projection(context, machine_decl)
        || (super::super::views::is_plan(context, source)
            && !(spec_id.is_some() && spec_id == context.explicit_entry_spec))
    {
        record_erased_private(context);
        return Ok(());
    }
    let states = context.syntax.items.state_handles(machine_decl.states);
    if super::super::structural_laws::lower(
        context,
        machine_decl,
        declaration_symbol_id,
        MachineId::new((signatures.len() + 1) as u64).expect("nonzero machine id"),
    )? {
        record_erased_private(context);
        return Ok(());
    }
    if is_mathematical_proof_only_machine(context, machine_decl) {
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
        };
        let mut signature = lower_machine_signature(
            context,
            machine_id,
            Some(plan),
            declaration_symbol_id,
            machine_decl,
            state,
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
            if let Some(requirement) = context.boundary_requirement(conformance_item, &machine_name)
            {
                let state_sig = context.syntax.items.state_signature(requirement.signature);
                let reaches_span = state_sig.service_reaches;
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
                            .type_parameters(state_sig.type_parameters)
                            .iter()
                            .map(|param| param.name.as_str(context.syntax)),
                    );
                    let spec_type_args: Vec<u32> = if let Some(id) = spec_id {
                        context.prepared.specialization_type_args(id).to_vec()
                    } else if let Some(idx) = synthetic_spec {
                        context
                            .synthetic_conformance_specs
                            .get(idx)
                            .map(|spec| spec.type_args.clone())
                            .unwrap_or_default()
                    } else {
                        Vec::new()
                    };
                    let mut services = context.lower_service_reaches_in_scope(
                        reaches_span,
                        &trait_param_names,
                        &spec_type_args,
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
            && let &[value, count] = signature.parameters.as_slice()
        {
            context.exact_shifts.push((spec, operation, [value, count]));
            record_erased_private(context);
            return Ok(());
        }
        let pushed_id = signatures.push(signature);
        debug_assert_eq!(pushed_id, machine_id);

        if state_index == 0 {
            if let Some(spec) = spec_id {
                context.bind_spec_machine(spec, machine_id);
            }
            if is_monomorphic && declaration_symbol_id != 0 {
                context.bind_symbol_machine(declaration_symbol_id, machine_id);
            }
            if is_monomorphic && let MachineSource::Item(item_handle) = source {
                context.bind_item_machine(item_handle, machine_id);
            }
            // Inherited bodies are addressable only through their closed
            // specialization. They do not introduce a free machine name.
            if is_monomorphic
                && let MachineSource::ConformanceMember {
                    conformance_item,
                    member_index,
                } = source
                && let Some(owner) = context
                    .resolved
                    .item_symbol(context.dense_index, conformance_item)
                && let Some(member) = context
                    .resolved
                    .conformance_member_symbol(owner.raw(), member_index)
            {
                context.bind_symbol_machine(member.raw(), machine_id);
            }
        }
        context.machine_plans.push(plan);
    }
    Ok(())
}

fn exact_core_shift(
    context: &SideTableContext<'_>,
    declaration: &Machine,
    signature: &Signature,
) -> Option<crate::body::Strict> {
    use language_core::{OperatorSpelling, bundled_files::BundledFile};
    use semantic_vocabulary::{ClosedIntegerType, Proposition, ScalarType};
    let spelling = declaration.spelling?;
    let &[value, count] = signature.parameters.as_slice() else {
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
    type_args: &[u32],
) -> Checked<Option<crate::body::ValueType>> {
    let mut return_type =
        context.lower_type_for_reference(machine_id, type_reference, concrete, type_args)?;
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
        _ => None,
    }
}

pub(super) fn parameter_carrier(
    context: &SideTableContext<'_>,
    concrete_type_id: TypeId,
) -> TypeId {
    // A direct mutable slice parameter carries borrow access on the
    // parameter itself rather than inside the slice type (canonical
    // `ElementView { access: None }` / `BorrowedView { access: None }`),
    // matching `terminal_semantics::view_descriptor_parameter` and
    // native `target-lowering` ABI expectations.
    if context.slice_reference_access(concrete_type_id)
        == Some(language_core::ReferenceAccess::Mutable)
        && let Some(ref_row) = context.typed.type_pool.row(concrete_type_id)
        && let Some(inner_slice_id) = TypeId::new(ref_row.data_first)
    {
        inner_slice_id
    } else {
        concrete_type_id
    }
}

pub(in crate::side_table_lowering) fn register_specialized_boundary_machine(
    context: &mut SideTableContext<'_>,
    machine_id: MachineId,
    symbol_id: u32,
    machine_decl: &Machine,
    spec_type_args: &[u32],
    spec_type_arg_refs: &[syntax_trees::types::TypeReferenceHandle],
) -> Checked<semantic_vocabulary::BoundaryMachineId> {
    let prev_active_tparams = context.active_type_parameters;
    let prev_active_arg_refs = std::mem::replace(
        &mut context.active_spec_type_arg_refs,
        spec_type_arg_refs.to_vec(),
    );
    context.active_type_parameters = Some(context.effective_machine_type_parameters(
        context.machine_source_for_symbol(symbol_id),
        machine_decl,
    ));
    let states = context.syntax.items.state_handles(machine_decl.states);
    let first_state = states
        .first()
        .map(|&state_handle| context.syntax.items.state(state_handle));
    let result = lower_machine_signature_with_args(
        context,
        machine_id,
        machine_decl,
        symbol_id,
        first_state,
        None,
        None,
        spec_type_args.to_vec(),
    );
    context.active_type_parameters = prev_active_tparams;
    context.active_spec_type_arg_refs = prev_active_arg_refs;
    let mut signature = result?;
    if matches!(signature.crashes, CrashCeiling::Inferred) {
        signature.crashes = CrashCeiling::DeclaredNone;
    }
    let lifecycle_op = match machine_decl.name.as_str(context.syntax) {
        "initialize_from_profile" => {
            Some(terminal_psi::TerminalAccessLifecycleOperation::Initialize)
        }
        "extract_resident" => Some(terminal_psi::TerminalAccessLifecycleOperation::MoveOut),
        "view_from_profile" | "view_mut_from_profile" => {
            Some(terminal_psi::TerminalAccessLifecycleOperation::View)
        }
        _ => None,
    };
    let is_core_access = context
        .sources
        .and_then(|sources| sources.bundled_core_file(machine_decl.name.source_span().source_id))
        == Some(language_core::bundled_files::BundledFile::CoreAccess);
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
        if operation == terminal_psi::TerminalAccessLifecycleOperation::View
            && spec_type_args.len() == 2
            && let Some(view_ty_id) = typed_trees::side_table::TypeId::new(spec_type_args[0])
            && let Some(crate::body::ValueType::Record(view_carrier, ..)) =
                context.lower_type_for_reference(machine_id, view_ref, view_ty_id, &[])?
        {
            Some((
                operation,
                extent_carrier,
                profile_carrier,
                view_carrier,
                spec_type_args[1],
            ))
        } else if spec_type_args.len() == 4
            && let Some(schema_ty_id) = typed_trees::side_table::TypeId::new(spec_type_args[1])
            && let Some(crate::body::ValueType::Record(schema, ..)) =
                context.lower_type(machine_id, schema_ty_id, &[])?
        {
            Some((
                operation,
                extent_carrier,
                profile_carrier,
                schema,
                spec_type_args[3],
            ))
        } else {
            None
        }
    } else {
        None
    };
    let boundary_name = machine_decl.name.as_str(context.syntax).to_owned();
    let boundary_id = context.register_boundary(
        symbol_id,
        None,
        boundary_name,
        signature,
        crate::declare::boundary_sources::BoundaryOrigin::Authored(machine_decl.name.source_span()),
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
                extent_carrier,
                profile_carrier,
                schema,
                role_type,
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
                terminal_psi::CheckedBoundaryExecution::AccessInitialize
                    | terminal_psi::CheckedBoundaryExecution::AccessMoveOut
                    | terminal_psi::CheckedBoundaryExecution::AccessRelocate
                    | terminal_psi::CheckedBoundaryExecution::AccessView
            ))
        && let Some(boundary) = context.boundaries.rows.get_mut(boundary_id)
    {
        boundary.execution = Some(execution);
    }
    if machine_decl.terminates_guarantee
        && let Some(boundary) = context.boundaries.rows.get_mut(boundary_id)
    {
        boundary.envelope.termination = terminal_psi::TerminalCallableTermination::Terminates {
            premises: Vec::new(),
        };
    }
    Ok(boundary_id)
}

pub(super) fn lower_machine_signature(
    context: &mut SideTableContext<'_>,
    machine_id: MachineId,
    plan: Option<LoweredMachinePlan>,
    declaration_symbol_id: u32,
    machine_decl: &Machine,
    state: Option<&State>,
) -> Checked<Signature> {
    lower_machine_signature_with_type_args(
        context,
        machine_id,
        plan,
        declaration_symbol_id,
        machine_decl,
        state,
        None,
    )
}

pub(super) fn lower_machine_signature_with_type_args(
    context: &mut SideTableContext<'_>,
    machine_id: MachineId,
    plan: Option<LoweredMachinePlan>,
    declaration_symbol_id: u32,
    machine_decl: &Machine,
    state: Option<&State>,
    explicit_type_args: Option<&[u32]>,
) -> Checked<Signature> {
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
    context.active_type_parameters =
        Some(context.effective_machine_type_parameters(source, machine_decl));
    let result = lower_machine_signature_inner(
        context,
        machine_id,
        machine_decl,
        declaration_symbol_id,
        state,
        plan,
        explicit_type_args,
    );
    context.active_type_parameters = prev_active_tparams;
    if let Some(prev) = prev_active_arg_refs {
        context.active_spec_type_arg_refs = prev;
    }
    result
}

pub(super) fn lower_machine_signature_inner(
    context: &mut SideTableContext<'_>,
    machine_id: MachineId,
    machine_decl: &Machine,
    declaration_symbol_id: u32,
    state: Option<&State>,
    plan: Option<LoweredMachinePlan>,
    explicit_type_args: Option<&[u32]>,
) -> Checked<Signature> {
    let spec_id = plan.and_then(|plan| plan.spec_id);
    let synthetic_spec = plan.and_then(|plan| plan.synthetic_spec);
    let spec_type_args: Vec<u32> = if let Some(explicit) = explicit_type_args {
        explicit.to_vec()
    } else if let Some(id) = spec_id {
        context.prepared.specialization_type_args(id).to_vec()
    } else if let Some(synth_idx) = synthetic_spec {
        context
            .synthetic_conformance_specs
            .get(synth_idx)
            .map(|spec| spec.type_args.clone())
            .unwrap_or_default()
    } else {
        Vec::new()
    };
    lower_machine_signature_with_args(
        context,
        machine_id,
        machine_decl,
        declaration_symbol_id,
        state,
        plan,
        spec_id,
        spec_type_args,
    )
}

pub(super) fn lower_machine_signature_with_args(
    context: &mut SideTableContext<'_>,
    machine_id: MachineId,
    machine_decl: &Machine,
    declaration_symbol_id: u32,
    state: Option<&State>,
    plan: Option<LoweredMachinePlan>,
    spec_id: Option<SpecId>,
    spec_type_args: Vec<u32>,
) -> Checked<Signature> {
    let mut parameters = Vec::new();
    let mut erased = Vec::new();
    let mut borrowed = Vec::new();

    if let Some(state) = state {
        let param_handles = context.syntax.items.state_parameters(state.parameters);
        for &param_handle in param_handles {
            let param = context.syntax.items.state_parameter(param_handle);
            // Value-indexed mathematical families have no runtime storage: erased formals
            // occupy a placeholder `bool` slot in `erased`, and runtime uses fail closed.
            if super::super::indexed::family(context, param.type_reference).is_some() {
                if param.relevance != language_core::BindingRelevance::Erased {
                    return Err(refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Parameter("runtime use of indexed evidence"),
                    ));
                }
                erased.push(parameters.len());
                parameters.push(crate::body::ValueType::plain(
                    semantic_vocabulary::ScalarType::Boolean,
                ));
                continue;
            }
            let raw_type_id = context
                .type_reference_type(param.type_reference)
                .ok_or_else(|| {
                    refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Parameter("parameter missing TypeId in TypedSideTable"),
                    )
                })?;
            let concrete_type_id = resolve_machine_type_param_reference(
                context,
                machine_decl,
                param.type_reference,
                raw_type_id,
                &spec_type_args,
            );
            let parameter_type_id = parameter_carrier(context, concrete_type_id);
            let Some(mut value_type) = context.lower_type_for_reference(
                machine_id,
                param.type_reference,
                parameter_type_id,
                &spec_type_args,
            )?
            else {
                // Zero-sized unit parameter (`()`) carries no runtime storage slot
                // (e.g. reflection compiler primitives `callable(declaration: ())`).
                continue;
            };
            if let crate::body::ValueType::Scalar(_, ref mut qualification) = value_type
                && qualification.policy.is_none()
                && let Some(policy) = context.policy_for_type_reference(param.type_reference)
            {
                qualification.policy = Some(policy);
            }
            let position = parameters.len();
            let syntax_ref_info = match context
                .syntax
                .type_references
                .type_reference(param.type_reference)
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
                        crate::body::ValueType::Record(..) | crate::body::ValueType::Rigid(_) => {
                            None
                        }
                    }
                };
                borrowed.push(Borrowed {
                    position,
                    proof_fields: reference_observations(
                        context,
                        param.relevance,
                        access,
                        value_type,
                    )
                    .ok_or_else(|| {
                        refuse(
                            machine_id,
                            Construct::Machine,
                            Unserved::Parameter(
                                "erased reference requires shared scalar observations",
                            ),
                        )
                    })?,
                    access,
                    referent,
                    regions: Regions::NONE,
                    home,
                });
            }
            if param.relevance == language_core::BindingRelevance::Erased {
                erased.push(position);
            }
            parameters.push(value_type);
        }
        // Append runtime `TypeParameterKind::Value` binders (e.g. `machine read_at<Index: u32>`)
        // as trailing runtime formals so callers pass runtime locals/fields/literals and Stage 06
        // checks `requires`/`ensures` contracts over the exact runtime parameter slot.
        let type_params = context
            .syntax
            .items
            .type_parameters(machine_decl.type_parameters);
        for type_param in type_params {
            let syntax_trees::item::TypeParameterKind::Value { type_reference } = type_param.kind
            else {
                continue;
            };
            if super::super::contracts::is_theorem_type_parameter(context, type_param) {
                continue;
            }
            let raw_type_id = context.type_reference_type(type_reference).ok_or_else(|| {
                refuse(
                    machine_id,
                    Construct::Machine,
                    Unserved::Parameter(
                        "runtime value type parameter missing TypeId in TypedSideTable",
                    ),
                )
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
    } else if declaration_symbol_id != 0
        && let Some(machine_type_id) = context.typed.symbol_type(declaration_symbol_id - 1)
        && let Some(row) = context.typed.type_pool.row(machine_type_id)
        && row.kind == typed_trees::side_table::TypeKind::Machine
    {
        let raw_params: Vec<u32> = context
            .typed
            .type_pool
            .arguments_slice(row.data_first, row.data_second)
            .to_vec();
        for raw_param_ty in raw_params {
            if let Some(param_ty) = TypeId::new(raw_param_ty) {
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
                        refuse(
                            machine_id,
                            Construct::Machine,
                            Unserved::Type("machine return type missing TypeId in TypedSideTable"),
                        )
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

    let callback_machines: Vec<&Machine> = spec_type_args
        .iter()
        .copied()
        .filter(|&raw_arg| (raw_arg & 0x4000_0000) != 0)
        .filter_map(|tag| super::super::contracts::static_callback(context, tag))
        .collect();

    let is_nested_spec = spec_id
        .and_then(|spec| context.prepared.specs.get(spec.zero_based_index()))
        .is_some_and(|entry| entry.is_nested);

    let termination = if machine_decl.terminates_guarantee
        || !machine_decl.ranking_subjects.is_empty()
        || (!is_nested_spec
            && machine_decl.nested_machines.is_empty()
            && !callback_machines.is_empty()
            && callback_machines.iter().all(|m| m.terminates_guarantee))
    {
        Termination::Promised
    } else {
        Termination::Silent
    };

    // A callback can be nonblocking while its enclosing machine still blocks.
    // Preserve the declared ceiling for the whole body.
    let has_callback_machines = !callback_machines.is_empty();
    let any_callback_crashes = callback_machines.iter().any(|callback| {
        context
            .syntax
            .items
            .capability_contracts(callback.contracts)
            .iter()
            .any(|contract| {
                matches!(
                    contract.kind,
                    syntax_trees::item::CapabilityContractKind::Crashes { .. }
                )
            })
    });

    // Omission means Never for every machine, including private helpers.
    // A missing refinement clause inherits its base contract separately.
    // When a generic machine accepts static callback binders, declares
    // `suspends?`/`blocks?`, and actually invokes or forwards calls in its
    // body (not an idle/unused-binder machine), leave that axis inferred
    // (`None`) so each specialization publishes the exact operational contract
    // of its body and chosen callbacks rather than pinning the template's
    // upper bound.
    let body_has_calls = !callback_machines.is_empty()
        && spec_id.is_some_and(|spec| {
            let has_closed_calls = context
                .prepared
                .closed_calls
                .iter()
                .any(|call| call.caller_spec == spec);
            has_closed_calls || !machine_decl.nested_machines.is_empty()
        });
    let operational = OperationalCeilings {
        suspension: if body_has_calls && machine_decl.suspends {
            None
        } else {
            Some(machine_decl.suspends)
        },
        blocking: if body_has_calls && machine_decl.blocks {
            None
        } else {
            Some(machine_decl.blocks)
        },
        must_suspend: machine_decl.suspend_modality == language_core::OperationalModality::Must,
        must_block: machine_decl.block_modality == language_core::OperationalModality::Must,
        must_crash: false,
    };

    let invokes =
        if machine_decl.invokes.is_empty() && (machine_decl.bodyless || machine_decl.boundary) {
            Ceiling::Authored(Vec::new())
        } else {
            Ceiling::Inferred
        };

    // An exported body publishes the reach inferred from its calls. Only an
    // explicit `reaches none` or a closed public declaration fixes an empty row.
    let reaches = if !machine_decl.service_reaches.is_empty() {
        let mut param_names: Vec<&str> = Vec::new();
        if let Some(conformance_item) = plan.and_then(|p| p.source.conformance())
            && let Item::Conformance(conformance_def) = context.syntax.items.item(conformance_item)
        {
            param_names.extend(
                context
                    .syntax
                    .items
                    .type_parameters(conformance_def.type_parameters)
                    .iter()
                    .map(|param| param.name.as_str(context.syntax)),
            );
        }
        param_names.extend(
            context
                .syntax
                .items
                .type_parameters(machine_decl.type_parameters)
                .iter()
                .map(|param| param.name.as_str(context.syntax)),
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
        parameters,
        erased,
        borrowed,
        result,
        membership_requires: Vec::new(),
        membership_ensures: Vec::new(),
        termination_premises: Vec::new(),
        content_ensures: Vec::new(),
        requires: Vec::new(),
        ensures: Vec::new(),
        crashes,
        reaches,
        invokes,
        termination,
        ranking: None,
    };
    lower_machine_contracts(
        context,
        machine_id,
        plan.and_then(|plan| plan.source.conformance()),
        &spec_type_args,
        machine_decl,
        state,
        &mut signature,
    )?;
    // When a private generic machine specializes `const Callback` parameter(s) and only
    // declares optional crash routes (`crashes? Abort`, not `must_crash`), narrow to
    // `CrashCeiling::Inferred` if none of the supplied callbacks declare crash routes.
    // Stage 06 still proves the specialized body's actual crash routes fail-closed.
    if !machine_decl.is_public
        && !signature.operational.must_crash
        && has_callback_machines
        && !any_callback_crashes
        && matches!(signature.crashes, CrashCeiling::Authored(ref routes) if !routes.is_empty())
    {
        signature.crashes = CrashCeiling::Inferred;
    }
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
    machine_decl: &Machine,
    type_reference: syntax_trees::types::TypeReferenceHandle,
    raw_type_id: TypeId,
    spec_type_args: &[u32],
) -> TypeId {
    if !spec_type_args.is_empty() && type_reference.is_valid() {
        let machine_tparams = context
            .syntax
            .items
            .type_parameters(machine_decl.type_parameters);
        if !machine_tparams.is_empty() {
            // Default specializations store the applied trait first and the
            // method's own parameters last. A method-local ordinal starts at zero.
            let method_args =
                if context.defaults.iter().any(|entry| {
                    entry.machine.name.source_span() == machine_decl.name.source_span()
                }) {
                    &spec_type_args[spec_type_args.len().saturating_sub(machine_tparams.len())..]
                } else {
                    spec_type_args
                };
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
                if let Some(ordinal) = machine_tparams
                    .iter()
                    .position(|tp| tp.name.as_str(context.syntax) == name)
                    && let Some(&raw_arg) = method_args.get(ordinal)
                    && let Some(arg_type) = TypeId::new(raw_arg)
                {
                    return arg_type;
                }
            }
        }
    }
    substitute_generic_param_type(context, raw_type_id, spec_type_args)
}

/// Substitutes a `TypeKind::GenericParam` row using the specialization's concrete `type_args`
/// when available (0-based parameter ordinal stored in `data_second`).
pub(crate) fn substitute_generic_param_type(
    context: &SideTableContext<'_>,
    type_id: TypeId,
    spec_type_args: &[u32],
) -> TypeId {
    if spec_type_args.is_empty() {
        return type_id;
    }
    let Some(row) = context.typed.type_pool.row(type_id) else {
        return type_id;
    };
    if row.kind == typed_trees::side_table::TypeKind::GenericParam
        && let Some(&raw_arg) = spec_type_args.get(row.data_second as usize)
        && let Some(arg_type) = TypeId::new(raw_arg)
    {
        return arg_type;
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
    let data_name = definition.name.as_str(context.syntax);
    let members = context.syntax.items.data_members(definition.members);
    for member in members {
        match member {
            syntax_trees::item::DataMember::Field(field) => {
                if type_ref_mentions_self_data(
                    context,
                    field.type_reference,
                    data_symbol_id,
                    data_name,
                ) {
                    return true;
                }
            }
            syntax_trees::item::DataMember::Variant(variant) => {
                for field in context.syntax.items.data_payload_fields(variant.payload) {
                    if type_ref_mentions_self_data(
                        context,
                        field.type_reference,
                        data_symbol_id,
                        data_name,
                    ) {
                        return true;
                    }
                }
            }
            _ => {}
        }
    }
    false
}

pub(super) fn type_ref_mentions_self_data(
    context: &SideTableContext<'_>,
    type_ref: syntax_trees::types::TypeReferenceHandle,
    data_symbol_id: u32,
    data_name: &str,
) -> bool {
    if !type_ref.is_valid() {
        return false;
    }
    if let Some(type_id) = context.type_reference_type(type_ref)
        && let Some(row) = context.typed.type_pool.row(type_id)
        && row.kind == typed_trees::side_table::TypeKind::Data
        && row.data_first == data_symbol_id
    {
        return true;
    }
    match context.syntax.type_references.type_reference(type_ref) {
        syntax_trees::types::TypeReferenceNode::Named(ident) => {
            ident.as_str(context.syntax) == data_name
        }
        _ => false,
    }
}

pub(super) fn data_references_any_symbol(
    context: &SideTableContext<'_>,
    definition: &syntax_trees::item::DataDefinition,
    symbols: &[u32],
) -> bool {
    if symbols.is_empty() {
        return false;
    }
    let type_ref_hits = |type_ref: syntax_trees::types::TypeReferenceHandle| -> bool {
        if !type_ref.is_valid() {
            return false;
        }
        if let Some(type_id) = context.type_reference_type(type_ref)
            && let Some(row) = context.typed.type_pool.row(type_id)
            && row.kind == typed_trees::side_table::TypeKind::Data
            && symbols.contains(&row.data_first)
        {
            return true;
        }
        false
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
            _ => {}
        }
    }
    false
}
