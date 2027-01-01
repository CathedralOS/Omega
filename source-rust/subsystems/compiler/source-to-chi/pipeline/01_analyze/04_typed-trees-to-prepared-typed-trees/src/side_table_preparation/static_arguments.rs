use super::*;

/// Read-only overlay variant of [`build_spec_const_env`] used by parallel Stage 04
/// chunk workers. Pushes `ConstInteger` values into `local_consts` (tagged with
/// `LOCAL_CONST_TAG`) in exact parameter order so serial commit replays identical IDs.
pub(super) fn build_spec_const_env_overlay(
    env: &mut Vec<(SymbolId, u32)>,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    enclosing_conf_parameters: &[TypeParameter],
    machine_type_parameters: &[TypeParameter],
    active_spec_arguments: &[u32],
    local_consts: &mut Vec<PreparedConstValue>,
    local_const_base: usize,
) -> bool {
    env.clear();
    let total_parameters = enclosing_conf_parameters.len() + machine_type_parameters.len();
    if total_parameters == 0 || active_spec_arguments.is_empty() {
        return true;
    }
    let all_parameters = enclosing_conf_parameters
        .iter()
        .chain(machine_type_parameters.iter());
    for (param, &raw_arg) in all_parameters.zip(active_spec_arguments.iter()) {
        if !matches!(
            param.kind,
            TypeParameterKind::Const { .. } | TypeParameterKind::Value { .. }
        ) {
            continue;
        }
        let Some(parameter) = resolved.parameter_symbol(param.name.source_span()) else {
            continue;
        };
        if let Some(const_id) = decode_spec_const_value(raw_arg) {
            env.push((parameter, const_id.raw()));
            continue;
        }
        if let Some(symbol_id) = prepared_source::side_table::decode_spec_symbol(raw_arg)
            && SymbolId::new(symbol_id)
                .and_then(|symbol| resolved.variant_owner(symbol))
                .is_some()
        {
            let local_offset = (local_consts.len() - local_const_base) as u32;
            if local_offset >= LOCAL_CONST_TAG {
                return false;
            }
            local_consts.push(PreparedConstValue::NullaryCase { symbol_id });
            env.push((parameter, LOCAL_CONST_TAG | local_offset));
            continue;
        }
        if let Some(row) = TypeId::new(raw_arg).and_then(|argument| typed.type_pool.row(argument))
            && row.kind == TypeKind::Data
        {
            if SymbolId::new(row.data_first)
                .and_then(|symbol| resolved.variant_owner(symbol))
                .is_some()
            {
                let local_offset = (local_consts.len() - local_const_base) as u32;
                if local_offset >= LOCAL_CONST_TAG {
                    return false;
                }
                local_consts.push(PreparedConstValue::NullaryCase {
                    symbol_id: row.data_first,
                });
                env.push((parameter, LOCAL_CONST_TAG | local_offset));
            }
            continue;
        }
        if let Some(type_id) = TypeId::new(raw_arg)
            && let Some(row) = typed.type_pool.row(type_id)
            && row.kind == TypeKind::ConstInteger
        {
            let raw_bits = u64::from(row.data_second) | (u64::from(row.data_third) << 32);
            let is_signed = TypeId::new(row.data_first)
                .and_then(|carrier| typed.type_pool.row(carrier))
                .is_some_and(|carrier_row| {
                    carrier_row.kind == TypeKind::Int && carrier_row.data_first == 1
                });
            let const_val = if is_signed {
                PreparedConstValue::Int(raw_bits as i64)
            } else {
                PreparedConstValue::Uint(raw_bits)
            };
            let local_offset = (local_consts.len() - local_const_base) as u32;
            if local_offset >= LOCAL_CONST_TAG {
                return false;
            }
            local_consts.push(const_val);
            env.push((parameter, LOCAL_CONST_TAG | local_offset));
            continue;
        }
    }
    true
}

pub(super) fn build_spec_const_env(
    env: &mut Vec<(SymbolId, ConstValueId)>,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    prepared: &mut PreparedSideTable,
    enclosing_conf_parameters: &[TypeParameter],
    machine_type_parameters: &[TypeParameter],
    active_spec_arguments: &[u32],
) {
    env.clear();
    let total_parameters = enclosing_conf_parameters.len() + machine_type_parameters.len();
    if total_parameters == 0 || active_spec_arguments.is_empty() {
        return;
    }
    let all_parameters = enclosing_conf_parameters
        .iter()
        .chain(machine_type_parameters.iter());
    for (param, &raw_arg) in all_parameters.zip(active_spec_arguments.iter()) {
        if !matches!(
            param.kind,
            TypeParameterKind::Const { .. } | TypeParameterKind::Value { .. }
        ) {
            continue;
        }
        let Some(parameter) = resolved.parameter_symbol(param.name.source_span()) else {
            continue;
        };
        if let Some(const_id) = decode_spec_const_value(raw_arg) {
            env.push((parameter, const_id));
            continue;
        }
        if let Some(symbol_id) = prepared_source::side_table::decode_spec_symbol(raw_arg)
            && SymbolId::new(symbol_id)
                .and_then(|symbol| resolved.variant_owner(symbol))
                .is_some()
        {
            let const_id = prepared.push_const_value(PreparedConstValue::NullaryCase { symbol_id });
            env.push((parameter, const_id));
            continue;
        }
        // Forward a named implementation as its descriptor. Treating its
        // dense type ID as a small integer here would erase the declaration.
        if let Some(row) = TypeId::new(raw_arg).and_then(|argument| typed.type_pool.row(argument))
            && row.kind == TypeKind::Data
        {
            if SymbolId::new(row.data_first)
                .and_then(|symbol| resolved.variant_owner(symbol))
                .is_some()
            {
                let const_id = prepared.push_const_value(PreparedConstValue::NullaryCase {
                    symbol_id: row.data_first,
                });
                env.push((parameter, const_id));
            }
            continue;
        }
        if let Some(type_id) = TypeId::new(raw_arg)
            && let Some(row) = typed.type_pool.row(type_id)
            && row.kind == TypeKind::ConstInteger
        {
            let raw_bits = u64::from(row.data_second) | (u64::from(row.data_third) << 32);
            let is_signed = TypeId::new(row.data_first)
                .and_then(|carrier| typed.type_pool.row(carrier))
                .is_some_and(|carrier_row| {
                    carrier_row.kind == TypeKind::Int && carrier_row.data_first == 1
                });
            let const_val = if is_signed {
                PreparedConstValue::Int(raw_bits as i64)
            } else {
                PreparedConstValue::Uint(raw_bits)
            };
            let const_id = prepared.push_const_value(const_val);
            env.push((parameter, const_id));
            continue;
        }
        // Do not fall back to treating an untagged raw TypeId as a small integer literal.
    }
}

pub(super) fn evaluate_static_const_arg(
    inputs: IndexedPreparationInputs<'_>,
    prepared: &mut CallTable<'_>,
    static_argument: &StaticMachineArgument,
    spec_const_env: &[(SymbolId, ConstValueId)],
    owner_symbol_id: u32,
) -> Option<ConstValueId> {
    let IndexedPreparationInputs {
        syntax,
        dense_index,
        typed,
        ..
    } = inputs;
    if static_argument.type_reference.is_valid()
        && let TypeReferenceNode::ConstExpression(expr) = syntax
            .type_references
            .type_reference(static_argument.type_reference)
    {
        return evaluate_const_expression_in_env(
            inputs,
            prepared.write()?,
            *expr,
            ConstEvalContext {
                require_const: false,
                owner_symbol_id,
                spec_const_env,
            },
        )
        .or_else(|| {
            let slot = dense_index.type_reference_slot(static_argument.type_reference)?;
            let argument = typed.type_reference_type(slot)?;
            let value = typed.type_pool.const_u64_value(argument)?;
            prepared.scalar(PreparedConstValue::Uint(value))
        });
    }
    if let Some(const_literal) = &static_argument.const_literal {
        if let Some(unsigned_val) = const_literal.value_u64() {
            return prepared.scalar(PreparedConstValue::Uint(unsigned_val));
        }
        if let Some(signed_val) = const_literal.value_i64() {
            return prepared.scalar(PreparedConstValue::Int(signed_val));
        }
    }
    let symbol = inputs
        .resolved
        .static_argument_symbol(dense_index, static_argument)?;
    spec_const_env
        .iter()
        .find_map(|&(parameter, value)| (parameter == symbol).then_some(value))
}

/// Validates that applied conformance arguments (such as `Selected<([Base, Base + 3])>`)
/// match the evaluated const arguments of the callee's trait bound (`Reading<Required>`).
/// Fails closed with `PrepareRefusalKind::ConformanceMismatch` on any evaluated mismatch.
pub(super) fn validate_applied_conformance_const_arguments(
    inputs: IndexedPreparationInputs<'_>,
    prepared: &mut CallTable<'_>,
    callee_machine: &Machine,
    static_arguments: &[StaticMachineArgument],
    call_type_arguments: &[u32],
    spec_const_env: &[(SymbolId, ConstValueId)],
    owner_symbol_id: u32,
) -> Option<String> {
    let syntax = inputs.syntax;
    let callee_type_parameters = syntax.items.type_parameters(callee_machine.type_parameters);
    for (parameter_index, callee_parameter) in callee_type_parameters.iter().enumerate() {
        let TypeParameterKind::Const { type_reference } = callee_parameter.kind else {
            continue;
        };
        let Some(static_arg) = static_arguments.get(parameter_index) else {
            continue;
        };
        let Some(application) = &static_arg.application else {
            continue;
        };
        if application.arguments.is_empty() {
            continue;
        }
        let Some(conformance_name) = static_arg.path.last().map(|ident| ident.as_str(syntax))
        else {
            continue;
        };
        let (required_trait_name, references, selections): (
            &str,
            &[TypeReferenceHandle],
            &[StaticMachineArgument],
        ) = match syntax.type_references.type_reference(type_reference) {
            TypeReferenceNode::Generic {
                base_name,
                arguments,
                ..
            } => (
                base_name.as_str(syntax),
                syntax.type_references.type_reference_handles(*arguments),
                &[],
            ),
            TypeReferenceNode::StaticSelection(selection) => {
                let Some(trait_name) = selection.path.last().map(|ident| ident.as_str(syntax))
                else {
                    continue;
                };
                let arguments = selection
                    .application
                    .as_ref()
                    .map_or(&[][..], |application| &application.arguments[..]);
                (trait_name, &[], arguments)
            }
            TypeReferenceNode::Reference { .. }
            | TypeReferenceNode::Constrained { .. }
            | TypeReferenceNode::FixedArray { .. }
            | TypeReferenceNode::Slice { .. }
            | TypeReferenceNode::ConstructorCarrier(_)
            | TypeReferenceNode::Callable { .. }
            | TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::Named(_)
            | TypeReferenceNode::SomeOpening(_)
            | TypeReferenceNode::Unit => continue,
        };
        if references.is_empty() && selections.is_empty() {
            continue;
        }
        let Some(conformance) =
            inputs
                .index
                .catalog()
                .conformances
                .iter()
                .find_map(|(_, &(item_handle, _))| {
                    let Item::Conformance(conf) = syntax.items.item(item_handle) else {
                        return None;
                    };
                    let alias_matches = conf
                        .alias
                        .as_ref()
                        .is_some_and(|alias| alias.as_str(syntax) == conformance_name);
                    (alias_matches && conf.trait_name.as_str(syntax) == required_trait_name)
                        .then_some(conf)
                })
        else {
            continue;
        };
        let conf_parameters = syntax.items.type_parameters(conformance.type_parameters);
        let conf_trait_arguments = syntax
            .type_references
            .type_reference_handles(conformance.trait_arguments);
        for (req_arg_ref, &conf_trait_arg_ref) in references
            .iter()
            .copied()
            .chain(selections.iter().map(|argument| argument.type_reference))
            .zip(conf_trait_arguments)
        {
            // Resolve callee's required const arg (e.g. `Required` -> `call_type_args[0]`).
            let required_const_id = match syntax.type_references.type_reference(req_arg_ref) {
                TypeReferenceNode::Named(ident) => {
                    let req_name = ident.as_str(syntax);
                    callee_type_parameters
                        .iter()
                        .position(|tp| tp.name.as_str(syntax) == req_name)
                        .and_then(|ord| call_type_arguments.get(ord).copied())
                        .and_then(decode_spec_const_value)
                }
                TypeReferenceNode::ConstExpression(expr) => evaluate_const_expression_in_env(
                    inputs,
                    prepared.write()?,
                    *expr,
                    ConstEvalContext {
                        require_const: false,
                        owner_symbol_id,
                        spec_const_env,
                    },
                ),
                TypeReferenceNode::Reference { .. }
                | TypeReferenceNode::Constrained { .. }
                | TypeReferenceNode::FixedArray { .. }
                | TypeReferenceNode::Slice { .. }
                | TypeReferenceNode::Generic { .. }
                | TypeReferenceNode::StaticSelection(_)
                | TypeReferenceNode::ConstructorCarrier(_)
                | TypeReferenceNode::Callable { .. }
                | TypeReferenceNode::SomeOpening(_)
                | TypeReferenceNode::Unit => None,
            };
            // Resolve supplied conformance's trait arg (e.g. `Setting` -> `application.arguments[0]`).
            let supplied_const_id = match syntax.type_references.type_reference(conf_trait_arg_ref)
            {
                TypeReferenceNode::Named(ident) => {
                    let conf_param_name = ident.as_str(syntax);
                    conf_parameters
                        .iter()
                        .position(|tp| tp.name.as_str(syntax) == conf_param_name)
                        .and_then(|ord| application.arguments.get(ord))
                        .and_then(|supplied_arg| {
                            evaluate_static_const_arg(
                                inputs,
                                prepared,
                                supplied_arg,
                                spec_const_env,
                                owner_symbol_id,
                            )
                        })
                }
                TypeReferenceNode::ConstExpression(expr) => evaluate_const_expression_in_env(
                    inputs,
                    prepared.write()?,
                    *expr,
                    ConstEvalContext {
                        require_const: false,
                        owner_symbol_id,
                        spec_const_env,
                    },
                ),
                TypeReferenceNode::Reference { .. }
                | TypeReferenceNode::Constrained { .. }
                | TypeReferenceNode::FixedArray { .. }
                | TypeReferenceNode::Slice { .. }
                | TypeReferenceNode::Generic { .. }
                | TypeReferenceNode::StaticSelection(_)
                | TypeReferenceNode::ConstructorCarrier(_)
                | TypeReferenceNode::Callable { .. }
                | TypeReferenceNode::SomeOpening(_)
                | TypeReferenceNode::Unit => None,
            };
            if let (Some(req_id), Some(sup_id)) = (required_const_id, supplied_const_id)
                && !prepared.const_values_equal(req_id, sup_id)
            {
                return Some(format!(
                    "cannot bind `{}` to conformance `{conformance_name}`: expected a complete `{required_trait_name}` implementation with the instantiated trait arguments",
                    callee_parameter.name.as_str(syntax)
                ));
            }
        }
    }
    None
}

pub(super) fn collect_static_call_args(
    inputs: IndexedPreparationInputs<'_>,
    prepared: &mut CallTable<'_>,
    call: StaticCallArguments<'_>,
    scope: ActiveSpecializationScope<'_>,
    out: &mut Vec<u32>,
) -> Option<()> {
    let IndexedPreparationInputs {
        syntax,
        dense_index,
        resolved,
        typed,
        ..
    } = inputs;
    let StaticCallArguments {
        arguments,
        call_slot,
    } = call;
    let ActiveSpecializationScope {
        caller_type_params,
        active_spec_args,
        spec_const_env,
        owner_symbol_id,
    } = scope;
    for (ordinal, static_argument) in arguments.iter().enumerate() {
        // A Product operand is resolved only after the Build selects the Product.
        // Keep its frozen occurrence distinct from static Build declarations.
        if let Some(slot) = call_slot
            && let Some(symbol_resolved_trees::side_table::CallRouteKind::DesignatedBuild(
                operation,
            )) = resolved.call_route_for_slot(slot).map(|route| route.kind)
            && operation
                .selection()
                .and_then(|selected| selected.product_operand_role(ordinal))
                .is_some()
            && let Ok(ordinal) = u32::try_from(ordinal)
            && let Some(argument) = prepared.syntax_argument(
                prepared_source::side_table::StaticSyntaxArgument::Projection {
                    call_slot: slot,
                    ordinal,
                },
            )
        {
            out.push(argument);
            continue;
        }
        // Unwrap const aliases pointing to boundary traits (`const RealClock = WallClock`)
        // and encode boundary traits uniformly as spec symbols so `WallClock`, `RealClock`,
        // and `TransitiveView` share one canonical specialization key.
        let selected = resolved.static_argument_symbol(dense_index, static_argument);
        let unwrapped = selected.map(|symbol| unwrap_const_symbol_alias(inputs, symbol));
        if let Some(unwrapped) = unwrapped {
            let is_boundary_trait =
                inputs
                    .index
                    .roots_for_symbol(syntax, unwrapped.raw())
                    .any(|handle| {
                        matches!(
                            syntax.items.item(handle),
                            Item::Trait(trait_def) if trait_def.is_boundary
                        )
                    });
            if is_boundary_trait
                && let Some(encoded) =
                    prepared_source::side_table::encode_spec_symbol(unwrapped.raw())
            {
                out.push(encoded);
                continue;
            }
        }
        // Preserve the applied conformance in the specialization key. The
        // declaration descriptor alone erases its selected type arguments.
        if let [name] = static_argument.path.as_ref()
            && let Some((symbol, _)) = resolved.static_conformance_argument(name.source_span())
        {
            if let Some(application) =
                call_slot.and_then(|slot| typed.applied_call_argument(slot, ordinal as u32))
                && let Some(row) = typed.type_pool.row(application)
                && row.kind == TypeKind::GenericInstance
                && row.data_first == symbol.raw()
            {
                out.push(application.raw());
                continue;
            }
            if let Some(descriptor) = typed.symbol_type(symbol.zero_based_index() as u32) {
                out.push(descriptor.raw());
            } else {
                let span = name.source_span().span;
                prepared.write()?.record_refusal(PrepareRefusal {
                    kind: PrepareRefusalKind::InvalidHandle,
                    span_start: span.start as u64,
                    span_end: span.end as u64,
                    related_symbol_id: symbol.raw(),
                    specialization: None,
                });
            }
            continue;
        }
        // Explicit requirement bindings Ã¢â‚¬â€ either inline `(clear satisfies ElementStep<u64>::apply)`
        // or via a `const` alias `const clear_a = (clear satisfies A::clear)` Ã¢â‚¬â€ carry both their
        // target machine symbol and their bound `(trait, requirement)` identity across forwarding.
        let req_binding_expression = if static_argument.type_reference.is_valid()
            && let TypeReferenceNode::ConstExpression(expr) = syntax
                .type_references
                .type_reference(static_argument.type_reference)
            && matches!(
                syntax.expressions.expression(*expr),
                ExpressionNode::RequirementBinding(_)
            ) {
            Some(*expr)
        } else {
            selected.and_then(|symbol| inputs.index.requirement_binding(syntax, symbol))
        };
        if let Some(binding_expr) = req_binding_expression
            && let ExpressionNode::RequirementBinding(binding) =
                syntax.expressions.expression(binding_expr)
            && binding.machine.is_valid()
            && let Some(machine_sym) = resolved.expression_symbol(dense_index, binding.machine)
            && let Some(trait_sym) = resolved.expression_symbol(dense_index, binding_expr)
        {
            let req_name = binding.requirement.as_str(syntax);
            let req_ordinal = inputs
                .index
                .roots_for_symbol(syntax, trait_sym.raw())
                .find_map(|handle| {
                    let Item::Trait(trait_def) = syntax.items.item(handle) else {
                        return None;
                    };
                    syntax
                        .items
                        .state_signatures(trait_def.machines)
                        .iter()
                        .position(|&sig| {
                            syntax.items.state_signature(sig).name.as_str(syntax) == req_name
                        })
                        .and_then(|position| u32::try_from(position).ok())
                })
                .unwrap_or(0);
            if let Some(encoded) = prepared.syntax_argument(
                prepared_source::side_table::StaticSyntaxArgument::RequirementBinding {
                    machine_symbol: machine_sym.raw(),
                    trait_symbol: trait_sym.raw(),
                    requirement_ordinal: req_ordinal,
                },
            ) {
                out.push(encoded);
                continue;
            }
        }
        // Resolve parameterized width types (`u<N>` / `i<N>`) whether stored in
        // `static_arg.type_reference` (`TypeReferenceNode::Generic`) or as an applied
        // `static_arg.path` (`["u"]` + `application: Some([N])`).
        let width_ctor_spec: Option<(bool, u64)> = if static_argument.type_reference.is_valid()
            && let TypeReferenceNode::Generic {
                base_name,
                arguments,
                ..
            } = syntax
                .type_references
                .type_reference(static_argument.type_reference)
            && matches!(base_name.as_str(syntax), "u" | "i")
            && let &[width_ref] = syntax.type_references.type_reference_handles(*arguments)
        {
            let width_bits = match syntax.type_references.type_reference(width_ref) {
                TypeReferenceNode::Named(_) => resolved
                    .type_symbol(dense_index, width_ref)
                    .and_then(|sym| {
                        spec_const_env
                            .iter()
                            .find(|(param, _)| *param == sym)
                            .and_then(|&(_, const_id)| match prepared.const_value(const_id)? {
                                PreparedConstValue::Uint(value) => Some(value),
                                PreparedConstValue::Int(value) if value >= 0 => Some(value as u64),
                                PreparedConstValue::Int(_)
                                | PreparedConstValue::Bool(_)
                                | PreparedConstValue::FloatBits(_)
                                | PreparedConstValue::NullaryCase { .. }
                                | PreparedConstValue::EvaluatedRef { .. } => None,
                            })
                    }),
                TypeReferenceNode::ConstExpression(expr) => evaluate_const_expression_in_env(
                    inputs,
                    prepared.write()?,
                    *expr,
                    ConstEvalContext {
                        require_const: false,
                        owner_symbol_id,
                        spec_const_env,
                    },
                )
                .and_then(|const_id| match prepared.const_value(const_id)? {
                    PreparedConstValue::Uint(value) => Some(value),
                    PreparedConstValue::Int(value) if value >= 0 => Some(value as u64),
                    PreparedConstValue::Int(_)
                    | PreparedConstValue::Bool(_)
                    | PreparedConstValue::FloatBits(_)
                    | PreparedConstValue::NullaryCase { .. }
                    | PreparedConstValue::EvaluatedRef { .. } => None,
                }),
                TypeReferenceNode::Reference { .. }
                | TypeReferenceNode::Constrained { .. }
                | TypeReferenceNode::FixedArray { .. }
                | TypeReferenceNode::Slice { .. }
                | TypeReferenceNode::Generic { .. }
                | TypeReferenceNode::StaticSelection(_)
                | TypeReferenceNode::ConstructorCarrier(_)
                | TypeReferenceNode::Callable { .. }
                | TypeReferenceNode::SomeOpening(_)
                | TypeReferenceNode::Unit => None,
            };
            width_bits.map(|bits| (base_name.as_str(syntax) == "i", bits))
        } else if let [base] = static_argument.path.as_ref()
            && matches!(base.as_str(syntax), "u" | "i")
            && let Some(app) = &static_argument.application
            && let [width_arg] = app.arguments.as_ref()
        {
            let width_bits = evaluate_static_const_arg(
                inputs,
                prepared,
                width_arg,
                spec_const_env,
                owner_symbol_id,
            )
            .and_then(|const_id| match prepared.const_value(const_id)? {
                PreparedConstValue::Uint(value) => Some(value),
                PreparedConstValue::Int(value) if value >= 0 => Some(value as u64),
                PreparedConstValue::Int(_)
                | PreparedConstValue::Bool(_)
                | PreparedConstValue::FloatBits(_)
                | PreparedConstValue::NullaryCase { .. }
                | PreparedConstValue::EvaluatedRef { .. } => None,
            })
            .or_else(|| {
                let width_name = if let [id] = width_arg.path.as_ref() {
                    Some(id.as_str(syntax))
                } else if width_arg.type_reference.is_valid()
                    && let TypeReferenceNode::Named(id) = syntax
                        .type_references
                        .type_reference(width_arg.type_reference)
                {
                    Some(id.as_str(syntax))
                } else {
                    None
                }?;
                caller_type_params
                    .iter()
                    .position(|param| param.name.as_str(syntax) == width_name)
                    .and_then(|position| active_spec_args.get(position).copied())
                    .and_then(decode_spec_const_value)
                    .and_then(|const_id| match prepared.const_value(const_id)? {
                        PreparedConstValue::Uint(value) => Some(value),
                        PreparedConstValue::Int(value) if value >= 0 => Some(value as u64),
                        PreparedConstValue::Int(_)
                        | PreparedConstValue::Bool(_)
                        | PreparedConstValue::FloatBits(_)
                        | PreparedConstValue::NullaryCase { .. }
                        | PreparedConstValue::EvaluatedRef { .. } => None,
                    })
            });
            width_bits.map(|bits| (base.as_str(syntax) == "i", bits))
        } else {
            None
        };
        if let Some((signed, bits)) = width_ctor_spec
            && bits > 0
            && let Ok(bits_u16) = u16::try_from(bits)
        {
            let want_signed = u32::from(signed);
            if let Some(existing_raw) =
                typed
                    .type_pool
                    .rows
                    .iter()
                    .enumerate()
                    .find_map(|(slot_idx, row)| {
                        (row.kind == TypeKind::Int
                            && row.data_first == want_signed
                            && row.data_second == u32::from(bits_u16))
                        .then(|| TypeId::from_zero_based(slot_idx).raw())
                    })
            {
                out.push(existing_raw);
                continue;
            }
            if let Some(encoded) = prepared.syntax_argument(
                prepared_source::side_table::StaticSyntaxArgument::FixedWidthInt {
                    signed,
                    bits: bits_u16,
                },
            ) {
                out.push(encoded);
                continue;
            }
        }
        if let Some(application) =
            call_slot.and_then(|slot| typed.applied_call_argument(slot, ordinal as u32))
        {
            out.push(applied_type_argument(
                inputs,
                prepared,
                application,
                caller_type_params,
                active_spec_args,
            ));
            continue;
        }
        if static_argument.type_reference.is_valid()
            && matches!(
                syntax
                    .type_references
                    .type_reference(static_argument.type_reference),
                TypeReferenceNode::Named(_)
            )
        {
            if let Some(symbol) = selected {
                if let Some(&(_, const_id)) = spec_const_env
                    .iter()
                    .find(|(parameter, _)| *parameter == symbol)
                {
                    out.push(encode_spec_const_value(const_id));
                    continue;
                }
                if let Some(unwrapped) = unwrapped
                    && unwrapped != symbol
                    && let Some(encoded) =
                        prepared_source::side_table::encode_spec_symbol(unwrapped.raw())
                {
                    out.push(encoded);
                    continue;
                }
            }
            if let Some(const_id) = resolve_named_const_static_arg(inputs, selected, prepared) {
                out.push(encode_spec_const_value(const_id));
                continue;
            }
        }
        if static_argument.type_reference.is_valid()
            && matches!(
                syntax
                    .type_references
                    .type_reference(static_argument.type_reference),
                TypeReferenceNode::ConstExpression(_)
            )
            && let Some(const_id) = evaluate_static_const_arg(
                inputs,
                prepared,
                static_argument,
                spec_const_env,
                owner_symbol_id,
            )
        {
            out.push(encode_spec_const_value(const_id));
        } else if static_argument.type_reference.is_valid()
            && let Some(type_ref_slot) =
                dense_index.type_reference_slot(static_argument.type_reference)
            && let Some(arg_type) = typed.type_reference_type(type_ref_slot)
        {
            let concrete_argument = applied_type_argument(
                inputs,
                prepared,
                arg_type,
                caller_type_params,
                active_spec_args,
            );
            out.push(concrete_argument);
        } else if let Some(const_literal) = &static_argument.const_literal {
            // Encode constant integer static arguments via `encode_spec_const_value` so
            // they never collide with `TypeId` slots and decode cleanly in Stage 05.
            if let Some(unsigned_val) = const_literal.value_u64() {
                let const_id = prepared.scalar(PreparedConstValue::Uint(unsigned_val))?;
                out.push(encode_spec_const_value(const_id));
            } else if let Some(signed_val) = const_literal.value_i64() {
                let const_id = prepared.scalar(PreparedConstValue::Int(signed_val))?;
                out.push(encode_spec_const_value(const_id));
            } else {
                out.push(1);
            }
        } else if let Some(last_ident) = static_argument.path.last() {
            let name = last_ident.as_str(syntax);
            if static_argument.path.len() == 1 && matches!(name, "true" | "false") {
                let constant = prepared.scalar(PreparedConstValue::Bool(name == "true"))?;
                out.push(encode_spec_const_value(constant));
            } else if let Some(symbol) = selected
                && let Some(&(_, const_id)) = spec_const_env
                    .iter()
                    .find(|(parameter, _)| *parameter == symbol)
            {
                out.push(encode_spec_const_value(const_id));
            } else if let Some(resolved_arg) = resolve_static_type_argument(
                inputs,
                static_argument,
                selected,
                caller_type_params,
                active_spec_args,
            ) {
                out.push(resolved_arg);
            } else if let Some(const_id) =
                resolve_named_const_static_arg(inputs, selected, prepared)
            {
                out.push(encode_spec_const_value(const_id));
            } else if let Some(unwrapped) = unwrapped {
                if let Some(argument) =
                    prepared_source::side_table::encode_spec_symbol(unwrapped.raw())
                {
                    out.push(argument);
                } else {
                    let span = last_ident.source_span().span;
                    prepared.write()?.record_refusal(PrepareRefusal {
                        kind: PrepareRefusalKind::InvalidHandle,
                        span_start: span.start as u64,
                        span_end: span.end as u64,
                        related_symbol_id: owner_symbol_id,
                        specialization: None,
                    });
                }
            } else {
                let span = last_ident.source_span().span;
                prepared.write()?.record_refusal(PrepareRefusal {
                    kind: PrepareRefusalKind::InvalidHandle,
                    span_start: span.start as u64,
                    span_end: span.end as u64,
                    related_symbol_id: owner_symbol_id,
                    specialization: None,
                });
            }
        } else {
            use prepared_source::side_table::StaticSyntaxArgument;
            let syntax_key = dense_index
                .type_reference_slot(static_argument.type_reference)
                .map(StaticSyntaxArgument::TypeReference)
                .or_else(|| {
                    Some(StaticSyntaxArgument::Projection {
                        call_slot: call_slot?,
                        ordinal: u32::try_from(ordinal).ok()?,
                    })
                });
            let argument = match selected {
                Some(symbol) => prepared_source::side_table::encode_spec_symbol(symbol.raw()),
                None => syntax_key.and_then(|key| prepared.syntax_argument(key)),
            };
            if let Some(argument) = argument {
                out.push(argument);
            } else {
                prepared.write()?.record_refusal(PrepareRefusal {
                    kind: PrepareRefusalKind::InvalidHandle,
                    span_start: 0,
                    span_end: 0,
                    related_symbol_id: owner_symbol_id,
                    specialization: None,
                });
            }
        }
    }
    Some(())
}

fn resolve_named_const_static_arg(
    inputs: IndexedPreparationInputs<'_>,
    selected: Option<SymbolId>,
    prepared: &mut CallTable<'_>,
) -> Option<ConstValueId> {
    let declaration = selected?;
    if let Some(constant) = prepared.symbol_const_id(declaration.raw()) {
        return Some(constant);
    }
    let syntax = inputs.syntax;
    if let Some(item_handle) = inputs
        .index
        .roots_for_symbol(syntax, declaration.raw())
        .next()
    {
        let Item::Const(const_def) = syntax.items.item(item_handle) else {
            return None;
        };
        if let ExpressionNode::Integer(lit) = syntax.expressions.expression(const_def.value()) {
            if let Some(unsigned_val) = lit.value_u64() {
                return prepared.scalar(PreparedConstValue::Uint(unsigned_val));
            }
            if let Some(signed_val) = lit.value_i64() {
                return prepared.scalar(PreparedConstValue::Int(signed_val));
            }
        }
    }
    None
}

fn unwrap_const_symbol_alias(
    inputs: IndexedPreparationInputs<'_>,
    mut symbol: SymbolId,
) -> SymbolId {
    let IndexedPreparationInputs {
        syntax,
        dense_index,
        resolved,
        index,
        ..
    } = inputs;
    for _ in 0..8 {
        let Some(const_def) = index
            .roots_for_symbol(syntax, symbol.raw())
            .find_map(|handle| {
                if let Item::Const(const_def) = syntax.items.item(handle) {
                    Some(const_def)
                } else {
                    None
                }
            })
        else {
            break;
        };
        let value = const_def.value();
        if !value.is_valid() {
            break;
        }
        let target = match syntax.expressions.expression(value) {
            ExpressionNode::RequirementBinding(binding) if binding.machine.is_valid() => {
                resolved.expression_symbol(dense_index, binding.machine)
            }
            ExpressionNode::Name { .. } => resolved.expression_symbol(dense_index, value),
            ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Binary(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Cast(_)
            | ExpressionNode::Call(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::Membership(_)
            | ExpressionNode::Member(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => None,
        };
        let Some(target) = target else {
            break;
        };
        if target == symbol {
            break;
        }
        symbol = target;
    }
    symbol
}

// Resolve an applied argument before it becomes part of the callee's key.
// In `deliver::<Wrapper<App>, ...>` the inner App belongs to the caller.
// Reusing the open row would make its slot refer to Wrapper<App> itself.
// Reuse existing canonical IDs before asking the serial wave to append.
fn applied_type_argument(
    inputs: IndexedPreparationInputs<'_>,
    prepared: &mut CallTable<'_>,
    application: TypeId,
    parameters: &[TypeParameter],
    scope: &[u32],
) -> u32 {
    if scope.is_empty() {
        return application.raw();
    }
    // Repeated children form a DAG. Memoize nested applications locally so
    // Pair<Pair<T, T>, Pair<T, T>> visits each distinct application once.
    close_argument(
        inputs,
        prepared,
        application,
        parameters,
        scope,
        &mut Vec::new(),
    )
}

fn close_argument(
    inputs: IndexedPreparationInputs<'_>,
    prepared: &mut CallTable<'_>,
    application: TypeId,
    parameters: &[TypeParameter],
    scope: &[u32],
    nested: &mut Vec<(u32, u32)>,
) -> u32 {
    let pool = &inputs.typed.type_pool;
    let Some(row) = pool.row(application) else {
        return application.raw();
    };
    if row.kind != TypeKind::GenericInstance {
        return substitute_type_id_with_params(
            application,
            Some(inputs.resolved),
            inputs.typed,
            parameters,
            scope,
            None,
        );
    }
    let arguments = pool.arguments_slice(row.data_second, row.data_third);
    let mut closed = None;
    for (argument_index, &raw) in arguments.iter().enumerate() {
        // Children precede their application in the type pool. Other entries
        // include tagged static values and must keep their original identity.
        if raw >= application.raw() {
            continue;
        }
        let Some(child) = TypeId::new(raw) else {
            return application.raw();
        };
        let arg = if let Some(&(_, id)) = nested.iter().find(|&&(key, _)| key == raw) {
            id
        } else {
            let id = close_argument(inputs, prepared, child, parameters, scope, nested);
            if pool
                .row(child)
                .is_some_and(|child_row| child_row.kind == TypeKind::GenericInstance)
            {
                nested.push((raw, id));
            }
            id
        };
        if arg != raw {
            closed.get_or_insert_with(|| arguments.to_vec())[argument_index] = arg;
        }
    }
    closed
        .and_then(|arguments| {
            pool.generic_instance(row.data_first, &arguments)
                .or_else(|| prepared.reserve_application(pool, row.data_first, &arguments))
        })
        .unwrap_or(application)
        .raw()
}

fn resolve_static_type_argument(
    inputs: IndexedPreparationInputs<'_>,
    argument: &StaticMachineArgument,
    selected: Option<SymbolId>,
    caller_type_parameters: &[syntax_trees::item::TypeParameter],
    active_spec_arguments: &[u32],
) -> Option<u32> {
    let IndexedPreparationInputs {
        syntax,
        dense_index,
        resolved,
        typed,
        index,
    } = inputs;
    if let Some(symbol) = selected
        && let Some(ordinal) = caller_type_parameters.iter().position(|parameter| {
            resolved.parameter_symbol(parameter.name.source_span()) == Some(symbol)
        })
    {
        return active_spec_arguments
            .get(ordinal)
            .copied()
            .filter(|&value| value != NONE_SENTINEL);
    }
    if let [identifier] = argument.path.as_ref()
        && let Some(builtin) = typed.builtin_operand(identifier.source_span())
    {
        return Some(builtin.raw());
    }
    let symbol = selected?;
    let item = index
        .roots_for_symbol(syntax, symbol.raw())
        .find(|&handle| {
            matches!(
                syntax.items.item(handle),
                Item::Data(_) | Item::Domain(_) | Item::TypeAlias(_)
            )
        })?;
    typed
        .item_type(dense_index.item_slot(item)?)
        .map(TypeId::raw)
}

/// Lazy flat open-addressed lookup table over compound rows (`Reference`, `Slice`,
/// `Array`, `PolicyInteger`) in `typed.type_pool.rows`, turning per-expression
/// compound-type substitution inside generic specializations from O(|type_pool|) to O(1).
#[derive(Default)]
pub(super) struct CompoundTypeIndex {
    buckets: Vec<u32>, // 1-based `TypeId` raw values (`0` = empty).
}

impl CompoundTypeIndex {
    #[inline]
    fn hash_row(kind: TypeKind, data_first: u32, data_second: u32, data_third: u32) -> usize {
        let mut mixed = ((kind as u64) << 48)
            ^ (u64::from(data_first).wrapping_mul(0x9e37_79b9_7f4a_7c15))
            ^ (u64::from(data_second).wrapping_mul(0xbf58_476d_1ce4_e5b9))
            ^ (u64::from(data_third).wrapping_mul(0x94d0_49bb_1331_11eb));
        mixed ^= mixed >> 30;
        mixed = mixed.wrapping_mul(0xbf58_476d_1ce4_e5b9);
        (mixed ^ (mixed >> 27)) as usize
    }

    fn ensure_built(&mut self, typed: &TypedSideTable) {
        if !self.buckets.is_empty() {
            return;
        }
        let mut count = 0usize;
        for row in &typed.type_pool.rows {
            if matches!(
                row.kind,
                TypeKind::Reference | TypeKind::Slice | TypeKind::Array | TypeKind::PolicyInteger
            ) {
                count += 1;
            }
        }
        let capacity = count.saturating_mul(2).next_power_of_two().max(16);
        self.buckets.resize(capacity, 0);
        let mask = capacity - 1;
        for (slot_index, row) in typed.type_pool.rows.iter().enumerate() {
            if !matches!(
                row.kind,
                TypeKind::Reference | TypeKind::Slice | TypeKind::Array | TypeKind::PolicyInteger
            ) {
                continue;
            }
            let mut bucket =
                Self::hash_row(row.kind, row.data_first, row.data_second, row.data_third) & mask;
            loop {
                let existing = self.buckets[bucket];
                if existing == 0 {
                    self.buckets[bucket] = TypeId::from_zero_based(slot_index).raw();
                    break;
                }
                let prev = typed.type_pool.rows[(existing - 1) as usize];
                if prev.kind == row.kind
                    && prev.data_first == row.data_first
                    && prev.data_second == row.data_second
                    && prev.data_third == row.data_third
                {
                    break;
                }
                bucket = (bucket + 1) & mask;
            }
        }
    }

    #[inline]
    fn find(
        &mut self,
        typed: &TypedSideTable,
        kind: TypeKind,
        data_first: u32,
        data_second: u32,
        data_third: u32,
    ) -> Option<u32> {
        self.ensure_built(typed);
        let mask = self.buckets.len() - 1;
        let mut bucket = Self::hash_row(kind, data_first, data_second, data_third) & mask;
        loop {
            let raw = self.buckets[bucket];
            if raw == 0 {
                return None;
            }
            let existing = typed.type_pool.rows[(raw - 1) as usize];
            if existing.kind == kind
                && existing.data_first == data_first
                && existing.data_second == data_second
                && existing.data_third == data_third
            {
                return Some(raw);
            }
            bucket = (bucket + 1) & mask;
        }
    }
}

/// Substitutes a `TypeId` when it refers to a 1-based positional `GenericParam`
/// in `spec_args`, or when it is a compound wrapper (`Reference`, `Slice`, `Array`,
/// `PolicyInteger`) whose substituted form is already interned in `typed.type_pool`.
pub(super) fn substitute_type_id(
    type_id: TypeId,
    typed: &TypedSideTable,
    spec_arguments: &[u32],
) -> u32 {
    if spec_arguments.is_empty() {
        return type_id.raw();
    }
    substitute_type_id_with_params(type_id, None, typed, &[], spec_arguments, None)
}

/// Like `substitute_type_id`, resolving `GenericParam` symbols against
/// `caller_type_params` (enclosing parameters followed by own parameters) when
/// present so shadowed nested parameters bind to their own trailing slot.
pub(super) fn substitute_type_id_with_params(
    type_id: TypeId,
    resolved: Option<&ResolvedSideTable>,
    typed: &TypedSideTable,
    caller_type_parameters: &[syntax_trees::item::TypeParameter],
    spec_arguments: &[u32],
    mut compound_index: Option<&mut CompoundTypeIndex>,
) -> u32 {
    let Some(row) = typed.type_pool.row(type_id) else {
        return type_id.raw();
    };
    match row.kind {
        TypeKind::GenericParam => {
            let symbol_ordinal = resolved.and_then(|resolved| {
                if caller_type_parameters.len() != spec_arguments.len() {
                    return None;
                }
                caller_type_parameters.iter().rposition(|param| {
                    resolved
                        .parameter_symbol(param.name.source_span())
                        .is_some_and(|sym| sym.raw() == row.data_first)
                })
            });
            let ordinal = symbol_ordinal.unwrap_or_else(|| {
                row.data_first
                    .checked_sub(1)
                    .filter(|&ord| (ord as usize) < spec_arguments.len() && row.data_second == 0)
                    .unwrap_or(row.data_second) as usize
            });
            if let Some(&concrete_type_id) = spec_arguments.get(ordinal)
                && concrete_type_id != NONE_SENTINEL
                && (concrete_type_id & 0xC000_0000) == 0
            {
                return concrete_type_id;
            }
            type_id.raw()
        }
        TypeKind::Reference | TypeKind::Slice | TypeKind::Array | TypeKind::PolicyInteger => {
            let Some(inner_id) = TypeId::new(row.data_first) else {
                return type_id.raw();
            };
            let substituted_inner = substitute_type_id_with_params(
                inner_id,
                resolved,
                typed,
                caller_type_parameters,
                spec_arguments,
                compound_index.as_deref_mut(),
            );
            if substituted_inner == row.data_first {
                return type_id.raw();
            }
            if let Some(index) = compound_index {
                return index
                    .find(
                        typed,
                        row.kind,
                        substituted_inner,
                        row.data_second,
                        row.data_third,
                    )
                    .unwrap_or_else(|| type_id.raw());
            }
            // Read-only lookup for an already-interned concrete compound type.
            for (slot_index, existing) in typed.type_pool.rows.iter().enumerate() {
                if existing.kind == row.kind
                    && existing.data_first == substituted_inner
                    && existing.data_second == row.data_second
                    && existing.data_third == row.data_third
                {
                    return TypeId::from_zero_based(slot_index).raw();
                }
            }
            type_id.raw()
        }
        TypeKind::ClassifiedScalar => {
            let Some(carrier_id) = TypeId::new(row.data_first) else {
                return type_id.raw();
            };
            let substituted_carrier = substitute_type_id_with_params(
                carrier_id,
                resolved,
                typed,
                caller_type_parameters,
                spec_arguments,
                compound_index.as_deref_mut(),
            );
            let mut modality_second = row.data_second;
            let mut modality_third = row.data_third;
            if row.data_second == typed_trees::side_table::SECRECY_MODALITY_PARAM
                && let Some(resolved_table) = resolved
                && caller_type_parameters.len() == spec_arguments.len()
                && let Some(ordinal) = caller_type_parameters.iter().rposition(|param| {
                    resolved_table
                        .parameter_symbol(param.name.source_span())
                        .is_some_and(|sym| sym.raw() == row.data_third)
                })
                && let Some(&concrete_arg) = spec_arguments.get(ordinal)
                && concrete_arg != NONE_SENTINEL
            {
                let variant_sym = prepared_source::side_table::decode_spec_symbol(concrete_arg)
                    .or_else(|| {
                        TypeId::new(concrete_arg)
                            .and_then(|ty| typed.type_pool.row(ty))
                            .filter(|r| r.kind == TypeKind::Data)
                            .map(|r| r.data_first)
                    });
                if let Some(sym_raw) = variant_sym
                    && let Some(sym) = SymbolId::new(sym_raw)
                    && let Some((owner, variant_index)) = resolved_table.variant_owner(sym)
                    && resolved_table.intrinsic(owner.raw())
                        == Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::Secrecy)
                {
                    if variant_index == 0 {
                        // Public modality normalizes directly to the underlying carrier.
                        return substituted_carrier;
                    }
                    modality_second = typed_trees::side_table::SECRECY_MODALITY_SECRET;
                    modality_third = 0;
                }
            }
            if substituted_carrier == row.data_first
                && modality_second == row.data_second
                && modality_third == row.data_third
            {
                return type_id.raw();
            }
            if let Some(index) = compound_index {
                return index
                    .find(
                        typed,
                        TypeKind::ClassifiedScalar,
                        substituted_carrier,
                        modality_second,
                        modality_third,
                    )
                    .unwrap_or_else(|| type_id.raw());
            }
            for (slot_index, existing) in typed.type_pool.rows.iter().enumerate() {
                if existing.kind == TypeKind::ClassifiedScalar
                    && existing.data_first == substituted_carrier
                    && existing.data_second == modality_second
                    && existing.data_third == modality_third
                {
                    return TypeId::from_zero_based(slot_index).raw();
                }
            }
            type_id.raw()
        }
        TypeKind::Unit
        | TypeKind::Bool
        | TypeKind::Never
        | TypeKind::Str
        | TypeKind::Int
        | TypeKind::Float
        | TypeKind::UntypedInt
        | TypeKind::UntypedFloat
        | TypeKind::Data
        | TypeKind::Tuple
        | TypeKind::GenericInstance
        | TypeKind::Machine
        | TypeKind::MathematicalSort
        | TypeKind::MathematicalInteger
        | TypeKind::ConstInteger => type_id.raw(),
    }
}

/// Structurally infers an omitted static type or const-extent argument for `param_index`
/// by unifying the callee's formal parameter `TypeReference`s against the call's actual
pub(super) fn expression_declared_type_ref(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    index: &DeclarationIndex,
    caller_machine: &Machine,
    expression_handle: ExpressionHandle,
) -> Option<TypeReferenceHandle> {
    match syntax.expressions.expression(expression_handle) {
        ExpressionNode::Call(_) => {
            let slot = dense_index.expression_slot(expression_handle)?;
            let symbol = typed
                .call_target_for_expression(slot)
                .or_else(|| resolved_expression_symbol_by_slot(resolved, slot))?;
            let tmpl = index.machine_by_symbol(symbol)?;
            let callee = index.machine_syntax(syntax, tmpl)?;
            let first_state = *syntax.items.state_handles(callee.states).first()?;
            let return_type = syntax.items.state(first_state).return_type;
            return_type.is_valid().then_some(return_type)
        }
        ExpressionNode::Name {
            members,
            application: None,
        } => {
            let [ident] = syntax.expressions.identifier_path_members(*members) else {
                return None;
            };
            let name = ident.as_str(syntax);
            for &state_h in syntax.items.state_handles(caller_machine.states) {
                let state = syntax.items.state(state_h);
                for &param_h in syntax.items.state_parameters(state.parameters) {
                    let parameter = syntax.items.state_parameter(param_h);
                    if parameter.name.as_str(syntax) == name && parameter.type_reference.is_valid()
                    {
                        return Some(parameter.type_reference);
                    }
                }
                for &stmt_h in syntax.items.statements(state.statements) {
                    if let syntax_trees::statement::StatementNode::LocalData(local_handle) =
                        syntax.statements.statement(stmt_h)
                    {
                        let local = syntax.statements.local_data(*local_handle);
                        if local.name.as_str(syntax) == name && local.type_reference.is_valid() {
                            return Some(local.type_reference);
                        }
                    }
                }
            }
            None
        }
        ExpressionNode::Cast(cast_handle) => {
            let target_type = syntax.expressions.cast(*cast_handle).target_type;
            target_type.is_valid().then_some(target_type)
        }
        ExpressionNode::Match(_)
        | ExpressionNode::Block(_)
        | ExpressionNode::SavedSubject(_)
        | ExpressionNode::ArrayLiteral(_)
        | ExpressionNode::Atomic(_)
        | ExpressionNode::Binary(_)
        | ExpressionNode::Boolean(_)
        | ExpressionNode::Float(_)
        | ExpressionNode::UndeterminedNaN(_)
        | ExpressionNode::Indexed(_)
        | ExpressionNode::Integer(_)
        | ExpressionNode::Membership(_)
        | ExpressionNode::Member(_)
        | ExpressionNode::Borrow(_)
        | ExpressionNode::Name {
            application: Some(_),
            ..
        }
        | ExpressionNode::Range(_)
        | ExpressionNode::RequirementBinding(_)
        | ExpressionNode::StructLiteral(_)
        | ExpressionNode::String(_)
        | ExpressionNode::Unary(_)
        | ExpressionNode::TypeExpression(_)
        | ExpressionNode::ZeroValue(_) => None,
    }
}

pub(super) fn infer_domain_const_index_from_call(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    index: &DeclarationIndex,
    prepared: &mut CallTable<'_>,
    caller_machine: &Machine,
    callee_machine: &Machine,
    parameter_index: usize,
    argument_handles: &[ExpressionHandle],
) -> Option<u32> {
    let callee_type_parameters = syntax.items.type_parameters(callee_machine.type_parameters);
    let target_parameter = callee_type_parameters.get(parameter_index)?;
    if !matches!(target_parameter.kind, TypeParameterKind::Const { .. }) {
        return None;
    }
    let target_param_name = target_parameter.name.as_str(syntax);
    let first_state_handle = *syntax.items.state_handles(callee_machine.states).first()?;
    let first_state = syntax.items.state(first_state_handle);
    let formal_parameters = syntax.items.state_parameters(first_state.parameters);

    for (&formal_handle, &arg_expr) in formal_parameters.iter().zip(argument_handles.iter()) {
        let formal = syntax.items.state_parameter(formal_handle);
        if !formal.type_reference.is_valid() {
            continue;
        }
        let TypeReferenceNode::Constrained {
            constraints: formal_constraints,
            ..
        } = syntax.type_references.type_reference(formal.type_reference)
        else {
            continue;
        };
        let Some(arg_type_ref) = expression_declared_type_ref(
            syntax,
            dense_index,
            resolved,
            typed,
            index,
            caller_machine,
            arg_expr,
        ) else {
            continue;
        };
        let TypeReferenceNode::Constrained {
            constraints: actual_constraints,
            ..
        } = syntax.type_references.type_reference(arg_type_ref)
        else {
            continue;
        };
        let formal_list = syntax.type_references.constraints(*formal_constraints);
        let actual_list = syntax.type_references.constraints(*actual_constraints);
        for (fc, ac) in formal_list.iter().zip(actual_list.iter()) {
            let fc_args = syntax.type_references.type_reference_handles(fc.arguments);
            let ac_args = syntax.type_references.type_reference_handles(ac.arguments);
            for (&fa, &aa) in fc_args.iter().zip(ac_args.iter()) {
                let matches_target = match syntax.type_references.type_reference(fa) {
                    TypeReferenceNode::Named(id) => id.as_str(syntax) == target_param_name,
                    TypeReferenceNode::ConstExpression(expr_h) => matches!(
                        syntax.expressions.expression(*expr_h),
                        ExpressionNode::Name { members, .. }
                            if syntax
                                .expressions
                                .identifier_path_members(*members)
                                .last()
                                .is_some_and(|id| id.as_str(syntax) == target_param_name)
                    ),
                    TypeReferenceNode::Reference { .. }
                    | TypeReferenceNode::Constrained { .. }
                    | TypeReferenceNode::FixedArray { .. }
                    | TypeReferenceNode::Slice { .. }
                    | TypeReferenceNode::Generic { .. }
                    | TypeReferenceNode::StaticSelection(_)
                    | TypeReferenceNode::ConstructorCarrier(_)
                    | TypeReferenceNode::Callable { .. }
                    | TypeReferenceNode::SomeOpening(_)
                    | TypeReferenceNode::Unit => false,
                };
                if !matches_target {
                    continue;
                }
                let val_u64 = if let TypeReferenceNode::ConstExpression(expr_h) =
                    syntax.type_references.type_reference(aa)
                    && let ExpressionNode::Integer(lit) = syntax.expressions.expression(*expr_h)
                {
                    lit.value_u64()
                } else {
                    None
                };
                if let Some(unsigned_value) = val_u64 {
                    let const_id = prepared.scalar(PreparedConstValue::Uint(unsigned_value))?;
                    return Some(encode_spec_const_value(const_id));
                }
            }
        }
    }
    None
}

/// value operand `TypeId`s (peeling `@T`, `@mutable Context`, `@[T]`, `[T; N]`, and
/// applied generic wrappers so e.g. `inspect_record_fields::<Subject, describe>(once(@mutable counts))`
/// binds `Context = Counts` rather than `@mutable Counts`).
pub(super) fn infer_generic_argument_from_call(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    typed: &TypedSideTable,
    prepared: &mut CallTable<'_>,
    callee_machine: &Machine,
    parameter_index: usize,
    argument_handles: &[ExpressionHandle],
    active_spec_arguments: &[u32],
    inferred_call_arguments: &[u32],
    worklist: &mut Vec<ExpressionHandle>,
) -> Option<u32> {
    let callee_type_parameters = syntax.items.type_parameters(callee_machine.type_parameters);
    let target_param_name = callee_type_parameters
        .get(parameter_index)?
        .name
        .as_str(syntax);
    let first_state_handle = *syntax.items.state_handles(callee_machine.states).first()?;
    let first_state = syntax.items.state(first_state_handle);
    let formal_parameters = syntax.items.state_parameters(first_state.parameters);

    for (&formal_handle, &arg_expr) in formal_parameters.iter().zip(argument_handles.iter()) {
        let formal = syntax.items.state_parameter(formal_handle);
        let Some(arg_slot) = dense_index.expression_slot(arg_expr) else {
            continue;
        };
        let Some(raw_arg_ty) = typed.expression_type(arg_slot) else {
            continue;
        };
        let actual_type_id = substitute_type_id(raw_arg_ty, typed, active_spec_arguments);
        if actual_type_id == NONE_SENTINEL {
            continue;
        }
        if let Some(inferred) = unify_type_param_from_reference(
            syntax,
            typed,
            prepared,
            target_param_name,
            formal.type_reference,
            actual_type_id,
            0,
        ) && inferred != NONE_SENTINEL
        {
            // Peeling a reference can expose an interned concrete slice even
            // when the enclosing reference has no concrete pool row.
            if inferred & 0xC000_0000 == 0
                && let Some(ty) = TypeId::new(inferred)
            {
                return Some(substitute_type_id(ty, typed, active_spec_arguments));
            }
            return Some(inferred);
        }
    }

    // Also infer trailing type or const-extent parameters from `requires` type equations
    // such as `requires Length == [u8; Capacity]` where `Length` is already bound in
    // `inferred_call_args`.
    infer_generic_argument_from_requires_equations(
        syntax,
        typed,
        prepared,
        callee_machine,
        target_param_name,
        inferred_call_arguments,
        worklist,
    )
}

// A named index in a generic instance refers to the constant declaration,
// not to the declaration's carrier type. Only evaluated symbols have a value.
pub(super) fn named_const_index(
    typed: &TypedSideTable,
    prepared: &PreparedSideTable,
    argument: u32,
) -> Option<ConstValueId> {
    let row = typed.type_pool.row(TypeId::new(argument)?)?;
    if row.kind != TypeKind::Data {
        return None;
    }
    prepared.symbol_const_id(row.data_first)
}

pub(super) fn infer_generic_argument_from_requires_equations(
    syntax: &SyntaxTrees,
    typed: &TypedSideTable,
    prepared: &mut CallTable<'_>,
    callee_machine: &Machine,
    target_param_name: &str,
    inferred_call_arguments: &[u32],
    worklist: &mut Vec<ExpressionHandle>,
) -> Option<u32> {
    use syntax_trees::item::{CapabilityContractKind, ProofFact};

    if inferred_call_arguments.is_empty() {
        return None;
    }
    let callee_type_parameters = syntax.items.type_parameters(callee_machine.type_parameters);
    worklist.clear();
    for contract in syntax.items.capability_contracts(callee_machine.contracts) {
        if !matches!(contract.kind, CapabilityContractKind::Requires) {
            continue;
        }
        for fact in syntax.items.proof_facts(contract.facts) {
            if let ProofFact::Expression(expr_handle) = fact {
                worklist.push(*expr_handle);
            }
        }
    }
    while let Some(expr_handle) = worklist.pop() {
        let ExpressionNode::Binary(binary) = syntax.expressions.expression(expr_handle) else {
            continue;
        };
        if matches!(binary.operator, BinaryOperator::And | BinaryOperator::Or) {
            worklist.push(binary.right);
            worklist.push(binary.left);
            continue;
        }
        if binary.operator != BinaryOperator::Equal {
            continue;
        }
        for (parameter_side, ref_side) in [(binary.left, binary.right), (binary.right, binary.left)]
        {
            let ExpressionNode::Name {
                members,
                application: None,
                ..
            } = syntax.expressions.expression(parameter_side)
            else {
                continue;
            };
            let idents = syntax.expressions.identifier_path_members(*members);
            if idents.len() != 1 {
                continue;
            }
            let bound_name = idents[0].as_str(syntax);
            let Some(other_idx) = callee_type_parameters
                .iter()
                .position(|param| param.name.as_str(syntax) == bound_name)
            else {
                continue;
            };
            let Some(&bound_type_id) = inferred_call_arguments.get(other_idx) else {
                continue;
            };
            if bound_type_id == NONE_SENTINEL {
                continue;
            }
            match syntax.expressions.expression(ref_side) {
                ExpressionNode::TypeExpression(type_ref) => {
                    if let Some(inferred) = unify_type_param_from_reference(
                        syntax,
                        typed,
                        prepared,
                        target_param_name,
                        *type_ref,
                        bound_type_id,
                        0,
                    ) && inferred != NONE_SENTINEL
                    {
                        return Some(inferred);
                    }
                }
                ExpressionNode::Name {
                    members: ref_members,
                    application,
                    ..
                } => {
                    let ref_idents = syntax.expressions.identifier_path_members(*ref_members);
                    if application.is_none()
                        && ref_idents.len() == 1
                        && ref_idents[0].as_str(syntax) == target_param_name
                    {
                        return Some(bound_type_id);
                    }
                    if let Some(app) = application
                        && let Some(leaf) = ref_idents.last()
                    {
                        let base_name = leaf.as_str(syntax);
                        let actual_row =
                            TypeId::new(bound_type_id).and_then(|id| typed.type_pool.row(id));
                        if let Some(row) = actual_row {
                            if row.kind == TypeKind::Int
                                && ((base_name == "u" && row.data_first == 0)
                                    || (base_name == "i" && row.data_first != 0))
                                && app.arguments.len() == 1
                            {
                                let arg0 = &app.arguments[0];
                                let matches_target = if arg0.type_reference.is_valid() {
                                    matches!(
                                        syntax.type_references.type_reference(arg0.type_reference),
                                        TypeReferenceNode::Named(id)
                                            if id.as_str(syntax) == target_param_name
                                    )
                                } else {
                                    arg0.application.is_none()
                                        && arg0.path.len() == 1
                                        && arg0.path[0].as_str(syntax) == target_param_name
                                };
                                if matches_target {
                                    let const_id = prepared.scalar(PreparedConstValue::Uint(
                                        u64::from(row.data_second),
                                    ))?;
                                    return Some(encode_spec_const_value(const_id));
                                }
                            } else if row.kind == TypeKind::GenericInstance {
                                let actual_arguments = typed
                                    .type_pool
                                    .arguments_slice(row.data_second, row.data_third);
                                if app.arguments.len() == actual_arguments.len() {
                                    for (arg_pat, &actual_arg) in
                                        app.arguments.iter().zip(actual_arguments.iter())
                                    {
                                        if arg_pat.type_reference.is_valid() {
                                            if let Some(found) = unify_type_param_from_reference(
                                                syntax,
                                                typed,
                                                prepared,
                                                target_param_name,
                                                arg_pat.type_reference,
                                                actual_arg,
                                                0,
                                            ) {
                                                let found = TypeId::new(found)
                                                    .and_then(|tid| {
                                                        typed.type_pool.const_u64_value(tid)
                                                    })
                                                    .and_then(|const_value| {
                                                        prepared
                                                            .scalar(PreparedConstValue::Uint(
                                                                const_value,
                                                            ))
                                                            .map(encode_spec_const_value)
                                                    })
                                                    .unwrap_or(found);
                                                return Some(found);
                                            }
                                        } else if arg_pat.application.is_none()
                                            && arg_pat.path.len() == 1
                                            && arg_pat.path[0].as_str(syntax) == target_param_name
                                        {
                                            let found = TypeId::new(actual_arg)
                                                .and_then(|tid| {
                                                    typed.type_pool.const_u64_value(tid)
                                                })
                                                .and_then(|const_value| {
                                                    prepared
                                                        .scalar(PreparedConstValue::Uint(
                                                            const_value,
                                                        ))
                                                        .map(encode_spec_const_value)
                                                })
                                                .unwrap_or(actual_arg);
                                            return Some(found);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                ExpressionNode::Match(_)
                | ExpressionNode::Block(_)
                | ExpressionNode::SavedSubject(_)
                | ExpressionNode::ArrayLiteral(_)
                | ExpressionNode::Atomic(_)
                | ExpressionNode::Binary(_)
                | ExpressionNode::Boolean(_)
                | ExpressionNode::Cast(_)
                | ExpressionNode::Call(_)
                | ExpressionNode::Float(_)
                | ExpressionNode::UndeterminedNaN(_)
                | ExpressionNode::Indexed(_)
                | ExpressionNode::Integer(_)
                | ExpressionNode::Membership(_)
                | ExpressionNode::Member(_)
                | ExpressionNode::Borrow(_)
                | ExpressionNode::Range(_)
                | ExpressionNode::RequirementBinding(_)
                | ExpressionNode::StructLiteral(_)
                | ExpressionNode::String(_)
                | ExpressionNode::Unary(_)
                | ExpressionNode::ZeroValue(_) => {}
            }
        }
    }
    None
}

pub(super) fn unify_type_param_from_reference(
    syntax: &SyntaxTrees,
    typed: &TypedSideTable,
    prepared: &mut CallTable<'_>,
    target_param_name: &str,
    type_reference: TypeReferenceHandle,
    actual_type_id: u32,
    depth: usize,
) -> Option<u32> {
    if depth > 16 || !type_reference.is_valid() || actual_type_id == NONE_SENTINEL {
        return None;
    }
    let actual_row = TypeId::new(actual_type_id).and_then(|id| typed.type_pool.row(id));
    match syntax.type_references.type_reference(type_reference) {
        TypeReferenceNode::Named(ident) => {
            (ident.as_str(syntax) == target_param_name).then_some(actual_type_id)
        }
        TypeReferenceNode::ConstExpression(expr) => {
            if let ExpressionNode::Name { members, .. } = syntax.expressions.expression(*expr) {
                let idents = syntax.expressions.identifier_path_members(*members);
                if idents.len() == 1 && idents[0].as_str(syntax) == target_param_name {
                    return Some(actual_type_id);
                }
            }
            None
        }
        TypeReferenceNode::Reference { referee, .. } => {
            let row = actual_row?;
            if row.kind == TypeKind::Reference {
                return unify_type_param_from_reference(
                    syntax,
                    typed,
                    prepared,
                    target_param_name,
                    *referee,
                    row.data_first,
                    depth + 1,
                );
            }
            if row.kind == TypeKind::Slice
                && let TypeReferenceNode::Slice { element_type } =
                    syntax.type_references.type_reference(*referee)
            {
                return unify_type_param_from_reference(
                    syntax,
                    typed,
                    prepared,
                    target_param_name,
                    *element_type,
                    row.data_first,
                    depth + 1,
                );
            }
            None
        }
        TypeReferenceNode::Slice { element_type } => {
            let row = actual_row?;
            if row.kind == TypeKind::Slice {
                return unify_type_param_from_reference(
                    syntax,
                    typed,
                    prepared,
                    target_param_name,
                    *element_type,
                    row.data_first,
                    depth + 1,
                );
            }
            if row.kind == TypeKind::Reference
                && let Some(inner_row) =
                    TypeId::new(row.data_first).and_then(|id| typed.type_pool.row(id))
                && inner_row.kind == TypeKind::Slice
            {
                return unify_type_param_from_reference(
                    syntax,
                    typed,
                    prepared,
                    target_param_name,
                    *element_type,
                    inner_row.data_first,
                    depth + 1,
                );
            }
            None
        }
        TypeReferenceNode::FixedArray {
            element_type,
            length,
        } => {
            let row = actual_row?;
            if row.kind != TypeKind::Array {
                return None;
            }
            if let Some(found) = unify_type_param_from_reference(
                syntax,
                typed,
                prepared,
                target_param_name,
                *element_type,
                row.data_first,
                depth + 1,
            ) {
                return Some(found);
            }
            let length_param_name = match length {
                FixedArrayLength::ConstParameter(ident) => Some(ident.as_str(syntax)),
                FixedArrayLength::Expression(len_ref) => {
                    match syntax.type_references.type_reference(*len_ref) {
                        TypeReferenceNode::Named(ident) => Some(ident.as_str(syntax)),
                        TypeReferenceNode::Reference { .. }
                        | TypeReferenceNode::Constrained { .. }
                        | TypeReferenceNode::FixedArray { .. }
                        | TypeReferenceNode::Slice { .. }
                        | TypeReferenceNode::Generic { .. }
                        | TypeReferenceNode::StaticSelection(_)
                        | TypeReferenceNode::ConstructorCarrier(_)
                        | TypeReferenceNode::Callable { .. }
                        | TypeReferenceNode::ConstExpression(_)
                        | TypeReferenceNode::SomeOpening(_)
                        | TypeReferenceNode::Unit => None,
                    }
                }
                FixedArrayLength::Literal(_) | FixedArrayLength::ConstCall(_) => None,
            };
            if length_param_name == Some(target_param_name)
                && let Some(actual_tid) = TypeId::new(actual_type_id)
                && let FixedArrayExtent::Literal(extent) = typed.type_pool.array_extent(actual_tid)
            {
                let const_id = prepared.scalar(PreparedConstValue::Uint(extent))?;
                return Some(encode_spec_const_value(const_id));
            }
            None
        }
        TypeReferenceNode::Generic {
            base_name,
            arguments,
            ..
        } => {
            let row = actual_row?;
            let argument_refs = syntax.type_references.type_reference_handles(*arguments);
            if row.kind == TypeKind::Int {
                let base = base_name.as_str(syntax);
                if ((base == "u" && row.data_first == 0) || (base == "i" && row.data_first != 0))
                    && argument_refs.len() == 1
                    && matches!(
                        syntax.type_references.type_reference(argument_refs[0]),
                        TypeReferenceNode::Named(id) if id.as_str(syntax) == target_param_name
                    )
                {
                    let const_id =
                        prepared.scalar(PreparedConstValue::Uint(u64::from(row.data_second)))?;
                    return Some(encode_spec_const_value(const_id));
                }
                return None;
            }
            if row.kind != TypeKind::GenericInstance {
                return None;
            }
            let argument_refs = syntax.type_references.type_reference_handles(*arguments);
            let actual_arguments = typed
                .type_pool
                .arguments_slice(row.data_second, row.data_third);
            for (&arg_ref, &actual_arg) in argument_refs.iter().zip(actual_arguments.iter()) {
                if let Some(found) = unify_type_param_from_reference(
                    syntax,
                    typed,
                    prepared,
                    target_param_name,
                    arg_ref,
                    actual_arg,
                    depth + 1,
                ) {
                    return Some(found);
                }
            }
            None
        }
        TypeReferenceNode::StaticSelection(selection) => {
            let application = selection.application.as_ref()?;
            let row = actual_row?;
            if row.kind != TypeKind::GenericInstance {
                return None;
            }
            let actual_arguments = typed
                .type_pool
                .arguments_slice(row.data_second, row.data_third);
            for (static_arg, &actual_arg) in
                application.arguments.iter().zip(actual_arguments.iter())
            {
                if static_arg.type_reference.is_valid() {
                    if let Some(found) = unify_type_param_from_reference(
                        syntax,
                        typed,
                        prepared,
                        target_param_name,
                        static_arg.type_reference,
                        actual_arg,
                        depth + 1,
                    ) {
                        return Some(found);
                    }
                } else if static_arg.path.len() == 1
                    && static_arg.path[0].as_str(syntax) == target_param_name
                {
                    return Some(actual_arg);
                }
            }
            None
        }
        TypeReferenceNode::Constrained { base_type, .. } => {
            let unwrapped = match actual_row {
                Some(row) if row.kind == TypeKind::PolicyInteger => row.data_first,
                _ => actual_type_id,
            };
            unify_type_param_from_reference(
                syntax,
                typed,
                prepared,
                target_param_name,
                *base_type,
                unwrapped,
                depth + 1,
            )
        }
        TypeReferenceNode::ConstructorCarrier(_)
        | TypeReferenceNode::Callable { .. }
        | TypeReferenceNode::SomeOpening(_)
        | TypeReferenceNode::Unit => None,
    }
}

// =============================================================================
// Read-only frozen SyntaxTrees traversal helpers
// =============================================================================

// Only omit calls when the same closed type comparison that lowering folds
// selects another arm. A dynamic guard still demands all possible targets.
pub(super) fn specialized_type_guard(
    inputs: PreparationInputs<'_>,
    guard: ExpressionHandle,
    parameters: &[TypeParameter],
    arguments: &[u32],
) -> Option<bool> {
    if parameters.is_empty() || arguments.is_empty() {
        return None;
    }
    let PreparationInputs {
        syntax,
        dense_index,
        typed,
        resolved,
    } = inputs;
    let ExpressionNode::Binary(binary) = syntax.expressions.expression(guard) else {
        return None;
    };
    let resolve = |operand| {
        if let ExpressionNode::TypeExpression(reference) = syntax.expressions.expression(operand) {
            let ty = typed.type_reference_type(dense_index.type_reference_slot(*reference)?)?;
            let row = typed.type_pool.row(ty)?;
            if row.kind != TypeKind::GenericInstance
                || !typed
                    .type_pool
                    .arguments_slice(row.data_second, row.data_third)
                    .iter()
                    .all(|&argument| {
                        TypeId::new(argument).is_some_and(|argument| {
                            matches!(
                                typed.type_pool.kind(argument),
                                Some(
                                    TypeKind::Int
                                        | TypeKind::Float
                                        | TypeKind::Bool
                                        | TypeKind::Data
                                )
                            ) || typed.type_pool.const_u64_value(argument).is_some()
                        })
                    })
            {
                return None;
            }
            return Some((ty, false));
        }
        let ExpressionNode::Name {
            members,
            application: None,
        } = syntax.expressions.expression(operand)
        else {
            return None;
        };
        let [identifier] = syntax.expressions.identifier_path_members(*members) else {
            return None;
        };
        let name = identifier.as_str(syntax);
        if let Some(position) = parameters
            .iter()
            .position(|parameter| parameter.name.as_str(syntax) == name)
        {
            let argument = *arguments.get(position)?;
            if argument & 0xc000_0000 != 0 {
                return None;
            }
            return Some((TypeId::new(argument)?, true));
        }
        if let Some(primitive) = typed.builtin_operand(identifier.source_span()) {
            return Some((primitive, false));
        }
        let symbol = resolved.expression_symbol(dense_index, operand)?;
        let ty = typed.expression_type(dense_index.expression_slot(operand)?)?;
        let row = typed.type_pool.row(ty)?;
        (row.kind == TypeKind::Data && row.data_first == symbol.raw()).then_some((ty, false))
    };
    let (left, left_parameter) = resolve(binary.left)?;
    let (right, right_parameter) = resolve(binary.right)?;
    if !left_parameter && !right_parameter {
        return None;
    }
    match binary.operator {
        BinaryOperator::Equal => Some(left == right),
        BinaryOperator::NotEqual => Some(left != right),
        BinaryOperator::Add
        | BinaryOperator::And
        | BinaryOperator::BitwiseAnd
        | BinaryOperator::BitwiseOr
        | BinaryOperator::BitwiseXor
        | BinaryOperator::Divide
        | BinaryOperator::Greater
        | BinaryOperator::GreaterOrEqual
        | BinaryOperator::Less
        | BinaryOperator::LessOrEqual
        | BinaryOperator::Modulo
        | BinaryOperator::Multiply
        | BinaryOperator::Or
        | BinaryOperator::ShiftLeft
        | BinaryOperator::ShiftRight
        | BinaryOperator::Subtract => None,
    }
}
