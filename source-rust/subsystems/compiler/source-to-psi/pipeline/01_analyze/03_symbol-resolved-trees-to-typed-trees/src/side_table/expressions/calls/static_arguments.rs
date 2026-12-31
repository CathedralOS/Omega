// Explicit type, integer-width, and static machine argument lowering for Stage 03 call expressions.

use super::*;

impl<'input> SideTableTyper<'input> {
    pub(in crate::side_table) fn lower_explicit_call_type_arguments(
        &mut self,
        handle: ExpressionHandle,
        call: &TableCallExpression,
        generic_owner: Option<u32>,
        span: SourceSpan,
    ) -> Vec<u32> {
        let arguments = if call.machine_arguments.is_empty()
            && call.callee.is_valid()
            && let ExpressionNode::Name {
                application: Some(app),
                ..
            } = self.ast.expressions.expression(call.callee)
        {
            &app.arguments[..]
        } else {
            &call.machine_arguments[..]
        };
        if arguments.is_empty() {
            return Vec::new();
        }
        let (public_count, const_count) = generic_owner.map_or((0, 0), |owner| {
            let mut public_count = 0usize;
            let mut const_count = 0usize;
            for entry in self.generic_params.for_owner(owner) {
                if entry.public_index.is_some() {
                    public_count += 1;
                    const_count += usize::from(entry.is_const);
                }
            }
            (public_count, const_count)
        });
        let const_only = arguments.len() < public_count && arguments.len() == const_count;
        let expected_param_for = |params: &super::generics::GenericParameters,
                                  arg_index: usize|
         -> Option<(Option<TypeId>, bool)> {
            let owner = generic_owner?;
            if const_only {
                params
                    .for_owner(owner)
                    .filter(|entry| entry.public_index.is_some() && entry.is_const)
                    .nth(arg_index)
                    .map(|entry| (entry.const_type, entry.is_value_param))
            } else {
                params
                    .for_owner(owner)
                    .find(|entry| entry.param_index == arg_index as u32 && entry.is_const)
                    .map(|entry| (entry.const_type, entry.is_value_param))
            }
        };
        let mut explicit_arguments = Vec::with_capacity(arguments.len());
        for (ordinal, argument) in arguments.iter().enumerate() {
            let expected_parameter = expected_param_for(&self.generic_params, ordinal);
            let expected_const = expected_parameter.and_then(|(ty, _)| ty);
            let is_value_parameter = expected_parameter.is_some_and(|(_, value)| value);
            // Validate static enum/data-carrier arguments (e.g. `Other::Fixed` passed to
            // `const Plan: Storage`, or forwarded `const Plan: OtherStorage` passed to
            // `const Plan: ActivationStorage`) against the parameter's declared carrier.
            if let Some(expected_ty) = expected_const
                && let Some(exp_row) = self.typed.type_pool.row(expected_ty)
                && exp_row.kind == TypeKind::Data
                && self.data_names.contains_key(exp_row.data_first)
            {
                let expected_owner = exp_row.data_first;
                let actual_owner = if let Some(sym) = self
                    .resolved
                    .static_argument_symbol(self.dense_index, argument)
                {
                    if let Some((variant_owner, _)) = self.resolved.variant_owner(sym) {
                        Some(variant_owner.raw())
                    } else if let Some(active) = self.const_parameter(sym)
                        && let Some(actual_ty) = active.const_type
                        && let Some(act_row) = self.typed.type_pool.row(actual_ty)
                        && act_row.kind == TypeKind::Data
                    {
                        Some(act_row.data_first)
                    } else {
                        None
                    }
                } else if let [single] = argument.path.as_ref()
                    && argument.application.is_none()
                    && let Some(active) =
                        self.active_generic_params.iter().rev().find(|p| {
                            p.is_const && p.param_name.as_ref() == single.as_str(self.ast)
                        })
                    && let Some(actual_ty) = active.const_type
                    && let Some(act_row) = self.typed.type_pool.row(actual_ty)
                    && act_row.kind == TypeKind::Data
                {
                    Some(act_row.data_first)
                } else {
                    None
                };
                if let Some(actual_owner) = actual_owner
                    && actual_owner != expected_owner
                {
                    let exp_name = self
                        .data_names
                        .get(expected_owner)
                        .copied()
                        .unwrap_or("data");
                    let act_name = self.data_names.get(actual_owner).copied().unwrap_or("data");
                    let argument_span = argument
                        .selected_members(self.ast)
                        .last()
                        .map(|ident| ident.source_span())
                        .unwrap_or(span);
                    self.record_diagnostic(
                        TypeRefusalKind::TypeMismatch,
                        argument_span,
                        Some(expected_ty),
                        None,
                        format!(
                            "static argument carrier `{act_name}` does not match expected carrier `{exp_name}`"
                        ),
                    );
                }
            }
            if let Some(argument_type) = self.lower_static_machine_argument_with_expected(
                argument,
                expected_const,
                is_value_parameter,
                span,
            ) {
                if !argument.type_reference.is_valid()
                    && ((argument.application.is_some()
                        && matches!(
                            self.typed.type_pool.kind(argument_type),
                            Some(TypeKind::GenericInstance | TypeKind::ClassifiedScalar)
                        ))
                        || (expected_const.is_none()
                            && matches!(
                                self.typed.type_pool.kind(argument_type),
                                Some(
                                    TypeKind::Bool
                                        | TypeKind::Int
                                        | TypeKind::Float
                                        | TypeKind::ClassifiedScalar
                                )
                            )))
                    && let Some(slot) = self.dense_index.expression_slot(handle)
                {
                    self.write_applied_call_argument(slot, ordinal as u32, argument_type);
                }
                if let Some(owner) = generic_owner
                    && let Some(owner_sym) = SymbolId::new(owner)
                {
                    let owner_tparams = self
                        .find_machine_for_symbol(owner_sym)
                        .map(|machine| self.ast.items.type_parameters(machine.type_parameters));
                    if let Some(param) = owner_tparams.and_then(|params| params.get(ordinal))
                        && param.bounds.multiplicity != language_core::Multiplicity::Affine
                        && let Some(row) = self.typed.type_pool.row(argument_type)
                        && matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance)
                        && let Some(arg_sym) = SymbolId::new(row.data_first)
                        && let Some(arg_data) = self.data_definition_by_symbol(arg_sym)
                        && arg_data.properties.multiplicity != param.bounds.multiplicity
                    {
                        use language_core::Multiplicity;
                        let actual = match arg_data.properties.multiplicity {
                            Multiplicity::Linear => "`[linear]`",
                            Multiplicity::Affine => "neither `[copy]` nor `[linear]`",
                            Multiplicity::Unrestricted => "`[copy]`",
                        };
                        let required = match param.bounds.multiplicity {
                            Multiplicity::Linear => "linear",
                            Multiplicity::Unrestricted => "copy",
                            Multiplicity::Affine => unreachable!("unconstrained binder"),
                        };
                        let arg_name = arg_data.name.as_str(self.ast);
                        let param_name = param.name.as_str(self.ast);
                        self.record_diagnostic(
                            TypeRefusalKind::ContractMismatch,
                            span,
                            None,
                            Some(argument_type),
                            format!(
                                "type argument `{arg_name}` for `{param_name}` has {actual} but the binder requires `[{required}]`"
                            ),
                        );
                    }
                }
                explicit_arguments.push(argument_type.raw());
            }
        }
        let callee_name = if !call.target.as_str(self.ast).is_empty() {
            call.target.as_str(self.ast)
        } else if call.callee.is_valid()
            && let ExpressionNode::Name { members, .. } =
                self.ast.expressions.expression(call.callee)
        {
            self.ast
                .expressions
                .identifier_path_members(*members)
                .last()
                .map_or("", |ident| ident.as_str(self.ast))
        } else {
            ""
        };
        if let [accessor_raw, value_raw] = explicit_arguments.as_slice()
            && let (Some(accessor_ty), Some(value_ty)) =
                (TypeId::new(*accessor_raw), TypeId::new(*value_raw))
            && matches!(
                callee_name.rsplit("::").next().unwrap_or(callee_name),
                "read" | "write" | "take" | "swap"
            )
            && let Some(acc_row) = self.typed.type_pool.row(accessor_ty)
            && acc_row.kind == TypeKind::GenericInstance
            && acc_row.data_third == 1
            && self.resolved.intrinsic(acc_row.data_first) == Some(IntrinsicDeclaration::Accessor)
            && let Some(&elem_raw) = self
                .typed
                .type_pool
                .arguments_slice(acc_row.data_second, 1)
                .first()
            && let Some(elem_ty) = TypeId::new(elem_raw)
            && !self.is_generic_parameter_type(elem_ty)
            && !self.is_generic_parameter_type(value_ty)
            && !self.typed.type_pool.types_compatible(elem_ty, value_ty)
        {
            self.record_diagnostic(
                TypeRefusalKind::TypeMismatch,
                span,
                Some(elem_ty),
                Some(value_ty),
                "placed accessor requires Accessor<Value> and its exact value type".to_owned(),
            );
        }
        explicit_arguments
    }

    pub(super) fn lower_applied_integer_width_static_argument(
        &mut self,
        argument: &StaticMachineArgument,
        constructor_name: &str,
        application: &syntax_trees::expression::StaticSymbolApplication,
        span: SourceSpan,
    ) -> Option<TypeId> {
        if application.arguments.len() != 1 {
            self.record_refusal(TypeRefusalKind::ArityMismatch, span, None, None);
            return None;
        }
        let signed = u32::from(constructor_name == "i");
        let expected_intrinsic = if signed == 0 {
            IntrinsicDeclaration::Unsigned
        } else {
            IntrinsicDeclaration::Signed
        };
        let owner_symbol_id = self
            .resolved
            .static_argument_symbol(self.dense_index, argument)
            .map(SymbolId::raw)
            .or_else(|| {
                self.resolved
                    .intrinsics
                    .iter()
                    .find_map(|&(sym, kind)| (kind == expected_intrinsic).then_some(sym.raw()))
            });
        if let Some(owner) = owner_symbol_id
            && !self.data_names.contains_key(owner)
        {
            self.record_data_name(owner, if signed == 0 { "u" } else { "i" }, None);
        }

        let intern_concrete_width = |typer: &mut Self, width: u64| -> Option<TypeId> {
            if width == 0 {
                typer.record_diagnostic(
                    TypeRefusalKind::TypeMismatch,
                    span,
                    None,
                    None,
                    format!(
                        "`{constructor_name}<0>` has a zero width: an integer width must be positive (TypeMismatch)"
                    ),
                );
                None
            } else if let Ok(bits) = u32::try_from(width) {
                Some(typer.typed.type_pool.intern(TypeKind::Int, signed, bits, 0))
            } else {
                typer.record_diagnostic(
                    TypeRefusalKind::TypeMismatch,
                    span,
                    None,
                    None,
                    "the integer width exceeds the type table's capacity (TypeMismatch)".into(),
                );
                None
            }
        };

        let width_argument = &application.arguments[0];
        if let Some(literal) = &width_argument.const_literal {
            if let Some(landing) = literal.landing() {
                let actual =
                    type_id_from_landed_integer(&mut self.typed.type_pool, landing.landed_type);
                if actual != TypeId::U64 {
                    self.record_diagnostic(
                        TypeRefusalKind::TypeMismatch,
                        span,
                        Some(TypeId::U64),
                        Some(actual),
                        "an integer width requires a value of type u64".into(),
                    );
                    return None;
                }
            }
            let Some(width) = literal.value_u64() else {
                self.record_diagnostic(
                    TypeRefusalKind::TypeMismatch,
                    span,
                    Some(TypeId::U64),
                    None,
                    "an integer width requires a value of type u64".into(),
                );
                return None;
            };
            return intern_concrete_width(self, width);
        }

        if width_argument.type_reference.is_valid() {
            if let TypeReferenceNode::ConstExpression(expr) = self
                .ast
                .type_references
                .type_reference(width_argument.type_reference)
            {
                let expr = *expr;
                if let Some(actual) = self.type_expression(expr, Some(TypeId::U64))
                    && actual != TypeId::U64
                    && actual != TypeId::UNTYPED_INT
                {
                    self.record_diagnostic(
                        TypeRefusalKind::TypeMismatch,
                        span,
                        Some(TypeId::U64),
                        Some(actual),
                        "an integer width requires a value of type u64".into(),
                    );
                    return None;
                }
                if let Some(width) = self.eval_const_u64(expr, 0) {
                    return intern_concrete_width(self, width);
                }
                if let Some(symbol) = self.resolved.expression_symbol(self.dense_index, expr)
                    && let Some(owner) = owner_symbol_id
                {
                    if let Some(active) = self.const_parameter(symbol).cloned() {
                        if active.const_type.is_some_and(|ty| ty != TypeId::U64) {
                            self.record_diagnostic(
                                TypeRefusalKind::TypeMismatch,
                                span,
                                Some(TypeId::U64),
                                active.const_type,
                                "an integer width requires a value of type u64".into(),
                            );
                            return None;
                        }
                        let parameter_type = self.typed.type_pool.intern(
                            TypeKind::GenericParam,
                            symbol.raw(),
                            active.param_index,
                            0,
                        );
                        return Some(
                            self.typed
                                .type_pool
                                .intern_generic_instance(owner, &[parameter_type.raw()]),
                        );
                    }
                    if self.const_symbols[symbol.zero_based_index()] {
                        if let Some(actual) = self.symbol_type(symbol)
                            && actual != TypeId::U64
                        {
                            self.record_diagnostic(
                                TypeRefusalKind::TypeMismatch,
                                span,
                                Some(TypeId::U64),
                                Some(actual),
                                "an integer width requires a value of type u64".into(),
                            );
                            return None;
                        }
                        let const_type = self.typed.type_pool.intern_data(symbol.raw());
                        return Some(
                            self.typed
                                .type_pool
                                .intern_generic_instance(owner, &[const_type.raw()]),
                        );
                    }
                }
            }
            self.record_diagnostic(
                TypeRefusalKind::TypeMismatch,
                span,
                Some(TypeId::U64),
                None,
                "an integer width requires a value of type u64".into(),
            );
            return None;
        }

        if let Some(width_ident) = width_argument.path.last() {
            let width_text = width_ident.as_str(self.ast);
            if let Some(active) = self
                .active_generic_params
                .iter()
                .rev()
                .find(|param| param.param_name.as_ref() == width_text)
                .cloned()
            {
                if !active.is_const || active.const_type.is_some_and(|ty| ty != TypeId::U64) {
                    self.record_diagnostic(
                        TypeRefusalKind::TypeMismatch,
                        span,
                        Some(TypeId::U64),
                        active.const_type,
                        "an integer width requires a value of type u64".into(),
                    );
                    return None;
                }
                let parameter_symbol = if let Some(existing) = self
                    .generic_params
                    .param_by_index(active.owner_symbol, active.param_index)
                    .and_then(|entry| entry.param_symbol)
                {
                    existing.raw()
                } else {
                    let synthetic = active
                        .owner_symbol
                        .wrapping_mul(1024)
                        .wrapping_add(active.param_index + 1)
                        | 0x4000_0000;
                    if let Some(symbol) = SymbolId::new(synthetic) {
                        self.generic_params.backfill_param_symbol(
                            active.owner_symbol,
                            active.param_index,
                            symbol,
                        );
                    }
                    synthetic
                };
                let parameter_type = self.typed.type_pool.intern(
                    TypeKind::GenericParam,
                    parameter_symbol,
                    active.param_index,
                    0,
                );
                let owner = owner_symbol_id?;
                return Some(
                    self.typed
                        .type_pool
                        .intern_generic_instance(owner, &[parameter_type.raw()]),
                );
            }
            if let Some(symbol) = self
                .resolved
                .static_argument_symbol(self.dense_index, width_argument)
            {
                if let Some(actual) = self.symbol_type(symbol)
                    && actual != TypeId::U64
                {
                    self.record_diagnostic(
                        TypeRefusalKind::TypeMismatch,
                        span,
                        Some(TypeId::U64),
                        Some(actual),
                        "an integer width requires a value of type u64".into(),
                    );
                    return None;
                }
                if !self.const_symbols[symbol.zero_based_index()] {
                    self.record_diagnostic(
                        TypeRefusalKind::TypeMismatch,
                        span,
                        Some(TypeId::U64),
                        self.symbol_type(symbol),
                        "an integer width requires a value of type u64".into(),
                    );
                    return None;
                }
                if let Some(value) = self.const_value_for_symbol(symbol) {
                    return intern_concrete_width(self, value);
                }
                let owner = owner_symbol_id?;
                let const_type = self.typed.type_pool.intern_data(symbol.raw());
                return Some(
                    self.typed
                        .type_pool
                        .intern_generic_instance(owner, &[const_type.raw()]),
                );
            }
        }

        self.record_diagnostic(
            TypeRefusalKind::TypeMismatch,
            span,
            Some(TypeId::U64),
            None,
            "an integer width requires a value of type u64".into(),
        );
        None
    }

    pub(in crate::side_table) fn lower_static_machine_argument(
        &mut self,
        argument: &StaticMachineArgument,
        span: SourceSpan,
    ) -> Option<TypeId> {
        self.lower_static_machine_argument_with_expected(argument, None, false, span)
    }

    pub(in crate::side_table) fn lower_static_machine_argument_with_expected(
        &mut self,
        argument: &StaticMachineArgument,
        expected_const_type: Option<TypeId>,
        is_value_parameter: bool,
        span: SourceSpan,
    ) -> Option<TypeId> {
        if let Some(literal) = &argument.const_literal
            && let Some(value) = literal.value_u64()
        {
            return Some(self.typed.type_pool.intern_const_u64(value));
        }
        if argument.type_reference.is_valid() {
            if let TypeReferenceNode::ConstExpression(expr) = self
                .ast
                .type_references
                .type_reference(argument.type_reference)
            {
                if let ExpressionNode::Boolean(flag) = self.ast.expressions.expression(*expr) {
                    let _ = self.type_expression(*expr, Some(self.truth_type(expected_const_type)));
                    return Some(self.typed.type_pool.intern_const_bool(*flag));
                }
                if self.is_array_const_expression(*expr) {
                    return self.validate_const_array_expression(*expr, expected_const_type, span);
                }
            }
            return self.lower_type_reference(argument.type_reference, span);
        }
        if let Some(ident) = argument.path.last() {
            let text = ident.as_str(self.ast);
            if argument.path.len() == 1 && matches!(text, "true" | "false") {
                return Some(self.typed.type_pool.intern_const_bool(text == "true"));
            }
            if let Some(active) = self
                .active_generic_params
                .iter()
                .rev()
                .find(|param| param.param_name.as_ref() == text)
                .cloned()
            {
                let parameter_symbol = if let Some(existing) = self
                    .generic_params
                    .param_by_index(active.owner_symbol, active.param_index)
                    .and_then(|entry| entry.param_symbol)
                {
                    existing.raw()
                } else {
                    let synthetic = active
                        .owner_symbol
                        .wrapping_mul(1024)
                        .wrapping_add(active.param_index + 1)
                        | 0x4000_0000;
                    if let Some(symbol) = SymbolId::new(synthetic) {
                        self.generic_params.backfill_param_symbol(
                            active.owner_symbol,
                            active.param_index,
                            symbol,
                        );
                    }
                    synthetic
                };
                return Some(self.typed.type_pool.intern(
                    TypeKind::GenericParam,
                    parameter_symbol,
                    active.param_index,
                    0,
                ));
            }
            let shadowed_by_user = argument.path.len() == 1
                && self
                    .resolved
                    .static_argument_symbol(self.dense_index, argument)
                    .is_some_and(|symbol| self.data_names.contains_key(symbol.raw()));
            if !shadowed_by_user
                && argument.path.len() == 1
                && matches!(text, "u" | "i")
                && let Some(app) = &argument.application
            {
                return self.lower_applied_integer_width_static_argument(argument, text, app, span);
            }
            if !shadowed_by_user
                && argument.application.is_none()
                && let Some(builtin) = builtin_type_from_name(&mut self.typed.type_pool, text)
            {
                return Some(builtin);
            }
            if let Some(symbol) = self
                .resolved
                .static_argument_symbol(self.dense_index, argument)
                && let Some(value) = self.const_value_for_symbol(symbol)
            {
                return Some(self.typed.type_pool.intern_const_u64(value));
            }
            if let Some(symbol) = self
                .resolved
                .static_argument_symbol(self.dense_index, argument)
                && self.resolved.conformance_trait(symbol).is_some()
            {
                // Keep the applied evidence in its original argument slot. Dropping
                // it would shift sibling type arguments into const-only bindings.
                let arguments =
                    self.lower_conformance_application_arguments(symbol, argument, span)?;
                return Some(if arguments.is_empty() {
                    self.typed.type_pool.intern_data(symbol.raw())
                } else {
                    self.typed
                        .type_pool
                        .intern_generic_instance(symbol.raw(), &arguments)
                });
            }
            // A qualified argument can name a different type with the same leaf
            // as a local declaration. Use only the declaration selected in Stage 02.
            let data_symbol = self
                .resolved
                .static_argument_symbol(self.dense_index, argument)
                .and_then(|symbol| {
                    self.data_names
                        .contains_key(symbol.raw())
                        .then_some(symbol.raw())
                });
            if let Some(data_sym) = data_symbol {
                if let Some(&expected_lt_count) = self.owner_lifetime_counts.get(data_sym)
                    && expected_lt_count > 0
                    && argument
                        .application
                        .as_ref()
                        .is_none_or(|app| app.lifetime_arguments.is_empty())
                {
                    let lt_params: Vec<String> = SymbolId::new(data_sym)
                        .and_then(|symbol| self.root_declaration(symbol))
                        .and_then(|item| {
                            if let Item::Data(data) = item {
                                Some(
                                    data.lifetime_parameters
                                        .iter()
                                        .map(|lt| format!("'{}", lt.as_str(self.ast)))
                                        .collect(),
                                )
                            } else {
                                None
                            }
                        })
                        .unwrap_or_else(|| vec!["'a".to_owned()]);
                    let noun = if expected_lt_count == 1 {
                        "argument"
                    } else {
                        "arguments"
                    };
                    let example_params = lt_params.join(", ");
                    self.record_diagnostic(
                        TypeRefusalKind::InvalidLifetimeArgument,
                        ident.source_span(),
                        None,
                        None,
                        format!(
                            "type argument `{text}` supplies no lifetime arguments, but `{text}` takes {expected_lt_count} lifetime {noun}; write `{text}<{example_params}>` with a lifetime binder declared by the enclosing machine"
                        ),
                    );
                    return None;
                }
                if let Some(app) = &argument.application
                    && !app.arguments.is_empty()
                {
                    let mut nested_arguments = Vec::with_capacity(app.arguments.len());
                    for sub_argument in app.arguments.iter() {
                        self.type_argument_depth += 1;
                        let nested = self.lower_static_machine_argument(sub_argument, span);
                        self.type_argument_depth -= 1;
                        if let Some(sub_ty) = nested {
                            nested_arguments.push(sub_ty.raw());
                        }
                    }
                    if nested_arguments.len() == app.arguments.len() {
                        if self.resolved.intrinsic(data_sym)
                            == Some(IntrinsicDeclaration::Classified)
                        {
                            if !app.lifetime_arguments.is_empty() {
                                self.record_refusal(
                                    TypeRefusalKind::InvalidLifetimeArgument,
                                    span,
                                    None,
                                    None,
                                );
                                return None;
                            }
                            if nested_arguments.len() != 2 {
                                self.record_refusal(
                                    TypeRefusalKind::ArityMismatch,
                                    span,
                                    None,
                                    None,
                                );
                                return None;
                            }
                            let carrier = TypeId::new(nested_arguments[0])?;
                            let modality_ty = TypeId::new(nested_arguments[1])?;
                            let carrier_ref = app
                                .arguments
                                .first()
                                .map(|arg| arg.type_reference)
                                .filter(|href| href.is_valid());
                            return self.lower_classified_application(
                                carrier,
                                carrier_ref,
                                modality_ty,
                                span,
                            );
                        }
                        return Some(
                            self.typed
                                .type_pool
                                .intern_generic_instance(data_sym, &nested_arguments),
                        );
                    }
                }
                return Some(self.typed.type_pool.intern_data(data_sym));
            }
            if let Some(alias_sym) = self
                .resolved
                .static_argument_symbol(self.dense_index, argument)
                .filter(|sym| self.find_alias(sym.raw()).is_some())
            {
                let mut nested_arguments = Vec::new();
                if let Some(app) = &argument.application {
                    nested_arguments.reserve(app.arguments.len());
                    for sub_argument in app.arguments.iter() {
                        self.type_argument_depth += 1;
                        let nested = self.lower_static_machine_argument(sub_argument, span);
                        self.type_argument_depth -= 1;
                        if let Some(sub_ty) = nested {
                            nested_arguments.push(sub_ty.raw());
                        }
                    }
                }
                if let Some(expanded) =
                    self.resolve_applied_alias_type(alias_sym.raw(), &nested_arguments, span)
                {
                    return Some(expanded);
                }
            }
            if is_value_parameter
                && argument.application.is_none()
                && let Some(symbol) = self
                    .resolved
                    .static_argument_symbol(self.dense_index, argument)
            {
                let actual_type = self.symbol_type(symbol).or_else(|| {
                    self.local_bindings
                        .iter()
                        .rev()
                        .find(|binding| binding.symbol_id == Some(symbol))
                        .map(|binding| binding.type_id)
                });
                if let (Some(expected_type), Some(actual_type)) = (expected_const_type, actual_type)
                    && !self.types_compatible_with_generic_expected(expected_type, actual_type, 0)
                {
                    self.record_refusal(
                        TypeRefusalKind::TypeMismatch,
                        ident.source_span(),
                        Some(expected_type),
                        Some(actual_type),
                    );
                }
                return Some(self.typed.type_pool.intern_data(symbol.raw()));
            }
            if argument.application.is_none()
                && let Some(symbol) = self
                    .resolved
                    .static_argument_symbol(self.dense_index, argument)
                && let Some((variant_owner, _)) = self.resolved.variant_owner(symbol)
            {
                // Preserve exact variant identity for `Secrecy::Public` / `Secrecy::Secret`
                // (even at depth 0) so `Classified<T, S>` substitution normalizes `Public -> T`.
                let index = if self.type_argument_depth > 0
                    || self.resolved.intrinsic(variant_owner.raw())
                        == Some(IntrinsicDeclaration::Secrecy)
                {
                    symbol
                } else {
                    variant_owner
                };
                return Some(self.typed.type_pool.intern_data(index.raw()));
            }
            if argument.application.is_none()
                && let Some(symbol) = self
                    .resolved
                    .static_argument_symbol(self.dense_index, argument)
                && self
                    .const_symbols
                    .get(symbol.zero_based_index())
                    .copied()
                    .unwrap_or(false)
            {
                if self.type_argument_depth > 0 {
                    return Some(self.typed.type_pool.intern_data(symbol.raw()));
                }
                return Some(
                    self.symbol_type(symbol)
                        .unwrap_or_else(|| self.typed.type_pool.intern_data(symbol.raw())),
                );
            }
            let selected_machine = self
                .resolved
                .static_machine_argument(ident.source_span())
                .and_then(|symbol| {
                    self.symbol_type(symbol)
                        .map(|signature| (Some(symbol), signature))
                });
            if let Some((machine_sym, sig)) = selected_machine {
                if let Some(owner_sym) = machine_sym
                    && let Some(app) = &argument.application
                    && !app.arguments.is_empty()
                {
                    let mut nested_arguments = Vec::with_capacity(app.arguments.len());
                    for sub_argument in app.arguments.iter() {
                        if let Some(sub_ty) = self.lower_static_machine_argument(sub_argument, span)
                        {
                            nested_arguments.push(sub_ty.raw());
                        }
                    }
                    if nested_arguments.len() == app.arguments.len() {
                        let sub_bindings = generic_bindings_for_owner(
                            &self.generic_params,
                            owner_sym.raw(),
                            &nested_arguments,
                        );
                        if !sub_bindings.is_empty() {
                            return Some(substitute_type(
                                &mut self.typed.type_pool,
                                sig,
                                &sub_bindings,
                            ));
                        }
                    }
                }
                return Some(sig);
            }
            if let Some(app) = &argument.application
                && !app.arguments.is_empty()
            {
                for sub_argument in app.arguments.iter() {
                    self.type_argument_depth += 1;
                    let _ = self.lower_static_machine_argument(sub_argument, span);
                    self.type_argument_depth -= 1;
                }
            }
        }
        None
    }
}
