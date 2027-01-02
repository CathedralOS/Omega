// Core expression typing entry points (`type_expression`, `type_expression_in_context`).
// Supporting helpers live in sibling modules under `expressions/`: `domains_and_consts`,
// `destinations`, `openings_and_records`, `bodies`, `const_eval`, `statements`, and `calls/`.

use super::*;

impl<'input> SideTableTyper<'input> {
    pub(super) fn type_expression(
        &mut self,
        handle: ExpressionHandle,
        expected_type: Option<TypeId>,
    ) -> Option<TypeId> {
        self.type_expression_in_context(handle, expected_type, Destination::Value)
    }

    pub(super) fn type_expression_in_context(
        &mut self,
        handle: ExpressionHandle,
        expected_type: Option<TypeId>,
        destination: Destination,
    ) -> Option<TypeId> {
        if !handle.is_valid() {
            return None;
        }
        let span = self.ast.expressions.source_span(handle);
        let inferred_type = match self.ast.expressions.expression(handle) {
            ExpressionNode::Integer(literal) => {
                if let Some(landing) = literal.landing() {
                    let landed_type =
                        type_id_from_landed_integer(&mut self.typed.type_pool, landing.landed_type);
                    let admitted = match literal.decimal_value_i128() {
                        Some(value) => landing.landed_type.admits_i128(value),
                        None => literal
                            .value_bignum()
                            .is_some_and(|value| landing.landed_type.admits(&value)),
                    };
                    if !admitted {
                        self.record_diagnostic(
                            TypeRefusalKind::TypeMismatch,
                            span,
                            Some(landed_type),
                            None,
                            format!(
                                "integer literal `{}` is outside `{}`",
                                literal.canonical_spelling(),
                                landing.landed_type.name()
                            ),
                        );
                        None
                    } else {
                        Some(landed_type)
                    }
                } else {
                    Some(TypeId::UNTYPED_INT)
                }
            }
            ExpressionNode::Float(spelling) => {
                if let Some(format) = spelling.literal(self.ast).and_then(|lit| lit.landing()) {
                    Some(type_id_from_float_format(format))
                } else {
                    Some(TypeId::UNTYPED_FLOAT)
                }
            }
            ExpressionNode::UndeterminedNaN(format) => Some(type_id_from_float_format(*format)),
            ExpressionNode::Boolean(_) => Some(self.truth_type(expected_type)),
            ExpressionNode::String(bytes) => {
                // Bind the literal itself before a surrounding domain cast
                // selects a declaration using this carrier.
                if let Some(expected) =
                    expected_type.filter(|&ty| self.byte_literal_destination(ty))
                {
                    if self.typed.type_pool.kind(expected) == Some(TypeKind::Array)
                        && let FixedArrayExtent::Literal(width) =
                            self.typed.type_pool.array_extent(expected)
                        && bytes.len() as u64 != width
                    {
                        self.record_diagnostic(
                            TypeRefusalKind::TypeMismatch,
                            span,
                            Some(expected),
                            Some(TypeId::STR),
                            format!(
                                "byte literal has {} bytes but the destination requires {width}",
                                bytes.len()
                            ),
                        );
                        None
                    } else {
                        Some(expected)
                    }
                } else {
                    Some(TypeId::STR)
                }
            }
            ExpressionNode::Name {
                members,
                application,
            } => {
                let resolved_symbol = self.resolved.expression_symbol(self.dense_index, handle);
                let idents = self.ast.expressions.identifier_path_members(*members);
                let name_text = idents.last().map_or("", |ident| ident.as_str(self.ast));
                if idents.len() == 1
                    && self
                        .state_opened_packages
                        .iter()
                        .any(|pkg| pkg.invalidated && pkg.dependent_locals.contains(&name_text))
                {
                    self.record_diagnostic(
                        TypeRefusalKind::ContractMismatch,
                        span,
                        None,
                        None,
                        "replacing the whole package invalidates a live dependent projection"
                            .to_owned(),
                    );
                }
                // Handle applied member paths such as `Header::<'bytes>::window` where
                // `members` is `["Header"]` and `application.member` carries `"window"`.
                if let Some(app) = application
                    && app.member.is_valid()
                    && let Some(static_member) = self.ast.expressions.static_member(app.member)
                    && let Some(symbol) = resolved_symbol
                {
                    let selected = static_member.selected_members(self.ast);
                    if let Some(member_ident) = selected.clone().last()
                        && let Some(signature) =
                            self.member_signature(symbol, member_ident.as_str(self.ast))
                    {
                        return Some(signature);
                    }
                    if selected.clone().next().is_some()
                        && (self.data_names.contains_key(symbol.raw())
                            || self.find_alias(symbol.raw()).is_some())
                    {
                        let mut lowered_arguments = Vec::new();
                        for argument in app.arguments.iter() {
                            if let Some(arg_ty) = self.lower_static_machine_argument(argument, span)
                            {
                                lowered_arguments.push(arg_ty.raw());
                            }
                        }
                        if let Some(owner_name) = self.data_names.get(symbol.raw()).copied() {
                            let mut qualified = owner_name.to_owned();
                            let mut parent_end = None;
                            for part in selected.clone() {
                                parent_end = Some(qualified.len());
                                qualified.push_str("::");
                                qualified.push_str(part.as_str(self.ast));
                            }
                            let mut nested_sym = self
                                .lookup_data_symbol_by_name_in(&qualified, span.source_id)
                                .or_else(|| self.lookup_data_symbol_by_name(&qualified));
                            if nested_sym.is_none()
                                && let Some(end) = parent_end
                                && end > owner_name.len()
                            {
                                let parent = &qualified[..end];
                                nested_sym = self
                                    .lookup_data_symbol_by_name_in(parent, span.source_id)
                                    .or_else(|| self.lookup_data_symbol_by_name(parent));
                            }
                            if let Some(target_sym) = nested_sym {
                                if self.find_alias(target_sym).is_some() {
                                    return self.resolve_applied_alias_type(
                                        target_sym,
                                        &lowered_arguments,
                                        span,
                                    );
                                }
                                let ty = if lowered_arguments.is_empty() {
                                    self.typed.type_pool.intern_data(target_sym)
                                } else {
                                    self.typed
                                        .type_pool
                                        .intern_generic_instance(target_sym, &lowered_arguments)
                                };
                                return Some(ty);
                            }
                        }
                        if selected.count() == 1 && !lowered_arguments.is_empty() {
                            // Applied nullary sum case on a generic alias or sum (`Bits::<u32>::Clear`, `Flag::<u32>::Clear`).
                            if self.find_alias(symbol.raw()).is_some() {
                                return self.resolve_applied_alias_type(
                                    symbol.raw(),
                                    &lowered_arguments,
                                    span,
                                );
                            }
                            return Some(
                                self.typed
                                    .type_pool
                                    .intern_generic_instance(symbol.raw(), &lowered_arguments),
                            );
                        }
                    }
                }
                if let Some((binding_type_id, binding_type_reference)) = self
                    .lookup_local(resolved_symbol, name_text)
                    .map(|binding| (binding.type_id, binding.type_reference))
                {
                    let local_type = self.refine_type_with_active_secrecy(binding_type_id);
                    self.record_binding(handle, local_type, binding_type_reference);
                    Some(local_type)
                } else if let Some(symbol) = resolved_symbol {
                    if let Some(symbol_type) = self.symbol_type(symbol) {
                        Some(symbol_type)
                    } else if self.in_contract
                        && self.resolved.intrinsic(symbol.raw())
                            == Some(IntrinsicDeclaration::AddressBound)
                    {
                        // Like embed, the exclusive bound can exceed the executable carrier.
                        Some(TypeId::UNTYPED_INT)
                    } else if self.constant_depth > 0
                        && let Ok(index) = self
                            .inferred_constants
                            .binary_search_by_key(&symbol.raw(), |entry| entry.0.raw())
                    {
                        self.infer_constant(index)
                    } else if let Some(variant) = self.resolved_variant(handle) {
                        // Case values require a carrier. A bare name can be a value binder
                        // even when an unrelated sum declares a case with that spelling.
                        let variant = variant.owner_symbol;
                        let variant_owner_type = expected_type
                            .filter(|&exp| {
                                self.typed.type_pool.row(exp).is_some_and(|row| {
                                    matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance)
                                        && row.data_first == variant
                                })
                            })
                            .unwrap_or_else(|| self.typed.type_pool.intern_data(variant));
                        Some(variant_owner_type)
                    } else if let Some((_, state_sig)) = self
                        .active_machine_states
                        .iter()
                        .rev()
                        .find(|(state_name, _)| *state_name == name_text)
                    {
                        Some(*state_sig)
                    } else if idents.len() >= 2
                        && let Some(signature) = self.member_signature(symbol, name_text)
                    {
                        Some(signature)
                    } else if let Some(active_param) = self
                        .active_generic_params
                        .iter()
                        .rev()
                        .find(|param| param.param_name.as_ref() == name_text)
                        .cloned()
                    {
                        if active_param.is_const {
                            Some(active_param.const_type.unwrap_or(TypeId::U64))
                        } else {
                            let canonical_sym = self
                                .generic_params
                                .backfill_param_symbol(
                                    active_param.owner_symbol,
                                    active_param.param_index,
                                    symbol,
                                )
                                .raw();
                            Some(self.typed.type_pool.intern(
                                TypeKind::GenericParam,
                                canonical_sym,
                                active_param.param_index,
                                0,
                            ))
                        }
                    } else if let Some(&(_, math_handle)) = self
                        .resolved
                        .mathematical_definitions
                        .iter()
                        .find(|(definition_symbol, _)| *definition_symbol == symbol)
                    {
                        let math_def = self.ast.root_mathematical_definition(math_handle);
                        if self.in_contract || self.in_mathematical_definition {
                            let has_requires = self
                                .ast
                                .items
                                .capability_contracts(math_def.contracts)
                                .iter()
                                .any(|contract| {
                                    matches!(
                                        contract.kind,
                                        syntax_trees::item::CapabilityContractKind::Requires
                                    )
                                });
                            if has_requires {
                                self.record_refusal(
                                    TypeRefusalKind::ContractMismatch,
                                    span,
                                    None,
                                    None,
                                );
                                None
                            } else {
                                Some(TypeId::BOOL)
                            }
                        } else {
                            let math_owner = symbol.raw();
                            let saved_generics =
                                self.push_generic_parameters(math_owner, math_def.type_parameters);
                            let mut param_types = Vec::new();
                            for &param_handle in
                                self.ast.items.mathematical_parameters(math_def.parameters)
                            {
                                let param = self.ast.items.mathematical_parameter(param_handle);
                                if param.relevance == language_core::BindingRelevance::Erased {
                                    continue;
                                }
                                let param_ty = if param.ty.is_valid() {
                                    self.lower_mathematical_field_type(param.ty, span)
                                        .unwrap_or(TypeId::UNIT)
                                } else {
                                    TypeId::UNIT
                                };
                                param_types.push(param_ty);
                            }
                            let result_ty = if math_def.result.is_valid() {
                                self.lower_mathematical_field_type(math_def.result, span)
                                    .unwrap_or(TypeId::UNIT)
                            } else {
                                TypeId::UNIT
                            };
                            self.active_generic_params.truncate(saved_generics);
                            let machine_ty =
                                self.typed.type_pool.intern_machine(&param_types, result_ty);
                            if let Some(application) = application {
                                let owner_params: Vec<_> =
                                    self.generic_params.for_owner(math_owner).cloned().collect();
                                let mut bindings = Vec::new();
                                for (param, static_arg) in
                                    owner_params.iter().zip(application.arguments.iter())
                                {
                                    if let Some(arg_ty) =
                                        self.lower_static_machine_argument(static_arg, span)
                                    {
                                        bindings.push((param.param_index, arg_ty));
                                        if let Some(param_sym) = param.param_symbol {
                                            bindings.push((param_sym.raw(), arg_ty));
                                        }
                                    }
                                }
                                if bindings.is_empty() {
                                    Some(machine_ty)
                                } else {
                                    Some(substitute_type(
                                        &mut self.typed.type_pool,
                                        machine_ty,
                                        &bindings,
                                    ))
                                }
                            } else {
                                Some(machine_ty)
                            }
                        }
                    } else if matches!(
                        self.resolved.intrinsic(symbol.raw()),
                        Some(
                            IntrinsicDeclaration::Proposition
                                | IntrinsicDeclaration::UniverseLevel
                                | IntrinsicDeclaration::Strict
                                | IntrinsicDeclaration::Identity
                                | IntrinsicDeclaration::TypeWitness
                                | IntrinsicDeclaration::ProofEmpty
                                | IntrinsicDeclaration::ProofAbsurd
                                | IntrinsicDeclaration::ProofBoxIntro
                                | IntrinsicDeclaration::ProofUnbox
                                | IntrinsicDeclaration::ProofOpenBox
                                | IntrinsicDeclaration::ProofSquashIntro
                                | IntrinsicDeclaration::ProofOpenSquash
                                | IntrinsicDeclaration::ProofReflexivity
                                | IntrinsicDeclaration::ProofEliminateIdentity
                                | IntrinsicDeclaration::ProofMaximumLevel
                        )
                    ) {
                        Some(TypeId::BOOL)
                    } else if matches!(
                        name_text,
                        "GlobalOrder" | "NoOrdering" | "ReceivePublish" | "Publish" | "Receive"
                    ) {
                        Some(TypeId::U32)
                    } else if is_target_namespace_entry_descriptor(
                        idents.first().map(|id| id.as_str(self.ast)),
                        idents.len(),
                    ) {
                        // Target-namespace entry-slot descriptor already validated by Stage 02
                        // (e.g. `linux_x86_64::ProgramEntry` in `Build::bind(...)`).
                        Some(self.typed.type_pool.intern_data(symbol.raw()))
                    } else if let Some(builtin_ty) =
                        builtin_type_from_name(&mut self.typed.type_pool, name_text)
                    {
                        Some(builtin_ty)
                    } else {
                        self.record_refusal(TypeRefusalKind::UnresolvedSymbol, span, None, None);
                        None
                    }
                } else if let Some((_, state_sig)) = self
                    .active_machine_states
                    .iter()
                    .rev()
                    .find(|(state_name, _)| *state_name == name_text)
                {
                    Some(*state_sig)
                } else if is_target_namespace_entry_descriptor(
                    idents.first().map(|id| id.as_str(self.ast)),
                    idents.len(),
                ) {
                    Some(TypeId::UNIT)
                } else if let Some(builtin_ty) =
                    builtin_type_from_name(&mut self.typed.type_pool, name_text)
                {
                    Some(builtin_ty)
                } else {
                    self.record_refusal(TypeRefusalKind::UnresolvedSymbol, span, None, None);
                    None
                }
            }
            ExpressionNode::Unary(unary) => {
                let raw_operand_type = self.type_expression(unary.operand, None)?;
                let operand_type = self.refine_type_with_active_secrecy(raw_operand_type);
                match unary.operator {
                    UnaryOperator::LogicalNot => {
                        if let Some((carrier, modality)) =
                            self.typed.type_pool.classified_scalar_parts(operand_type)
                        {
                            if self.is_boolean_carrier(carrier) {
                                Some(self.classified_truth_type(modality, expected_type))
                            } else {
                                self.record_refusal(
                                    TypeRefusalKind::InvalidOperator,
                                    span,
                                    Some(TypeId::BOOL),
                                    Some(operand_type),
                                );
                                None
                            }
                        } else if self.is_boolean_carrier(operand_type)
                            || operand_type == TypeId::NEVER
                        {
                            Some(self.truth_type(expected_type))
                        } else {
                            self.record_refusal(
                                TypeRefusalKind::InvalidOperator,
                                span,
                                Some(TypeId::BOOL),
                                Some(operand_type),
                            );
                            None
                        }
                    }
                    UnaryOperator::BitwiseNot => {
                        if let Some((carrier, _)) =
                            self.typed.type_pool.classified_scalar_parts(operand_type)
                        {
                            if self.typed.type_pool.is_integer(carrier)
                                || self.is_generic_parameter_type(carrier)
                                || self.is_generic_width_integer(carrier).is_some()
                            {
                                Some(operand_type)
                            } else {
                                self.record_refusal(
                                    TypeRefusalKind::InvalidOperator,
                                    span,
                                    None,
                                    Some(operand_type),
                                );
                                None
                            }
                        } else if self.typed.type_pool.is_integer(operand_type)
                            || self.is_generic_parameter_type(operand_type)
                            || self.is_generic_width_integer(operand_type).is_some()
                        {
                            Some(operand_type)
                        } else {
                            self.record_refusal(
                                TypeRefusalKind::InvalidOperator,
                                span,
                                None,
                                Some(operand_type),
                            );
                            None
                        }
                    }
                    UnaryOperator::Dereference => {
                        let Some(row) = self.typed.type_pool.row(operand_type) else {
                            self.record_refusal(
                                TypeRefusalKind::InvalidOperator,
                                span,
                                None,
                                Some(operand_type),
                            );
                            return None;
                        };
                        if row.kind == TypeKind::Reference {
                            TypeId::new(row.data_first)
                        } else {
                            self.record_refusal(
                                TypeRefusalKind::InvalidOperator,
                                span,
                                None,
                                Some(operand_type),
                            );
                            None
                        }
                    }
                }
            }
            ExpressionNode::Binary(binary) => self.type_binary_expression(
                handle,
                binary.left,
                binary.operator,
                binary.right,
                span,
                expected_type,
            ),
            ExpressionNode::Borrow(borrow) => {
                let expected_referent = expected_type
                    .and_then(|ty| self.typed.type_pool.row(ty))
                    .filter(|row| row.kind == TypeKind::Reference)
                    .and_then(|row| TypeId::new(row.data_first))
                    .filter(|referent| {
                        // Do not push `Accessor<T>` down into the borrowed place so both
                        // `@place` (`@T`) and `@accessor` (`@Accessor<T>`) are validated at
                        // the borrow boundary against `@Accessor<T>`.
                        !self.typed.type_pool.row(*referent).is_some_and(|row| {
                            row.kind == TypeKind::GenericInstance
                                && row.data_third == 1
                                && self.resolved.intrinsic(row.data_first)
                                    == Some(IntrinsicDeclaration::Accessor)
                        })
                    });
                let referent_type = self.type_expression(borrow.target, expected_referent)?;
                let access_tag = match borrow.access {
                    ReferenceAccess::Shared => REFERENCE_ACCESS_SHARED,
                    ReferenceAccess::Mutable | ReferenceAccess::WriteOnly => {
                        REFERENCE_ACCESS_MUTABLE
                    }
                };
                // A shared loan of a mutable slice lends its payload when
                // the destination requires that same slice. A descriptor
                // destination still borrows the slot and keeps both layers.
                if access_tag == REFERENCE_ACCESS_SHARED
                    && let Some(payload) = expected_referent
                    && self.typed.type_pool.kind(payload) == Some(TypeKind::Slice)
                    && let Some(held) = self.typed.type_pool.row(referent_type)
                    && held.kind == TypeKind::Reference
                    && held.data_second == REFERENCE_ACCESS_MUTABLE
                    && TypeId::new(held.data_first) == Some(payload)
                {
                    Some(self.typed.type_pool.intern_reference(payload, access_tag))
                } else if let ExpressionNode::Indexed(indexed) =
                    self.ast.expressions.expression(borrow.target)
                    && matches!(
                        self.ast.expressions.expression(indexed.index),
                        ExpressionNode::Range(_)
                    )
                    && let Some(row) = self.typed.type_pool.row(referent_type)
                    && row.kind == TypeKind::Reference
                    && let Some(inner_slice) = TypeId::new(row.data_first)
                {
                    Some(
                        self.typed
                            .type_pool
                            .intern_reference(inner_slice, access_tag),
                    )
                } else {
                    Some(
                        self.typed
                            .type_pool
                            .intern_reference(referent_type, access_tag),
                    )
                }
            }
            ExpressionNode::Cast(cast_handle) => {
                let cast = self.ast.expressions.cast(*cast_handle);
                let is_domain_entry_cast =
                    matches!(cast.form, language_core::cast_form::CastForm::Entry(_));
                let operand_destination = match cast.form.entry() {
                    Some(entry)
                        if entry.kind == language_core::cast_form::CastEntryKind::Remove =>
                    {
                        self.resolved
                            .expression_symbol(self.dense_index, handle)
                            .map(Destination::RemovedDomain)
                            .unwrap_or(Destination::Value)
                    }
                    _ => Destination::Value,
                };
                let prev_in_cast_run = self.in_cast_run;
                if matches!(cast.form, language_core::cast_form::CastForm::Entry(entry) if !entry.first)
                {
                    self.in_cast_run = true;
                }
                let value_type = self.type_expression_in_context(
                    cast.value,
                    if is_domain_entry_cast {
                        expected_type
                    } else {
                        None
                    },
                    operand_destination,
                );
                self.in_cast_run = prev_in_cast_run;
                for &argument in self
                    .ast
                    .type_references
                    .type_reference_handles(cast.semantic_domain_arguments)
                {
                    let _ = self.lower_type_reference(argument, span);
                }
                if is_domain_entry_cast && let Some(carrier) = value_type {
                    self.select_imported_domain(
                        handle,
                        self.ast
                            .expressions
                            .identifier_path_members(cast.semantic_domain),
                        carrier,
                    );
                }
                if is_domain_entry_cast
                    && self
                        .resolved
                        .expression_symbol(self.dense_index, handle)
                        .is_none()
                {
                    let domain_idents = self
                        .ast
                        .expressions
                        .identifier_path_members(cast.semantic_domain);
                    if domain_idents.len() == 1 {
                        let dom_name = domain_idents[0].as_str(self.ast);
                        let has_carrier_domain = value_type
                            .is_some_and(|carrier| self.has_domain_on_carrier(dom_name, carrier));
                        if !has_carrier_domain {
                            self.record_diagnostic(
                                TypeRefusalKind::InvalidCast,
                                domain_idents[0].source_span(),
                                value_type,
                                None,
                                format!("undeclared domain `{dom_name}` in cast"),
                            );
                        }
                    }
                }
                let target_type = if is_domain_entry_cast {
                    value_type
                } else if cast.target_type.is_valid() {
                    let lowered = self.lower_type_reference(cast.target_type, span);
                    if let Some(recast_access) = cast.form.recast_access() {
                        let access_tag = match recast_access {
                            ReferenceAccess::Shared => REFERENCE_ACCESS_SHARED,
                            ReferenceAccess::Mutable | ReferenceAccess::WriteOnly => {
                                REFERENCE_ACCESS_MUTABLE
                            }
                        };
                        lowered.map(|ty| {
                            if self.typed.type_pool.kind(ty) == Some(TypeKind::Reference) {
                                ty
                            } else {
                                self.typed.type_pool.intern_reference(ty, access_tag)
                            }
                        })
                    } else {
                        lowered
                    }
                } else {
                    value_type
                };
                if target_type.is_none() {
                    self.record_refusal(TypeRefusalKind::InvalidCast, span, None, None);
                } else if is_domain_entry_cast && !self.in_cast_run {
                    self.check_cast_run(handle);
                } else if cast.form == language_core::cast_form::CastForm::Value
                    && cast.target_type.is_valid()
                    && let Some(domains) = self
                        .known_supplied_domains(cast.value)
                        .filter(|domains| !domains.is_empty())
                        .or_else(|| {
                            self.known_policy_domain(cast.value)
                                .map(|symbol| vec![symbol])
                        })
                {
                    let names: Vec<&str> = domains
                        .iter()
                        .map(|&sym| self.domain_short_name(sym))
                        .collect();
                    let names_joined = names.join(", ");
                    let message = if value_type == target_type {
                        format!(
                            "this cast names a carrier on a domain-qualified value (`{names_joined}`); remove domains with `as -...` first"
                        )
                    } else {
                        format!(
                            "cannot cast domain-qualified value (`{names_joined}`) to a new carrier; remove domains first"
                        )
                    };
                    self.record_diagnostic(
                        TypeRefusalKind::InvalidCast,
                        span,
                        target_type,
                        value_type,
                        message,
                    );
                } else if cast.form == language_core::cast_form::CastForm::Value
                    && cast.target_type.is_valid()
                    && let (Some(source_type), Some(destination_type)) = (value_type, target_type)
                    && source_type != TypeId::NEVER
                    && !self.is_generic_parameter_type(source_type)
                    && !self.is_generic_parameter_type(destination_type)
                {
                    let source_is_bool = self.is_boolean_carrier(source_type);
                    let destination_is_bool = self.is_boolean_carrier(destination_type);
                    if destination_is_bool && !source_is_bool {
                        self.record_diagnostic(
                            TypeRefusalKind::InvalidCast,
                            span,
                            Some(destination_type),
                            Some(source_type),
                            "only Boolean carriers convert with `as bool` or `as bool<WIDTH>`"
                                .to_owned(),
                        );
                    } else if source_type == TypeId::BOOL
                        && !destination_is_bool
                        && !Self::is_intrinsic_truth(self.ast.expressions.expression(cast.value))
                        && self.last_builtin_truth_comparison != Some(cast.value)
                    {
                        self.record_diagnostic(
                            TypeRefusalKind::InvalidCast,
                            span,
                            Some(destination_type),
                            Some(source_type),
                            "unsized `bool` converts only to another Boolean carrier, not to an integer or non-Boolean type"
                                .to_owned(),
                        );
                    }
                }
                if !is_domain_entry_cast
                    && let (Some(src_ty), Some(dst_ty)) = (value_type, target_type)
                {
                    let is_recast = cast.form.recast_access().is_some();
                    if is_recast {
                        let peeled_source = self.typed.type_pool.peel_references(src_ty);
                        let peeled_target = self.typed.type_pool.peel_references(dst_ty);
                        if !self.reject_unsized_boolean_storage(
                            peeled_source,
                            "raw view or representation recast",
                            span,
                        ) {
                            self.reject_unsized_boolean_storage(
                                peeled_target,
                                "raw view or representation recast",
                                span,
                            );
                        }
                    }
                    self.validate_classified_cast(src_ty, dst_ty, is_recast, span);
                }
                target_type
            }
            ExpressionNode::Indexed(indexed) => {
                let collection_type = self.type_expression(indexed.collection, None)?;
                let reference_access = self
                    .typed
                    .type_pool
                    .row(collection_type)
                    .filter(|row| row.kind == TypeKind::Reference)
                    .map_or(REFERENCE_ACCESS_SHARED, |row| row.data_second);
                let carrier = self.typed.type_pool.peel_references(collection_type);
                let element_type = match self.typed.type_pool.row(carrier) {
                    Some(row) if matches!(row.kind, TypeKind::Array | TypeKind::Slice) => {
                        TypeId::new(row.data_first)
                    }
                    Some(row) if row.kind == TypeKind::Str => Some(TypeId::U8),
                    _ => {
                        self.record_refusal(
                            TypeRefusalKind::NotIndexable,
                            span,
                            None,
                            Some(collection_type),
                        );
                        None
                    }
                };
                if matches!(
                    self.ast.expressions.expression(indexed.index),
                    ExpressionNode::Range(_)
                ) {
                    let _ = self.type_expression(indexed.index, None);
                    element_type.map(|elem| {
                        let slice_type = self.typed.type_pool.intern_slice(elem);
                        self.typed
                            .type_pool
                            .intern_reference(slice_type, reference_access)
                    })
                } else {
                    if let Some(raw_index_type) =
                        self.type_expression(indexed.index, Some(TypeId::U64))
                    {
                        let index_type = self.refine_type_with_active_secrecy(raw_index_type);
                        if self.typed.type_pool.is_classified_scalar(index_type) {
                            self.record_diagnostic(
                                TypeRefusalKind::TypeMismatch,
                                self.ast.expressions.source_span(indexed.index),
                                Some(TypeId::U64),
                                Some(index_type),
                                "array or slice index cannot be a classified scalar".to_owned(),
                            );
                        } else if !self.typed.type_pool.is_integer(index_type)
                            && !self.is_generic_parameter_type(index_type)
                            && index_type != TypeId::NEVER
                        {
                            self.record_refusal(
                                TypeRefusalKind::TypeMismatch,
                                self.ast.expressions.source_span(indexed.index),
                                Some(TypeId::U64),
                                Some(index_type),
                            );
                        }
                    }
                    element_type
                }
            }
            ExpressionNode::Member(member_handle) => {
                let member = self.ast.expressions.member(*member_handle);
                let receiver_type = self.type_expression(member.receiver, None)?;
                let mut carrier = self.typed.type_pool.peel_references(receiver_type);
                // Unwrap transparent `LayoutStorage<T, Policy>` wrapper to its underlying carrier `T`.
                if let Some(row) = self.typed.type_pool.row(carrier)
                    && row.kind == TypeKind::GenericInstance
                    && row.data_third >= 1
                    && self.resolved.intrinsic(row.data_first)
                        == Some(IntrinsicDeclaration::LayoutStorage)
                    && let Some(&inner_raw) = self
                        .typed
                        .type_pool
                        .arguments_slice(row.data_second, row.data_third)
                        .first()
                    && let Some(inner_ty) = TypeId::new(inner_raw)
                {
                    carrier = self.typed.type_pool.peel_references(inner_ty);
                }
                let Some(carrier_row) = self.typed.type_pool.row(carrier) else {
                    self.record_refusal(
                        TypeRefusalKind::UnknownField,
                        span,
                        None,
                        Some(receiver_type),
                    );
                    return None;
                };
                if matches!(
                    carrier_row.kind,
                    TypeKind::Array | TypeKind::Slice | TypeKind::Str
                ) && member.case_variant.is_none()
                    && member.position.is_none()
                    && matches!(member.member.as_str(self.ast), "length" | "capacity")
                {
                    return Some(TypeId::U64);
                }
                let owner_symbol = match carrier_row.kind {
                    TypeKind::Data | TypeKind::GenericInstance => carrier_row.data_first,
                    TypeKind::Unit
                    | TypeKind::Bool
                    | TypeKind::Never
                    | TypeKind::Str
                    | TypeKind::Int
                    | TypeKind::Float
                    | TypeKind::UntypedInt
                    | TypeKind::UntypedFloat
                    | TypeKind::GenericParam
                    | TypeKind::Reference
                    | TypeKind::Slice
                    | TypeKind::Array
                    | TypeKind::Tuple
                    | TypeKind::Machine
                    | TypeKind::MathematicalSort
                    | TypeKind::MathematicalInteger
                    | TypeKind::PolicyInteger
                    | TypeKind::ConstInteger
                    | TypeKind::ClassifiedScalar => {
                        self.record_refusal(
                            TypeRefusalKind::UnknownField,
                            span,
                            None,
                            Some(receiver_type),
                        );
                        return None;
                    }
                };
                let selected_variant = if let Some(variant) = &member.case_variant {
                    Some((owner_symbol, variant.as_str(self.ast)))
                } else if let ExpressionNode::SavedSubject(saved) =
                    self.ast.expressions.expression(member.receiver)
                    && saved.pattern_head.is_valid()
                {
                    self.pattern_variant(saved.pattern_head)
                } else {
                    None
                };
                let member_name = member.member.as_str(self.ast);
                let payload = |variant: &DataVariantEntry<'_>| {
                    variant
                        .fields
                        .iter()
                        .find(|field| match member.position {
                            Some(position) => field.field_index == position,
                            None => field.field_name == member_name,
                        })
                        .map(|field| (field.field_index, field.field_type, field.field_type_ref))
                };
                let field_lookup = if let Some((owner, name)) = selected_variant {
                    self.lookup_variant_by_owner_and_name(owner, name)
                        .filter(|_| owner == owner_symbol)
                        .and_then(payload)
                } else if let Some(origin) = &member.qualifier {
                    self.operation_field(owner_symbol, member_name, Some(origin.as_str(self.ast)))
                        .map(|signature| (0, signature, TypeReferenceHandle::invalid()))
                } else {
                    self.data_field(owner_symbol, member_name, member.position)
                        .map(|field| (field.field_index, field.field_type, field.field_type_ref))
                        .or_else(|| {
                            if member.position.is_some() {
                                return None;
                            }
                            let (_, variant) = self
                                .active_match_variants
                                .iter()
                                .rev()
                                .find(|(symbol, _)| *symbol == owner_symbol)?;
                            self.lookup_variant_by_owner_and_name(owner_symbol, variant)
                                .and_then(payload)
                        })
                        .or_else(|| {
                            if self
                                .data_variant_counts
                                .get(owner_symbol)
                                .copied()
                                .unwrap_or(0)
                                == 0
                            {
                                return None;
                            }
                            self.data_variants
                                .iter()
                                .filter(|variant| variant.owner_symbol == owner_symbol)
                                .find_map(payload)
                        })
                        .or_else(|| {
                            if member.position.is_some() {
                                return None;
                            }
                            self.operation_field(owner_symbol, member_name, None)
                                .map(|signature| (0, signature, TypeReferenceHandle::invalid()))
                        })
                };
                let Some((field_index, raw_field_type, field_reference)) = field_lookup else {
                    if let Some(data_name) = self.data_names.get(owner_symbol).copied() {
                        let member_name = member.member.as_str(self.ast);
                        let is_quotient = matches!(
                            SymbolId::new(owner_symbol).and_then(|sym| self.root_declaration(sym)),
                            Some(Item::Data(data)) if data.quotient.is_some()
                        );
                        let message = if is_quotient {
                            format!(
                                "cannot access field `{member_name}` of opaque quotient `{data_name}`; project it through `Quotient::lift` or `Quotient::define`"
                            )
                        } else {
                            format!(
                                "data `{data_name}` has no field `{member_name}` (UnknownField)"
                            )
                        };
                        self.record_diagnostic(
                            TypeRefusalKind::UnknownField,
                            span,
                            None,
                            Some(receiver_type),
                            message,
                        );
                    } else {
                        self.record_refusal(
                            TypeRefusalKind::UnknownField,
                            span,
                            None,
                            Some(receiver_type),
                        );
                    }
                    return None;
                };
                let mut bindings = if carrier_row.kind == TypeKind::GenericInstance {
                    let arguments = self
                        .typed
                        .type_pool
                        .arguments_slice(carrier_row.data_second, carrier_row.data_third);
                    generic_bindings_for_owner(&self.generic_params, owner_symbol, arguments)
                } else {
                    Vec::new()
                };
                self.append_named_opening_bindings(member.receiver, owner_symbol, &mut bindings);
                let field_type = if bindings.is_empty() {
                    raw_field_type
                } else {
                    substitute_type(&mut self.typed.type_pool, raw_field_type, &bindings)
                };
                if let Some(expression_slot) = self.dense_index.expression_slot(handle) {
                    self.write_member_field(expression_slot, field_index);
                }
                self.record_binding(handle, field_type, field_reference);
                if carrier_row.kind == TypeKind::GenericInstance {
                    self.write_field_application(FieldApplicationEntry {
                        receiver_type: carrier,
                        field_symbol: field_index,
                        field_type,
                    });
                }
                Some(field_type)
            }
            ExpressionNode::Call(call) => {
                self.type_call_expression(handle, call, span, expected_type, destination)
            }
            ExpressionNode::StructLiteral(struct_literal_handle) => {
                let struct_literal = self.ast.expressions.struct_literal(*struct_literal_handle);
                let constructor = self.resolved.expression_symbol(self.dense_index, handle);
                let variant = self
                    .resolved_variant(handle)
                    .map(|entry| (entry.owner_symbol, entry.variant_name));
                let variant_name = variant.map(|(_, name)| name);
                let nominal_type = if struct_literal.application_type.is_valid() {
                    self.lower_type_reference(struct_literal.application_type, span)
                } else {
                    constructor.map(|symbol| {
                        self.record_destination(struct_literal, symbol, variant, expected_type)
                    })
                };

                let field_lookup_type =
                    nominal_type.map(|ty| self.unwrap_layout_storage_value_type(ty).unwrap_or(ty));
                let (owner_symbol, mut bindings) = field_lookup_type
                    .and_then(|ty| self.typed.type_pool.row(ty))
                    .map(|row| match row.kind {
                        TypeKind::Data => (Some(row.data_first), Vec::new()),
                        TypeKind::GenericInstance => {
                            let arguments = self
                                .typed
                                .type_pool
                                .arguments_slice(row.data_second, row.data_third);
                            let bindings = generic_bindings_for_owner(
                                &self.generic_params,
                                row.data_first,
                                arguments,
                            );
                            (Some(row.data_first), bindings)
                        }
                        TypeKind::Unit
                        | TypeKind::Bool
                        | TypeKind::Never
                        | TypeKind::Str
                        | TypeKind::Int
                        | TypeKind::Float
                        | TypeKind::UntypedInt
                        | TypeKind::UntypedFloat
                        | TypeKind::GenericParam
                        | TypeKind::Reference
                        | TypeKind::Slice
                        | TypeKind::Array
                        | TypeKind::Tuple
                        | TypeKind::Machine
                        | TypeKind::MathematicalSort
                        | TypeKind::MathematicalInteger
                        | TypeKind::PolicyInteger
                        | TypeKind::ConstInteger
                        | TypeKind::ClassifiedScalar => (None, Vec::new()),
                    })
                    .unwrap_or((None, Vec::new()));

                if let Some(owner) = owner_symbol {
                    self.validate_operation_record_literal(owner, struct_literal, span);
                }
                for field in self.ast.expressions.struct_fields(struct_literal.fields) {
                    let field_name = field.name.as_str(self.ast);
                    let named_field = owner_symbol
                        .and_then(|owner| self.data_field_by_name.get(owner, field_name))
                        .copied();
                    let raw_expected_field_type = owner_symbol.and_then(|owner| {
                        if let Some(origin) = &field.qualifier {
                            return self.operation_field(
                                owner,
                                field_name,
                                Some(origin.as_str(self.ast)),
                            );
                        }
                        if let Some(var_name) = variant_name
                            && let Some(variant) =
                                self.lookup_variant_by_owner_and_name(owner, var_name)
                        {
                            return variant
                                .fields
                                .iter()
                                .find(|pf| pf.field_name == field_name)
                                .map(|pf| pf.field_type);
                        }
                        named_field
                            .map(|field| self.data_fields[field.index].field_type)
                            .or_else(|| self.operation_field(owner, field_name, None))
                    });
                    let expected_field_type = raw_expected_field_type
                        .map(|ty| substitute_type(&mut self.typed.type_pool, ty, &bindings));
                    if let Some(owner) = owner_symbol
                        && expected_field_type.is_none()
                    {
                        if let Some(data_name) = self.data_names.get(owner).copied() {
                            self.record_diagnostic(
                                TypeRefusalKind::UnknownField,
                                field.name.source_span(),
                                nominal_type,
                                None,
                                format!(
                                    "data `{data_name}` has no field `{field_name}` (UnknownField)"
                                ),
                            );
                        } else {
                            self.record_refusal(
                                TypeRefusalKind::UnknownField,
                                field.name.source_span(),
                                nominal_type,
                                None,
                            );
                        }
                    }
                    let variant_field_is_mathematical_evidence = owner_symbol
                        .zip(variant_name)
                        .and_then(|(owner, var_name)| {
                            self.lookup_variant_by_owner_and_name(owner, var_name)
                        })
                        .and_then(|variant| {
                            variant
                                .fields
                                .iter()
                                .find(|payload| payload.field_name == field_name)
                        })
                        .is_some_and(|payload| payload.is_mathematical_evidence);
                    let field_is_mathematical_evidence = named_field
                        .is_some_and(|field| field.requires_evidence)
                        || variant_field_is_mathematical_evidence;
                    if field_is_mathematical_evidence && !self.in_mathematical_definition {
                        let cited_symbol = self
                            .resolved
                            .expression_symbol(self.dense_index, field.value);
                        let is_checked_machine = matches!(
                            self.ast.expressions.expression(field.value),
                            ExpressionNode::Name { .. }
                        ) && cited_symbol.is_some_and(|sym| {
                            self.top_level_machine_by_symbol.contains_key(sym.raw())
                                || self.resolved.conformance_member_owner(sym).is_some()
                        });
                        if !is_checked_machine {
                            let _ = self.type_expression(field.value, None);
                            self.record_diagnostic(
                                TypeRefusalKind::ContractMismatch,
                                self.ast.expressions.source_span(field.value),
                                expected_field_type,
                                None,
                                "mathematical evidence field initializer must cite a checked machine"
                                    .to_owned(),
                            );
                            continue;
                        }
                    }
                    let field_type_ref = owner_symbol.and_then(|owner| {
                        if let Some(variant_name) = variant_name {
                            return self
                                .lookup_variant_by_owner_and_name(owner, variant_name)?
                                .fields
                                .iter()
                                .find(|payload| payload.field_name == field_name)
                                .map(|payload| payload.field_type_ref);
                        }
                        named_field.map(|field| field.first_reference)
                    });
                    let field_destination = Destination::Field {
                        owner: owner_symbol,
                        declared: raw_expected_field_type,
                    };
                    if let (Some(exp_ty), Some(fref)) = (expected_field_type, field_type_ref) {
                        self.check_binding_domains(exp_ty, fref, field.value, field_destination);
                        // A variant payload may acquire its reference qualification
                        // from the sum's type arguments at specialization.
                        if variant_name.is_none()
                            && self.typed.type_pool.kind(exp_ty) == Some(TypeKind::Reference)
                            && self.binding_domain(fref).is_none()
                            && let ExpressionNode::Cast(cast_handle) =
                                self.ast.expressions.expression(field.value)
                            && matches!(
                                self.ast.expressions.cast(*cast_handle).form,
                                language_core::cast_form::CastForm::Entry(entry)
                                    if entry.kind == language_core::cast_form::CastEntryKind::Add
                            )
                            && let Some(added_dom) = self
                                .resolved
                                .expression_symbol(self.dense_index, field.value)
                            && let Some(message) = self.binding_domain_message(
                                None,
                                Some(added_dom),
                                field_destination,
                            )
                        {
                            self.record_diagnostic(
                                TypeRefusalKind::DomainConstraint,
                                self.ast.expressions.source_span(field.value),
                                Some(exp_ty),
                                Some(exp_ty),
                                message,
                            );
                        }
                    }
                    if let Some(exp_ty) = expected_field_type
                        && let Some(exp_row) = self.typed.type_pool.row(exp_ty)
                        && exp_row.kind == TypeKind::GenericParam
                        && owner_symbol.is_some_and(|owner| {
                            self.generic_params
                                .is_owner_param_symbol(owner, exp_row.data_first)
                        })
                    {
                        if let Some(actual_ty) = self.type_expression(field.value, None) {
                            if !field_is_mathematical_evidence
                                && !self.in_contract
                                && !self.in_mathematical_definition
                            {
                                self.reject_unsized_boolean_storage(
                                    actual_ty,
                                    "generic field storage",
                                    self.ast.expressions.source_span(field.value),
                                );
                            }
                            bindings.push((exp_row.data_first, actual_ty));
                        }
                    } else if let Some(exp_ty) = expected_field_type
                        && let Some(exp_row) = self.typed.type_pool.row(exp_ty)
                        && exp_row.kind == TypeKind::GenericInstance
                        && self.resolved.intrinsic(exp_row.data_first)
                            == Some(IntrinsicDeclaration::TypeWitness)
                    {
                        if let Some(actual_ty) = self.type_expression(field.value, None)
                            && let Some(owner) = owner_symbol
                            && let Some(witness_sym) =
                                self.generic_params.for_owner(owner).find_map(|gp| {
                                    (gp.param_name.as_ref() == field_name)
                                        .then_some(gp.param_symbol)
                                        .flatten()
                                })
                        {
                            bindings.push((witness_sym.raw(), actual_ty));
                        }
                    } else if field_is_mathematical_evidence && self.in_mathematical_definition {
                        let _ = self.type_expression(field.value, None);
                    } else {
                        let raw_actual_field_type = self.type_expression_in_context(
                            field.value,
                            expected_field_type,
                            field_destination,
                        );
                        if let (Some(exp_ty), Some(actual_ty)) =
                            (expected_field_type, raw_actual_field_type)
                        {
                            let _ = self.apply_at_destination(
                                field.value,
                                exp_ty,
                                actual_ty,
                                field_destination,
                            );
                            // Reject unsized `bool` supplied as the concrete witness of a `some` package.
                            let mut expected_cursor = exp_ty;
                            let mut actual_cursor = actual_ty;
                            while let (Some(exp_row), Some(act_row)) = (
                                self.typed.type_pool.row(expected_cursor),
                                self.typed.type_pool.row(actual_cursor),
                            ) {
                                if exp_row.kind == TypeKind::Reference
                                    && act_row.kind == TypeKind::Reference
                                    && let (Some(next_exp), Some(next_act)) = (
                                        TypeId::new(exp_row.data_first),
                                        TypeId::new(act_row.data_first),
                                    )
                                {
                                    expected_cursor = next_exp;
                                    actual_cursor = next_act;
                                } else {
                                    break;
                                }
                            }
                            if let Some(exp_row) = self.typed.type_pool.row(expected_cursor)
                                && exp_row.kind == TypeKind::GenericParam
                                && self
                                    .generic_params
                                    .is_witness_or_synthetic(exp_row.data_first)
                            {
                                self.reject_unsized_boolean_storage(
                                    actual_cursor,
                                    "`some` package witness",
                                    self.ast.expressions.source_span(field.value),
                                );
                            }
                        }
                    }
                }
                nominal_type
            }
            ExpressionNode::ArrayLiteral(elements) => {
                let element_handles = self.ast.expressions.expression_handles(*elements);
                let expected_element = expected_type
                    .and_then(|ty| self.typed.type_pool.row(ty))
                    .filter(|row| matches!(row.kind, TypeKind::Array | TypeKind::Slice))
                    .and_then(|row| TypeId::new(row.data_first));
                let mut unified_element = expected_element;
                for &element_handle in element_handles {
                    if let Some(element_type) = self.type_at_destination(
                        element_handle,
                        unified_element,
                        Destination::ArrayElement,
                    ) {
                        unified_element = match unified_element {
                            None => Some(element_type),
                            Some(current) => {
                                self.typed.type_pool.unify_types(current, element_type)
                            }
                        };
                    }
                }
                if !element_handles.is_empty()
                    && !self.in_contract
                    && !self.in_mathematical_definition
                    && let Some(element_type) = unified_element
                {
                    self.reject_unsized_boolean_storage(
                        element_type,
                        "array element storage",
                        span,
                    );
                }
                let final_element = unified_element.unwrap_or(TypeId::UNIT);
                self.typed.type_pool.intern_array(
                    final_element,
                    FixedArrayExtent::Literal(element_handles.len() as u64),
                )
            }
            ExpressionNode::Block(block) => {
                let saved_scope_depth = self.local_bindings.len();
                let statements = self.ast.statements.block_statements(block.statements);
                for &statement_handle in statements {
                    self.type_statement(statement_handle, expected_type.unwrap_or(TypeId::UNIT));
                }
                let result = if block.tail.is_valid() {
                    self.type_at_destination(block.tail, expected_type, destination)
                } else if statements.last().is_some_and(|&last| {
                    matches!(
                        self.ast.statements.statement(last),
                        StatementNode::Transition(_) | StatementNode::Dispatch(_)
                    )
                }) {
                    Some(TypeId::NEVER)
                } else {
                    Some(TypeId::UNIT)
                };
                self.local_bindings.truncate(saved_scope_depth);
                result
            }
            ExpressionNode::Match(match_expression) => {
                let mut subject_types = Vec::new();
                for &capture_handle in self.ast.expressions.match_captures(*match_expression) {
                    let subject = self.ast.expressions.match_subject(capture_handle).subject;
                    let subject_ty = self.type_expression(subject, None);
                    if let Some(ty) = subject_ty {
                        self.reject_classified_match_subject(subject, ty);
                    }
                    subject_types.push(subject_ty.map(|ty| (subject, ty)));
                }
                let mut unified_result = expected_type;
                let mut first_arm_domains: Option<Vec<SymbolId>> = None;
                // A case equation may justify an arm locally without constraining
                // the next arm. Keep the first concrete witness for diagnostics only.
                let mut arm_witness = None;
                // Neither an uninhabited arm nor an anonymous number chooses a
                // carrier for its peers. Keep the first number as a fallback
                // when no arm supplies a concrete result.
                let mut deferred_arms = Vec::new();
                let mut anonymous_result = None;
                let mut seen_secrecy_cases = vec![(false, false); subject_types.len()];
                for arm in self.ast.expressions.match_arms(match_expression.arms) {
                    let saved_scope_depth = self.local_bindings.len();
                    let saved_equations = self.active_type_equations.len();
                    let saved_secrecy = self.active_secrecy_refinements.len();
                    let saved_variants = self.active_match_variants.len();
                    for (slot_index, &pattern) in self
                        .ast
                        .expressions
                        .match_patterns(arm.patterns)
                        .iter()
                        .enumerate()
                    {
                        self.type_match_pattern(
                            pattern,
                            subject_types.get(slot_index).copied().flatten(),
                        );
                        if let Some((subject_handle, _)) =
                            subject_types.get(slot_index).copied().flatten()
                            && let Some(seen) = seen_secrecy_cases.get_mut(slot_index)
                        {
                            self.push_secrecy_refinement_for_match_pattern(
                                subject_handle,
                                pattern,
                                seen,
                            );
                        }
                    }
                    if arm.guard.is_valid() {
                        self.check_bool_condition(arm.guard);
                        self.push_secrecy_refinements_from_condition(arm.guard);
                    }
                    let arm_has_secrecy_refinement =
                        self.active_secrecy_refinements.len() > saved_secrecy;
                    let arm_expected = if self.in_mathematical_definition {
                        None
                    } else {
                        unified_result.map(|ty| self.refine_type_with_active_secrecy(ty))
                    };
                    let destination = Destination::Arm(arm_witness);
                    self.last_builtin_truth_comparison = None;
                    if let Some(arm_type) =
                        self.type_at_destination(arm.value, arm_expected, destination)
                    {
                        if !self.in_mathematical_definition
                            && matches!(
                                self.typed.type_pool.kind(arm_type),
                                Some(
                                    TypeKind::Int
                                        | TypeKind::Bool
                                        | TypeKind::Float
                                        | TypeKind::UntypedInt
                                        | TypeKind::UntypedFloat
                                )
                            )
                            && let Some(arm_domains) = self.known_supplied_domains(arm.value)
                        {
                            if let Some(ref prev_domains) = first_arm_domains {
                                if prev_domains != &arm_domains {
                                    self.record_diagnostic(
                                        TypeRefusalKind::DomainConstraint,
                                        self.ast.expressions.source_span(arm.value),
                                        unified_result,
                                        Some(arm_type),
                                        "match arms must have the exact same domain set".to_owned(),
                                    );
                                }
                            } else {
                                first_arm_domains = Some(arm_domains);
                            }
                        }
                        if self.in_mathematical_definition {
                            unified_result.get_or_insert(arm_type);
                        } else if unified_result.is_none()
                            && matches!(arm_type, TypeId::UNTYPED_INT | TypeId::UNTYPED_FLOAT)
                        {
                            anonymous_result.get_or_insert(arm_type);
                            deferred_arms.push((arm.value, arm_type, false));
                        } else if unified_result.is_none() && self.is_never_type(arm_type) {
                            deferred_arms.push((arm.value, arm_type, false));
                        } else if unified_result.is_none()
                            && arm_type == TypeId::BOOL
                            && self.fresh_truth_arm(arm.value)
                        {
                            anonymous_result.get_or_insert(arm_type);
                            deferred_arms.push((arm.value, arm_type, true));
                        } else {
                            if let Some(common) = unified_result {
                                let witness = self.active_type_equations[saved_equations..]
                                    .iter()
                                    .find_map(|&(parameter, concrete)| {
                                        (parameter == common).then_some(concrete)
                                    });
                                if arm_witness.is_none() {
                                    arm_witness = witness;
                                }
                            }
                            if !(arm_has_secrecy_refinement
                                && unified_result.is_some()
                                && arm_expected == Some(arm_type))
                            {
                                unified_result = match unified_result {
                                    None => Some(arm_type),
                                    Some(current) => {
                                        self.typed.type_pool.unify_types(current, arm_type)
                                    }
                                };
                            }
                        }
                    }
                    self.active_match_variants.truncate(saved_variants);
                    self.active_secrecy_refinements.truncate(saved_secrecy);
                    self.active_type_equations.truncate(saved_equations);
                    self.local_bindings.truncate(saved_scope_depth);
                }
                if let Some(result) = unified_result.or(anonymous_result) {
                    for (expression, actual, is_fresh_truth) in deferred_arms {
                        if is_fresh_truth
                            && actual == TypeId::BOOL
                            && result != actual
                            && self.is_boolean_carrier(result)
                        {
                            for value in Self::arm_result_path(self.ast, expression) {
                                let slot = self.dense_index.expression_slot(value)?;
                                if (slot as usize)
                                    < self.dense_index.table_counts().expression_count
                                {
                                    self.write_expression_type(slot, result);
                                } else {
                                    return None;
                                }
                            }
                        } else {
                            self.apply_at_destination(
                                expression,
                                result,
                                actual,
                                Destination::Arm(None),
                            );
                        }
                    }
                    Some(result)
                } else {
                    deferred_arms.first().map(|&(_, actual, _)| actual)
                }
            }
            ExpressionNode::Range(range) => {
                let start_type = self.type_expression_with_expected(range.start, expected_type);
                let end_type = self.type_expression_with_expected(
                    range.end,
                    expected_type
                        .or(start_type)
                        .filter(|&ty| ty != TypeId::UNTYPED_INT),
                );
                start_type
                    .filter(|&ty| ty != TypeId::UNTYPED_INT)
                    .or(end_type)
                    .or(expected_type)
                    .or(Some(TypeId::U64))
            }
            ExpressionNode::Membership(membership_handle) => {
                let membership = self.ast.expressions.membership(*membership_handle);
                let value_type = self.type_expression(membership.value, None);
                for &argument in self
                    .ast
                    .type_references
                    .type_reference_handles(membership.domain_arguments)
                {
                    let _ = self.lower_type_reference(argument, span);
                }
                let members = self
                    .ast
                    .expressions
                    .identifier_path_members(membership.domain);
                if let Some(actual) = value_type
                    && let Some(domain) = self
                        .select_imported_domain(handle, members, actual)
                        .or_else(|| self.resolve_membership_domain_symbol(members, Some(handle)))
                {
                    self.check_domain_carrier(
                        domain,
                        membership.domain_arguments,
                        actual,
                        self.ast.expressions.source_span(membership.value),
                        Some(membership.value),
                        match members {
                            [member] => Some(member),
                            _ => None,
                        },
                    );
                }
                Some(self.truth_type(expected_type))
            }
            ExpressionNode::ZeroValue(type_ref) | ExpressionNode::TypeExpression(type_ref) => {
                self.lower_type_reference(*type_ref, span)
            }
            ExpressionNode::SavedSubject(saved) => {
                let subject = self.ast.expressions.match_subject(saved.capture).subject;
                self.dense_index
                    .expression_slot(subject)
                    .and_then(|slot| self.read_expression_type(slot))
            }
            ExpressionNode::Atomic(atomic) => {
                let _ = self.type_expression(atomic.value, None);
                self.type_expression(atomic.result, expected_type)
            }
            ExpressionNode::RequirementBinding(binding) => {
                if binding.machine.is_valid() {
                    let machine_type = self.type_expression(binding.machine, None);
                    let machine_symbol = self
                        .resolved
                        .expression_symbol(self.dense_index, binding.machine);
                    let is_local = matches!(
                        self.ast.expressions.expression(binding.machine),
                        ExpressionNode::Name { members, .. }
                            if self
                                .ast
                                .expressions
                                .identifier_path_members(*members)
                                .len()
                                == 1
                                && self
                                    .lookup_local(
                                        machine_symbol,
                                        self.ast
                                            .expressions
                                            .identifier_path_members(*members)[0]
                                            .as_str(self.ast),
                                    )
                                    .is_some()
                    );
                    let is_plain_machine = !is_local
                        && machine_symbol.is_some_and(|sym| {
                            self.top_level_machine_by_symbol.contains_key(sym.raw())
                        });
                    if !is_plain_machine {
                        self.record_diagnostic(
                            TypeRefusalKind::ContractMismatch,
                            span,
                            None,
                            None,
                            "only a plain machine can be bound to a trait requirement".to_owned(),
                        );
                    } else if let Some(sym) = machine_symbol
                        && self
                            .machine_satisfies
                            .iter()
                            .any(|(machine, _, _, _, _)| *machine == sym)
                    {
                        let machine_name = self
                            .registered_machine(sym)
                            .map(|machine| machine.declaration.name.as_str(self.ast))
                            .unwrap_or("machine");
                        self.record_diagnostic(
                            TypeRefusalKind::ContractMismatch,
                            span,
                            None,
                            None,
                            format!(
                                "cannot bind declared conformer `{machine_name}`: it is already bound to its requirement and cannot be rebound"
                            ),
                        );
                    }
                    machine_type
                } else {
                    let owner = self.resolved.expression_symbol(self.dense_index, handle)?;
                    let req_name = binding.requirement.as_str(self.ast);
                    let mut raw_arguments = Vec::new();
                    for &arg_handle in self
                        .ast
                        .type_references
                        .type_reference_handles(binding.trait_arguments)
                    {
                        if let Some(ty) = self.lower_type_reference(arg_handle, span) {
                            raw_arguments.push(ty.raw());
                        }
                    }
                    self.lookup_trait_method_by_symbol(owner.raw(), req_name)
                        .map(|method| (method.id.trait_symbol, method.signature_type))
                        .map(|(trait_sym, sig)| {
                            if raw_arguments.is_empty() {
                                sig
                            } else {
                                let bindings = generic_bindings_for_owner(
                                    &self.generic_params,
                                    trait_sym,
                                    &raw_arguments,
                                );
                                substitute_type(&mut self.typed.type_pool, sig, &bindings)
                            }
                        })
                }
            }
        };

        if let Some(type_id) = inferred_type {
            self.record_expression_type(handle, type_id);
        }
        inferred_type
    }
}
