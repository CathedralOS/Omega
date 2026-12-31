// Core type-reference lowering (`lower_type_reference`, `lower_type_reference_for_application`).
// Const-argument validation lives in `const_arguments.rs`; domain formatting and
// conformance implementation bounds live in `implementation_bounds.rs`.

use super::*;

impl<'input> SideTableTyper<'input> {
    pub(super) fn is_type_witness_type(&self, type_id: TypeId) -> bool {
        self.typed.type_pool.row(type_id).is_some_and(|row| {
            matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance)
                && matches!(
                    self.resolved.intrinsic(row.data_first),
                    Some(
                        IntrinsicDeclaration::TypeWitness
                            | IntrinsicDeclaration::Strict
                            | IntrinsicDeclaration::Proposition
                    )
                )
        })
    }

    pub(super) fn lower_type_reference(
        &mut self,
        handle: TypeReferenceHandle,
        fallback_span: SourceSpan,
    ) -> Option<TypeId> {
        self.lower_type_reference_for_application(handle, fallback_span, false)
    }

    pub(super) fn lower_type_reference_for_application(
        &mut self,
        handle: TypeReferenceHandle,
        fallback_span: SourceSpan,
        alias_argument: bool,
    ) -> Option<TypeId> {
        const MAX_TYPE_LOWERING_DEPTH: u16 = 2048;
        if self.type_lowering_depth >= MAX_TYPE_LOWERING_DEPTH {
            self.record_refusal(TypeRefusalKind::Capacity, fallback_span, None, None);
            return None;
        }
        self.type_lowering_depth += 1;
        let result =
            self.lower_type_reference_for_application_inner(handle, fallback_span, alias_argument);
        self.type_lowering_depth -= 1;
        result
    }

    pub(super) fn is_package_witness_slot(&self, owner: u32, position: usize) -> bool {
        // Type and const parameters are registered in separate passes.
        // Registration order need not be declaration order.
        if self.generic_params.is_witness_at(owner, position as u32) {
            return true;
        }
        // Forward references can precede registration of the data binders.
        SymbolId::new(owner)
            .and_then(|symbol| self.data_definition_by_symbol(symbol))
            .is_some_and(|data| {
                self.ast
                    .items
                    .type_parameters(data.type_parameters)
                    .get(position)
                    .is_some_and(|parameter| matches!(parameter.kind, TypeParameterKind::SomeType))
            })
    }

    pub(super) fn lower_type_reference_for_application_inner(
        &mut self,
        handle: TypeReferenceHandle,
        fallback_span: SourceSpan,
        alias_argument: bool,
    ) -> Option<TypeId> {
        if !handle.is_valid() {
            return Some(TypeId::UNIT);
        }
        // Only read from the side-table cache when no const-parameter substitution is active;
        // otherwise an instantiated alias expansion would observe or overwrite the generic entry.
        if self.active_const_param_values.is_empty()
            && self.active_secrecy_refinements.is_empty()
            && let Some(slot) = self.dense_index.type_reference_slot(handle)
            && let Some(cached) = self.read_type_reference_type(slot)
        {
            return Some(cached);
        }

        let lowered = match self.ast.type_references.type_reference(handle) {
            TypeReferenceNode::Unit => Some(TypeId::UNIT),
            TypeReferenceNode::Named(identifier) => {
                let spelling = identifier.as_str(self.ast);
                let resolved_symbol = self.resolved.type_symbol(self.dense_index, handle);
                let shadowed_by_user = resolved_symbol.is_some_and(|symbol| {
                    self.find_alias(symbol.raw()).is_some()
                        || self.data_names.contains_key(symbol.raw())
                        || self.active_generic_params.iter().any(|param| {
                            if param.is_const {
                                (self.type_argument_depth > 0
                                    || param
                                        .const_type
                                        .is_some_and(|ty| self.is_type_witness_type(ty)))
                                    && param.param_symbol == Some(symbol)
                            } else {
                                param.param_name.as_ref() == spelling
                            }
                        })
                });
                if !shadowed_by_user
                    && let Some(builtin) =
                        builtin_type_from_name(&mut self.typed.type_pool, spelling)
                {
                    Some(builtin)
                } else if let Some(method) = self.resolved_trait_method(handle) {
                    Some(method.signature_type)
                } else if let Some(symbol) = resolved_symbol {
                    if matches!(
                        spelling,
                        "AtomicBool"
                            | "AtomicU8"
                            | "AtomicU16"
                            | "AtomicU32"
                            | "AtomicU64"
                            | "AtomicU128"
                            | "AtomicI8"
                            | "AtomicI16"
                            | "AtomicI32"
                            | "AtomicI64"
                    ) && !self.data_names.contains_key(symbol.raw())
                    {
                        self.record_data_name(symbol.raw(), spelling, None);
                    }
                    if let Some(active_gp) = self
                        .active_generic_params
                        .iter()
                        .rev()
                        .find(|param| param.param_symbol == Some(symbol))
                        .or_else(|| {
                            self.active_generic_params.iter().rev().find(|param| {
                                !param.is_const && param.param_name.as_ref() == spelling
                            })
                        })
                        .cloned()
                    {
                        let canonical_sym = self.generic_params.backfill_param_symbol(
                            active_gp.owner_symbol,
                            active_gp.param_index,
                            symbol,
                        );
                        // Alias expansion, type-argument positions, and mathematical
                        // carrier binders (`I: Type<u>`) must preserve the generic
                        // parameter for substitution; ordinary value parameters keep
                        // their runtime carrier.
                        let is_type_witness_carrier = active_gp
                            .const_type
                            .is_some_and(|ty| self.is_type_witness_type(ty));
                        let gp_type = if active_gp.is_const
                            && !is_type_witness_carrier
                            && self.type_argument_depth == 0
                            && !alias_argument
                        {
                            active_gp.const_type.unwrap_or(TypeId::U64)
                        } else {
                            self.typed.type_pool.intern(
                                TypeKind::GenericParam,
                                canonical_sym.raw(),
                                active_gp.param_index,
                                0,
                            )
                        };
                        self.bind_symbol_type(
                            symbol,
                            if is_type_witness_carrier {
                                gp_type
                            } else {
                                active_gp.const_type.unwrap_or(gp_type)
                            },
                        );
                        // A const parameter reads as its carrier in expressions, but
                        // an implementation selection needs its binder until Stage 05
                        // substitutes the selected index. Other applications retain
                        // their ordinary carrier type for type checking.
                        if active_gp.is_const
                            && self
                                .type_argument_owner
                                .is_some_and(|owner| self.conformance_owners.contains(&owner))
                        {
                            Some(self.typed.type_pool.intern(
                                TypeKind::GenericParam,
                                canonical_sym.raw(),
                                active_gp.param_index,
                                0,
                            ))
                        } else {
                            Some(gp_type)
                        }
                    } else if self.generic_params.is_witness(symbol) {
                        let in_callable_alias =
                            self.active_alias_stack.last().is_some_and(|&alias_sym| {
                                self.find_alias(alias_sym).is_some_and(|target| {
                                    matches!(
                                        self.ast.type_references.type_reference(target),
                                        TypeReferenceNode::Callable { .. }
                                    )
                                })
                            });
                        let message = if in_callable_alias {
                            format!(
                                "unknown type `{spelling}`: a nested declaration does not inherit its owner's existential `some` witness; runtime callable has no complete structural type identity: callable identity contains an unresolved type or lifetime"
                            )
                        } else {
                            format!(
                                "unknown type `{spelling}`: a nested declaration does not inherit its owner's existential `some` witness"
                            )
                        };
                        self.record_diagnostic(
                            TypeRefusalKind::UndeclaredType,
                            identifier.source_span(),
                            None,
                            None,
                            message,
                        );
                        None
                    } else {
                        let is_data_or_alias = self.find_alias(symbol.raw()).is_some()
                            || self.data_names.contains_key(symbol.raw());
                        if is_data_or_alias
                            && self.type_argument_owner.is_some()
                            && self.generic_params.has_public_param(symbol.raw())
                        {
                            self.record_refusal(
                                TypeRefusalKind::ArityMismatch,
                                identifier.source_span(),
                                None,
                                None,
                            );
                            None
                        } else if is_data_or_alias
                            && self.type_argument_owner.is_some()
                            && self
                                .owner_lifetime_counts
                                .get(symbol.raw())
                                .is_some_and(|&count| count > 0)
                        {
                            self.record_refusal(
                                TypeRefusalKind::InvalidLifetimeArgument,
                                identifier.source_span(),
                                None,
                                None,
                            );
                            None
                        } else if self.type_argument_owner.is_some()
                            && let Some(value) = self.const_value_for_symbol(symbol)
                        {
                            Some(self.typed.type_pool.intern_const_u64(value))
                        } else if self.type_argument_depth > 0
                            && self.const_symbols[symbol.zero_based_index()]
                        {
                            // Keep the declaration identity until preparation evaluates the index.
                            Some(self.typed.type_pool.intern_data(symbol.raw()))
                        } else if self.type_argument_depth > 0
                            && self.find_machine_for_symbol(symbol).is_some()
                        {
                            // Keep the machine declaration identity so Stage 05 matches the tagged
                            // specialization operand (`encode_spec_symbol`) whether or not the
                            // machine's signature was already registered.
                            Some(self.typed.type_pool.intern_data(symbol.raw()))
                        } else if self.find_alias(symbol.raw()).is_some() {
                            self.resolve_alias_type(symbol.raw(), identifier.source_span())
                        } else if let Some(existing) = self.symbol_type(symbol) {
                            Some(existing)
                        } else {
                            Some(self.typed.type_pool.intern_data(symbol.raw()))
                        }
                    }
                } else if let Some(active_gp) = self
                    .active_generic_params
                    .iter()
                    .rev()
                    .find(|param| {
                        (!param.is_const || self.type_argument_depth > 0)
                            && param.param_name.as_ref() == spelling
                    })
                    .cloned()
                {
                    let canonical_sym = active_gp
                        .param_symbol
                        .map(SymbolId::raw)
                        .unwrap_or(active_gp.owner_symbol);
                    Some(self.typed.type_pool.intern(
                        TypeKind::GenericParam,
                        canonical_sym,
                        active_gp.param_index,
                        0,
                    ))
                } else {
                    self.record_refusal(
                        TypeRefusalKind::UndeclaredType,
                        identifier.source_span(),
                        None,
                        None,
                    );
                    None
                }
            }
            TypeReferenceNode::Reference {
                referee,
                access,
                lifetime,
            } => {
                if let Some(lt) = lifetime
                    && !self.is_lifetime_in_scope(lt.as_str(self.ast))
                {
                    let lt_name = lt.as_str(self.ast);
                    let lt_display = lt_name.strip_prefix('\'').unwrap_or(lt_name);
                    self.record_diagnostic(
                        TypeRefusalKind::InvalidLifetimeArgument,
                        lt.source_span(),
                        None,
                        None,
                        format!(
                            "this type names the lifetime `'{lt_display}`, which its declaration does not declare"
                        ),
                    );
                }
                let referent_type = self.lower_type_reference(*referee, fallback_span)?;
                let access_tag = match access {
                    ReferenceAccess::Shared => REFERENCE_ACCESS_SHARED,
                    ReferenceAccess::Mutable | ReferenceAccess::WriteOnly => {
                        REFERENCE_ACCESS_MUTABLE
                    }
                };
                Some(
                    self.typed
                        .type_pool
                        .intern_reference(referent_type, access_tag),
                )
            }
            TypeReferenceNode::Slice { element_type } => {
                let lowered_element = self.lower_type_reference(*element_type, fallback_span)?;
                if !self.in_contract
                    && !self.in_mathematical_definition
                    && !self.reject_unsized_boolean_storage(
                        lowered_element,
                        "slice element storage",
                        fallback_span,
                    )
                    && let Some(detail) = self.stored_unsized_bool_detail(lowered_element, 0)
                {
                    self.record_diagnostic(
                        TypeRefusalKind::ContractMismatch,
                        fallback_span,
                        None,
                        Some(lowered_element),
                        format!(
                            "slice element cannot use {detail} (no observable storage width or stride); use an explicit sized Boolean such as `bool8` or `bool1`"
                        ),
                    );
                }
                Some(self.typed.type_pool.intern_slice(lowered_element))
            }
            TypeReferenceNode::FixedArray {
                element_type,
                length,
            } => {
                let lowered_element = self.lower_type_reference(*element_type, fallback_span)?;
                if !self.in_contract
                    && !self.in_mathematical_definition
                    && !self.reject_unsized_boolean_storage(
                        lowered_element,
                        "array element storage",
                        fallback_span,
                    )
                    && let Some(detail) = self.stored_unsized_bool_detail(lowered_element, 0)
                {
                    self.record_diagnostic(
                        TypeRefusalKind::ContractMismatch,
                        fallback_span,
                        None,
                        Some(lowered_element),
                        format!(
                            "array element cannot use {detail} (no observable storage width or stride); use an explicit sized Boolean such as `bool8` or `bool1`"
                        ),
                    );
                }
                let extent = match length {
                    FixedArrayLength::Literal(count) => FixedArrayExtent::Literal(*count as u64),
                    FixedArrayLength::ConstParameter(ident)
                    | FixedArrayLength::ConstCall(ident) => {
                        // Stage 02 binds the extent on the array handle, independently of
                        // the element. A same-named binder need not own this occurrence.
                        let Some(symbol) = self.resolved.type_symbol(self.dense_index, handle)
                        else {
                            self.record_refusal(
                                TypeRefusalKind::InvalidArrayExtent,
                                ident.source_span(),
                                None,
                                None,
                            );
                            return None;
                        };
                        if matches!(length, FixedArrayLength::ConstCall(_))
                            && let Some(ret_ty) = self
                                .symbol_type(symbol)
                                .and_then(|machine| {
                                    let signature = self.typed.type_pool.row(machine)?;
                                    (signature.kind == TypeKind::Machine)
                                        .then(|| TypeId::new(signature.data_third))
                                        .flatten()
                                })
                                .or_else(|| {
                                    let machine = self.find_machine_for_symbol(symbol)?;
                                    let &entry =
                                        self.ast.items.state_handles(machine.states).first()?;
                                    let return_type = self.ast.items.state(entry).return_type;
                                    self.lower_type_reference(return_type, ident.source_span())
                                })
                            && !self.is_unsigned_integer_type(ret_ty)
                        {
                            if let Some(desc) = self.type_description(ret_ty, 0, None) {
                                self.record_diagnostic(
                                    TypeRefusalKind::InvalidArrayExtent,
                                    ident.source_span(),
                                    None,
                                    Some(ret_ty),
                                    format!(
                                        "a fixed-array extent requires an integer, found `{desc}`"
                                    ),
                                );
                            } else {
                                self.record_refusal(
                                    TypeRefusalKind::InvalidArrayExtent,
                                    ident.source_span(),
                                    None,
                                    Some(ret_ty),
                                );
                            }
                            return None;
                        }
                        if let Some(value) = self.const_value_for_symbol(symbol) {
                            FixedArrayExtent::Literal(value)
                        } else {
                            if let Some(entry) = self
                                .generic_params
                                .by_param_symbol(symbol)
                                .filter(|entry| entry.is_const)
                                && let Some(ty) = entry.const_type
                                && !self.is_unsigned_integer_type(ty)
                            {
                                let owner_is_data =
                                    self.data_names.contains_key(entry.owner_symbol);
                                if !owner_is_data || !self.typed.type_pool.is_integer(ty) {
                                    self.record_refusal(
                                        TypeRefusalKind::InvalidArrayExtent,
                                        ident.source_span(),
                                        None,
                                        Some(ty),
                                    );
                                    return None;
                                }
                            }
                            FixedArrayExtent::ConstParameter {
                                symbol_slot: symbol.raw(),
                            }
                        }
                    }
                    FixedArrayLength::Expression(expression_ref) => {
                        if let TypeReferenceNode::ConstExpression(expr) =
                            self.ast.type_references.type_reference(*expression_ref)
                            && self.expression_has_non_unsigned_const_param(*expr, 0)
                        {
                            let non_int_desc = if let ExpressionNode::Call(call) =
                                self.ast.expressions.expression(*expr)
                            {
                                self.local_call_result_type(*expr, call).and_then(|ret_ty| {
                                    self.type_description(ret_ty, 0, None)
                                        .map(|desc| (ret_ty, desc))
                                })
                            } else {
                                None
                            };
                            if let Some((ret_ty, desc)) = non_int_desc {
                                self.record_diagnostic(
                                    TypeRefusalKind::InvalidArrayExtent,
                                    fallback_span,
                                    None,
                                    Some(ret_ty),
                                    format!(
                                        "a fixed-array extent requires an integer, found `{desc}`"
                                    ),
                                );
                            } else {
                                self.record_refusal(
                                    TypeRefusalKind::InvalidArrayExtent,
                                    fallback_span,
                                    None,
                                    None,
                                );
                            }
                            return None;
                        }
                        let folded = if let TypeReferenceNode::ConstExpression(expr) =
                            self.ast.type_references.type_reference(*expression_ref)
                        {
                            match self.fold_const_u64(*expr, 0) {
                                Ok(value) => value,
                                Err(error) => {
                                    let (span, message) = match error {
                                        const_eval::FoldError::Overflow(span) => (
                                            span,
                                            "computed array extent: exact arithmetic may overflow `u64`",
                                        ),
                                        const_eval::FoldError::ZeroDivisor(span) => (
                                            span,
                                            "computed array extent: division or remainder by zero",
                                        ),
                                    };
                                    self.record_diagnostic(
                                        TypeRefusalKind::InvalidArrayExtent,
                                        span,
                                        None,
                                        None,
                                        message.into(),
                                    );
                                    return None;
                                }
                            }
                        } else {
                            None
                        };
                        if let Some(value) = folded {
                            FixedArrayExtent::Literal(value)
                        } else if let TypeReferenceNode::ConstExpression(expr) =
                            self.ast.type_references.type_reference(*expression_ref)
                            && self.expression_references_const_generic_param(*expr, 0)
                            && let Some(expression_slot) = self.dense_index.expression_slot(*expr)
                        {
                            FixedArrayExtent::Expression {
                                module_slot: 0,
                                expression_slot,
                            }
                        } else if let TypeReferenceNode::ConstExpression(expr) =
                            self.ast.type_references.type_reference(*expression_ref)
                        {
                            let expression_type = self.type_expression(*expr, None).or_else(|| {
                                let ExpressionNode::Call(call) =
                                    self.ast.expressions.expression(*expr)
                                else {
                                    return None;
                                };
                                let callee_sym = self
                                    .resolved
                                    .expression_symbol(self.dense_index, *expr)
                                    .or_else(|| {
                                        call.callee
                                            .is_valid()
                                            .then(|| {
                                                self.resolved.expression_symbol(
                                                    self.dense_index,
                                                    call.callee,
                                                )
                                            })
                                            .flatten()
                                    })?;
                                self.symbol_type(callee_sym)
                                    .and_then(|machine| {
                                        let sig = self.typed.type_pool.row(machine)?;
                                        (sig.kind == TypeKind::Machine)
                                            .then(|| TypeId::new(sig.data_third))
                                            .flatten()
                                    })
                                    .or_else(|| {
                                        let return_type =
                                            self.root_declaration(callee_sym).and_then(|item| {
                                                let Item::Machine(machine) = item else {
                                                    return None;
                                                };
                                                let &entry = self
                                                    .ast
                                                    .items
                                                    .state_handles(machine.states)
                                                    .first()?;
                                                Some(self.ast.items.state(entry).return_type)
                                            })?;
                                        self.lower_type_reference(return_type, fallback_span)
                                    })
                            });
                            if let Some(ty) = expression_type
                                && !self.is_unsigned_integer_type(ty)
                                && ty != TypeId::UNTYPED_INT
                            {
                                if let Some(desc) = self.type_description(ty, 0, None) {
                                    self.record_diagnostic(
                                        TypeRefusalKind::InvalidArrayExtent,
                                        fallback_span,
                                        None,
                                        Some(ty),
                                        format!(
                                            "a fixed-array extent requires an integer, found `{desc}`"
                                        ),
                                    );
                                } else {
                                    self.record_refusal(
                                        TypeRefusalKind::InvalidArrayExtent,
                                        fallback_span,
                                        None,
                                        Some(ty),
                                    );
                                }
                                return None;
                            }
                            if matches!(
                                self.ast.expressions.expression(*expr),
                                ExpressionNode::Call(_)
                            ) && let Some(expression_slot) =
                                self.dense_index.expression_slot(*expr)
                            {
                                FixedArrayExtent::Expression {
                                    module_slot: 0,
                                    expression_slot,
                                }
                            } else {
                                FixedArrayExtent::Missing
                            }
                        } else {
                            FixedArrayExtent::Missing
                        }
                    }
                };
                let interned = self.typed.type_pool.intern_array(lowered_element, extent);
                if interned.is_none() {
                    self.record_refusal(
                        TypeRefusalKind::InvalidArrayExtent,
                        fallback_span,
                        None,
                        None,
                    );
                }
                interned
            }
            // A closed index must both type as u64 and evaluate to a positive
            // value. Intern the value so spelling never affects identity.
            TypeReferenceNode::Generic {
                base_name,
                lifetime_arguments,
                arguments,
            } if base_name.as_str(self.ast) == "bool"
                && lifetime_arguments.is_empty()
                && let Some(family) = self.resolved.type_symbol(self.dense_index, handle)
                && self.find_alias(family.raw()).is_none()
                && !self.data_names.contains_key(family.raw())
                && let [arg] = self.ast.type_references.type_reference_handles(*arguments)
                && let TypeReferenceNode::ConstExpression(expr) =
                    self.ast.type_references.type_reference(*arg) =>
            {
                let index = *expr;
                self.type_at_destination(index, Some(TypeId::U64), Destination::Argument)?;
                let evaluated_width = self.eval_const_u64(index, 0);
                if let Some(width) = evaluated_width.filter(|&width| width != 0) {
                    self.typed.type_pool.intern_boolean(width)
                } else if evaluated_width == Some(0) {
                    self.record_diagnostic(
                        TypeRefusalKind::TypeMismatch,
                        base_name.source_span(),
                        Some(TypeId::U64),
                        None,
                        "`bool<0>` has a zero width: a Boolean width must be positive (TypeMismatch)"
                            .to_owned(),
                    );
                    None
                } else {
                    self.record_refusal(
                        TypeRefusalKind::TypeMismatch,
                        base_name.source_span(),
                        Some(TypeId::U64),
                        None,
                    );
                    None
                }
            }
            TypeReferenceNode::Generic {
                base_name,
                lifetime_arguments,
                arguments,
            } if base_name.as_str(self.ast) == "bool"
                && lifetime_arguments.is_empty()
                && let Some(family) = self.resolved.type_symbol(self.dense_index, handle)
                && self.find_alias(family.raw()).is_none()
                && !self.data_names.contains_key(family.raw())
                && let [argument] = self.ast.type_references.type_reference_handles(*arguments)
                && matches!(
                    self.ast.type_references.type_reference(*argument),
                    TypeReferenceNode::Named(_)
                ) =>
            {
                // Preserve the index in both type-reference slots. Reading
                // the value as u64 here would erase the substitution key.
                if let Some(symbol) = self.resolved.type_symbol(self.dense_index, *argument)
                    && let Some(parameter) = self.const_parameter(symbol)
                    && self.positive_widths.get(symbol.raw()) == Some(&parameter.owner_symbol)
                {
                    let binder = self.lower_type_reference_for_application(
                        *argument,
                        base_name.source_span(),
                        true,
                    )?;
                    self.boolean_family = Some(family);
                    Some(
                        self.typed
                            .type_pool
                            .intern_generic_instance(family.raw(), &[binder.raw()]),
                    )
                } else {
                    self.record_diagnostic(
                        TypeRefusalKind::TypeMismatch,
                        base_name.source_span(),
                        None,
                        None,
                        "a symbolic Boolean width needs a const u64 parameter proven positive by its declaring machine (TypeMismatch)".to_owned(),
                    );
                    None
                }
            }
            TypeReferenceNode::Generic {
                base_name,
                lifetime_arguments,
                arguments,
            } => {
                let base_spelling = base_name.as_str(self.ast);
                let owner_symbol = self
                    .resolved
                    .type_symbol(self.dense_index, handle)
                    .map(SymbolId::raw);
                let shadowed_by_user = owner_symbol.is_some_and(|symbol_id| {
                    self.find_alias(symbol_id).is_some() || self.data_names.contains_key(symbol_id)
                });
                if !shadowed_by_user
                    && !matches!(base_spelling, "u" | "i")
                    && builtin_type_from_name(&mut self.typed.type_pool, base_spelling).is_some()
                {
                    self.record_refusal(
                        TypeRefusalKind::ArityMismatch,
                        base_name.source_span(),
                        None,
                        None,
                    );
                    return None;
                }
                let Some(owner_symbol_id) = owner_symbol else {
                    self.record_refusal(
                        TypeRefusalKind::UndeclaredType,
                        base_name.source_span(),
                        None,
                        None,
                    );
                    return None;
                };

                if let Some(name) = match self.resolved.intrinsic(owner_symbol_id) {
                    Some(IntrinsicDeclaration::Atomic) => Some("Atomic"),
                    Some(IntrinsicDeclaration::Unsigned) => Some("u"),
                    Some(IntrinsicDeclaration::Signed) => Some("i"),
                    Some(IntrinsicDeclaration::TypeWitness) => Some("Type"),
                    _ => None,
                } && !self.data_names.contains_key(owner_symbol_id)
                {
                    self.record_data_name(owner_symbol_id, name, None);
                }
                for lt in lifetime_arguments {
                    if !self.is_lifetime_in_scope(lt.as_str(self.ast)) {
                        let lt_name = lt.as_str(self.ast);
                        let lt_display = lt_name.strip_prefix('\'').unwrap_or(lt_name);
                        self.record_diagnostic(
                            TypeRefusalKind::InvalidLifetimeArgument,
                            lt.source_span(),
                            None,
                            None,
                            format!(
                                "this type names the lifetime `'{lt_display}`, which its declaration does not declare"
                            ),
                        );
                    }
                }
                if let Some(&expected_lt_count) = self.owner_lifetime_counts.get(owner_symbol_id)
                    && (self.type_argument_owner.is_some() || !lifetime_arguments.is_empty())
                    && lifetime_arguments.len() as u32 != expected_lt_count
                {
                    self.record_refusal(
                        TypeRefusalKind::InvalidLifetimeArgument,
                        base_name.source_span(),
                        None,
                        None,
                    );
                    return None;
                }
                // An opening has a syntax slot and a binding, but does not
                // consume a public parameter. Keep the authored order for
                // witness checks and use the public order for the telescope.
                let references = &self.ast.type_references;
                let authored_arguments = references.type_reference_handles(*arguments);
                let public_arguments = || {
                    authored_arguments.iter().copied().filter(|&argument| {
                        !matches!(
                            references.type_reference(argument),
                            TypeReferenceNode::SomeOpening(_)
                        )
                    })
                };
                let public_count = public_arguments().count();
                // Use stable indices across recursive typing without copying
                // the names and metadata of every public parameter.
                let mut parameter_indices: Vec<usize> = self
                    .generic_params
                    .owner_indices(owner_symbol_id)
                    .filter(|&index| {
                        let entry = &self.generic_params[index];
                        entry.public_index.is_some() && entry.param_index < 1000
                    })
                    .collect();
                parameter_indices
                    .sort_unstable_by_key(|&index| self.generic_params[index].param_index);
                if matches!(base_spelling, "u" | "i")
                    && let [width] = authored_arguments
                {
                    // Both kinds of value parameter can read as u64. Only the
                    // const declaration can supply a static carrier width.
                    if let Some(symbol) = self.resolved.type_symbol(self.dense_index, *width)
                        && self.generic_params.is_value_param_symbol(symbol)
                    {
                        self.record_diagnostic(
                            TypeRefusalKind::TypeMismatch,
                            base_name.source_span(),
                            None,
                            None,
                            "a runtime value parameter cannot supply an integer width (TypeMismatch)".to_owned(),
                        );
                        return None;
                    }
                    if !self.validate_const_generic_argument(
                        *width,
                        Some(TypeId::U64),
                        false,
                        Some(base_spelling),
                        Some("width"),
                        base_name.source_span(),
                    ) {
                        return None;
                    }
                }
                let mut inferred_trailing_const_arguments: Vec<TypeId> = Vec::new();
                if !parameter_indices.is_empty() {
                    if public_count < parameter_indices.len() {
                        let data_item =
                            SymbolId::new(owner_symbol_id).and_then(|sym| self.root_handle(sym));
                        if let Some(item_handle) = data_item
                            && let Item::Data(data_def) = self.ast.items.item(item_handle)
                        {
                            for &index in &parameter_indices[public_count..] {
                                let trailing = &self.generic_params[index];
                                if !trailing.is_const {
                                    break;
                                }
                                let target_name = trailing.param_name.as_ref();
                                let mut found_val: Option<TypeId> = None;
                                for fact in self.ast.items.proof_facts(data_def.requires_facts) {
                                    let syntax_trees::item::ProofFact::Expression(fact_expr) = fact
                                    else {
                                        continue;
                                    };
                                    let ExpressionNode::Binary(bin) =
                                        self.ast.expressions.expression(*fact_expr)
                                    else {
                                        continue;
                                    };
                                    if bin.operator != BinaryOperator::Equal {
                                        continue;
                                    }
                                    for (left_operand, right_operand) in
                                        [(bin.left, bin.right), (bin.right, bin.left)]
                                    {
                                        let ExpressionNode::Name {
                                            members,
                                            application: None,
                                            ..
                                        } = self.ast.expressions.expression(left_operand)
                                        else {
                                            continue;
                                        };
                                        let idents =
                                            self.ast.expressions.identifier_path_members(*members);
                                        if idents.len() != 1 {
                                            continue;
                                        }
                                        let left_name = idents[0].as_str(self.ast);
                                        let Some(parameter_position) =
                                            parameter_indices.iter().position(|&index| {
                                                self.generic_params[index].param_name.as_ref()
                                                    == left_name
                                            })
                                        else {
                                            continue;
                                        };
                                        let Some(supplied_ref) =
                                            public_arguments().nth(parameter_position)
                                        else {
                                            continue;
                                        };
                                        let ExpressionNode::TypeExpression(pat_ref) =
                                            self.ast.expressions.expression(right_operand)
                                        else {
                                            continue;
                                        };
                                        if let (
                                            TypeReferenceNode::Constrained {
                                                constraints: pat_constraints,
                                                ..
                                            },
                                            TypeReferenceNode::Constrained {
                                                constraints: sup_constraints,
                                                ..
                                            },
                                        ) = (
                                            self.ast.type_references.type_reference(*pat_ref),
                                            self.ast.type_references.type_reference(supplied_ref),
                                        ) {
                                            let pat_list = self
                                                .ast
                                                .type_references
                                                .constraints(*pat_constraints);
                                            let sup_list = self
                                                .ast
                                                .type_references
                                                .constraints(*sup_constraints);
                                            for (pc, sc) in pat_list.iter().zip(sup_list.iter()) {
                                                let pc_args = self
                                                    .ast
                                                    .type_references
                                                    .type_reference_handles(pc.arguments);
                                                let sc_args = self
                                                    .ast
                                                    .type_references
                                                    .type_reference_handles(sc.arguments);
                                                for (&pa, &sa) in pc_args.iter().zip(sc_args.iter())
                                                {
                                                    let matches_target = match self
                                                        .ast
                                                        .type_references
                                                        .type_reference(pa)
                                                    {
                                                        TypeReferenceNode::Named(id) => {
                                                            id.as_str(self.ast) == target_name
                                                        }
                                                        TypeReferenceNode::ConstExpression(
                                                            const_expr,
                                                        ) => {
                                                            matches!(
                                                                self.ast.expressions.expression(*const_expr),
                                                                ExpressionNode::Name { members, .. }
                                                                    if {
                                                                        let ids = self.ast.expressions.identifier_path_members(*members);
                                                                        ids.len() == 1 && ids[0].as_str(self.ast) == target_name
                                                                    }
                                                            )
                                                        }
                                                        TypeReferenceNode::Reference { .. }
                                                        | TypeReferenceNode::Constrained {
                                                            ..
                                                        }
                                                        | TypeReferenceNode::FixedArray {
                                                            ..
                                                        }
                                                        | TypeReferenceNode::Slice { .. }
                                                        | TypeReferenceNode::Generic { .. }
                                                        | TypeReferenceNode::StaticSelection(_)
                                                        | TypeReferenceNode::ConstructorCarrier(
                                                            _,
                                                        )
                                                        | TypeReferenceNode::Callable { .. }
                                                        | TypeReferenceNode::SomeOpening(_)
                                                        | TypeReferenceNode::Unit => false,
                                                    };
                                                    if matches_target
                                                        && let TypeReferenceNode::ConstExpression(
                                                            se,
                                                        ) = self
                                                            .ast
                                                            .type_references
                                                            .type_reference(sa)
                                                        && let Some(const_value) =
                                                            self.eval_const_u64(*se, 0)
                                                    {
                                                        found_val = Some(
                                                            self.typed
                                                                .type_pool
                                                                .intern_const_u64(const_value),
                                                        );
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                                if let Some(inferred_value) = found_val {
                                    inferred_trailing_const_arguments.push(inferred_value);
                                } else {
                                    break;
                                }
                            }
                        }
                    }
                    if public_count + inferred_trailing_const_arguments.len()
                        != parameter_indices.len()
                    {
                        self.record_refusal(
                            TypeRefusalKind::ArityMismatch,
                            base_name.source_span(),
                            None,
                            None,
                        );
                        return None;
                    }
                    for (&index, argument_ref) in parameter_indices.iter().zip(public_arguments()) {
                        let parameter = &self.generic_params[index];
                        if !parameter.is_const {
                            if matches!(
                                self.ast.type_references.type_reference(argument_ref),
                                TypeReferenceNode::ConstExpression(_)
                            ) {
                                self.record_refusal(
                                    TypeRefusalKind::TypeMismatch,
                                    base_name.source_span(),
                                    None,
                                    None,
                                );
                                return None;
                            }
                        } else {
                            let name = parameter.param_name.clone();
                            if !self.validate_const_generic_argument(
                                argument_ref,
                                parameter.const_type,
                                parameter.is_value_param,
                                Some(base_spelling),
                                Some(&name),
                                base_name.source_span(),
                            ) {
                                return None;
                            }
                        }
                    }
                }
                if matches!(base_spelling, "u" | "i") && authored_arguments.len() == 1 {
                    let width_argument = authored_arguments[0];
                    if !self.validate_const_generic_argument(
                        width_argument,
                        Some(TypeId::U64),
                        false,
                        Some(base_spelling),
                        Some("width"),
                        base_name.source_span(),
                    ) {
                        return None;
                    }
                    if let TypeReferenceNode::ConstExpression(expr) =
                        self.ast.type_references.type_reference(width_argument)
                        && matches!(
                            self.ast.expressions.expression(*expr),
                            ExpressionNode::Call(_)
                        )
                    {
                        match self.check_width_call_contract_positivity(*expr) {
                            Some(true) => {}
                            Some(false) => {
                                self.record_diagnostic(
                                    TypeRefusalKind::TypeMismatch,
                                    self.ast.expressions.source_span(*expr),
                                    Some(TypeId::U64),
                                    None,
                                    format!("width of `{base_spelling}` must be a positive u64"),
                                );
                                return None;
                            }
                            None => {
                                self.record_diagnostic(
                                    TypeRefusalKind::ContractMismatch,
                                    self.ast.expressions.source_span(*expr),
                                    Some(TypeId::U64),
                                    None,
                                    format!(
                                        "cannot prove integer width of `{base_spelling}` is positive"
                                    ),
                                );
                                return None;
                            }
                        }
                    }
                }
                let mut lowered_arguments =
                    Vec::with_capacity(public_count + inferred_trailing_const_arguments.len());
                let applies_alias = self.find_alias(owner_symbol_id).is_some();
                self.type_argument_depth += 1;
                let enclosing = self.type_argument_owner.replace(owner_symbol_id);
                for (position, &argument_ref) in authored_arguments.iter().enumerate() {
                    let parameter = parameter_indices
                        .get(lowered_arguments.len())
                        .map(|&index| &self.generic_params[index]);
                    let is_const_parameter = parameter
                        .is_some_and(|parameter| parameter.is_const && !parameter.is_value_param);
                    let expected_const_type = parameter
                        .filter(|entry| entry.is_const)
                        .and_then(|entry| entry.const_type);
                    let argument_type = if let Some(expected_ty) = expected_const_type
                        && let TypeReferenceNode::ConstExpression(expr) =
                            self.ast.type_references.type_reference(argument_ref)
                    {
                        if self.is_array_const_expression(*expr) {
                            expected_ty
                        } else {
                            let is_call = matches!(
                                self.ast.expressions.expression(*expr),
                                ExpressionNode::Call(_)
                            );
                            let inferred = if is_call {
                                None
                            } else {
                                self.type_expression(*expr, Some(expected_ty))
                            };
                            if let Some(actual) = inferred
                                && matches!(
                                    self.ast.expressions.expression(*expr),
                                    ExpressionNode::Binary(_)
                                )
                                && self.typed.type_pool.is_integer(expected_ty)
                                && !self.types_compatible_with_generic_expected(
                                    expected_ty,
                                    actual,
                                    0,
                                )
                            {
                                self.record_refusal(
                                    TypeRefusalKind::TypeMismatch,
                                    self.ast.expressions.source_span(*expr),
                                    Some(expected_ty),
                                    Some(actual),
                                );
                            }
                            let folded = self.check_static_arithmetic(*expr, expected_ty);
                            if !self.is_boolean_carrier(expected_ty)
                                && let Some(value) = folded
                            {
                                self.typed.type_pool.intern_const_u64(value)
                            } else if self.is_boolean_carrier(expected_ty)
                                && let ExpressionNode::Boolean(flag) =
                                    self.ast.expressions.expression(*expr)
                            {
                                self.typed.type_pool.intern_const_bool(*flag)
                            } else if let ExpressionNode::Call(call) =
                                self.ast.expressions.expression(*expr)
                                && let &[decl_arg] =
                                    self.ast.expressions.expression_handles(call.arguments)
                                && let Some(callee_sym) = self
                                    .resolved
                                    .expression_symbol(self.dense_index, *expr)
                                    .or_else(|| {
                                        call.callee
                                            .is_valid()
                                            .then(|| {
                                                self.resolved.expression_symbol(
                                                    self.dense_index,
                                                    call.callee,
                                                )
                                            })
                                            .flatten()
                                    })
                                && self.resolved.intrinsic(callee_sym.raw())
                                    == Some(IntrinsicDeclaration::Reflection)
                                && let Some(decl_sym) =
                                    self.resolved.expression_symbol(self.dense_index, decl_arg)
                            {
                                self.typed.type_pool.intern(
                                    TypeKind::ConstInteger,
                                    expected_ty.raw(),
                                    decl_sym.raw(),
                                    0,
                                )
                            } else if self.is_secrecy_enum_type(expected_ty)
                                && let Some(expr_sym) =
                                    self.resolved.expression_symbol(self.dense_index, *expr)
                                && (self.secrecy_variant_from_symbol(expr_sym).is_some()
                                    || self.secrecy_variant_from_const_symbol(expr_sym).is_some())
                            {
                                self.typed.type_pool.intern_data(expr_sym.raw())
                            } else if let Some(transfer) = self.integer_supplier_exit(*expr)
                                && let syntax_trees::statement::TransitionExit::Crash(cause) =
                                    transfer.exit
                            {
                                self.record_diagnostic(
                                    TypeRefusalKind::ContractMismatch,
                                    self.ast.expressions.source_span(*expr),
                                    None,
                                    None,
                                    format!("the static argument crashes with {cause:?}"),
                                );
                                self.type_argument_depth -= 1;
                                self.type_argument_owner = enclosing;
                                return None;
                            } else {
                                inferred.unwrap_or(expected_ty)
                            }
                        }
                    } else {
                        let Some(ty) = self.lower_type_reference_for_application(
                            argument_ref,
                            base_name.source_span(),
                            applies_alias,
                        ) else {
                            self.type_argument_depth -= 1;
                            self.type_argument_owner = enclosing;
                            return None;
                        };
                        ty
                    };
                    // The value expression has the carrier type, but a forwarded
                    // const argument in a type application names its binder.
                    let argument_type = if is_const_parameter
                        && matches!(
                            self.ast.type_references.type_reference(argument_ref),
                            TypeReferenceNode::Named(_)
                        )
                        && let Some(symbol) =
                            self.resolved.type_symbol(self.dense_index, argument_ref)
                        && let Some(binder) = self.const_parameter(symbol)
                    {
                        self.typed.type_pool.intern(
                            TypeKind::GenericParam,
                            symbol.raw(),
                            binder.param_index,
                            0,
                        )
                    } else {
                        argument_type
                    };
                    // A resolved opening names an existing witness. Keep its
                    // type-reference binding, but it supplies no public argument.
                    if let TypeReferenceNode::SomeOpening(witness_ident) =
                        self.ast.type_references.type_reference(argument_ref)
                    {
                        if !self.is_package_witness_slot(owner_symbol_id, position) {
                            self.record_diagnostic(
                                TypeRefusalKind::TypeMismatch,
                                witness_ident.source_span(),
                                None,
                                Some(argument_type),
                                "a named opening must occupy a declared `some` slot".to_owned(),
                            );
                        }
                    } else {
                        lowered_arguments.push(argument_type.raw());
                    }
                }
                lowered_arguments.extend(
                    inferred_trailing_const_arguments
                        .into_iter()
                        .map(TypeId::raw),
                );
                self.type_argument_depth -= 1;
                self.type_argument_owner = enclosing;
                let span = base_name.source_span();
                if self.resolved.intrinsic(owner_symbol_id)
                    == Some(IntrinsicDeclaration::Classified)
                {
                    if !lifetime_arguments.is_empty() {
                        self.record_refusal(
                            TypeRefusalKind::InvalidLifetimeArgument,
                            span,
                            None,
                            None,
                        );
                        None
                    } else if lowered_arguments.len() != 2 {
                        self.record_refusal(TypeRefusalKind::ArityMismatch, span, None, None);
                        None
                    } else {
                        let carrier = TypeId::new(lowered_arguments[0])?;
                        let modality_ty = TypeId::new(lowered_arguments[1])?;
                        let carrier_ref = public_arguments().next();
                        self.lower_classified_application(carrier, carrier_ref, modality_ty, span)
                    }
                } else {
                    let already_diagnosed_unsized_bool = if matches!(
                        self.resolved.intrinsic(owner_symbol_id),
                        Some(
                            IntrinsicDeclaration::Atomic
                                | IntrinsicDeclaration::LayoutStorage
                                | IntrinsicDeclaration::Accessor
                        )
                    ) && let Some(first_arg) =
                        lowered_arguments.first().copied().and_then(TypeId::new)
                    {
                        self.reject_unsized_boolean_storage(first_arg, "storage container", span)
                    } else {
                        false
                    };
                    let application = if matches!(base_spelling, "u" | "i")
                        && lowered_arguments.len() == 1
                    {
                        // Preserve the width binder until substitution. Reading it as an
                        // ordinary value here would cache its u64 carrier as the width.
                        let width_application = self
                            .typed
                            .type_pool
                            .intern_generic_instance(owner_symbol_id, &lowered_arguments);
                        self.expand_alias_instances_in_type(width_application, span, 0)
                    } else if applies_alias {
                        self.resolve_applied_alias_type(owner_symbol_id, &lowered_arguments, span)?
                    } else if lowered_arguments.is_empty() {
                        self.typed.type_pool.intern_data(owner_symbol_id)
                    } else {
                        self.typed
                            .type_pool
                            .intern_generic_instance(owner_symbol_id, &lowered_arguments)
                    };
                    if !applies_alias {
                        self.validate_data_const_trait_bounds(application, span);
                    }
                    if !already_diagnosed_unsized_bool {
                        if self.pending_data_implementations.is_some() {
                            self.pending_unsized_bool_checks.push((application, span));
                        } else {
                            self.validate_instantiation_for_unsized_bool(application, span);
                        }
                    }
                    Some(application)
                }
            }
            TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => {
                let lowered_base = self.lower_type_reference(*base_type, fallback_span);
                let mut qualification = typed_trees::side_table::DomainQualification::default();
                let mut fully_resolved = true;
                for (ordinal, domain_constraint) in self
                    .ast
                    .type_references
                    .constraints(*constraints)
                    .iter()
                    .enumerate()
                {
                    for &arg in self
                        .ast
                        .type_references
                        .type_reference_handles(domain_constraint.arguments)
                    {
                        let _ = self.lower_type_reference(arg, fallback_span);
                    }
                    let Some(domain_sym) =
                        self.resolved
                            .constraint_domain(self.dense_index, handle, ordinal)
                    else {
                        fully_resolved = false;
                        continue;
                    };
                    let Some(domain_def) = self.domain_definition(domain_sym) else {
                        fully_resolved = false;
                        continue;
                    };
                    if matches!(
                        self.resolved.intrinsic(domain_sym.raw()),
                        Some(
                            IntrinsicDeclaration::Wrapping
                                | IntrinsicDeclaration::Saturating
                                | IntrinsicDeclaration::Trapping
                        )
                    ) {
                        qualification.policy.get_or_insert(domain_sym.raw());
                    } else {
                        qualification.semantic.get_or_insert(domain_sym.raw());
                    }
                    if let Some(base_ty) = lowered_base {
                        let dom_name = domain_def.name.as_str(self.ast);
                        if matches!(dom_name, "Wrapping" | "Saturating" | "Trapping")
                            && !domain_def.type_parameters.is_empty()
                        {
                            let eligible = match self.typed.type_pool.row(base_ty) {
                                Some(row) if row.kind == TypeKind::Int => row.data_second > 0,
                                Some(row) if row.kind == TypeKind::GenericParam => true,
                                Some(row) if row.kind == TypeKind::GenericInstance => {
                                    self.is_generic_width_integer(base_ty).is_some()
                                }
                                _ => false,
                            };
                            if !eligible {
                                self.record_diagnostic(
                                    TypeRefusalKind::TypeMismatch,
                                    domain_constraint.name.source_span(),
                                    None,
                                    Some(base_ty),
                                    format!(
                                        "domain `{dom_name}` requires a fixed-width integer carrier: an ineligible carrier application is rejected"
                                    ),
                                );
                            }
                        } else {
                            self.check_domain_carrier(
                                domain_sym,
                                domain_constraint.arguments,
                                base_ty,
                                domain_constraint.name.source_span(),
                                None,
                                None,
                            );
                        }
                    }
                }
                if fully_resolved && let Some(slot) = self.dense_index.type_reference_slot(handle) {
                    self.write_domain_qualification(slot, qualification);
                }
                lowered_base
            }
            TypeReferenceNode::Callable { signature } => {
                let state_signature = self.ast.items.state_signature(*signature);
                // Anchor anonymous generic signatures at their declaration even
                // when the first use of an alias supplies the fallback span.
                let span = self
                    .callable_binder_span(state_signature)
                    .unwrap_or(fallback_span);
                Some(self.lower_state_signature_type(state_signature, span))
            }
            TypeReferenceNode::ConstExpression(expression) => {
                if self.is_array_const_expression(*expression) {
                    self.record_refusal(
                        TypeRefusalKind::ContractMismatch,
                        fallback_span,
                        None,
                        None,
                    );
                    return None;
                }
                let expected = if self.in_mathematical_definition {
                    None
                } else {
                    Some(TypeId::U64)
                };
                let expression_type = self.type_expression(*expression, expected);
                if let Some(value) = self.check_static_arithmetic(*expression, TypeId::U64) {
                    Some(self.typed.type_pool.intern_const_u64(value))
                } else if let ExpressionNode::Boolean(flag) =
                    self.ast.expressions.expression(*expression)
                {
                    Some(self.typed.type_pool.intern_const_bool(*flag))
                } else if let ExpressionNode::Call(call) =
                    self.ast.expressions.expression(*expression)
                    && let &[decl_arg] = self.ast.expressions.expression_handles(call.arguments)
                    && let Some(callee_sym) = self
                        .resolved
                        .expression_symbol(self.dense_index, *expression)
                        .or_else(|| {
                            call.callee
                                .is_valid()
                                .then(|| {
                                    self.resolved
                                        .expression_symbol(self.dense_index, call.callee)
                                })
                                .flatten()
                        })
                    && self.resolved.intrinsic(callee_sym.raw())
                        == Some(IntrinsicDeclaration::Reflection)
                    && let Some(decl_sym) =
                        self.resolved.expression_symbol(self.dense_index, decl_arg)
                    && let Some(ret_ty) = expression_type
                {
                    Some(self.typed.type_pool.intern(
                        TypeKind::ConstInteger,
                        ret_ty.raw(),
                        decl_sym.raw(),
                        0,
                    ))
                } else if let Some(transfer) = self.integer_supplier_exit(*expression)
                    && let syntax_trees::statement::TransitionExit::Crash(cause) = transfer.exit
                {
                    self.record_diagnostic(
                        TypeRefusalKind::ContractMismatch,
                        self.ast.expressions.source_span(*expression),
                        None,
                        None,
                        format!("the static argument crashes with {cause:?}"),
                    );
                    None
                } else if self.in_mathematical_definition {
                    expression_type.or(Some(TypeId::UNIT))
                } else {
                    Some(TypeId::U64)
                }
            }
            TypeReferenceNode::StaticSelection(argument)
            | TypeReferenceNode::ConstructorCarrier(argument) => {
                if argument.type_reference.is_valid() {
                    self.lower_type_reference(argument.type_reference, fallback_span)
                } else if let Some(symbol) = self.resolved.type_symbol(self.dense_index, handle) {
                    if let Some(application) = &argument.application
                        && (!application.arguments.is_empty() || application.member.is_valid())
                    {
                        for lt in application.lifetime_arguments.iter() {
                            if !self.is_lifetime_in_scope(lt.as_str(self.ast)) {
                                self.record_diagnostic(
                                    TypeRefusalKind::InvalidLifetimeArgument,
                                    lt.source_span(),
                                    None,
                                    None,
                                    format!(
                                        "lifetime argument `'{}` must name a lifetime in its supplying declaration",
                                        lt.as_str(self.ast)
                                    ),
                                );
                            }
                        }
                        self.type_argument_depth += 1;
                        let mut lowered_args = Vec::new();
                        for arg in application.arguments.iter() {
                            let Some(argument_type) =
                                self.lower_static_machine_argument(arg, fallback_span)
                            else {
                                self.type_argument_depth -= 1;
                                self.record_refusal(
                                    TypeRefusalKind::UndeclaredType,
                                    fallback_span,
                                    None,
                                    None,
                                );
                                return None;
                            };
                            lowered_args.push(argument_type.raw());
                        }
                        self.type_argument_depth -= 1;
                        if application.member.is_valid()
                            && let Some(schema) = self.find_trait_schema(symbol.raw())
                        {
                            let Some([name]) = self
                                .ast
                                .expressions
                                .static_member(application.member)
                                .filter(|member| member.application.is_none())
                                .map(|member| member.path.as_ref())
                            else {
                                self.record_refusal(
                                    TypeRefusalKind::NotCallable,
                                    fallback_span,
                                    None,
                                    None,
                                );
                                return None;
                            };
                            if lowered_args.len() != schema.type_param_count as usize {
                                self.record_refusal(
                                    TypeRefusalKind::ArityMismatch,
                                    name.source_span(),
                                    None,
                                    None,
                                );
                                return None;
                            }
                            let Some(signature) = self
                                .lookup_trait_method_by_symbol(symbol.raw(), name.as_str(self.ast))
                                .map(|method| method.signature_type)
                            else {
                                self.record_refusal(
                                    TypeRefusalKind::NotCallable,
                                    name.source_span(),
                                    None,
                                    None,
                                );
                                return None;
                            };
                            let bindings = generic_bindings_for_owner(
                                &self.generic_params,
                                symbol.raw(),
                                &lowered_args,
                            );
                            // Nominal identity still includes indices that do not occur
                            // in the member signature. Reuse these exact substitutions.
                            let arguments = lowered_args
                                .iter()
                                .copied()
                                .map(TypeId::new)
                                .collect::<Option<std::sync::Arc<[_]>>>()?;
                            self.callback_applications.push((handle, arguments));
                            Some(substitute_type(
                                &mut self.typed.type_pool,
                                signature,
                                &bindings,
                            ))
                        } else if application.member.is_valid()
                            && let Some(member) =
                                self.ast.expressions.static_member(application.member)
                            && let Some(owner_name) = self.data_names.get(symbol.raw()).copied()
                        {
                            let mut qualified = owner_name.to_owned();
                            for part in member.path.iter() {
                                qualified.push_str("::");
                                qualified.push_str(part.as_str(self.ast));
                            }
                            let lookup_nested = |name: &str| {
                                self.lookup_data_symbol_by_name_in(name, fallback_span.source_id)
                                    .or_else(|| self.lookup_data_symbol_by_name(name))
                                    .or_else(|| {
                                        self.type_alias_items.iter().copied().find_map(|item| {
                                            if let Item::TypeAlias(alias) =
                                                self.ast.items.item(item)
                                                && alias.name.as_str(self.ast) == name
                                                && alias.name.source_span().source_id
                                                    == fallback_span.source_id
                                            {
                                                self.resolved
                                                    .item_symbol(self.dense_index, item)
                                                    .map(SymbolId::raw)
                                            } else {
                                                None
                                            }
                                        })
                                    })
                                    .or_else(|| {
                                        self.type_alias_items.iter().copied().find_map(|item| {
                                            if let Item::TypeAlias(alias) =
                                                self.ast.items.item(item)
                                                && alias.name.as_str(self.ast) == name
                                            {
                                                self.resolved
                                                    .item_symbol(self.dense_index, item)
                                                    .map(SymbolId::raw)
                                            } else {
                                                None
                                            }
                                        })
                                    })
                            };
                            let mut nested_symbol = lookup_nested(&qualified);
                            if nested_symbol.is_none() && member.path.len() >= 2 {
                                let mut parent_qualified = owner_name.to_owned();
                                for part in &member.path[..member.path.len() - 1] {
                                    parent_qualified.push_str("::");
                                    parent_qualified.push_str(part.as_str(self.ast));
                                }
                                nested_symbol = lookup_nested(&parent_qualified);
                            }
                            if nested_symbol.is_some() {
                                let expected_owner_args = self
                                    .generic_params
                                    .for_owner(symbol.raw())
                                    .filter(|param| {
                                        param.public_index.is_some() && !param.is_value_param
                                    })
                                    .count();
                                if application.arguments.len() != expected_owner_args {
                                    let received = application.arguments.len();
                                    self.record_diagnostic(
                                        TypeRefusalKind::ArityMismatch,
                                        fallback_span,
                                        None,
                                        None,
                                        format!(
                                            "nested data path requires {expected_owner_args} argument on `{owner_name}`, received {received}"
                                        ),
                                    );
                                    return None;
                                }
                            }
                            if let Some(member_app) = &member.application {
                                for lt in member_app.lifetime_arguments.iter() {
                                    if !self.is_lifetime_in_scope(lt.as_str(self.ast)) {
                                        self.record_diagnostic(
                                            TypeRefusalKind::InvalidLifetimeArgument,
                                            lt.source_span(),
                                            None,
                                            None,
                                            format!(
                                                "lifetime argument `{}` must name a lifetime in its supplying declaration",
                                                lt.as_str(self.ast)
                                            ),
                                        );
                                    }
                                }
                                self.type_argument_depth += 1;
                                for arg in member_app.arguments.iter() {
                                    let Some(arg_ty) =
                                        self.lower_static_machine_argument(arg, fallback_span)
                                    else {
                                        self.type_argument_depth -= 1;
                                        self.record_refusal(
                                            TypeRefusalKind::UndeclaredType,
                                            fallback_span,
                                            None,
                                            None,
                                        );
                                        return None;
                                    };
                                    lowered_args.push(arg_ty.raw());
                                }
                                self.type_argument_depth -= 1;
                            }
                            if let Some(nested_sym) = nested_symbol {
                                if self.find_alias(nested_sym).is_some() {
                                    self.resolve_applied_alias_type(
                                        nested_sym,
                                        &lowered_args,
                                        fallback_span,
                                    )
                                } else if lowered_args.is_empty() {
                                    Some(self.typed.type_pool.intern_data(nested_sym))
                                } else {
                                    Some(
                                        self.typed
                                            .type_pool
                                            .intern_generic_instance(nested_sym, &lowered_args),
                                    )
                                }
                            } else {
                                Some(
                                    self.typed
                                        .type_pool
                                        .intern_generic_instance(symbol.raw(), &lowered_args),
                                )
                            }
                        } else if self.resolved.intrinsic(symbol.raw())
                            == Some(IntrinsicDeclaration::Classified)
                        {
                            if !application.lifetime_arguments.is_empty() {
                                self.record_refusal(
                                    TypeRefusalKind::InvalidLifetimeArgument,
                                    fallback_span,
                                    None,
                                    None,
                                );
                                None
                            } else if lowered_args.len() != 2 {
                                self.record_refusal(
                                    TypeRefusalKind::ArityMismatch,
                                    fallback_span,
                                    None,
                                    None,
                                );
                                None
                            } else {
                                let carrier = TypeId::new(lowered_args[0])?;
                                let modality_ty = TypeId::new(lowered_args[1])?;
                                let carrier_ref = application
                                    .arguments
                                    .first()
                                    .map(|arg| arg.type_reference)
                                    .filter(|href| href.is_valid());
                                self.lower_classified_application(
                                    carrier,
                                    carrier_ref,
                                    modality_ty,
                                    fallback_span,
                                )
                            }
                        } else if self.find_alias(symbol.raw()).is_some() {
                            self.resolve_applied_alias_type(
                                symbol.raw(),
                                &lowered_args,
                                fallback_span,
                            )
                        } else {
                            if matches!(
                                self.resolved.intrinsic(symbol.raw()),
                                Some(
                                    IntrinsicDeclaration::Atomic
                                        | IntrinsicDeclaration::LayoutStorage
                                        | IntrinsicDeclaration::Accessor
                                )
                            ) && let Some(first_arg) =
                                lowered_args.first().copied().and_then(TypeId::new)
                            {
                                self.reject_unsized_boolean_storage(
                                    first_arg,
                                    "storage container",
                                    fallback_span,
                                );
                            }
                            Some(
                                self.typed
                                    .type_pool
                                    .intern_generic_instance(symbol.raw(), &lowered_args),
                            )
                        }
                    } else if self.find_alias(symbol.raw()).is_some() {
                        self.resolve_alias_type(symbol.raw(), fallback_span)
                    } else {
                        Some(
                            self.symbol_type(symbol)
                                .unwrap_or_else(|| self.typed.type_pool.intern_data(symbol.raw())),
                        )
                    }
                } else {
                    self.record_refusal(TypeRefusalKind::UndeclaredType, fallback_span, None, None);
                    None
                }
            }
            TypeReferenceNode::SomeOpening(_) => {
                if let Some(symbol) = self.resolved.type_symbol(self.dense_index, handle) {
                    Some(
                        self.symbol_type(symbol)
                            .unwrap_or_else(|| self.typed.type_pool.intern_data(symbol.raw())),
                    )
                } else {
                    self.record_refusal(TypeRefusalKind::UndeclaredType, fallback_span, None, None);
                    None
                }
            }
        };

        if let Some(type_id) = lowered {
            if self.active_const_param_values.is_empty()
                && self.active_secrecy_refinements.is_empty()
                && let Some(slot) = self.dense_index.type_reference_slot(handle)
            {
                self.write_type_reference_type(slot, type_id);
            }
            self.bump_lowered_type_refs();
        }
        lowered
    }
}
