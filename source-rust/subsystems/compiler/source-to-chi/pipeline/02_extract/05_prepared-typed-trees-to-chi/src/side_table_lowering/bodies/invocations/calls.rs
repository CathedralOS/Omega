// Support for `bodies`: lowers call expressions across direct machines,
// boundaries, dynamic callables, callable record fields, and trailing runtime
// value-generic or theorem arguments.

use super::*;

impl<'a, 'ctx> BodyLowerer<'a, 'ctx> {
    fn exact_shift_call(
        &mut self,
        handle: ExpressionHandle,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        use prepared_source::side_table::PreparedCallTarget;
        if self.context.exact_shifts.is_empty() {
            return Ok(None);
        }
        let Some(PreparedCallTarget::Machine { spec_id }) = self.active_spec.and_then(|caller| {
            let slot = self.context.dense_index.expression_slot(handle)?;
            let local = self.context.prepared.local_expression_index(caller, slot)?;
            self.context.prepared.closed_call_target(caller, local)
        }) else {
            return Ok(None);
        };
        let Some(&(_, operation, parameters)) = self
            .context
            .exact_shifts
            .iter()
            .find(|(target, ..)| *target == spec_id)
        else {
            return Ok(None);
        };
        let call = self.context.syntax.expressions.call(handle);
        let arguments = self
            .context
            .syntax
            .expressions
            .expression_handles(call.arguments);
        let &[value, count] = arguments else {
            return Err(crate::reject(
                self.machine_id,
                source,
                "a shift requires a value and a count",
            ));
        };
        if (call.receiver.is_valid() && !call.target_is_static)
            || !call.evidence_arguments.is_empty()
            || call
                .operational_acknowledgement
                .suspend_modality
                .is_guaranteed()
            || call
                .operational_acknowledgement
                .block_modality
                .is_guaranteed()
        {
            return Err(crate::reject(
                self.machine_id,
                source,
                "invalid core shift call",
            ));
        }
        let mut operand = |argument, formal: ValueType| {
            let expression = self.lower_expression_into(
                argument,
                Default::default(),
                formal.scalar().map(ValueType::plain),
                false,
            )?;
            if expression.result != Some(formal) {
                let actual = expression
                    .result
                    .and_then(|value| value.qualification().policy);
                let expected = formal.qualification().policy;
                let describes = |policy: Option<Policy>| {
                    policy.map_or_else(|| "no domain".to_owned(), |policy| format!("`{policy:?}`"))
                };
                return Err(crate::reject(
                    self.machine_id,
                    expression.source,
                    format!(
                        "shift argument must match its carrier and domains exactly. This value carries {} and the parameter it is passed for declares {}",
                        describes(actual),
                        describes(expected)
                    ),
                ));
            }
            Ok(std::sync::Arc::new(expression))
        };
        Ok(Some(Expression::new(
            ExpressionKind::Strict {
                operation,
                policy: None,
                left: operand(value, parameters[0])?,
                right: operand(count, parameters[1])?,
            },
            Some(parameters[0]),
            source,
        )))
    }

    // Conflicts between arguments point at the call. Conflicts with a
    // live loan can instead point at the individual borrow expression.
    fn record_call_loan(
        &mut self,
        call: source_text::SourceSpan,
        borrow: SourceOrigin,
        position: usize,
        lender: &str,
    ) {
        self.names.push_loan(call, position, lender);
        if let Some(operand) = borrow.span()
            && operand != call
        {
            self.names.push_loan(operand, position, lender);
        }
    }

    // A value generic can forward its finite alternatives to a const family.
    // Ordinary formals stay runtime values, even under an identical precondition.
    fn finite_selector(
        &self,
        argument: &syntax_trees::expression::StaticMachineArgument,
    ) -> Option<(usize, Vec<u64>)> {
        use syntax_trees::item::TypeParameterKind;
        let syntax = self.context.syntax;
        let machine = self.context.machine_decl(self.source)?;
        let [parameter] = syntax.items.type_parameters(machine.type_parameters) else {
            return None;
        };
        if !matches!(parameter.kind, TypeParameterKind::Value { .. }) {
            return None;
        }
        let name = parameter.name.as_str(syntax);
        let mut members = argument.selected_members(syntax);
        if members.next()?.as_str(syntax) != name || members.next().is_some() {
            return None;
        }
        let signature = self.signatures.get(self.machine_id)?;
        let slot = self.scope.lookup_name(name)?;
        if slot.checked_add(1)? != signature.parameters.len() {
            return None;
        }
        let formal = signature.formal_values()[slot]?;
        let [requirement] = signature.requires.as_ref() else {
            return None;
        };
        let mut pending = vec![requirement];
        let mut values = Vec::new();
        while let Some(clause) = pending.pop() {
            match clause {
                Proposition::Disjunction(parts) => pending.extend(parts),
                Proposition::Equal(
                    ScalarTerm::Value {
                        id,
                        scalar_type: ScalarType::Integer(carrier),
                    },
                    ScalarTerm::Integer {
                        scalar_type,
                        value: IntegerValue::Unsigned(value),
                    },
                )
                | Proposition::Equal(
                    ScalarTerm::Integer {
                        scalar_type,
                        value: IntegerValue::Unsigned(value),
                    },
                    ScalarTerm::Value {
                        id,
                        scalar_type: ScalarType::Integer(carrier),
                    },
                ) if *id == formal && carrier == scalar_type => {
                    values.push(u64::try_from(*value).ok()?)
                }
                _ => return None,
            }
        }
        values.sort_unstable();
        values.dedup();
        Some((slot, values))
    }

    pub(super) fn lower_call_expression(
        &mut self,
        handle: ExpressionHandle,
        result_type: Option<ValueType>,
        expected: Option<ValueType>,
        suspension_position: bool,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        // Statement calls and transition targets both pass here. Keep the
        // generated callbacks inside the expression so a guarded target
        // runs them only when that target is selected.
        if result_type.is_none() {
            let mut statements = Vec::new();
            if self.try_lower_reflection_field_visit(handle, &mut statements)? {
                return Ok(Expression::new(
                    ExpressionKind::Block {
                        statements: std::sync::Arc::from(statements),
                        value: None,
                    },
                    None,
                    source,
                ));
            }
        }
        self.lower_call_row(
            handle,
            None,
            result_type,
            expected,
            suspension_position,
            source,
        )
    }

    fn lower_call_row(
        &mut self,
        handle: ExpressionHandle,
        closed_row: Option<u64>,
        result_type: Option<ValueType>,
        expected: Option<ValueType>,
        suspension_position: bool,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        if let Some(shift) = self.exact_shift_call(handle, source)? {
            return Ok(shift);
        }
        let call = self.context.syntax.expressions.call(handle);
        if let Some(theorem_expr) = self.try_lower_theorem_param_call(call, source)? {
            return Ok(theorem_expr);
        }
        if let Some(induct_expr) = self.try_lower_quotient_induct_call(call)? {
            return Ok(induct_expr);
        }
        if let Some(quotient_expr) =
            self.try_lower_quotient_lift_call(handle, call, result_type, source)?
        {
            return Ok(quotient_expr);
        }
        if let Some(operation) = self
            .context
            .core_observation(self.machine_id, handle, call)?
        {
            let arguments = self
                .context
                .syntax
                .expressions
                .expression_handles(call.arguments);
            if let symbol_resolved_trees::side_table::CoreObservation::Collection(primitive) =
                operation
            {
                return self.collection_call(handle, primitive, arguments, result_type, source);
            }
            return self.lower_core_observation(operation, arguments, source);
        }
        if let Some(layout_expr) = self.try_lower_data_layout_query(handle, source)? {
            return Ok(layout_expr);
        }
        if let Some(code_layout_expr) =
            self.try_lower_native_code_layout_query(handle, result_type, expected, source)?
        {
            return Ok(code_layout_expr);
        }
        if let Some(feature) = self
            .context
            .cpu_feature_query(self.machine_id, handle, call)?
        {
            return Ok(Expression::new(
                match self.context.target.cpu_support(feature) {
                    Some(value) => ExpressionKind::Boolean(value),
                    None => ExpressionKind::CpuSupports(feature),
                },
                result_type,
                source,
            ));
        }
        if let Some(expression) = self.access_operation(call, expected, source)? {
            return Ok(expression);
        }
        if let Some(atomic_expr) = self.try_lower_atomic_call(handle, call, result_type, source)? {
            return Ok(atomic_expr);
        }
        if let Some(loc_expr) =
            self.try_lower_storage_location_call(handle, call, result_type, source)?
        {
            return Ok(loc_expr);
        }
        if let Some(activation_expr) =
            self.try_lower_activation_claim_call(handle, call, result_type, expected, source)?
        {
            return Ok(activation_expr);
        }
        if let Some(native_borrow_expr) =
            self.try_lower_native_borrow_call(handle, call, result_type, expected, source)?
        {
            return Ok(native_borrow_expr);
        }
        if let Some(build_expr) = super::super::build_ops::try_lower_designated_build_expression(
            self,
            handle,
            call,
            result_type,
            source,
        )? {
            return Ok(build_expr);
        }
        let target_name = call.target.as_str(self.context.syntax).to_owned();
        let call_path = extract_call_path(&self.context, call.receiver, &target_name);
        let call_span = self.context.syntax.expressions.source_span(handle);

        // Runtime machine-value calls (`invoke callee(...)`) always lower through
        // the indirect callable field or expression path below, never static call lookup.
        let runtime_invoke = call.is_runtime_invoke;
        let mut selected_constant = false;
        let mut receiver_consumed_by_callable_field = false;
        let callee = if !runtime_invoke
            && let Some(resolved_target) = self.context.resolve_call_target(
                self.source,
                self.boundary_call_site_scope(),
                handle,
                call.callee,
                result_type,
            ) {
            match resolved_target {
                ResolvedSideTableCall::Machine(machine_id) => {
                    if let Some(detail) = self.context.direct_boundary_call_error(machine_id) {
                        return Err(crate::reject(self.machine_id, source, detail));
                    }
                    if let Some(field_expr) = self.try_lower_reflect_field_query(
                        machine_id,
                        handle,
                        call,
                        result_type,
                        source,
                    )? {
                        return Ok(field_expr);
                    }
                    self.check_unqualified_carrier_requires(machine_id, call, source)?;
                    CallTarget::Machine(machine_id)
                }
                ResolvedSideTableCall::Boundary(boundary_id) => CallTarget::Boundary {
                    boundary: boundary_id,
                    installed_interrupt: None,
                },
            }
        } else if !runtime_invoke
            && let Some(boundary_id) = self.try_lower_generic_boundary_call(handle, call)?
        {
            CallTarget::Boundary {
                boundary: boundary_id,
                installed_interrupt: None,
            }
        } else if !runtime_invoke
            && let Some(machine_id) =
                self.resolve_enclosing_static_callback_param(handle, call.callee)
        {
            CallTarget::Machine(machine_id)
        } else if !runtime_invoke
            && let Some(machine_id) = self.resolve_static_conformance_selection_call(call.callee)
        {
            CallTarget::Machine(machine_id)
        } else if !runtime_invoke
            && let Some(boundary_id) = self.resolve_static_boundary_slot_call(call)
        {
            CallTarget::Boundary {
                boundary: boundary_id,
                installed_interrupt: None,
            }
        } else if call.receiver.is_valid()
            && !target_name.is_empty()
            && (!call.target_is_static
                || (call.callee.is_valid()
                    && matches!(
                        self.context.syntax.expressions.expression(call.callee),
                        ExpressionNode::Member(member_handle)
                            if self
                                .context
                                .syntax
                                .expressions
                                .member(*member_handle)
                                .qualifier
                                .is_some()
                    )))
        {
            // Callable field call (`record.run(args)` or `both.Left::op(args)`).
            let qualified_target_name = if call.callee.is_valid()
                && let ExpressionNode::Member(member_handle) =
                    self.context.syntax.expressions.expression(call.callee)
                && let Some(qualifier) = &self
                    .context
                    .syntax
                    .expressions
                    .member(*member_handle)
                    .qualifier
            {
                Some(format!(
                    "{}::{target_name}",
                    qualifier.as_str(self.context.syntax)
                ))
            } else {
                None
            };
            let raw_recv = self.lower_expression(call.receiver)?;
            let base_recv = match raw_recv.kind {
                ExpressionKind::Borrow { place, .. } => std::sync::Arc::unwrap_or_clone(place),
                _ => raw_recv,
            };
            let Some(ValueType::Record(recv_rec_id, _, _)) = base_recv.result else {
                let mut error = Unserved::Call("unresolved call target in PreparedSideTable")
                    .at_machine(self.machine_id);
                error.source_span = source.span();
                return Err(error);
            };
            let (base_recv, recv_rec_id) = self.project_record(base_recv, recv_rec_id);
            let Some(field_index) =
                self.context
                    .record_metadata_for(recv_rec_id)
                    .and_then(|meta| {
                        qualified_target_name
                            .as_deref()
                            .and_then(|qualified| {
                                meta.field_names
                                    .iter()
                                    .position(|name| name.as_ref() == qualified)
                            })
                            .or_else(|| {
                                meta.field_names
                                    .iter()
                                    .position(|name| name.as_ref() == target_name.as_str())
                            })
                    })
            else {
                let mut error = Unserved::Call("unresolved call target in PreparedSideTable")
                    .at_machine(self.machine_id);
                error.source_span = source.span();
                return Err(error);
            };
            let Some(field_ty) = self
                .context
                .records
                .get(recv_rec_id)
                .and_then(|rec| rec.fields().get(field_index))
                .map(|field| field.value_type)
            else {
                let mut error = Unserved::Call("unresolved call target in PreparedSideTable")
                    .at_machine(self.machine_id);
                error.source_span = source.span();
                return Err(error);
            };
            let field_source = self.origin_for_expression(call.callee);
            let field_ty = self.opened_field(recv_rec_id, &base_recv, field_ty, field_source)?;
            let ValueType::Scalar(ScalarType::Callable(contract), _) = field_ty else {
                let mut error = Unserved::Call("unresolved call target in PreparedSideTable")
                    .at_machine(self.machine_id);
                error.source_span = source.span();
                return Err(error);
            };
            receiver_consumed_by_callable_field = true;
            self.has_selected_call = true;
            CallTarget::Selected {
                callable: std::sync::Arc::new(Expression::new(
                    ExpressionKind::Field {
                        base: std::sync::Arc::new(base_recv),
                        field: field_index,
                    },
                    Some(field_ty),
                    field_source,
                )),
                contract,
            }
        } else if call.callee.is_valid() {
            // Dynamic callable / closure call (`callee(args)` where callee has Callable type).
            let mut callable_expression = self.lower_expression(call.callee).map_err(|mut error| {
                // A resolved boundary member without a closed application is
                // not a local callable. Retain its authored provider slot.
                let resolved = self.context.resolved;
                let member = resolved
                    .expression_symbol(self.context.dense_index, handle)
                    .or_else(|| resolved.expression_symbol(self.context.dense_index, call.callee));
                if let Some(member) = member
                    && let Some(&(signature, _)) = resolved.boundary_members.iter().find(|&&(_, candidate)| candidate == member)
                    && !self.context.syntax.items.state_signature(signature).type_parameters.is_empty()
                {
                    let name = self.context.syntax.expressions.expression(call.callee).display_name(self.context.syntax);
                    error.detail = if self.context.selected_generic_members.contains(&member) {
                        format!("cannot specialize generic boundary application `{name}` with its selected provider")
                    } else {
                        format!("generic boundary application `{name}` has no explicit Build provider selection and no closed implementation")
                    }
                    .into_boxed_str();
                }
                error
            })?;
            if let Some(ValueType::Record(record, _, _)) = callable_expression.result
                && let Some(rows) = self
                    .context
                    .finite_contracts
                    .chunk_by(|a, b| a.0 == b.0)
                    .find(|group| group[0].0 == record)
            {
                let arguments = if !call.machine_arguments.is_empty() {
                    &call.machine_arguments[..]
                } else if let ExpressionNode::Name {
                    application: Some(application),
                    ..
                } = self.context.syntax.expressions.expression(call.callee)
                {
                    &application.arguments[..]
                } else {
                    &[]
                };
                let selected = closed_row.or_else(|| match arguments {
                    [argument] => argument
                        .const_literal
                        .as_ref()
                        .and_then(|literal| literal.value_u64())
                        .or_else(|| {
                            let symbol = self
                                .context
                                .resolved
                                .static_argument_symbol(self.context.dense_index, argument)
                                .or_else(|| {
                                    argument
                                        .type_reference
                                        .is_valid()
                                        .then(|| {
                                            self.context.resolved.type_symbol(
                                                self.context.dense_index,
                                                argument.type_reference,
                                            )
                                        })
                                        .flatten()
                                })?;
                            let ctx: &super::super::context::SideTableContext<'_> = &self.context;
                            ctx.extent_for_symbol(self.machine_id, symbol, self.spec_type_args)
                        }),
                    _ => None,
                });
                if selected.is_none()
                    && let [argument] = arguments
                    && let Some((slot, mut values)) = self.finite_selector(argument)
                    && let Some(last) = values.pop()
                {
                    let mut arms = Vec::with_capacity(values.len());
                    let result = self.scope.slot_type(slot);
                    for value in values {
                        let condition = Expression::new(
                            ExpressionKind::Strict {
                                operation: Strict::Equal,
                                policy: None,
                                left: std::sync::Arc::new(Expression::new(
                                    ExpressionKind::Slot(slot),
                                    result,
                                    source,
                                )),
                                right: std::sync::Arc::new(Expression::new(
                                    ExpressionKind::Integer(IntegerValue::Unsigned(value.into())),
                                    result,
                                    source,
                                )),
                            },
                            Some(ValueType::plain(ScalarType::BooleanBits(
                                semantic_vocabulary::BooleanWidth::BYTE,
                            ))),
                            source,
                        );
                        let row = self.lower_call_row(
                            handle,
                            Some(value),
                            result_type,
                            expected,
                            suspension_position,
                            source,
                        )?;
                        arms.push((Selector::Guard(condition), row));
                    }
                    // Membership in the declared disjunction leaves exactly one remaining row.
                    let remaining = self.lower_call_row(
                        handle,
                        Some(last),
                        result_type,
                        expected,
                        suspension_position,
                        source,
                    )?;
                    return Ok(Expression::new(
                        ExpressionKind::Match {
                            subjects: std::sync::Arc::from([]),
                            arms: std::sync::Arc::from(arms),
                            default: Some(std::sync::Arc::new(remaining)),
                        },
                        result_type,
                        source,
                    ));
                }
                if selected.is_none()
                    && let [argument] = arguments
                    && argument.const_literal.is_none()
                    && let Some(signature) = self.context.family_signature(record)
                    && let [parameter] = self.context.syntax.items.type_parameters(
                        self.context
                            .syntax
                            .items
                            .state_signature(signature)
                            .type_parameters,
                    )
                {
                    let name = parameter.name.as_str(self.context.syntax);
                    return Err(crate::reject(
                        self.machine_id,
                        source,
                        format!(
                            "cannot pass a runtime value to `const` finite-family parameter `{name}`"
                        ),
                    ));
                }
                let Some((field, &(_, _, contract))) = rows
                    .iter()
                    .enumerate()
                    .find(|&(_, &(_, value, _))| Some(value) == selected)
                else {
                    return Err(
                        Unserved::Call("constant family row outside declared domain")
                            .at_machine(self.machine_id),
                    );
                };
                callable_expression = Expression::new(
                    ExpressionKind::Field {
                        base: std::sync::Arc::new(callable_expression),
                        field,
                    },
                    Some(ValueType::plain(ScalarType::Callable(contract))),
                    source,
                );
                selected_constant = true;
            }
            let Some(ValueType::Scalar(ScalarType::Callable(contract), _)) =
                callable_expression.result
            else {
                let mut error = Unserved::Call("unresolved call target in PreparedSideTable")
                    .at_machine(self.machine_id);
                error.source_span = source.span();
                return Err(error);
            };
            self.has_selected_call = true;
            CallTarget::Selected {
                callable: std::sync::Arc::new(callable_expression),
                contract,
            }
        } else {
            let called_symbol = self
                .context
                .effective_expression_symbol(self.active_spec, handle)
                .or_else(|| {
                    call.callee
                        .is_valid()
                        .then(|| {
                            self.context
                                .effective_expression_symbol(self.active_spec, call.callee)
                        })
                        .flatten()
                });
            if !self.erased_context
                && let Some(sym) = called_symbol
            {
                if let Some(&(_, def_handle)) = self
                    .context
                    .resolved
                    .mathematical_definitions
                    .iter()
                    .find(|(candidate, _)| *candidate == sym)
                {
                    let def = self.context.syntax.root_mathematical_definition(def_handle);
                    let name = def.name.as_str(self.context.syntax);
                    let message = match def.body {
                        syntax_trees::item::MathematicalDefinitionBody::Assumption => {
                            format!(
                                "mathematical assumption `{name}` has no executable realization"
                            )
                        }
                        syntax_trees::item::MathematicalDefinitionBody::Definition(_)
                        | syntax_trees::item::MathematicalDefinitionBody::DependentArrow {
                            ..
                        } => {
                            format!(
                                "transparent machine equation `{name}` has no executable realization"
                            )
                        }
                    };
                    return Err(crate::reject(self.machine_id, source, message));
                }
                if let Some(item_handle) = self.context.item_for_symbol(sym.raw())
                    && let syntax_trees::item::Item::Machine(machine_decl) =
                        self.context.syntax.items.item(item_handle)
                    && !self.context.allow_external_chi_boundaries
                    && crate::side_table_lowering::declarations::is_standalone_mathematical_assumption(
                        &self.context,
                        sym.raw(),
                        machine_decl,
                    )
                {
                    return Err(crate::reject(
                        self.machine_id,
                        source,
                        format!(
                            "mathematical assumption `{}` has no executable realization",
                            machine_decl.name.as_str(self.context.syntax)
                        ),
                    ));
                }
            }
            let mut error = Unserved::Call("unresolved call target in PreparedSideTable")
                .at_machine(self.machine_id);
            error.source_span = source.span();
            return Err(error);
        };

        self.collected_calls.push(SideTableCallSite {
            machine: self.machine_id,
            path: std::sync::Arc::from(call_path),
            span: call_span,
        });

        let callee_sig_info: Option<(
            std::sync::Arc<[ValueType]>,
            Vec<(usize, language_core::ReferenceAccess)>,
        )> = match &callee {
            CallTarget::Machine(target_id) => self.signatures.get(*target_id).map(|sig| {
                (
                    sig.parameters.clone(),
                    sig.borrowed
                        .iter()
                        .map(|item| (item.position, item.access))
                        .collect(),
                )
            }),
            CallTarget::Boundary { boundary, .. } => {
                self.context.boundaries.row(*boundary).map(|row| {
                    (
                        row.signature.parameters.clone(),
                        row.signature
                            .borrowed
                            .iter()
                            .map(|item| (item.position, item.access))
                            .collect(),
                    )
                })
            }
            CallTarget::Selected { contract, .. } => self
                .context
                .callables
                .contracts
                .get(*contract)
                .map(|contract_entry| {
                    (
                        contract_entry.signature.parameters.clone(),
                        contract_entry
                            .signature
                            .borrowed
                            .iter()
                            .map(|item| (item.position, item.access))
                            .collect(),
                    )
                }),
        };

        let mut arguments = Vec::new();
        let mut call_arg_texts = Vec::new();
        if call.receiver.is_valid()
            && !call.target_is_static
            && !receiver_consumed_by_callable_field
        {
            let syntax = self.context.syntax;
            let recv_text = syntax
                .expressions
                .expression(call.receiver)
                .display_name(syntax);
            let receiver_expression = self.lower_expression(call.receiver)?;
            let adapted = self.adapt_call_argument(
                call.receiver,
                receiver_expression,
                0,
                callee_sig_info.as_ref(),
            )?;
            if matches!(adapted.kind, ExpressionKind::Borrow { .. }) {
                self.record_call_loan(call_span, adapted.source, 0, &recv_text);
            }
            call_arg_texts.push(recv_text);
            arguments.push(adapted);
        }
        let argument_handles: Vec<ExpressionHandle> = self
            .context
            .syntax
            .expressions
            .expression_handles(call.arguments)
            .to_vec();
        for argument_handle in argument_handles {
            let arg_pos = arguments.len();
            let argument_text = call_arg_texts.len();
            call_arg_texts.push(
                self.context
                    .syntax
                    .expressions
                    .expression(argument_handle)
                    .display_name(self.context.syntax),
            );
            if let CallTarget::Machine(target_id) = callee
                && let Some(slot) = self.evidence.argument(
                    &self.context,
                    self.scope,
                    self.machine_id,
                    target_id,
                    call,
                    arg_pos,
                    argument_handle,
                )?
            {
                arguments.push(Expression::new(
                    ExpressionKind::Slot(slot),
                    Some(ValueType::plain(ScalarType::BooleanBits(
                        semantic_vocabulary::BooleanWidth::BYTE,
                    ))),
                    self.origin_for_expression(argument_handle),
                ));
                continue;
            }
            let expected = callee_sig_info
                .as_ref()
                .and_then(|(parameters, _)| parameters.get(arg_pos))
                .copied();
            let argument_is_erased = match callee {
                CallTarget::Machine(target_id) => self
                    .signatures
                    .get(target_id)
                    .is_some_and(|sig| sig.is_erased(arg_pos)),
                _ => false,
            };
            if argument_is_erased
                && let CallTarget::Machine(target_id) = callee
                && let Some(plan) = self.context.machine_plan(target_id)
                && let crate::side_table_lowering::context::MachineSource::MathematicalEquation {
                    index,
                } = plan.source
                && self
                    .context
                    .erased_equation_identity_endpoints(index, arg_pos)
                    .is_some()
            {
                arguments.push(Expression::new(
                    ExpressionKind::Boolean(true),
                    Some(ValueType::plain(ScalarType::BooleanBits(
                        semantic_vocabulary::BooleanWidth::BYTE,
                    ))),
                    self.origin_for_expression(argument_handle),
                ));
                continue;
            }
            let saved_erased_context = self.erased_context;
            if argument_is_erased {
                self.erased_context = true;
            }
            let lowered_argument =
                self.lower_expression_into(argument_handle, Default::default(), expected, false);
            self.erased_context = saved_erased_context;
            let argument_expression = lowered_argument?;
            if selected_constant && argument_expression.result != expected {
                if let (Some(required), Some(actual)) = (expected, argument_expression.result)
                    && let Some(detail) = self.context.const_argument_mismatch(required, actual)
                {
                    return Err(crate::reject(
                        self.machine_id,
                        argument_expression.source,
                        detail,
                    ));
                }
                return Err(
                    Unserved::Call("argument type disagrees with specialized family row")
                        .at_machine(self.machine_id),
                );
            }
            let mut pushed_qualified_generic = false;
            if let Some(actual) = argument_expression.result
                && !actual.qualification().domains.is_empty()
                && let CallTarget::Machine(target) = callee
                && let Some(plan) = self.context.machine_plan(target)
                && let Some(declaration) = self.context.machine_decl(plan.source)
                && !declaration.type_parameters.is_empty()
                && let Some(&state) = self
                    .context
                    .syntax
                    .items
                    .state_handles(declaration.states)
                    .get(plan.state_index)
                && let Some(&formal) = self
                    .context
                    .syntax
                    .items
                    .state_parameters(self.context.syntax.items.state(state).parameters)
                    .get(arg_pos)
                && let reference = self
                    .context
                    .syntax
                    .items
                    .state_parameter(formal)
                    .type_reference
                && reference.is_valid()
                && let syntax_trees::types::TypeReferenceNode::Named(name) = self
                    .context
                    .syntax
                    .type_references
                    .type_reference(reference)
                && self
                    .context
                    .syntax
                    .items
                    .type_parameters(declaration.type_parameters)
                    .iter()
                    .any(|parameter| {
                        matches!(parameter.kind, syntax_trees::item::TypeParameterKind::Type)
                            && parameter.name.as_str(self.context.syntax)
                                == name.as_str(self.context.syntax)
                    })
            {
                self.context
                    .push_qualified_argument(target, arg_pos, actual);
                pushed_qualified_generic = true;
            }
            let unwrap_reference_record = |record: semantic_vocabulary::StructuralTypeId| match self
                .context
                .records
                .get(record)
                .map(|record| &record.shape)
            {
                Some(StorageShape::Reference { referent, .. }) => *referent,
                _ => record,
            };
            let base_record = |record: semantic_vocabulary::StructuralTypeId| {
                self.context
                    .qualified_record_bases
                    .iter()
                    .find_map(|&(base, qualified)| (qualified == record).then_some(base))
                    .unwrap_or(record)
            };
            let effective_actual_record = match argument_expression.result {
                Some(ValueType::Record(actual_record, actual_qual, _)) => {
                    Some((unwrap_reference_record(actual_record), actual_qual))
                }
                _ => None,
            };
            if !pushed_qualified_generic
                && let Some(ValueType::Record(expected_record, expected_qual, _)) = expected
                && let Some((actual_record, actual_qual)) = effective_actual_record
                && base_record(unwrap_reference_record(expected_record))
                    == base_record(actual_record)
                && expected_qual.domains != actual_qual.domains
            {
                let carrier = self
                    .context
                    .records
                    .get(expected_record)
                    .map(|record| {
                        record
                            .identity
                            .split('@')
                            .next()
                            .unwrap_or("value")
                            .to_owned()
                    })
                    .unwrap_or_else(|| "value".to_owned());
                let body_owner = &self.names.machine;
                let detail = match (
                    actual_qual.domains.is_empty(),
                    expected_qual.domains.is_empty(),
                ) {
                    (true, false) => format!(
                        "this value's type carries no domain and the parameter it is passed for declares {} while reading the body of `{body_owner}`",
                        self.context
                            .format_domain_set(expected_qual.domains, &carrier),
                    ),
                    (false, true) => format!(
                        "this value's type carries {} and the parameter it is passed for declares no domain while reading the body of `{body_owner}`",
                        self.context
                            .format_domain_set(actual_qual.domains, &carrier),
                    ),
                    _ => format!(
                        "this value's type carries {} and the parameter it is passed for declares {} while reading the body of `{body_owner}`",
                        self.context
                            .format_domain_set(actual_qual.domains, &carrier),
                        self.context
                            .format_domain_set(expected_qual.domains, &carrier),
                    ),
                };
                return Err(crate::reject(
                    self.machine_id,
                    argument_expression.source,
                    detail,
                ));
            }
            let adapted = self.adapt_call_argument(
                argument_handle,
                argument_expression,
                arg_pos,
                callee_sig_info.as_ref(),
            )?;
            if matches!(adapted.kind, ExpressionKind::Borrow { .. }) {
                let lender = &call_arg_texts[argument_text];
                self.record_call_loan(call_span, adapted.source, arg_pos, lender);
            }
            arguments.push(adapted);
        }
        // Runtime value-generic arguments are appended below before recording call names.
        if let Some((parameters, _)) = &callee_sig_info {
            for (argument, parameter) in arguments.iter().zip(parameters.iter()) {
                if let (
                    Some(ValueType::Record(actual, actual_qual, _)),
                    ValueType::Record(expected, expected_qual, _),
                ) = (argument.result, *parameter)
                {
                    if actual != expected && self.context.conflicting_applications(actual, expected)
                    {
                        let detail = if let Some(mismatch) = self.context.const_argument_mismatch(
                            *parameter,
                            argument.result.expect("matched record"),
                        ) {
                            format!(
                                "{mismatch} while reading the body of `{}`",
                                self.names.machine
                            )
                        } else {
                            "call argument differs from the parameter's generic application"
                                .to_owned()
                        };
                        return Err(crate::reject(self.machine_id, argument.source, detail));
                    }
                    if actual == expected
                        && !expected_qual.domains.is_empty()
                        && actual_qual.domains != expected_qual.domains
                    {
                        let body_owner = &self.names.machine;
                        let detail = if actual_qual.domains.is_empty() {
                            format!(
                                "this value's type carries no domain and the parameter it is passed for declares {} while reading the body of `{body_owner}`",
                                self.context
                                    .format_domain_set(expected_qual.domains, "value"),
                            )
                        } else {
                            format!(
                                "this value's type carries {} and the parameter it is passed for declares {} while reading the body of `{body_owner}`",
                                self.context.format_domain_set(actual_qual.domains, "value"),
                                self.context
                                    .format_domain_set(expected_qual.domains, "value"),
                            )
                        };
                        return Err(crate::reject(self.machine_id, argument.source, detail));
                    }
                }
            }
        }
        if let CallTarget::Machine(target_id) = callee
            && let Some(target_plan) = self.context.machine_plan(target_id)
            && let Some(target_decl) = self.context.machine_decl(target_plan.source)
            && let Some(&state_handle) = self
                .context
                .syntax
                .items
                .state_handles(target_decl.states)
                .get(target_plan.state_index)
        {
            let state = self.context.syntax.items.state(state_handle);
            let formal_handles: Vec<_> = self
                .context
                .syntax
                .items
                .state_parameters(state.parameters)
                .iter()
                .copied()
                .filter(|&handle| {
                    self.context.syntax.items.state_parameter(handle).relevance
                        != language_core::BindingRelevance::Erased
                })
                .collect();
            for (argument, formal_handle) in arguments.iter().zip(formal_handles) {
                let formal = self.context.syntax.items.state_parameter(formal_handle);
                let Some(expected_domain) = self
                    .context
                    .semantic_domain_for_type_reference(formal.type_reference)
                else {
                    continue;
                };
                let mut unwrapped = argument;
                loop {
                    match &unwrapped.kind {
                        ExpressionKind::Borrow { place, .. } => unwrapped = place,
                        ExpressionKind::Referent(inner) => unwrapped = inner,
                        _ => break,
                    }
                }
                let known_actual = match &unwrapped.kind {
                    ExpressionKind::Field { base, field }
                        if matches!(unwrapped.result, Some(ValueType::Scalar(..))) =>
                    {
                        self.context.scalar_field_domain(base.result, *field)
                    }
                    ExpressionKind::Call {
                        callee: CallTarget::Selected { contract, .. },
                        ..
                    } => self
                        .context
                        .contract_signatures
                        .get(contract.get())
                        .copied()
                        .map(|sig_handle| {
                            let return_type = self
                                .context
                                .syntax
                                .items
                                .state_signature(sig_handle)
                                .return_type;
                            self.context.semantic_domain_for_type_reference(return_type)
                        }),
                    _ => None,
                };
                if let Some(actual_domain) = known_actual
                    && let Some(mismatch) = self.context.parameter_domain_mismatch(
                        formal.type_reference,
                        expected_domain,
                        actual_domain,
                    )
                {
                    let body_owner = &self.names.machine;
                    let detail = format!("{mismatch} while reading the body of `{body_owner}`");
                    return Err(crate::reject(self.machine_id, argument.source, detail));
                }
            }
        }
        let callee_result_type = match &callee {
            CallTarget::Machine(target_id) => {
                self.signatures.get(*target_id).and_then(|sig| sig.result)
            }
            CallTarget::Boundary { boundary, .. } => self
                .context
                .boundaries
                .row(*boundary)
                .and_then(|row| row.signature.result),
            CallTarget::Selected { contract, .. } => self
                .context
                .callables
                .contracts
                .get(*contract)
                .and_then(|contract_entry| contract_entry.signature.result),
        };
        // Append runtime `TypeParameterKind::Value` arguments (e.g. `read_at::<count>(items)`,
        // `read_at::<held.count>(items)`, or `selected::<width>(source)`) matching the
        // trailing runtime formals appended in `declarations.rs::lower_machine_signature`
        // and `context.rs` `TypeKind::Machine`.
        if let CallTarget::Selected { .. } = &callee
            && !selected_constant
        {
            let static_arguments: Vec<syntax_trees::expression::StaticMachineArgument> =
                if !call.machine_arguments.is_empty() {
                    call.machine_arguments.to_vec()
                } else if call.callee.is_valid()
                    && let ExpressionNode::Name {
                        application: Some(application),
                        ..
                    } = self.context.syntax.expressions.expression(call.callee)
                {
                    application.arguments.to_vec()
                } else {
                    Vec::new()
                };
            for static_argument in &static_arguments {
                let expected_ty = callee_sig_info
                    .as_ref()
                    .and_then(|(params, _)| params.get(arguments.len()).copied());
                let lowered_val =
                    self.lower_runtime_value_static_arg(static_argument, expected_ty, source)?;
                call_arg_texts.push(self.static_argument_display_name(static_argument));
                arguments.push(lowered_val);
            }
        }
        if let CallTarget::Boundary { boundary, .. } = callee {
            let boundary_tparam_span = self
                .context
                .lowered_requirements
                .iter()
                .find(|row| row.boundary == boundary)
                .map(|row| {
                    self.context
                        .syntax
                        .items
                        .state_signature(syntax_trees::item::StateSignatureHandle::from_parts(
                            row.requirement.signature_index,
                            row.requirement.signature_generation,
                        ))
                        .type_parameters
                })
                .or_else(|| {
                    let symbol = self
                        .context
                        .effective_expression_symbol(self.active_spec, handle)
                        .or_else(|| {
                            call.callee
                                .is_valid()
                                .then(|| {
                                    self.context
                                        .effective_expression_symbol(self.active_spec, call.callee)
                                })
                                .flatten()
                        })?;
                    let item_handle = self.context.item_for_symbol(symbol.raw())?;
                    let syntax_trees::declarations::Item::Machine(machine_decl) =
                        self.context.syntax.items.item(item_handle)
                    else {
                        return None;
                    };
                    Some(machine_decl.type_parameters)
                });
            if let Some(tparam_span) = boundary_tparam_span {
                let target_tparams = self.context.syntax.items.type_parameters(tparam_span);
                let static_arguments: Vec<syntax_trees::expression::StaticMachineArgument> =
                    if !call.machine_arguments.is_empty() {
                        call.machine_arguments.to_vec()
                    } else if call.callee.is_valid()
                        && let ExpressionNode::Name {
                            application: Some(application),
                            ..
                        } = self.context.syntax.expressions.expression(call.callee)
                    {
                        application.arguments.to_vec()
                    } else {
                        Vec::new()
                    };
                for (tp_index, tparam) in target_tparams.iter().enumerate() {
                    if !matches!(
                        tparam.kind,
                        syntax_trees::item::TypeParameterKind::Value { .. }
                    ) {
                        continue;
                    }
                    let expected_ty = callee_sig_info
                        .as_ref()
                        .and_then(|(params, _)| params.get(arguments.len()).copied());
                    let Some(static_argument) = static_arguments.get(tp_index) else {
                        return Err(Unserved::Call(
                            "missing runtime value generic argument at call",
                        )
                        .at_machine(self.machine_id));
                    };
                    let lowered_val =
                        self.lower_runtime_value_static_arg(static_argument, expected_ty, source)?;
                    call_arg_texts.push(self.static_argument_display_name(static_argument));
                    arguments.push(lowered_val);
                }
            }
        }
        let mut proof_arguments: Vec<crate::body::ProofSupply> = Vec::new();
        if let CallTarget::Machine(target_id) = callee
            && let Some(target_plan) = self.context.machine_plan(target_id)
            && let Some(target_decl) = self.context.machine_decl(target_plan.source)
        {
            let target_tparams = self
                .context
                .syntax
                .items
                .type_parameters(target_decl.type_parameters);
            let static_arguments: Vec<syntax_trees::expression::StaticMachineArgument> =
                if !call.machine_arguments.is_empty() {
                    call.machine_arguments.to_vec()
                } else if call.callee.is_valid()
                    && let ExpressionNode::Name {
                        application: Some(application),
                        ..
                    } = self.context.syntax.expressions.expression(call.callee)
                {
                    application.arguments.to_vec()
                } else {
                    Vec::new()
                };
            for (tp_index, tparam) in target_tparams.iter().enumerate() {
                if !matches!(
                    tparam.kind,
                    syntax_trees::item::TypeParameterKind::Value { .. }
                ) {
                    continue;
                }
                let Some(static_argument) = static_arguments.get(tp_index) else {
                    return Err(
                        Unserved::Call("missing runtime value generic argument at call")
                            .at_machine(self.machine_id),
                    );
                };
                if super::super::contracts::is_theorem_type_parameter(&self.context, tparam) {
                    let proof_source = self.resolve_theorem_static_arg(static_argument)?;
                    proof_arguments.push(crate::body::ProofSupply {
                        source: proof_source,
                        instantiation: std::sync::Arc::from([]),
                    });
                    continue;
                }
                let expected_ty = callee_sig_info
                    .as_ref()
                    .and_then(|(params, _)| params.get(arguments.len()).copied());
                let lowered_val =
                    self.lower_runtime_value_static_arg(static_argument, expected_ty, source)?;
                call_arg_texts.push(self.static_argument_display_name(static_argument));
                arguments.push(lowered_val);
            }
        }
        if let CallTarget::Boundary { boundary, .. } = callee {
            if let Some(items) = self.context.boundary_requires_for(boundary) {
                let mut formals = Vec::new();
                let mut clauses = Vec::new();
                for item in items {
                    match item {
                        super::super::context::BoundaryRequireItem::Formal(name) => {
                            formals.push(Box::from(name.as_ref()));
                        }
                        super::super::context::BoundaryRequireItem::Clause(clause) => {
                            clauses.push(clause.clone());
                        }
                    }
                }
                self.names
                    .callee_requires
                    .push((call_span, formals.into(), clauses.into()));
            }
            let name = if call.callee.is_valid() {
                self.context
                    .syntax
                    .expressions
                    .expression(call.callee)
                    .display_name(self.context.syntax)
            } else {
                target_name.clone()
            };
            self.names.push_callee(call_span, &name);
        }
        if !call_arg_texts.is_empty() {
            self.names.push_call(call_span, &call_arg_texts);
        }
        if let CallTarget::Machine(target) = callee
            && self
                .context
                .indexed
                .theorems
                .iter()
                .any(|row| row.0 == target)
        {
            return Ok(Expression::new(
                ExpressionKind::TheoremApplication {
                    source: terminal_psi::TheoremSource::Named(target),
                    arguments: std::sync::Arc::from(arguments),
                    fields: std::sync::Arc::from([]),
                    sums: std::sync::Arc::from([]),
                    instantiation: std::sync::Arc::from([]),
                },
                None,
                source,
            ));
        }
        if let CallTarget::Boundary { .. } = callee
            && let Some(operation) = self.descriptor_control(handle, &arguments, source)?
        {
            return Ok(Expression::new(
                ExpressionKind::DescriptorControl(operation),
                callee_result_type.or(result_type),
                source,
            ));
        }
        let mut expression = Expression::new(
            ExpressionKind::Call {
                callee,
                required_contract: None,
                static_reach_binding: None,
                static_reach_arguments: std::sync::Arc::from([]),
                forwarded_binders: std::sync::Arc::from([]),
                proof_arguments: std::sync::Arc::from(proof_arguments),
                arguments: std::sync::Arc::from(arguments),
                designated: None,
            },
            callee_result_type.or(result_type),
            source,
        );
        chi_internal::operational_retain(
            &mut expression,
            call.operational_acknowledgement,
            suspension_position,
        );
        Ok(expression)
    }

    fn check_unqualified_carrier_requires(
        &self,
        callee_machine_id: MachineId,
        call: &syntax_trees::expression::TableCallExpression,
        source: SourceOrigin,
    ) -> Checked<()> {
        let Some(plan) = self.context.machine_plan(callee_machine_id) else {
            return Ok(());
        };
        let Some(callee_decl) = self.context.machine_decl(plan.source) else {
            return Ok(());
        };
        let syntax = self.context.syntax;
        let type_params = syntax.items.type_parameters(callee_decl.type_parameters);
        if type_params.is_empty() {
            return Ok(());
        }
        let call_args: &[syntax_trees::expression::StaticMachineArgument] =
            if !call.machine_arguments.is_empty() {
                &call.machine_arguments
            } else if call.callee.is_valid()
                && let ExpressionNode::Name {
                    application: Some(app),
                    ..
                } = syntax.expressions.expression(call.callee)
            {
                &app.arguments
            } else {
                return Ok(());
            };
        if call_args.is_empty() {
            return Ok(());
        }

        fn collect_unqualified_carrier_params<'s>(
            context: &SideTableContext<'s>,
            expr: ExpressionHandle,
            out: &mut Vec<&'s str>,
            depth: usize,
        ) {
            if !expr.is_valid() || depth >= 16 {
                return;
            }
            match context.syntax.expressions.expression(expr) {
                ExpressionNode::Binary(binary)
                    if binary.operator == syntax_trees::expression::BinaryOperator::And =>
                {
                    collect_unqualified_carrier_params(context, binary.left, out, depth + 1);
                    collect_unqualified_carrier_params(context, binary.right, out, depth + 1);
                }
                ExpressionNode::Unary(unary)
                    if unary.operator == syntax_trees::expression::UnaryOperator::LogicalNot =>
                {
                    let ExpressionNode::Member(member_handle) =
                        context.syntax.expressions.expression(unary.operand)
                    else {
                        return;
                    };
                    let member = context.syntax.expressions.member(*member_handle);
                    if member.member.as_str(context.syntax) != "qualified" {
                        return;
                    }
                    let Some(carrier_call) =
                        context.syntax.expressions.call_if_present(member.receiver)
                    else {
                        return;
                    };
                    let is_carrier = context
                        .resolved
                        .expression_symbol(context.dense_index, member.receiver)
                        .and_then(|sym| context.resolved.intrinsic(sym.raw()))
                        == Some(
                            symbol_resolved_trees::side_table::IntrinsicDeclaration::IntegerCarrier,
                        );
                    if !is_carrier {
                        return;
                    }
                    let arg = carrier_call.machine_arguments.first().or_else(|| {
                        if carrier_call.callee.is_valid()
                            && let ExpressionNode::Name {
                                application: Some(app),
                                ..
                            } = context.syntax.expressions.expression(carrier_call.callee)
                        {
                            app.arguments.first()
                        } else {
                            None
                        }
                    });
                    let Some(arg) = arg else {
                        return;
                    };
                    if arg.type_reference.is_valid()
                        && let syntax_trees::types::TypeReferenceNode::Named(ident) = context
                            .syntax
                            .type_references
                            .type_reference(arg.type_reference)
                    {
                        out.push(ident.as_str(context.syntax));
                    } else if let [ident] = arg.path.as_ref() {
                        out.push(ident.as_str(context.syntax));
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
                | ExpressionNode::Name { .. }
                | ExpressionNode::Range(_)
                | ExpressionNode::RequirementBinding(_)
                | ExpressionNode::StructLiteral(_)
                | ExpressionNode::String(_)
                | ExpressionNode::Unary(_)
                | ExpressionNode::TypeExpression(_)
                | ExpressionNode::ZeroValue(_) => {}
            }
        }

        fn type_ref_is_qualified(
            context: &SideTableContext<'_>,
            mut tr: syntax_trees::types::TypeReferenceHandle,
        ) -> bool {
            for _ in 0..16 {
                if !tr.is_valid() {
                    return false;
                }
                match context.syntax.type_references.type_reference(tr) {
                    syntax_trees::types::TypeReferenceNode::Constrained { .. } => return true,
                    syntax_trees::types::TypeReferenceNode::Named(_) => {
                        if let Some(sym) = context.resolved.type_symbol(context.dense_index, tr)
                            && let Some(item) = context.item_for_symbol(sym.raw())
                            && let syntax_trees::item::Item::TypeAlias(alias) =
                                context.syntax.items.item(item)
                        {
                            tr = if alias.expansion.is_valid() {
                                alias.expansion
                            } else {
                                alias.authored_expansion
                            };
                            continue;
                        }
                        return false;
                    }
                    _ => return false,
                }
            }
            false
        }

        let mut required_unqualified = Vec::new();
        let entry_contracts = syntax
            .items
            .state_handles(callee_decl.states)
            .first()
            .map(|&state_h| {
                syntax
                    .items
                    .capability_contracts(syntax.items.state(state_h).contracts)
            })
            .unwrap_or(&[]);
        for contract in syntax
            .items
            .capability_contracts(callee_decl.contracts)
            .iter()
            .chain(entry_contracts.iter())
        {
            if !matches!(
                contract.kind,
                syntax_trees::item::CapabilityContractKind::Requires
            ) {
                continue;
            }
            for fact in syntax.items.proof_facts(contract.facts) {
                if let syntax_trees::item::ProofFact::Expression(fact_expr) = fact {
                    collect_unqualified_carrier_params(
                        &self.context,
                        *fact_expr,
                        &mut required_unqualified,
                        0,
                    );
                }
            }
        }
        if required_unqualified.is_empty() {
            return Ok(());
        }
        for (ordinal, param) in type_params.iter().enumerate() {
            let param_name = param.name.as_str(syntax);
            if !required_unqualified.contains(&param_name) {
                continue;
            }
            let Some(call_arg) = call_args.get(ordinal) else {
                continue;
            };
            let is_qualified = if call_arg.type_reference.is_valid() {
                type_ref_is_qualified(&self.context, call_arg.type_reference)
                    || self
                        .context
                        .type_reference_type(call_arg.type_reference)
                        .and_then(|ty| self.context.typed.type_pool.row(ty))
                        .is_some_and(|row| {
                            row.kind == typed_trees::side_table::TypeKind::PolicyInteger
                        })
            } else if let Some(sym) = self
                .context
                .resolved
                .static_argument_symbol(self.context.dense_index, call_arg)
                && let Some(item) = self.context.item_for_symbol(sym.raw())
                && let syntax_trees::item::Item::TypeAlias(alias) = syntax.items.item(item)
            {
                let expansion = if alias.expansion.is_valid() {
                    alias.expansion
                } else {
                    alias.authored_expansion
                };
                type_ref_is_qualified(&self.context, expansion)
            } else {
                false
            };
            if is_qualified {
                return Err(crate::reject(
                    self.machine_id,
                    source,
                    format!(
                        "call to `{}` violates `carrier().fixed_width && !carrier().qualified`: qualified integer carrier is not allowed",
                        callee_decl.name.as_str(syntax),
                    ),
                ));
            }
        }
        Ok(())
    }
}

pub(super) fn extract_call_path(
    context: &SideTableContext<'_>,
    receiver: ExpressionHandle,
    target_name: &str,
) -> String {
    if semantic_vocabulary::SourceLocator::parse(target_name)
        .is_some_and(|locator| locator.alias.is_some())
    {
        return target_name.to_owned();
    }
    if receiver.is_valid()
        && let ExpressionNode::Name { members, .. } =
            context.syntax.expressions.expression(receiver)
        && let Some(first) = context
            .syntax
            .expressions
            .identifier_path_members(*members)
            .first()
    {
        return first.as_str(context.syntax).to_owned();
    }
    target_name.to_owned()
}
