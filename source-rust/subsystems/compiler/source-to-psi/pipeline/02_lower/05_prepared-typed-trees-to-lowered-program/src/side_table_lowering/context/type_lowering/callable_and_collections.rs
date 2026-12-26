// Callable row, const-extent resolution, fixed-array, and slice lowering for `SideTableContext`.

use super::super::*;

impl<'a> SideTableContext<'a> {
    /// Lowers a canonical `TypeId` from `TypedSideTable::type_pool` to a Stage 05 `Option<ValueType>`
    /// (`None` for `Unit`/`Never`, `Some(ValueType)` for scalars, records, sums, arrays, slices,
    /// strings, tuples, and instantiated generic data types).
    pub(in crate::side_table_lowering::context) fn lower_callable_row(
        &mut self,
        machine_id: MachineId,
        type_id: TypeId,
        spec_type_args: &[u32],
    ) -> Checked<CallableContractId> {
        self.lower_callable_row_with_signature(machine_id, type_id, None, spec_type_args)
    }

    pub(in crate::side_table_lowering::context) fn lower_callable_row_with_signature(
        &mut self,
        machine_id: MachineId,
        type_id: TypeId,
        explicit_signature: Option<StateSignatureHandle>,
        spec_type_args: &[u32],
    ) -> Checked<CallableContractId> {
        let resolved_signature =
            explicit_signature.or_else(|| self.callable_signature_for_type(type_id));
        let row = self.typed.type_pool.row(type_id).expect("machine type");
        let raw_params: Vec<u32> = self
            .typed
            .type_pool
            .arguments_slice(row.data_first, row.data_second)
            .to_vec();
        let sig_param_refs: Vec<TypeReferenceHandle> = if let Some(sig_handle) = resolved_signature
        {
            let state_sig = self.syntax.items.state_signature(sig_handle);
            self.syntax
                .items
                .state_parameters(state_sig.parameters)
                .iter()
                .map(|&handle| self.syntax.items.state_parameter(handle))
                .filter(|param| param.relevance != language_core::BindingRelevance::Erased)
                .map(|param| param.type_reference)
                .collect()
        } else {
            Vec::new()
        };
        let sig_return_ref = resolved_signature
            .map(|sig_handle| self.syntax.items.state_signature(sig_handle).return_type)
            .filter(|reference| reference.is_valid());
        let mut parameters = Vec::with_capacity(raw_params.len());
        let mut borrowed = Vec::new();
        for (raw_index, raw_param_id) in raw_params.into_iter().enumerate() {
            if let Some(param_type_id) = TypeId::new(raw_param_id) {
                let carrier_type_id = self.parameter_carrier_type(param_type_id);
                let lowered = if let Some(&param_type_ref) = sig_param_refs.get(raw_index)
                    && param_type_ref.is_valid()
                {
                    self.lower_type_for_reference(
                        machine_id,
                        param_type_ref,
                        carrier_type_id,
                        spec_type_args,
                    )?
                } else {
                    self.lower_type(machine_id, carrier_type_id, spec_type_args)?
                };
                if let Some(value_type) = lowered {
                    let position = parameters.len();
                    if let Some((access, referent)) = self.borrowed_parameter_info(param_type_id) {
                        let home = if referent == BorrowedReferent::Slice {
                            None
                        } else {
                            match value_type {
                                ValueType::Scalar(scalar, qualification) => {
                                    if qualification.policy.is_some() {
                                        self.intern_scalar_element_record(scalar, qualification);
                                    }
                                    Some(self.scalar_home_identity(scalar, qualification))
                                }
                                ValueType::Record(..) | ValueType::Rigid(_) => None,
                            }
                        };
                        borrowed.push(Borrowed {
                            position,
                            proof_fields: std::sync::Arc::from([]),
                            access,
                            referent,
                            regions: Regions::NONE,
                            home,
                        });
                    }
                    parameters.push(value_type);
                }
            }
        }
        let result = if let Some(ret_type_id) = TypeId::new(row.data_third) {
            if let Some(return_type_ref) = sig_return_ref {
                self.lower_type_for_reference(
                    machine_id,
                    return_type_ref,
                    ret_type_id,
                    spec_type_args,
                )?
            } else {
                self.lower_type(machine_id, ret_type_id, spec_type_args)?
            }
        } else {
            None
        };
        if let Some(sig_handle) = resolved_signature {
            let tparam_span = self
                .syntax
                .items
                .state_signature(sig_handle)
                .type_parameters;
            let value_type_refs: Vec<TypeReferenceHandle> = self
                .syntax
                .items
                .type_parameters(tparam_span)
                .iter()
                .filter_map(|tparam| match tparam.kind {
                    syntax_trees::item::TypeParameterKind::Value { type_reference } => {
                        Some(type_reference)
                    }
                    _ => None,
                })
                .collect();
            for value_type_ref in value_type_refs {
                let Some(val_ty_id) = self.type_reference_type(value_type_ref) else {
                    return Err(refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Type(
                            "callable value type parameter missing TypeId in TypedSideTable",
                        ),
                    ));
                };
                if let Some(lowered_val_ty) =
                    self.lower_type(machine_id, val_ty_id, spec_type_args)?
                {
                    parameters.push(lowered_val_ty);
                }
            }
        }
        let mut contract_sig = Signature {
            operational: OperationalCeilings {
                suspension: Some(false),
                blocking: Some(false),
                must_suspend: false,
                must_block: false,
                must_crash: false,
            },
            parameters: std::sync::Arc::from(parameters),
            erased: std::sync::Arc::from([]),
            borrowed: std::sync::Arc::from(borrowed),
            result,
            membership_requires: std::sync::Arc::from([]),
            membership_ensures: std::sync::Arc::from([]),
            termination_premises: std::sync::Arc::from([]),
            content_ensures: std::sync::Arc::from([]),
            requires: std::sync::Arc::from([]),
            ensures: std::sync::Arc::from([]),
            crashes: CrashCeiling::Authored(Vec::new()),
            reaches: Ceiling::Authored(Vec::new()),
            invokes: Ceiling::Authored(Vec::new()),
            termination: Termination::Promised,
            ranking: None,
        };
        let mut requires_origins = Vec::new();
        let mut invocations = Vec::new();
        if let Some(sig_handle) = resolved_signature {
            let state_sig = self.syntax.items.state_signature(sig_handle);
            contract_sig.termination = if state_sig.terminates_guarantee {
                Termination::Promised
            } else {
                Termination::Silent
            };
            contract_sig.operational.suspension = Some(state_sig.suspends);
            contract_sig.operational.blocking = Some(state_sig.blocks);
            contract_sig.operational.must_suspend = state_sig.suspend_modality.is_guaranteed();
            contract_sig.operational.must_block = state_sig.block_modality.is_guaranteed();
            let reaches_span = state_sig.service_reaches;
            let invokes_span = state_sig.invokes;
            contract_sig.operational.suspension = Some(state_sig.suspends);
            contract_sig.operational.blocking = Some(state_sig.blocks);
            if !reaches_span.is_empty() {
                contract_sig.reaches = Ceiling::Authored(self.lower_service_reaches(reaches_span));
            }
            if !invokes_span.is_empty() {
                let entries = self
                    .authored_invocations(invokes_span, state_sig.parameters)
                    .ok_or_else(|| {
                        refuse(
                            machine_id,
                            Construct::Machine,
                            Unserved::Type("unresolved callable invocation"),
                        )
                    })?;
                invocations =
                    self.parameter_invocations(&contract_sig.parameters, entries.parameters);
                contract_sig.invokes = Ceiling::Authored(entries.services);
            }
            requires_origins =
                crate::side_table_lowering::contracts::lower_state_signature_contracts(
                    self,
                    crate::side_table_lowering::contracts::StateSignatureContractTarget {
                        signatures: None,
                        type_param_names: &[],
                        machine_id,
                        spec_type_args,
                        state_sig_handle: sig_handle,
                    },
                    &mut contract_sig,
                    None,
                )?;
        }
        let mut lifetime_inputs = Vec::new();
        if let Some(handle) = resolved_signature {
            let signature = self.syntax.items.state_signature(handle);
            let mut result_lifetimes = Vec::new();
            crate::side_table_lowering::declarations::written_lifetimes(
                self.syntax,
                signature.return_type,
                &mut result_lifetimes,
            );
            if !result_lifetimes.is_empty() {
                let mut lane = 0u32;
                let mut runtime_position = 0usize;
                let mut param_lifetimes = Vec::new();
                for &parameter_handle in self.syntax.items.state_parameters(signature.parameters) {
                    let parameter = self.syntax.items.state_parameter(parameter_handle);
                    if parameter.relevance == language_core::BindingRelevance::Erased {
                        continue;
                    }
                    if contract_sig.is_place(runtime_position) {
                        let mut param_ref = parameter.type_reference;
                        while param_ref.is_valid() {
                            if let syntax_trees::types::TypeReferenceNode::Constrained {
                                base_type,
                                ..
                            } = self.syntax.type_references.type_reference(param_ref)
                            {
                                param_ref = *base_type;
                            } else {
                                break;
                            }
                        }
                        match self.syntax.type_references.type_reference(param_ref) {
                            syntax_trees::types::TypeReferenceNode::Reference {
                                referee,
                                lifetime,
                                ..
                            } => {
                                let referent = lifetime.as_ref().is_some_and(|name| {
                                    let text = name.as_str(self.syntax);
                                    result_lifetimes
                                        .iter()
                                        .any(|result_lifetime| result_lifetime == text)
                                });
                                param_lifetimes.clear();
                                crate::side_table_lowering::declarations::written_lifetimes(
                                    self.syntax,
                                    *referee,
                                    &mut param_lifetimes,
                                );
                                let stored = param_lifetimes
                                    .iter()
                                    .any(|name| result_lifetimes.contains(name));
                                if referent || stored {
                                    lifetime_inputs.push(crate::callables::CallableLifetimeInput {
                                        lane,
                                        referent,
                                        stored,
                                    });
                                }
                            }
                            _ => {
                                param_lifetimes.clear();
                                crate::side_table_lowering::declarations::written_lifetimes(
                                    self.syntax,
                                    param_ref,
                                    &mut param_lifetimes,
                                );
                                if param_lifetimes
                                    .iter()
                                    .any(|name| result_lifetimes.contains(name))
                                {
                                    lifetime_inputs.push(crate::callables::CallableLifetimeInput {
                                        lane,
                                        referent: false,
                                        stored: true,
                                    });
                                }
                            }
                        }
                        lane += 1;
                    }
                    runtime_position += 1;
                }
            }
        }
        let contract_id = self.intern_callable_contract(
            format!("callable#{}", type_id.raw()),
            contract_sig,
            requires_origins,
            invocations,
        );
        if let Some(sig_handle) = self.callable_signature_for_type(type_id)
            && !self.contract_signatures.contains_key(contract_id.get())
        {
            self.contract_signatures
                .insert(contract_id.get(), sig_handle);
        }
        if !lifetime_inputs.is_empty() {
            self.callables
                .stored_result_sources
                .push((contract_id, lifetime_inputs));
        }
        Ok(contract_id)
    }

    // Boundary specializations store receiver arguments before method arguments.
    pub(in crate::side_table_lowering) fn boundary_extent_index(
        &self,
        signature: syntax_trees::item::StateSignatureHandle,
        symbol: SymbolId,
        argument_count: usize,
    ) -> Option<usize> {
        let parameters = self
            .syntax
            .items
            .type_parameters(self.syntax.items.state_signature(signature).type_parameters);
        let receiver_count = argument_count.checked_sub(parameters.len())?;
        if let Some(index) = parameters.iter().position(|parameter| {
            self.resolved.parameter_symbol(parameter.name.source_span()) == Some(symbol)
        }) {
            return Some(receiver_count + index);
        }
        if receiver_count == 0 {
            return None;
        }
        let member = self.resolved.boundary_member(signature)?;
        let (owner, _) = self.resolved.trait_method(member)?;
        let Item::Trait(definition) = self.syntax.root_item(self.item_for_symbol(owner.raw())?)
        else {
            return None;
        };
        let receiver = self
            .syntax
            .items
            .type_parameters(definition.type_parameters);
        if receiver.len() != receiver_count {
            return None;
        }
        receiver.iter().position(|parameter| {
            self.resolved.parameter_symbol(parameter.name.source_span()) == Some(symbol)
        })
    }

    pub(in crate::side_table_lowering) fn extent_for_symbol(
        &self,
        machine_id: MachineId,
        symbol: SymbolId,
        spec_type_args: &[u32],
    ) -> Option<u64> {
        if let Some(value) = self.prepared.symbol_const_value(symbol.raw()) {
            return match value {
                PreparedConstValue::Uint(length) => Some(length),
                PreparedConstValue::Int(length) => u64::try_from(length).ok(),
                _ => None,
            };
        }
        let index = if let Some(signature) = self.boundary_method {
            self.boundary_extent_index(signature, symbol, spec_type_args.len())?
        } else {
            let parameters = self.active_type_parameters.or_else(|| {
                let plan = self.machine_plan(machine_id)?;
                Some(self.effective_machine_type_parameters(
                    Some(plan.source),
                    self.machine_decl(plan.source)?,
                ))
            })?;
            self.syntax
                .items
                .type_parameters(parameters)
                .iter()
                .position(|parameter| {
                    self.resolved.parameter_symbol(parameter.name.source_span()) == Some(symbol)
                })?
        };
        spec_type_args
            .get(index)
            .and_then(|&argument| {
                self.resolve_raw_const_arg_u64(argument)
                    .or_else(|| self.resolve_const_arg_in_outer_frames(machine_id, argument))
            })
            .or_else(|| {
                self.active_const_overrides
                    .iter()
                    .find_map(|&(slot, value)| (slot == index).then_some(value))
            })
    }

    pub(in crate::side_table_lowering) fn outer_frame_index_for_param(
        &self,
        machine_id: MachineId,
        param_symbol: u32,
    ) -> Option<usize> {
        let machine_params = self.active_machine_type_parameters.or_else(|| {
            self.machine_plan(machine_id).and_then(|plan| {
                self.machine_decl(plan.source)
                    .map(|decl| self.effective_machine_type_parameters(Some(plan.source), decl))
            })
        });
        for frame_index in (0..self.outer_spec_type_args.spans.len()).rev() {
            let Some(params_span) = self
                .outer_spec_type_args
                .frame_params
                .get(frame_index)
                .copied()
                .flatten()
                .or(machine_params)
            else {
                continue;
            };
            let params = self.syntax.items.type_parameters(params_span);
            if params.iter().any(|param| {
                self.resolved
                    .parameter_symbol(param.name.source_span())
                    .is_some_and(|sym| sym.raw() == param_symbol)
            }) {
                return Some(frame_index);
            }
        }
        None
    }

    pub(in crate::side_table_lowering) fn resolve_const_arg_in_outer_frames(
        &self,
        machine_id: MachineId,
        mut raw_arg: u32,
    ) -> Option<u64> {
        for _ in 0..32 {
            let arg_ty = TypeId::new(raw_arg)?;
            let arg_row = self.typed.type_pool.row(arg_ty)?;
            if arg_row.kind != TypeKind::GenericParam {
                return self.resolve_raw_const_arg_u64(raw_arg);
            }
            let frame_index = self.outer_frame_index_for_param(machine_id, arg_row.data_first)?;
            let span = *self.outer_spec_type_args.spans.get(frame_index)?;
            let frame_args = self.outer_spec_type_args.slice(span);
            let params_span = self
                .outer_spec_type_args
                .frame_params
                .get(frame_index)
                .copied()
                .flatten()
                .or(self.active_machine_type_parameters)
                .or_else(|| {
                    let plan = self.machine_plan(machine_id)?;
                    Some(self.effective_machine_type_parameters(
                        Some(plan.source),
                        self.machine_decl(plan.source)?,
                    ))
                })?;
            let params = self.syntax.items.type_parameters(params_span);
            let own_pos = params.iter().position(|param| {
                self.resolved
                    .parameter_symbol(param.name.source_span())
                    .is_some_and(|sym| sym.raw() == arg_row.data_first)
            })?;
            if frame_args.len() < params.len() {
                return None;
            }
            raw_arg = *frame_args.get(frame_args.len() - params.len() + own_pos)?;
            if let Some(value) = self.resolve_raw_const_arg_u64(raw_arg) {
                return Some(value);
            }
        }
        None
    }

    pub(in crate::side_table_lowering::context) fn const_arg_for_symbol(
        &self,
        machine_id: MachineId,
        symbol: SymbolId,
        spec_type_args: &[u32],
    ) -> Option<super::services_and_symbols::EvaluatedConstArg> {
        use super::services_and_symbols::EvaluatedConstArg;
        if let Some(value) = self.prepared.symbol_const_value(symbol.raw()) {
            return match value {
                PreparedConstValue::Uint(length) => Some(EvaluatedConstArg::U64(length)),
                PreparedConstValue::Int(length) => {
                    u64::try_from(length).ok().map(EvaluatedConstArg::U64)
                }
                PreparedConstValue::Bool(flag) => Some(EvaluatedConstArg::Bool(flag)),
                _ => None,
            };
        }
        let index = if let Some(signature) = self.boundary_method {
            self.boundary_extent_index(signature, symbol, spec_type_args.len())?
        } else {
            let parameters = self.active_type_parameters.or_else(|| {
                let plan = self.machine_plan(machine_id)?;
                Some(self.effective_machine_type_parameters(
                    Some(plan.source),
                    self.machine_decl(plan.source)?,
                ))
            })?;
            self.syntax
                .items
                .type_parameters(parameters)
                .iter()
                .position(|parameter| {
                    self.resolved.parameter_symbol(parameter.name.source_span()) == Some(symbol)
                })?
        };
        if let Some(&argument) = spec_type_args.get(index) {
            if let Some(value) = self.resolve_raw_const_arg_u64(argument) {
                return Some(EvaluatedConstArg::U64(value));
            }
            if let Some(flag) = self.resolve_raw_const_arg_bool(argument) {
                return Some(EvaluatedConstArg::Bool(flag));
            }
        }
        self.active_const_overrides
            .iter()
            .find_map(|&(slot, value)| (slot == index).then_some(EvaluatedConstArg::U64(value)))
    }

    pub(super) fn layout_extent_for_const(
        &mut self,
        machine_id: MachineId,
        symbol_slot: u32,
    ) -> Checked<Option<terminal_psi::ArrayExtent>> {
        use language_core::data_layout_queries::DataLayoutQueryKind;
        use symbol_resolved_trees::side_table::CallRouteKind;
        use syntax_trees::expression::ExpressionNode;
        use terminal_psi::LayoutMeasurement;

        let Some(item_handle) = self.item_for_symbol(symbol_slot) else {
            return Ok(None);
        };
        let Item::Const(const_def) = self.syntax.items.item(item_handle) else {
            return Ok(None);
        };
        let init_handle = const_def.value();
        let Some(CallRouteKind::DataLayout(query)) = self
            .resolved
            .call_route_for_expression(self.dense_index, init_handle)
            .map(|route| route.kind)
        else {
            return Ok(None);
        };
        let ExpressionNode::Call(call) = self.syntax.expressions.expression(init_handle).clone()
        else {
            return Ok(None);
        };
        if !self
            .syntax
            .expressions
            .expression_handles(call.arguments)
            .is_empty()
            || call.receiver.is_valid()
            || !call.lifetime_arguments.is_empty()
            || !call.evidence_arguments.is_empty()
        {
            return Ok(None);
        }
        let static_args = if call.callee.is_valid()
            && let ExpressionNode::Name {
                application: Some(application),
                ..
            } = self.syntax.expressions.expression(call.callee)
        {
            application.arguments.clone()
        } else {
            call.machine_arguments.clone()
        };
        let [operand] = &static_args[..] else {
            return Ok(None);
        };
        let measurement = match query {
            DataLayoutQueryKind::Size => LayoutMeasurement::Size,
            DataLayoutQueryKind::Alignment => LayoutMeasurement::Alignment,
        };
        let lowered_value_type = if operand.type_reference.is_valid() {
            let Some(ty_id) = self.type_reference_type(operand.type_reference) else {
                return Ok(None);
            };
            self.lower_type_for_reference(machine_id, operand.type_reference, ty_id, &[])?
        } else if !operand.path.is_empty() && operand.application.is_none() {
            if operand.path.len() == 1
                && let Some(ty) = self.typed.builtin_operand(operand.path[0].source_span())
            {
                self.lower_type(machine_id, ty, &[])?
            } else if let Some(symbol) = self
                .resolved
                .static_argument_symbol(self.dense_index, operand)
            {
                self.record_for_symbol(symbol.raw()).map(ValueType::record)
            } else {
                return Ok(None);
            }
        } else {
            return Ok(None);
        };
        let Some(lowered_value_type) = lowered_value_type else {
            let unit_bytes = match measurement {
                LayoutMeasurement::Size => 0,
                LayoutMeasurement::Alignment => 1,
            };
            return Ok(Some(terminal_psi::ArrayExtent::Literal(unit_bytes)));
        };
        let subject = match lowered_value_type {
            ValueType::Record(record_id, _, _) => record_id,
            ValueType::Scalar(scalar_type, _) => {
                self.intern_scalar_element_record(scalar_type, Qualification::NONE)
            }
            ValueType::Rigid(_) => return Ok(None),
        };
        if let Some(bytes) = self.closed_layout_query_bytes(subject, measurement) {
            return Ok(Some(terminal_psi::ArrayExtent::Literal(bytes)));
        }
        let app_id = self.intern_layout_observation(machine_id, subject, measurement)?;
        Ok(Some(terminal_psi::ArrayExtent::Application(app_id)))
    }

    // A canonical array TypeId omits the element's authored arithmetic policy.
    // Keep that reference through extent specialization and out of the TypeId-only cache.
    pub(in crate::side_table_lowering::context) fn lower_fixed_array(
        &mut self,
        machine_id: MachineId,
        type_id: TypeId,
        element_type: u32,
        element_reference: Option<TypeReferenceHandle>,
        spec_type_args: &[u32],
    ) -> Checked<Option<ValueType>> {
        self.lower_fixed_array_with_extent(
            machine_id,
            type_id,
            element_type,
            element_reference,
            spec_type_args,
            None,
        )
    }

    pub(in crate::side_table_lowering::context) fn lower_fixed_array_with_extent(
        &mut self,
        machine_id: MachineId,
        type_id: TypeId,
        element_type: u32,
        element_reference: Option<TypeReferenceHandle>,
        spec_type_args: &[u32],
        extent_override: Option<terminal_psi::ArrayExtent>,
    ) -> Checked<Option<ValueType>> {
        if element_reference.is_none()
            && extent_override.is_none()
            && spec_type_args.is_empty()
            && let Some(existing_id) = self.record_for_type(type_id)
        {
            return Ok(Some(ValueType::record(existing_id)));
        }
        let element_type_id = TypeId::new(element_type).ok_or_else(|| {
            refuse(
                machine_id,
                Construct::Machine,
                Unserved::Type("array type missing element TypeId"),
            )
        })?;
        let array_extent = if let Some(override_extent) = extent_override {
            override_extent
        } else {
            match self.typed.type_pool.array_extent(type_id) {
                FixedArrayExtent::Literal(length) => terminal_psi::ArrayExtent::Literal(length),
                FixedArrayExtent::ConstParameter { symbol_slot } => {
                    if let Some(extent) = self.layout_extent_for_const(machine_id, symbol_slot)? {
                        extent
                    } else {
                        let resolved_const = SymbolId::new(symbol_slot).and_then(|symbol| {
                            self.extent_for_symbol(machine_id, symbol, spec_type_args)
                        });
                        if let Some(length) = resolved_const {
                            terminal_psi::ArrayExtent::Literal(length)
                        } else if let Some(callee_machine) = SymbolId::new(symbol_slot)
                            .and_then(|symbol| self.selected_machine_id(symbol))
                            .or_else(|| self.machine_for_symbol(symbol_slot))
                        {
                            let app_id = self.intern_extent_application(
                                machine_id,
                                ScalarAppEntry::Evaluate(callee_machine),
                            )?;
                            terminal_psi::ArrayExtent::Application(app_id)
                        } else {
                            return Err(refuse(
                                machine_id,
                                Construct::Machine,
                                Unserved::Type("unresolved const-parameter array extent"),
                            ));
                        }
                    }
                }
                FixedArrayExtent::Expression {
                    expression_slot, ..
                } => {
                    let resolved_expr = self
                        .prepared
                        .expression_const_value(expression_slot)
                        .and_then(|value| match value {
                            PreparedConstValue::Uint(length) => Some(length),
                            PreparedConstValue::Int(length) => u64::try_from(length).ok(),
                            _ => None,
                        })
                        .or_else(|| {
                            let handle = self
                                .dense_index
                                .expressions
                                .handle_at(expression_slot as usize)?;
                            self.evaluate_extent_expression(
                                handle,
                                true,
                                0,
                                Some((machine_id, spec_type_args)),
                            )
                        });
                    if let Some(length) = resolved_expr {
                        terminal_psi::ArrayExtent::Literal(length)
                    } else if let Some(handle) = self
                        .dense_index
                        .expressions
                        .handle_at(expression_slot as usize)
                        && let syntax_trees::expression::ExpressionNode::Call(call) =
                            self.syntax.expressions.expression(handle)
                        && call.arguments.is_empty()
                        && let Some(callee_sym) = self
                            .resolved
                            .expression_symbol(self.dense_index, handle)
                            .or_else(|| {
                                call.callee
                                    .is_valid()
                                    .then(|| {
                                        self.resolved
                                            .expression_symbol(self.dense_index, call.callee)
                                    })
                                    .flatten()
                            })
                            .or_else(|| {
                                let target_name = call.target.as_str(self.syntax);
                                let target_src = call.target.source_span().source_id;
                                self.root_machine_symbol_in_source(target_src, target_name)
                            })
                        && let Some(callee_machine) = self
                            .selected_machine_id(callee_sym)
                            .or_else(|| self.machine_for_symbol(callee_sym.raw()))
                    {
                        let target = if self
                            .prepared
                            .unbound_extent_slots
                            .contains(&expression_slot)
                        {
                            ScalarAppEntry::UnboundExtent(callee_machine)
                        } else {
                            ScalarAppEntry::Evaluate(callee_machine)
                        };
                        let app_id = self.intern_extent_application(machine_id, target)?;
                        terminal_psi::ArrayExtent::Application(app_id)
                    } else {
                        return Err(refuse(
                            machine_id,
                            Construct::Machine,
                            Unserved::Type("array extent missing or symbolic on side-table path"),
                        ));
                    }
                }
                _ => {
                    return Err(refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Type("array extent missing or symbolic on side-table path"),
                    ));
                }
            }
        };
        let element_value = match element_reference {
            Some(reference) => self.lower_type_for_reference(
                machine_id,
                reference,
                element_type_id,
                spec_type_args,
            )?,
            None => self.lower_type(machine_id, element_type_id, spec_type_args)?,
        }
        .ok_or_else(|| {
            refuse(
                machine_id,
                Construct::Machine,
                Unserved::Type("unit element type in fixed array"),
            )
        })?;
        // Lowering a reference yields its referent. A stored array element
        // also needs the descriptor, including when T specializes to @Item.
        let stored_type = crate::side_table_lowering::declarations::substitute_generic_param_type(
            self,
            element_type_id,
            spec_type_args,
        );
        let element_value = if let Some(reference) = element_reference {
            self.stored_field_type(machine_id, reference, stored_type, element_value)?
        } else if let Some(access) = self.reference_access(stored_type) {
            let descriptor = self.intern_reference_record(
                machine_id,
                element_value,
                crate::lower::places::borrowed_access(access),
            )?;
            ValueType::record(descriptor)
        } else {
            element_value
        };
        let (element_record_id, qualification, array_multiplicity) = match element_value {
            ValueType::Scalar(scalar_type, qual) => (
                self.intern_scalar_element_record(
                    scalar_type,
                    Qualification {
                        policy: qual.policy,
                        domains: crate::body::DomainSet::EMPTY,
                    },
                ),
                Qualification {
                    policy: None,
                    domains: qual.domains,
                },
                StructuralMultiplicity::Unrestricted,
            ),
            ValueType::Record(record_id, qual, _) => {
                let elem_mult = self.element_multiplicity(record_id);
                (record_id, qual, elem_mult)
            }
            ValueType::Rigid(_) => {
                return Err(refuse(
                    machine_id,
                    Construct::Machine,
                    Unserved::Type("rigid element type in fixed array"),
                ));
            }
        };
        // A runtime selector reads the declared contract of every element.
        // Preserve the predicate on the array's AllElements projection.
        let mut qualification = qualification;
        if let Some(reference) = element_reference
            && let ValueType::Record(carrier, ..) = element_value
            && let syntax_trees::types::TypeReferenceNode::Constrained { constraints, .. } =
                *self.syntax.type_references.type_reference(reference)
        {
            for (ordinal, constraint) in self
                .syntax
                .type_references
                .constraints(constraints)
                .iter()
                .enumerate()
            {
                if let Some(definition) = self.constraint_definition(reference, ordinal)
                    && definition.access_policy.is_none()
                    && constraint.arguments.is_empty()
                    && (!definition.facts.is_empty() || definition.alias.is_some())
                    && let Some(domain) =
                        crate::side_table_lowering::access::domain_symbol(self, definition)
                            .and_then(SymbolId::new)
                {
                    let predicate = crate::side_table_lowering::contracts::domain_predicate(
                        self,
                        machine_id,
                        definition,
                        element_value,
                    )?;
                    if predicate != semantic_vocabulary::Proposition::Truth
                        && let Some(instance) = self.structural_instance(
                            machine_id,
                            carrier,
                            domain,
                            constraint.arguments,
                            spec_type_args,
                            crate::qualifications::NominalPredicate::Condition(
                                std::sync::Arc::new(predicate),
                            ),
                        )?
                        && !qualification.domains.contains(instance)
                    {
                        qualification.domains =
                            qualification.domains.with(instance).ok_or_else(|| {
                                refuse(
                                    machine_id,
                                    Construct::Machine,
                                    Unserved::Type("invalid element domain set"),
                                )
                            })?;
                    }
                }
            }
        }
        let record_id = self.intern_fixed_array_record_extent(
            element_record_id,
            qualification,
            array_extent,
            array_multiplicity,
        );
        if element_reference.is_none() && spec_type_args.is_empty() {
            self.bind_type_record(type_id, record_id);
        }
        Ok(Some(ValueType::record(record_id)))
    }

    // Owned sequences move their elements just like fixed arrays. A shared
    // view copies only its descriptor, regardless of the element type.
    pub(in crate::side_table_lowering) fn element_multiplicity(
        &self,
        element: StructuralTypeId,
    ) -> StructuralMultiplicity {
        self.records
            .get(element)
            .map_or(StructuralMultiplicity::Affine, |record| record.multiplicity)
    }

    pub(in crate::side_table_lowering::context) fn lower_slice_type(
        &mut self,
        machine_id: MachineId,
        cache_type_id: TypeId,
        element_raw_id: u32,
        access: Option<StructuralAccess>,
        spec_type_args: &[u32],
    ) -> Checked<Option<ValueType>> {
        if spec_type_args.is_empty()
            && let Some(existing_id) = self.record_for_type(cache_type_id)
        {
            return Ok(Some(ValueType::record(existing_id)));
        }
        let element_type_id = TypeId::new(element_raw_id).ok_or_else(|| {
            refuse(
                machine_id,
                Construct::Machine,
                Unserved::Type("slice type missing element TypeId"),
            )
        })?;
        let element_value = self
            .lower_type(machine_id, element_type_id, spec_type_args)?
            .ok_or_else(|| {
                refuse(
                    machine_id,
                    Construct::Machine,
                    Unserved::Type("unit element type in slice"),
                )
            })?;
        let is_plain_u8 = matches!(
            element_value,
            ValueType::Scalar(ScalarType::Integer(int_type), qual)
                if qual.is_none()
                    && int_type.sign() == IntegerSign::Unsigned
                    && int_type.bits() == Some(8)
        );
        if is_plain_u8 && access == Some(StructuralAccess::SharedBorrow) {
            let record_id = if let Some(shared_id) = self.shared_byte_view_record {
                shared_id
            } else {
                let id = self.push_derived_record(
                    RecordType {
                        declaration_identity: crate::body::RecordIdentity::Structural,
                        multiplicity: StructuralMultiplicity::Unrestricted,
                        cleanup: None,
                        identity: std::sync::Arc::from("str"),
                        shape: StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                            access: Some(StructuralAccess::SharedBorrow),
                        }),
                        requires: std::sync::Arc::from([]),
                        authored_layout: None,
                        has_erased_lifetimes: false,
                        erased: std::sync::Arc::from([]),
                    },
                    LoweredRecordMetadata {
                        owner: None,
                        field_names: Vec::new(),
                        case_names: Vec::new(),
                        case_field_names: CaseFieldNames::new(),
                    },
                );
                self.shared_byte_view_record = Some(id);
                id
            };
            if spec_type_args.is_empty() {
                self.bind_type_record(cache_type_id, record_id);
            }
            return Ok(Some(ValueType::record(record_id)));
        }
        let shape = if is_plain_u8 {
            StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access })
        } else {
            let (element_record_id, qualification) = match element_value {
                ValueType::Scalar(scalar_type, qual) => (
                    self.intern_scalar_element_record(scalar_type, qual),
                    Qualification::NONE,
                ),
                ValueType::Record(record_id, qual, _) => (record_id, qual),
                ValueType::Rigid(_) => {
                    return Err(refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Type("rigid element type in slice"),
                    ));
                }
            };
            StorageShape::ElementView {
                element: element_record_id,
                qualification,
                access,
            }
        };
        let multiplicity = match (access, &shape) {
            (Some(StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow), _) => {
                StructuralMultiplicity::Affine
            }
            (None, StorageShape::ElementView { element, .. }) => {
                self.element_multiplicity(*element)
            }
            _ => StructuralMultiplicity::Unrestricted,
        };
        let existing_id = DerivedRecordKey::from_shape_and_multiplicity(&shape, multiplicity)
            .and_then(|key| self.derived_records.get(key));
        if let Some(existing_id) = existing_id {
            if spec_type_args.is_empty() {
                self.bind_type_record(cache_type_id, existing_id);
            }
            return Ok(Some(ValueType::record(existing_id)));
        }
        let identity = match &shape {
            StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access }) => {
                format!("slice#bytes#{access:?}#{multiplicity:?}")
            }
            StorageShape::ElementView {
                element,
                qualification,
                access,
            } => format!(
                "slice#elem#{}{}#{access:?}#{multiplicity:?}",
                element.get(),
                self.qualification_identity_suffix(*qualification),
            ),
            _ => format!("slice#{}#{}", cache_type_id.raw(), self.records.len() + 1),
        };
        let record_id = self.push_derived_record(
            RecordType {
                declaration_identity: crate::body::RecordIdentity::Structural,
                multiplicity,
                cleanup: None,
                identity: std::sync::Arc::from(identity),
                shape,
                requires: std::sync::Arc::from([]),
                authored_layout: None,
                has_erased_lifetimes: false,
                erased: std::sync::Arc::from([]),
            },
            LoweredRecordMetadata {
                owner: None,
                field_names: Vec::new(),
                case_names: Vec::new(),
                case_field_names: CaseFieldNames::new(),
            },
        );
        if spec_type_args.is_empty() {
            self.bind_type_record(cache_type_id, record_id);
        }
        Ok(Some(ValueType::record(record_id)))
    }

    // LayoutStorage<Value, Policy> preserves the ownership of Value. Keep
    // the application's own identity and obtain permissions from its value.
    pub(in crate::side_table_lowering::context) fn layout_storage_multiplicity(
        &mut self,
        machine: MachineId,
        arguments: &[u32],
        spec_type_args: &[u32],
    ) -> Checked<StructuralMultiplicity> {
        let unknown = || {
            refuse(
                machine,
                Construct::Machine,
                Unserved::Type("layout storage without a concrete value type"),
            )
        };
        let &[value, _policy] = arguments else {
            return Err(unknown());
        };
        let value = TypeId::new(value).ok_or_else(unknown)?;
        // Ordinary reference lowering returns the referent for a borrowed
        // parameter. Here the stored value is the permission itself.
        if let Some(access) = self.reference_access(value) {
            return Ok(match access {
                language_core::ReferenceAccess::Shared => StructuralMultiplicity::Unrestricted,
                language_core::ReferenceAccess::Mutable
                | language_core::ReferenceAccess::WriteOnly => StructuralMultiplicity::Affine,
            });
        }
        match self.lower_type(machine, value, spec_type_args)? {
            Some(ValueType::Scalar(..)) => Ok(StructuralMultiplicity::Unrestricted),
            Some(ValueType::Record(record, ..)) => self
                .records
                .get(record)
                .map(|declaration| declaration.multiplicity)
                .ok_or_else(unknown),
            Some(ValueType::Rigid(_)) | None => Err(unknown()),
        }
    }
}
