use super::*;

impl<'t> Program<'t> {
    /// Both source call forms expose one retained static application and the
    /// same authored selection. Their operands still belong to their own arena.
    pub(in crate::read) fn static_invocation<'call>(
        &self,
        call: StaticArgumentCall<'call>,
    ) -> StaticInvocation<'call>
    where
        't: 'call,
    {
        let (
            target,
            binder,
            application,
            authored_arguments,
            arguments,
            selection,
            binding,
            unsupported,
        ) = match call {
            StaticArgumentCall::Expression(_, call) => (
                call.target_symbol,
                call.static_machine_parameter,
                call.authored_machine_application,
                &call.machine_arguments[..],
                self.typed
                    .expression_table
                    .expression_handles(call.arguments),
                call.authored_call_selection,
                call.authored_call_binding,
                call.runtime_call.is_some()
                    || call.build_selection.is_valid()
                    || call.quotient_operation.is_some()
                    || call.private_layout_operation.is_some()
                    || (call.installed_interrupt_operation.is_some()
                        && !self.is_static_interrupt_install(call.target_symbol))
                    || call.layout_query.is_some()
                    || call.native_code_layout.is_some()
                    || call.static_requirement_dispatch.is_some()
                    || call.requirement_application.is_valid()
                    || call.exact_coercion_target.is_valid()
                    || call.static_machine_parameter.is_valid()
                    || !call.evidence_arguments.is_empty(),
            ),
            StaticArgumentCall::Statement(call) => (
                call.target_symbol,
                call.static_machine_parameter,
                call.authored_machine_application,
                &call.machine_arguments[..],
                self.typed
                    .statement_table
                    .expression_handles(call.arguments),
                call.authored_call_selection,
                None,
                call.runtime_call.is_some()
                    || (call.installed_interrupt_operation.is_some()
                        && !self.is_static_interrupt_install(call.target_symbol))
                    || call.static_requirement_dispatch.is_some()
                    || call.reflected_field_origin.is_some()
                    || call.static_machine_parameter.is_valid()
                    || !call.evidence_arguments.is_empty(),
            ),
        };
        let runtime_receiver = match call {
            StaticArgumentCall::Expression(_, call) => call.receiver.is_valid(),
            StaticArgumentCall::Statement(call) => {
                call.receiver_root_symbol.is_valid()
                    || call.receiver_symbol.is_valid()
                    || !call.receiver.is_empty()
            }
        };
        let receiver = match call {
            StaticArgumentCall::Expression(_, call) => self
                .typed
                .expression_table
                .name_path_node(call.receiver)
                .map(|path| path.symbol),
            StaticArgumentCall::Statement(call) => call
                .receiver_symbol
                .is_valid()
                .then_some(call.receiver_symbol),
        };
        StaticInvocation {
            target,
            binder,
            receiver,
            application,
            authored_arguments,
            arguments,
            selection,
            binding,
            unsupported,
            runtime_receiver,
        }
    }

    /// A named transition publishes the same binder contract as a call
    /// expression. Its syntax has no separate static argument application.
    pub(in crate::read) fn rigid_named_call(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        target: SymbolHandle,
        receiver: Option<SymbolHandle>,
        arguments: &[ExpressionHandle],
        selection: Option<AuthoredDeclarationSelectionOccurrenceId>,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        if !self.checking_generic_entry(id) {
            return Ok(None);
        }
        self.read_rigid_call(
            id,
            slots,
            StaticInvocation {
                target,
                binder: SymbolHandle::invalid(),
                application: StaticMachineApplicationHandle::invalid(),
                authored_arguments: &[],
                arguments,
                selection,
                binding: None,
                unsupported: false,
                runtime_receiver: false,
                receiver,
            },
            source,
        )
    }

    pub(super) fn read_rigid_call(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        invocation: StaticInvocation<'_>,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        let StaticInvocation {
            target,
            binder: _,
            application,
            authored_arguments,
            arguments,
            selection,
            binding,
            unsupported,
            runtime_receiver: _,
            receiver,
        } = invocation;
        let unserved = |what| refuse_at(id, Unserved::Call(what));
        let record = if let Some(receiver) = receiver {
            self.record_requirement_signature(id, receiver, target)?
                .map(|(position, signature)| (receiver, position, signature))
        } else {
            None
        };
        let typed = self.typed;
        let owner = self.machine_symbol(id)?;
        let evidence = receiver
            .filter(|receiver| {
                typed.symbols.get(*receiver).kind == symbols::SymbolKind::ConformanceParameter
            })
            .map(|supplier| {
                typed
                    .evidence_bound_requirement(owner, supplier, target)
                    .map_err(|why| crate::read::unavailable(id, why))?
                    .map(|required| (supplier, required))
                    .ok_or_else(|| unserved("call is outside its evidence bound"))
            })
            .transpose()?;
        let requirement = if let Some((_, _, signature)) = &record {
            signature
        } else if let Some((_, required)) = &evidence {
            required.signature
        } else {
            match self.typed.evidence_requirement_declaration(target) {
                Ok(Some(requirement)) => requirement,
                Ok(None) => {
                    let contract = self
                        .symbols
                        .get(id)
                        .and_then(|owner| self.typed.machine_by_symbol(*owner))
                        .and_then(|owner| self.typed.machine_parameter_contract_in(owner, target));
                    let Some(contract) = contract else {
                        if self
                            .typed
                            .retained_static_machine_contract(target)
                            .is_some()
                        {
                            return Err(unserved(
                                "static machine parameter outside its declaration scope",
                            ));
                        }
                        return Ok(None);
                    };
                    contract.signature()
                }
                Err(_) => {
                    return Err(unserved(
                        "implementation parameter child with no requirement",
                    ));
                }
            }
        };
        if unsupported {
            return Err(unserved("rigid parameter call with another call feature"));
        }
        // Both source forms keep their real authored selection. A call with
        // no binding record cannot acquire one from its target's spelling.
        if selection.is_none() && binding.is_none() {
            return Err(unserved(
                "rigid parameter call not bound to its requirement",
            ));
        }
        self.direct_selection(id, target, selection, binding)?;
        // A body may spell the member through its closed application, which
        // `record_requirement_signature` has matched to the same member at the
        // same trait arguments. Read the member's prepared signature so this
        // call and a caller forwarding the binder name one requirement
        // instance; otherwise the reach summary would carry a requirement the
        // forwarded argument never binds.
        let record_member = record
            .as_ref()
            .map(|(receiver, position, _)| {
                self.record_parameter(*receiver)
                    .and_then(|binding| binding.signatures.get(*position))
                    .cloned()
                    .ok_or_else(|| unserved("const record call lost its prepared member signature"))
            })
            .transpose()?;
        let own_parameters = self.typed.state_signature_type_parameters(requirement);
        let has_unbound_type_parameters = own_parameters.iter().any(|parameter| {
            parameter.kind == crate::source_state::data::TypeParameterKind::Type
                && !self
                    .scope
                    .iter()
                    .any(|(binder, _)| *binder == parameter.symbol)
        });
        let CallableParameterArguments {
            types: supplied_types,
            type_sources: supplied_type_sources,
            values: value_arguments,
        } = if has_unbound_type_parameters {
            self.callable_parameter_arguments(
                id,
                target,
                requirement,
                application,
                authored_arguments,
                source,
            )?
        } else {
            // A const record call reads its member's prepared signature
            // (below), so the call's values bind that signature's own `const`
            // binders. A body may spell the call through a closed application
            // such as `Implementation::value::<7>`, whose instance has already
            // substituted `Units`; the values then come from the application
            // against the member it applies.
            let member_binders = match record_member.as_ref() {
                Some(member) if member.symbol != requirement.symbol => {
                    self.requirement_binders(id, member)?
                }
                _ => Vec::new(),
            };
            let (binders, declaration) = match record_member.as_ref() {
                Some(member) if !member_binders.is_empty() => (member_binders, member.symbol),
                _ => (
                    self.requirement_binders(id, requirement)?,
                    requirement.symbol,
                ),
            };
            let value_arguments = self.static_value_arguments(
                id,
                &binders,
                declaration,
                application,
                authored_arguments,
                self.rigid,
            )?;
            CallableParameterArguments {
                types: Vec::new(),
                type_sources: Vec::new(),
                values: value_arguments,
            }
        };
        let evidence_free = evidence.is_none();
        let callee = if let (Some((receiver, position, _)), Some(member)) =
            (record.as_ref(), record_member.as_ref())
        {
            self.record_requirement(*receiver, *position, member, &value_arguments)?
        } else if let Some((supplier, required)) = evidence {
            // The law's type parameters and its sibling comparison belong to
            // this application of this evidence binder.
            let mut supplied = Vec::new();
            for parameter in typed.trait_type_parameters(required.application.declaration) {
                if parameter.kind == crate::source_state::data::TypeParameterKind::Type {
                    let reference = required
                        .application
                        .parameter_argument(typed, parameter.symbol);
                    supplied.push((parameter.symbol, self.value_type(id, reference)?));
                }
            }
            let enclosing = self.scope.len();
            self.scope.extend(supplied);
            let previous = self.clause_supplier.replace(supplier);
            let callee = self.binder_requirement(target, requirement, &value_arguments);
            self.clause_supplier = previous;
            self.scope.truncate(enclosing);
            callee?
        } else if self
            .typed
            .retained_static_machine_contract(target)
            .is_some()
        {
            if supplied_types.is_empty() {
                self.binder_requirement(target, requirement, &value_arguments)?
            } else {
                let next_source = self.extended_source_scope(supplied_type_sources);
                let outer_source = std::mem::replace(&mut self.source_scope, next_source);
                let enclosing = self.scope.len();
                self.scope.extend(supplied_types);
                let callee = self.binder_requirement(target, requirement, &value_arguments);
                self.scope.truncate(enclosing);
                self.source_scope = outer_source;
                callee?
            }
        } else {
            self.requirement(requirement, &value_arguments)?
        };
        let position = {
            let mut parameter = receiver.unwrap_or(target);
            while parameter.is_valid() && self.static_parameter_position(owner, parameter).is_none()
            {
                parameter = self.typed.symbols.get(parameter).parent;
            }
            parameter
                .is_valid()
                .then(|| self.static_reach_parameter(id, parameter, callee))
                .transpose()?
        };
        let enclosing_operands = if let Some((receiver, _, _)) = record.as_ref()
            && let Some(view_owner) = self
                .record_parameter(*receiver)
                .map(|binding| binding.account.owner)
        {
            let mut operands = Vec::new();
            for parameter in self.typed.declaration_type_parameters(view_owner) {
                let (crate::source_state::data::TypeParameterKind::Const { .. }
                | crate::source_state::data::TypeParameterKind::Value { .. }) = parameter.kind
                else {
                    continue;
                };
                let named_by_arguments = self.const_scope.iter().any(|input| {
                    input.symbol == parameter.symbol
                        && value_arguments
                            .iter()
                            .any(|argument| argument.any_value_id(|value| value == input.value))
                });
                if self.record_parameter(parameter.symbol).is_some()
                    || (!self.binder_application_names(view_owner, *receiver, parameter.symbol)
                        && !named_by_arguments)
                {
                    continue;
                }
                let slot = slots
                    .iter()
                    .position(|slot| slot.symbol == parameter.symbol)
                    .ok_or_else(|| unserved("const record call lost its enclosing const slot"))?;
                operands.push(Expression {
                    call_context: None,
                    kind: ExpressionKind::Slot(slot),
                    result: Some(slots[slot].value_type),
                    source,
                });
            }
            operands
        } else if record.is_none()
            && evidence_free
            && self
                .typed
                .retained_static_machine_contract(target)
                .is_some()
        {
            // A callback binder sized by its owner's `const` binder
            // (`CountedCallback<Count>`) reads that binder as an input after
            // its own (`callable_signature`), so the call forwards it.
            let view_owner = self.typed.symbols.get(target).parent;
            let mut operands = Vec::new();
            for parameter in self.typed.declaration_type_parameters(view_owner) {
                let (crate::source_state::data::TypeParameterKind::Const { .. }
                | crate::source_state::data::TypeParameterKind::Value { .. }) = parameter.kind
                else {
                    continue;
                };
                if !self
                    .const_scope
                    .iter()
                    .any(|binding| binding.symbol == parameter.symbol)
                {
                    continue;
                }
                let Some(slot) = slots
                    .iter()
                    .position(|slot| slot.symbol == parameter.symbol)
                else {
                    continue;
                };
                operands.push(Expression {
                    call_context: None,
                    kind: ExpressionKind::Slot(slot),
                    result: Some(slots[slot].value_type),
                    source,
                });
            }
            operands
        } else {
            Vec::new()
        };
        let mut call = if enclosing_operands.is_empty() {
            self.call_of(id, slots, (callee.into(), None), arguments, source, None)?
        } else {
            self.call_of_values(
                id,
                slots,
                (callee.into(), None),
                arguments,
                source,
                None,
                &enclosing_operands,
                &[],
                &[],
            )?
        };
        if let Some(position) = position {
            let ExpressionKind::Call {
                static_reach_binding,
                ..
            } = &mut call.kind
            else {
                return Err(unserved("abstract callback lost its exact invocation"));
            };
            *static_reach_binding = Some(position);
        }
        Ok(Some(call))
    }

    /// Read the explicit type and scalar arguments supplied to a call through a
    /// generic callable parameter (`V::<u32>(a)`), keeping the callable's own
    /// binders distinct from any enclosing declaration binders.
    pub(super) fn callable_parameter_arguments(
        &mut self,
        id: MachineId,
        target: SymbolHandle,
        requirement: &crate::source_state::signature::StateSignature,
        application_handle: StaticMachineApplicationHandle,
        authored_arguments: &[StaticMachineArgument],
        source: SourceOrigin,
    ) -> Checked<CallableParameterArguments> {
        use crate::source_state::data::TypeParameterKind;
        use crate::source_state::static_applications::StaticMachineBindingValue;
        let unserved = |what| Err(refuse_at(id, Unserved::Call(what)));
        let parameters = self.typed.state_signature_type_parameters(requirement);
        let table = &self.typed.expression_table;
        if !application_handle.is_valid() {
            return Err(crate::reject(
                id,
                source,
                format!(
                    "call to generic callable `{}` requires {} static argument(s)",
                    self.typed.symbols.name(target),
                    parameters.len(),
                ),
            ));
        }
        if !table.static_machine_application_is_valid(application_handle) {
            return unserved("generic callable call with a stale application");
        }
        let application = table.static_machine_application(application_handle);
        if !application.selected_machine_arguments.is_empty()
            || !application.input_selections.is_empty()
            || !application.lifetime_bindings.is_empty()
            || application.conformance_selection.is_some()
            || application.callable_contract_source.is_valid()
        {
            return unserved("generic callable call with a static application feature");
        }
        let arguments = table.static_machine_application_arguments(application_handle);
        let bindings = table.static_machine_application_bindings(application_handle);
        if !authored_arguments.is_empty() && authored_arguments != arguments {
            return unserved(
                "generic callable call whose static arguments differ from its application",
            );
        }
        if arguments.len() != parameters.len() {
            return Err(crate::reject(
                id,
                source,
                format!(
                    "call to generic callable `{}` requires {} static argument(s) and received {}",
                    self.typed.symbols.name(target),
                    parameters.len(),
                    arguments.len(),
                ),
            ));
        }
        if bindings.len() != parameters.len()
            || application.binding_declaration != requirement.symbol
        {
            return unserved("generic callable call lost its prepared static bindings");
        }
        let mut supplied_types = Vec::new();
        let mut supplied_type_sources = Vec::new();
        let mut value_arguments = Vec::new();
        for parameter in parameters {
            let mut matching = bindings
                .iter()
                .filter(|binding| binding.parameter == parameter.symbol);
            let (Some(binding), None) = (matching.next(), matching.next()) else {
                return unserved("generic callable call lost a declared binder");
            };
            match (&parameter.kind, &binding.value) {
                (TypeParameterKind::Type, StaticMachineBindingValue::Type(reference)) => {
                    let value_type = self.value_type(id, *reference)?;
                    supplied_types.push((parameter.symbol, value_type));
                    supplied_type_sources.push((parameter.symbol, *reference));
                }
                (
                    TypeParameterKind::Const { type_reference }
                    | TypeParameterKind::Value { type_reference },
                    StaticMachineBindingValue::Const(reference),
                ) => {
                    let scalar_type = self.scalar_type(id, *type_reference)?;
                    let value = self.bound_scalar_value(id, scalar_type, *reference, true)?;
                    value_arguments.push(value);
                }
                _ => {
                    return unserved("generic callable call with unsupported static parameter");
                }
            }
        }
        Ok(CallableParameterArguments {
            types: supplied_types,
            type_sources: supplied_type_sources,
            values: value_arguments,
        })
    }
}
