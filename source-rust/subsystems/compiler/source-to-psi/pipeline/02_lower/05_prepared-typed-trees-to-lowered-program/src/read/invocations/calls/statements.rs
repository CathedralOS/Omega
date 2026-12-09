#![deny(clippy::wildcard_enum_match_arm)]

use super::*;

impl<'t> Program<'t> {
    pub(super) fn read_call_mode(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        call: StaticArgumentCall<'_>,
        source: SourceOrigin,
        expected: Option<ValueType>,
    ) -> Checked<Option<Expression>> {
        // Both typed call nodes carry these fields. Their argument spans belong
        // to different tables and are opened only after validating the mode.
        macro_rules! dispatch {
            ($call:ident) => {
                (
                    $call.runtime_call,
                    $call.target_symbol,
                    &$call.machine_arguments,
                    $call.evidence_arguments.is_empty(),
                    $call.authored_machine_application.is_valid()
                        || $call.installed_interrupt_operation.is_some()
                        || $call.static_requirement_dispatch.is_some()
                        || $call.static_machine_parameter.is_valid(),
                )
            };
        }
        let (runtime, target, machine_arguments, no_evidence, static_dispatch) = match call {
            StaticArgumentCall::Statement(call) => dispatch!(call),
            StaticArgumentCall::Expression(_, call) => dispatch!(call),
        };
        let typed = self.typed;
        let arguments = || match call {
            StaticArgumentCall::Statement(call) => {
                typed.statement_table.expression_handles(call.arguments)
            }
            StaticArgumentCall::Expression(_, call) => {
                typed.expression_table.expression_handles(call.arguments)
            }
        };
        if let Some(runtime) = runtime {
            if target.is_valid() || !machine_arguments.is_empty() || !no_evidence || static_dispatch
            {
                return Err(identity(
                    id,
                    "runtime call with static dispatch or evidence",
                ));
            }
            return self
                .runtime_call(id, slots, runtime, arguments(), source, expected)
                .map(Some);
        }
        self.bound_target(id, target)?;
        if no_evidence
            && !matches!(call, StaticArgumentCall::Expression(_, call) if call.receiver.is_valid())
        {
            return self.mathematical_application(
                id,
                slots,
                target,
                machine_arguments,
                arguments(),
                source,
            );
        }
        Ok(None)
    }

    pub(in crate::read) fn call_statement(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        call: &TableCall,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        let mut read = self.read_call_statement(id, slots, call, source)?;
        crate::lower::operational::retain(&mut read, call.operational_acknowledgement, true);
        Ok(read)
    }

    pub(super) fn read_call_statement(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        call: &TableCall,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        let unserved = |what| Err(refuse_at(id, Unserved::Call(what)));
        if call.target_symbol.is_valid()
            && self
                .typed
                .symbols
                .builtin_function_for_symbol(call.target_symbol)
                == Some(symbols::BuiltinFunction::AddressOf)
            && call.receiver.is_empty()
            && call.evidence_arguments.is_empty()
            && !call.machine_arguments.is_empty()
        {
            if call.machine_arguments.len() == 1 && call.arguments.is_empty() {
                return self.machine_address_query(id, &call.machine_arguments[0], source);
            }
            return Err(crate::reject(
                id,
                source,
                "`address_of` requires either one storage reference or one selected executable machine application",
            ));
        }
        if let Some(read) =
            self.read_call_mode(id, slots, StaticArgumentCall::Statement(call), source, None)?
        {
            return Ok(read);
        }
        if let Some(dispatch) = &call.static_requirement_dispatch {
            return self.requirement_call(
                id,
                slots,
                StaticArgumentCall::Statement(call),
                dispatch,
                source,
            );
        }
        if call.reflected_field_origin.is_some() {
            return Err(identity(
                id,
                "call statement carries a retired reflected field origin",
            ));
        }
        let installed_interrupt = if let Some(request) = &call.installed_interrupt_operation {
            if !self.is_static_interrupt_install(call.target_symbol) {
                return Err(identity(
                    id,
                    "installed interrupt operation targets another callable",
                ));
            }
            if self.checking_generic_entry(id) && request.prepared.is_none() {
                None
            } else {
                Some(self.read_installed_interrupt(id, call.target_symbol, request)?)
            }
        } else {
            None
        };
        let (static_reach_binding, forwarded_binders, named) =
            match self.call_binding(id, slots, StaticArgumentCall::Statement(call), source)? {
                CallBinding::Generic(call) => return Ok(call),
                CallBinding::Closed {
                    reach,
                    forwarded,
                    named,
                } => (reach, forwarded, named),
            };
        // A boundary qualifier names a requirement without supplying a
        // receiver. An actual value outside the argument list is refused.
        let receiver = call.receiver_root_symbol.is_valid()
            || call.receiver_symbol.is_valid()
            || !call.receiver.is_empty();
        let qualified = named.is_some()
            || (call.receiver_root_symbol == call.receiver_symbol
                && call.receiver.len() == 1
                && self.names_requirement(call.target_symbol, call.receiver_symbol));
        if receiver && !qualified {
            return Err(crate::reject(
                id,
                source,
                "receiver expressions are not supported; pass values as explicit arguments",
            ));
        }
        if !call.evidence_arguments.is_empty() {
            return unserved("evidence arguments");
        }
        let arguments = self
            .typed
            .statement_table
            .expression_handles(call.arguments);
        let slot = (call.receiver_root_symbol == call.receiver_symbol
            && call.receiver.len() == 1
            && self.names_requirement(call.target_symbol, call.receiver_symbol))
        .then_some(call.receiver_symbol);
        let mut read = if let Some(selected) = named {
            self.named_call(
                id,
                slots,
                selected,
                StaticArgumentCall::Statement(call),
                (arguments, source, None),
            )
        } else {
            self.call_selected_in_slot(
                id,
                slots,
                slot,
                call.target_symbol,
                arguments,
                source,
                None,
                static_reach_binding,
            )
        }?;
        if let Some(site) = installed_interrupt {
            let ExpressionKind::Call {
                callee:
                    CallTarget::Boundary {
                        installed_interrupt,
                        ..
                    },
                ..
            } = &mut read.kind
            else {
                return Err(identity(
                    id,
                    "installed interrupt operation did not lower to a boundary call",
                ));
            };
            *installed_interrupt = Some(site);
        }
        let read = self.retain_static_reach(id, read, static_reach_binding)?;
        self.retain_forwarded_binders(id, read, forwarded_binders)
    }

    pub(in crate::read) fn call_expression(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        call: &TableCallExpression,
        handle: ExpressionHandle,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        let mut read = self.read_call_expression(id, slots, call, handle, source)?;
        crate::lower::operational::retain(&mut read, call.operational_acknowledgement, false);
        Ok(read)
    }

    pub(super) fn read_call_expression(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        call: &TableCallExpression,
        handle: ExpressionHandle,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        // Taken before anything nested is read, so no argument sees it.
        let expected = self.expected.take();
        // A layout query names no declaration; typing kept its operand.
        if let Some(query) = call.layout_query.as_deref() {
            if matches!(
                query,
                crate::source_state::expression::DataLayoutQueryRequest::LocationAlignment
            ) {
                return self.storage_location(
                    id,
                    slots,
                    call,
                    source,
                    terminal_psi::StorageLocationQuery::Alignment,
                );
            }
            return self.layout_query(id, call, query, source);
        }
        if let Some(request) = &call.native_code_layout {
            return self.native_code_layout_query(id, handle, call, request, expected, source);
        }
        if call.target_symbol.is_valid()
            && self
                .typed
                .symbols
                .builtin_function_for_symbol(call.target_symbol)
                == Some(symbols::BuiltinFunction::AddressOf)
            && !call.receiver.is_valid()
            && call.evidence_arguments.is_empty()
        {
            if call.machine_arguments.is_empty() {
                return self.storage_location(
                    id,
                    slots,
                    call,
                    source,
                    terminal_psi::StorageLocationQuery::Address,
                );
            }
            if call.machine_arguments.len() == 1 && call.arguments.is_empty() {
                return self.machine_address_query(id, &call.machine_arguments[0], source);
            }
            return Err(crate::reject(
                id,
                source,
                "`address_of` requires either one storage reference or one selected executable machine application",
            ));
        }
        if let Some(assembly) = self.assembly_call_expression(id, slots, call, source)? {
            return Ok(assembly);
        }
        if !self.checking_generic_entry(id)
            && let Some(descriptor) =
                self.descriptor_control_call_expression(id, slots, call, source)?
        {
            return Ok(descriptor);
        }
        let unserved = |what| Err(refuse_at(id, Unserved::Call(what)));
        if let Some(read) = self.read_call_mode(
            id,
            slots,
            StaticArgumentCall::Expression(handle, call),
            source,
            expected,
        )? {
            return Ok(read);
        }
        // The integer carrier and bounds queries are answered only through
        // their fields (`carriers`); their placeholder bodies never run.
        if self.is_carrier_query(call) || self.is_bounds_query(call) {
            return Err(crate::reject(
                id,
                source,
                "integer carrier query read as a runtime value",
            ));
        }
        if let Some(description) = self.declaration_query(id, call, expected, source)? {
            return Ok(description);
        }
        if let Some(reference) = self.borrow_factory_call(id, slots, call, source)? {
            return Ok(reference);
        }
        let installed_interrupt = if let Some(request) = &call.installed_interrupt_operation {
            if !self.is_static_interrupt_install(call.target_symbol) {
                return Err(identity(
                    id,
                    "installed interrupt operation targets another callable",
                ));
            }
            if self.checking_generic_entry(id) && request.prepared.is_none() {
                None
            } else {
                Some(self.read_installed_interrupt(id, call.target_symbol, request)?)
            }
        } else {
            None
        };
        if let Some(dispatch) = &call.static_requirement_dispatch {
            return self.requirement_call(
                id,
                slots,
                StaticArgumentCall::Expression(handle, call),
                dispatch,
                source,
            );
        }
        let (static_reach_binding, forwarded_binders, named) = match self.call_binding(
            id,
            slots,
            StaticArgumentCall::Expression(handle, call),
            source,
        )? {
            CallBinding::Generic(call) => return Ok(call),
            CallBinding::Closed {
                reach,
                forwarded,
                named,
            } => (reach, forwarded, named),
        };
        if let Some(operation) = &call.private_layout_operation {
            let symbols = &self.typed.symbols;
            if !symbols.symbols().nodes().is_valid(call.target_symbol)
                || symbols.sealed_intrinsic(symbols.get(call.target_symbol).parent)
                    != Some(
                        language_core::sealed_intrinsics::SealedIntrinsic::PrivateLayoutPlacement,
                    )
            {
                return Err(identity(
                    id,
                    "private placement requires its sealed core machine",
                ));
            }
            if self.publication != terminal_codec::TerminalPublication::LayoutPolicyInvocation {
                let caller = self.machine_symbol(id)?;
                self.exact_toolchain_sources()
                    .map_err(str::to_owned)
                    .and_then(|sources| {
                        self.typed.check_private_callback_placement_owner(
                            &operation.selected_slot,
                            caller,
                            sources,
                        )
                    })
                    .map_err(|reason| {
                        crate::reject(id, source, format!("private callback placement: {reason}"))
                    })?;
            }
        }
        if let Some(request) = &call.quotient_operation {
            return self
                .quotient_operation_call(id, slots, handle, call, request, source, expected);
        }
        if call.layout_query.is_some() || call.native_code_layout.is_some() {
            return Err(identity(id, "compiler operation call"));
        }
        // Qualification names a declaration without supplying an extra
        // runtime argument. Typing owns that distinction for named operators
        // and machines; trait requirements retain their exact owner relation.
        let boundary_slot = if call.receiver.is_valid()
            && let ExpressionNode::Name(path) = self.node(id, call.receiver)?
            && self.names_requirement(call.target_symbol, path.symbol)
        {
            Some(path.symbol)
        } else {
            None
        };
        let qualified = named.is_some()
            || self.typed.call_has_no_runtime_receiver_for_target(call)
            || boundary_slot.is_some();
        let mut abstract_service = None;
        if call.requirement_application.is_valid() && named.is_none() {
            if !self
                .typed
                .expression_table
                .static_machine_application_is_valid(call.authored_machine_application)
            {
                return Err(identity(
                    id,
                    "requirement call has no live supplying application",
                ));
            }
            let lexical_owner = self
                .typed
                .expression_table
                .static_machine_application(call.authored_machine_application)
                .lexical_owner;
            let scope = self
                .typed
                .applied_requirement_scope(lexical_owner, call.requirement_application)
                .ok_or_else(|| identity(id, "requirement call lost its declaring application"))?;
            if (self.rigid || self.alternative.is_some())
                && self.checking_generic_entry(id)
                && self
                    .typed
                    .closed_requirement_application(call.target_symbol)
                    .is_none()
                && !call.build_selection.is_valid()
            {
                self.visible_to(id, call.target_symbol)?;
                abstract_service =
                    Some(self.applied_service_requirement(id, call.target_symbol, &scope)?);
            } else if !self
                .typed
                .requirement_application_matches_contract_scope(call.target_symbol, &scope)
            {
                return Err(identity(
                    id,
                    "requirement call selects another complete trait application",
                ));
            }
        }
        if call.exact_coercion_target.is_valid() {
            return Err(identity(
                id,
                "call expression carries a retired exact coercion target",
            ));
        }
        if call.receiver.is_valid() && !qualified {
            return Err(crate::reject(
                id,
                source,
                "receiver expressions are not supported; pass values as explicit arguments",
            ));
        }
        if !call.evidence_arguments.is_empty() {
            return unserved("evidence arguments");
        }
        let arguments = self
            .typed
            .expression_table
            .expression_handles(call.arguments);
        let mut read = if let Some(header) = abstract_service {
            self.call_requirement_header(id, slots, header, arguments, source, expected)?
        } else if let Some(selected) = named {
            self.named_call(
                id,
                slots,
                selected,
                StaticArgumentCall::Expression(handle, call),
                (arguments, source, expected),
            )?
        } else {
            self.call_selected_in_slot(
                id,
                slots,
                boundary_slot,
                call.target_symbol,
                arguments,
                source,
                expected,
                static_reach_binding,
            )?
        };
        if let Some(site) = installed_interrupt {
            let ExpressionKind::Call {
                callee:
                    CallTarget::Boundary {
                        installed_interrupt,
                        ..
                    },
                ..
            } = &mut read.kind
            else {
                return Err(identity(
                    id,
                    "installed interrupt operation did not lower to a boundary call",
                ));
            };
            *installed_interrupt = Some(site);
        }
        if call.build_selection.is_valid() {
            self.designate(id, call.build_selection, &mut read)?;
        }
        let read = self.retain_static_reach(id, read, static_reach_binding)?;
        self.retain_forwarded_binders(id, read, forwarded_binders)
    }
}
