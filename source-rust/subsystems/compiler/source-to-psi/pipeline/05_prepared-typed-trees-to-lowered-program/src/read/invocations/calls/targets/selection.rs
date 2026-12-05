use super::*;

impl<'t> Program<'t> {
    /// Attaches a Build selection's designated operands to the call typing
    /// spelled for it. scoped_execution.md: the operations "themselves run
    /// as admitted Build operations. No product receiver, function body,
    /// initializer, or provider is executed." So the call stays the
    /// ordinary boundary call it is, and the reference to the declarations
    /// it names rides beside it to the operation lowering emits.
    ///
    /// Only an operation of the toolchain's own selection protocol receives
    /// one: the Build host hands the reference to no other callee. Companion
    /// production then authenticates each request's complete application and
    /// physical argument shape against the accepted boundary declaration.
    pub(super) fn designate(
        &mut self,
        id: MachineId,
        selection: arena::Handle<crate::source_state::expression::BuildSelectionCall>,
        read: &mut Expression,
    ) -> Checked<()> {
        let unserved = |what| Err(refuse_at(id, Unserved::Call(what)));
        let Some(request) = self
            .typed
            .expression_table
            .build_selection_request(selection)
        else {
            return unserved("Build selection without its designated operands");
        };
        let ExpressionKind::Call {
            callee: CallTarget::Boundary { boundary, .. },
            ..
        } = &read.kind
        else {
            return unserved("Build selection on a call that is no boundary operation");
        };
        let protocol = self
            .boundaries
            .row(*boundary)
            .and_then(|row| self.typed.trait_machine_signature(row.source))
            .is_some_and(|(owner, _)| {
                crate::source_symbols::is_build_protocol(
                    &self.typed.symbols,
                    owner.symbol,
                    language_core::build_protocol::SELECTION_PROTOCOL,
                )
            });
        if !protocol {
            return unserved("Build selection outside the toolchain's selection protocol");
        }
        // Provider readiness names a boundary trait application. Its host
        // row states that application and the boundaries it covers, so the
        // application is retained as the same service row a call of one of
        // its requirements uses (provider_selection.md, "Build provider
        // readiness"). The route declares boundaries only of traits with no
        // parameters (`boundary`), so an applied requirement stays refused.
        let readiness = match request {
            BuildSelectionRequest::ProviderReadiness(readiness) => Some(readiness.requirement),
            BuildSelectionRequest::Service { requirement, .. } => Some(*requirement),
            BuildSelectionRequest::Entry(_)
            | BuildSelectionRequest::Declaration(_)
            | BuildSelectionRequest::Exclusion(_) => None,
        };
        let readiness = match readiness {
            Some(requirement) => {
                let typed = self.typed;
                let lexical_owner = self.machine_symbol(id)?;
                let scope = typed
                    .build_provider_requirement_scope(requirement, lexical_owner)
                    .map_err(|reason| refuse_at(id, Unserved::Call(reason)))?;
                if matches!(request, BuildSelectionRequest::ProviderReadiness(_))
                    && (!typed.trait_type_parameters(scope.declaration).is_empty()
                        || !scope.declaration.lifetime_parameters.is_empty())
                {
                    return Err(refuse_at(
                        id,
                        Unserved::Call(
                            "Build provider readiness for a requirement applied to arguments",
                        ),
                    ));
                }
                // Build::service and Build::provider_ready only designate a
                // Product service as Build metadata; defer lowering its
                // target-dependent Calling ABI headers to Product compilation.
                let service = self.designated_service(id, scope)?;
                self.awaits(service);
                Some(service)
            }
            None => None,
        };
        let ExpressionKind::Call { designated, .. } = &mut read.kind else {
            return Err(refuse_at(
                id,
                Unserved::Call("Build selection on a call that is no boundary operation"),
            ));
        };
        *designated = Some(crate::body::DesignatedOperands {
            request: selection,
            selecting: id,
            readiness,
        });
        Ok(())
    }

    /// A call through an implementation parameter, `Selected::apply(x)`.
    /// The typed trees record the parameter, the requirement and, once a
    /// static application closed the parameter, the member that realizes
    /// it, each as a symbol.
    ///
    /// In a machine stage 04 generated for an application the call targets
    /// that member and is the direct call of it (generics.md: "Each
    /// invocation of a static callable argument becomes a direct selected
    /// call after specialization"). The selection is recorded so a checker
    /// can join this machine to its generic body.
    pub(super) fn requirement_call(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        call: StaticArgumentCall<'_>,
        dispatch: &crate::source_state::StaticRequirementDispatch,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        let unserved = |what| Err(refuse_at(id, Unserved::Call(what)));
        let (unsupported, target, application_handle, raw_arguments, arguments, binding) =
            match call {
                StaticArgumentCall::Expression(_, call) => (
                    call.runtime_call.is_some()
                        || call.build_selection.is_valid()
                        || call.quotient_operation.is_some()
                        || call.private_layout_operation.is_some()
                        || call.layout_query.is_some()
                        || call.native_code_layout.is_some()
                        || call.installed_interrupt_operation.is_some()
                        || call.receiver.is_valid()
                        || call.requirement_application.is_valid()
                        || call.exact_coercion_target.is_valid()
                        || call.static_machine_parameter.is_valid()
                        || !call.evidence_arguments.is_empty(),
                    call.target_symbol,
                    call.authored_machine_application,
                    call.machine_arguments.as_ref(),
                    self.typed
                        .expression_table
                        .expression_handles(call.arguments),
                    call.authored_call_binding,
                ),
                StaticArgumentCall::Statement(call) => (
                    call.installed_interrupt_operation.is_some()
                        || call.reflected_field_origin.is_some()
                        || call.receiver_root_symbol.is_valid()
                        || call.receiver_symbol.is_valid()
                        || !call.receiver.is_empty()
                        || call.static_machine_parameter.is_valid()
                        || !call.evidence_arguments.is_empty(),
                    call.target_symbol,
                    call.authored_machine_application,
                    call.machine_arguments.as_ref(),
                    self.typed
                        .statement_table
                        .expression_handles(call.arguments),
                    None,
                ),
            };
        if unsupported {
            return unserved("requirement dispatch with another call feature");
        }
        if !dispatch.requirement.is_valid() {
            return unserved("requirement dispatch with no requirement");
        }
        // The member's value parameters, bound by this call's static
        // arguments (`Implementation::value::<7>(x)`).
        let declared =
            self.declared_requirement(id, dispatch.declaring_trait, dispatch.requirement)?;
        let binders = self.requirement_binders(id, declared)?;
        let value_arguments = self.static_value_arguments(
            id,
            &binders,
            dispatch.realization_machine,
            application_handle,
            raw_arguments,
            false,
        )?;
        if !dispatch.evidence_parameter.is_valid() {
            return unserved("static requirement dispatch");
        }
        // An evidence parameter keeps its exact authored child. A named map
        // is authenticated by the same retained application and contract scope.
        if dispatch.evidence_parameter.is_valid() {
            let original = call.registration_operation(self.typed);
            if !self.typed.symbols.symbols().nodes().is_valid(original) {
                return unserved("requirement dispatch lost its original source operation");
            }
            let declared = self
                .typed
                .evidence_requirement_declaration(original)
                .map_err(|reason| {
                    let mut refusal =
                        refuse_at(id, Unserved::Call("implementation parameter requirement"));
                    refusal.detail.push_str(": ");
                    refusal.detail.push_str(&reason);
                    refusal
                })?;
            if self.typed.symbols.get(original).parent != dispatch.evidence_parameter
                || declared.is_none_or(|required| required.symbol != dispatch.requirement)
                || binding.is_some_and(|binding| {
                    binding.selected != binding.original || binding.original != original
                })
            {
                return unserved(
                    "requirement dispatch not bound to its exact parameter requirement",
                );
            }
        }
        if !dispatch.realization_machine.is_valid() {
            return unserved("requirement dispatch with no realization");
        }
        // The call targets the member that realizes the requirement, or,
        // when the call binds value parameters, the machine stage 04
        // generated from that member for them.
        let target = if dispatch.realization_state == target {
            dispatch.realization_machine
        } else if !value_arguments.is_empty()
            && self
                .typed
                .executable_callable_template(target)
                .map_err(|what| refuse_at(id, Unserved::Call(what)))?
                == Some(dispatch.realization_state)
        {
            target
        } else {
            return unserved("requirement dispatch that targets another machine");
        };
        let caller = call.lexical_owner(self.typed);
        if !self.typed.symbols.symbols().nodes().is_valid(caller) {
            return unserved("selected call lost its actual static argument owner");
        }
        let (operand, operand_owner) = self
            .typed
            .selected_implementation_operand(caller, dispatch.evidence_parameter)
            .map_err(|reason| refuse_at(id, Unserved::Call(reason)))?;
        let operand = operand.clone();
        let required_source = self
            .typed
            .source_call_requirement_signature(caller, call)
            .map_err(|reason| {
                let mut refusal = refuse_at(id, Unserved::Call("applied public requirement"));
                refusal.detail.push_str(": ");
                refusal.detail.push_str(&reason);
                refusal
            })?;
        let machine = self.call_target_symbol(id, target)?;
        let callee = self.machine(machine)?;
        self.selected_call(
            id,
            slots,
            (
                callee,
                dispatch.clone(),
                operand,
                operand_owner,
                value_arguments,
                None,
            ),
            required_source,
            (arguments, source, None),
        )
    }

    /// All selected calls use the same public-header, argument and emission
    /// path. The selection describes the choice; normal refinement checking
    /// still owes the body's contract independently.
    pub(super) fn selected_call(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        selection: (
            MachineId,
            crate::source_state::StaticRequirementDispatch,
            crate::source_state::expression::StaticMachineArgument,
            SymbolHandle,
            Vec<semantic_vocabulary::ScalarTerm>,
            Option<terminal_check_tables::program::SelectedStaticRecordOperand>,
        ),
        required_source: &'t crate::source_state::signature::StateSignature,
        (arguments, source, expected): (&[ExpressionHandle], SourceOrigin, Option<ValueType>),
    ) -> Checked<Expression> {
        let (callee, dispatch, operand, operand_owner, value_arguments, static_record) = selection;
        let unserved = |what| Err(refuse_at(id, Unserved::Call(what)));
        let machine = self.machine_symbol(callee)?;
        // The requirement's clauses name rows of the selected body's
        // implementation, such as the `equals` a law is about.
        let implementation = self.typed.owned_conformance_realization(machine);
        let conformance = implementation.map(|(conformance, _)| conformance.symbol);
        let evidence_comparison = implementation.is_some_and(|(conformance, row)| {
            use language_core::sealed_intrinsics::SealedIntrinsic::{
                EqualityEvidence, EqualityProtocol,
            };
            self.typed
                .symbols
                .sealed_intrinsic(conformance.trait_symbol)
                == Some(EqualityEvidence)
                && self.typed.symbols.sealed_intrinsic(row.declaring_trait)
                    == Some(EqualityProtocol)
        });
        let outer = std::mem::replace(&mut self.witness_conformance, conformance);
        let outer_header = std::mem::replace(&mut self.selected_header, true);
        let required = self.requirement_signature(
            id,
            required_source,
            if required_source.type_parameters.is_empty() {
                &[]
            } else {
                &value_arguments
            },
        );
        self.witness_conformance = outer;
        self.selected_header = outer_header;
        let (mut required, _) = required?;
        if evidence_comparison {
            required.termination = crate::body::Termination::Promised;
            required.reaches = crate::Ceiling::Authored(Vec::new());
            required.crashes = crate::body::CrashCeiling::DeclaredNone;
        }
        let supplied = self
            .signatures
            .get(callee)
            .cloned()
            .ok_or_else(|| refuse_at(id, Unserved::Call("selected body has no signature")))?;
        if !self.same_signature(id, &required, &supplied, machine)? {
            return unserved("selected body has another runtime signature");
        }
        if !self.typed.symbols.symbols().nodes().is_valid(operand_owner) {
            return unserved("selected call lost its actual operand supplier");
        }
        let Some(operand_identity) = self
            .typed
            .declared_static_operand_identity(
                crate::source_state::type_identity::DeclaredStaticOperandIdentityRequest {
                    operand:
                        crate::source_state::type_identity::IndexIdentityArgument::StaticArgument(
                            &operand,
                        ),
                    lexical_owner: operand_owner,
                    binders: &[],
                    lifetime_binders: &[],
                    exact_toolchain_sources: self
                        .shared
                        .exact_toolchain_sources(self.typed)
                        .map_err(|reason| crate::read::unavailable(id, reason))?,
                },
            )
            .and_then(|identity| self.typed.type_identity_text(identity))
            .filter(|identity| !identity.is_empty())
        else {
            return unserved("selected call lost its complete implementation operand identity");
        };
        let mut envelope = self.signature_envelope(id, required_source)?;
        if evidence_comparison {
            // The equality evidence bound promises its inherited comparison is
            // total. Carry that guarantee into the selected public call header.
            envelope.termination = terminal_psi::TerminalCallableTermination::Terminates {
                premises: Vec::new(),
            };
        }
        let required_contract = self.declarations.push(crate::read::DeclarationContract {
            signature: required,
            source: required_source,
            envelope,
            selection: Some(crate::read::DeclarationSelection {
                caller: id,
                body: callee,
                dispatch: dispatch.clone(),
                operand,
                owner: operand_owner,
            }),
        });
        let read = self.call_of(
            id,
            slots,
            (callee.into(), Some(required_contract)),
            arguments,
            source,
            expected,
        )?;
        self.selections.push(crate::Selected {
            caller: id,
            required_contract: Some(required_contract),
            source_operand: Some(terminal_check_tables::program::SelectedSourceOperand {
                identity: operand_identity,
                supplier: operand_owner,
                static_record,
            }),
            parameter: dispatch.evidence_parameter,
            declaring_trait: dispatch.declaring_trait,
            requirement: dispatch.requirement,
            implementation: callee,
            value_arguments,
        });
        Ok(read)
    }

    /// Close the authenticated named row through the same selected-call path.
    /// Its public contract does not make the body directly callable.
    pub(super) fn named_call(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        target: NamedCallTarget<'t>,
        call: StaticArgumentCall<'_>,
        (arguments, source, expected): (&[ExpressionHandle], SourceOrigin, Option<ValueType>),
    ) -> Checked<Expression> {
        let NamedCallTarget { body, member } = target;
        let ConformanceCallMember {
            implementation: owner,
            row,
            signature: required,
        } = member;
        // A named conformance may supply a boundary slot, but a call written
        // with that conformance as receiver cannot enter the provider body.
        if row.source.owns_realization()
            && self
                .typed
                .trait_definition_by_symbol(row.declaring_trait)
                .is_some_and(|definition| definition.is_boundary)
        {
            let receiver = match call {
                StaticArgumentCall::Expression(_, call) => self
                    .typed
                    .expression_table
                    .name_path_node(call.receiver)
                    .map(|name| name.symbol),
                StaticArgumentCall::Statement(call) => Some(call.receiver_symbol),
            };
            if receiver == Some(owner.symbol) {
                let symbols = &self.typed.symbols;
                return Err(terminal_check_tables::Refusal::at(
                    terminal_check_tables::RefusalReason::Violation,
                    id.into(),
                    format!(
                        "a boundary conformer is callable only through its provider slot: call `{}` instead of `{}::{}`",
                        symbols.display_path(row.requirement, "::"),
                        symbols.display_path(owner.symbol, "::"),
                        row.requirement_name.as_str(),
                    ),
                ).with_source_span(source.span()));
            }
        }
        let body = match body {
            NamedCallBody::Closed(symbol) => symbol,
            NamedCallBody::SymbolicMap(map_arguments) => {
                // Read the selected member under its public entry, with the exact
                // map arguments supplied by this caller.
                let outer = self.signature_view_owner.replace(row.realization_machine);
                let callee = self.application(
                    id,
                    row.realization_machine,
                    ApplicationTypes::SelectedMap(map_arguments),
                );
                self.signature_view_owner = outer;
                return self.call_of(
                    id,
                    slots,
                    (callee?.into(), None),
                    arguments,
                    source,
                    expected,
                );
            }
        };
        let machine = self.required_machine(id, body, "named call target")?;
        let Some([entry]) = self.typed.machine_states(machine).as_array() else {
            return Err(refuse_at(
                id,
                Unserved::Call("named call lost its actual entry"),
            ));
        };
        let dispatch = crate::source_state::StaticRequirementDispatch {
            evidence_parameter: SymbolHandle::invalid(),
            declaring_trait: row.declaring_trait,
            requirement: row.requirement,
            realization_machine: body,
            realization_state: entry.symbol,
        };
        let lexical_owner = self.machine_symbol(id)?;
        let (operand, supplier) = self
            .typed
            .source_call_selected_operand(lexical_owner, call)
            .map_err(|reason| {
                let mut error = refuse_at(
                    id,
                    Unserved::Call("named call lost its retained source operand"),
                );
                error.detail.push_str(": ");
                error.detail.push_str(&reason);
                error
            })?;
        if operand.symbol != owner.symbol {
            return Err(refuse_at(
                id,
                Unserved::Call("named call selected another source implementation"),
            ));
        }
        let mut operand = operand.into_owned();
        let mut supplier = supplier;
        let static_record = if let Some((actual, actual_supplier, binding)) =
            self.selected_record_operand(id, call, &operand, supplier, required.symbol)?
        {
            operand = actual;
            supplier = actual_supplier;
            Some(binding)
        } else {
            None
        };
        // A member copy closed at this call's own arguments binds the
        // requirement's own value parameters to them, which the witness of
        // that closed copy reads the requirement at.
        let value_arguments = match self.captured_member_closure(body) {
            Some(closure) => {
                let declared =
                    self.declared_requirement(id, row.declaring_trait, row.requirement)?;
                let binders = self.requirement_binders(id, declared)?;
                self.static_value_arguments(
                    id,
                    &binders,
                    closure.instance,
                    closure.closing,
                    &[],
                    false,
                )?
            }
            None => Vec::new(),
        };
        let callee = self.machine(body)?;
        self.selected_call(
            id,
            slots,
            (
                callee,
                dispatch,
                operand,
                supplier,
                value_arguments,
                static_record,
            ),
            required,
            (arguments, source, expected),
        )
    }
}
