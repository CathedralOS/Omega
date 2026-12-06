use super::callback_bindings::identity;
use super::*;

impl<'t> Program<'t> {
    /// An applied signature can only describe the call that owns its source operands.
    pub(super) fn owns_call_arguments(
        &self,
        id: MachineId,
        application: StaticMachineApplicationHandle,
        declaration: SymbolHandle,
        arguments: &[StaticMachineArgument],
    ) -> bool {
        let table = &self.typed.expression_table;
        let owner = table.static_machine_application(application);
        let caller = self
            .typed
            .machine_by_symbol(owner.lexical_owner)
            .or_else(|| self.typed.machine_holding_state(owner.lexical_owner));
        caller.is_some_and(|caller| self.symbols.get(id) == Some(&caller.symbol))
            && owner.binding_declaration == declaration
            && (arguments.is_empty()
                || arguments == table.static_machine_application_arguments(application))
    }

    /// The record of a member copy closed at a named call's own arguments.
    pub(super) fn captured_member_closure(
        &self,
        closed: SymbolHandle,
    ) -> Option<crate::source_state::CapturedMemberClosure> {
        self.typed
            .captured_machine_applications
            .iter()
            .flat_map(|(_, group)| group.closed_members.iter())
            .find(|closure| closure.closed == closed)
            .copied()
    }

    /// A prepared static tuple binds a type parameter once in this occurrence.
    pub(super) fn bound_type_argument(
        &self,
        application: StaticMachineApplicationHandle,
        parameter: SymbolHandle,
    ) -> Option<TypeReferenceHandle> {
        use crate::source_state::static_applications::StaticMachineBindingValue;
        let bindings = self
            .typed
            .expression_table
            .static_machine_application_bindings(application);
        let mut selected = bindings
            .iter()
            .filter(|binding| binding.parameter == parameter);
        match (selected.next(), selected.next()) {
            (Some(binding), None) => match binding.value {
                StaticMachineBindingValue::Type(reference) => Some(reference),
                _ => None,
            },
            _ => None,
        }
    }

    /// Read a declaration without granting invocation authority. Actual
    /// calls check visibility before using this same retained boundary row.
    pub(in crate::read) fn boundary_declaration(
        &mut self,
        diagnostic: MachineId,
        target: SymbolHandle,
    ) -> Checked<semantic_vocabulary::BoundaryMachineId> {
        self.read_boundary_declaration(diagnostic, target)?
            .map(|(id, _)| id)
            .ok_or_else(|| identity(diagnostic, "target has no exact boundary declaration"))
    }

    /// An authored call has no unspent static application. Stage 04 may
    /// retain the exact application which already selected a closed callee;
    /// otherwise no arguments, bindings or other static features may remain.
    pub(in crate::read) fn applies_nothing(
        &self,
        id: MachineId,
        target: SymbolHandle,
        application: crate::source_state::static_applications::StaticMachineApplicationHandle,
        machine_arguments: &[crate::source_state::expression::StaticMachineArgument],
    ) -> Checked<()> {
        let unserved = |what| Err(refuse_at(id, Unserved::Call(what)));
        let foreign = |what| Err(identity(id, what));
        if !machine_arguments.is_empty() {
            return unserved("static machine arguments");
        }
        if !target.is_valid() {
            return foreign("callee without a declaration symbol");
        }
        // Stage 04 spends a requirement's own static arguments by selecting
        // its closed signature. The application remains as exact source
        // provenance, including equivalent tuples interned to that signature.
        if self.typed.closed_requirement_application(target).is_some() {
            self.typed
                .require_closed_requirement_call_application(target, application)
                .map_err(|reason| identity(id, reason))?;
            return Ok(());
        }
        if self.boundary_application_is_empty(id, target, application)? {
            return Ok(());
        }
        if !application.is_valid() {
            return Ok(());
        }
        // Equal applications may share one generated body. Each caller still
        // owes visibility for its own selections, including a reused instance.
        for argument in self
            .typed
            .expression_table
            .static_machine_application_arguments(application)
        {
            self.static_argument_selections(id, argument)?;
        }
        let application_handle = application;
        let application = self
            .typed
            .expression_table
            .static_machine_application(application_handle);
        // Stage 04 closes a static application by generating the machine it
        // selects: the call then targets that generated machine, whose
        // retained application records the declaration registered. Such a
        // callee has no parameter left to apply (`machine_shape` refuses one
        // that has), so the application's arguments are already spent.
        let generated = self
            .typed
            .executable_callable_template(target)
            .map_err(|what| identity(id, what))?;
        if let Some(generated) = generated
            && self.instantiates_callable(target, application.registration_operation)
            && self.closes_rigid_parameters_only(application.registration_operation)
            && self.closes_rigid_parameters_only(generated)
        {
            return Ok(());
        }
        if !application.arguments.is_empty() || !application.selected_machine_arguments.is_empty() {
            return unserved("static application arguments");
        }
        if !application.input_selections.is_empty() {
            return unserved("static application input selections");
        }
        if !application.bindings.is_empty() {
            return unserved("static application bindings");
        }
        if !application.lifetime_bindings.is_empty() {
            let lifetime_owner = match self.typed.symbols.get(target).kind {
                SymbolKind::State => self.typed.symbols.get(target).parent,
                SymbolKind::Machine => target,
                _ => SymbolHandle::invalid(),
            };
            let lifetime_bindings = self
                .typed
                .expression_table
                .static_machine_application_lifetimes(application_handle);
            let closed_lifetime_only =
                self.typed
                    .machine_by_symbol(lifetime_owner)
                    .is_some_and(|machine| {
                        self.typed.machine_type_parameters(machine).is_empty()
                            && lifetime_bindings.len() == machine.lifetime_parameters.len()
                            && lifetime_bindings
                                .iter()
                                .zip(machine.lifetime_parameters.iter())
                                .all(|(binding, param)| {
                                    binding.parameter.as_str() == param.as_str()
                                        && !binding.argument.as_str().is_empty()
                                })
                    });
            if !closed_lifetime_only {
                return unserved("static application lifetime bindings");
            }
        }
        if application.conformance_selection.is_some() {
            return unserved("static application conformance");
        }
        if application.callable_contract_source.is_valid() {
            return unserved("static application contract source");
        }
        // The registered operation of an ordinary call is the callee: its
        // machine symbol or its one state's symbol (stage 04 records the
        // entry state), or the exact mathematical/builtin declaration the
        // proof reader selected. Other identities remain static or captured.
        let registration = application.registration_operation;
        let owner = if self.typed.trait_machine_signature(target).is_some() {
            target
        } else {
            match self.typed.symbols.get(target).kind {
                SymbolKind::State => self.typed.symbols.get(target).parent,
                SymbolKind::Machine
                | SymbolKind::MathematicalDefinition
                | SymbolKind::BuiltinFunction => target,
                other => {
                    return Err(identity(
                        id,
                        format!(
                            "call target has unexpected symbol kind `{}`",
                            symbol_kind(other)
                        ),
                    ));
                }
            }
        };
        // A call through a static evidence binder registers the binder's
        // child, which stands for exactly the requirement the call targets.
        let through_binder = registration.is_valid()
            && self
                .typed
                .evidence_requirement_declaration(registration)
                .ok()
                .flatten()
                .is_some_and(|required| required.symbol == target);
        if registration.is_valid()
            && registration != target
            && registration != owner
            && !through_binder
        {
            let state = self
                .typed
                .machine_by_symbol(owner)
                .and_then(|machine| self.typed.machine_states.span(machine.states))
                .and_then(|states| states.as_array::<1>())
                .map(|[state]| state.symbol);
            if state != Some(registration) {
                let enclosing = self
                    .typed
                    .machine_instantiation(owner)
                    .map_err(|what| identity(id, what))?;
                let caller = self.symbols.get(id).copied();
                let same_application = enclosing.zip(caller).is_some_and(|(selected, caller)| {
                    let authored = self.typed.lifetime_declaration_owner(caller);
                    self.typed
                        .machine_instantiation_path(caller, authored)
                        .is_some_and(|path| {
                            path.iter().any(|frame| {
                                frame.binding_application() == selected.binding_application()
                            })
                        })
                });
                if !self.instantiates_callable(target, registration) {
                    return foreign("static application registers another declaration");
                }
                if !same_application {
                    return foreign("nested call belongs to another enclosing application");
                }
            }
        }
        Ok(())
    }

    /// Read the exact executable selected by an ordinary retained application.
    /// Unspent static arguments stay subject to the ordinary call floor.
    pub(in crate::read) fn ordinary_application_target(
        &self,
        id: MachineId,
        application: crate::source_state::static_applications::StaticMachineApplicationHandle,
    ) -> Checked<SymbolHandle> {
        let table = &self.typed.expression_table;
        if !table.static_machine_application_is_valid(application) {
            return Err(identity(id, "selected ordinary application is absent"));
        }
        let registered = table
            .static_machine_application(application)
            .registration_operation;
        let target = self
            .entered_machine(registered)
            .ok_or_else(|| identity(id, "selected ordinary application has no machine body"))?;
        self.applies_nothing(id, registered, application, &[])?;
        Ok(target)
    }

    /// A finite alternative still checks a generic declaration's body. Its
    /// type bindings happen to be concrete; calls use the same generic
    /// contracts as a form whose binders remain rigid.
    pub(crate) fn checking_generic_entry(&self, id: MachineId) -> bool {
        ((self.rigid || self.alternative.is_some())
            && (id.get() == 1
                || self
                    .symbols
                    .get(id)
                    .and_then(|symbol| self.typed.machine_by_symbol(*symbol))
                    .is_some_and(|machine| {
                        self.generic_parameters(id, machine)
                            .ok()
                            .is_some_and(|parameters| {
                                parameters.iter().any(|parameter| {
                                    self.generic_binders.contains(&parameter.symbol)
                                })
                            })
                            || machine
                                .conformance_bounds
                                .iter()
                                .any(|bound| self.generic_binders.contains(&bound.binder))
                    })))
            || self.applied.binary_search_by_key(&id, |row| row.0).is_ok()
    }

    /// Whether every generic parameter of `declared`, a machine or its entry
    /// state, is an implementation, value or type parameter. Only such a
    /// declaration's generated machines are read. Each is a closed machine:
    /// selecting an implementation changes which machine a call names,
    /// binding a value parameter puts a literal where the body named the
    /// binder, and a type argument puts a concrete type where it named the
    /// parameter. What such a machine still holds that the subset does not
    /// serve (a type equation in a clause, for one) is refused where it is
    /// read.
    pub(super) fn closes_rigid_parameters_only(&self, declared: SymbolHandle) -> bool {
        let owner = match self.typed.symbols.get(declared).kind {
            SymbolKind::State => self.typed.symbols.get(declared).parent,
            _ => declared,
        };
        self.typed.machine_by_symbol(owner).is_some_and(|machine| {
            // An implementation parameter is a conformance bound; where
            // the typed trees also list it as a parameter, its kind says so.
            let parameters = self.typed.machine_type_parameters(machine);
            // Lifetime parameters remain on the shared signature. The
            // ordinary call still matches every argument and result region
            // in `call_of`; they require no further code selection here.
            (!parameters.is_empty() || !machine.conformance_bounds.is_empty())
                && parameters.iter().all(|parameter| {
                    matches!(
                        parameter.kind,
                        crate::source_state::data::TypeParameterKind::Implementation
                            | crate::source_state::data::TypeParameterKind::Const { .. }
                            | crate::source_state::data::TypeParameterKind::Value { .. }
                            | crate::source_state::data::TypeParameterKind::Type
                            | crate::source_state::data::TypeParameterKind::Machine {
                                contract: crate::source_state::data::MachineParameterContract::Structural(
                                    _
                                )
                                    | crate::source_state::data::MachineParameterContract::Nominal { .. },
                            }
                    )
                })
        })
    }

    /// The machine a symbol enters: a machine itself, or the machine whose
    /// one state the symbol is. `None` for anything else, including a state
    /// of a machine with several.
    pub(in crate::read) fn entered_machine(&self, symbol: SymbolHandle) -> Option<SymbolHandle> {
        if !self.typed.symbols.symbols().nodes().is_valid(symbol) {
            return None;
        }
        match self.typed.symbols.get(symbol).kind {
            SymbolKind::Machine => Some(symbol),
            SymbolKind::State => {
                let parent = self.typed.symbols.get(symbol).parent;
                let machine = self.typed.machine_by_symbol(parent)?;
                match self.typed.machine_states.span(machine.states)?.as_array() {
                    Some([state]) if state.symbol == symbol => Some(parent),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// Copied lexical declarations may be applied again at their independent
    /// binders. Authenticate the complete recorded path, including each entry
    /// correspondence, instead of accepting only the immediately preceding copy.
    pub(super) fn instantiates_callable(
        &self,
        selected: SymbolHandle,
        original: SymbolHandle,
    ) -> bool {
        let (Some(instance), Some(template)) = (
            self.entered_machine(selected),
            self.entered_machine(original),
        ) else {
            return false;
        };
        match self.typed.symbols.get(original).kind {
            SymbolKind::Machine => self
                .typed
                .machine_instantiation_path(instance, template)
                .is_some(),
            SymbolKind::State => {
                let entry = if self.typed.symbols.get(selected).kind == SymbolKind::State {
                    Some(selected)
                } else {
                    self.typed
                        .machine_by_symbol(instance)
                        .and_then(|machine| self.typed.machine_states(machine).first())
                        .map(|state| state.symbol)
                };
                entry.is_some_and(|entry| {
                    self.typed
                        .instantiated_machine_state_matches(instance, template, original, entry)
                })
            }
            _ => false,
        }
    }

    /// A boundary trait qualifier identifies its exact requirement; it adds
    /// no receiver or argument (machines.md, "Static declarations and
    /// explicit state"). Ordinary module qualification is already resolved
    /// in the target symbol and does not use this receiver-shaped route.
    pub(in crate::read) fn names_requirement(
        &self,
        target: SymbolHandle,
        qualifier: SymbolHandle,
    ) -> bool {
        self.names_boundary_carrier(target, qualifier)
    }

    /// The checked named row retains its public requirement and exact body
    /// demand. An ordinary selected machine keeps its own contract; the call
    /// separately names the public contract it must establish.
    pub(super) fn named_call_target(
        &self,
        id: MachineId,
        call: StaticArgumentCall<'_>,
        member: ConformanceCallMember<'t>,
    ) -> Checked<NamedCallTarget<'t>> {
        let owner = member.implementation;
        let row = member.row;
        self.visible_to(id, row.requirement)?;
        if call.application().is_valid()
            && self
                .typed
                .expression_table
                .static_machine_application_is_valid(call.application())
            && self
                .typed
                .expression_table
                .static_machine_application(call.application())
                .source_record_receiver
                .is_some()
        {
            let supplying_argument = self
                .typed
                .static_record_source_receiver_argument(call.application())
                .map_err(|reason| identity(id, format!("static record receiver: {reason}")))?
                .and_then(|(_, _, argument)| argument);
            if let Some(argument) = supplying_argument {
                self.static_conformance_selection(id, argument, owner.symbol)?;
            } else {
                self.visible_declaration_to(id, owner.symbol, owner.is_public)?;
            }
        } else {
            self.visible_declaration_to(id, owner.symbol, owner.is_public)?;
        }
        let template = row.realization_machine;
        if owner.type_parameters.is_empty() {
            let body = self.selected_member_instance(id, call, template, row.requirement)?;
            return Ok(NamedCallTarget {
                body: NamedCallBody::Closed(body),
                member,
            });
        }
        let foreign = |what| identity(id, what);
        if !self
            .typed
            .expression_table
            .static_machine_application_is_valid(call.application())
        {
            return Err(foreign("named map call lost its supplied application"));
        }
        let source = self
            .typed
            .expression_table
            .static_machine_application(call.application());
        let source_machine = self
            .typed
            .machine_by_own_or_state_symbol(source.lexical_owner)
            .map(|machine| machine.symbol);
        let caller = self
            .symbols
            .get(id)
            .and_then(|symbol| self.typed.machine_by_own_or_state_symbol(*symbol))
            .ok_or_else(|| foreign("named map call lost its caller"))?
            .symbol;
        if source_machine != Some(caller) {
            return Err(foreign(
                "named application changed its actual calling owner",
            ));
        }
        let written = match call {
            StaticArgumentCall::Expression(_, call) if call.requirement_application.is_valid() => {
                Some(call.requirement_application)
            }
            _ => None,
        };
        let symbolic = match written {
            Some(reference) if self.rigid
                && !crate::source_state::domain::index_argument_is_closed_with_substitutions(self.typed, reference, &[]) => {
                let crate::source_state::types::TypeReferenceNode::Generic { base_symbol, arguments, .. } = self.typed.type_reference_table.type_reference(reference) else {
                    return Err(foreign("symbolic map call lost its constructor"));
                };
                if *base_symbol != owner.symbol {
                    return Err(foreign("symbolic map call changed its constructor"));
                }
                Some(NamedCallBody::SymbolicMap(Some(self.typed.type_reference_table.type_reference_handles(*arguments))))
            }
            None if self.shares_enclosing_map(id, template) => Some(NamedCallBody::SymbolicMap(None)),
            _ => None,
        };
        if let Some(body) = symbolic {
            if self
                .typed
                .trait_definition_by_symbol(row.declaring_trait)
                .is_some_and(|trait_| trait_.is_boundary)
            {
                return Err(terminal_check_tables::Refusal::at(
                    terminal_check_tables::RefusalReason::Violation,
                    id.into(),
                    "a boundary requirement needs its provider slot",
                ));
            }
            return Ok(NamedCallTarget { body, member });
        }
        let missing = || foreign("named map body has no prepared capture");
        let handle = self
            .shared
            .captures
            .get(self.typed, caller, call)
            .map_err(|error| foreign(error.detail()))?
            .ok_or_else(missing)?;
        let group = self.typed.captured_machine_applications.get(handle);
        let capture = group
            .declaration(template)
            .map_err(foreign)?
            .ok_or_else(missing)?;
        if self
            .typed
            .captured_conformance_owner(group, capture)
            .map(|map| map.symbol)
            != Some(owner.symbol)
        {
            return Err(foreign("named member belongs to another implementation"));
        }
        let machine = self.required_machine(id, capture.instance, "captured instance")?;
        let Some([entry]) = self.typed.machine_states(machine).as_array() else {
            return Err(foreign("named capture without one actual entry"));
        };
        if !self.typed.instantiated_machine_state_matches(
            capture.instance,
            template,
            row.realization_state,
            entry.symbol,
        ) {
            return Err(foreign(
                "named capture changed its exact entry correspondence",
            ));
        }
        let expected = match call {
            StaticArgumentCall::Expression(_, written)
                if written.requirement_application.is_valid() =>
            {
                self.typed
                    .named_conformance_capture_key(written)
                    .map_err(foreign)?
                    .and_then(|(supplier, _)| {
                        self.typed
                            .applied_requirement_scope(supplier, written.requirement_application)
                    })
            }
            _ => group.conformance_application.trait_scope.scope(self.typed),
        }
        .and_then(|scope| scope.declaring_scope(self.typed, row.declaring_trait))
        .ok_or_else(|| foreign("named call lost its complete application"))?;
        let actual = self
            .typed
            .machine_conformance_requirement_scope(
                capture.instance,
                row.declaring_trait,
                row.requirement,
            )
            .map_err(foreign)?
            .ok_or_else(|| foreign("named capture lost its owning application"))?;
        if !actual.same_application(self.typed, &expected) {
            return Err(foreign(
                "named capture supplies another requirement application",
            ));
        }
        // The copy keeps the member's own static parameters; stage 04 closed
        // it at this call's own arguments and recorded the closed machine.
        let body = if self
            .typed
            .machine_by_symbol(capture.instance)
            .is_none_or(|copy| self.typed.machine_callable_parameters(copy).is_empty())
        {
            capture.instance
        } else {
            group
                .closed_member(call.application(), capture.instance)
                .ok_or_else(|| {
                    foreign(
                        "named capture with its own static parameters was not closed at the call",
                    )
                })?
        };
        Ok(NamedCallTarget {
            body: NamedCallBody::Closed(body),
            member,
        })
    }

    /// A call is direct only when its authored selection, if recorded,
    /// resolved to exactly the called machine, and its call binding, if
    /// recorded, neither rebinds it nor reaches it through another
    /// declaration. All comparisons are of symbols.
    pub(in crate::read) fn direct_selection(
        &self,
        id: MachineId,
        target: SymbolHandle,
        selection: Option<crate::source_selections::AuthoredDeclarationSelectionOccurrenceId>,
        binding: Option<crate::declaration_selection::ResolvedAuthoredCallBinding>,
    ) -> Checked<()> {
        use crate::declaration_selection::AuthoredDeclarationSelectionTarget;
        let foreign = |what| Err(identity(id, what));
        if !self.typed.symbols.symbols().nodes().is_valid(target) {
            return foreign("callee without a declaration symbol");
        }
        // Admit the selected declaration before interpreting the call's
        // qualifier. A retired data-owned target is invalid source, not an
        // unsupported receiver call. Requirements keep their separate owner.
        if self.typed.symbols.symbols().nodes().is_valid(target)
            && let Some(machine) = self.entered_machine(target)
        {
            self.declaration(id, machine)?;
        }
        // A closed callable targets its retained application while the author
        // still names the declaration. Requirements retain that correspondence
        // in their applied signature; body-bearing machines retain it in their
        // executable application. Neither is established by generated names.
        if selection.is_none()
            && binding.is_none()
            && self.typed.symbols.symbols().nodes().is_valid(target)
            && self.typed.symbols.get(target).kind == SymbolKind::MachineParameter
        {
            return foreign("static call has no authored selection");
        }
        let closed_requirement = self
            .typed
            .closed_requirement_application(target)
            .map(|application| application.template);
        let generated = match closed_requirement {
            Some(template) => Some(template),
            None => self
                .typed
                .executable_callable_template(target)
                .map_err(|what| identity(id, what))?,
        };
        let mathematical_application = self
            .mathematical_definition(target)
            .and_then(|(_, definition)| definition.application.as_ref());
        let mathematical_template =
            mathematical_application.map(|application| application.template);
        // A copied trait clause still selects its authored relation parameter.
        // Its receiving scope must supply exactly the called definition; the
        // parameter's spelling alone does not authorize another callee.
        let supplied_relation = |symbol: SymbolHandle| {
            self.typed.symbols.symbols().nodes().is_valid(symbol)
                && self.typed.symbols.get(symbol).kind == SymbolKind::PropositionParameter
                && self
                    .source_scope
                    .argument_for_parameter(symbol)
                    .and_then(|argument| {
                        argument
                            .scope
                            .supplied_type_reference(self.typed, argument.reference)
                            .ok()
                    })
                    .is_some_and(|argument| {
                        use crate::source_state::types::TypeReferenceNode;
                        match self
                            .typed
                            .type_reference_table
                            .type_reference(argument.reference)
                        {
                            TypeReferenceNode::Named { symbol, .. } => *symbol == target,
                            TypeReferenceNode::Generic {
                                base_symbol,
                                arguments,
                                lifetime_arguments,
                                ..
                            } if lifetime_arguments.is_empty() => mathematical_application
                                .is_some_and(|application| {
                                    let actuals = self
                                        .typed
                                        .type_reference_table
                                        .type_reference_handles(*arguments);
                                    application.template == *base_symbol
                                        && actuals.len() == application.arguments.len()
                                        && actuals.iter().zip(&application.arguments).all(
                                            |(&actual, &selected)| {
                                                let supplied = argument
                                                    .scope
                                                    .type_identity(self.typed, actual);
                                                supplied.is_valid()
                                                    && supplied
                                                        == self
                                                            .source_scope
                                                            .type_identity(self.typed, selected)
                                            },
                                        )
                                }),
                            _ => false,
                        }
                    })
        };
        let names_target = |symbol: SymbolHandle| {
            symbol == target
                || mathematical_template == Some(symbol)
                || closed_requirement == Some(symbol)
                || self.instantiates_callable(target, symbol)
                || supplied_relation(symbol)
        };
        let selects_target = |symbol| {
            names_target(symbol)
                || self.entered_machine(symbol).is_some_and(|selected| {
                    self.entered_machine(target) == Some(selected)
                        // The retained application maps the execution entry
                        // to its exact template entry. The ledger can name
                        // that entry by its machine, as in a transition.
                        || generated.and_then(|template| self.entered_machine(template))
                            == Some(selected)
                })
        };
        // A call through a static evidence binder (`Encode::try_from`) is
        // selected by the binder's child, and calls the requirement that
        // child stands for (`TryFrom::try_from`); the binding names which
        // record supplies it.
        let through_binder = |selected: SymbolHandle| {
            self.typed
                .evidence_requirement_declaration(selected)
                .ok()
                .flatten()
                .is_some_and(|required| required.symbol == target)
        };
        if let Some(occurrence) = selection {
            let Some(selected) = self.typed.authored_declaration_selections().get(occurrence)
            else {
                return foreign("authored selection missing from its ledger");
            };
            match selected.target() {
                AuthoredDeclarationSelectionTarget::Resolved(resolved)
                    if through_binder(resolved.selected_symbol()) => {}
                // The selection names the callee's machine or its one
                // entry state, and so does the call; a call of the machine
                // being read records the two differently.
                AuthoredDeclarationSelectionTarget::Resolved(resolved)
                    if selects_target(resolved.selected_symbol()) => {}
                AuthoredDeclarationSelectionTarget::Resolved(_) => {
                    return foreign("selection resolved to another declaration");
                }
                AuthoredDeclarationSelectionTarget::Intrinsic(_) => {
                    return Err(refuse_at(id, Unserved::Call("intrinsic selection")));
                }
                AuthoredDeclarationSelectionTarget::LateBound(_) => {
                    let mut refusal = refuse_at(id, Unserved::Call("late-bound selection"));
                    refusal.detail.push_str(&format!(
                        " for `{}`",
                        self.typed.symbols.display_path(target, "::")
                    ));
                    return Err(refusal);
                }
            }
        }
        match binding {
            None => Ok(()),
            Some(binding)
                if names_target(binding.selected) && binding.selected == binding.original =>
            {
                Ok(())
            }
            // Copying a lexical declaration rebinds the execution target,
            // while the authored binding keeps its original declaration.
            // The existing application/state correspondence must join them;
            // generated provenance alone is not that association.
            Some(binding)
                if self.instantiates_callable(target, binding.selected)
                    && self.instantiates_callable(binding.selected, binding.original) =>
            {
                Ok(())
            }
            // The binding resolves the binder's child to the requirement it
            // stands for, the call's own target.
            Some(binding) if names_target(binding.selected) && through_binder(binding.original) => {
                Ok(())
            }
            Some(_) => foreign("rebound call"),
        }
    }

    /// A call the typed trees bound to no declaration is refused before
    /// anything asks what its target is: an unbound symbol has no kind,
    /// parent or generated origin to read. Typing leaves such a call unbound
    /// when the callee is chosen from a receiver's type or the name resolves
    /// to nothing.
    pub(in crate::read) fn bound_target(&self, id: MachineId, target: SymbolHandle) -> Checked<()> {
        if target.is_valid() && self.typed.symbols.symbols().nodes().is_valid(target) {
            return Ok(());
        }
        Err(identity(id, "call without a bound target"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::TypedTrees;
    use crate::source_state::expression::StaticMachineArgument;
    use crate::source_symbols::SymbolTableBuilder;
    use semantic_vocabulary::{BoundaryMachineId, CallableContractId, ScalarType};
    use symbols::{SymbolKind, SymbolNameRef};
    use terminal_check_tables::RefusalReason;

    fn machine_id(raw: u64) -> MachineId {
        MachineId::new(raw).expect("nonzero machine id")
    }

    fn unpositioned() -> SourceOrigin {
        SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent)
    }

    #[test]
    fn targets_selection_and_signatures_classify_handoffs_violations_and_features() {
        let mut builder = SymbolTableBuilder::new();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let decls = builder.insert_children(
            root,
            [
                (SymbolKind::Machine, SymbolNameRef::Static("caller")),
                (SymbolKind::MachineParameter, SymbolNameRef::Static("F")),
            ],
        );
        let caller = decls.handle_at(0);
        let callback = decls.handle_at(1);

        let typed = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let mut program = Program::new(&typed, false);
        let id = machine_id(1);

        // Positive: bound_target accepts a valid symbol.
        program
            .bound_target(id, caller)
            .expect("valid target symbol passes");

        // ForeignIdentity: invalid/stale targets, missing boundary/callable signatures, and unmapped selections.
        let invalid_target = program
            .bound_target(id, SymbolHandle::invalid())
            .expect_err("invalid target must be refused as ForeignIdentity");
        assert_eq!(invalid_target.reason, RefusalReason::ForeignIdentity);
        assert_eq!(invalid_target.detail, "call without a bound target");

        let no_boundary = program
            .boundary_declaration(id, caller)
            .expect_err("non-boundary target must be refused as ForeignIdentity");
        assert_eq!(no_boundary.reason, RefusalReason::ForeignIdentity);

        let no_selection = program
            .direct_selection(id, callback, None, None)
            .expect_err("machine parameter without authored selection must be ForeignIdentity");
        assert_eq!(no_selection.reason, RefusalReason::ForeignIdentity);

        let absent_app = program
            .ordinary_application_target(id, StaticMachineApplicationHandle::from_parts(999, 1))
            .expect_err("absent ordinary application must be ForeignIdentity");
        assert_eq!(absent_app.reason, RefusalReason::ForeignIdentity);

        let no_boundary_sig = program
            .source_call_signature(
                id,
                &CallTarget::Boundary {
                    boundary: BoundaryMachineId::new(1).expect("nonzero"),
                    installed_interrupt: None,
                },
                None,
            )
            .expect_err("missing boundary signature must be ForeignIdentity");
        assert_eq!(no_boundary_sig.reason, RefusalReason::ForeignIdentity);

        let no_contract_sig = program
            .source_call_signature(
                id,
                &CallTarget::Selected {
                    callable: Box::new(Expression {
                        call_context: None,
                        kind: ExpressionKind::Boolean(true),
                        result: Some(ValueType::plain(ScalarType::Boolean)),
                        source: unpositioned(),
                    }),
                    contract: CallableContractId::new(1).expect("nonzero"),
                },
                None,
            )
            .expect_err("missing callable contract signature must be ForeignIdentity");
        assert_eq!(no_contract_sig.reason, RefusalReason::ForeignIdentity);

        // ForeignIdentity: designate on an invalid BuildSelection handle.
        let mut non_call = Expression {
            call_context: None,
            kind: ExpressionKind::Boolean(true),
            result: Some(ValueType::plain(ScalarType::Boolean)),
            source: unpositioned(),
        };
        let bad_designate = program
            .designate(id, arena::Handle::invalid(), &mut non_call)
            .expect_err("missing Build selection operands must be ForeignIdentity");
        assert_eq!(bad_designate.reason, RefusalReason::ForeignIdentity);

        // ForeignIdentity: visibility lookup on a declaration absent from tables.
        let no_decl = program
            .visible_to(id, caller)
            .expect_err("unregistered callee must be ForeignIdentity");
        assert_eq!(no_decl.reason, RefusalReason::ForeignIdentity);

        // Violation: wrong argument count in call_with_signature.
        let mut sig = Signature::unread();
        sig.parameters.push(ValueType::plain(ScalarType::Boolean));
        let wrong_arity = program
            .call_with_signature(
                id,
                &[],
                (CallTarget::Machine(id), None),
                sig,
                &[],
                unpositioned(),
                None,
            )
            .expect_err("argument count mismatch must reject as Violation");
        assert_eq!(wrong_arity.reason, RefusalReason::Violation);

        // Retained Unsupported: unspent static machine arguments in applies_nothing.
        let unspent = program
            .applies_nothing(
                id,
                caller,
                StaticMachineApplicationHandle::invalid(),
                &[StaticMachineArgument::default()],
            )
            .expect_err("unspent static machine arguments remain Unsupported");
        assert_eq!(unspent.reason, RefusalReason::Unsupported);
    }
}
