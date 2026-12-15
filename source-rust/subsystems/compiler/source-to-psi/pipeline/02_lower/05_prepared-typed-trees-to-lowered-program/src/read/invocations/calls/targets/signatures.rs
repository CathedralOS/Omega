use super::callback_bindings::identity;
use super::*;

impl<'t> Program<'t> {
    /// Refuses a call from machine `id` to a machine of another package that
    /// is not public. Which package a declaration belongs to is the package
    /// of the source file its symbol was declared in, as for subjects
    /// (`subjects`); a declaration with no source file cannot be placed and
    /// is refused. Resolution supplies identity, not permission: modules.md,
    /// "Visibility" makes independently nameable machines private unless
    /// public, regardless of their qualifier or argument types.
    pub(in crate::read) fn visible_to(&self, id: MachineId, callee: SymbolHandle) -> Checked<()> {
        self.visible_to_from(id, callee, None)
    }

    pub(super) fn visible_to_from(
        &self,
        id: MachineId,
        callee: SymbolHandle,
        selection: Option<AuthoredDeclarationSelection>,
    ) -> Checked<()> {
        // A machine stage 04 generated is called as its authored template,
        // whose visibility it has.
        let declared = crate::template_of(self.typed, callee).unwrap_or(callee);
        let (declaration, is_public) = self
            .typed
            .machine_by_own_or_state_symbol(declared)
            .map(|declaration| (declaration.symbol, declaration.is_public))
            .or_else(|| {
                self.typed
                    .trait_machine_signature(callee)
                    .map(|(owner, _)| (callee, owner.is_public))
            })
            .or_else(|| {
                self.typed
                    .conformance_by_symbol(callee)
                    .map(|declaration| (declaration.symbol, declaration.is_public))
            })
            .ok_or_else(|| identity(id, "target has no callable declaration"))?;
        self.visible_declaration_from(id, declaration, is_public, selection)
    }

    /// Visibility follows the selected public declaration. A named map may
    /// demand its private body, while a direct call still checks the body's
    /// own declaration above.
    pub(in crate::read) fn visible_declaration_to(
        &self,
        id: MachineId,
        callee: SymbolHandle,
        is_public: bool,
    ) -> Checked<()> {
        self.visible_declaration_from(id, callee, is_public, None)
    }

    pub(super) fn visible_declaration_from(
        &self,
        id: MachineId,
        callee: SymbolHandle,
        is_public: bool,
        selection: Option<AuthoredDeclarationSelection>,
    ) -> Checked<()> {
        if is_public {
            return Ok(());
        }
        let violation = |rule| {
            Err(terminal_check_tables::Refusal::at(
                terminal_check_tables::RefusalReason::Violation,
                id.into(),
                rule,
            )
            .with_source_span(selection.map(|selection| selection.source_span())))
        };
        if selection.is_some_and(|selection| {
            selection.exposure() == AuthoredDeclarationSelectionExposure::PublicInterface
        }) {
            return violation("a public interface cannot select a private machine");
        }
        let symbols = &self.typed.symbols;
        // A machine stage 04 generated belongs where its declaration does.
        let package = |symbol: SymbolHandle| {
            let symbol = crate::template_of(self.typed, symbol).unwrap_or(symbol);
            symbol
                .is_valid()
                .then(|| symbols.symbol_provenance_source_span(symbol))
                .flatten()
                .and_then(|span| symbols.source_file(span))
                .map(|file| (file.origin, file.package_identity))
        };
        let caller = match selection {
            Some(selection) => symbols
                .source_file(selection.source_span())
                .map(|file| (file.origin, file.package_identity)),
            None => self.symbols.get(id).copied().and_then(package),
        };
        match (caller, package(callee)) {
            (Some(caller), Some(callee)) if caller == callee => Ok(()),
            (Some(_), Some(_)) => violation("cannot call a private machine of another package"),
            _ => Err(identity(
                id,
                "call between declarations without a source file",
            )),
        }
    }

    /// The call of `callee`, a machine or a requirement already read.
    ///
    /// A callee generic over lifetimes (`machine wrap<'a>(..)`) has a
    /// signature in its own regions; the call instantiates them with the
    /// caller's (`regions`). The region each of the callee's parameters
    /// stands for is taken from `expected`, the type the caller expects of
    /// the result, then from each argument as it is read, and every formal
    /// is read at the regions bound so far, so a literal argument is a value
    /// of the region its formal is at. Once every argument is read, each
    /// must be its formal at the bound regions, and the result is the
    /// callee's at them. A result lifetime no input carries is chosen by
    /// the caller: by the expected type, or else by the result's first use.
    pub(super) fn call_of(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        (callee, required_contract): (CallTarget, Option<semantic_vocabulary::ContractId>),
        arguments: &[ExpressionHandle],
        source: SourceOrigin,
        expected: Option<crate::body::ValueType>,
    ) -> Checked<Expression> {
        self.call_of_values(
            id,
            slots,
            (callee, required_contract),
            arguments,
            source,
            expected,
            &[],
            &[],
            &[],
        )
    }

    /// A requirement header lists the enclosing consts it reads after the
    /// authored arguments. Each operand must name that exact caller binding.
    pub(super) fn call_requirement_header(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        header: MachineId,
        arguments: &[ExpressionHandle],
        source: SourceOrigin,
        expected: Option<ValueType>,
    ) -> Checked<Expression> {
        let context = self
            .machine_context(header)
            .ok_or_else(|| identity(id, "requirement header has no machine context"))?;
        let mut operands = Vec::with_capacity(context.enclosing_inputs.len());
        for symbol in &context.enclosing_inputs {
            let slot = slots
                .iter()
                .position(|slot| slot.symbol == *symbol)
                .ok_or_else(|| identity(id, "requirement has no matching enclosing const input"))?;
            operands.push(Expression {
                call_context: None,
                kind: ExpressionKind::Slot(slot),
                result: Some(slots[slot].value_type),
                source,
            });
        }
        self.call_of_values(
            id,
            slots,
            (header.into(), None),
            arguments,
            source,
            expected,
            &operands,
            &[],
            &[],
        )
    }

    pub(super) fn call_of_values(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        (callee, required_contract): (CallTarget, Option<semantic_vocabulary::ContractId>),
        arguments: &[ExpressionHandle],
        source: SourceOrigin,
        expected: Option<ValueType>,
        const_values: &[Expression],
        const_sources: &[(SymbolHandle, TypeReferenceHandle)],
        record_lifetimes: &[(
            crate::source_state::type_identity::LifetimeParameterIdentity,
            crate::source_state::type_identity::LifetimeParameterIdentity,
        )],
    ) -> Checked<Expression> {
        let signature = self
            .source_call_signature(id, &callee, required_contract)?
            .clone();
        self.call_with_signature_values(
            id,
            slots,
            (callee, required_contract),
            signature,
            arguments,
            source,
            expected,
            const_values,
            const_sources,
            record_lifetimes,
        )
    }

    pub(in crate::read) fn source_call_signature(
        &self,
        id: MachineId,
        callee: &CallTarget,
        required_contract: Option<semantic_vocabulary::ContractId>,
    ) -> Checked<&Signature> {
        if let Some(required) = required_contract {
            let contract =
                terminal_check_tables::row(&self.declarations, required, id, Construct::Machine)?;
            let Some(crate::read::DeclarationSelection { caller, body, .. }) = &contract.selection
            else {
                return Err(identity(
                    id,
                    "selected call has no exact public declaration association",
                ));
            };
            if *caller != id || !matches!(callee, CallTarget::Machine(machine) if machine == body) {
                return Err(identity(
                    id,
                    "selected call changes its public contract body or caller",
                ));
            }
            return Ok(&contract.signature);
        }
        match callee {
            CallTarget::Machine(machine) => {
                terminal_check_tables::row(&self.signatures, *machine, id, Construct::Machine)
            }
            CallTarget::Boundary { boundary, .. } => self
                .boundaries
                .signature(*boundary)
                .ok_or_else(|| identity(id, "boundary has no exact retained signature")),
            CallTarget::Selected { contract, .. } => self
                .callables
                .contracts
                .get(*contract)
                .map(|row| &row.signature)
                .ok_or_else(|| {
                    identity(id, "selected call has no exact retained contract signature")
                }),
        }
    }

    pub(super) fn runtime_call(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        runtime: crate::source_state::callable_values::RuntimeCallBinding,
        arguments: &[ExpressionHandle],
        source: SourceOrigin,
        expected: Option<ValueType>,
    ) -> Checked<Expression> {
        let scalar_type = self.callable_type(id, runtime.contract)?;
        let semantic_vocabulary::ScalarType::Callable(contract) = scalar_type else {
            return Err(identity(id, "runtime call has no callable contract"));
        };
        let callable = self.expression(
            id,
            slots,
            runtime.callee,
            Some(ValueType::plain(scalar_type)),
        )?;
        if callable.result != Some(ValueType::plain(scalar_type)) {
            return Err(crate::reject(
                id,
                source,
                "runtime callee contract differs from the call",
            ));
        }
        let signature = self
            .callables
            .contracts
            .get(contract)
            .ok_or_else(|| identity(id, "runtime callable contract is missing"))?
            .signature
            .clone();
        self.call_with_signature(
            id,
            slots,
            (
                CallTarget::Selected {
                    callable: Box::new(callable),
                    contract,
                },
                None,
            ),
            signature,
            arguments,
            source,
            expected,
        )
    }

    pub(in crate::read) fn call_with_signature(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        (callee, required_contract): (CallTarget, Option<semantic_vocabulary::ContractId>),
        signature: Signature,
        arguments: &[ExpressionHandle],
        source: SourceOrigin,
        expected: Option<ValueType>,
    ) -> Checked<Expression> {
        self.call_with_signature_values(
            id,
            slots,
            (callee, required_contract),
            signature,
            arguments,
            source,
            expected,
            &[],
            &[],
            &[],
        )
    }

    /// The type in a static argument can itself contain named lifetimes.
    /// A specialized signature binds those names at the authored occurrence
    /// before checking the runtime arguments and result.
    pub(super) fn declared_call_regions(
        &self,
        id: MachineId,
        target: SymbolHandle,
        source: SourceOrigin,
    ) -> Checked<(
        Vec<crate::source_state::type_identity::LifetimeParameterIdentity>,
        crate::read::regions::Substitution,
    )> {
        use crate::source_state::{SourceNode, statement::StatementNode};
        let (application, from_callback_parameter) = match source.node().map(|(_, node)| node) {
            Some(SourceNode::Expression(expression))
                if self.typed.expression_table.expression_is_valid(expression) =>
            {
                match self.typed.expression_table.expression(expression) {
                    ExpressionNode::Call(call) => (
                        call.authored_machine_application,
                        call.static_machine_parameter.is_valid(),
                    ),
                    _ => (StaticMachineApplicationHandle::invalid(), false),
                }
            }
            Some(SourceNode::Statement(statement))
                if self.typed.statement_table.statement_is_valid(statement) =>
            {
                match self.typed.statement_table.statement(statement) {
                    StatementNode::Call(call) => (
                        call.authored_machine_application,
                        call.static_machine_parameter.is_valid(),
                    ),
                    StatementNode::Transition(transition) => (
                        StaticMachineApplicationHandle::invalid(),
                        transition.targets().into_iter().any(|target_handle| {
                            matches!(
                                self.typed.statement_table.transition_target(target_handle),
                                crate::source_state::statement::TransitionTargetNode::Named {
                                    static_machine_parameter,
                                    ..
                                } if static_machine_parameter.is_valid()
                            )
                        }),
                    ),
                    _ => (StaticMachineApplicationHandle::invalid(), false),
                }
            }
            _ => (StaticMachineApplicationHandle::invalid(), false),
        };
        let mut free = self.machine_lifetimes(target);
        // When a specialized callback was passed through a static callback
        // parameter (e.g. `Selected(context, item)` rewritten to
        // `pick$specialized(context, item)`), the call site carries no
        // application of its own; leave the callback's type-argument regions
        // free so they unify against the runtime arguments supplied at the call.
        let mut bound: crate::read::regions::Substitution = if from_callback_parameter
            && !application.is_valid()
        {
            Vec::new()
        } else {
            self.typed
                .specialization_type_argument_regions(target, application)
                .map_err(|reason| identity(id, reason))?
                .into_iter()
                .map(|(formal, actual)| (formal, crate::read::regions::Region::Parameter(actual)))
                .collect()
        };
        // A static type argument has already fixed these formals. Runtime
        // operands must have that region, just as for a named parameter.
        free.retain(|parameter| !bound.iter().any(|(fixed, _)| fixed == parameter));
        // A lifetime named directly at the call constrains both the outer
        // loan of a borrowed formal and any occurrence inside its value.
        let table = &self.typed.expression_table;
        if !from_callback_parameter
            && table.static_machine_application_is_valid(application)
            && !table
                .static_machine_application_lifetimes(application)
                .is_empty()
        {
            use crate::source_state::type_identity::lifetime_parameter_identity;
            let caller = table.static_machine_application(application).lexical_owner;
            let written = self
                .typed
                .static_application_lifetimes_for_declaration(application, target)
                .map_err(|detail| crate::reject(id, source, detail))?;
            for binding in written.iter() {
                let formal =
                    lifetime_parameter_identity(self.typed, target, binding.parameter.as_str())
                        .ok_or_else(|| identity(id, "explicit call lifetime lost its formal"))?;
                let actual =
                    lifetime_parameter_identity(self.typed, caller, binding.argument.as_str())
                        .ok_or_else(|| {
                            crate::reject(
                                id,
                                source,
                                "explicit lifetime argument is outside the caller's scope",
                            )
                        })?;
                let region = crate::read::regions::Region::Parameter(actual);
                if let Some((_, prior)) = bound.iter().find(|(parameter, _)| *parameter == formal) {
                    if *prior != region {
                        return Err(crate::reject(
                            id,
                            source,
                            "explicit lifetime differs from the static type argument",
                        ));
                    }
                } else {
                    bound.push((formal, region));
                }
                if !free.contains(&formal) {
                    free.push(formal);
                }
            }
        }
        Ok((free, bound))
    }

    pub(super) fn call_with_signature_values(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        (callee, required_contract): (CallTarget, Option<semantic_vocabulary::ContractId>),
        signature: Signature,
        arguments: &[ExpressionHandle],
        source: SourceOrigin,
        expected: Option<ValueType>,
        const_values: &[Expression],
        const_sources: &[(SymbolHandle, TypeReferenceHandle)],
        record_lifetimes: &[(
            crate::source_state::type_identity::LifetimeParameterIdentity,
            crate::source_state::type_identity::LifetimeParameterIdentity,
        )],
    ) -> Checked<Expression> {
        let (callee_symbol, (free, mut bound)) = if let Some(required) = required_contract {
            let signature = self
                .declarations
                .get(required)
                .map(|contract| contract.source)
                .ok_or_else(|| identity(id, "selected call lost its public requirement"))?;
            (
                signature.symbol,
                self.declared_call_regions(id, signature.symbol, source)?,
            )
        } else {
            match &callee {
                CallTarget::Machine(machine) => {
                    let symbol = self
                        .machine_context(*machine)
                        .and_then(|context| context.signature_lifetimes)
                        .or_else(|| self.symbols.get(*machine).copied())
                        .unwrap_or_else(SymbolHandle::invalid);
                    (symbol, self.declared_call_regions(id, symbol, source)?)
                }
                CallTarget::Boundary { boundary, .. } => {
                    let declaration = self
                        .boundaries
                        .row(*boundary)
                        .ok_or_else(|| identity(id, "boundary lifetime owner is absent"))?
                        .source;
                    (
                        declaration,
                        self.declared_call_regions(id, declaration, source)?,
                    )
                }
                CallTarget::Selected { contract, .. } => {
                    let contract = self
                        .callables
                        .contracts
                        .get(*contract)
                        .ok_or_else(|| identity(id, "callable lifetime contract is absent"))?;
                    (
                        SymbolHandle::invalid(),
                        (contract.lifetimes.clone(), Vec::new()),
                    )
                }
            }
        };
        // A record actual already fixed these callee lifetimes. They stay
        // free, so each runtime argument's region is unified with the one
        // the record fixed.
        for (formal, actual) in record_lifetimes {
            let actual = crate::read::regions::Region::Parameter(*actual);
            match bound.iter().find(|(known, _)| known == formal) {
                Some((_, known)) if !self.same_region(*known, actual) => {
                    return Err(self
                        .fixed_call_lifetime_rejection(id, source, *formal, *known, actual)
                        .unwrap_or_else(|| {
                            crate::reject(id, source, "call that gives one lifetime two regions")
                        }));
                }
                Some(_) => {}
                None if free.contains(formal) => bound.push((*formal, actual)),
                None => {
                    return Err(identity(
                        id,
                        "record actual fixes a lifetime the callee does not declare",
                    ));
                }
            }
        }
        if signature.parameters.len() != arguments.len() + const_values.len() {
            return Err(crate::reject(id, source, "argument count"));
        }
        let formals: Vec<_> = signature
            .parameters
            .iter()
            .enumerate()
            .map(|(position, formal)| {
                (
                    *formal,
                    signature.is_erased(position),
                    signature.borrowed(position).cloned(),
                )
            })
            .collect();
        let declared_result = signature.result;
        if !free.is_empty()
            && let (Some(result), Some(expected)) = (declared_result, expected)
        {
            let pinned: Vec<_> = bound
                .iter()
                .filter_map(|(formal, _)| free.contains(formal).then_some(*formal))
                .collect();
            let site = (!pinned.is_empty()).then_some(crate::read::regions::CallRegionSite {
                origin: source,
                fixed: &pinned,
            });
            self.unify(id, site, &free, result, expected, &mut bound)?;
        }
        // A concrete expected result, static lifetime argument, writable
        // destination (`@mutable`/`@write`), or contravariant callback
        // parameter pins the lifetime to an exact match rather than an
        // intersection (`lifetimes.md`, "Call-site shared-view lifetime
        // intersection").
        let mut fixed: Vec<_> = bound
            .iter()
            .filter_map(|(parameter, region)| {
                (!matches!(
                    self.resolved(*region),
                    crate::read::regions::Region::Variable(_)
                ))
                .then_some(*parameter)
            })
            .collect();
        if !free.is_empty() {
            self.collect_invariant_call_lifetimes(id, callee_symbol, &free, &formals, &mut fixed);
        }
        if let Some(span) = source.span() {
            let requires = match &callee {
                CallTarget::Boundary { boundary, .. } => self
                    .boundaries
                    .row(*boundary)
                    .filter(|row| !row.names.requires.is_empty())
                    .map(|row| (row.names.formals.clone(), row.names.requires.clone())),
                _ => None,
            };
            // A boundary requirement has no `MachineNames` of its own, so
            // the caller records the name it called.
            let typed = self.typed;
            let callee = match &callee {
                CallTarget::Machine(machine) => self.symbols.get(*machine).copied(),
                CallTarget::Boundary { boundary, .. } => {
                    self.boundaries.row(*boundary).map(|row| row.source)
                }
                CallTarget::Selected { .. } => None,
            }
            .filter(|symbol| symbol.is_valid())
            .map(|symbol| typed.symbols.name(symbol));
            if let Some(names) = self.machine_names_mut(id) {
                names
                    .callee_requires
                    .extend(requires.map(|(formals, requires)| (span, formals, requires)));
                names.push_call(
                    span,
                    arguments
                        .iter()
                        .map(|argument| typed.expression_table.display_name(*argument)),
                );
                if let Some(name) = callee {
                    names.push_callee(span, name);
                }
            }
        }
        let total_arguments = arguments.len() + const_values.len();
        let mut read = Vec::with_capacity(total_arguments);
        let mut emitted_results = Vec::with_capacity(total_arguments);
        let mut lenders = Vec::new();
        let mut runtime_actuals = 0usize;
        for (argument, (declared, erased, borrowed)) in arguments.iter().zip(&formals) {
            // An earlier shared operand's inferred lifetime supplies no fixed
            // result type for a nested call. The enclosing call still unifies
            // all actuals after it reads them.
            let formal = if bound.is_empty() {
                let context = self
                    .instantiated_call_type(id, &callee, *declared, const_sources)?
                    .unwrap_or(*declared);
                if free.is_empty() {
                    context
                } else {
                    self.argument_context(context, &free, &bound)
                }
            } else {
                let contextual_bound: Vec<_> = bound
                    .iter()
                    .copied()
                    .filter(|(parameter, region)| {
                        fixed.contains(parameter)
                            || !matches!(
                                self.resolved(*region),
                                crate::read::regions::Region::Parameter(_)
                            )
                    })
                    .collect();
                let substituted = if contextual_bound.is_empty() {
                    *declared
                } else {
                    self.substitute(*declared, &contextual_bound)
                };
                let context = self
                    .instantiated_call_type(id, &callee, substituted, const_sources)?
                    .unwrap_or(substituted);
                if free.is_empty() {
                    context
                } else {
                    self.argument_context(context, &free, &contextual_bound)
                }
            };
            let formal = &formal;
            // The argument for an erased formal is a term, not a
            // computation; the argument for a borrowed formal is a loan of
            // a place.
            // A proof-only theorem's record subjects already name mathematical
            // values. Resolve a constructor field through its typed receiver.
            let proof_subject = *erased
                && self.mathematical
                && formal.scalar().is_none()
                && self
                    .typed
                    .machine_by_symbol(self.machine_symbol(id)?)
                    .is_some_and(|machine| self.in_named_law(machine))
                && match self.node(id, *argument)? {
                    ExpressionNode::Name(_) => true,
                    ExpressionNode::Member(member) => {
                        member.case_variant.is_some()
                            && member.selection.field_symbol().is_valid()
                            && matches!(
                                self.node(id, member.receiver)?,
                                ExpressionNode::Name(_) | ExpressionNode::SavedSubject(_)
                            )
                    }
                    _ => false,
                };
            let (expr, emitted_result) = if *erased && borrowed.is_none() && !proof_subject {
                let expr = if matches!(formal, ValueType::Record(..)) {
                    self.erased_aggregate(id, slots, *argument, *formal)?
                } else {
                    self.erased_term(id, slots, *argument, formal.scalar())?
                };
                let result = expr.result;
                (expr, result)
            } else if let Some(borrowed) = borrowed {
                let (mut lent, lender) = self.lent(id, slots, *argument, borrowed, *formal)?;
                let emitted_result = lent.result;
                lent.result = self.borrowed_argument_type(id, slots, &lent, *formal, borrowed)?;
                // Its position among the runtime actuals, as the invocation
                // row counts them: erased arguments are not actuals.
                if *erased {
                    if let ExpressionKind::Borrow { home, .. } = &mut lent.kind {
                        // The type and lifetime of the source loan still check;
                        // this observation does not take the scalar's address.
                        *home = None;
                    }
                } else {
                    lenders.push((runtime_actuals, lender));
                }
                (lent, emitted_result)
            } else {
                let expr = self.expression(id, slots, *argument, Some(*formal))?;
                let result = expr.result;
                (expr, result)
            };
            if !*erased {
                runtime_actuals += 1;
            }
            if free.is_empty() {
                read.push(expr);
                emitted_results.push(emitted_result);
            } else {
                let at = argument_source(&expr);
                read.push(expr);
                emitted_results.push(emitted_result);
                let site = Some(crate::read::regions::CallRegionSite {
                    origin: at,
                    fixed: &fixed,
                });
                if let Some(borrowed) = borrowed
                    && let Some(Expression {
                        kind: ExpressionKind::Borrow { place, .. },
                        ..
                    }) = read.last()
                {
                    let actual = self.loan_regions(id, slots, place)?;
                    self.unify_regions(id, site, &free, borrowed.regions, actual, &mut bound)?;
                }
                if let Some(actual) = read.last().and_then(|argument| argument.result) {
                    self.unify(id, site, &free, *declared, actual, &mut bound)?;
                }
            }
        }
        read.extend_from_slice(const_values);
        emitted_results.extend(const_values.iter().map(|value| value.result));
        self.check_lent_actuals(id, slots, &read)?;
        if !lenders.is_empty()
            && let Some(span) = source.span()
            && let Some(names) = self.machine_names_mut(id)
        {
            for (position, lender) in lenders {
                names.push_loan(span, position, &lender);
            }
        }
        if formals.len() != read.len() {
            return Err(identity(
                id,
                "argument count changed while reading call arguments",
            ));
        }
        let mut nominal_types = Vec::new();
        let mut structural_ordinal = 0;
        for (((declared, erased, borrowed), actual), emitted_result) in
            formals.iter().zip(&read).zip(&emitted_results)
        {
            let formal = if bound.is_empty() {
                *declared
            } else {
                self.substitute(*declared, &bound)
            };
            let mut nominal_agrees = false;
            let mut nominal_entry = None;
            if !erased && (borrowed.is_some() || matches!(formal, ValueType::Record(..))) {
                if let Some(argument) = self.nominal_call_type(
                    id,
                    &callee,
                    terminal_psi::generic_calls::CallTypePosition::Parameter(structural_ordinal),
                    *emitted_result,
                    formal,
                    const_values,
                    const_sources,
                    slots,
                )? {
                    nominal_agrees = argument.agrees();
                    nominal_entry = Some(argument);
                }
                structural_ordinal += 1;
            }
            let agrees = if borrowed
                .as_ref()
                .is_some_and(|borrowed| borrowed.access != language_core::ReferenceAccess::Shared)
            {
                self.same_type(actual.result, formal)
            } else {
                self.call_argument_agrees(id, actual.result, formal, borrowed.is_none())
            };
            let mut agrees = agrees
                || nominal_agrees
                || self.const_array_argument_agrees(
                    id,
                    &callee,
                    actual.result,
                    formal,
                    const_values,
                    slots,
                );
            if !agrees
                && self.admit_same_family_record_transport_with_substitutions(
                    id,
                    actual.result,
                    formal,
                    const_sources,
                    argument_source(actual),
                )
            {
                if let Some(entry) = nominal_entry.as_mut() {
                    entry.same_family_transport = true;
                }
                agrees = true;
            }
            if let Some(entry) = nominal_entry {
                nominal_types.push(entry);
            }
            if !agrees {
                if borrowed.as_ref().is_some_and(|borrowed| {
                    borrowed.referent == crate::body::BorrowedReferent::Slice
                }) && let ExpressionKind::Borrow { access, place, .. } = &actual.kind
                    && let Some(place_type) = place.result
                    && let Some(rejection) = self.fixed_array_slice_rejection(
                        id,
                        place.source,
                        formal,
                        place_type,
                        Some(*access),
                    )
                {
                    return Err(rejection);
                }
                return Err(self.mistyped(
                    id,
                    argument_source(actual),
                    crate::read::rejections::Destination::Parameter,
                    Some(formal),
                    actual.result,
                    "argument types",
                ));
            }
        }
        // A lifetime the result names and no formal carries is the caller's
        // to choose: lifetimes.md, "Caller-chosen result lifetimes": "A
        // lifetime that a machine binds and no input carries is chosen
        // independently by each caller: the call instantiates it from the
        // result's use". Where the caller expected a type, that type chose
        // it above. Otherwise it is a region the first place the result
        // meets decides, as the region of a local written without a
        // lifetime is. Choosing it promises nothing about the callee: its
        // body is judged against that lifetime as a parameter it knows
        // nothing about, so only a view valid at every choice is returned.
        for parameter in &free {
            let chosen_by_caller = !formals.iter().any(|(formal, _, borrowed)| {
                self.names_any(*formal, &[*parameter])
                    || borrowed.as_ref().is_some_and(|borrowed| {
                        self.regions_name_any(borrowed.regions, &[*parameter])
                    })
            }) && declared_result
                .is_some_and(|result| self.names_any(result, &[*parameter]))
                && !bound.iter().any(|(known, _)| known == parameter);
            if chosen_by_caller {
                let chosen = self.fresh_region();
                bound.push((*parameter, chosen));
            }
        }
        let mut result = if bound.is_empty() {
            declared_result
        } else {
            declared_result.map(|result| self.substitute(result, &bound))
        };
        if let Some(declared) = result
            && let Some(instantiated) =
                self.instantiated_call_type(id, &callee, declared, const_sources)?
        {
            let correspondence = self
                .nominal_call_type(
                    id,
                    &callee,
                    terminal_psi::generic_calls::CallTypePosition::Result,
                    Some(instantiated),
                    declared,
                    const_values,
                    const_sources,
                    slots,
                )?
                .filter(|row| row.agrees())
                .ok_or_else(|| {
                    identity(id, "nominal result lost its complete type correspondence")
                })?;
            nominal_types.push(correspondence);
            result = Some(instantiated);
        }
        // Binding is an invocation relation, even when a recursive call's
        // actual region has the same declaration identity as a free formal.
        // Test missing bindings on the declared result, before substitution.
        if !free.is_empty()
            && let Some(result) = declared_result
        {
            let unbound: Vec<_> = free
                .iter()
                .copied()
                .filter(|parameter| !bound.iter().any(|(known, _)| known == parameter))
                .collect();
            if !unbound.is_empty() && self.names_any(result, &unbound) {
                return Err(crate::reject(
                    id,
                    source,
                    "result lifetime that no argument supplies",
                ));
            }
        }
        if !nominal_types.is_empty() {
            self.nominal_calls
                .push(crate::read::nominal_applications::NominalCallSource {
                    caller: id,
                    source,
                    types: nominal_types,
                });
        }
        Ok(Expression {
            call_context: None,
            kind: ExpressionKind::Call {
                callee,
                required_contract,
                static_reach_binding: None,
                static_reach_arguments: Vec::new(),
                forwarded_binders: Vec::new(),
                proof_arguments: Vec::new(),
                arguments: read,
                designated: None,
            },
            result,
            source,
        })
    }

    pub(super) fn const_array_argument_agrees(
        &self,
        caller: MachineId,
        callee: &CallTarget,
        actual: Option<ValueType>,
        expected: ValueType,
        values: &[Expression],
        slots: &[Slot],
    ) -> bool {
        let CallTarget::Machine(callee) = callee else {
            return false;
        };
        let callee = *callee;
        let (Some(ValueType::Record(actual, aq, ar)), ValueType::Record(expected, eq, er)) =
            (actual, expected)
        else {
            return false;
        };
        if aq != eq || ar != er || values.is_empty() {
            return false;
        }
        // Arguments append scalar consts in signature order. Match an extent
        // to its supplied value through the same formal numbering as the contract.
        let Some(signature) = self.signatures.get(callee) else {
            return false;
        };
        let formals = signature.formal_values();
        let Some(first_const) = formals.len().checked_sub(values.len()) else {
            return false;
        };
        let const_formals = &formals[first_const..];
        self.array_argument_storage_matches(actual, expected, |al, el| {
            if let terminal_psi::ArrayExtent::Parameter { owner, value } = el {
                if *owner != callee {
                    return false;
                }
                let Some(position) = const_formals
                    .iter()
                    .position(|formal| *formal == Some(*value))
                else {
                    return false;
                };
                match (al, values.get(position).map(|value| &value.kind)) {
                    (
                        terminal_psi::ArrayExtent::Parameter { owner, value },
                        Some(ExpressionKind::Slot(slot)),
                    ) if *owner == caller => slots.get(*slot).is_some_and(|slot| {
                        self.const_scope.iter().any(|input| {
                            input.owner == caller
                                && input.value == *value
                                && input.symbol == slot.symbol
                        })
                    }),
                    (
                        terminal_psi::ArrayExtent::Literal(length),
                        Some(ExpressionKind::Integer(semantic_vocabulary::IntegerValue::Unsigned(
                            value,
                        ))),
                    ) => u128::from(*length) == *value,
                    _ => false,
                }
            } else {
                false
            }
        })
    }

    /// Collects every free lifetime parameter of a callee that appears in a
    /// non-covariant position: behind `@mutable` or `@write`, in an invariant
    /// record/opaque position, or in a contravariant callback-parameter
    /// position (either a runtime callable formal or a static machine
    /// parameter). Those lifetimes require exact matching and never shorten to
    /// an intersection (`lifetimes.md`, "Call-site shared-view lifetime
    /// intersection").
    fn collect_invariant_call_lifetimes(
        &self,
        id: MachineId,
        callee_symbol: SymbolHandle,
        free: &[crate::source_state::type_identity::LifetimeParameterIdentity],
        formals: &[(ValueType, bool, Option<crate::body::Borrowed>)],
        fixed: &mut Vec<crate::source_state::type_identity::LifetimeParameterIdentity>,
    ) {
        let record_fixed =
            |fixed: &mut Vec<crate::source_state::type_identity::LifetimeParameterIdentity>,
             region: crate::read::regions::Region| {
                if let crate::read::regions::Region::Parameter(parameter) = region
                    && free.contains(&parameter)
                    && !fixed.contains(&parameter)
                {
                    fixed.push(parameter);
                }
            };
        let mut visited_records = Vec::new();
        for (declared, _, borrowed) in formals {
            if let Some(borrowed) = borrowed
                && borrowed.access != language_core::ReferenceAccess::Shared
            {
                for &region in self
                    .region_tuple(borrowed.regions)
                    .iter()
                    .chain(self.region_tuple(declared.regions()).iter())
                {
                    record_fixed(fixed, region);
                }
            } else if let ValueType::Record(row, _, regions) = *declared {
                let tuple = self.region_tuple(regions);
                let covariant = self.covariant_region_positions(id, row, tuple.len());
                for (&region, is_covariant) in tuple.iter().zip(covariant) {
                    if !is_covariant {
                        record_fixed(fixed, region);
                    }
                }
            }
            self.collect_callable_parameter_lifetimes(*declared, free, fixed, &mut visited_records);
        }
        if callee_symbol.is_valid() {
            let owner = self
                .typed
                .machine_specialization(callee_symbol)
                .map(|specialization| specialization.template)
                .unwrap_or(callee_symbol);
            if let Some(machine) = self.typed.machine_by_symbol(owner) {
                for parameter in self.typed.machine_type_parameters(machine) {
                    let Some(contract) = self
                        .typed
                        .retained_static_machine_contract(parameter.symbol)
                    else {
                        continue;
                    };
                    if let Some(parameters) = self
                        .typed
                        .state_parameters
                        .span(contract.signature().parameters)
                    {
                        for callback_parameter in parameters {
                            self.collect_type_reference_lifetimes(
                                owner,
                                callback_parameter.type_reference,
                                free,
                                fixed,
                            );
                        }
                    }
                }
            }
        }
    }

    fn collect_callable_parameter_lifetimes(
        &self,
        value_type: ValueType,
        free: &[crate::source_state::type_identity::LifetimeParameterIdentity],
        fixed: &mut Vec<crate::source_state::type_identity::LifetimeParameterIdentity>,
        visited_records: &mut Vec<semantic_vocabulary::StructuralTypeId>,
    ) {
        match value_type {
            ValueType::Scalar(semantic_vocabulary::ScalarType::Callable(contract), _) => {
                if let Some(contract) = self.callables.contracts.get(contract) {
                    for &parameter in &contract.signature.parameters {
                        for &region in self.region_tuple(parameter.regions()) {
                            if let crate::read::regions::Region::Parameter(lifetime) = region
                                && free.contains(&lifetime)
                                && !fixed.contains(&lifetime)
                            {
                                fixed.push(lifetime);
                            }
                        }
                    }
                    for borrowed in &contract.signature.borrowed {
                        for &region in self.region_tuple(borrowed.regions) {
                            if let crate::read::regions::Region::Parameter(lifetime) = region
                                && free.contains(&lifetime)
                                && !fixed.contains(&lifetime)
                            {
                                fixed.push(lifetime);
                            }
                        }
                    }
                }
            }
            ValueType::Record(row, _, _) => {
                if visited_records.contains(&row) {
                    return;
                }
                visited_records.push(row);
                if let Some(record) = self.records.get(row) {
                    match &record.shape {
                        crate::body::StorageShape::Record(fields) => {
                            for field in fields {
                                self.collect_callable_parameter_lifetimes(
                                    field.value_type,
                                    free,
                                    fixed,
                                    visited_records,
                                );
                            }
                        }
                        crate::body::StorageShape::Sum(cases) => {
                            for case in cases {
                                for field in &case.fields {
                                    self.collect_callable_parameter_lifetimes(
                                        field.value_type,
                                        free,
                                        fixed,
                                        visited_records,
                                    );
                                }
                            }
                        }
                        crate::body::StorageShape::Reference { referent, .. }
                        | crate::body::StorageShape::ElementView {
                            element: referent, ..
                        }
                        | crate::body::StorageShape::FixedArray {
                            element: referent, ..
                        } => {
                            self.collect_callable_parameter_lifetimes(
                                ValueType::Record(
                                    *referent,
                                    crate::body::Qualification::NONE,
                                    crate::body::Regions::NONE,
                                ),
                                free,
                                fixed,
                                visited_records,
                            );
                        }
                        _ => {}
                    }
                }
                visited_records.pop();
            }
            _ => {}
        }
    }

    fn collect_type_reference_lifetimes(
        &self,
        owner: SymbolHandle,
        reference: TypeReferenceHandle,
        free: &[crate::source_state::type_identity::LifetimeParameterIdentity],
        fixed: &mut Vec<crate::source_state::type_identity::LifetimeParameterIdentity>,
    ) {
        use crate::source_state::types::TypeReferenceNode;

        if !self
            .typed
            .type_reference_table
            .contains_type_reference(reference)
        {
            return;
        }
        let mut record_name = |name: &str| {
            if let Some(lifetime) = crate::source_state::type_identity::lifetime_parameter_identity(
                self.typed, owner, name,
            ) && free.contains(&lifetime)
                && !fixed.contains(&lifetime)
            {
                fixed.push(lifetime);
            }
        };
        match self.typed.type_reference_table.type_reference(reference) {
            TypeReferenceNode::Reference {
                referee, lifetime, ..
            } => {
                if let Some(lifetime) = lifetime {
                    record_name(lifetime.as_str());
                }
                self.collect_type_reference_lifetimes(owner, *referee, free, fixed);
            }
            TypeReferenceNode::Constrained { base_type, .. } => {
                self.collect_type_reference_lifetimes(owner, *base_type, free, fixed);
            }
            TypeReferenceNode::FixedArray { element_type, .. }
            | TypeReferenceNode::Slice { element_type } => {
                self.collect_type_reference_lifetimes(owner, *element_type, free, fixed);
            }
            TypeReferenceNode::Generic {
                lifetime_arguments,
                arguments,
                ..
            } => {
                for lifetime in lifetime_arguments {
                    record_name(lifetime.as_str());
                }
                for &argument in self
                    .typed
                    .type_reference_table
                    .type_reference_handles(*arguments)
                {
                    self.collect_type_reference_lifetimes(owner, argument, free, fixed);
                }
            }
            TypeReferenceNode::Callable { contract } => {
                if self.typed.runtime_callable_contracts.is_valid(*contract) {
                    let declared = self.typed.runtime_callable_contract(*contract);
                    if let Some(parameters) = self
                        .typed
                        .state_parameters
                        .span(declared.signature.parameters)
                    {
                        for parameter in parameters {
                            self.collect_type_reference_lifetimes(
                                owner,
                                parameter.type_reference,
                                free,
                                fixed,
                            );
                        }
                    }
                    if declared.signature.return_type.is_valid() {
                        self.collect_type_reference_lifetimes(
                            owner,
                            declared.signature.return_type,
                            free,
                            fixed,
                        );
                    }
                }
            }
            TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::Named { .. }
            | TypeReferenceNode::Unit => {}
        }
    }
}
