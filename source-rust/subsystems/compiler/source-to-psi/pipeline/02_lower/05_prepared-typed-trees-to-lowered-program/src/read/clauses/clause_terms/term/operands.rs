use super::*;

impl Program<'_> {
    /// Both contracts and erased bodies apply the same transparent definition.
    /// Only the written prefix becomes operands. Its remaining type must match
    /// the requested callable exactly, without creating an executable closure.
    pub(in crate::read) fn mathematical_prefix(
        &mut self,
        id: MachineId,
        call: &crate::source_state::expression::TableCallExpression,
        expected: Option<ValueType>,
        origin: SourceOrigin,
    ) -> Checked<Option<Vec<(ExpressionHandle, ValueType)>>> {
        let Some(ValueType::Scalar(ScalarType::Callable(contract), _)) = expected else {
            return Ok(None);
        };
        if !self.mathematical {
            return Ok(None);
        }
        let Some((_, definition)) = self.mathematical_definition(call.target_symbol) else {
            return Ok(None);
        };
        if !matches!(
            definition.body,
            crate::source_state::mathematical::MathematicalBody::Definition(_)
        ) || !definition.binders.is_empty()
            || definition.application.is_some()
        {
            return Ok(None);
        }
        let typed = self.typed;
        let table = &typed.expression_table;
        let unavailable = |what| refuse_at(id, Unserved::Contract(what));
        let identity = |what| crate::publication::identity(id, what);
        let violation = |what: &str| reject(id, origin, what);
        use crate::source_state::mathematical::MathematicalType;
        self.served(id, definition.symbol)?;
        self.visible_declaration_to(id, definition.symbol, definition.is_public)?;
        self.applies_nothing(
            id,
            call.target_symbol,
            call.authored_machine_application,
            &call.machine_arguments,
        )?;
        if call.receiver.is_valid()
            || !call.evidence_arguments.is_empty()
            || call
                .operational_acknowledgement
                .has_waiting_acknowledgement()
            || call.runtime_call.is_some()
        {
            return Err(violation(
                "a mathematical prefix must be a direct mathematical application",
            ));
        }
        let actuals = table.expression_handles(call.arguments);
        let formals = typed.mathematical_parameters(definition.parameters);

        if actuals.len() > formals.len() {
            return Err(violation("too many arguments for a mathematical prefix"));
        }
        let ordinary = |this: &mut Self, ty| {
            let MathematicalType::Ordinary(reference) = typed.mathematical_type(ty) else {
                return Err(unavailable(
                    "dependent mathematical prefix in a callable argument",
                ));
            };
            this.value_type(id, *reference)
        };
        let result = ordinary(self, definition.result)?;
        let domains = formals
            .iter()
            .skip(actuals.len())
            .map(|formal| ordinary(self, formal.ty))
            .collect::<Checked<Vec<_>>>()?;
        let required = &self
            .callables
            .contracts
            .get(contract)
            .ok_or_else(|| identity("mathematical prefix lost its callable contract"))?
            .signature;
        if domains.is_empty() || required.parameters != domains || required.result != Some(result) {
            return Err(violation(
                "mathematical prefix does not match the required function type",
            ));
        }

        formals
            .iter()
            .zip(actuals)
            .map(|(formal, &actual)| Ok((actual, ordinary(self, formal.ty)?)))
            .collect::<Checked<Vec<_>>>()
            .map(Some)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn read_clause_operand(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        expression: ExpressionHandle,
        mut expected: Option<ValueType>,
        values: &mut Vec<ClauseValue>,
        origin: SourceOrigin,
        abstract_application: bool,
        substituted_sibling: bool,
    ) -> Checked<(u32, Option<ValueType>)> {
        let typed = self.typed;
        let table = &typed.expression_table;
        let unavailable = |what| refuse_at(id, Unserved::Contract(what));
        let identity = |what| crate::publication::identity(id, what);
        let violation = |what: &str| reject(id, origin, what);
        let bodyless = match table.expression(expression) {
            ExpressionNode::Call(call)
                if !call.receiver.is_valid() && call.target_symbol.is_valid() =>
            {
                typed
                    .bodyless_machine_signature(call.target_symbol)
                    .map_err(identity)?
            }
            _ => None,
        };
        let operand = match (table.expression(expression), expected) {
            (ExpressionNode::Call(call), _)
                if let Some(prefix) = self.mathematical_prefix(id, call, expected, origin)? =>
            {
                let mut arguments = Vec::with_capacity(prefix.len());
                for (actual, domain) in prefix {
                    arguments.push(
                        self.clause_term(id, scope, actual, ClauseUse::Operand(domain, values))?
                            .operand(id)?,
                    );
                }
                ClauseOperand::Application {
                    declaration: ClauseDeclaration::Source {
                        member: (
                            call.target_symbol.arena_index(),
                            call.target_symbol.generation(),
                        ),
                        supplier: None,
                    },
                    arguments,
                }
            }

            // The value a for-every definition being read binds.
            (ExpressionNode::Name(path), _)
                if !path.static_application.is_valid()
                    && !path.reserved_result_of.is_valid()
                    && table.name_path_members(path.members).len() == 1
                    && let Some((place, value_type)) = self.universal_binder(path.symbol) =>
            {
                if expected.is_some_and(|expected| expected != value_type) {
                    return Err(violation(
                        "for-every binder differs from the written carrier",
                    ));
                }
                expected = Some(value_type);
                ClauseOperand::Input(semantic_vocabulary::StructuralCaseSubject::new(
                    place,
                    Vec::new(),
                ))
            }
            // A machine defined by cases over data that contains itself is
            // a function of the signature. The clause applies it by its
            // declaration; the kernel unfolds it, never this reader.
            (ExpressionNode::Call(call), _)
                if self.mathematical
                    && let Some(target) = self.mathematical_function(call) =>
            {
                let applied = self.open_mathematical_callee(id, expression, call, target)?;
                let (result, parameters) = if let Some(selected) = applied {
                    let selected = self.machine_signature(selected)?;
                    let result = selected
                        .result
                        .ok_or_else(|| identity("mathematical function call has no result"))?;
                    (result, selected.parameters.clone())
                } else {
                    self.machine(target)?;
                    let (_, entry) = self.declaration(id, target)?;
                    let result = self.value_type(id, entry.return_type)?;
                    let parameters = typed
                        .state_parameters
                        .span(entry.parameters)
                        .ok_or_else(|| identity("clause application lost its parameters"))?
                        .iter()
                        .map(|formal| self.value_type(id, formal.type_reference))
                        .collect::<Checked<Vec<_>>>()?;
                    (result, parameters)
                };
                let origin = SourceOrigin::of(table.source_span(expression));
                if expected.is_some_and(|expected| expected != result) {
                    return Err(crate::reject(
                        id,
                        origin,
                        "clause application result type differs from the expected carrier",
                    ));
                }
                expected = Some(result);
                let actuals = table.expression_handles(call.arguments);
                if parameters.len() != actuals.len() {
                    return Err(crate::reject(
                        id,
                        origin,
                        format!(
                            "clause application expects {} argument(s), got {}",
                            parameters.len(),
                            actuals.len()
                        ),
                    ));
                }
                let extra_machine_args = if applied.is_none() {
                    call.machine_arguments.len()
                } else {
                    0
                };
                let mut arguments = Vec::with_capacity(actuals.len() + extra_machine_args);
                // A machine argument is a function passed whole: a
                // machine parameter or a concrete mathematical machine
                // (`machine_argument`). Machine arguments come before
                // the value arguments, as the generic machine's
                // definition takes them.
                if applied.is_none() && !call.machine_arguments.is_empty() {
                    let callee = self.required_machine(id, target, "clause application target")?;
                    let required = self.required_callables(id, callee)?;
                    if required.len() != call.machine_arguments.len() {
                        return Err(crate::reject(
                            id,
                            origin,
                            format!(
                                "generic mathematical machine expects {} machine argument(s), got {}",
                                required.len(),
                                call.machine_arguments.len()
                            ),
                        ));
                    }
                    for (argument, required) in call.machine_arguments.iter().zip(&required) {
                        arguments
                            .push(self.machine_argument(id, argument, required, values, origin)?);
                    }
                }
                for (ty, &actual) in parameters.into_iter().zip(actuals) {
                    arguments.push(
                        self.clause_term(id, scope, actual, ClauseUse::Operand(ty, values))?
                            .operand(id)?,
                    );
                }
                if let Some(selected) = applied {
                    ClauseOperand::MathematicalApplication {
                        machine: selected,
                        arguments,
                    }
                } else {
                    ClauseOperand::Application {
                        declaration: ClauseDeclaration::Source {
                            member: (target.arena_index(), target.generation()),
                            supplier: None,
                        },
                        arguments,
                    }
                }
            }
            // A case of such data is a declaration too: the clause applies
            // it to its fields in declared order.
            (ExpressionNode::StructLiteral(literal), _) if self.mathematical => {
                let symbol = literal
                    .case_symbol
                    .filter(|symbol| symbol.is_valid() && literal.type_symbol.is_valid())
                    .ok_or_else(|| unavailable("clause constructor without a case"))?;
                // A case of generic data is read at the application the
                // literal constructs (`Seq::Empty` as a `Seq<u64>`), not
                // at the declaration it names.
                let application = [
                    literal.application_type,
                    table.constructed_value_type_reference(expression),
                ]
                .into_iter()
                .find(|reference| reference.is_valid());
                let constructed = match application {
                    Some(reference) => self.value_type(id, reference)?,
                    None => self.record(id, literal.type_symbol)?,
                };
                let ValueType::Record(record, ..) = constructed else {
                    return Err(identity("clause constructor of a scalar type"));
                };
                if !self.self_containing.contains(record) {
                    return Err(unavailable("clause constructor of data with storage"));
                }
                if expected.is_some_and(|expected| expected != constructed) {
                    return Err(violation(
                        "clause constructor differs from the written carrier",
                    ));
                }
                expected = Some(constructed);
                let opened = crate::read::authority::Opened::constructing(record);
                let case = self.case_position(id, opened, symbol)?;
                let declared: Vec<ValueType> = self
                    .data_type(id, record)?
                    .cases()
                    .get(case)
                    .ok_or_else(|| identity("clause constructor lost its case"))?
                    .fields
                    .iter()
                    .map(|field| field.value_type)
                    .collect();
                let mut fields = vec![None; declared.len()];
                for authored in typed.expression_table.struct_fields(literal.fields) {
                    let position = match self.member_of(id, opened, authored.field_symbol)? {
                        crate::read::places::Member::Payload { case: owner, field }
                            if owner == case =>
                        {
                            field
                        }
                        _ => {
                            return Err(violation(
                                "clause constructor names a field of another case",
                            ));
                        }
                    };
                    let term = self
                        .clause_term(
                            id,
                            scope,
                            authored.value,
                            ClauseUse::Operand(declared[position], values),
                        )?
                        .operand(id)?;
                    if fields[position].replace(term).is_some() {
                        return Err(violation("clause constructor names a field twice"));
                    }
                }
                ClauseOperand::Application {
                    declaration: ClauseDeclaration::Source {
                        member: (symbol.arena_index(), symbol.generation()),
                        supplier: None,
                    },
                    arguments: fields
                        .into_iter()
                        .collect::<Option<_>>()
                        .ok_or_else(|| violation("clause constructor misses a field"))?,
                }
            }
            // An ordinary machine with a body that returns data is the
            // value its body returns at these arguments, as a scalar
            // call already is (`unfold`): `f(a)` in `Identity::<D>(f(a),
            // f(b))` names what `f` returns for `a`. Its body is read
            // as this operand in the callee's scope, and every input
            // it names is then the caller's argument for that formal.
            (ExpressionNode::Call(call), Some(written))
                if !abstract_application
                    && !substituted_sibling
                    && !self.mathematical
                    && !call.receiver.is_valid()
                    && matches!(written, ValueType::Record(..))
                    && typed.symbols.symbols().nodes().is_valid(call.target_symbol)
                    && matches!(
                        typed.symbols.get(call.target_symbol).kind,
                        SymbolKind::Machine | SymbolKind::State
                    ) =>
            {
                let source = table.source_span(expression);
                let unfolded = self.unfold(
                    id,
                    scope,
                    source,
                    table.expression_handles(call.arguments),
                    call,
                )?;
                let first = values.len();
                let position = self.within_clause_call(
                    id,
                    source,
                    unfolded,
                    false,
                    |program, callee, body, result, actual_places| {
                        if result != written {
                            return Err(crate::reject(
                                id,
                                SourceOrigin::of(source),
                                "clause application result type differs from the expected carrier",
                            ));
                        }
                        let position = match body {
                            Some(body) => program
                                .clause_term(
                                    id,
                                    callee,
                                    body,
                                    ClauseUse::Operand(result, values),
                                )?
                                .operand(id)?,
                            None => {
                                let mut positions = program
                                    .with_value_dispatch(
                                        id,
                                        callee,
                                        callee.owner,
                                        true,
                                        |program, local_scope, expr, _premise| {
                                            program
                                                .clause_term(
                                                    id,
                                                    local_scope,
                                                    expr,
                                                    ClauseUse::Operand(result, values),
                                                )?
                                                .operand(id)
                                        },
                                    )?
                                    .filter(|positions| positions.len() == 1)
                                    .ok_or_else(|| {
                                        unavailable(
                                            "called value machine in a clause is not one expression",
                                        )
                                    })?;
                                positions.pop().expect("single operand arm")
                            }
                        };
                        // The operands the body added name the callee's
                        // formals; the caller's table holds them at the
                        // caller's arguments.
                        let added = values.split_off(first);
                        if added.iter().any(|value| {
                            matches!(value.operand, ClauseOperand::FloatMeaning(_))
                        }) {
                            return Err(unavailable(
                                "called value machine in a clause returns data through a float meaning",
                            ));
                        }
                        let mut rebound = Self::rebind_clause_proposition(
                            id,
                            &Proposition::DeclarationIdentity(
                                semantic_vocabulary::ClauseIdentity {
                                    values: added,
                                    left: 0,
                                    right: 0,
                                },
                            ),
                            actual_places,
                        )?;
                        let Proposition::DeclarationIdentity(rebound) = &mut rebound else {
                            return Err(identity("clause operand lost its Identity table"));
                        };
                        values.extend(std::mem::take(&mut rebound.values));
                        Ok((position, false))
                    },
                )?;
                return Ok((position, expected));
            }
            (ExpressionNode::Call(call), carrier)
                if abstract_application || carrier.is_none_or(|ty| ty.scalar().is_none()) =>
            {
                let mut target = call.target_symbol;
                if !typed.symbols.symbols().nodes().is_valid(target) {
                    return Err(identity("clause application lost its selected declaration"));
                }
                let owner = self.contract_operator_owner(id, scope)?;
                // A member of an implementation names another row by its
                // requirement, such as `equals` in a law of an equality
                // evidence implementation. Typing calls that row's
                // member; the clause names the row, exactly as
                // `Implementation::equals(..)` would.
                let sibling = match &call.static_requirement_dispatch {
                    Some(dispatch) => Some(self.dispatched_row(id, dispatch)?),
                    None => (!call.receiver.is_valid())
                        .then(|| {
                            self.sibling_row(owner, target, call.authored_call_selection)
                                .or_else(|| self.witness_conformance_row(target))
                        })
                        .flatten(),
                };
                if let Some((requirement, _)) = sibling {
                    target = requirement;
                }
                let invocation = self.static_invocation(
                    crate::source_state::references::StaticArgumentCall::Expression(
                        expression, call,
                    ),
                );
                // A copied requirement call keeps its selected row as
                // its dispatch, which `dispatched_row` already read.
                let unsupported = match call.static_requirement_dispatch {
                    Some(_) => {
                        call.runtime_call.is_some()
                            || call.build_selection.is_valid()
                            || call.quotient_operation.is_some()
                            || call.private_layout_operation.is_some()
                            || call.installed_interrupt_operation.is_some()
                            || call.layout_query.is_some()
                            || call.native_code_layout.is_some()
                            || call.requirement_application.is_valid()
                            || call.exact_coercion_target.is_valid()
                            || call.static_machine_parameter.is_valid()
                            || !call.evidence_arguments.is_empty()
                    }
                    None => invocation.unsupported,
                };
                if call
                    .operational_acknowledgement
                    .has_waiting_acknowledgement()
                    || !call.evidence_arguments.is_empty()
                {
                    return Err(violation(
                        "clause application has another dispatch or effect",
                    ));
                }
                if unsupported {
                    return Err(identity(
                        "clause application has another dispatch or effect",
                    ));
                }
                // The author selected the parameter's placeholder, which
                // the dispatch replaced by the row it selects.
                if call.static_requirement_dispatch.is_none() {
                    self.direct_selection(
                        id,
                        target,
                        call.authored_call_selection,
                        call.authored_call_binding,
                    )?;
                }
                let receiver = call
                    .receiver
                    .is_valid()
                    .then(|| table.name_path_node(call.receiver))
                    .flatten()
                    .map(|name| name.symbol);
                if call.receiver.is_valid() && receiver.is_none() {
                    return Err(unavailable(
                        "clause application has no selected static receiver",
                    ));
                }
                let parameter = self.callable_parameter(target);
                let supplier = receiver
                    .or(sibling.map(|(_, conformance)| conformance))
                    .or(self.clause_supplier)
                    .filter(|_| bodyless.is_none() && parameter.is_none());
                let evidence = if let Some(binder) = supplier.filter(|binder| {
                    typed.symbols.get(*binder).kind == SymbolKind::ConformanceParameter
                }) {
                    let lexical = typed.symbols.get(binder).parent;
                    if receiver.is_some() {
                        typed
                            .evidence_bound_requirement(self.machine_symbol(id)?, binder, target)
                            .map_err(|why| crate::read::unavailable(id, why))?
                            .map(|required| (required.signature, required.application))
                    } else {
                        let law = typed
                            .evidence_bound_requirement(lexical, binder, self.machine_symbol(id)?)
                            .map_err(|why| crate::read::unavailable(id, why))?;
                        law.and_then(|law| {
                            let member = typed
                                .closed_requirement_application(target)
                                .map_or(target, |row| row.template);
                            let application = law
                                .application
                                .declaring_scope(typed, typed.symbols.get(member).parent)?;
                            let signature = typed.trait_machine_signature_by_symbol(
                                application.declaration,
                                member,
                            )?;
                            Some((signature, application))
                        })
                    }
                    .ok_or_else(|| unavailable("clause comparison is outside its evidence bound"))
                    .map(Some)?
                } else {
                    None
                };
                let member = bodyless
                    .as_ref()
                    .map(|(machine, _)| *machine)
                    .or_else(|| {
                        evidence.as_ref().map(|(signature, _)| {
                            typed
                                .closed_requirement_application(signature.symbol)
                                .map_or(signature.symbol, |row| row.template)
                        })
                    })
                    .unwrap_or_else(|| {
                        typed
                            .closed_requirement_application(target)
                            .map_or(target, |row| row.template)
                    });
                let realization = supplier
                    .and_then(|supplier| self.closed_conformance_requirement(supplier, target))
                    .transpose()
                    .map_err(unavailable)?;
                let mut inherited = None;
                let signature = if let Some(parameter) = parameter {
                    Some(parameter)
                } else if let Some((_, signature)) = &bodyless {
                    Some(signature)
                } else if let Some(realization) = &realization {
                    Some(realization)
                } else if let Some((signature, application)) = &evidence {
                    inherited = Some(application.clone());
                    Some(*signature)
                } else if let Some(supplier) = supplier {
                    let lexical = typed.symbols.get(supplier).parent;
                    // A law cited through a record of the citing
                    // machine (`Agreement::encode_valid` with `Encode`
                    // for its binder) reads that machine's record in the
                    // machine's own scope.
                    let record_scope = if lexical != owner && self.clause_supplier.is_some() {
                        lexical
                    } else {
                        owner
                    };
                    if receiver.is_some()
                        && typed
                            .static_record_parameter_schema(record_scope, supplier)
                            .map_err(|_| {
                                identity("clause application uses a foreign record")
                            })?
                            .is_none()
                    {
                        return Err(unavailable("clause application has no record in scope"));
                    }
                    typed
                        .static_record_bound_requirement(lexical, supplier, target)
                        .map_err(|_| {
                            identity("clause application lost its applied requirement")
                        })?
                        .map(|required| required.signature)
                } else {
                    let owner = typed
                        .closed_requirement_application(owner)
                        .map_or(owner, |row| row.template);
                    let schema = typed.symbols.get(member).parent;
                    // A law of a trait may name an operation of a trait
                    // it inherits, such as `equals` from `Equatable<T>`
                    // in an equality evidence trait.
                    let declaring = typed.symbols.get(owner).parent;
                    if declaring == schema {
                        typed.trait_definition_by_symbol(schema).and_then(|schema| {
                            typed.trait_machine_signature_by_symbol(schema, target)
                        })
                    } else {
                        // Its signature is the inherited row, read at
                        // the arguments the inheriting trait gives it.
                        let own = typed.trait_definition_by_symbol(declaring).ok_or_else(|| {
                            identity("clause operation has no supplying declaration")
                        })?;
                        inherited = Some(
                            crate::source_state::trait_definition::AppliedTraitScope::abstract_scope(own)
                                .declaring_scope(typed, schema)
                                .ok_or_else(|| {
                                    identity("clause operation has no supplying declaration")
                                })?,
                        );
                        typed.trait_definition_by_symbol(schema).and_then(|schema| {
                            typed.trait_machine_signature_by_symbol(schema, target)
                        })
                    }
                }
                .ok_or_else(|| {
                    identity("clause application has no requirement signature")
                })?;
                let mut envelope = self.static_envelope(id, signature, false)?;
                // A selected member that writes no `reaches` is bounded
                // by its requirement's written ceiling, whose row
                // `closed_conformance_requirement` already carries.
                if realization.is_some()
                    && matches!(
                        envelope.service_reach,
                        crate::callables::static_contracts::SourceServiceCeiling::Open
                    )
                    && crate::publication::reach::has_authored_ceiling(typed, id, target)?
                {
                    envelope.service_reach =
                        crate::callables::static_contracts::SourceServiceCeiling::Closed(
                            crate::read::services::finite_reach(
                                typed,
                                id,
                                signature.service_reach_row,
                            )?,
                        );
                }
                // A machine parameter of a mathematical machine takes
                // and returns data that has no layout, so no machine
                // that fits it runs anywhere: it reaches no service and
                // has no crash route to declare. What it must promise is
                // that it terminates, since a clause gives its call a
                // value.
                let runs = parameter.is_none();
                // A law of an equality evidence trait names the
                // comparison it inherits from `Equatable<T>` before any
                // implementation supplies it. Each satisfier's
                // `equals` is read against these same clauses with its
                // own envelope, so the abstract row needs none here.
                let evidence_law =
                    parameter.is_none() && bodyless.is_none() && realization.is_none() && {
                        use language_core::sealed_intrinsics::SealedIntrinsic::{
                            EqualityEvidence, EqualityProtocol,
                        };
                        let symbols = &typed.symbols;
                        let declaring = typed
                            .closed_requirement_application(owner)
                            .map_or(owner, |row| row.template);
                        let owns_law = supplier.is_none()
                            && symbols.sealed_intrinsic(symbols.get(declaring).parent)
                                == Some(EqualityEvidence);
                        let bound_supplies_law = supplier.is_some_and(|binder| {
                            let from_conformance = evidence.is_some()
                                && typed
                                    .machine_by_symbol(symbols.get(binder).parent)
                                    .is_some_and(|machine| {
                                        machine.conformance_bounds.iter().any(|bound| {
                                            bound.binder == binder
                                                && symbols.sealed_intrinsic(bound.trait_symbol)
                                                    == Some(EqualityEvidence)
                                        })
                                    });
                            let from_static_record = typed
                                .static_record_parameter_schema(symbols.get(binder).parent, binder)
                                .ok()
                                .flatten()
                                .is_some_and(|schema| {
                                    symbols.sealed_intrinsic(schema.declaration.symbol)
                                        == Some(EqualityEvidence)
                                });
                            from_conformance || from_static_record
                        });
                        (owns_law || bound_supplies_law)
                            && symbols.sealed_intrinsic(symbols.get(member).parent)
                                == Some(EqualityProtocol)
                    };
                if call.runtime_call.is_some() || call.build_selection.is_valid() {
                    return Err(identity(
                        "clause application has a runtime or build dispatch",
                    ));
                }
                let Some(contracts) = typed.signature_contracts.span(signature.contracts) else {
                    return Err(identity("clause application lost its signature contracts"));
                };
                if !evidence_law
                    && ((runs
                        && (!matches!(envelope.service_reach, crate::callables::static_contracts::SourceServiceCeiling::Closed(ref row) if row.is_empty())
                            || !envelope.invocations.is_empty()
                            || !signature.contract_axes.declares_no_crash_route()))
                        || !matches!(envelope.termination, terminal_psi::TerminalCallableTermination::Terminates { ref premises } if premises.is_empty())
                        || envelope.suspends
                        || envelope.blocks)
                    // What the operation ensures adds nothing a clause
                    // relies on; a precondition would make it partial.
                    || contracts.iter().any(|contract| {
                        !matches!(
                            contract.kind,
                            crate::source_state::signature::SignatureContractKind::Ensures
                        )
                    })
                {
                    return Err(violation(
                        "clause application needs an unconditional pure and total operation",
                    ));
                }
                if !call.machine_arguments.is_empty() {
                    return Err(unavailable(
                        "clause application needs an unconditional pure and total operation",
                    ));
                }
                let result = self.value_type(id, signature.return_type)?;
                if expected.is_some_and(|expected| expected != result) {
                    return Err(crate::reject(
                        id,
                        origin,
                        "clause application result type differs from the expected carrier",
                    ));
                }
                expected = Some(result);
                let parameters = typed
                    .state_parameters
                    .span(signature.parameters)
                    .ok_or_else(|| identity("clause application lost its parameters"))?;
                let actuals = table.expression_handles(call.arguments);
                if parameters.len() != actuals.len() {
                    return Err(crate::reject(
                        id,
                        origin,
                        format!(
                            "clause application expects {} argument(s), got {}",
                            parameters.len(),
                            actuals.len()
                        ),
                    ));
                }
                let mut arguments = Vec::with_capacity(actuals.len());
                for (formal, &actual) in parameters.iter().zip(actuals) {
                    // A shared borrowed formal (`left: @T`) observes the
                    // lent value, so its operand is that value at `T`.
                    let observed = match typed
                        .type_reference_table
                        .type_reference(formal.type_reference)
                    {
                        crate::source_state::types::TypeReferenceNode::Reference {
                            referee,
                            access: language_core::ReferenceAccess::Shared,
                            ..
                        } if !formal.is_mutable => *referee,
                        crate::source_state::types::TypeReferenceNode::Reference { .. } => {
                            return Err(violation("clause application lends a value for change"));
                        }
                        _ => formal.type_reference,
                    };
                    let observed = inherited
                        .as_ref()
                        .map_or(observed, |scope| scope.argument_reference(typed, observed));
                    let ty = self.value_type(id, observed)?;
                    arguments.push(
                        self.clause_term(id, scope, actual, ClauseUse::Operand(ty, values))?
                            .operand(id)?,
                    );
                }
                let declaration =
                    if let (Some(supplier), Some(realization)) = (supplier, &realization) {
                        self.selected_clause_declaration(id, supplier, member, realization.symbol)?
                    } else {
                        ClauseDeclaration::Source {
                            member: (member.arena_index(), member.generation()),
                            supplier: supplier
                                .map(|symbol| (symbol.arena_index(), symbol.generation())),
                        }
                    };
                if let Some(supplier) = supplier {
                    let callee_symbol = realization
                        .as_ref()
                        .map_or(member, |realization| realization.symbol);
                    let carriers = arguments
                        .iter()
                        .map(|&argument| values.get(argument as usize).map(|value| value.carrier))
                        .collect::<Option<Vec<_>>>()
                        .ok_or_else(|| identity("clause application lost an operand"))?;
                    self.record_applied_operation(
                        id,
                        (supplier, member, callee_symbol),
                        declaration,
                        parameters,
                        &carriers,
                        result,
                    )?;
                }
                ClauseOperand::Application {
                    declaration,
                    arguments,
                }
            }
            // A mathematical function argument is the bound term, or the
            // projection holding it. It has no integer-like scalar read.
            (_, Some(expected))
                if expected.scalar().is_some()
                    && !(self.mathematical
                        && matches!(expected.scalar(), Some(ScalarType::Callable(_)))) =>
            {
                let (term, actual) = self
                    .clause_term(id, scope, expression, ClauseUse::Scalar(expected.scalar()))?
                    .scalar(id)?;
                if expected != actual {
                    return Err(violation(
                        "Identity operand differs from the written carrier",
                    ));
                }
                ClauseOperand::Scalar(term)
            }
            // An index or payload value of a family indexed by data
            // values (`families`): the input that stands for it.
            (ExpressionNode::Name(path), Some(expected))
                if !path.static_application.is_valid()
                    && let Some((_, ty, subject)) = self
                        .data_indices
                        .iter()
                        .find(|(symbol, ..)| *symbol == path.symbol) =>
            {
                if *ty != expected {
                    return Err(violation(
                        "Identity operand differs from the written carrier",
                    ));
                }
                ClauseOperand::Input(subject.clone())
            }
            (ExpressionNode::Name(path), Some(expected))
                if path.reserved_result_of.is_valid()
                    || scope.subject.is_some_and(|subject| {
                        subject.symbol == path.symbol || (self.mathematical && subject.bare_fields)
                    }) =>
            {
                let (root, path, ty) = self
                    .projected(id, scope, expression)?
                    .ok_or_else(|| unavailable("Identity operand has no bound subject"))?;
                if ty != expected {
                    return Err(violation(
                        "Identity subject differs from the written carrier",
                    ));
                }
                ClauseOperand::Input(semantic_vocabulary::StructuralCaseSubject::new(root, path))
            }
            (ExpressionNode::Name(path), Some(expected))
                if !path.static_application.is_valid()
                    && !path.reserved_result_of.is_valid()
                    && table.name_path_members(path.members).len() == 1 =>
            {
                let (position, _) =
                    self.resolve_formal_operand(id, scope, path, expected, false, origin)?;
                if matches!(
                    expected,
                    ValueType::Rigid(_) | ValueType::Scalar(ScalarType::Callable(_), _)
                ) {
                    ClauseOperand::Formal(
                        u32::try_from(position).map_err(|_| identity("formal ordinal overflow"))?,
                    )
                } else {
                    ClauseOperand::Input(semantic_vocabulary::StructuralCaseSubject::new(
                        formal_place(id, scope.slots, position)?,
                        Vec::new(),
                    ))
                }
            }
            // A shared borrow handed to an operation that observes it,
            // as `a == b` lends both operands to the selected `equals`,
            // names the value it observes: a by-value formal itself, or
            // the referent at a borrowed formal's place, read at the
            // clause's point like `$a`.
            (ExpressionNode::Borrow(borrow), Some(expected))
                if !self.mathematical
                    && borrow.access == language_core::ReferenceAccess::Shared =>
            {
                let target = borrow.target;
                if let ExpressionNode::Name(path) = table.expression(target)
                    && !path.static_application.is_valid()
                    && !path.reserved_result_of.is_valid()
                    && table.name_path_members(path.members).len() == 1
                    && scope
                        .slots
                        .iter()
                        .any(|slot| slot.symbol == path.symbol && slot.borrowed.is_some())
                {
                    let (position, _) =
                        self.resolve_formal_operand(id, scope, path, expected, true, origin)?;
                    ClauseOperand::Input(semantic_vocabulary::StructuralCaseSubject::new(
                        formal_place(id, scope.slots, position)?,
                        Vec::new(),
                    ))
                } else {
                    let pos = self
                        .clause_term(id, scope, target, ClauseUse::Operand(expected, values))?
                        .operand(id)?;
                    return Ok((pos, Some(expected)));
                }
            }
            // Explicit dereference (`$a`) of a borrowed structural formal
            // names the referent's value at that formal's place.
            (ExpressionNode::Unary(unary), Some(expected))
                if !self.mathematical
                    && matches!(unary.operator, UnaryOperator::Dereference)
                    && let ExpressionNode::Name(path) = table.expression(unary.operand)
                    && !path.static_application.is_valid()
                    && !path.reserved_result_of.is_valid()
                    && table.name_path_members(path.members).len() == 1 =>
            {
                let (position, _) =
                    self.resolve_formal_operand(id, scope, path, expected, true, origin)?;
                let owner = self.contract_operator_owner(id, scope)?;
                self.complete_anonymous_operators(id, owner, &[expression])?;
                ClauseOperand::Input(semantic_vocabulary::StructuralCaseSubject::new(
                    formal_place(id, scope.slots, position)?,
                    Vec::new(),
                ))
            }
            // A value enters a quotient by `as`: its class is the
            // quotient's declaration applied to it.
            (ExpressionNode::Cast(cast), Some(expected))
                if self.mathematical
                    && let Some(quotient) = self.quotient_of(expected) =>
            {
                let (declaration, carrier) =
                    (quotient.declaration, ValueType::record(quotient.carrier));
                if self.value_type(id, cast.target_type)? != expected {
                    return Err(violation(
                        "Identity operand differs from the written carrier",
                    ));
                }
                let value = self
                    .clause_term(id, scope, cast.value, ClauseUse::Operand(carrier, values))?
                    .operand(id)?;
                ClauseOperand::Application {
                    declaration: ClauseDeclaration::Source {
                        member: (declaration.arena_index(), declaration.generation()),
                        supplier: None,
                    },
                    arguments: vec![value],
                }
            }
            // A field of data that has storage is the input's value at
            // that field path; the checker projects it from the record.
            (ExpressionNode::Member(_), Some(expected)) if !self.mathematical => {
                let (root, mut path, mut ty) = self
                    .read_projection(id, scope, expression, None)?
                    .ok_or_else(|| {
                    unavailable("Identity operand has no term at its written carrier")
                })?;
                // A field holding a shared reference, passed to a
                // borrowed formal, is its referent, as a borrowed formal
                // named bare is: the shared loan keeps the referent fixed.
                if ty != expected
                    && let ValueType::Record(_, _, regions) = ty
                    && let Some(record) = self.opened(id, Some(ty), Access::Read)?
                    && matches!(
                        self.data_type(id, record.record())?.shape,
                        crate::StorageShape::Reference {
                            access: terminal_psi::StructuralAccess::SharedBorrow,
                            ..
                        }
                    )
                {
                    let (referent, inner) =
                        self.through_shared_referent(id, &mut path, record, regions)?;
                    ty = ValueType::Record(referent.record(), Qualification::NONE, inner);
                }
                let path = crate::read::contracts::static_read_path(&path).ok_or_else(|| {
                    unavailable("dynamic selection used as a static structural subject")
                })?;
                if ty != expected {
                    return Err(violation(
                        "Identity operand differs from the written carrier",
                    ));
                }
                ClauseOperand::Input(semantic_vocabulary::StructuralCaseSubject::new(root, path))
            }
            // A data payload of a family's case, in the family's own
            // clause (`self.rest` of a derivation): the input at the
            // case's field, as an integer payload is its scalar there.
            (ExpressionNode::Member(_), Some(expected))
                if self.mathematical
                    && scope.subject.is_some_and(|subject| {
                        matches!(subject.value_type, ValueType::Record(record, ..)
                            if self.families.iter().any(|family| family.record == record))
                    }) =>
            {
                let (root, path, ty) = self.projected(id, scope, expression)?.ok_or_else(|| {
                    unavailable("Identity operand has no term at its written carrier")
                })?;
                if ty != expected {
                    return Err(violation(
                        "Identity operand differs from the written carrier",
                    ));
                }
                ClauseOperand::Input(semantic_vocabulary::StructuralCaseSubject::new(root, path))
            }
            // A field of a value is the field's declaration applied to
            // that value, whatever the value is: a formal, a call or
            // another field.
            (ExpressionNode::Member(member), Some(expected)) if self.mathematical => {
                let selected = member.selection.field_symbol();
                // The field's declaration says whose field it is. A
                // field of a call of a machine parameter has no such
                // selection: the call's declared result is the record,
                // and the field is the one of that name.
                let owner = if selected.is_valid() {
                    typed.symbols.get(selected).parent
                } else {
                    SymbolHandle::invalid()
                };
                // A field of generic data is the same declaration in every
                // application; the receiver's own type says which one.
                let generic = selected.is_valid()
                    && typed
                        .unique_data_definition_by_symbol(owner)
                        .is_some_and(|data| !data.type_parameters.is_empty());
                let receiver = if generic {
                    self.clause_receiver_type(id, scope, member.receiver)?
                        .ok_or_else(|| {
                            unavailable("field of generic data whose receiver has no known type")
                        })?
                } else if selected.is_valid() {
                    self.record(id, owner)?
                } else {
                    match table.expression(member.receiver) {
                        ExpressionNode::Call(call) => {
                            let signature = self
                                .callable_parameter(call.target_symbol)
                                .ok_or_else(|| identity("clause member without a field symbol"))?;
                            self.value_type(id, signature.return_type)?
                        }
                        _ => return Err(identity("clause member without a field symbol")),
                    }
                };
                let opened = self
                    .opened(id, Some(receiver), Access::Read)?
                    .ok_or_else(|| violation("member of something that is not data"))?;
                let (field, position) = if selected.is_valid() {
                    let crate::read::places::Member::Field(position) =
                        self.member_of(id, opened, selected)?
                    else {
                        return Err(violation("clause member of one case of its data"));
                    };
                    (selected, position)
                } else {
                    let position = self
                        .data_type(id, opened.record())?
                        .fields()
                        .iter()
                        .position(|field| field.identity == member.member.as_str())
                        .ok_or_else(|| violation("clause member names no field of its record"))?;
                    let field = terminal_check_tables::row(
                        &self.record_sources,
                        opened.record(),
                        id,
                        Construct::Machine,
                    )?
                    .fields
                    .get(position)
                    .copied()
                    .ok_or_else(|| identity("clause member names no field of its record"))?;
                    (field, position)
                };
                if self.data_type(id, opened.record())?.fields()[position].value_type != expected {
                    return Err(violation(
                        "Identity operand differs from the written carrier",
                    ));
                }
                let value = self
                    .clause_term(
                        id,
                        scope,
                        member.receiver,
                        ClauseUse::Operand(receiver, values),
                    )?
                    .operand(id)?;
                ClauseOperand::Application {
                    declaration: ClauseDeclaration::Source {
                        member: (field.arena_index(), field.generation()),
                        supplier: None,
                    },
                    arguments: vec![value],
                }
            }
            // The class of a value of data that has storage is the
            // quotient's declaration applied to it: an opaque value of
            // the quotient, equal to another class only by what the
            // checker proves (`QuotientSoundness`).
            (ExpressionNode::Cast(cast), Some(expected))
                if !self.mathematical
                    && let Some(quotient) = self.executable_quotient_of(expected) =>
            {
                let (declaration, carrier) = (quotient.declaration, quotient.carrier);
                if self.value_type(id, cast.target_type)? != expected {
                    return Err(violation(
                        "Identity operand differs from the written carrier",
                    ));
                }
                let value = self
                    .clause_term(id, scope, cast.value, ClauseUse::Operand(carrier, values))?
                    .operand(id)?;
                ClauseOperand::Application {
                    declaration: ClauseDeclaration::Source {
                        member: (declaration.arena_index(), declaration.generation()),
                        supplier: None,
                    },
                    arguments: vec![value],
                }
            }
            // A record or case literal of data with storage is that data
            // built from its fields' operands in declared order. Every
            // field is written (no `..`) and none is erased, so the
            // operands determine the whole value.
            (ExpressionNode::StructLiteral(literal), Some(written)) if !self.mathematical => {
                let constructed = [
                    literal.application_type,
                    table.constructed_value_type_reference(expression),
                ]
                .into_iter()
                .find(|reference| reference.is_valid())
                .map(|reference| self.value_type(id, reference))
                .transpose()?
                .unwrap_or(written);
                if constructed != written {
                    return Err(violation(
                        "Identity operand differs from the written carrier",
                    ));
                }
                let ValueType::Record(record, ..) = written else {
                    return Err(violation("clause constructor of a scalar type"));
                };
                if literal.zero_omitted_fields || literal.package.is_some() {
                    return Err(unavailable(
                        "clause constructor with omitted or package-hidden fields",
                    ));
                }
                let data = self.data_type(id, record)?;
                if !self.source(id, record)?.erased.is_empty() {
                    return Err(unavailable("clause constructor of data with erased fields"));
                }
                let opened = crate::read::authority::Opened::constructing(record);
                let (case, case_id, declared): (Option<usize>, Option<_>, Vec<ValueType>) =
                    match literal.case_symbol.filter(|symbol| symbol.is_valid()) {
                        Some(symbol) => {
                            let case = self.case_position(id, opened, symbol)?;
                            let entry = data
                                .cases()
                                .get(case)
                                .ok_or_else(|| identity("clause constructor lost its case"))?;
                            let fields =
                                entry.fields.iter().map(|field| field.value_type).collect();
                            (Some(case), Some(entry.id), fields)
                        }
                        None => (
                            None,
                            None,
                            data.fields().iter().map(|field| field.value_type).collect(),
                        ),
                    };
                let mut fields = vec![None; declared.len()];
                for authored in typed.expression_table.struct_fields(literal.fields) {
                    let position = match (self.member_of(id, opened, authored.field_symbol)?, case)
                    {
                        (crate::read::places::Member::Field(field), None) => field,
                        (
                            crate::read::places::Member::Payload { case: owner, field },
                            Some(case),
                        ) if owner == case => field,
                        _ => {
                            return Err(violation(
                                "clause constructor names a field of another case",
                            ));
                        }
                    };
                    let term = self
                        .clause_term(
                            id,
                            scope,
                            authored.value,
                            ClauseUse::Operand(declared[position], values),
                        )?
                        .operand(id)?;
                    if fields[position].replace(term).is_some() {
                        return Err(violation("clause constructor names a field twice"));
                    }
                }
                ClauseOperand::Construction {
                    case: case_id,
                    arguments: fields
                        .into_iter()
                        .collect::<Option<_>>()
                        .ok_or_else(|| violation("clause constructor misses a field"))?,
                }
            }
            _ => {
                return Err(unavailable(
                    "Identity operand has no term at its written carrier",
                ));
            }
        };
        let expected = expected.ok_or_else(|| identity("clause operand lost its type"))?;
        let carrier = match expected {
            ValueType::Rigid(parameter) => ClauseCarrier::Parameter(parameter.0),
            ValueType::Record(record, _, _) => {
                match self.records.get(record).map(|record| &record.shape) {
                    Some(crate::StorageShape::TypeParameter(parameter)) => {
                        ClauseCarrier::Parameter(parameter.0)
                    }
                    Some(_) => ClauseCarrier::Structural(record),
                    None => {
                        return Err(identity("Identity carrier has no structural declaration"));
                    }
                }
            }
            ValueType::Scalar(scalar, _) => ClauseCarrier::Scalar(scalar),
        };
        let position =
            u32::try_from(values.len()).map_err(|_| identity("clause term table overflow"))?;
        // An operation of a const record parameter is the same function
        // wherever a clause applies it, so its record keeps it once for
        // the Identity table of a generic check form.
        if let ClauseOperand::Application {
            declaration,
            arguments,
        } = &operand
            && let ClauseDeclaration::Source {
                supplier: Some((index, generation)),
                ..
            } = *declaration
            && let Some(binding) = self
                .static_contracts
                .record_binding_mut(symbols::SymbolHandle::from_parts(index, generation))
        {
            let already_recorded = binding.account.applied.iter().any(|existing| {
                existing.declaration == *declaration
                    && existing.result == carrier
                    && existing.domains.iter().copied().eq(arguments
                        .iter()
                        .filter_map(|&argument| values.get(argument as usize))
                        .map(|argument| argument.carrier))
            });
            if !already_recorded {
                binding.account.applied.push(
                    terminal_check_tables::mathematics::IdentityOperation {
                        declaration: *declaration,
                        domains: arguments
                            .iter()
                            .filter_map(|&argument| values.get(argument as usize))
                            .map(|argument| argument.carrier)
                            .collect(),
                        result: carrier,
                    },
                );
            }
        }
        values.push(ClauseValue { carrier, operand });
        Ok((position, Some(expected)))
    }

    fn resolve_formal_operand<'a>(
        &self,
        id: MachineId,
        scope: &'a ClauseScope<'a>,
        path: &crate::source_state::expression::TableNamePath,
        expected: ValueType,
        require_borrowed: bool,
        origin: SourceOrigin,
    ) -> Checked<(usize, &'a crate::read::Slot)> {
        let (position, slot) = scope
            .slots
            .iter()
            .enumerate()
            .find(|(_, slot)| slot.symbol == path.symbol)
            .ok_or_else(|| {
                refuse_at(
                    id,
                    Unserved::Contract("Identity operand has no bound formal"),
                )
            })?;
        if require_borrowed && slot.borrowed.is_none() {
            return Err(reject(
                id,
                origin,
                "dereference of other than a borrowed formal in a clause",
            ));
        }
        if slot.value_type != expected {
            return Err(reject(
                id,
                origin,
                "Identity operand differs from the written carrier",
            ));
        }
        let observation_ok = match slot.borrowed {
            None => !require_borrowed,
            Some(language_core::ReferenceAccess::Shared) => {
                !slot.erased && (!require_borrowed || !matches!(expected, ValueType::Rigid(_)))
            }
            Some(
                language_core::ReferenceAccess::Mutable | language_core::ReferenceAccess::WriteOnly,
            ) => false,
        };
        if !observation_ok {
            return Err(refuse_at(
                id,
                Unserved::Contract("Identity operand has no exact input observation"),
            ));
        }
        Ok((position, slot))
    }
}
