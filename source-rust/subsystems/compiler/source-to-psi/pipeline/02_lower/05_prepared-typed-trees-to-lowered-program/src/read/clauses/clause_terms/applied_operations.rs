use super::*;

impl Program<'_> {
    /// The requirement and implementation when `target` is the member that
    /// realizes a row of the implementation `owner` belongs to, and the
    /// authored selection names that row's requirement.
    pub(super) fn sibling_row(
        &self,
        owner: SymbolHandle,
        target: SymbolHandle,
        selection: Option<crate::source_state::AuthoredDeclarationSelectionOccurrenceId>,
    ) -> Option<(SymbolHandle, SymbolHandle)> {
        let typed = self.typed;
        let owner = typed
            .closed_requirement_application(owner)
            .map_or(owner, |row| row.template);
        let (conformance, _) = typed.owned_conformance_realization(self.entered_machine(owner)?)?;
        let member = self.entered_machine(target)?;
        let selected = typed
            .authored_declaration_selections()
            .get(selection?)?
            .target()
            .as_resolved()?
            .selected_symbol();
        conformance
            .rows
            .iter()
            .find(|row| {
                row.source.owns_realization()
                    && row.realization_machine == member
                    && row.requirement == selected
            })
            .map(|row| (row.requirement, conformance.symbol))
    }

    /// The member a closed, non-generic implementation supplies for a
    /// requirement a clause calls as a proposition, such as
    /// `Proof::holds(kept)` copied for `YesKept`: the selected realization
    /// is the admitted computation the clause names (contracts.md,
    /// "User-written comparisons expose consequences only through checked
    /// contracts, cited evidence, or admitted computation"). Only a
    /// requirement written `reaches none` with no crash route, termination
    /// and no suspension vouches for its member: a generic body proves
    /// those conditions from its requirement ("A generic proof calling a
    /// static callable or conformance member must prove those conditions
    /// from its requirement"), never from the implementation a copy
    /// happens to select. `None` when the call names no such member.
    pub(in crate::read) fn realized_requirement_member(
        &mut self,
        id: MachineId,
        call: &crate::source_state::expression::TableCallExpression,
    ) -> Checked<Option<SymbolHandle>> {
        let typed = self.typed;
        let realization = if let Some(dispatch) = &call.static_requirement_dispatch {
            dispatch.realization_machine
        } else if call.receiver.is_valid() {
            let Some(receiver) = typed
                .expression_table
                .name_path_node(call.receiver)
                .map(|name| name.symbol)
            else {
                return Ok(None);
            };
            let requirement = typed
                .closed_requirement_application(call.target_symbol)
                .map_or(call.target_symbol, |row| row.template);
            let Some(row) = typed
                .conformance_by_symbol(receiver)
                .and_then(|conformance| {
                    conformance
                        .rows
                        .iter()
                        .find(|row| row.requirement == requirement && row.source.owns_realization())
                })
            else {
                return Ok(None);
            };
            row.realization_machine
        } else {
            return Ok(None);
        };
        let Some((conformance, row)) = typed.owned_conformance_realization(realization) else {
            return Ok(None);
        };
        if row.source == crate::source_state::trait_definition::ConformanceRowSource::Synthesized
            || !conformance.type_parameters.is_empty()
            || !conformance.lifetime_parameters.is_empty()
            || !typed
                .machine_by_symbol(realization)
                .is_some_and(|machine| machine.body_is_present)
        {
            return Ok(None);
        }
        Ok(self
            .requirement_vouches(id, row.requirement)?
            .then_some(realization))
    }

    /// The member a clause's unqualified call of a sibling row selects,
    /// read for a member of the same closed implementation: sibling
    /// operation selections substitute verbatim (mathematical_bindings.md),
    /// so `represents(frame, left)` in `FirstModel::unique` names
    /// `FirstModel::represents`, whose body is the computation the clause
    /// names when its requirement vouches for it. The requirement's own
    /// clause, read for that member, names the same selection. `None` for
    /// any other call.
    pub(in crate::read) fn sibling_realized_member(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        call: &crate::source_state::expression::TableCallExpression,
    ) -> Checked<Option<SymbolHandle>> {
        if call.receiver.is_valid() || call.static_requirement_dispatch.is_some() {
            return Ok(None);
        }
        let Some((requirement, conformance)) = self
            .contract_operator_owner(id, scope)
            .ok()
            .and_then(|owner| {
                self.sibling_row(owner, call.target_symbol, call.authored_call_selection)
            })
            .or_else(|| self.witness_conformance_row(call.target_symbol))
        else {
            return Ok(None);
        };
        let typed = self.typed;
        let Some(conformance) = typed.conformance_by_symbol(conformance) else {
            return Ok(None);
        };
        let Some(row) = conformance
            .rows
            .iter()
            .find(|row| row.requirement == requirement && row.source.owns_realization())
        else {
            return Ok(None);
        };
        let member = row.realization_machine;
        if row.source == crate::source_state::trait_definition::ConformanceRowSource::Synthesized
            || !conformance.type_parameters.is_empty()
            || !conformance.lifetime_parameters.is_empty()
            || !typed
                .machine_by_symbol(member)
                .is_some_and(|machine| machine.body_is_present)
        {
            return Ok(None);
        }
        Ok(self.requirement_vouches(id, requirement)?.then_some(member))
    }

    /// Record, for the machine `id` whose clause unfolded the vouched member
    /// `member`, what a call of that member returns: its Boolean result is
    /// true exactly when its body holds of its own formals. A copy that
    /// calls the member, or any other machine that does, then reads its
    /// result as the computation the clause read, as
    /// `record_applied_operation` does for an abstract row. Only a
    /// member over unqualified scalar and record formals with no
    /// precondition records a statement; any other member's calls keep its
    /// interface contract.
    pub(in crate::read) fn record_realized_definition(
        &mut self,
        id: MachineId,
        member: SymbolHandle,
    ) -> Checked<()> {
        let typed = self.typed;
        let (supplier, requirement, direct_machine) =
            match typed.owned_conformance_realization(member) {
                Some((conformance, row)) => (conformance.symbol, row.requirement, false),
                None => (member, member, true),
            };
        if self
            .applied_operations_by_realization
            .find_index(&self.applied_operations, member, |known| {
                known.supplier == supplier && (known.owner == id || known.everywhere)
            })
            .is_some()
        {
            return Ok(());
        }
        let (declaration, state) = self.declaration(id, member)?;
        if direct_machine
            && (!declaration.body_is_present
                || !declaration.type_parameters.is_empty()
                || !declaration.lifetime_parameters.is_empty()
                || declaration.lexical_region_origin.is_some()
                || declaration.suspends
                || declaration.blocks)
        {
            return Ok(());
        }
        let Some(body) = state.returned_expression(typed) else {
            return Ok(());
        };
        let has_precondition = typed
            .machine_contracts(declaration)
            .iter()
            .chain(typed.state_contracts(state).iter())
            .any(|contract| {
                !matches!(
                    contract.kind,
                    crate::source_state::signature::SignatureContractKind::Ensures
                )
            });
        if has_precondition {
            return Ok(());
        }
        // The statement says when a Boolean result is true; a member that
        // computes another value keeps its interface contract.
        let parameters = typed.state_parameters(state);
        let (formals, result_type) =
            self.clause_signature_types(id, member, parameters.iter(), state.return_type)?;
        if !matches!(result_type, Some(ValueType::Scalar(ScalarType::Boolean, _))) {
            return Ok(());
        }
        // Scalar formals are the member's input values, in order. A record
        // formal is one of its places, in order, read through its fields as
        // the member's own clauses read it (`formal_place`).
        let mut bound = Vec::new();
        let mut slots = Vec::new();
        for (parameter, (value_type, erased, borrowed)) in parameters.iter().zip(formals) {
            if erased || borrowed.is_some() || parameter.is_mutable {
                return Ok(());
            }
            match value_type {
                ValueType::Scalar(scalar, crate::body::Qualification::NONE) => {
                    let value = semantic_vocabulary::ValueId::new(bound.len() as u64 + 1)
                        .ok_or_else(|| crate::publication::identity(id, "formal value identity"))?;
                    bound.push((parameter.symbol, ScalarTerm::value(value, scalar)));
                }
                ValueType::Record(_, crate::body::Qualification::NONE, regions)
                    if regions == crate::body::Regions::NONE =>
                {
                    slots.push(crate::read::Slot {
                        symbol: parameter.symbol,
                        value_type,
                        assignable: false,
                        homed: false,
                        erased: false,
                        borrowed: None,
                        borrowed_regions: crate::body::Regions::NONE,
                    });
                }
                _ => return Ok(()),
            }
        }
        let result = semantic_vocabulary::ValueId::new(bound.len() as u64 + 1)
            .ok_or_else(|| crate::publication::identity(id, "result identity"))?;
        let returned = Proposition::Equal(
            ScalarTerm::value(result, ScalarType::Boolean),
            ScalarTerm::Boolean(true),
        );
        let calls = self.reading_clause_calls.take();
        let read = self.within_unfolding(
            id,
            crate::read::clause_calls::Unfolding::new(member, bound.len(), Vec::new()),
            |program| {
                let callee = ClauseScope {
                    slots: &slots,
                    values: &[],
                    bound: &bound,
                    owner: member,
                    result: ResultTerm::Absent("result in a called machine's body"),
                    subject: None,
                    formal_fields: true,
                    logical: None,
                };
                program.clause(id, &callee, body)
            },
        );
        self.reading_clause_calls = calls;
        let holds = match read {
            Ok((holds, _)) => holds,
            Err(_) if direct_machine => return Ok(()),
            Err(error) => return Err(error),
        };
        // A false result states the complement directly, as a guard's false
        // arm needs it (`!FirstValidity::valid(frame)` is `frame.tag < 165 ||
        // 165 < frame.tag`).
        let refuted = Proposition::Equal(
            ScalarTerm::value(result, ScalarType::Boolean),
            ScalarTerm::Boolean(false),
        );
        let statement = match holds {
            Proposition::Truth => returned,
            Proposition::Falsehood => refuted,
            holds => Proposition::Conjunction(vec![
                Proposition::Implication {
                    premise: Box::new(holds.clone()),
                    conclusion: Box::new(returned.clone()),
                },
                Proposition::Implication {
                    premise: Box::new(returned),
                    conclusion: Box::new(holds.clone()),
                },
                Proposition::Implication {
                    premise: Box::new(refuted),
                    conclusion: Box::new(crate::read::clauses::contracts::negated(holds)),
                },
            ]),
        };
        let declaration = if direct_machine {
            ClauseDeclaration::Source {
                supplier: None,
                member: (member.arena_index(), member.generation()),
            }
        } else {
            self.selected_clause_declaration(id, supplier, requirement, member)?
        };
        self.push_applied_operation(crate::read::AppliedOperation {
            owner: id,
            supplier,
            requirement,
            realization: member,
            declaration,
            statement,
            // The member is a closed, vouched, pure computation, so the
            // statement holds at every call of it, not only in the machine
            // whose clause unfolded it: a body that branches on
            // `FirstValidity::valid(frame)` and then calls a machine requiring
            // it reads its own guard as the same computation (contracts.md,
            // "Repeated admitted pure calls to the same operation with
            // identical unchanged arguments evaluate to the same Boolean").
            everywhere: true,
        });
        Ok(())
    }

    /// Whether a requirement promises that every member admitted for it is
    /// pure and total: written `reaches none`, with no crash route,
    /// suspension or block, terminating without premises.
    pub(in crate::read) fn requirement_vouches(
        &self,
        id: MachineId,
        requirement: SymbolHandle,
    ) -> Checked<bool> {
        let Some((_, required)) = self.typed.trait_machine_signature(requirement) else {
            return Ok(false);
        };
        let envelope = self.static_envelope(id, required, false)?;
        Ok(matches!(
            envelope.service_reach,
            crate::callables::static_contracts::SourceServiceCeiling::Closed(ref row) if row.is_empty()
        ) && envelope.invocations.is_empty()
            && required.contract_axes.declares_no_crash_route()
            && matches!(
                envelope.termination,
                terminal_psi::TerminalCallableTermination::Terminates { ref premises }
                    if premises.is_empty()
            )
            && !envelope.suspends
            && !envelope.blocks)
    }

    /// The realization of a synthesized structural `equals` row a clause
    /// call names, however it names the row: the member itself, its
    /// requirement read for a member of the same implementation, or an
    /// implementation parameter's dispatch at a closed copy.
    pub(in crate::read) fn synthesized_comparison(
        &self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        call: &crate::source_state::expression::TableCallExpression,
    ) -> Option<SymbolHandle> {
        let typed = self.typed;
        let realization = if let Some(dispatch) = &call.static_requirement_dispatch {
            dispatch.realization_machine
        } else if call.receiver.is_valid() {
            // `CoinEq::equals(@a, @b)`: the receiver names the implementation.
            let receiver = typed.expression_table.name_path_node(call.receiver)?.symbol;
            let requirement = typed
                .closed_requirement_application(call.target_symbol)
                .map_or(call.target_symbol, |row| row.template);
            typed
                .conformance_by_symbol(receiver)?
                .rows
                .iter()
                .find(|row| row.requirement == requirement && row.source.owns_realization())?
                .realization_machine
        } else if let Some((requirement, conformance)) = self
            .contract_operator_owner(id, scope)
            .ok()
            .and_then(|owner| {
                self.sibling_row(owner, call.target_symbol, call.authored_call_selection)
            })
            .or_else(|| self.witness_conformance_row(call.target_symbol))
        {
            typed
                .conformance_by_symbol(conformance)?
                .rows
                .iter()
                .find(|row| row.requirement == requirement && row.source.owns_realization())?
                .realization_machine
        } else {
            self.entered_machine(call.target_symbol)?
        };
        let (_, row) = typed.owned_conformance_realization(realization)?;
        (row.source == crate::source_state::trait_definition::ConformanceRowSource::Synthesized
            && typed.symbols.sealed_intrinsic(row.declaring_trait)
                == Some(language_core::sealed_intrinsics::SealedIntrinsic::EqualityProtocol))
        .then_some(realization)
    }

    /// The requirement and implementation a copied clause names when it
    /// called a requirement through an implementation parameter, such as
    /// `E::equals` in a machine generic over `E satisfies Equatable<T>`
    /// copied for `CoinByBoth`. Specialization keeps the selected row as the
    /// call's dispatch; the clause names that row, exactly as
    /// `CoinByBoth::equals(..)` would.
    pub(super) fn dispatched_row(
        &self,
        id: MachineId,
        dispatch: &crate::source_state::StaticRequirementDispatch,
    ) -> Checked<(SymbolHandle, SymbolHandle)> {
        let (conformance, row) = self
            .typed
            .owned_conformance_realization(dispatch.realization_machine)
            .ok_or_else(|| {
                crate::publication::identity(id, "clause dispatch names no implementation row")
            })?;
        if row.requirement != dispatch.requirement {
            return Err(crate::publication::identity(
                id,
                "clause dispatch names another requirement than its row",
            ));
        }
        Ok((row.requirement, conformance.symbol))
    }

    /// The requirement and implementation when a requirement's clause,
    /// read for a member of that implementation, names one of its rows.
    pub(super) fn witness_conformance_row(
        &self,
        target: SymbolHandle,
    ) -> Option<(SymbolHandle, SymbolHandle)> {
        let typed = self.typed;
        let conformance = typed.conformance_by_symbol(self.witness_conformance?)?;
        let requirement = typed
            .closed_requirement_application(target)
            .map_or(target, |row| row.template);
        conformance
            .rows
            .iter()
            .any(|row| row.requirement == requirement)
            .then_some((requirement, conformance.symbol))
    }

    /// The operation a clause names when it calls a row of a closed named
    /// implementation, such as `CoinByValue::equals` or `a == b` over data
    /// whose selected comparison is that row: the requirement's applied
    /// header with the selected member's own written envelope. A requirement
    /// that omits `reaches`, `crashes` or `terminates` defers to the selected
    /// member (generics.md), so `Equatable`'s bare `equals` admits a member
    /// written `reaches none crashes none terminates` and no other. `None`
    /// when `supplier` is not such an implementation, so the caller tries its
    /// other suppliers. The term keeps the implementation as its supplier,
    /// so two implementations of one requirement are different operations
    /// (contracts.md, "Equality bridges and comparison facts": "Recognize
    /// the checked law's form and exact applied equality row, not its name
    /// or another visible implementation for the same `T`").
    pub(super) fn closed_conformance_requirement(
        &self,
        supplier: SymbolHandle,
        requirement: SymbolHandle,
    ) -> Option<Result<crate::source_state::signature::StateSignature, &'static str>> {
        let typed = self.typed;
        let conformance = typed.conformance_by_symbol(supplier)?;
        Some((|| {
            if !conformance.type_parameters.is_empty()
                || !conformance.lifetime_parameters.is_empty()
            {
                return Err("clause application of a generic implementation");
            }
            let row = conformance
                .rows
                .iter()
                .find(|row| row.requirement == requirement)
                .ok_or("clause application names no row of its implementation")?;
            let scope = crate::source_state::trait_definition::AppliedTraitScope::from_conformance(
                typed,
                conformance,
            )
            .and_then(|root| root.declaring_scope(typed, row.declaring_trait))
            .ok_or("clause application lost its implementation's trait application")?;
            let header = typed
                .applied_callable_signature(&scope, requirement)
                .or_else(|| {
                    (scope.substitutions.is_empty()
                        && scope.declaration.type_parameters.is_empty()
                        && scope.declaration.lifetime_parameters.is_empty())
                    .then(|| {
                        typed
                            .trait_machine_signature(requirement)
                            .map(|(_, sig)| sig)
                    })
                    .flatten()
                })
                .ok_or("clause application has no applied requirement header")?;
            let member = typed
                .machine_by_symbol(row.realization_machine)
                .ok_or("clause application lost its selected member")?;
            // A member that omits `reaches` has its reach inferred from its
            // body, and the checker refuses the member when that reach
            // exceeds its requirement's written ceiling. So when the member
            // writes none, the requirement's row (if written) bounds it; the
            // caller reads that row as written through the requirement
            // (`ClauseReader::static_envelope`).
            let member_writes_reach = typed
                .authored_service_reach_rows_for(member.symbol)
                .next()
                .is_some();
            let (service_reach_row, service_reach_is_installation_bound) = if member_writes_reach {
                (
                    member.service_reach_row,
                    member.service_reach_is_installation_bound,
                )
            } else {
                (
                    header.service_reach_row,
                    header.service_reach_is_installation_bound,
                )
            };
            Ok(crate::source_state::signature::StateSignature {
                invokes: member.invokes,
                service_reach_row,
                service_reach_is_installation_bound,
                suspends: member.suspends,
                blocks: member.blocks,
                contracts: member.contracts,
                termination_guarantee: match &member.termination_plan.interface {
                    source_declarations::TerminationInterface::Published(guarantee) => {
                        guarantee.clone()
                    }
                    _ => source_declarations::TerminationGuarantee::NoGuarantee,
                },
                contract_axes: language_core::CallableContractAxes::from_clauses(
                    member_writes_reach || !header.contract_axes.reaches.is_open(),
                    member.declares_no_crash_route,
                    typed
                        .machine_contracts(member)
                        .iter()
                        .any(|contract| contract.is_crashes()),
                )
                .unwrap_or(language_core::CallableContractAxes::OPEN),
                symbol: member.symbol,
                ..header.clone()
            })
        })())
    }

    /// `X == true`, `X == false`, `X != true` or `X != false` (either side)
    /// where `X` calls a checked predicate or a closed implementation: the
    /// proposition that `X`'s result is that Boolean. Stage 03 expands
    /// `a != b` over data with a user comparison to `equals(@a, @b) ==
    /// false`, and an applied comparison over records has no scalar term to
    /// compare. `None` for any other comparison, which the scalar reader
    /// takes.
    pub(in crate::read) fn applied_boolean_comparison(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        comparison: BinaryOperator,
        left: ExpressionHandle,
        right: ExpressionHandle,
    ) -> Checked<Option<Proposition>> {
        let typed = self.typed;
        let table = &typed.expression_table;
        // The other side is a literal, or, for `==`, a truth value the
        // operation's result is stated to equal: `result == (a == b)`.
        let (applied, other) = match (table.expression(left), table.expression(right)) {
            (ExpressionNode::Call(_), ExpressionNode::Boolean(literal)) => (left, Ok(*literal)),
            (ExpressionNode::Boolean(literal), ExpressionNode::Call(_)) => (right, Ok(*literal)),
            (ExpressionNode::Call(_), _) if comparison == BinaryOperator::Equal => {
                (left, Err(right))
            }
            (_, ExpressionNode::Call(_)) if comparison == BinaryOperator::Equal => {
                (right, Err(left))
            }
            _ => return Ok(None),
        };
        let ExpressionNode::Call(call) = table.expression(applied) else {
            return Ok(None);
        };
        let implementation = call
            .receiver
            .is_valid()
            .then(|| table.name_path_node(call.receiver))
            .flatten()
            .map(|name| name.symbol)
            .filter(|&receiver| {
                typed.conformance_by_symbol(receiver).is_some()
                    || self.record_parameter(receiver).is_some()
            });
        if implementation.is_none() {
            let Ok(literal) = other else {
                return Ok(None);
            };
            // Keep the predicate over the helper's typed operands when the
            // caller compares its result with a Boolean literal.
            let predicate = self.clause(id, scope, applied)?;
            return Ok(Some(if literal == (comparison == BinaryOperator::Equal) {
                predicate
            } else {
                Proposition::Implication {
                    premise: Box::new(predicate),
                    conclusion: Box::new(Proposition::Falsehood),
                }
            }));
        }
        let mut term = self.clause_term(id, scope, applied, ClauseUse::Proposition)?;
        if !matches!(term, ClauseTerm::Proposition(_)) {
            return match (&term, other) {
                // Ordinary scalar comparison (`U64Add::add(a, b) == 5u64` or
                // `BoolOp::check(x) == true`): let `binary_comparison` take it.
                (ClauseTerm::Scalar(scalar, _), Ok(_))
                    if scalar.scalar_type() == ScalarType::Boolean =>
                {
                    Ok(None)
                }
                (_, Err(_)) => Ok(None),
                (
                    ClauseTerm::Scalar(_, _)
                    | ClauseTerm::Place(_, _)
                    | ClauseTerm::Constructed(_, _)
                    | ClauseTerm::Integer(_),
                    Ok(_),
                ) => Err(crate::reject(
                    id,
                    crate::SourceOrigin::of(table.source_span(applied)),
                    "applied comparison is not a Boolean result",
                )),
                (_, Ok(_)) => Err(refuse_at(
                    id,
                    Unserved::Contract("applied comparison is not a Boolean result"),
                )),
            };
        }
        let stated_term = match other {
            Ok(literal) => ScalarTerm::Boolean(literal == (comparison == BinaryOperator::Equal)),
            Err(other) => match self.clause_term(
                id,
                scope,
                other,
                ClauseUse::Scalar(Some(ScalarType::Boolean)),
            )? {
                ClauseTerm::Scalar(term, _) if term.scalar_type() == ScalarType::Boolean => term,
                ClauseTerm::Scalar(_, _)
                | ClauseTerm::Place(_, _)
                | ClauseTerm::Constructed(_, _)
                | ClauseTerm::Integer(_) => {
                    return Err(crate::reject(
                        id,
                        crate::SourceOrigin::of(table.source_span(other)),
                        "applied comparison equals no truth value",
                    ));
                }
                _ => {
                    return Err(refuse_at(
                        id,
                        Unserved::Contract("applied comparison equals no truth value"),
                    ));
                }
            },
        };
        match &mut term {
            ClauseTerm::Proposition(Proposition::DeclarationIdentity(identity)) => {
                let mut identity = std::mem::replace(
                    identity,
                    semantic_vocabulary::ClauseIdentity {
                        values: Vec::new(),
                        left: 0,
                        right: 0,
                    },
                );
                let stated = identity
                    .values
                    .get_mut(identity.right as usize)
                    .ok_or_else(|| {
                        crate::publication::identity(id, "applied comparison lost its result")
                    })?;
                stated.operand = ClauseOperand::Scalar(stated_term);
                Ok(Some(Proposition::DeclarationIdentity(identity)))
            }
            ClauseTerm::Proposition(Proposition::Truth) => Ok(Some(Proposition::Equal(
                stated_term,
                ScalarTerm::Boolean(comparison == BinaryOperator::Equal),
            ))),
            ClauseTerm::Proposition(Proposition::Falsehood) => Ok(Some(Proposition::Equal(
                stated_term,
                ScalarTerm::Boolean(comparison != BinaryOperator::Equal),
            ))),
            ClauseTerm::Proposition(predicate) => {
                let predicate = std::mem::replace(predicate, Proposition::Truth);
                let positive = Proposition::Equal(
                    stated_term.clone(),
                    ScalarTerm::Boolean(comparison == BinaryOperator::Equal),
                );
                let negative = Proposition::Equal(
                    stated_term,
                    ScalarTerm::Boolean(comparison != BinaryOperator::Equal),
                );
                Ok(Some(Proposition::Conjunction(vec![
                    Proposition::Implication {
                        premise: Box::new(predicate.clone()),
                        conclusion: Box::new(positive.clone()),
                    },
                    Proposition::Implication {
                        premise: Box::new(positive),
                        conclusion: Box::new(predicate.clone()),
                    },
                    Proposition::Implication {
                        premise: Box::new(negative),
                        conclusion: Box::new(crate::read::clauses::contracts::negated(predicate)),
                    },
                ])))
            }
            _ => unreachable!("non-proposition terms returned above"),
        }
    }

    pub(super) fn selected_clause_declaration(
        &self,
        id: MachineId,
        supplier: SymbolHandle,
        requirement: SymbolHandle,
        realization: SymbolHandle,
    ) -> Checked<ClauseDeclaration> {
        if let Some(operation_index) = self.applied_operations_by_realization.find_index(
            &self.applied_operations,
            realization,
            |operation| operation.supplier == supplier && operation.requirement == requirement,
        ) {
            return Ok(self.applied_operations[operation_index].declaration);
        }
        let identity = |reason: &'static str| crate::publication::identity(id, reason);
        let mut identities = match self.publication {
            terminal_codec::TerminalPublication::Portable => {
                terminal_psi::TerminalIdentityTableBuilder::default()
            }
            _ => terminal_psi::TerminalIdentityTableBuilder::for_invocation(),
        };
        let sources = self
            .exact_toolchain_sources()
            .map_err(|_| identity("a selected operation has no exact toolchain source"))?;
        let [supplier, requirement, realization] =
            [supplier, requirement, realization].map(|symbol| {
                crate::declare::nominal(self.typed, sources, symbol, &mut identities)
                    .map_err(identity)
            });
        let text = |index| {
            identities
                .text(index)
                .ok_or_else(|| identity("a selected operation has no declaration identity"))
        };
        Ok(ClauseDeclaration::selected(
            text(supplier?)?,
            text(requirement?)?,
            text(realization?)?,
        ))
    }

    /// Record, for the machine `id` whose clause names a selected row's
    /// operation, what a call of the row's member returns: the operation
    /// applied to the member's own formals. Use the member's entry values
    /// for scalar inputs and its places for shared loans.
    pub(super) fn record_applied_operation(
        &mut self,
        id: MachineId,
        (supplier, requirement, member): (SymbolHandle, SymbolHandle, SymbolHandle),
        declaration: ClauseDeclaration,
        parameters: arena::RootRows<'_, crate::source_state::signature::StateParameter>,
        carriers: &[ClauseCarrier],
        result: ValueType,
    ) -> Checked<()> {
        let identity = |what: &'static str| crate::publication::identity(id, what);
        let result_carrier = match result {
            ValueType::Scalar(ty, _) => ClauseCarrier::Scalar(ty),
            ValueType::Record(record, _, _) => ClauseCarrier::Structural(record),
            ValueType::Rigid(_) => return Ok(()),
        };
        if parameters.len() != carriers.len() {
            return Err(identity("clause application arity differs from its member"));
        }
        let mut values = Vec::with_capacity(carriers.len() + 2);
        let mut scalar_count = 0;
        let mut place_count = 0;
        for (parameter, &carrier) in parameters.iter().zip(carriers) {
            let (value_type, erased, borrowed) = self.formal(id, parameter)?;
            if erased || parameter.is_mutable {
                return Ok(());
            }
            let local_place = |position| -> Checked<ClauseOperand> {
                let place = semantic_vocabulary::PlaceId::new(position)
                    .ok_or_else(|| identity("formal place identity"))?;
                Ok(ClauseOperand::Input(
                    semantic_vocabulary::StructuralCaseSubject::new(place, Vec::new()),
                ))
            };
            let operand = match (borrowed, value_type) {
                (Some(reference), _)
                    if reference.access == language_core::ReferenceAccess::Shared =>
                {
                    place_count += 1;
                    local_place(place_count)?
                }
                (None, ValueType::Record(record, ..))
                    if carrier == ClauseCarrier::Structural(record) =>
                {
                    place_count += 1;
                    local_place(place_count)?
                }
                (None, ValueType::Scalar(ty, _)) => {
                    if carrier != ClauseCarrier::Scalar(ty) {
                        return Err(identity(
                            "clause application differs from its member's input type",
                        ));
                    }
                    scalar_count += 1;
                    let value = semantic_vocabulary::ValueId::new(scalar_count)
                        .ok_or_else(|| identity("formal value identity"))?;
                    ClauseOperand::Scalar(ScalarTerm::value(value, ty))
                }
                _ => return Ok(()),
            };
            values.push(ClauseValue { carrier, operand });
        }
        let applied =
            u32::try_from(values.len()).map_err(|_| identity("clause term table overflow"))?;
        values.push(ClauseValue {
            carrier: result_carrier,
            operand: ClauseOperand::Application {
                declaration,
                arguments: (0..applied).collect(),
            },
        });
        // A result follows the formals in its own value or storage namespace.
        let returned = match result {
            ValueType::Scalar(ty, _) => {
                let value = semantic_vocabulary::ValueId::new(scalar_count + 1)
                    .ok_or_else(|| identity("result identity"))?;
                ClauseOperand::Scalar(ScalarTerm::value(value, ty))
            }
            ValueType::Record(..) => {
                let place = semantic_vocabulary::PlaceId::new(place_count + 1)
                    .ok_or_else(|| identity("result place identity"))?;
                ClauseOperand::Input(semantic_vocabulary::StructuralCaseSubject::new(
                    place,
                    Vec::new(),
                ))
            }
            ValueType::Rigid(_) => return Ok(()),
        };
        values.push(ClauseValue {
            carrier: result_carrier,
            operand: returned,
        });
        let statement = Proposition::DeclarationIdentity(semantic_vocabulary::ClauseIdentity {
            values,
            left: applied,
            right: applied + 1,
        });
        if let Some(operation_index) = self.applied_operations_by_realization.find_index(
            &self.applied_operations,
            member,
            |known| known.owner == id && known.statement == statement,
        ) {
            self.applied_operations[operation_index].everywhere |= self.denoting;
        } else {
            self.push_applied_operation(crate::read::AppliedOperation {
                owner: id,
                supplier,
                requirement,
                realization: member,
                declaration,
                statement,
                everywhere: self.denoting,
            });
        }
        Ok(())
    }

    fn push_applied_operation(&mut self, operation: crate::read::AppliedOperation) {
        let operation_index = self.applied_operations.len();
        let realization = operation.realization;
        self.applied_operations.push(operation);
        self.applied_operations_by_realization.record(
            &self.applied_operations,
            operation_index,
            realization,
        );
    }

    fn require_callback_relation_signature(
        id: MachineId,
        signature: &crate::body::Signature,
    ) -> Checked<()> {
        if !signature.erased.is_empty()
            || signature.borrowed.iter().any(|b| b.access.is_exclusive())
        {
            return Err(refuse_at(
                id,
                Unserved::Contract(
                    "callback result relation over mutable or erased arguments is not supported yet",
                ),
            ));
        }
        Ok(())
    }

    pub(super) fn callback_result_relation_proposition(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        call: &crate::source_state::expression::TableCallExpression,
    ) -> Checked<Proposition> {
        let identity = |what: &'static str| crate::publication::identity(id, what);
        let target = call.callback_result_relation;
        let actuals = self
            .typed
            .expression_table
            .expression_handles(call.arguments);
        if self.typed.symbols.get(target).kind == SymbolKind::MachineParameter {
            let bound = self
                .typed
                .retained_static_machine_contract(target)
                .ok_or_else(|| identity("callback binder has no retained callable contract"))?
                .signature();
            let req_id = self.binder_requirement(target, bound, &[])?;
            let req_sig = self
                .signatures
                .get(req_id)
                .ok_or_else(|| identity("callback binder lost its lowered signature"))?
                .clone();
            Self::require_callback_relation_signature(id, &req_sig)?;
            let mut expected = Vec::with_capacity(
                req_sig.parameters.len() + usize::from(req_sig.result.is_some()),
            );
            expected.extend_from_slice(&req_sig.parameters);
            if let Some(result) = req_sig.result {
                expected.push(result);
            }
            // A binder sized by its owner's `const` binder reads that binder
            // as an input after its formals (`callable_signature`). The
            // relation then takes the owner's binder at those positions, as
            // every call of the binder supplies it (`enclosing_operands`).
            let formal_count = self
                .typed
                .state_parameters
                .span_or_empty(bound.parameters)
                .len();
            let enclosing = req_sig.parameters.len().saturating_sub(formal_count);
            let mut enclosing_terms = Vec::with_capacity(enclosing);
            if enclosing > 0 {
                let owner = self.typed.symbols.get(target).parent;
                for binding in &self.const_scope {
                    if self.typed.symbols.get(binding.symbol).parent != owner {
                        continue;
                    }
                    let term = scope
                        .bound
                        .iter()
                        .find(|(symbol, _)| *symbol == binding.symbol)
                        .map(|(_, term)| term.clone())
                        .unwrap_or(ScalarTerm::Value {
                            id: binding.value,
                            scalar_type: binding.scalar_type,
                        });
                    enclosing_terms.push(term);
                }
                if enclosing_terms.len() != enclosing {
                    return Err(refuse_at(
                        id,
                        Unserved::Contract(
                            "callback result relation of a binder sized by its owner's const binder",
                        ),
                    ));
                }
            }
            if actuals.len() + enclosing != expected.len() {
                return Err(identity(
                    "callback result relation arity differs from its signature",
                ));
            }
            // Formals, then the owner's binders, then the result.
            let result_actual = req_sig.result.map(|_| actuals[actuals.len() - 1]);
            let formal_actuals = &actuals[..actuals.len() - usize::from(result_actual.is_some())];
            let mut values = Vec::with_capacity(expected.len() + 2);
            let mut arg_indices = Vec::with_capacity(expected.len());
            let mut ordered: Vec<Result<ExpressionHandle, ScalarTerm>> =
                Vec::with_capacity(expected.len());
            ordered.extend(formal_actuals.iter().copied().map(Ok));
            ordered.extend(enclosing_terms.into_iter().map(Err));
            ordered.extend(result_actual.map(Ok));
            for (position, (ty, actual)) in expected.into_iter().zip(ordered).enumerate() {
                let actual = match actual {
                    Ok(actual) => actual,
                    Err(term) => {
                        let index = u32::try_from(values.len())
                            .map_err(|_| identity("clause term table overflow"))?;
                        values.push(ClauseValue {
                            carrier: ClauseCarrier::Scalar(term.scalar_type()),
                            operand: ClauseOperand::Scalar(term),
                        });
                        arg_indices.push(index);
                        continue;
                    }
                };
                let operand = if req_sig.borrowed(position).is_some() {
                    // A formal sized by the binder's input for its owner's
                    // `const` binder names the owner's storage at the owner's
                    // row, as the binder's result relation does.
                    let subject = self.callback_subject_type(id, &req_sig, position, ty)?;
                    let carrier =
                        self.callback_formal_owner_row(req_id, target, &req_sig, subject)?;
                    let projected = if carrier == subject { ty } else { carrier };
                    let (_, (root, path)) = self
                        .shared_borrowed_clause_projection(id, scope, target, projected, actual)?;
                    let ValueType::Record(record, ..) = carrier else {
                        return Err(identity("borrowed callback subject has no storage type"));
                    };
                    let index = u32::try_from(values.len())
                        .map_err(|_| identity("clause term table overflow"))?;
                    values.push(ClauseValue {
                        carrier: ClauseCarrier::Structural(record),
                        operand: semantic_vocabulary::ProjectedClauseInput { root, path }.operand(),
                    });
                    index
                } else {
                    self.clause_term(id, scope, actual, ClauseUse::Operand(ty, &mut values))?
                        .operand(id)?
                };
                arg_indices.push(operand);
            }
            let left =
                u32::try_from(values.len()).map_err(|_| identity("clause term table overflow"))?;
            values.push(ClauseValue {
                carrier: ClauseCarrier::Scalar(ScalarType::Boolean),
                operand: ClauseOperand::Application {
                    declaration: Program::callback_result_relation_declaration(target),
                    arguments: arg_indices,
                },
            });
            let right =
                u32::try_from(values.len()).map_err(|_| identity("clause term table overflow"))?;
            values.push(ClauseValue {
                carrier: ClauseCarrier::Scalar(ScalarType::Boolean),
                operand: ClauseOperand::Scalar(ScalarTerm::Boolean(true)),
            });
            return Ok(Proposition::DeclarationIdentity(
                semantic_vocabulary::ClauseIdentity {
                    values,
                    left,
                    right,
                },
            ));
        }
        // Closed specialization: substitute `(a1, ..., an, r)` into the selected
        // callback's published `ensures` clauses (never its private body).
        let target_machine = self
            .typed
            .unique_machine_by_entry_state_symbol(target)
            .map_or(target, |(machine, _)| machine.symbol);
        let selected_id = self.machine(target_machine)?;
        let selected_sig = self
            .signatures
            .get(selected_id)
            .ok_or_else(|| identity("selected callback lost its signature"))?
            .clone();
        Self::require_callback_relation_signature(id, &selected_sig)?;
        let mut expected = Vec::with_capacity(
            selected_sig.parameters.len() + usize::from(selected_sig.result.is_some()),
        );
        expected.extend_from_slice(&selected_sig.parameters);
        if let Some(result) = selected_sig.result {
            expected.push(result);
        }
        if actuals.len() != expected.len() {
            return Err(identity(
                "callback result relation arity differs from its selected signature",
            ));
        }
        let mut scalar_values = Vec::new();
        let mut structural_values = Vec::new();
        for (position, (ty, &actual)) in expected.into_iter().zip(actuals).enumerate() {
            if selected_sig.borrowed(position).is_some() {
                let (_, (root, path)) =
                    self.shared_borrowed_clause_projection(id, scope, target, ty, actual)?;
                structural_values.push(semantic_vocabulary::ProjectedClauseInput { root, path });
                continue;
            }
            match ty {
                ValueType::Scalar(scalar_type, _) => {
                    let actual_origin =
                        crate::SourceOrigin::of(self.typed.expression_table.source_span(actual));
                    let term = match self.clause_term(
                        id,
                        scope,
                        actual,
                        ClauseUse::Scalar(Some(scalar_type)),
                    )? {
                        ClauseTerm::Scalar(term, _) if term.scalar_type() == scalar_type => term,
                        ClauseTerm::Scalar(_, found)
                        | ClauseTerm::Place(_, found)
                        | ClauseTerm::Constructed(found, _) => {
                            return Err(self.mistyped(
                                id,
                                actual_origin,
                                crate::read::rejections::Destination::Parameter,
                                Some(ty),
                                Some(found),
                                "callback result relation argument differs from its scalar type",
                            ));
                        }
                        ClauseTerm::Proposition(_) if scalar_type != ScalarType::Boolean => {
                            return Err(self.mistyped(
                                id,
                                actual_origin,
                                crate::read::rejections::Destination::Parameter,
                                Some(ty),
                                Some(ValueType::plain(ScalarType::Boolean)),
                                "callback result relation argument differs from its scalar type",
                            ));
                        }
                        ClauseTerm::Operand(_)
                        | ClauseTerm::TypeParameter(_)
                        | ClauseTerm::Proposition(_)
                        | ClauseTerm::Integer(_) => {
                            return Err(refuse_at(
                                id,
                                Unserved::Contract(
                                    "callback result relation argument differs from its scalar type",
                                ),
                            ));
                        }
                    };
                    scalar_values.push(term);
                }
                ValueType::Record(..) => {
                    let actual_origin =
                        crate::SourceOrigin::of(self.typed.expression_table.source_span(actual));
                    let place = match self.clause_term(
                        id,
                        scope,
                        actual,
                        ClauseUse::Value(Some(ty)),
                    )? {
                        ClauseTerm::Place(subject, _) => subject,
                        ClauseTerm::Scalar(_, found) => {
                            return Err(self.mistyped(
                                    id,
                                    actual_origin,
                                    crate::read::rejections::Destination::Parameter,
                                    Some(ty),
                                    Some(found),
                                    "callback result relation structural argument differs from its parameter type",
                                ));
                        }
                        ClauseTerm::Proposition(_) => {
                            return Err(self.mistyped(
                                    id,
                                    actual_origin,
                                    crate::read::rejections::Destination::Parameter,
                                    Some(ty),
                                    Some(ValueType::plain(ScalarType::Boolean)),
                                    "callback result relation structural argument differs from its parameter type",
                                ));
                        }
                        ClauseTerm::Integer(_) => {
                            return Err(crate::reject(
                                id,
                                actual_origin,
                                "callback result relation structural argument differs from its parameter type",
                            ));
                        }
                        ClauseTerm::Operand(_)
                        | ClauseTerm::TypeParameter(_)
                        | ClauseTerm::Constructed(..) => {
                            return Err(refuse_at(
                                id,
                                Unserved::Contract(
                                    "callback result relation structural argument has no place",
                                ),
                            ));
                        }
                    };
                    structural_values.push(place.into());
                }
                ValueType::Rigid(_) => {
                    return Err(refuse_at(
                        id,
                        Unserved::Contract("callback result relation over rigid type parameter"),
                    ));
                }
            }
        }
        if selected_sig.ensures.is_empty() {
            return Ok(Proposition::Truth);
        }
        let mapped = terminal_semantics::substitution::clauses::substitute_callback_ensures(
            &selected_sig.ensures,
            &scalar_values,
            &structural_values,
        )
        .map_err(|what| refuse_at(id, Unserved::Contract(what)))?;
        let mut substituted = Vec::with_capacity(mapped.len());
        for clause in mapped {
            substituted.push(crate::canonical::canonical_clause(clause, id)?);
        }
        crate::canonical::conjunction(substituted, id)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use terminal_check_tables::RefusalReason;

    #[test]
    fn missing_clause_dispatch_row_refuses_as_foreign_identity() {
        let typed = crate::source_state::TypedTrees::default();
        let program = Program::new(&typed, false);
        let machine = MachineId::new(1).unwrap();
        let dispatch = crate::source_state::StaticRequirementDispatch {
            requirement: SymbolHandle::invalid(),
            realization_machine: SymbolHandle::invalid(),
            realization_state: SymbolHandle::invalid(),
            ..Default::default()
        };
        let refusal = program.dispatched_row(machine, &dispatch).unwrap_err();
        assert_eq!(refusal.reason, RefusalReason::ForeignIdentity);
        assert_eq!(
            refusal.detail,
            "clause dispatch names no implementation row"
        );
    }

    #[test]
    fn callback_result_relation_and_applied_boolean_comparison_reject_mismatched_types() {
        use crate::source_state::TypedTrees;
        use crate::source_state::expression::{ExpressionNode, NamePath, TableCallExpression};
        use crate::source_state::machine::Machine;
        use crate::source_state::name::Identifier;
        use crate::source_state::signature::StateParameter;
        use crate::source_state::state::State;
        use crate::source_state::trait_definition::Conformance;
        use crate::source_state::types::TypeReferenceNode;
        use crate::source_symbols::{SymbolTableBuilder, builtin_type_symbols};
        use numeric_literals::IntegerLiteral;
        use numerics::integer_carrier::FixedInteger;
        use symbols::{BuiltinTypeAtom, SymbolKind, SymbolNameRef};

        let mut symbols = SymbolTableBuilder::new();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = symbols.insert_children(
            root,
            builtin_type_symbols().into_iter().chain([
                (SymbolKind::Machine, SymbolNameRef::Static("cb")),
                (SymbolKind::State, SymbolNameRef::Static("cb")),
                (SymbolKind::Parameter, SymbolNameRef::Static("x")),
                (SymbolKind::Conformance, SymbolNameRef::Static("C")),
            ]),
        );
        let handles: Vec<_> = children.handles().collect();
        let base = symbols::BUILTIN_TYPE_COUNT;
        let cb_sym = handles[base];
        let cb_state = handles[base + 1];
        let cb_param = handles[base + 2];
        let conf_sym = handles[base + 3];

        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let u64_sym = typed
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::Integer(FixedInteger::unsigned(64)))
            .expect("u64 builtin");
        let bool_sym = typed
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::Bool)
            .expect("bool builtin");
        let u64_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: u64_sym,
            name: Identifier::generated("u64"),
        });
        let bool_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: bool_sym,
            name: Identifier::generated("bool"),
        });
        let params = typed.state_parameters.insert_many([StateParameter {
            symbol: cb_param,
            name: Identifier::generated("x"),
            type_reference: u64_ref,
            ..Default::default()
        }]);
        let states = typed.machine_states.insert_many([State {
            symbol: cb_state,
            name: Identifier::generated("cb"),
            parameters: params,
            return_type: bool_ref,
            ..Default::default()
        }]);
        typed.push_machine(Machine {
            symbol: cb_sym,
            name: Identifier::generated("cb"),
            states,
            ..Default::default()
        });
        typed.push_conformance(Conformance {
            symbol: conf_sym,
            ..Default::default()
        });

        let lit_one = typed
            .expression_table
            .insert(ExpressionNode::Integer(IntegerLiteral::from_value(1)));
        let lit_true = typed.expression_table.insert(ExpressionNode::Boolean(true));
        let x_expr = typed.expression_table.insert_name_path(&NamePath::resolved(
            vec![Identifier::generated("x")],
            cb_param,
            cb_param,
        ));
        let conf_receiver = typed.expression_table.insert_name_path(&NamePath::resolved(
            vec![Identifier::generated("C")],
            conf_sym,
            conf_sym,
        ));
        let good_args = typed
            .expression_table
            .insert_expression_handles([lit_one, lit_true]);
        let bad_args = typed
            .expression_table
            .insert_expression_handles([lit_true, lit_true]);
        let good_call = TableCallExpression {
            receiver: conf_receiver,
            callback_result_relation: cb_sym,
            arguments: good_args,
            ..Default::default()
        };
        let bad_call = TableCallExpression {
            callback_result_relation: cb_sym,
            arguments: bad_args,
            ..Default::default()
        };
        let good_call_expr = typed
            .expression_table
            .insert(ExpressionNode::Call(Box::new(good_call.clone())));

        let mut program = Program::new(&typed, false);
        let id = MachineId::new(1).expect("nonzero machine id");
        let u64_ty =
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .expect("u64 integer type");
        let bound = [(
            cb_param,
            ScalarTerm::Value {
                id: semantic_vocabulary::ValueId::new(1).expect("nonzero value id"),
                scalar_type: ScalarType::Integer(u64_ty),
            },
        )];
        let scope = ClauseScope {
            slots: &[],
            values: &[],
            bound: &bound,
            owner: cb_state,
            result: ResultTerm::Absent("test"),
            subject: None,
            formal_fields: false,
            logical: None,
        };

        // Positive: matching `(u64, bool)` arguments succeed.
        let ok = program
            .callback_result_relation_proposition(id, &scope, &good_call)
            .expect("matching callback result relation arguments must succeed");
        assert_eq!(ok, Proposition::Truth);

        // Negative: passing `bool` where `u64` is expected rejects as a Violation.
        let err = program
            .callback_result_relation_proposition(id, &scope, &bad_call)
            .expect_err("mismatched scalar type must refuse");
        assert_eq!(err.reason, RefusalReason::Violation, "{err:?}");

        // Positive: comparing a proposition-valued call against `true` succeeds.
        let ok_cmp = program
            .applied_boolean_comparison(id, &scope, BinaryOperator::Equal, good_call_expr, lit_true)
            .expect("proposition compared with true must succeed");
        assert!(ok_cmp.is_some());

        // Negative: comparing a proposition-valued call against a u64 scalar rejects as a Violation.
        let bad_cmp = program
            .applied_boolean_comparison(id, &scope, BinaryOperator::Equal, good_call_expr, x_expr)
            .expect_err("proposition compared with non-Boolean must refuse");
        assert_eq!(bad_cmp.reason, RefusalReason::Violation, "{bad_cmp:?}");
        assert_eq!(bad_cmp.detail, "applied comparison equals no truth value");
    }
}
