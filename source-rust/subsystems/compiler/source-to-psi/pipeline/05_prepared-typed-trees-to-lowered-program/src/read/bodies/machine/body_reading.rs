use super::*;

impl<'t> Program<'t> {
    // The outer caller may only receive a refusal, without the partial machine
    // roster. Keep the actual declaration here, where its identity is known:
    // its name, and its position when the refused construct has none of its
    // own, so the diagnostic leads to the file, line and column even inside
    // a dependency. The innermost declaration read places the refusal; an
    // outer one only adds its name.
    pub(in crate::read) fn read_failure_at(
        &self,
        mut refusal: terminal_check_tables::Refusal,
        declaration: SymbolHandle,
        part: &str,
    ) -> terminal_check_tables::Refusal {
        refusal.detail.push_str(&format!(
            " while reading {part} of `{}`",
            self.typed.symbols.display_path(declaration, "::")
        ));
        if refusal.source_span.is_none() {
            refusal.source_span = self
                .typed
                .symbols
                .symbol_provenance_source_span(declaration)
                .filter(|span| *span != source_text::SourceSpan::default());
        }
        refusal
    }

    pub(super) fn read_body(&mut self, id: MachineId, symbol: SymbolHandle) -> Checked<Body> {
        let typed = self.typed;
        let signature =
            terminal_check_tables::row(&self.signatures, id, id, Construct::Machine)?.clone();
        // A requirement has no statement to read: its formals and nothing.
        if self.requirements.contains(&id) {
            return Ok(Body {
                assembly_target_requirement: Default::default(),
                slots: signature.parameters,
                statements: Vec::new(),
            });
        }
        let (machine, state) = self.declaration(id, symbol)?;
        // An admission claim has no statement to read: the signature states
        // its `ensures` as an assumed law.
        if self.mathematical && self.is_admission_claim(machine.symbol) {
            return Ok(Body {
                assembly_target_requirement: Default::default(),
                slots: signature.parameters,
                statements: Vec::new(),
            });
        }
        // A theorem over indexed data is an induction over its evidence,
        // read from its own body and not lowered (`families`).
        if self.mathematical && self.is_family_theorem(machine) {
            let theorem = self.family_theorem(id, machine, state)?;
            self.family_theorems.push((id, theorem));
            return Ok(Body {
                assembly_target_requirement: Default::default(),
                slots: signature.parameters,
                statements: Vec::new(),
            });
        }
        // A machine that runs cites such a theorem by calling it. The
        // call does nothing: the theorem is its formals and its contract,
        // and the mathematical signature judges what it guarantees
        // (`families`), so there is no body to read here.
        if self.is_family_theorem(machine) {
            return Ok(Body {
                assembly_target_requirement: Default::default(),
                slots: signature.parameters,
                statements: Vec::new(),
            });
        }
        // An operation on a quotient given by an operation on its
        // representatives has nothing to lower: the signature judges the
        // theorems it selects (`quotients`).
        if self.mathematical
            && let Some(lifted) = self.lifted_operation(id, state)?
        {
            self.lifted_operations.push((id, lifted));
            return Ok(Body {
                assembly_target_requirement: Default::default(),
                slots: signature.parameters,
                statements: Vec::new(),
            });
        }
        let row = self.machine_rows.get(id).ok_or_else(|| missing_row(id))?;
        self.scope.clone_from(&row.context.scope);
        self.source_scope.clone_from(&row.context.source_scope);
        let opened_witnesses: Vec<SymbolHandle> = typed
            .package_openings
            .iter()
            .filter(|(_, opening)| opening.state == state.symbol)
            .flat_map(|(_, opening)| opening.witnesses.iter())
            .filter_map(|(_, witness)| {
                typed
                    .type_reference_table
                    .contains_type_reference(*witness)
                    .then(|| {
                        typed
                            .type_reference_table
                            .type_reference(*witness)
                            .as_named_symbol()
                    })
                    .flatten()
            })
            .collect();
        if !opened_witnesses.is_empty() {
            let mut source = (*self.source_scope).clone();
            source.rigid_parameters.extend(opened_witnesses);
            self.source_scope = std::sync::Arc::new(source);
        }
        self.const_scope.clone_from(&row.context.const_scope);
        self.open_extents.clone_from(&row.context.open_extents);
        self.rigid_carriers.clone_from(&row.context.rigid_carriers);
        let synthetic_width_binders = row.context.synthetic_width_binders;
        let open_extents = row.context.open_extents.len();
        self.lifetime_owner = symbol;
        let formals = span(
            |span| typed.state_parameters.span(span),
            state.parameters,
            id,
            "parameter span",
        )?;
        // A generic check form's value parameters are the formals after the
        // authored ones, as its signature was read.
        let mut binders = if row.context.value_parameters == 0 {
            Vec::new()
        } else {
            self.value_binders(id, machine)?
        };
        if synthetic_width_binders > 0 {
            let width_scalar = semantic_vocabulary::ScalarType::Integer(
                semantic_vocabulary::IntegerType::width_binder(),
            );
            for index in 0..synthetic_width_binders {
                binders.push(ValueBinder {
                    symbol: SymbolHandle::invalid(),
                    name: format!("__carrier_width_{index}"),
                    value_type: ValueType::plain(width_scalar),
                });
            }
        }
        binders.extend((0..open_extents).map(crate::read::machine::open_extent_binder));
        if formals.len() + binders.len() != signature.parameters.len() {
            return Err(refuse_at(
                id,
                Unserved::Machine("formals that differ from the signature's"),
            ));
        }
        let mut slot_names: Vec<String> = formals
            .iter()
            .map(|formal| formal.name.as_str().to_owned())
            .chain(binders.iter().map(|binder| binder.name.clone()))
            .collect();
        let mut slots: Vec<Slot> = formals
            .iter()
            .map(|formal| (formal.symbol, formal.is_mutable))
            .chain(binders.iter().map(|binder| (binder.symbol, false)))
            .zip(&signature.parameters)
            .enumerate()
            .map(|(position, ((symbol, is_mutable), value_type))| {
                // A borrowed formal names the caller's storage: a scalar
                // referent is read and stored in place like a home, a record
                // referent like a record formal's root; `@mutable` lets the body
                // store into it, `&` does not.
                //
                // A `mutable` formal that holds its own value is the callee's
                // own storage, initialised from the argument, and is
                // assigned and stored into as a `mutable` local is: a scalar is
                // rebound to the assigned value, so the formal's entry
                // value keeps its identity and every entry fact stays a
                // fact about that value only (fact_validity.md: "Current
                // body values are not entry snapshots"); a record is stored
                // into by field in its own parameter place, which holds the
                // copy the call passed.
                let borrowed = signature
                    .borrowed(position)
                    .map(|reference| reference.access);
                Slot {
                    symbol,
                    value_type: *value_type,
                    assignable: match borrowed {
                        Some(access) => access.is_exclusive(),
                        None => is_mutable,
                    },
                    homed: !signature.is_erased(position)
                        && borrowed.is_some()
                        && value_type.scalar().is_some(),
                    // Case analysis in the kernel demands a term but never a runtime value.
                    erased: signature.is_erased(position)
                        && !(self.mathematical && self.in_named_law(machine)),
                    borrowed,
                    borrowed_regions: signature
                        .borrowed(position)
                        .map_or(crate::body::Regions::NONE, |reference| reference.regions),
                }
            })
            .collect();
        let ranking = self.ranking(id, machine, &slots)?;
        self.signatures
            .get_mut(id)
            .ok_or_else(|| refuse_at(id, Unserved::Machine("missing signature")))?
            .ranking = ranking;
        let statements = typed.statement_table.statements(state.statement_nodes);
        if let Some(names) = self.machine_names_mut(id) {
            for (position, statement) in statements.iter().enumerate() {
                if let StatementNode::Transition(transition) = statement {
                    names.exits.push((transition.source_span, position));
                }
            }
            names.fall_off = match statements.last() {
                Some(StatementNode::Expression(_)) => statements.len() - 1,
                _ => statements.len(),
            };
        }
        let mut body = Vec::with_capacity(statements.len());
        // A `mutable` parameter that holds a shared view is a working
        // binding the body may replace (state_contracts.md, "Contract
        // inputs and working values"). The formal's own slot names the
        // caller's descriptor, which has no stored value to replace, so the
        // body gets a local of the same name that starts as a copy of that
        // view. Contracts were read against the formal and keep naming the
        // supplied input. Stage 01 also marks an exclusive reference
        // mutable; that formal names the caller's storage and gets no copy.
        for (position, formal) in formals.iter().enumerate() {
            if !formal.is_mutable
                || slots[position].borrowed != Some(language_core::ReferenceAccess::Shared)
            {
                continue;
            }
            let value_type = slots[position].value_type;
            body.push(Statement::Bind {
                slot: slots.len(),
                value: crate::Expression {
                    call_context: None,
                    kind: ExpressionKind::Slot(position),
                    result: Some(value_type),
                    source: SourceOrigin::Unpositioned(crate::Unpositioned::MachineEntry),
                },
            });
            slots.push(Slot {
                symbol: formal.symbol,
                value_type,
                assignable: true,
                homed: false,
                erased: false,
                borrowed: None,
                borrowed_regions: crate::body::Regions::NONE,
            });
            slot_names.push(formal.name.as_str().to_owned());
        }
        let mut completed = false;
        // Set once an arm whose guard closed type equations decide as true
        // has completed the machine: the arms after it are the branches of
        // other types, which no value of this application reaches. They are
        // left unread, because they are typed under an equation that is
        // false here (`threshold<u32>` still holds the arm that returns a
        // `u64`).
        let mut statically_completed = false;
        // Set when a runtime-unconditional arm completed the machine. A later
        // arm is an unreachable branch: accepted with a warning and never
        // executed (state_contracts.md, "Unreachable branches"), so it is
        // left unread like a statically completed one.
        let mut unconditional_arm = None;
        self.static_truths.clear();
        let mut position = 0;
        while let Some(statement) = statements.get(position) {
            let handle = state
                .statement_nodes
                .handle_at(u32::try_from(position).map_err(|_| {
                    refuse_at(
                        id,
                        Unserved::Statement("statement position exceeds its source arena"),
                    )
                })?);
            if statically_completed && let StatementNode::Transition(transition) = statement {
                // A later closed type predicate still has checked operators.
                // This specialization reads neither a runtime guard nor its target.
                let read = match transition.guard {
                    crate::source_state::statement::TransitionGuardNode::When(guard)
                        if matches!(
                            self.read_static_truth(
                                id,
                                symbol,
                                guard,
                                crate::read::types::Reading::Value
                            )?,
                            Some(crate::read::types::TypeTruth::Known(_))
                        ) =>
                    {
                        TransitionRead::Guard
                    }
                    _ => TransitionRead::None,
                };
                self.completed_operators
                    .record_transition(machine.symbol, handle, read);
                position += 1;
                continue;
            }
            if let (Some(earlier), StatementNode::Transition(transition)) =
                (unconditional_arm, statement)
            {
                self.completed_operators.record_transition(
                    machine.symbol,
                    handle,
                    TransitionRead::None,
                );
                if let Some(names) = self.machine_names_mut(id) {
                    names
                        .shadowed_patterns
                        .push((transition.source_span, earlier));
                }
                position += 1;
                continue;
            }
            if completed {
                return Err(refuse_at(
                    id,
                    Unserved::Completion("statement after an unconditional arm"),
                ));
            }
            let last = position + 1 == statements.len();
            // A statement skipped by `continue` may still have read a block.
            self.join_block_slots(&mut slots, &mut slot_names);
            self.block_slot_base = slots.len();
            let read = match statement {
                StatementNode::Assembly(
                    crate::source_state::statement::AssemblyControlPoint::Entry(graph),
                ) => {
                    let graph = typed.statement_table.assembly(*graph);
                    let end = position + 1 + graph.statement_count as usize;
                    let local = statements.get(position + 1..end).ok_or_else(|| {
                        refuse_at(
                            id,
                            Unserved::Statement("assembly outside the containing statement body"),
                        )
                    })?;
                    let (assembly, returns) = self.assembly_machine(
                        id,
                        state.symbol,
                        &slots,
                        graph,
                        local,
                        signature.result,
                    )?;
                    body.extend(assembly);
                    completed = returns;
                    position = end;
                    continue;
                }
                StatementNode::Assembly(_) => {
                    return Err(refuse_at(id, Unserved::Statement("assembly")));
                }
                StatementNode::AssemblyFact(_) => {
                    return Err(refuse_at(id, Unserved::Statement("assembly fact")));
                }
                StatementNode::Assignment(assignment) => self.assignment(id, &slots, assignment)?,
                StatementNode::Call(call) => {
                    if let Some((statement, _)) = self.assembly_call_statement(id, &slots, call)? {
                        statement
                    } else {
                        let called = self.call_statement_at(
                            id,
                            &slots,
                            state
                                .statement_nodes
                                .handle_at(u32::try_from(position).map_err(|_| {
                                    refuse_at(
                                        id,
                                        Unserved::Statement("statement coordinate overflows"),
                                    )
                                })?),
                        )?;
                        Statement::Evaluate {
                            expression: called,
                            discards_result: call.discards_result,
                        }
                    }
                }
                StatementNode::Evaluate {
                    expression,
                    discards_result,
                } => self.evaluated_expression(id, &slots, *expression, *discards_result)?,
                StatementNode::Expression(expression) => {
                    let expected = if last { signature.result } else { None };
                    let mut expression = self.expression(id, &slots, *expression, expected)?;
                    // The expression is the whole statement, or the machine's
                    // terminal expression: both are suspension positions.
                    crate::lower::operational::boundary(&mut expression);
                    match (last, signature.result) {
                        (true, Some(result)) => {
                            if !expression.diverges()
                                && !self.agrees(expression.result, Some(result))
                            {
                                match self.transport_record_expression(id, expression, result) {
                                    Ok(transported) => expression = transported,
                                    Err(original) => {
                                        return Err(self.mistyped(
                                            id,
                                            original.source,
                                            crate::read::rejections::Destination::Result,
                                            Some(result),
                                            original.result,
                                            "final value type",
                                        ));
                                    }
                                }
                            }
                            completed = true;
                            if let (Some(names), Some(span)) =
                                (self.machine_names_mut(id), expression.source.span())
                            {
                                names.exits.push((span, position));
                            }
                            Statement::Arm {
                                guard: ArmGuard::Always,
                                source: expression.source,
                                target: Target::Value(expression),
                            }
                        }
                        (false, _) | (true, None) => Statement::Evaluate {
                            expression,
                            discards_result: false,
                        },
                    }
                }
                StatementNode::LocalData(local)
                    if local.role == language_core::LocalBindingRole::RecordPattern =>
                {
                    // A nominal owned pattern ends its wrapper before the
                    // following field bindings. Other markers bind nothing.
                    let decomposition = self.record_pattern(id, &slots, local)?;
                    if let Some(statement) = decomposition {
                        // The common tail advances this real event. The next
                        // statement is the first component binding, not part
                        // of the marker, and must still enter the slot scope.
                        statement
                    } else {
                        position += 1;
                        continue;
                    }
                }
                StatementNode::LocalData(local)
                    if local.role == language_core::LocalBindingRole::AtomicObservedResult =>
                {
                    let (slot, statement) =
                        self.atomic_binding(id, &slots, local, statements.get(position + 1))?;
                    self.join_block_slots(&mut slots, &mut slot_names);
                    slots.push(slot);
                    slot_names.push(local.name.as_str().to_owned());
                    position += 1;
                    statement
                }
                StatementNode::LocalData(local) => {
                    let checks =
                        self.type_const_argument_checks(id, &slots, local)
                            .map_err(|refusal| {
                                self.read_failure_at(refusal, local.symbol, "the local binding")
                            })?;
                    body.extend(checks);
                    let (slot, statement) = self.local(id, &slots, local).map_err(|refusal| {
                        self.read_failure_at(refusal, local.symbol, "the local binding")
                    })?;
                    if !local.is_mutable
                        && let Some(truth) = self.static_truth(local.initial_value)
                    {
                        self.static_truths.push((local.symbol, truth));
                    }
                    self.join_block_slots(&mut slots, &mut slot_names);
                    slots.push(slot);
                    slot_names.push(local.name.as_str().to_owned());
                    statement
                }
                // A case arm starts a dispatch over a sum, which takes the
                // whole run of arms and completes the machine.
                StatementNode::Transition(transition) if self.case_arm(transition) => {
                    let (dispatch, taken) = self.dispatch(
                        id,
                        &slots,
                        state.statement_nodes.handles().skip(position),
                        signature.result,
                    )?;
                    completed = true;
                    position += taken.saturating_sub(1);
                    dispatch
                }
                StatementNode::Transition(transition) => {
                    // An arm whose guard closed type equations decide: a
                    // false one is the branch of another type and is left
                    // unread; a true one is taken unconditionally.
                    let decided = match transition.guard {
                        crate::source_state::statement::TransitionGuardNode::When(guard) => {
                            self.static_truth(guard)
                        }
                        crate::source_state::statement::TransitionGuardNode::Always => None,
                    };
                    self.completed_operators.record_transition(
                        machine.symbol,
                        handle,
                        if decided == Some(false) {
                            TransitionRead::Guard
                        } else {
                            TransitionRead::GuardAndTarget
                        },
                    );
                    if decided == Some(false) {
                        self.transition_predicate(id, &slots, transition)?;
                        position += 1;
                        continue;
                    }
                    let (guard, target) = self.transition(id, &slots, handle, signature.result)?;
                    let guard = match (decided, guard) {
                        (Some(true), _) => {
                            statically_completed = true;
                            ArmGuard::Always
                        }
                        (_, None) => ArmGuard::Always,
                        (_, Some(condition)) if transition.ends_dispatch => {
                            ArmGuard::Final(condition)
                        }
                        (_, Some(condition)) => ArmGuard::When(condition),
                    };
                    completed = guard.closes_dispatch();
                    if matches!(guard, ArmGuard::Always) && !statically_completed {
                        unconditional_arm = Some(transition.source_span);
                    }
                    Statement::Arm {
                        guard,
                        target,
                        source: SourceOrigin::of(transition.source_span),
                    }
                }
            };
            self.join_block_slots(&mut slots, &mut slot_names);
            body.push(read);
            position += 1;
        }
        self.join_block_slots(&mut slots, &mut slot_names);
        // Only runtime bodies lower recursion to loops. A mathematical
        // body's final self-call is a citation of its own law, which the
        // law reader reads as a statement.
        if !completed && signature.result.is_none() && !self.mathematical {
            complete_with_final_unit_call(&mut body);
        }
        if let Some(names) = self.machine_names_mut(id) {
            for statement in &body {
                bindings(statement, &slot_names, &mut names.bindings);
                value_exits(statement, &mut names.exits);
            }
        }
        branch_on_conjunction_subjects(&mut body, &slot_names);
        self.admitted_bodies.include(machine.symbol);
        Ok(Body {
            assembly_target_requirement: machine.assembly_target_requirement,
            slots: slots.iter().map(|slot| slot.value_type).collect(),
            statements: body,
        })
    }
}

impl Program<'_> {
    /// The block locals the statement just read bound take their numbered
    /// slots after the body's, before the statement's own binding.
    pub(super) fn join_block_slots(&mut self, slots: &mut Vec<Slot>, slot_names: &mut Vec<String>) {
        for (slot, name) in self.block_slots.drain(..) {
            slots.push(slot);
            slot_names.push(name);
        }
    }
}

/// A Unit machine whose last statement calls another Unit machine ends with
/// that call: nothing runs after it, and its Unit result is the machine's.
/// `step(v) { countdown(v - 1); }` therefore means `-> countdown(v - 1)`,
/// a call in terminal position, and a recursive cycle through it lowers to
/// a loop like any other tail call (`wiki/spec/language/termination.md`,
/// "Calls and productive loops"). Left as an evaluated statement, the call
/// looked like recursion whose result the caller still used, which runtime
/// lowering must refuse. Only a statically named machine qualifies: an
/// indirect call never forms a loop edge, and a discarded non-Unit result
/// is not the caller's result.
fn complete_with_final_unit_call(body: &mut [Statement]) {
    let Some(last) = body.last_mut() else {
        return;
    };
    let Statement::Evaluate {
        expression,
        discards_result: false,
    } = last
    else {
        return;
    };
    if expression.result.is_some()
        || !matches!(
            &expression.kind,
            ExpressionKind::Call {
                callee: crate::body::CallTarget::Machine(_),
                ..
            }
        )
    {
        return;
    }
    let expression = expression.clone();
    *last = Statement::Arm {
        guard: ArmGuard::Always,
        source: expression.source,
        target: Target::Value(expression),
    };
}

/// A two-way Boolean transition whose subject is a conjunction tests the
/// subject where the transition stands, operand by operand. Stage 02 binds
/// every transition subject to a temporary first, which joins the operands
/// into one value before the arms branch on it; the `true` arm was then
/// reached by an edge no operand's block dominates, so what an operand
/// evaluated (a call's guarantee, a read's equation) was not known in the
/// arm it selected. The temporary has no other reader: its second arm takes
/// every remaining arrival, as `_` or as the complementary `false`.
fn branch_on_conjunction_subjects(body: &mut Vec<Statement>, slot_names: &[String]) {
    fn tests(guard: &Expression, slot: usize, expected: bool) -> bool {
        matches!(
            &guard.kind,
            ExpressionKind::Strict {
                operation: crate::body::Strict::Equal,
                left,
                right,
                ..
            } if matches!(left.kind, ExpressionKind::Slot(tested) if tested == slot)
                && matches!(right.kind, ExpressionKind::Boolean(value) if value == expected)
        )
    }
    let mut at = 0;
    while at + 2 < body.len() {
        let subject = match (&body[at], &body[at + 1], &body[at + 2]) {
            (
                Statement::Bind { slot, value },
                Statement::Arm {
                    guard: ArmGuard::When(selected),
                    ..
                },
                Statement::Arm {
                    guard: remaining, ..
                },
            ) => {
                slot_names
                    .get(*slot)
                    .is_some_and(|name| name.starts_with("__transition_subject#"))
                    && matches!(
                        value.kind,
                        ExpressionKind::ShortCircuit {
                            conjunction: true,
                            ..
                        }
                    )
                    && tests(selected, *slot, true)
                    && match remaining {
                        ArmGuard::Always => true,
                        ArmGuard::When(guard) | ArmGuard::Final(guard) => {
                            tests(guard, *slot, false)
                        }
                    }
            }
            _ => false,
        };
        if subject {
            let Statement::Bind { value, .. } = body.remove(at) else {
                unreachable!("the matched statement is the subject binding")
            };
            let Statement::Arm { guard, .. } = &mut body[at] else {
                unreachable!("the matched statement is the `true` arm")
            };
            *guard = ArmGuard::When(value);
            let Statement::Arm { guard, .. } = &mut body[at + 1] else {
                unreachable!("the matched statement is the remaining arm")
            };
            *guard = ArmGuard::Always;
        }
        at += 1;
    }
}

/// Whether a formal is a `mutable` binding of its own value. Stage 01 also marks
/// `x: @mutable T` mutable, for the reference's exclusivity; that formal names
/// the caller's storage and is not a binding the body may replace.
pub(super) fn mutable_formal(
    formal: &StateParameter,
    borrowed: Option<language_core::ReferenceAccess>,
) -> bool {
    formal.is_mutable && borrowed.is_none()
}

/// Every span of a value expression whose result a binder receives, with
/// that binder (`MachineNames::bindings`): a whole-value binding receives
/// its expression into the slot's name, and an arm's value is the return
/// value. A guard, a store and an expression evaluated for effect have no
/// binder.
fn bindings(statement: &Statement, slot_names: &[String], out: &mut Vec<(SourceSpan, Binder)>) {
    match statement {
        Statement::Observe { slot, value } | Statement::Bind { slot, value } => {
            if let Some(name) = slot_names.get(*slot) {
                spans(value, &Binder::Local(name.clone()), out);
            }
        }
        Statement::Arm { target, .. } => target_spans(target, out),
        Statement::Dispatch { arms, default, .. } => {
            for (_, target, _) in arms {
                target_spans(target, out);
            }
            if let Some((target, _)) = default {
                target_spans(target, out);
            }
        }
        Statement::AssemblyRegister { .. }
        | Statement::AssemblyAdjacent { .. }
        | Statement::AssemblyGraph { .. }
        | Statement::RegisterAccess { .. }
        | Statement::GlobalDescriptorTable { .. }
        | Statement::CaptureReference { .. }
        | Statement::Decompose { .. }
        | Statement::ProveCase { .. }
        | Statement::Declare { .. }
        | Statement::Witness { .. }
        | Statement::Store { .. }
        | Statement::Evaluate { .. } => {}
    }
}

/// A value exit completes at its value expression's span rather than its
/// arm's, so each one takes the statement position of the arm it ends
/// (`MachineNames::exits`).
fn value_exits(statement: &Statement, exits: &mut Vec<(SourceSpan, usize)>) {
    let arms: Vec<(&Target, SourceOrigin)> = match statement {
        Statement::Arm { target, source, .. } => vec![(target, *source)],
        Statement::Dispatch { arms, default, .. } => arms
            .iter()
            .map(|(_, target, source)| (target, *source))
            .chain(default.iter().map(|(target, source)| (target, *source)))
            .collect(),
        Statement::AssemblyRegister { .. }
        | Statement::AssemblyAdjacent { .. }
        | Statement::AssemblyGraph { .. }
        | Statement::RegisterAccess { .. }
        | Statement::GlobalDescriptorTable { .. }
        | Statement::CaptureReference { .. }
        | Statement::Decompose { .. }
        | Statement::ProveCase { .. }
        | Statement::Declare { .. }
        | Statement::Witness { .. }
        | Statement::Observe { .. }
        | Statement::Bind { .. }
        | Statement::Store { .. }
        | Statement::Evaluate { .. } => Vec::new(),
    };
    for (target, arm) in arms {
        let (Target::Value(value) | Target::AssemblyReturn(_, value), Some(arm)) =
            (target, arm.span())
        else {
            continue;
        };
        let Some(span) = value.source.span() else {
            continue;
        };
        let position = exits
            .iter()
            .find(|(exit, _)| *exit == arm)
            .map(|(_, position)| *position);
        if let Some(position) = position {
            exits.push((span, position));
        }
    }
}

fn target_spans(target: &Target, out: &mut Vec<(SourceSpan, Binder)>) {
    if let Target::Value(value) | Target::AssemblyReturn(_, value) = target {
        spans(value, &Binder::ReturnValue, out);
    }
}

fn spans(expression: &Expression, binder: &Binder, out: &mut Vec<(SourceSpan, Binder)>) {
    if let Some(span) = expression.source.span() {
        out.push((span, binder.clone()));
    }
    match &expression.kind {
        ExpressionKind::TheoremApplication { arguments, .. }
        | ExpressionKind::Applied { arguments, .. } => {
            for argument in arguments {
                spans(argument, binder, out);
            }
        }
        ExpressionKind::Atomic(operation) => {
            for operand in operation.inputs() {
                spans(operand, binder, out);
            }
        }
        ExpressionKind::RegisterAccess { inputs, .. } => {
            for input in inputs {
                spans(input, binder, out);
            }
        }
        ExpressionKind::DescriptorControl(operation) => {
            for (input, _) in operation.inputs() {
                spans(input, binder, out);
            }
        }
        ExpressionKind::SavedSubject(_)
        | ExpressionKind::Integer(_)
        | ExpressionKind::WideInteger(_)
        | ExpressionKind::Float(_)
        | ExpressionKind::ErasedApplication(_)
        | ExpressionKind::ScalarApplication { .. }
        | ExpressionKind::ByteLiteral(_)
        | ExpressionKind::MachineValue { .. }
        | ExpressionKind::NativeCodeLayout { .. }
        | ExpressionKind::MachineAddress { .. }
        | ExpressionKind::Zero
        | ExpressionKind::Boolean(_)
        | ExpressionKind::Slot(_) => {}
        ExpressionKind::PackedInteger {
            operands: elements, ..
        }
        | ExpressionKind::Array { elements } => {
            for element in elements {
                spans(element, binder, out);
            }
        }
        ExpressionKind::CollectionSubslice {
            base, start, end, ..
        } => {
            for operand in std::iter::once(base.as_ref())
                .chain(start.as_deref())
                .chain(end.as_deref())
            {
                spans(operand, binder, out);
            }
        }
        ExpressionKind::Index { base, index, .. }
        | ExpressionKind::ByteElement { base, index, .. } => {
            spans(base, binder, out);
            spans(index, binder, out);
        }
        ExpressionKind::Record { fields, .. } | ExpressionKind::Case { fields, .. } => {
            for (_, field) in fields {
                spans(field, binder, out);
            }
        }
        ExpressionKind::Field { base, .. }
        | ExpressionKind::Payload { base, .. }
        | ExpressionKind::CollectionView { base, .. }
        | ExpressionKind::CollectionFixedArray { base, .. }
        | ExpressionKind::StorageLocation { place: base, .. }
        | ExpressionKind::CollectionMeasure { base, .. }
        | ExpressionKind::ByteSequencePredicate { base, .. } => {
            spans(base, binder, out);
        }
        ExpressionKind::IsCase { subject, .. } => spans(subject, binder, out),
        ExpressionKind::Block { value, .. } => {
            if let Some(value) = value {
                spans(value, binder, out);
            }
        }
        ExpressionKind::Borrow { place, .. }
        | ExpressionKind::EstablishAccessReference { place, .. } => spans(place, binder, out),
        ExpressionKind::Match {
            subjects,
            arms,
            default,
            ..
        } => {
            for subject in subjects {
                spans(&subject.value, binder, out);
            }
            for (_, arm) in arms {
                spans(arm, binder, out);
            }
            if let Some(default) = default {
                spans(default, binder, out);
            }
        }
        ExpressionKind::TestMembership {
            subject: left,
            predicate: right,
            ..
        }
        | ExpressionKind::Strict { left, right, .. }
        | ExpressionKind::ShortCircuit { left, right, .. } => {
            spans(left, binder, out);
            spans(right, binder, out);
        }
        ExpressionKind::OwnedTemporary { value: operand, .. }
        | ExpressionKind::Not(operand)
        | ExpressionKind::BitwiseNot(operand)
        | ExpressionKind::Cast(operand)
        | ExpressionKind::Requalify(operand)
        | ExpressionKind::NativeBorrow { operand, .. }
        | ExpressionKind::EstablishActivationClaim {
            committed: operand, ..
        }
        | ExpressionKind::ReleaseActivationClaim { claim: operand }
        | ExpressionKind::Referent(operand)
        | ExpressionKind::Establish { operand, .. }
        | ExpressionKind::RequireValueIndices { operand, .. } => {
            spans(operand, binder, out);
        }
        ExpressionKind::Call {
            callee, arguments, ..
        } => {
            if let Some(operand) = callee.operand() {
                spans(operand, binder, out);
            }
            for argument in arguments {
                spans(argument, binder, out);
            }
        }
    }
}
