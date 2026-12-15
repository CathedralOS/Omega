use super::*;

impl<'p> Converter<'p, '_> {
    /// How the body argues: its citations, per case when it dispatches.
    pub(super) fn script(
        &mut self,
        id: MachineId,
        body: &Body,
        formals: &[(TermHandle, u32)],
    ) -> Checked<LawProof> {
        let ranked_definition = self
            .program
            .signatures
            .get(id)
            .is_some_and(|signature| signature.result.is_some() && signature.ranking.is_some());
        if let Some(&(_, _, data, formal)) = self.fueled.iter().find(|(fueled, ..)| *fueled == id) {
            return self.script_as(id, body, formals, Some((data, formal)));
        }
        // A failed reading marks the helpers it read in place refused, so
        // the reading by induction on fuel starts from the rows before it.
        let before = ranked_definition.then(|| self.machines.clone());
        match self.script_as(id, body, formals, None) {
            // A machine with a result and a ranking may be defined on fuel.
            // Its law is then an induction on the fuel, whatever its body
            // dispatches on.
            Err(refusal) if ranked_definition => {
                // A law whose equalities do not name its own result, citing
                // itself at a computed natural, is proved by induction on
                // fuel that reaches its ranked formal.
                if self
                    .functions
                    .get(id)
                    .is_some_and(|state| matches!(state, Read::Unread))
                    && let Some(before) = before
                {
                    let after = std::mem::replace(&mut self.machines, before);
                    match self.within(id, formals) {
                        Ok(within) => {
                            self.within = Some(within);
                            return Ok(LawProof::Direct(LawCase::default()));
                        }
                        Err(_) => self.machines = after,
                    }
                }
                self.function(id)?;
                match self.fueled.iter().find(|(fueled, ..)| *fueled == id) {
                    Some(&(_, _, data, formal)) => {
                        self.script_as(id, body, formals, Some((data, formal)))
                    }
                    None => Err(refusal),
                }
            }
            read => read,
        }
    }

    pub(super) fn script_as(
        &mut self,
        id: MachineId,
        body: &Body,
        formals: &[(TermHandle, u32)],
        fuel: Option<(u32, u32)>,
    ) -> Checked<LawProof> {
        let count = formals.len();
        let (aliases, statements) = spine(body);
        let (dispatch, before) = match statements.split_last() {
            Some((
                Statement::Dispatch {
                    subject,
                    arms,
                    default,
                    ..
                },
                before,
            )) => (Some((subject, arms, default)), before),
            _ => (None, statements.as_slice()),
        };
        // A dispatch on a formal is the law's induction. Anything else is
        // an argument with no induction of its own: the citations, then a
        // split on what the body dispatches on, if it does.
        let on_formal = dispatch.as_ref().and_then(|(subject, _, default)| {
            let ExpressionKind::Slot(slot) = subject.kind else {
                return None;
            };
            let slot = aliases.get(slot).copied().unwrap_or(slot);
            (slot < count && default.is_none()).then_some(slot)
        });
        let (Some(subject), Some((_, arms, _)), None) = (on_formal, dispatch, fuel) else {
            let mut slots = self.formal_slots(count, body.slots.len());
            self.locals(id, before, &mut slots, &aliases)?;
            let scope = Scope {
                slots: &slots,
                aliases: &aliases,
                case: None,
                recursion: None,
                depth: 0,
                induction: true,
                value: None,
            };
            let mut case = LawCase::default();
            match dispatch {
                None => self.citations(id, id, before, &scope, &mut case)?,
                Some((subject, arms, default)) => self.split_case(
                    id,
                    id,
                    subject,
                    arms,
                    default.is_some(),
                    before,
                    &scope,
                    &mut case,
                )?,
            }
            return Ok(match fuel {
                // `read_laws` states the goal over the fuel for each clause.
                Some((data, formal)) => LawProof::Fuel {
                    data,
                    formal,
                    order: self.natural_order(id, data)?,
                    goal: self.signature.arena.insert(Term::Dummy),
                    script: case,
                },
                None => LawProof::Direct(case),
            });
        };
        self.ranked_on(id, subject, false)?;
        let data = formals[subject].1;
        let shape = self.shape(data);
        let (group, mutual) = if shape.is_mutual() {
            self.mutual_laws(id, &shape, data)?
        } else {
            (Vec::new(), Vec::new())
        };
        let record = self
            .data
            .iter()
            .find(|(_, entry)| *entry == data)
            .map(|(record, _)| *record)
            .expect("a declared data entry has its record");
        let declared = self.program.record_type(id, record)?;
        if arms
            .iter()
            .any(|(selector, _, _)| selector.case >= shape.cases())
        {
            return Err(foreign_signature(
                id,
                "law dispatch arm names a case outside its data",
            ));
        }
        let mut cases = Vec::with_capacity(shape.cases());
        for case in 0..shape.cases() {
            let mut selected = arms.iter().filter(|(selector, _, _)| selector.case == case);
            let (Some((selector, target, origin)), None) = (selected.next(), selected.next())
            else {
                return Err(reject_signature(
                    id,
                    "law dispatch without exactly one arm per case",
                ));
            };
            if selector.condition.is_some() {
                return Err(reject_signature(id, "law dispatch on a field value"));
            }
            // A case's terms live under the formals, then its fields.
            let arity = shape.arity(case);
            let fields: Vec<_> = (0..arity)
                .map(|field| self.variable(arity - 1 - field))
                .collect();
            let field_members: Vec<_> = (0..arity)
                .map(|field| shape.field_member(case, field))
                .collect();
            let slots: Vec<_> = (0..count)
                .map(|formal| {
                    Some(Bound {
                        term: self.variable((count - 1 - formal) as u32 + arity),
                        field: None,
                        applied: None,
                    })
                })
                .collect();
            let scope = Scope {
                slots: &slots,
                aliases: &aliases,
                case: Some((subject, case, &fields)),
                recursion: Some(Recursion {
                    machine: id,
                    subject,
                    results: &[],
                    group: &group,
                    members: &field_members,
                }),
                depth: arity,
                induction: true,
                value: None,
            };
            let mut script = LawCase {
                citations: Vec::new(),
                field_names: declared.cases()[case]
                    .fields
                    .iter()
                    .map(|field| field.identity.clone())
                    .collect(),
                source: match origin {
                    crate::SourceOrigin::Authored(span) => Some(*span),
                    _ => None,
                },
                split: None,
            };
            self.citations(id, id, before, &scope, &mut script)?;
            match target {
                Target::Unit => {}
                Target::Value(value) | Target::AssemblyReturn(_, value) => {
                    self.cite_within(id, id, value, &scope, &mut script, false)?
                }
                Target::Crash(_) => return Err(reject_signature(id, "law case that crashes")),
            }
            cases.push(script);
        }
        // A generic law's machine parameters are its first formals.
        let callables = self
            .template(id)
            .map_or(0, |template| template.callables.len());
        Ok(LawProof::Cases {
            formal: (callables + subject) as u32,
            data,
            cases,
            mutual,
        })
    }

    /// Read each case of a split inside a case of `law`. `machine` is the
    /// body that dispatches and `subject` what it dispatches on: a slot that
    /// stands for a formal of the law, for a field of an enclosing case, or
    /// for a computed value. `read` is called once per case, in declared
    /// order, with the scope of that case: the names as before and the
    /// case's fields beneath them. Returns what is split and the entry of
    /// its data.
    pub(super) fn split(
        &mut self,
        law: MachineId,
        machine: MachineId,
        subject: &Expression,
        scope: &Scope<'_>,
        mut read: impl FnMut(&mut Self, usize, &Scope<'_>) -> Checked<()>,
    ) -> Checked<(SplitSubject, u32)> {
        let ExpressionKind::Slot(slot) = subject.kind else {
            return Err(reject_signature(
                machine,
                "law dispatch on a computed subject",
            ));
        };
        let slot = scope.aliases.get(slot).copied().unwrap_or(slot);
        let slot_entry = scope.slots.get(slot).copied().ok_or_else(|| {
            foreign_signature(machine, "law dispatch slot outside its body's slots")
        })?;
        let bound = slot_entry
            .ok_or_else(|| reject_signature(machine, "law dispatch on an unbound local"))?;
        // A generic law's machine parameters are named before its formals.
        let formals = (self.formals(law)?.len()
            + self
                .template(law)
                .map_or(0, |template| template.callables.len())) as u32;
        let split = match self.signature.arena.get(bound.term) {
            Term::Variable(index) => {
                SplitSubject::Name((formals + scope.depth).checked_sub(index + 1).ok_or_else(
                    || foreign_signature(machine, "law dispatch outside the law's names"),
                )?)
            }
            _ => SplitSubject::Value(bound.term),
        };
        let Some(ValueType::Record(record, ..)) = subject.result else {
            return Err(reject_signature(
                machine,
                "law dispatch on a value without cases",
            ));
        };
        let data = self.data(machine, record)?;
        let Some(SignatureEntryKind::Data { shape, .. }) = self
            .signature
            .entries
            .get(data as usize)
            .map(|entry| &entry.kind)
        else {
            return Err(foreign_signature(
                machine,
                "law dispatch subject record has no cases",
            ));
        };
        let shape = shape.clone();
        for case in 0..shape.cases() {
            // The names so far move beneath the case's fields.
            let arity = shape.arity(case);
            if arity == 0 {
                let inner = Scope {
                    slots: scope.slots,
                    aliases: scope.aliases,
                    case: Some((slot, case, &[])),
                    recursion: scope.recursion,
                    depth: scope.depth,
                    induction: false,
                    value: None,
                };
                read(self, case, &inner)?;
                continue;
            }
            let fields: Vec<_> = (0..arity)
                .map(|field| self.variable(arity - 1 - field))
                .collect();
            let slots: Vec<_> = scope
                .slots
                .iter()
                .map(|bound| {
                    bound.map(|bound| Bound {
                        term: shift(&mut self.signature.arena, bound.term, 0, arity),
                        field: bound.field,
                        applied: bound
                            .applied
                            .map(|applied| shift(&mut self.signature.arena, applied, 0, arity)),
                    })
                })
                .collect();
            let inner = Scope {
                slots: &slots,
                aliases: scope.aliases,
                case: Some((slot, case, &fields)),
                recursion: scope.recursion,
                depth: scope.depth + arity,
                induction: false,
                value: None,
            };
            read(self, case, &inner)?;
        }
        Ok((split, data))
    }

    /// The cases of a dispatch in a law's argument, added to `script` as its
    /// split: per case, the statements before the dispatch read again in
    /// that case, then the case's own arm.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn split_case(
        &mut self,
        law: MachineId,
        machine: MachineId,
        subject: &Expression,
        arms: &[(CaseSelector, Target, crate::SourceOrigin)],
        defaulted: bool,
        before: &[&Statement],
        scope: &Scope<'_>,
        script: &mut LawCase,
    ) -> Checked<()> {
        if defaulted {
            return Err(reject_signature(machine, "law dispatch with a default arm"));
        }
        if script.split.is_some() {
            return Err(reject_signature(machine, "law case that splits twice"));
        }
        let mut cases = Vec::with_capacity(arms.len());
        let (subject, data) =
            self.split(law, machine, subject, scope, |converter, case, scope| {
                let mut selected = arms.iter().filter(|(selector, _, _)| selector.case == case);
                let (Some((selector, target, origin)), None) = (selected.next(), selected.next())
                else {
                    return Err(reject_signature(
                        machine,
                        "law dispatch without exactly one arm per case",
                    ));
                };
                if selector.condition.is_some() {
                    return Err(reject_signature(machine, "law dispatch on a field value"));
                }
                let mut nested = LawCase {
                    source: match origin {
                        crate::SourceOrigin::Authored(span) => Some(*span),
                        _ => None,
                    },
                    ..LawCase::default()
                };
                converter.citations(law, machine, before, scope, &mut nested)?;
                match target {
                    Target::Unit => {}
                    Target::Value(value) | Target::AssemblyReturn(_, value) => {
                        converter.cite_within(law, machine, value, scope, &mut nested, false)?
                    }
                    Target::Crash(_) => {
                        return Err(reject_signature(machine, "law case that crashes"));
                    }
                }
                cases.push(nested);
                Ok(())
            })?;
        if arms.len() != cases.len() {
            return Err(foreign_signature(
                machine,
                "law dispatch arm names a case outside its data",
            ));
        }
        script.split = Some(LawSplit {
            subject,
            data,
            cases,
        });
        Ok(())
    }

    /// The citations a statement list makes. `law` is the law being read and
    /// `machine` the body the statements belong to, the law's or a helper's.
    pub(super) fn citations(
        &mut self,
        law: MachineId,
        machine: MachineId,
        statements: &[&Statement],
        scope: &Scope<'_>,
        script: &mut LawCase,
    ) -> Checked<()> {
        for statement in statements.iter().copied() {
            match statement {
                Statement::Evaluate { expression, .. } => {
                    self.cite_within(law, machine, expression, scope, script, false)?
                }
                Statement::Bind { value, .. } => {
                    self.cite_within(law, machine, value, scope, script, true)?
                }
                Statement::Arm {
                    guard: ArmGuard::Always,
                    target: Target::Unit,
                    ..
                } => {}
                Statement::Arm {
                    guard: ArmGuard::Always,
                    target: Target::Value(value),
                    ..
                } => self.cite_within(law, machine, value, scope, script, false)?,
                _ => {
                    return Err(reject_signature(
                        machine,
                        "law body statement other than a citation or one dispatch",
                    ));
                }
            }
        }
        Ok(())
    }

    /// The citations an expression makes: every call in it of a machine
    /// that states a law, innermost first. `nested` says the expression is an
    /// operand of another, where a call of an ordinary function is a term
    /// and cites nothing. The value a law machine returns is such a term too:
    /// its calls are read here and its value by `read_function`.
    pub(super) fn cite_within(
        &mut self,
        law: MachineId,
        machine: MachineId,
        expression: &Expression,
        scope: &Scope<'_>,
        script: &mut LawCase,
        nested: bool,
    ) -> Checked<()> {
        let returns = self
            .program
            .signatures
            .get(machine)
            .is_some_and(|signature| signature.result.is_some());
        match &expression.kind {
            ExpressionKind::Block { statements, value } => {
                let statements = statements.iter().collect::<Vec<_>>();
                self.citations(law, machine, &statements, scope, script)?;
                if let Some(value) = value {
                    self.cite_within(law, machine, value, scope, script, nested)?;
                }
                Ok(())
            }
            ExpressionKind::Call {
                callee: CallTarget::Machine(callee),
                arguments,
                ..
            } => {
                for argument in arguments {
                    self.cite_within(law, machine, argument, scope, script, true)?;
                }
                self.cite(
                    law,
                    machine,
                    *callee,
                    &[],
                    arguments,
                    expression.source,
                    scope,
                    script,
                    nested || returns,
                )
            }
            ExpressionKind::Applied {
                head,
                machines,
                arguments,
            } => {
                for argument in arguments {
                    self.cite_within(law, machine, argument, scope, script, true)?;
                }
                match head {
                    AppliedHead::Machine(callee) => self.cite(
                        law,
                        machine,
                        *callee,
                        machines,
                        arguments,
                        expression.source,
                        scope,
                        script,
                        nested || returns,
                    ),
                    // These heads form mathematical terms. None states a
                    // law that can be cited as a standalone statement.
                    AppliedHead::Definition(_)
                    | AppliedHead::Project(_)
                    | AppliedHead::Type(_)
                    | AppliedHead::Parameter(_)
                        if nested || returns =>
                    {
                        Ok(())
                    }
                    AppliedHead::Definition(_)
                    | AppliedHead::Project(_)
                    | AppliedHead::Type(_)
                    | AppliedHead::Parameter(_) => Err(reject_signature(
                        machine,
                        "law body uses a mathematical value as a statement",
                    )),
                }
            }
            ExpressionKind::Case { fields, .. } if nested || returns => {
                for (_, operand) in fields {
                    self.cite_within(law, machine, operand, scope, script, true)?;
                }
                Ok(())
            }
            ExpressionKind::Field { base, .. } if nested || returns => {
                self.cite_within(law, machine, base, scope, script, true)
            }
            ExpressionKind::Record { fields, .. } if nested || returns => {
                for (_, operand) in fields {
                    self.cite_within(law, machine, operand, scope, script, true)?;
                }
                Ok(())
            }
            // A stored callable applied, as an operand: a term, which cites
            // what its operands cite.
            ExpressionKind::Call {
                callee: CallTarget::Selected { callable, .. },
                arguments,
                ..
            } if nested || returns => {
                self.cite_within(law, machine, callable, scope, script, true)?;
                for argument in arguments {
                    self.cite_within(law, machine, argument, scope, script, true)?;
                }
                Ok(())
            }
            ExpressionKind::Slot(_)
            | ExpressionKind::Payload { .. }
            | ExpressionKind::Integer(_)
            | ExpressionKind::CpuSupports(_)
            | ExpressionKind::Boolean(_)
            | ExpressionKind::MachineValue { .. }
                if nested || returns =>
            {
                Ok(())
            }
            _ => Err(reject_signature(
                machine,
                "law body statement other than a call",
            )),
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn cite(
        &mut self,
        law: MachineId,
        machine: MachineId,
        callee: MachineId,
        machines: &[crate::body::PassedMachine],
        arguments: &[Expression],
        source: crate::SourceOrigin,
        scope: &Scope<'_>,
        script: &mut LawCase,
        term: bool,
    ) -> Checked<()> {
        let cited = self.program.machine_signature(callee)?;
        if callee != law
            && cited.result.is_some()
            && !self.states_law(callee)
            && !self.helper(callee)
        {
            // An ordinary function. As an operand it is a term and cites
            // nothing, so its operands are not read: one may be a local
            // bound to a citation, which has no term. As a statement it
            // would say nothing. A machine on fuel cites its recursive
            // equation, when its operands are terms.
            return if term {
                self.cite_equation(machine, callee, machines, arguments, scope, script);
                Ok(())
            } else {
                Err(reject_signature(
                    machine,
                    "law body calls a machine with a result that states no law",
                ))
            };
        }
        let mut operands = Vec::with_capacity(arguments.len());
        for argument in arguments {
            operands.push(self.expression(machine, argument, scope)?);
        }
        // A generic law cites itself at machines, its own or others, ahead
        // of the arguments: the induction is over all of them.
        let passing = if self.template(law).is_some() && callee == law {
            self.passed(machine, machines, scope.depth)?
        } else {
            Vec::new()
        };
        if callee == law
            && let Some(unfolding) = self.unfolding.filter(|unfolding| unfolding.machine == law)
        {
            let next = operands
                .get(unfolding.measure)
                .ok_or_else(|| {
                    foreign_signature(machine, "recursive call without its ranked argument")
                })?
                .term;
            let Some(bound) = unfolding.bound else {
                // In a law's induction on fuel `k` that reaches its ranked
                // formal `x_r`, `x_r ∸ k = 0`: without fuel a call strictly
                // below `x_r` is unreachable, and at `S k`, where the guard
                // `x_r ∸ k = S w` runs the body, a call is within `k`, which
                // is the hypothesis's premise there.
                let ranked =
                    self.variable((unfolding.formals - 1 - unfolding.measure) as u32 + scope.depth);
                // Either lemma's premise `S e ∸ x_r = 0` is the citation's
                // descent, so a refusal of it names the citation.
                let descent = source.span();
                if !unfolding.successor {
                    script.citations.push(Citation {
                        evidence: Evidence::Statement(unfolding.exhausted),
                        arguments: vec![next, ranked],
                        descent,
                    });
                    return Ok(());
                }
                let rest = self.variable(scope.depth - 1);
                let above = self.variable(scope.depth - 2);
                script.citations.push(Citation {
                    evidence: Evidence::Statement(unfolding.step),
                    arguments: vec![next, ranked, rest, above],
                    descent,
                });
                let mut arguments = passing;
                arguments.extend(operands.iter().map(|operand| operand.term));
                script.citations.push(Citation {
                    evidence: Evidence::Hypothesis { field: 0, at: None },
                    arguments,
                    descent: None,
                });
                return Ok(());
            };
            // In the machine's recursive equation, a call is unreachable
            // without fuel, and with `p` units it is within them, so the
            // fuel bound at `p` makes it the machine at its arguments.
            if !unfolding.successor {
                script.citations.push(Citation {
                    evidence: Evidence::Statement(unfolding.exhausted),
                    arguments: vec![next],
                    descent: None,
                });
                return Ok(());
            }
            let rest = self.variable(scope.depth - 1);
            script.citations.push(Citation {
                evidence: Evidence::Statement(unfolding.step),
                arguments: vec![next, rest],
                descent: None,
            });
            let mut arguments = passing;
            arguments.push(rest);
            arguments.extend(operands.iter().map(|operand| operand.term));
            script.citations.push(Citation {
                evidence: Evidence::Statement(bound),
                arguments,
                descent: None,
            });
            return Ok(());
        }
        if callee == law && self.fueled.iter().any(|(fueled, ..)| *fueled == law) {
            // The law of a machine defined on fuel is proved by induction on
            // the fuel, so it may be cited at any arguments: the citation is
            // the law with one unit less.
            let mut arguments = passing;
            arguments.extend(operands.iter().map(|operand| operand.term));
            script.citations.push(Citation {
                evidence: Evidence::Fuel,
                arguments,
                descent: None,
            });
            return Ok(());
        }
        if let Some(recursion) = scope.recursion
            && recursion.machine == law
            && let Some((Some(member), subject)) = recursion.calls(callee)
        {
            // A law of a mutual induction at a field of the dispatched case
            // that holds its member is the block's induction hypothesis
            // there, at the citation's other arguments.
            let operand = operands.get(subject).ok_or_else(|| {
                foreign_signature(
                    machine,
                    "mutual recursive call without its subject argument",
                )
            })?;
            let at = operand.applied;
            let field = operand.field.ok_or_else(|| {
                reject_signature(
                    machine,
                    "law of a mutual induction cited at an argument that is not a field of the dispatched case",
                )
            })?;
            if recursion.members.get(field as usize).copied().flatten() != Some(member) {
                return Err(foreign_signature(
                    machine,
                    "law of a mutual induction cited at a field of another member of the block",
                ));
            }
            self.ranked_on(callee, subject, true)?;
            let arguments = operands
                .iter()
                .enumerate()
                .filter(|(position, _)| *position != subject)
                .map(|(_, operand)| operand.term)
                .collect();
            script.citations.push(Citation {
                evidence: Evidence::Hypothesis { field, at },
                arguments,
                descent: None,
            });
            return Ok(());
        }
        if callee == law {
            // The law at a field of the dispatched case is the induction
            // hypothesis. At any other argument it would be its own evidence.
            let Some(Recursion { subject, .. }) = scope.recursion else {
                return Err(reject_signature(
                    machine,
                    "law cites itself without dispatching on a formal",
                ));
            };
            let operand = operands.get(subject).ok_or_else(|| {
                foreign_signature(machine, "recursive call without its subject argument")
            })?;
            let at = operand.applied;
            let field = operand.field.ok_or_else(|| {
                reject_signature(
                    machine,
                    "law cites itself at an argument that is not a field of the dispatched case",
                )
            })?;
            self.ranked_on(law, subject, true)?;
            // A generic law's hypothesis is stated over its machine
            // parameters too, bound outside the formals: they come first.
            let mut arguments = passing;
            arguments.extend(
                operands
                    .iter()
                    .enumerate()
                    .filter(|(position, _)| *position != subject)
                    .map(|(_, operand)| operand.term),
            );
            script.citations.push(Citation {
                evidence: Evidence::Hypothesis { field, at },
                arguments,
                descent: None,
            });
            return Ok(());
        }
        let laws = self.laws(callee)?;
        if !laws.is_empty() {
            let mut arguments = self.passed(machine, machines, scope.depth)?;
            arguments.extend(operands.iter().map(|operand| operand.term));
            for cited in laws {
                script.citations.push(Citation {
                    evidence: Evidence::Statement(self.signature.laws[cited as usize].statement),
                    arguments: arguments.clone(),
                    descent: None,
                });
            }
            if callee != law
                && let Some(&(_, equation)) =
                    self.equations.iter().find(|(fueled, _)| *fueled == callee)
            {
                script.citations.push(Citation {
                    evidence: Evidence::Statement(equation),
                    arguments,
                    descent: None,
                });
            }
            return Ok(());
        }
        // A generic machine that states nothing is read in place with its
        // machine parameters standing for the machines this call passes. A
        // machine declared inside the law passes none: it shares the law's.
        let generic = match self.template(callee) {
            Some(template) if !machines.is_empty() => {
                let symbols: Vec<SymbolHandle> = template
                    .callables
                    .iter()
                    .map(|callable| callable.symbol)
                    .collect();
                if symbols.len() != machines.len() {
                    return Err(foreign_signature(
                        machine,
                        "citation of a generic mathematical machine without one machine per parameter",
                    ));
                }
                let passed = self.passed(machine, machines, 0)?;
                Some(symbols.into_iter().zip(passed).collect::<Vec<_>>())
            }
            _ => None,
        };
        let enclosing = generic.map(|scope| std::mem::replace(&mut self.callable_scope, scope));
        let read = self.cite_in_place(law, callee, &operands, scope, script);
        if let Some(enclosing) = enclosing {
            self.callable_scope = enclosing;
        }
        read
    }

    /// Cite the recursive equation of `callee`, a machine on fuel that
    /// states no law, at a call in a law's argument. Its operands are read
    /// as terms; when one is not a term, such as a local bound to a
    /// citation, the call cites nothing, as an ordinary function's does.
    pub(super) fn cite_equation(
        &mut self,
        machine: MachineId,
        callee: MachineId,
        machines: &[crate::body::PassedMachine],
        arguments: &[Expression],
        scope: &Scope<'_>,
        script: &mut LawCase,
    ) {
        let Some(&(_, equation)) = self.equations.iter().find(|(fueled, _)| *fueled == callee)
        else {
            return;
        };
        let Ok(mut actuals) = self.passed(machine, machines, scope.depth) else {
            return;
        };
        for argument in arguments {
            let Ok(operand) = self.expression(machine, argument, scope) else {
                return;
            };
            actuals.push(operand.term);
        }
        script.citations.push(Citation {
            evidence: Evidence::Statement(equation),
            arguments: actuals,
            descent: None,
        });
    }

    /// Read the body of `callee`, a machine that states nothing, in place
    /// at `operands` inside a case of `law`.
    pub(super) fn cite_in_place(
        &mut self,
        law: MachineId,
        callee: MachineId,
        operands: &[Bound],
        scope: &Scope<'_>,
        script: &mut LawCase,
    ) -> Checked<()> {
        let callee = &callee;
        // A machine that states nothing is read in place, with its formals
        // standing for the arguments of this call.
        *self.machines.get_mut(*callee).expect("row read by `laws`") = Read::Reading;
        let mut slots: Vec<_> = operands.iter().copied().map(Some).collect();
        let body = self.body(*callee)?;
        let (aliases, statements) = spine(body);
        slots.resize(slots.len().max(body.slots.len()), None);
        if let Err(refusal) = self.locals(*callee, &statements, &mut slots, &aliases) {
            *self.machines.get_mut(*callee).expect("row read by `laws`") = Read::Refused;
            return Err(refusal);
        }
        let inner = Scope {
            slots: &slots,
            aliases: &aliases,
            case: None,
            recursion: scope.recursion,
            depth: scope.depth,
            induction: scope.induction,
            value: None,
        };
        // Its last statement may dispatch: the case being read then goes on
        // by cases of what that statement dispatches on.
        let read = match statements.split_last() {
            Some((
                Statement::Dispatch {
                    subject,
                    arms,
                    default,
                    ..
                },
                before,
            )) => self.split_case(
                law,
                *callee,
                subject,
                arms,
                default.is_some(),
                before,
                &inner,
                script,
            ),
            _ => self.citations(law, *callee, &statements, &inner, script),
        };
        *self.machines.get_mut(*callee).expect("row read by `laws`") = match read {
            Ok(()) => Read::Cites { called: true },
            Err(_) => Read::Refused,
        };
        read
    }
}

#[cfg(test)]
mod tests {
    use super::super::laws::test_support::*;
    use super::*;
    use crate::body::{CaseSelector, RecordField, Signature, StorageShape};
    use crate::read::places::RecordSource;
    use terminal_check_tables::RefusalReason;

    fn origin() -> crate::SourceOrigin {
        crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent)
    }

    fn slot_expr(slot: usize, result: Option<ValueType>) -> Expression {
        Expression {
            call_context: None,
            kind: ExpressionKind::Slot(slot),
            result,
            source: origin(),
        }
    }

    #[test]
    fn scripts_positive_foreign_identities_and_violations() {
        let (typed, syms) = build_typed_trees();
        let mut program = new_program(&typed);
        let nat = add_nat_record(&mut program, &syms);

        // Plain record (no cases) to test `split` on a non-Data record entry.
        let pair_id = StructuralTypeId::new(program.records.len() as u64 + 1).expect("nonzero");
        program.records.push(record_type(
            "Pair",
            StorageShape::Record(vec![RecordField {
                id: StructuralFieldId::new(2).expect("nonzero"),
                identity: "a".to_owned(),
                value_type: ValueType::record(nat),
                byte_predicates: Default::default(),
            }]),
        ));
        program.record_sources.push(RecordSource {
            declaration: syms.pair,
            fields: vec![syms.pair_a],
            ..RecordSource::default()
        });

        let mut bodies = IdTable::default();
        let mut law_sig = Signature::unread();
        law_sig.parameters = vec![ValueType::record(nat)];
        let m_law = add_machine(
            &mut program,
            &mut bodies,
            syms.m1,
            law_sig,
            empty_body(vec![ValueType::record(nat)]),
            "nat_law",
            None,
        );
        let mut peer_sig = Signature::unread();
        peer_sig.parameters = vec![ValueType::record(nat)];
        let m_peer = add_machine(
            &mut program,
            &mut bodies,
            syms.m2,
            peer_sig,
            empty_body(vec![ValueType::record(nat)]),
            "peer_law",
            None,
        );
        let mut fn_sig = Signature::unread();
        fn_sig.parameters = vec![ValueType::record(nat)];
        fn_sig.result = Some(ValueType::record(nat));
        let m_fn = add_machine(
            &mut program,
            &mut bodies,
            syms.m3,
            fn_sig,
            empty_body(vec![ValueType::record(nat)]),
            "plain_fn",
            None,
        );
        program.template_bodies.push((
            m_peer,
            crate::read::templates::TemplateBody {
                callables: vec![
                    crate::read::templates::Callable {
                        symbol: syms.mparam,
                        name: "F".to_owned(),
                        parameters: vec![ValueType::record(nat)],
                        result: ValueType::record(nat),
                    },
                    crate::read::templates::Callable {
                        symbol: syms.external,
                        name: "G".to_owned(),
                        parameters: vec![ValueType::record(nat)],
                        result: ValueType::record(nat),
                    },
                ],
                values: Vec::new(),
                value: None,
                citations: Vec::new(),
                lowered: true,
            },
        ));

        let mut converter = new_converter(&program, &bodies, &[]);
        let nat_entry = converter.data(m_law, nat).expect("declare Nat");
        let nat_ty = converter.constant(nat_entry);
        let formals = vec![(nat_ty, nat_entry)];
        let var0 = converter.variable(0);

        // Positive: valid 2-case induction dispatch succeeds.
        let good_body = Body {
            assembly_target_requirement: Default::default(),
            slots: vec![ValueType::record(nat)],
            statements: vec![Statement::Dispatch {
                subject: slot_expr(0, Some(ValueType::record(nat))),
                arms: vec![
                    (CaseSelector::tag(0), Target::Unit, origin()),
                    (CaseSelector::tag(1), Target::Unit, origin()),
                ],
                default: None,
                source: origin(),
            }],
        };
        let proof = converter
            .script_as(m_law, &good_body, &formals, None)
            .expect("valid 2-case induction script");
        assert!(matches!(proof, LawProof::Cases { formal: 0, .. }));

        // ForeignIdentity: script_as dispatch arm with out-of-range case index.
        let bad_case_body = Body {
            assembly_target_requirement: Default::default(),
            slots: vec![ValueType::record(nat)],
            statements: vec![Statement::Dispatch {
                subject: slot_expr(0, Some(ValueType::record(nat))),
                arms: vec![
                    (CaseSelector::tag(0), Target::Unit, origin()),
                    (CaseSelector::tag(9), Target::Unit, origin()),
                ],
                default: None,
                source: origin(),
            }],
        };
        let err = converter
            .script_as(m_law, &bad_case_body, &formals, None)
            .unwrap_err();
        assert_eq!(err.reason, RefusalReason::ForeignIdentity);

        // ForeignIdentity: split with out-of-bounds slot.
        let base_slots = vec![Some(Bound {
            term: var0,
            field: None,
            applied: None,
        })];
        let base_scope = Scope {
            slots: &base_slots,
            aliases: &[0],
            case: None,
            recursion: None,
            depth: 0,
            induction: true,
            value: None,
        };
        let err = converter
            .split(
                m_law,
                m_law,
                &slot_expr(9, Some(ValueType::record(nat))),
                &base_scope,
                |_, _, _| Ok(()),
            )
            .unwrap_err();
        assert_eq!(err.reason, RefusalReason::ForeignIdentity);

        // ForeignIdentity: split with out-of-scope de Bruijn variable index.
        let bad_var = converter.variable(5);
        let bad_var_slots = vec![Some(Bound {
            term: bad_var,
            field: None,
            applied: None,
        })];
        let bad_var_scope = Scope {
            slots: &bad_var_slots,
            ..base_scope
        };
        let err = converter
            .split(
                m_law,
                m_law,
                &slot_expr(0, Some(ValueType::record(nat))),
                &bad_var_scope,
                |_, _, _| Ok(()),
            )
            .unwrap_err();
        assert_eq!(err.reason, RefusalReason::ForeignIdentity);

        // ForeignIdentity: split on a Record entry without cases.
        let err = converter
            .split(
                m_law,
                m_law,
                &slot_expr(0, Some(ValueType::record(pair_id))),
                &base_scope,
                |_, _, _| Ok(()),
            )
            .unwrap_err();
        assert_eq!(err.reason, RefusalReason::ForeignIdentity);

        // ForeignIdentity: split_case with extra out-of-range arm.
        let mut script = LawCase::default();
        let extra_arms = [
            (CaseSelector::tag(0), Target::Unit, origin()),
            (CaseSelector::tag(1), Target::Unit, origin()),
            (CaseSelector::tag(7), Target::Unit, origin()),
        ];
        let err = converter
            .split_case(
                m_law,
                m_law,
                &slot_expr(0, Some(ValueType::record(nat))),
                &extra_arms,
                false,
                &[],
                &base_scope,
                &mut script,
            )
            .unwrap_err();
        assert_eq!(err.reason, RefusalReason::ForeignIdentity);

        // ForeignIdentity: unfolding self-call missing its ranked argument.
        converter.unfolding = Some(Unfolding {
            machine: m_law,
            measure: 2,
            formals: 1,
            bound: None,
            exhausted: 0,
            step: 0,
            successor: false,
        });
        let err = converter
            .cite(
                m_law,
                m_law,
                m_law,
                &[],
                &[],
                origin(),
                &base_scope,
                &mut LawCase::default(),
                false,
            )
            .unwrap_err();
        assert_eq!(err.reason, RefusalReason::ForeignIdentity);
        converter.unfolding = None;

        // ForeignIdentity: mutual recursion call at field of another member.
        let mutual_slots = vec![Some(Bound {
            term: var0,
            field: Some(0),
            applied: None,
        })];
        let group = [(m_peer, 1u32, 0usize)];
        let members = [Some(0u32)];
        let mutual_scope = Scope {
            slots: &mutual_slots,
            aliases: &[0],
            case: None,
            recursion: Some(Recursion {
                machine: m_law,
                subject: 0,
                results: &[],
                group: &group,
                members: &members,
            }),
            depth: 1,
            induction: true,
            value: None,
        };
        let err = converter
            .cite(
                m_law,
                m_law,
                m_peer,
                &[],
                &[slot_expr(0, Some(ValueType::record(nat)))],
                origin(),
                &mutual_scope,
                &mut LawCase::default(),
                false,
            )
            .unwrap_err();
        assert_eq!(err.reason, RefusalReason::ForeignIdentity);

        // ForeignIdentity: generic machine citation with wrong number of passed machines.
        *converter.machines.get_mut(m_peer).expect("row") = Read::Cites { called: false };
        let err = converter
            .cite(
                m_law,
                m_law,
                m_peer,
                &[crate::body::PassedMachine::Parameter(syms.mparam)],
                &[slot_expr(0, Some(ValueType::record(nat)))],
                origin(),
                &base_scope,
                &mut LawCase::default(),
                false,
            )
            .unwrap_err();
        assert_eq!(err.reason, RefusalReason::ForeignIdentity);

        // Honest Unsupported: unbound local in split, scalar dispatch in split, default arm in
        // split_case, calling non-law function as statement, and self-citation without induction.
        let unbound_slots = vec![None];
        let unbound_scope = Scope {
            slots: &unbound_slots,
            ..base_scope
        };
        let err = converter
            .split(
                m_law,
                m_law,
                &slot_expr(0, Some(ValueType::record(nat))),
                &unbound_scope,
                |_, _, _| Ok(()),
            )
            .unwrap_err();
        assert_eq!(err.reason, RefusalReason::Violation);

        let err = converter
            .split(
                m_law,
                m_law,
                &slot_expr(0, Some(ValueType::plain(ScalarType::Boolean))),
                &base_scope,
                |_, _, _| Ok(()),
            )
            .unwrap_err();
        assert_eq!(err.reason, RefusalReason::Violation);

        let err = converter
            .split_case(
                m_law,
                m_law,
                &slot_expr(0, Some(ValueType::record(nat))),
                &[],
                true,
                &[],
                &base_scope,
                &mut LawCase::default(),
            )
            .unwrap_err();
        assert_eq!(err.reason, RefusalReason::Violation);

        let err = converter
            .cite(
                m_law,
                m_law,
                m_fn,
                &[],
                &[slot_expr(0, Some(ValueType::record(nat)))],
                origin(),
                &base_scope,
                &mut LawCase::default(),
                false,
            )
            .unwrap_err();
        assert_eq!(err.reason, RefusalReason::Violation);

        let err = converter
            .cite(
                m_law,
                m_law,
                m_law,
                &[],
                &[slot_expr(0, Some(ValueType::record(nat)))],
                origin(),
                &base_scope,
                &mut LawCase::default(),
                false,
            )
            .unwrap_err();
        assert_eq!(err.reason, RefusalReason::Violation);
    }
}
