use super::*;

impl<'p> Converter<'p, '_> {
    /// The value of `machine`'s body as a term of `valuing`'s scope. `slots`
    /// says what each formal stands for. A `let` is the term of its value. A
    /// call of a machine that states a law is evidence for the calls after
    /// it and nothing more. The body then ends in one value or one dispatch.
    pub(super) fn body_value(
        &mut self,
        machine: MachineId,
        mut slots: Vec<Option<Bound>>,
        recursion: Option<Recursion<'_>>,
        valuing: &Valuing<'_>,
    ) -> Checked<TermHandle> {
        let body = self.body(machine)?;
        let (aliases, statements) = spine(body);
        slots.resize(slots.len().max(body.slots.len()), None);
        let Some((last, before)) = statements.split_last() else {
            return Err(reject_signature(
                machine,
                "mathematical function body with no value",
            ));
        };
        if before.is_empty() {
            let scope = Scope {
                slots: &slots,
                aliases: &aliases,
                case: None,
                recursion,
                depth: 0,
                induction: false,
                value: Some(valuing),
            };
            return match last {
                Statement::Arm {
                    guard: ArmGuard::Always,
                    target: Target::Value(value),
                    ..
                } => Ok(self.expression(machine, value, &scope)?.term),
                Statement::Dispatch {
                    subject,
                    arms,
                    default: None,
                    ..
                } => self.dispatch_value(machine, subject, arms, &scope, valuing),
                _ => Err(reject_signature(
                    machine,
                    "mathematical function body other than one value or one dispatch",
                )),
            };
        }
        let mut script = LawCase {
            citations: valuing.cited.to_vec(),
            ..LawCase::default()
        };
        for statement in before {
            let (slot, expression) = match statement {
                Statement::Evaluate { expression, .. } => (None, expression),
                Statement::Bind { slot, value } => (Some(*slot), value),
                _ => {
                    return Err(reject_signature(
                        machine,
                        "mathematical function body with a statement before its value",
                    ));
                }
            };
            // A call of a machine that states a law is evidence. It is a
            // value as well only when that law is about the machine's own
            // result: the other laws return a value just so that they can be
            // called as statements.
            let (cites, valued) = match &expression.kind {
                ExpressionKind::Call {
                    callee: CallTarget::Machine(callee),
                    ..
                } if self.states_law(*callee) => (true, self.names_result(*callee)),
                _ => (false, true),
            };
            if !cites && slot.is_none() {
                return Err(reject_signature(
                    machine,
                    "mathematical function body with a statement before its value",
                ));
            }
            if cites {
                let cited = script.citations.clone();
                let here = Valuing {
                    cited: &cited,
                    ..*valuing
                };
                let scope = Scope {
                    slots: &slots,
                    aliases: &aliases,
                    case: None,
                    recursion,
                    depth: 0,
                    induction: false,
                    value: Some(&here),
                };
                let evidence = self.cite_within(
                    valuing.owner,
                    machine,
                    expression,
                    &scope,
                    &mut script,
                    true,
                );
                match (slot, valued) {
                    (Some(slot), true) => {
                        // The value stands whether or not its law could be read.
                        let bound = self.expression(machine, expression, &scope)?;
                        *slots.get_mut(slot).ok_or_else(|| {
                            foreign_signature(
                                machine,
                                "mathematical local outside its body's slots",
                            )
                        })? = Some(bound);
                    }
                    _ => evidence.map(|_| ())?,
                }
            } else {
                let here = Valuing {
                    cited: &script.citations,
                    ..*valuing
                };
                let scope = Scope {
                    slots: &slots,
                    aliases: &aliases,
                    case: None,
                    recursion,
                    depth: 0,
                    induction: false,
                    value: Some(&here),
                };
                if let Some(slot) = slot {
                    let bound = self.expression(machine, expression, &scope)?;
                    *slots.get_mut(slot).ok_or_else(|| {
                        foreign_signature(machine, "mathematical local outside its body's slots")
                    })? = Some(bound);
                }
            }
        }
        let here = Valuing {
            cited: &script.citations,
            ..*valuing
        };
        let scope = Scope {
            slots: &slots,
            aliases: &aliases,
            case: None,
            recursion,
            depth: 0,
            induction: false,
            value: Some(&here),
        };
        match last {
            Statement::Arm {
                guard: ArmGuard::Always,
                target: Target::Value(value),
                ..
            } => Ok(self.expression(machine, value, &scope)?.term),
            Statement::Dispatch {
                subject,
                arms,
                default: None,
                ..
            } => self.dispatch_value(machine, subject, arms, &scope, &here),
            _ => Err(reject_signature(
                machine,
                "mathematical function body other than one value or one dispatch",
            )),
        }
    }

    /// A dispatch read for its value: a definition of its own, by cases on
    /// its first argument, applied to the dispatch's subject and to every
    /// variable in scope. Declaring it lets the prover compute with it as
    /// with any definition by cases: once the subject is known to be a
    /// case, it is that case's value.
    pub(super) fn dispatch_value(
        &mut self,
        machine: MachineId,
        subject: &Expression,
        arms: &[(CaseSelector, Target, crate::SourceOrigin)],
        scope: &Scope<'_>,
        valuing: &Valuing<'_>,
    ) -> Checked<TermHandle> {
        let ExpressionKind::Slot(slot) = subject.kind else {
            return Err(reject_signature(
                machine,
                "mathematical dispatch on a computed subject",
            ));
        };
        let slot = scope.aliases.get(slot).copied().unwrap_or(slot);
        let bound = scope.slots.get(slot).copied().flatten().ok_or_else(|| {
            reject_signature(machine, "mathematical dispatch on an unbound local")
        })?;
        let Some(ValueType::Record(record, ..)) = subject.result else {
            return Err(reject_signature(
                machine,
                "mathematical dispatch on a value without cases",
            ));
        };
        let data = self.data(machine, record)?;
        let SignatureEntryKind::Data { shape, .. } = &self.signature.entries[data as usize].kind
        else {
            return Err(reject_signature(
                machine,
                "mathematical dispatch on a value without cases",
            ));
        };
        let shape = shape.clone();
        if arms.len() != shape.cases() {
            return Err(reject_signature(
                machine,
                "mathematical dispatch without exactly one value arm per case",
            ));
        }
        let ty = self.constant(data);
        let outer = valuing.context.len() as u32;
        let mut landing = valuing.result;
        for &variable in valuing.context.iter().rev() {
            landing = self.signature.arena.insert(Term::Pi {
                domain: variable,
                codomain: landing,
            });
        }
        let motive = self.signature.arena.insert(Term::Lambda {
            domain: ty,
            body: landing,
        });
        let mut branches = Vec::with_capacity(shape.cases());
        for case in 0..shape.cases() {
            let mut selected = arms.iter().filter(|(selector, _, _)| selector.case == case);
            let (Some((selector, Target::Value(value), _)), None) =
                (selected.next(), selected.next())
            else {
                return Err(reject_signature(
                    machine,
                    "mathematical dispatch without exactly one value arm per case",
                ));
            };
            if selector.condition.is_some() {
                return Err(reject_signature(
                    machine,
                    "mathematical dispatch on a field value",
                ));
            }
            // The branch binds the case's fields, then every variable of the
            // scope again in the same order, so the scope's terms are terms
            // of the branch as they stand.
            let arity = shape.arity(case);
            let arena = &mut self.signature.arena;
            let fields: Vec<_> = (0..arity)
                .map(|field| shape.field(arena, case, field, outer))
                .collect();
            let mut slots = scope.slots.to_vec();
            slots[slot] = Some(Bound {
                term: shape.case_value(arena, data, case, outer),
                field: None,
                applied: None,
            });
            // A dispatch is a case analysis: at a field of another member of
            // a mutual block its hypothesis is a `Two` nothing reads.
            let mut context = shape.field_types(&mut self.signature.arena, data, case);
            let mut two = None;
            for field in 0..arity {
                match shape.field_member(case, field) {
                    Some(member) if member == shape.member() => context.push(landing),
                    Some(_) => {
                        let unit =
                            *two.get_or_insert_with(|| self.signature.arena.insert(Term::Two));
                        context.push(unit);
                    }
                    None => {}
                }
            }
            context.extend(valuing.context.iter().copied());
            // The terms of the scope are terms of the branch as they stand,
            // so the branch knows its subject is this case.
            let mut facts = Vec::with_capacity(valuing.facts.len() + 1);
            facts.extend_from_slice(valuing.facts);
            facts.push(self.signature.arena.insert(Term::Id {
                ty,
                left: bound.term,
                right: slots[slot].expect("bound above").term,
            }));
            let inner = Valuing {
                context: &context,
                facts: &facts,
                ..*valuing
            };
            let branch_scope = Scope {
                slots: &slots,
                aliases: scope.aliases,
                case: Some((slot, case, &fields)),
                recursion: scope.recursion,
                depth: 0,
                induction: false,
                value: Some(&inner),
            };
            let mut branch = self.expression(machine, value, &branch_scope)?.term;
            for &variable in valuing.context.iter().rev() {
                branch = self.signature.arena.insert(Term::Lambda {
                    domain: variable,
                    body: branch,
                });
            }
            branches.push(shape.branch(&mut self.signature.arena, data, motive, case, branch));
        }
        let tree = self.variable(outer);
        let induction = shape.induct(&mut self.signature.arena, data, motive, &branches, tree);
        let variables: Vec<_> = (0..outer).map(|at| self.variable(outer - 1 - at)).collect();
        let mut term = self.signature.arena.apply_arguments(induction, &variables);
        let mut function = valuing.result;
        for &variable in valuing.context.iter().rev() {
            term = self.signature.arena.insert(Term::Lambda {
                domain: variable,
                body: term,
            });
            function = self.signature.arena.insert(Term::Pi {
                domain: variable,
                codomain: function,
            });
        }
        term = self.signature.arena.insert(Term::Lambda {
            domain: ty,
            body: term,
        });
        function = self.signature.arena.insert(Term::Pi {
            domain: ty,
            codomain: function,
        });
        index(machine, self.signature.declarations.len() + 1)?;
        let symbol = self.program.machine_symbol(machine)?;
        let name = format!("{} by cases", self.name(symbol));
        let entry = self.push(
            Declaration::definition(0, function, term),
            SignatureEntryKind::Function {
                machine: symbol,
                cases: Some(FunctionCases {
                    data,
                    subject: 0,
                    arity: outer + 1,
                    motive,
                    branches,
                }),
            },
            name,
        );
        let head = self.constant(entry);
        let mut operands = Vec::with_capacity(1 + variables.len());
        operands.push(bound.term);
        operands.extend(variables);
        Ok(self.signature.arena.apply_arguments(head, &operands))
    }

    /// What a call of `callee` at `operands` owes: each of `callee`'s
    /// premises at those arguments. One that is a premise of the machine
    /// being defined is in hand. Any other is a statement of its own, over
    /// every variable in scope and under the defining machine's premises and
    /// the facts of the enclosing dispatches, proved from what the body has
    /// cited so far. A term outside a definition has nowhere to prove one,
    /// so such a call is refused there.
    pub(super) fn owed(
        &mut self,
        id: MachineId,
        callee: MachineId,
        operands: &[Bound],
        scope: &Scope<'_>,
    ) -> Checked<Vec<TermHandle>> {
        let program = self.program;
        let called = program.machine_signature(callee)?;
        if !called.membership_requires.is_empty() {
            return Err(reject_signature(
                id,
                "mathematical call needs a checked argument witness for a routed input membership",
            ));
        }
        if called.requires.is_empty() {
            return Ok(Vec::new());
        }
        let Some(valuing) = scope.value else {
            // The script of a recursive equation follows the body, whose
            // calls owed their premises where the definition was read. Its
            // terms only name what a citation is at: the law is proved
            // whole by stage 06.
            if self.unfolding.is_some() {
                return Ok(Vec::new());
            }
            return Err(reject_signature(
                id,
                "term outside a definition calls a machine that has a premise",
            ));
        };
        let callee_name = program
            .symbols
            .get(callee)
            .map(|symbol| self.name(*symbol))
            .unwrap_or_default();
        let source = program
            .machine_context(valuing.owner)
            .map(|row| &row.names)
            .and_then(|names| names.declared);
        let actuals: Vec<_> = operands.iter().map(|operand| operand.term).collect();
        let retained = self.witness_functions.contains(&callee);
        let mut proofs = if retained {
            Vec::with_capacity(called.requires.len())
        } else {
            Vec::new()
        };
        for premise in &called.requires {
            let goal = self.equality(callee, premise, &actuals, None)?;
            if valuing
                .premises
                .iter()
                .any(|&held| self.signature.arena.structurally_equal(held, goal))
            {
                if retained {
                    proofs.push(self.premise_witness(id, goal)?);
                }
                continue;
            }
            let statement = self.obligation(
                id,
                valuing,
                goal,
                format!("the premise of `{callee_name}` at its call"),
                source,
            )?;
            if retained {
                proofs.push(self.obligation_at(id, valuing, statement)?);
            }
        }
        Ok(proofs)
    }

    /// What a call of `callee` at `actuals` owes: each of `premises`, terms
    /// under its parameters, instantiated at them and proved from what the
    /// body holds there.
    pub(super) fn owed_at(
        &mut self,
        id: MachineId,
        callee: MachineId,
        premises: &[TermHandle],
        actuals: &[TermHandle],
        scope: &Scope<'_>,
    ) -> Checked<()> {
        if premises.is_empty() {
            return Ok(());
        }
        let Some(valuing) = scope.value else {
            // The script of a recursive equation follows the body, whose
            // calls owed their premises where the definition was read. Its
            // terms only name what a citation is at: the law is proved
            // whole by stage 06.
            if self.unfolding.is_some() {
                return Ok(());
            }
            return Err(reject_signature(
                id,
                "term outside a definition calls a machine that has a premise",
            ));
        };
        let program = self.program;
        let callee_name = program
            .symbols
            .get(callee)
            .map(|symbol| self.name(*symbol))
            .unwrap_or_default();
        let source = program
            .machine_context(valuing.owner)
            .map(|row| &row.names)
            .and_then(|names| names.declared);
        for &premise in premises {
            let goal = instantiate(&mut self.signature.arena, premise, actuals);
            if valuing
                .premises
                .iter()
                .any(|&held| self.signature.arena.structurally_equal(held, goal))
            {
                continue;
            }
            self.owe_statement(
                id,
                valuing,
                goal,
                format!("the premise of `{callee_name}` at its call"),
                source,
            )?;
        }
        Ok(())
    }

    /// What a recursive call at `operands` of a machine defined on fuel
    /// owes: its ranked argument strictly below the caller's in natural
    /// order, instantiated at the call's actual arguments and proved from
    /// the premises, facts and citations in scope there. A call at the
    /// caller's own ranked formal, or at anything the body cannot show to
    /// be smaller, leaves the statement unproved, and the refusal names that
    /// call (`wiki/spec/language/termination.md`, "Computed recursive
    /// arguments in proofs").
    pub(super) fn descends(
        &mut self,
        id: MachineId,
        descent: Descent,
        operands: &[Bound],
        call: &Expression,
        scope: &Scope<'_>,
    ) -> Checked<()> {
        let Some(valuing) = scope.value else {
            return Err(reject_signature(id, "recursive call outside a definition"));
        };
        let next = operands
            .get(descent.measure)
            .ok_or_else(|| foreign_signature(id, "recursive call without its ranked argument"))?
            .term;
        let SignatureEntryKind::Data { shape, .. } =
            &self.signature.entries[descent.nat as usize].kind
        else {
            return Err(reject_signature(
                id,
                "natural order over a value without cases",
            ));
        };
        let cases = shape.cases();
        let zero = (0..cases).find(|&case| shape.arity(case) == 0);
        let successor = (0..cases).find(|&case| shape.arity(case) == 1);
        let (Some(zero), Some(successor), false) =
            (zero, successor, shape.has_payload() || shape.is_mutual())
        else {
            return Err(reject_signature(
                id,
                "natural order over data without zero and successor",
            ));
        };
        let order = self.natural_order(id, descent.nat)?;
        let nat = self.constant(descent.nat);
        let zero = self.constant(descent.nat + 1 + zero as u32);
        let successor = self.constant(descent.nat + 1 + successor as u32);
        let saturating_sub = self.constant(order);
        let arena = &mut self.signature.arena;
        let above = arena.apply_arguments(successor, &[next]);
        let left = arena.apply_arguments(saturating_sub, &[above, descent.ranked]);
        let goal = arena.insert(Term::Id {
            ty: nat,
            left,
            right: zero,
        });
        let owner = self
            .program
            .symbols
            .get(valuing.owner)
            .map(|symbol| self.name(*symbol))
            .unwrap_or_default();
        let source = call.source.span().or_else(|| {
            self.program
                .machine_context(valuing.owner)
                .map(|row| &row.names)
                .and_then(|names| names.declared)
        });
        self.owe_statement(
            id,
            valuing,
            goal,
            format!("the descent of `{owner}` at its recursive call"),
            source,
        )
    }

    /// `goal` as a statement of its own, over every variable of `valuing`'s
    /// scope and under its premises and facts, proved from what the body has
    /// cited so far. A body read twice, once per way of defining it, owes
    /// each statement once.
    pub(super) fn owe_statement(
        &mut self,
        id: MachineId,
        valuing: &Valuing<'_>,
        goal: TermHandle,
        text: String,
        source: Option<source_text::SourceSpan>,
    ) -> Checked<()> {
        self.obligation(id, valuing, goal, text, source).map(|_| ())
    }

    pub(super) fn obligation(
        &mut self,
        id: MachineId,
        valuing: &Valuing<'_>,
        goal: TermHandle,
        text: String,
        source: Option<source_text::SourceSpan>,
    ) -> Checked<u32> {
        let mut hypotheses = Vec::with_capacity(valuing.premises.len() + valuing.facts.len());
        hypotheses.extend_from_slice(valuing.premises);
        hypotheses.extend_from_slice(valuing.facts);
        let mut statement = self.implication(&hypotheses, goal);
        for &variable in valuing.context.iter().rev() {
            statement = self.signature.arena.insert(Term::Pi {
                domain: variable,
                codomain: statement,
            });
        }
        let owner = self.program.machine_symbol(valuing.owner)?;
        let arena = &self.signature.arena;
        let declarations = &self.signature.declarations;
        if let Some(law_index) =
            self.owner_law_buckets
                .find_matching_law(&self.signature.laws, owner, |law| {
                    arena.structurally_equal(declarations[law.statement as usize].ty, statement)
                })
        {
            return Ok(self.signature.laws[law_index].statement);
        }
        let law = index(id, self.signature.laws.len())?;
        index(id, self.signature.declarations.len() + 1)?;
        let owner_name = self.name(owner);
        let entry = self.push(
            Declaration::assumption(0, statement),
            SignatureEntryKind::Statement { law },
            owner_name.clone(),
        );
        self.signature.laws.push(Law {
            machine: owner,
            clause: 0,
            statement: entry,
            formals: valuing.context.to_vec(),
            premises: hypotheses,
            goal,
            declared: None,
            proof: LawProof::Direct(LawCase {
                citations: valuing.cited.to_vec(),
                ..LawCase::default()
            }),
            formal_names: Vec::new(),
            machine_name: owner_name,
            text,
            source,
        });
        Ok(entry)
    }

    /// A recursive machine must rank on the formal it dispatches on: the
    /// kernel's induction descends on that formal and no other.
    pub(super) fn ranked_on(&self, id: MachineId, subject: usize, required: bool) -> Checked<()> {
        let ranking = self
            .program
            .signatures
            .get(id)
            .and_then(|signature| signature.ranking.as_ref());
        match ranking {
            None if required => Err(reject_signature(
                id,
                "recursive mathematical machine without `terminates by` its dispatched formal",
            )),
            None => Ok(()),
            Some(ranking)
                if matches!(ranking.measures.as_slice(),
                    [measure] if measure.kind == ExpressionKind::Slot(subject)) =>
            {
                Ok(())
            }
            Some(_) => Err(reject_signature(
                id,
                "mathematical machine ranked on a formal it does not dispatch on",
            )),
        }
    }

    /// Apply a separately judged obligation to this definition's variables
    /// and to the actual evidence available at the construction or call.
    pub(super) fn obligation_at(
        &mut self,
        id: MachineId,
        valuing: &Valuing<'_>,
        statement: u32,
    ) -> Checked<TermHandle> {
        let mut arguments = self.variables(valuing.context.len());
        arguments.reserve(valuing.premises.len() + valuing.facts.len());
        for &premise in valuing.premises.iter().chain(valuing.facts) {
            arguments.push(self.premise_witness(id, premise)?);
        }
        let head = self.constant(statement);
        Ok(self.signature.arena.apply_arguments(head, &arguments))
    }

    pub(super) fn record_inputs(
        &self,
        id: MachineId,
        record: StructuralTypeId,
        term: TermHandle,
        operands: &[TermHandle],
    ) -> Checked<Vec<(StructuralCaseSubject, TermHandle)>> {
        let declared = self.program.record_type(id, record)?;
        let root = crate::body::self_place()
            .ok_or_else(|| foreign_signature(id, "self place identity"))?;
        let mut inputs = Vec::with_capacity(1 + declared.fields().len().min(operands.len()));
        inputs.push((StructuralCaseSubject::new(root, Vec::new()), term));
        inputs.extend(
            declared
                .fields()
                .iter()
                .zip(operands)
                .map(|(field, &value)| {
                    let path = vec![CanonicalStructuralPathSegment::Field(field.id)];
                    (StructuralCaseSubject::new(root, path), value)
                }),
        );
        Ok(inputs)
    }

    /// Check a mathematical record constructor's default domain on the values
    /// it actually stores. A condition on a bare field denotes that field of
    /// this record, including under a quantified index.
    pub(super) fn record_domain(
        &mut self,
        id: MachineId,
        record: StructuralTypeId,
        term: TermHandle,
        operands: &[TermHandle],
        scope: &Scope<'_>,
    ) -> Checked<TermHandle> {
        let declared = self.program.record_type(id, record)?;
        if declared.requires.is_empty() {
            return Ok(term);
        }
        let inputs = self.record_inputs(id, record, term, operands)?;
        let mut evidence = Vec::new();
        let name = self.name(self.program.record_source(id, record)?.declaration);
        let source = scope.value.and_then(|valuing| {
            self.program
                .machine_context(valuing.owner)
                .and_then(|row| row.names.declared)
        });
        for clause in &declared.requires {
            let goal = self.equality_at(id, clause, &[], None, &inputs)?;
            let Some(valuing) = scope.value else {
                return Err(reject_signature(
                    id,
                    "record domain outside a checked definition",
                ));
            };
            let statement = self.obligation(
                id,
                valuing,
                goal,
                format!("the declared domain of `{name}` at construction"),
                source,
            )?;
            if matches!(clause, Proposition::Squash(_)) {
                let value = match self.premise_witness(id, goal) {
                    Ok(held) => held,
                    Err(_) => self.obligation_at(id, valuing, statement)?,
                };
                evidence.push(
                    self.signature
                        .arena
                        .insert(Term::BoxIntro { ty: goal, value }),
                );
            }
        }
        Ok(match self.signature.arena.tuple(&evidence) {
            Some(second) => self.signature.arena.insert(Term::Pair {
                first: term,
                second,
            }),
            None => term,
        })
    }

    /// A value expression of a mathematical body as a term.
    pub(super) fn expression(
        &mut self,
        id: MachineId,
        expression: &Expression,
        scope: &Scope<'_>,
    ) -> Checked<Bound> {
        let plain = |term| Bound {
            term,
            field: None,
            applied: None,
        };
        match &expression.kind {
            ExpressionKind::Boolean(value) => Ok(plain(self.signature.arena.insert(if *value {
                Term::TwoOne
            } else {
                Term::TwoZero
            }))),
            ExpressionKind::Cast(operand) => {
                let Some(ValueType::Record(record, ..)) = expression.result else {
                    return Err(reject_signature(
                        id,
                        "mathematical conversion without a natural target",
                    ));
                };
                let value = self.expression(id, operand, scope)?.term;
                let carrier = self.declare_integers(id)?;
                let data = self.data(id, record)?;
                let SignatureEntryKind::Data { shape, .. } =
                    &self.signature.entries[data as usize].kind
                else {
                    return Err(reject_signature(
                        id,
                        "natural projection without inductive data",
                    ));
                };
                if shape.is_mutual()
                    || shape.cases() != 2
                    || shape.arity(0) != 0
                    || shape.arity(1) != 1
                    || shape.hypotheses(1) != 1
                {
                    return Err(reject_signature(
                        id,
                        "natural projection without zero and successor",
                    ));
                }
                let zero = shape.constructor_entry(data, 0);
                let successor = shape.constructor_entry(data, 1);
                let natural = self.constant(data);
                let zero = self.constant(zero);
                let successor = self.constant(successor);
                proof_admission::SourceIntegerTheory::natural_depth(
                    &mut self.signature.arena,
                    &self.signature.declarations,
                    carrier,
                    value,
                    natural,
                    zero,
                    successor,
                )
                .map(plain)
                .ok_or_else(|| reject_signature(id, "natural projection without concrete integers"))
            }
            // A fixed-width literal is the integer it holds, as a payload or
            // formal of that type is (`value_ty`).
            ExpressionKind::Integer(literal) => {
                let value = match *literal {
                    IntegerValue::Signed(value) => bignum::BigInt::from_i128(value),
                    IntegerValue::Unsigned(value) => bignum::BigInt::from_u128(value),
                };
                self.declare_integers(id)?;
                Ok(plain(self.integer_literal(id, value)?))
            }
            ExpressionKind::Slot(slot) => scope
                .slots
                .get(scope.aliases.get(*slot).copied().unwrap_or(*slot))
                .copied()
                .flatten()
                .ok_or_else(|| {
                    reject_signature(
                        id,
                        "mathematical term names the dispatched formal or a local",
                    )
                }),
            ExpressionKind::Payload { base, case, field } => match (&base.kind, scope.case) {
                (ExpressionKind::Slot(slot), Some((subject, selected, fields)))
                    if scope.aliases.get(*slot).copied().unwrap_or(*slot) == subject
                        && *case == selected
                        && *field < fields.len() =>
                {
                    Ok(Bound {
                        term: fields[*field],
                        field: scope.induction.then_some(*field as u32),
                        applied: None,
                    })
                }
                _ => Err(reject_signature(
                    id,
                    "mathematical term reads a field outside the dispatched case",
                )),
            },
            ExpressionKind::Field { base, field } => {
                let Some(ValueType::Record(record, ..)) = base.result else {
                    return Err(reject_signature(
                        id,
                        "field of a mathematical value that is no record",
                    ));
                };
                let entry = self.data(id, record)?;
                let value = self.expression(id, base, scope)?.term;
                Ok(plain(self.component(id, entry, value, *field)?))
            }
            ExpressionKind::Record { fields, .. } => {
                let mut operands = vec![None; fields.len()];
                for (position, operand) in fields {
                    let term = self.expression(id, operand, scope)?.term;
                    *operands.get_mut(*position).ok_or_else(|| {
                        foreign_signature(id, "mathematical record field position")
                    })? = Some(term);
                }
                let operands: Vec<TermHandle> = operands
                    .into_iter()
                    .collect::<Option<_>>()
                    .ok_or_else(|| foreign_signature(id, "mathematical record misses a field"))?;
                let term = self
                    .signature
                    .arena
                    .tuple(&operands)
                    .ok_or_else(|| reject_signature(id, "mathematical record with no field"))?;
                let Some(ValueType::Record(record, ..)) = expression.result else {
                    return Err(foreign_signature(
                        id,
                        "mathematical record constructor lost its data",
                    ));
                };
                let term = self.record_domain(id, record, term, &operands, scope)?;
                Ok(plain(term))
            }
            ExpressionKind::Case { case, fields, .. } => {
                let Some(ValueType::Record(record, ..)) = expression.result else {
                    return Err(foreign_signature(
                        id,
                        "mathematical constructor lost its data",
                    ));
                };
                let data = self.data(id, record)?;
                let mut operands = vec![None; fields.len()];
                for (position, operand) in fields {
                    let term = self.expression(id, operand, scope)?.term;
                    *operands.get_mut(*position).ok_or_else(|| {
                        foreign_signature(id, "mathematical constructor field position")
                    })? = Some(term);
                }
                let operands: Vec<TermHandle> =
                    operands.into_iter().collect::<Option<_>>().ok_or_else(|| {
                        foreign_signature(id, "mathematical constructor misses a field")
                    })?;
                let constructor = match &self.signature.entries[data as usize].kind {
                    SignatureEntryKind::Data { shape, .. } => shape.constructor_entry(data, *case),
                    _ => data + 1 + *case as u32,
                };
                let constructor = self.constant(constructor);
                Ok(plain(
                    self.signature.arena.apply_arguments(constructor, &operands),
                ))
            }
            // A call of a stored callable is the function applied. A field
            // that holds a function to the data, applied, is the child there,
            // which a recursion may descend to.
            ExpressionKind::Call {
                callee: CallTarget::Selected { callable, .. },
                arguments,
                ..
            } => {
                let function = self.expression(id, callable, scope)?;
                let mut operands = Vec::with_capacity(arguments.len());
                for argument in arguments {
                    operands.push(self.expression(id, argument, scope)?.term);
                }
                let term = self
                    .signature
                    .arena
                    .apply_arguments(function.term, &operands);
                Ok(
                    match (function.field, function.applied, operands.as_slice()) {
                        (Some(field), None, &[argument]) => Bound {
                            term,
                            field: Some(field),
                            applied: Some(argument),
                        },
                        _ => plain(term),
                    },
                )
            }
            ExpressionKind::Applied {
                head,
                machines,
                arguments,
            } => {
                let outer = callable_shift(scope);
                let head = match *head {
                    AppliedHead::Project(record) => {
                        let entry = self.data(id, record)?;
                        let SignatureEntryKind::Quotient {
                            carrier, relation, ..
                        } = self.signature.entries[entry as usize].kind
                        else {
                            return Err(reject_signature(
                                id,
                                "projection has no mathematical quotient",
                            ));
                        };
                        let [argument] = arguments.as_slice() else {
                            return Err(reject_signature(
                                id,
                                "quotient projection requires one representative",
                            ));
                        };
                        let representative = self.expression(id, argument, scope)?.term;
                        let family = self.family(carrier, relation);
                        return Ok(plain(
                            family.project(&mut self.signature.arena, representative),
                        ));
                    }
                    AppliedHead::Type(value) => {
                        if !arguments.is_empty() || !machines.is_empty() {
                            return Err(reject_signature(
                                id,
                                "a stored type witness takes no arguments",
                            ));
                        }
                        let (term, _) = self.record_field_domain(id, value, &[], &[], false)?;
                        return Ok(plain(term));
                    }
                    AppliedHead::Parameter(symbol) => {
                        let mut operands = Vec::with_capacity(arguments.len());
                        for argument in arguments {
                            operands.push(self.expression(id, argument, scope)?.term);
                        }
                        let callable = self.callable_term(id, symbol, outer)?;
                        return Ok(plain(
                            self.signature.arena.apply_arguments(callable, &operands),
                        ));
                    }
                    AppliedHead::Definition(symbol) => {
                        if !machines.is_empty() {
                            return Err(reject_signature(
                                id,
                                "mathematical prefix with machine arguments",
                            ));
                        }
                        let definition = self.named_definition(id, symbol)?;
                        let function = self.constant(definition);
                        let mut operands = Vec::with_capacity(arguments.len());
                        for argument in arguments {
                            operands.push(self.expression(id, argument, scope)?.term);
                        }
                        return Ok(plain(
                            self.signature.arena.apply_arguments(function, &operands),
                        ));
                    }
                    AppliedHead::Machine(callee) => callee,
                };
                let own = scope
                    .value
                    .is_some_and(|valuing| valuing.fuel.is_some_and(|fuel| fuel.machine == head))
                    || scope
                        .recursion
                        .is_some_and(|recursion| recursion.machine == head);
                if own {
                    // The machine calling itself, at its own machine
                    // parameters or others: the recursion's function takes
                    // the machines first (`by_cases`, `by_fuel`).
                    let mut operands = Vec::with_capacity(arguments.len());
                    for argument in arguments {
                        operands.push(self.expression(id, argument, scope)?);
                    }
                    let passing = self.passed(id, machines, outer)?;
                    let mut actuals = Vec::with_capacity(passing.len() + operands.len());
                    actuals.extend_from_slice(&passing);
                    actuals.extend(operands.iter().map(|operand| operand.term));
                    let premises = self
                        .generic_premises
                        .iter()
                        .find(|(machine, _)| *machine == head)
                        .map(|(_, premises)| {
                            if premises.is_empty() {
                                None
                            } else {
                                Some(premises.clone())
                            }
                        })
                        .ok_or_else(|| {
                            foreign_signature(id, "generic mathematical machine lost its premises")
                        })?;
                    if let Some(premises) = premises {
                        self.owed_at(id, head, &premises, &actuals, scope)?;
                    }
                    if let Some(fuel) = scope.value.and_then(|valuing| valuing.fuel)
                        && fuel.machine == head
                    {
                        if let Some(descent) = fuel.descent {
                            self.descends(id, descent, &operands, expression, scope)?;
                        }
                        return Ok(plain(fuel.call(&mut self.signature.arena, &actuals)));
                    }
                    let Some(Recursion {
                        machine,
                        subject,
                        results,
                        ..
                    }) = scope.recursion
                    else {
                        return Err(foreign_signature(
                            id,
                            "recursive call outside its recursion",
                        ));
                    };
                    let field = operands
                        .get(subject)
                        .and_then(|operand| operand.field)
                        .ok_or_else(|| {
                            reject_signature(
                                id,
                                "recursive call whose ranked argument is not a field of the dispatched case",
                            )
                        })?;
                    self.ranked_on(machine, subject, true)?;
                    let mut rest = passing;
                    rest.reserve(operands.len().saturating_sub(1));
                    rest.extend(
                        operands
                            .iter()
                            .enumerate()
                            .filter(|(position, _)| *position != subject)
                            .map(|(_, operand)| operand.term),
                    );
                    let result =
                        results
                            .get(field as usize)
                            .copied()
                            .flatten()
                            .ok_or_else(|| {
                                reject_signature(
                                    id,
                                    "recursive call at a field that does not hold the data",
                                )
                            })?;
                    return Ok(plain(self.signature.arena.apply_arguments(result, &rest)));
                }
                let mut actuals = self.passed(id, machines, outer)?;
                actuals.reserve(arguments.len());
                for argument in arguments {
                    actuals.push(self.expression(id, argument, scope)?.term);
                }
                let function = self.function(head)?;
                // Its premises, stated over its machine parameters and
                // formals, are owed at the machines and arguments passed.
                let premises = self
                    .generic_premises
                    .iter()
                    .find(|(machine, _)| *machine == head)
                    .map(|(_, premises)| {
                        if premises.is_empty() {
                            None
                        } else {
                            Some(premises.clone())
                        }
                    })
                    .ok_or_else(|| {
                        foreign_signature(id, "generic mathematical machine lost its premises")
                    })?;
                if let Some(premises) = premises {
                    self.owed_at(id, head, &premises, &actuals, scope)?;
                }
                let function = self.constant(function);
                Ok(plain(
                    self.signature.arena.apply_arguments(function, &actuals),
                ))
            }
            ExpressionKind::Call {
                callee: CallTarget::Machine(callee),
                arguments,
                ..
            } => {
                let mut operands = Vec::with_capacity(arguments.len());
                for argument in arguments {
                    operands.push(self.expression(id, argument, scope)?);
                }
                if let Some(fuel) = scope.value.and_then(|valuing| valuing.fuel)
                    && fuel.machine == *callee
                {
                    self.owed(id, *callee, &operands, scope)?;
                    if let Some(descent) = fuel.descent {
                        self.descends(id, descent, &operands, expression, scope)?;
                    }
                    let actuals: Vec<_> = operands.iter().map(|operand| operand.term).collect();
                    return Ok(plain(fuel.call(&mut self.signature.arena, &actuals)));
                }
                if let Some(recursion) = scope.recursion
                    && let Some((member, subject)) = recursion.calls(*callee)
                {
                    let results = recursion.results;
                    self.owed(id, *callee, &operands, scope)?;
                    let field = operands
                        .get(subject)
                        .and_then(|operand| operand.field)
                        .ok_or_else(|| {
                            reject_signature(
                                id,
                                "recursive call whose ranked argument is not a field of the dispatched case",
                            )
                        })?;
                    // A machine of a mutual group recurses on its own member:
                    // the field must hold that member.
                    if member.is_some()
                        && recursion.members.get(field as usize).copied().flatten() != member
                    {
                        return Err(reject_signature(
                            id,
                            "mutual recursive call at a field of another member of the block",
                        ));
                    }
                    self.ranked_on(*callee, subject, true)?;
                    let rest: Vec<_> = operands
                        .iter()
                        .enumerate()
                        .filter(|(position, _)| *position != subject)
                        .map(|(_, operand)| operand.term)
                        .collect();
                    let result =
                        results
                            .get(field as usize)
                            .copied()
                            .flatten()
                            .ok_or_else(|| {
                                reject_signature(
                                    id,
                                    "recursive call at a field that does not hold the data",
                                )
                            })?;
                    // At a field that holds a function to the data, the
                    // recursion is at the child the call applies it to.
                    let result = match operands[subject].applied {
                        Some(argument) => self.signature.arena.insert(Term::Apply {
                            function: result,
                            argument,
                        }),
                        None => result,
                    };
                    return Ok(plain(self.signature.arena.apply_arguments(result, &rest)));
                }
                if self.helper(*callee) {
                    if let Some(valuing) = scope.value {
                        // Read in place, whatever its body is, and no longer a
                        // machine nothing calls.
                        self.laws(*callee)?;
                        *self.machines.get_mut(*callee).expect("row read by `laws`") =
                            Read::Cites { called: true };
                        let slots: Vec<_> = operands.iter().copied().map(Some).collect();
                        return self
                            .body_value(*callee, slots, scope.recursion, valuing)
                            .map(plain);
                    }
                    let body = self.body(*callee)?;
                    let (aliases, statements) = spine(body);
                    let Some((
                        Statement::Arm {
                            guard: ArmGuard::Always,
                            target: Target::Value(value),
                            ..
                        },
                        before,
                    )) = statements.split_last()
                    else {
                        return Err(reject_signature(
                            *callee,
                            "nested mathematical machine body other than citations and one value",
                        ));
                    };
                    if !before
                        .iter()
                        .all(|statement| matches!(statement, Statement::Evaluate { .. }))
                    {
                        return Err(reject_signature(
                            *callee,
                            "nested mathematical machine body other than citations and one value",
                        ));
                    }
                    let slots: Vec<_> = operands.iter().copied().map(Some).collect();
                    let inner = Scope {
                        slots: &slots,
                        aliases: &aliases,
                        case: None,
                        recursion: scope.recursion,
                        depth: 0,
                        induction: true,
                        value: None,
                    };
                    return self.expression(*callee, value, &inner);
                }
                let function = self.function(*callee)?;
                let proofs = self.owed(id, *callee, &operands, scope)?;
                let function = self.constant(function);
                let mut actuals = Vec::with_capacity(operands.len() + proofs.len());
                actuals.extend(operands.iter().map(|operand| operand.term));
                actuals.extend(proofs);
                Ok(plain(
                    self.signature.arena.apply_arguments(function, &actuals),
                ))
            }
            // A stored selection of a mathematical machine is its definition,
            // the function itself. Nothing calls it here, so a premise it
            // owes at a call has no arguments to be proved at.
            ExpressionKind::MachineValue { descriptor, .. } => {
                let selected = self
                    .program
                    .callables
                    .descriptors
                    .get(*descriptor)
                    .map(|selection| selection.machine)
                    .ok_or_else(|| foreign_signature(id, "machine value lost its selection"))?;
                if self
                    .program
                    .signatures
                    .get(selected)
                    .is_none_or(|signature| !signature.requires.is_empty())
                {
                    return Err(reject_signature(
                        id,
                        "mathematical machine value whose machine has a premise",
                    ));
                }
                let function = self.function(selected)?;
                Ok(plain(self.constant(function)))
            }
            _ => Err(reject_signature(
                id,
                "mathematical term other than a Boolean, a formal, a field, a constructor or a call",
            )),
        }
    }
}
