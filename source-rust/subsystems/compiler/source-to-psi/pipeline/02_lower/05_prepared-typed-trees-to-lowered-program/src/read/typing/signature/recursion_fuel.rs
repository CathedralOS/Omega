use super::*;

impl<'p> Converter<'p, '_> {
    /// A definition whose recursion is not at a field of a case, as a term
    /// under the machine's formals.
    ///
    /// The kernel recurses only on the structure of a value. So the machine
    /// is first defined over one more argument, the fuel, by recursion on
    /// it: with a unit of fuel the body is read with each call of the
    /// machine standing for the definition at one unit less, and with none a
    /// call is a fixed value of the result type. The machine itself is that
    /// definition with its ranked formal as the fuel. Nothing is assumed:
    /// both are total definitions the kernel checks. What the machine's
    /// `terminates by` promises, that the ranked argument of each call is
    /// strictly smaller in natural order, is what makes the fuel last: each
    /// call owes that descent as a statement of its own (`Descent`), so a
    /// call at an argument that does not shrink is refused there. A law
    /// about the machine is proved from the definition over fuel alone.
    pub(super) fn by_fuel(
        &mut self,
        defining: &Defining<'_>,
        measure: usize,
        result_entry: u32,
    ) -> Checked<TermHandle> {
        let id = defining.id;
        let formals = defining.formals;
        let count = formals.len();
        let body = self.body(id)?;
        let (fuel, data) = formals[measure];
        let SignatureEntryKind::Data { shape, .. } = &self.signature.entries[data as usize].kind
        else {
            return Err(reject_signature(
                id,
                "mathematical machine ranked on a value without cases",
            ));
        };
        let shape = shape.clone();
        if shape.is_mutual() {
            // The fuel's descent is in the natural order, which only data
            // shaped like `Nat` has (`natural_order`).
            return Err(reject_signature(
                id,
                "recursive call at a computed value of a mutual block of data, which has no natural order",
            ));
        }
        // A unit of fuel first asks whether the ranked argument is already
        // within the rest of the fuel, `ranked ∸ rest = 0`, and if so spends
        // it doing nothing. Then any sufficient fuel gives the same answer,
        // which a law about the definition proves without its body
        // (`wiki/drafts/designs/computed_descent_recursion.md`).
        let order = self.natural_order(id, data)?;
        let default = self.inhabitant(id, result_entry)?;
        // The definition over fuel is a declaration of its own: a generic
        // machine's machine parameters are its arguments too, after the
        // fuel and before the formals.
        let callables = defining.callables;
        let parameters = callables.len() as u32;
        let mut types = Vec::with_capacity(callables.len() + formals.len());
        types.extend_from_slice(callables);
        types.extend(formals.iter().map(|(formal, _)| *formal));
        let mut landing = defining.result;
        for &formal in types.iter().rev() {
            landing = self.signature.arena.insert(Term::Pi {
                domain: formal,
                codomain: landing,
            });
        }
        let motive = self.signature.arena.insert(Term::Lambda {
            domain: fuel,
            body: landing,
        });
        let all = parameters + count as u32;
        let mut branches = Vec::with_capacity(shape.cases());
        for case in 0..shape.cases() {
            // A unit less of fuel is the first field that holds the data.
            let step = shape
                .fields(case)
                .iter()
                .enumerate()
                .find_map(|(field, read)| {
                    matches!(read, PlainField::Recursive).then_some(field as u32)
                });
            let step = step
                .and_then(|field| shape.hypothesis(&mut self.signature.arena, case, field, all));
            let mut context = shape.field_types(&mut self.signature.arena, data, case);
            context.reserve(shape.hypotheses(case) as usize + types.len());
            context.extend(std::iter::repeat_n(
                landing,
                shape.hypotheses(case) as usize,
            ));
            context.extend(types.iter().copied());
            // The case with no fuel left binds nothing besides the formals,
            // so it states each call's descent over them alone.
            let descent = (shape.arity(case) == 0).then(|| Descent {
                measure,
                ranked: self.variable((count - 1 - measure) as u32),
                nat: data,
            });
            let valuing = Valuing {
                owner: id,
                context: &context,
                result: defining.result,
                fuel: Some(Fuel {
                    machine: id,
                    step,
                    default,
                    descent,
                    ranked: None,
                }),
                premises: defining.premises,
                facts: &[],
                cited: &[],
            };
            let slots = self.formal_slots(count, body.slots.len());
            // Within the branch a machine parameter is the branch's own
            // variable, just outside the formals, as it is outside them in
            // the machine: the premises read the same here.
            let enclosing = std::mem::take(&mut self.callable_scope);
            if !enclosing.is_empty() {
                self.callable_scope = enclosing
                    .iter()
                    .enumerate()
                    .map(|(position, &(symbol, _))| {
                        (
                            symbol,
                            self.variable(count as u32 + parameters - 1 - position as u32),
                        )
                    })
                    .collect();
            }
            let read = self.body_value(id, slots, None, &valuing);
            self.callable_scope = enclosing;
            let mut branch = read?;
            if let Some(step) = step {
                let guard = Guard {
                    data,
                    order,
                    result: defining.result,
                    ranked: self.variable((count - 1 - measure) as u32),
                    rest: shape.field(&mut self.signature.arena, case, 0, all),
                    step,
                    all,
                };
                branch = self.guarded(id, &shape, guard, &context, branch)?;
            }
            for &formal in types.iter().rev() {
                branch = self.signature.arena.insert(Term::Lambda {
                    domain: formal,
                    body: branch,
                });
            }
            branches.push(shape.branch(&mut self.signature.arena, data, motive, case, branch));
        }
        let tree = self.variable(all);
        let induction = shape.induct(&mut self.signature.arena, data, motive, &branches, tree);
        let own: Vec<_> = (0..all)
            .map(|position| self.variable(all - 1 - position))
            .collect();
        let mut term = self.signature.arena.apply_arguments(induction, &own);
        let mut ty = defining.result;
        for &formal in types.iter().rev() {
            term = self.signature.arena.insert(Term::Lambda {
                domain: formal,
                body: term,
            });
            ty = self.signature.arena.insert(Term::Pi {
                domain: formal,
                codomain: ty,
            });
        }
        term = self.signature.arena.insert(Term::Lambda {
            domain: fuel,
            body: term,
        });
        ty = self.signature.arena.insert(Term::Pi {
            domain: fuel,
            codomain: ty,
        });
        index(id, self.signature.declarations.len() + 1)?;
        let over_fuel = self.push(
            Declaration::definition(0, ty, term),
            SignatureEntryKind::Function {
                machine: defining.symbol,
                cases: Some(FunctionCases {
                    data,
                    subject: 0,
                    arity: all + 1,
                    motive,
                    branches,
                }),
            },
            format!("{} over fuel", defining.name),
        );
        // A law counts the machine parameters among its formals, first.
        self.fueled
            .push((id, over_fuel, data, parameters + measure as u32));
        let bound = self.bound(defining, &shape, over_fuel, &types, measure, data, order)?;
        self.equation(
            defining, &shape, over_fuel, &types, measure, data, order, bound,
        )?;
        // The machine is that definition with its ranked formal as the fuel.
        let head = self.constant(over_fuel);
        let mut operands = Vec::with_capacity(own.len() + 1);
        operands.push(own[parameters as usize + measure]);
        operands.extend(own);
        Ok(self.signature.arena.apply_arguments(head, &operands))
    }

    /// The law that fuel reaching the ranked formal is enough: for every
    /// amount `k` with `x_r ∸ k = 0`, the definition over fuel at `k` is the
    /// one at `x_r`, which is the machine. Its proof never reads the body:
    /// by induction on `k`, a successor case splits on the guard
    /// `x_r ∸ k'`, whose zero is the hypothesis at the same arguments and
    /// whose successor `S w` has `x_r = S k'` by the order lemma
    /// (`order_lemma`), so both sides unfold to the body
    /// (`wiki/drafts/designs/computed_descent_recursion.md`).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn bound(
        &mut self,
        defining: &Defining<'_>,
        shape: &PlainData,
        over_fuel: u32,
        types: &[TermHandle],
        measure: usize,
        data: u32,
        order: u32,
    ) -> Checked<u32> {
        let id = defining.id;
        let lemma = self.order_lemma(id, data, order)?;
        let (Some(zero), Some(successor)) = (
            (0..shape.cases()).find(|&case| shape.arity(case) == 0),
            (0..shape.cases()).find(|&case| shape.arity(case) == 1),
        ) else {
            return Err(reject_signature(id, "fuel without a zero and a successor"));
        };
        let parameters = defining.callables.len();
        let count = defining.formals.len();
        // The formals: the machine parameters, the fuel `k`, the formals.
        let total = parameters + 1 + count;
        let mut formals = Vec::with_capacity(total);
        formals.extend_from_slice(defining.callables);
        formals.push(self.constant(data));
        formals.extend(types[parameters..].iter().copied());
        let at = |converter: &mut Self, position: usize, depth: usize| {
            converter.variable((depth - 1 - position) as u32)
        };
        let fuel = parameters;
        let ranked = parameters + 1 + measure;
        let head = self.constant(over_fuel);
        let nat = self.constant(data);
        let monus = self.constant(order);
        let zero_value = self.constant(data + 1 + zero as u32);
        let operands = |converter: &mut Self, fuel_at: usize| -> Vec<TermHandle> {
            let mut operands = Vec::with_capacity(total);
            operands.push(at(converter, fuel_at, total));
            operands.extend(
                (0..total)
                    .filter(|&position| position != fuel)
                    .map(|position| at(converter, position, total)),
            );
            operands
        };
        let at_fuel = operands(self, fuel);
        let at_ranked = operands(self, ranked);
        let arena = &mut self.signature.arena;
        let left = arena.apply_arguments(head, &at_fuel);
        let right = arena.apply_arguments(head, &at_ranked);
        let goal = arena.insert(Term::Id {
            ty: defining.result,
            left,
            right,
        });
        let ranked_term = at(self, ranked, total);
        let fuel_term = at(self, fuel, total);
        let reached = self
            .signature
            .arena
            .apply_arguments(monus, &[ranked_term, fuel_term]);
        let premise = self.signature.arena.insert(Term::Id {
            ty: nat,
            left: reached,
            right: zero_value,
        });
        // The successor case of the fuel names its field `k'` after the
        // formals; the guard's successor names `w` after it.
        let ranked_in = at(self, ranked, total + 1);
        let rest_in = at(self, total, total + 1);
        let guard = self
            .signature
            .arena
            .apply_arguments(monus, &[ranked_in, rest_in]);
        let same = Citation {
            evidence: Evidence::Hypothesis { field: 0, at: None },
            arguments: (0..total)
                .filter(|&position| position != fuel)
                .map(|position| at(self, position, total + 1))
                .collect(),
            descent: None,
        };
        let last = Citation {
            evidence: Evidence::Statement(lemma),
            arguments: vec![
                at(self, ranked, total + 2),
                at(self, total, total + 2),
                at(self, total + 1, total + 2),
            ],
            descent: None,
        };
        let mut guarded = vec![LawCase::default(); shape.cases()];
        guarded[zero].citations.push(same);
        guarded[successor].citations.push(last);
        let mut cases = vec![LawCase::default(); shape.cases()];
        cases[successor].split = Some(LawSplit {
            subject: SplitSubject::Value(guard),
            data,
            cases: guarded,
        });
        let mut statement = self.implication(&[premise], goal);
        for &formal in formals.iter().rev() {
            statement = self.signature.arena.insert(Term::Pi {
                domain: formal,
                codomain: statement,
            });
        }
        let law = index(id, self.signature.laws.len())?;
        index(id, self.signature.declarations.len() + 1)?;
        let entry = self.push(
            Declaration::assumption(0, statement),
            SignatureEntryKind::Statement { law },
            format!("{} fuel bound", defining.name),
        );
        let names = self.program.machine_context(id).map(|row| &row.names);
        let mut formal_names = Vec::with_capacity(total);
        formal_names.extend((0..parameters).map(|position| format!("parameter {position}")));
        formal_names.push("fuel".to_owned());
        if let Some(names) = names {
            formal_names.extend(names.formals.iter().cloned());
        } else {
            formal_names.extend(std::iter::repeat_with(String::new).take(count));
        }
        self.signature.laws.push(Law {
            machine: defining.symbol,
            clause: 0,
            statement: entry,
            formals,
            premises: vec![premise],
            goal,
            declared: None,
            proof: LawProof::Cases {
                formal: fuel as u32,
                data,
                cases,
                mutual: Vec::new(),
            },
            formal_names,
            machine_name: defining.name.to_owned(),
            text: "fuel that reaches the ranked argument gives the machine's own result".to_owned(),
            source: names.and_then(|names| names.declared),
        });
        Ok(entry)
    }

    /// The machine's recursive equation: under its premises, the machine
    /// at its formals is its body with each recursive call the machine
    /// itself at the call's arguments. This is what a law about the machine
    /// rewrites it by, and stating it is what makes the definition over
    /// fuel answer to the source (`wiki/spec/language/termination.md`,
    /// "Computed recursive arguments in proofs").
    ///
    /// Its proof follows the body, by cases of the ranked formal `x_r`.
    /// With `x_r = 0` there is no fuel, and each recursive call is
    /// unreachable: the descent it owes, `S e ∸ 0 = 0`, is absurd
    /// (`not_succ_le_zero`). With `x_r = S p` the guard `S p ∸ p` is never
    /// zero (`not_succ_le_self`), so the definition runs the body with each
    /// call at `p` units of fuel; the call's descent `S e ∸ S p = 0` gives
    /// `e ∸ p = 0` (`le_of_succ_le_succ`), which is the premise of the
    /// fuel bound at `p`, and the bound turns the call into the machine at
    /// its arguments (`wiki/drafts/designs/computed_descent_recursion.md`).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn equation(
        &mut self,
        defining: &Defining<'_>,
        shape: &PlainData,
        over_fuel: u32,
        types: &[TermHandle],
        measure: usize,
        data: u32,
        order: u32,
        bound: u32,
    ) -> Checked<()> {
        let id = defining.id;
        let [guard, exhausted, step] = self.equation_lemmas(id, data, order)?;
        let (Some(zero), Some(successor)) = (
            (0..shape.cases()).find(|&case| shape.arity(case) == 0),
            (0..shape.cases()).find(|&case| shape.arity(case) == 1),
        ) else {
            return Err(reject_signature(id, "fuel without a zero and a successor"));
        };
        let body = self.body(id)?;
        let parameters = defining.callables.len();
        let count = defining.formals.len();
        let all = parameters + count;
        let head = self.constant(over_fuel);
        // The body with each call the definition over fuel at the call's
        // own ranked argument: the machine there.
        let valuing = Valuing {
            owner: id,
            context: types,
            result: defining.result,
            fuel: Some(Fuel {
                machine: id,
                step: None,
                default: head,
                descent: None,
                ranked: Some((head, parameters + measure)),
            }),
            premises: defining.premises,
            facts: &[],
            cited: &[],
        };
        let slots = self.formal_slots(count, body.slots.len());
        let enclosing = std::mem::take(&mut self.callable_scope);
        if !enclosing.is_empty() {
            self.callable_scope = enclosing
                .iter()
                .enumerate()
                .map(|(position, &(symbol, _))| {
                    (symbol, self.variable((all - 1 - position) as u32))
                })
                .collect();
        }
        let read = self.body_value(id, slots, None, &valuing);
        let unfolded = match read {
            Ok(unfolded) => unfolded,
            Err(refusal) => {
                self.callable_scope = enclosing;
                return Err(refusal);
            }
        };
        let own: Vec<_> = (0..all)
            .map(|position| self.variable((all - 1 - position) as u32))
            .collect();
        let mut operands = Vec::with_capacity(own.len() + 1);
        operands.push(own[parameters + measure]);
        operands.extend(own);
        let left = self.signature.arena.apply_arguments(head, &operands);
        let goal = self.signature.arena.insert(Term::Id {
            ty: defining.result,
            left,
            right: unfolded,
        });
        let unfolding = Unfolding {
            machine: id,
            measure,
            formals: count,
            bound: Some(bound),
            exhausted,
            step,
            successor: false,
        };
        let scripts = self
            .unfolding_script(id, count, Some((zero, 0)), 0, unfolding)
            .and_then(|at_zero| {
                // Under `S p`, the guard's successor names its field after `p`.
                let unfolding = Unfolding {
                    successor: true,
                    ..unfolding
                };
                self.unfolding_script(id, count, Some((successor, 1)), 2, unfolding)
                    .map(|at_successor| (at_zero, at_successor))
            });
        self.callable_scope = enclosing;
        let (at_zero, at_successor) = scripts?;
        let ranked = self.variable((count - 1 - measure) as u32 + 1);
        let rest = self.variable(0);
        let monus = self.constant(order);
        let guard_value = self.signature.arena.apply_arguments(monus, &[ranked, rest]);
        let mut guarded = vec![LawCase::default(); shape.cases()];
        guarded[zero].citations.push(Citation {
            evidence: Evidence::Statement(guard),
            arguments: vec![rest],
            descent: None,
        });
        guarded[successor] = at_successor;
        let mut cases = vec![LawCase::default(); shape.cases()];
        cases[zero] = at_zero;
        cases[successor].split = Some(LawSplit {
            subject: SplitSubject::Value(guard_value),
            data,
            cases: guarded,
        });
        let mut statement = self.implication(defining.premises, goal);
        for &formal in types.iter().rev() {
            statement = self.signature.arena.insert(Term::Pi {
                domain: formal,
                codomain: statement,
            });
        }
        let law = index(id, self.signature.laws.len())?;
        index(id, self.signature.declarations.len() + 1)?;
        let entry = self.push(
            Declaration::assumption(0, statement),
            SignatureEntryKind::Statement { law },
            format!("{} recursive equation", defining.name),
        );
        let names = self.program.machine_context(id).map(|row| &row.names);
        let mut formal_names = Vec::with_capacity(all);
        formal_names.extend((0..parameters).map(|position| format!("parameter {position}")));
        if let Some(names) = names {
            formal_names.extend(names.formals.iter().cloned());
        } else {
            formal_names.extend(std::iter::repeat_with(String::new).take(count));
        }
        self.signature.laws.push(Law {
            machine: defining.symbol,
            clause: 0,
            statement: entry,
            formals: types.to_vec(),
            premises: defining.premises.to_vec(),
            goal,
            declared: None,
            proof: LawProof::Cases {
                formal: (parameters + measure) as u32,
                data,
                cases,
                mutual: Vec::new(),
            },
            formal_names,
            machine_name: defining.name.to_owned(),
            text: "the machine is its body with each recursive call the machine itself".to_owned(),
            source: names.and_then(|names| names.declared),
        });
        self.equations.push((id, entry));
        Ok(())
    }

    /// The body's script, read under `depth` variables inside the formals:
    /// its citations and splits, as the law on fuel reads them, with each
    /// recursive call citing what `unfolding` says. With `ranked`, the
    /// ranked formal is known to be that case, which binds that many
    /// fields, outermost: a dispatch on it is already decided, and only
    /// that case's arm runs.
    pub(super) fn unfolding_script(
        &mut self,
        id: MachineId,
        count: usize,
        ranked: Option<(usize, u32)>,
        depth: u32,
        unfolding: Unfolding,
    ) -> Checked<LawCase> {
        let enclosing = self.unfolding.replace(unfolding);
        let read = self.unfolding_case(id, count, unfolding.measure, ranked, depth);
        self.unfolding = enclosing;
        read
    }

    pub(super) fn unfolding_case(
        &mut self,
        id: MachineId,
        count: usize,
        measure: usize,
        ranked: Option<(usize, u32)>,
        depth: u32,
    ) -> Checked<LawCase> {
        let body = self.body(id)?;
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
        let mut slots = self.formal_slots(count, body.slots.len());
        if depth > 0 {
            for bound in slots.iter_mut().flatten() {
                bound.term = shift(&mut self.signature.arena, bound.term, 0, depth);
            }
        }
        let arity = ranked.map_or(0, |(_, arity)| arity);
        let fields: Vec<_> = (0..arity)
            .map(|field| self.variable(depth - 1 - field))
            .collect();
        self.locals(id, before, &mut slots, &aliases)?;
        let scope = Scope {
            slots: &slots,
            aliases: &aliases,
            case: ranked.map(|(case, _)| (measure, case, fields.as_slice())),
            recursion: None,
            depth,
            induction: false,
            value: None,
        };
        let mut script = LawCase::default();
        let on_ranked = ranked.is_some()
            && dispatch.as_ref().is_some_and(|(subject, _, default)| {
                matches!(subject.kind, ExpressionKind::Slot(slot)
                if aliases.get(slot).copied().unwrap_or(slot) == measure)
                    && default.is_none()
            });
        match dispatch {
            Some((_, arms, _)) if let (true, Some((case, _))) = (on_ranked, ranked) => {
                let mut selected = arms.iter().filter(|(selector, _, _)| selector.case == case);
                let (Some((selector, target, _)), None) = (selected.next(), selected.next()) else {
                    return Err(reject_signature(
                        id,
                        "law dispatch without exactly one arm per case",
                    ));
                };
                if selector.condition.is_some() {
                    return Err(reject_signature(id, "law dispatch on a field value"));
                }
                self.citations(id, id, before, &scope, &mut script)?;
                match target {
                    Target::Unit => {}
                    Target::Value(value) | Target::AssemblyReturn(_, value) => {
                        self.cite_within(id, id, value, &scope, &mut script, false)?
                    }
                    Target::Crash(_) => return Err(reject_signature(id, "law case that crashes")),
                }
            }
            Some((subject, arms, default)) => self.split_case(
                id,
                id,
                subject,
                arms,
                default.is_some(),
                before,
                &scope,
                &mut script,
            )?,
            None => self.citations(id, id, before, &scope, &mut script)?,
        }
        Ok(script)
    }
}
