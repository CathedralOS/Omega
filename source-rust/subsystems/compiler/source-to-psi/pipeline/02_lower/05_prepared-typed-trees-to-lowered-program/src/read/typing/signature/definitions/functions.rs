use super::*;

impl<'p> Converter<'p, '_> {
    /// A machine with a result, as a definition.
    pub(super) fn function(&mut self, id: MachineId) -> Checked<u32> {
        if let Some(lifted) = self.lifted_operation(id) {
            return self.lifted_function(id, lifted);
        }
        match self.begin(
            id,
            true,
            "mathematical machines that call each other in a cycle",
        )? {
            None => {}
            Some(Read::Function(entry)) => return Ok(entry),
            Some(_) => {
                return Err(reject_signature(
                    id,
                    "term that calls a machine with no result",
                ));
            }
        }
        let outer = (
            std::mem::take(&mut self.callable_scope),
            std::mem::take(&mut self.held),
        );
        let read = self.read_function(id);
        (self.callable_scope, self.held) = outer;
        self.finish(id, true, read.map(|entry| (entry, Read::Function(entry))))
    }

    pub(super) fn read_function(&mut self, id: MachineId) -> Checked<u32> {
        let program = self.program;
        let signature = program.machine_signature(id)?;
        if signature.has_structural_guarantees() {
            return Err(reject_signature(
                id,
                "mathematical machine with a result and a structural guarantee",
            ));
        }
        let formals = self.formals(id)?;
        let (result, result_entry) = self.ty(
            id,
            signature
                .result
                .ok_or_else(|| reject_signature(id, "mathematical function without a result"))?,
        )?;
        let count = formals.len();
        let body = self.body(id)?;
        let (aliases, statements) = spine(body);
        let symbol = program.machine_symbol(id)?;
        let name = self.name(symbol);
        let open: Vec<_> = (0..count)
            .map(|formal| self.variable((count - 1 - formal) as u32))
            .collect();
        let template = self.template(id);
        let callables = self.enter(id, count)?;
        let mut premises = Vec::with_capacity(signature.requires.len());
        if !signature.requires.is_empty() {
            let witnesses =
                self.witness_variables(callables.len() + count, signature.requires.len());
            for (premise, proof) in signature.requires.iter().zip(witnesses) {
                let ty = self.equality(id, premise, &open, None)?;
                premises.push(ty);
                self.held.push(HeldPremise {
                    ty,
                    proof: Some(proof),
                });
            }
        }
        if template.is_some() {
            self.generic_premises.push((id, premises.clone()));
        }
        if let Some(template) = template.filter(|template| !template.lowered) {
            // A machine generic over machines: its value, read as a term
            // with its contract, under its machine parameters and formals.
            let value = template.value.ok_or_else(|| {
                reject_signature(id, "generic mathematical machine without a value")
            })?;
            let (terms, _) = self.operands(id, &template.values, &open, None)?;
            let mut term = terms[value as usize];
            let mut ty = result;
            for &domain in formals
                .iter()
                .map(|(formal, _)| formal)
                .rev()
                .chain(callables.iter().rev())
            {
                term = self
                    .signature
                    .arena
                    .insert(Term::Lambda { domain, body: term });
                ty = self.signature.arena.insert(Term::Pi {
                    domain,
                    codomain: ty,
                });
            }
            index(id, self.signature.declarations.len() + 1)?;
            return Ok(self.push(
                Declaration::definition(0, ty, term),
                SignatureEntryKind::Function {
                    machine: symbol,
                    cases: None,
                },
                name,
            ));
        }
        let ranked = match signature
            .ranking
            .as_ref()
            .map(|ranking| ranking.measures.as_slice())
        {
            None => None,
            Some([measure]) => match measure.kind {
                ExpressionKind::Slot(slot) if slot < count => Some(slot),
                _ => {
                    return Err(reject_signature(
                        id,
                        "mathematical machine ranked on something other than one formal",
                    ));
                }
            },
            Some(_) => {
                return Err(reject_signature(
                    id,
                    "mathematical machine ranked on something other than one formal",
                ));
            }
        };
        // A body that is one dispatch on a formal, after any statements a
        // law's script reads, recurses the kernel's own way when it calls
        // itself only at a field of the case.
        let leading = statements
            .iter()
            .take_while(|statement| {
                matches!(
                    statement,
                    Statement::Evaluate { .. } | Statement::Bind { .. }
                )
            })
            .count();
        let by_cases = match &statements[leading..] {
            [
                Statement::Dispatch {
                    subject,
                    arms,
                    default: None,
                    ..
                },
            ] => match subject.kind {
                ExpressionKind::Slot(slot) => {
                    let slot = aliases.get(slot).copied().unwrap_or(slot);
                    (slot < count && ranked.is_none_or(|ranked| ranked == slot))
                        .then_some((slot, arms))
                }
                _ => None,
            },
            _ => None,
        };
        let defining = Defining {
            id,
            symbol,
            name: &name,
            formals: &formals,
            callables: &callables,
            result,
            premises: &premises,
        };
        let structural = by_cases.map(|(subject, arms)| self.by_cases(&defining, subject, arms));
        let (mut term, cases) = match (structural, ranked) {
            (Some(Ok((term, cases))), _) => (term, cases),
            (Some(Err(refusal)), None) => return Err(refusal),
            // It calls itself somewhere else, or chooses by a computed
            // value first: the recursion is on fuel taken from its measure.
            (_, Some(measure)) => (self.by_fuel(&defining, measure, result_entry)?, None),
            (None, None) => {
                // A generic machine's machine parameters are variables of
                // the body too, just outside its formals: a dispatch inside
                // it is a definition over all of them.
                let mut types = Vec::with_capacity(callables.len() + formals.len());
                types.extend_from_slice(&callables);
                types.extend(formals.iter().map(|(formal, _)| *formal));
                let valuing = Valuing {
                    owner: id,
                    context: &types,
                    result,
                    fuel: None,
                    premises: &premises,
                    facts: &[],
                    cited: &[],
                };
                let slots = self.formal_slots(count, body.slots.len());
                (self.body_value(id, slots, None, &valuing)?, None)
            }
        };
        let mut ty = result;
        let ordinary = callables.len() + count;
        if self.uses_witness(term, ordinary, premises.len()) {
            term = self.under_premises(term, ordinary, premises.len(), premises.len());
            for (at, &premise) in premises.iter().enumerate().rev() {
                let domain = self.under_premises(premise, ordinary, premises.len(), at);
                term = self
                    .signature
                    .arena
                    .insert(Term::Lambda { domain, body: term });
                ty = self.signature.arena.insert(Term::Pi {
                    domain,
                    codomain: ty,
                });
            }
            self.witness_functions.push(id);
        }
        for &domain in formals
            .iter()
            .map(|(formal, _)| formal)
            .rev()
            .chain(callables.iter().rev())
        {
            term = self
                .signature
                .arena
                .insert(Term::Lambda { domain, body: term });
            ty = self.signature.arena.insert(Term::Pi {
                domain,
                codomain: ty,
            });
        }
        index(id, self.signature.declarations.len() + 1)?;
        Ok(self.push(
            Declaration::definition(0, ty, term),
            SignatureEntryKind::Function {
                machine: symbol,
                cases,
            },
            name,
        ))
    }

    /// A definition by cases on the formal `subject`, as a term under the
    /// machine's formals: the kernel's recursion on that formal. A call the
    /// machine makes of itself must be at a field of the case.
    pub(super) fn by_cases(
        &mut self,
        defining: &Defining<'_>,
        subject: usize,
        arms: &[(CaseSelector, Target, crate::SourceOrigin)],
    ) -> Checked<(TermHandle, Option<FunctionCases>)> {
        let id = defining.id;
        let formals = defining.formals;
        let count = formals.len();
        let body = self.body(id)?;
        let (aliases, _) = spine(body);
        let data = formals[subject].1;
        let SignatureEntryKind::Data { shape, .. } = &self.signature.entries[data as usize].kind
        else {
            return Err(reject_signature(
                id,
                "mathematical dispatch on a value without cases",
            ));
        };
        let shape = shape.clone();
        if shape.is_mutual() {
            return Ok((self.by_mutual_cases(defining, &shape, data, arms)?, None));
        }
        let others: Vec<usize> = (0..count).filter(|formal| *formal != subject).collect();
        // A generic machine's machine parameters come first among the
        // arguments the motive's function takes, so each branch binds them
        // itself and stays closed: `FunctionCases` records closed branches.
        let callables = defining.callables;
        let parameters = callables.len() as u32;
        let rest = parameters + others.len() as u32;
        let mut passed = Vec::with_capacity(callables.len() + others.len());
        passed.extend_from_slice(callables);
        passed.extend(others.iter().map(|&other| formals[other].0));
        // The motive returns a function of the other formals, so a
        // recursive call may pass them different values.
        let mut landing = defining.result;
        for &domain in passed.iter().rev() {
            landing = self.signature.arena.insert(Term::Pi {
                domain,
                codomain: landing,
            });
        }
        let motive = self.signature.arena.insert(Term::Lambda {
            domain: formals[subject].0,
            body: landing,
        });
        if arms.len() != shape.cases() {
            return Err(reject_signature(
                id,
                "mathematical dispatch without exactly one value arm per case",
            ));
        }
        let mut branches = Vec::with_capacity(shape.cases());
        for case in 0..shape.cases() {
            let mut selected = arms.iter().filter(|(selector, _, _)| selector.case == case);
            let (Some((selector, Target::Value(value), _)), None) =
                (selected.next(), selected.next())
            else {
                return Err(reject_signature(
                    id,
                    "mathematical dispatch without exactly one value arm per case",
                ));
            };
            if selector.condition.is_some() {
                return Err(reject_signature(
                    id,
                    "mathematical dispatch on a field value",
                ));
            }
            let arity = shape.arity(case);
            let arena = &mut self.signature.arena;
            let fields: Vec<_> = (0..arity)
                .map(|field| shape.field(arena, case, field, rest))
                .collect();
            let results: Vec<_> = (0..arity)
                .map(|field| shape.hypothesis(arena, case, field, rest))
                .collect();
            // Inside the case the dispatched formal is the case's value.
            let mut slots = vec![None; body.slots.len().max(count)];
            slots[subject] = Some(Bound {
                term: shape.case_value(arena, data, case, rest),
                field: None,
                applied: None,
            });
            let mut actuals = vec![slots[subject].expect("bound above").term; count];
            let after = others.len() as u32;
            for (position, &other) in others.iter().enumerate() {
                let term = self.variable(after - 1 - position as u32);
                slots[other] = Some(Bound {
                    term,
                    field: None,
                    applied: None,
                });
                actuals[other] = term;
            }
            // The variables of the branch: the case's fields, the recursion
            // at each, the machine parameters, then the other formals.
            let mut context = shape.field_types(&mut self.signature.arena, data, case);
            context.reserve(shape.hypotheses(case) as usize + passed.len());
            context.extend(std::iter::repeat_n(
                landing,
                shape.hypotheses(case) as usize,
            ));
            context.extend(passed.iter().copied());
            // Within the branch a machine parameter is the branch's own
            // variable, just outside the other formals.
            let enclosing = std::mem::take(&mut self.callable_scope);
            if !enclosing.is_empty() {
                self.callable_scope = enclosing
                    .iter()
                    .enumerate()
                    .map(|(position, &(symbol, _))| {
                        (
                            symbol,
                            self.variable(after + parameters - 1 - position as u32),
                        )
                    })
                    .collect();
            }
            let premises: Vec<_> = if defining.premises.is_empty() {
                Vec::new()
            } else {
                let mut every = self.callable_actuals(0);
                every.extend(actuals.iter().copied());
                defining
                    .premises
                    .iter()
                    .map(|&premise| instantiate(&mut self.signature.arena, premise, &every))
                    .collect()
            };
            let valuing = Valuing {
                owner: id,
                context: &context,
                result: defining.result,
                fuel: None,
                premises: &premises,
                facts: &[],
                cited: &[],
            };
            let scope = Scope {
                slots: &slots,
                aliases: &aliases,
                case: Some((subject, case, &fields)),
                recursion: Some(Recursion {
                    machine: id,
                    subject,
                    results: &results,
                    group: &[],
                    members: &[],
                }),
                depth: 0,
                induction: true,
                value: Some(&valuing),
            };
            let read = self.expression(id, value, &scope);
            self.callable_scope = enclosing;
            let mut branch = read?.term;
            for &domain in passed.iter().rev() {
                branch = self.signature.arena.insert(Term::Lambda {
                    domain,
                    body: branch,
                });
            }
            branches.push(shape.branch(&mut self.signature.arena, data, motive, case, branch));
        }
        let tree = self.variable((count - 1 - subject) as u32);
        let induction = shape.induct(&mut self.signature.arena, data, motive, &branches, tree);
        let mut arguments = Vec::with_capacity(callables.len() + others.len());
        arguments.extend(
            (0..parameters).map(|position| self.variable(count as u32 + parameters - 1 - position)),
        );
        arguments.extend(
            others
                .iter()
                .map(|&other| self.variable((count - 1 - other) as u32)),
        );
        Ok((
            self.signature.arena.apply_arguments(induction, &arguments),
            Some(FunctionCases {
                data,
                subject: parameters + subject as u32,
                arity: parameters + count as u32,
                motive,
                branches,
            }),
        ))
    }

    /// A definition by cases on a formal of a machine over a member of a
    /// mutual block of data, as the block's recursion. The machines it
    /// calls, directly or through each other, that call it again are defined
    /// with it (`mutual_group`): each dispatches on a value of a member, and
    /// a call of one at a field of its member is the recursion's result
    /// there, at the call's other arguments. The recursion takes one motive
    /// per member and one branch per constructor of the block. A member's
    /// motive is a function of its machine's other formals, as in `by_cases`,
    /// and each branch binds them and has its machine's premises at them. A
    /// member no machine of the group dispatches on gets a motive into `Two`
    /// and branches that ignore their fields: nothing reads their value.
    pub(super) fn by_mutual_cases(
        &mut self,
        defining: &Defining<'_>,
        shape: &PlainData,
        data: u32,
        arms: &[(CaseSelector, Target, crate::SourceOrigin)],
    ) -> Checked<TermHandle> {
        let id = defining.id;
        let first = shape.member_entry(data, 0);
        let group = self
            .mutual_group(id, first, shape.members())?
            .into_iter()
            .map(|(machine, member, subject, result)| {
                result
                    .map(|result| (machine, member, subject, result))
                    .ok_or_else(|| {
                        reject_signature(machine, "machine of a mutual recursion with no result")
                    })
            })
            .collect::<Checked<Vec<_>>>()?;
        let members: Vec<(MachineId, u32, usize)> = group
            .iter()
            .map(|&(machine, member, subject, _)| (machine, member, subject))
            .collect();
        // Each machine of the group: its formals, the others than the one
        // it dispatches on, and its premises over its formals.
        struct Defined {
            formals: Vec<(TermHandle, u32)>,
            others: Vec<usize>,
            premises: Vec<TermHandle>,
        }
        let mut defined = Vec::with_capacity(group.len());
        for &(machine, _, subject, _) in &group {
            let formals = if machine == id {
                defining.formals.to_vec()
            } else {
                self.formals(machine)?
            };
            let count = formals.len();
            let premises = if machine == id {
                defining.premises.to_vec()
            } else {
                let open: Vec<_> = (0..count)
                    .map(|formal| self.variable((count - 1 - formal) as u32))
                    .collect();
                let program = self.program;
                let signature = program.machine_signature(machine)?;
                let mut premises = Vec::with_capacity(signature.requires.len());
                for premise in &signature.requires {
                    premises.push(self.equality(machine, premise, &open, None)?);
                }
                premises
            };
            let others = (0..count).filter(|formal| *formal != subject).collect();
            defined.push(Defined {
                formals,
                others,
                premises,
            });
        }
        let two = self.signature.arena.insert(Term::Two);
        // A member's motive returns a function of its machine's other
        // formals, so a recursive call may pass them different values.
        let landings: Vec<TermHandle> = (0..shape.members())
            .map(|member| {
                let Some(position) = group.iter().position(|(_, of, ..)| *of == member) else {
                    return two;
                };
                let (_, _, _, result) = group[position];
                let own = &defined[position];
                let mut landing = result;
                for &other in own.others.iter().rev() {
                    landing = self.signature.arena.insert(Term::Pi {
                        domain: own.formals[other].0,
                        codomain: landing,
                    });
                }
                landing
            })
            .collect();
        let motives: Vec<TermHandle> = (0..shape.members())
            .map(|member| {
                let ty = self.constant(first + member);
                self.signature.arena.insert(Term::Lambda {
                    domain: ty,
                    body: landings[member as usize],
                })
            })
            .collect();
        let mut branches = Vec::new();
        for member in 0..shape.members() {
            let at = shape.at_member(member).expect("a member of the block");
            let entry = first + member;
            let Some(position) = group.iter().position(|(_, of, ..)| *of == member) else {
                for case in 0..at.cases() {
                    let ignored = self.signature.arena.insert(Term::TwoZero);
                    branches.push(at.branch_in(
                        &mut self.signature.arena,
                        entry,
                        &motives,
                        case,
                        ignored,
                    ));
                }
                continue;
            };
            let (machine, _, subject, result) = group[position];
            let own = &defined[position];
            let count = own.formals.len();
            let rest = own.others.len() as u32;
            let body = self.body(machine)?;
            let (aliases, statements) = spine(body);
            let machine_arms = if machine == id {
                arms
            } else {
                match statements.as_slice() {
                    [
                        Statement::Dispatch {
                            arms,
                            default: None,
                            ..
                        },
                    ] => arms.as_slice(),
                    _ => {
                        return Err(reject_signature(
                            machine,
                            "machine of a mutual recursion that is not one dispatch on its formal",
                        ));
                    }
                }
            };
            if machine_arms.len() != at.cases() {
                return Err(reject_signature(
                    machine,
                    "mathematical dispatch without exactly one value arm per case",
                ));
            }
            for case in 0..at.cases() {
                let mut selected = machine_arms
                    .iter()
                    .filter(|(selector, _, _)| selector.case == case);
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
                let arity = at.arity(case);
                let arena = &mut self.signature.arena;
                let fields: Vec<_> = (0..arity)
                    .map(|field| at.field(arena, case, field, rest))
                    .collect();
                let results: Vec<_> = (0..arity)
                    .map(|field| at.hypothesis(arena, case, field, rest))
                    .collect();
                let field_members: Vec<_> = (0..arity)
                    .map(|field| at.field_member(case, field))
                    .collect();
                // Inside the case the dispatched formal is the case's value
                // and the other formals are the branch's own variables.
                let mut slots = vec![None; body.slots.len().max(count)];
                let value_term = at.case_value(arena, entry, case, rest);
                slots[subject] = Some(Bound {
                    term: value_term,
                    field: None,
                    applied: None,
                });
                let mut actuals = vec![value_term; count];
                for (place, &other) in own.others.iter().enumerate() {
                    let term = self.variable(rest - 1 - place as u32);
                    slots[other] = Some(Bound {
                        term,
                        field: None,
                        applied: None,
                    });
                    actuals[other] = term;
                }
                // The variables of the branch: the case's fields, the
                // recursion at each field of a member, into that member's
                // motive, then the other formals.
                let arena = &mut self.signature.arena;
                let mut context = at.case_binders_in(arena, entry, &motives, case);
                context.reserve(own.others.len());
                context.extend(own.others.iter().map(|&other| own.formals[other].0));
                let premises: Vec<_> = if own.premises.is_empty() {
                    Vec::new()
                } else {
                    own.premises
                        .iter()
                        .map(|&premise| instantiate(arena, premise, &actuals))
                        .collect()
                };
                let valuing = Valuing {
                    owner: machine,
                    context: &context,
                    result,
                    fuel: None,
                    premises: &premises,
                    facts: &[],
                    cited: &[],
                };
                let scope = Scope {
                    slots: &slots,
                    aliases: &aliases,
                    case: Some((subject, case, &fields)),
                    recursion: Some(Recursion {
                        machine,
                        subject,
                        results: &results,
                        group: &members,
                        members: &field_members,
                    }),
                    depth: 0,
                    induction: true,
                    value: Some(&valuing),
                };
                let mut branch = self.expression(machine, value, &scope)?.term;
                for &other in own.others.iter().rev() {
                    branch = self.signature.arena.insert(Term::Lambda {
                        domain: own.formals[other].0,
                        body: branch,
                    });
                }
                branches.push(at.branch_in(
                    &mut self.signature.arena,
                    entry,
                    &motives,
                    case,
                    branch,
                ));
            }
        }
        let position = group
            .iter()
            .position(|(machine, ..)| *machine == id)
            .ok_or_else(|| {
                reject_signature(id, "mutual recursion that does not define its machine")
            })?;
        let (_, _, subject, _) = group[position];
        let own = &defined[position];
        let count = own.formals.len();
        let tree = self.variable((count - 1 - subject) as u32);
        let induction = shape.induct_in(
            &mut self.signature.arena,
            data,
            Level::Constant(0),
            &motives,
            &branches,
            tree,
        );
        let arguments: Vec<_> = own
            .others
            .iter()
            .map(|&other| self.variable((count - 1 - other) as u32))
            .collect();
        Ok(self.signature.arena.apply_arguments(induction, &arguments))
    }

    /// The laws proved with law `id` by induction over a member of a mutual
    /// block of data: the machines its arms cite, directly or through each
    /// other, that cite it again (`mutual_group`), each with the member it
    /// dispatches on and the formal that takes it, and for each member of
    /// the block the machine whose law is about it. The block's induction
    /// takes a motive per member, so each states one equality about one
    /// value of its member, for every value of its other formals that meets
    /// its premises; a member none is about gets a motive into `Two` in
    /// stage 06.
    #[allow(clippy::type_complexity)]
    pub(super) fn mutual_laws(
        &mut self,
        id: MachineId,
        shape: &PlainData,
        data: u32,
    ) -> Checked<(Vec<(MachineId, u32, usize)>, Vec<Option<SymbolHandle>>)> {
        let first = shape.member_entry(data, 0);
        let group = self.mutual_group(id, first, shape.members())?;
        if !group.iter().any(|(machine, ..)| *machine == id) {
            return Err(reject_signature(
                id,
                "law by induction over a mutual block of data on a formal it does not dispatch on",
            ));
        }
        let mut mutual = vec![None; shape.members() as usize];
        for &(machine, member, ..) in &group {
            let single = self
                .program
                .signatures
                .get(machine)
                .is_some_and(|signature| signature.ensures.len() == 1);
            let satisfies = self
                .satisfactions
                .iter()
                .any(|satisfaction| satisfaction.machine == machine);
            if !single || satisfies {
                return Err(reject_signature(
                    machine,
                    "law of a mutual induction that is not one equality of its own",
                ));
            }
            let symbol = self.program.machine_symbol(machine)?;
            mutual[member as usize] = Some(symbol);
        }
        let group = group
            .into_iter()
            .map(|(machine, member, subject, _)| (machine, member, subject))
            .collect();
        Ok((group, mutual))
    }

    /// The machines defined with `id` by mutual recursion over the block
    /// whose first member is at entry `first`: those it calls in its arms,
    /// directly or through each other, that call it again. Each dispatches
    /// on a value of a member (`mutual_member`), and no two dispatch on one
    /// member. Each with that member, the formal that takes it and its
    /// result type.
    pub(super) fn mutual_group(
        &mut self,
        id: MachineId,
        first: u32,
        members: u32,
    ) -> Checked<Vec<(MachineId, u32, usize, Option<TermHandle>)>> {
        // A machine declared inside another that dispatches on nothing (a
        // law's case read in place) is passed through: its calls are its
        // caller's.
        #[allow(clippy::type_complexity)]
        let mut reached: Vec<(
            MachineId,
            Option<(u32, usize, Option<TermHandle>)>,
            Vec<MachineId>,
        )> = Vec::new();
        let mut queue = vec![id];
        while let Some(machine) = queue.pop() {
            if reached.iter().any(|(known, ..)| *known == machine) {
                continue;
            }
            let member = self.mutual_member(machine, first, members)?;
            if member.is_none() && !self.helper(machine) {
                continue;
            }
            let callees = self.dispatch_callees(machine);
            queue.extend(callees.iter().copied());
            reached.push((machine, member, callees));
        }
        // Those that reach `id` again through the reached machines' calls.
        let reaches = |from: MachineId| {
            let mut seen = vec![from];
            let mut at = 0;
            while let Some(&machine) = seen.get(at) {
                at += 1;
                let Some((.., callees)) = reached.iter().find(|(known, ..)| *known == machine)
                else {
                    continue;
                };
                if callees.contains(&id) {
                    return true;
                }
                for &callee in callees {
                    if !seen.contains(&callee) {
                        seen.push(callee);
                    }
                }
            }
            false
        };
        let group: Vec<(MachineId, u32, usize, Option<TermHandle>)> = reached
            .iter()
            .filter(|(machine, ..)| *machine == id || reaches(*machine))
            .filter_map(|&(machine, member, _)| {
                member.map(|(member, subject, result)| (machine, member, subject, result))
            })
            .collect();
        for (position, &(machine, member, ..)) in group.iter().enumerate() {
            if self.template(machine).is_some() {
                return Err(reject_signature(
                    machine,
                    "generic machine of a mutual recursion over a block of data",
                ));
            }
            if group[..position]
                .iter()
                .any(|(_, other, ..)| *other == member)
            {
                return Err(reject_signature(
                    id,
                    "mutual recursion with two machines over one member of the block",
                ));
            }
        }
        Ok(group)
    }

    /// The member of the block at `first` that `machine` dispatches on, the
    /// formal that takes it and its result type, if any, when its body ends
    /// in a dispatch on a formal that is a value of a member.
    #[allow(clippy::type_complexity)]
    pub(super) fn mutual_member(
        &mut self,
        machine: MachineId,
        first: u32,
        members: u32,
    ) -> Checked<Option<(u32, usize, Option<TermHandle>)>> {
        let Some(signature) = self.program.signatures.get(machine) else {
            return Ok(None);
        };
        let Some(subject) = self.bodies.get(machine).and_then(|body| {
            let (aliases, statements) = spine(body);
            match statements.last() {
                Some(Statement::Dispatch { subject, .. }) => match subject.kind {
                    ExpressionKind::Slot(slot) => Some(aliases.get(slot).copied().unwrap_or(slot)),
                    _ => None,
                },
                _ => None,
            }
        }) else {
            return Ok(None);
        };
        let Some(&ValueType::Record(record, ..)) = signature.parameters.get(subject) else {
            return Ok(None);
        };
        if self.program.self_containing.binary_search(&record).is_err() {
            return Ok(None);
        }
        let entry = self.data(machine, record)?;
        if !(first..first + members).contains(&entry) {
            return Ok(None);
        }
        let member = entry - first;
        let result = match signature.result {
            Some(result) => Some(self.ty(machine, result)?.0),
            None => None,
        };
        Ok(Some((member, subject, result)))
    }

    /// Every machine called in the value arms of `machine`'s body.
    pub(super) fn dispatch_callees(&self, machine: MachineId) -> Vec<MachineId> {
        fn walk(expression: &Expression, found: &mut Vec<MachineId>) {
            match &expression.kind {
                ExpressionKind::Call {
                    callee: CallTarget::Machine(callee),
                    arguments,
                    ..
                } => {
                    if !found.contains(callee) {
                        found.push(*callee);
                    }
                    for argument in arguments {
                        walk(argument, found);
                    }
                }
                ExpressionKind::Case { fields, .. } | ExpressionKind::Record { fields, .. } => {
                    for (_, operand) in fields {
                        walk(operand, found);
                    }
                }
                ExpressionKind::Field { base, .. } | ExpressionKind::Payload { base, .. } => {
                    walk(base, found)
                }
                _ => {}
            }
        }
        let mut found = Vec::new();
        let Some(body) = self.bodies.get(machine) else {
            return found;
        };
        for statement in &body.statements {
            match statement {
                Statement::Dispatch { arms, .. } => {
                    for (_, target, _) in arms {
                        if let Target::Value(value) | Target::AssemblyReturn(_, value) = target {
                            walk(value, &mut found);
                        }
                    }
                }
                Statement::Bind { value, .. }
                | Statement::Evaluate {
                    expression: value, ..
                } => walk(value, &mut found),
                _ => {}
            }
        }
        found
    }
}
