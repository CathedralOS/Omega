use super::*;

impl<'p> Converter<'p, '_> {
    pub(super) fn violation(&self, id: MachineId, rule: impl Into<String>) -> Refusal {
        let origin = self
            .program
            .machine_context(id)
            .and_then(|row| row.names.declared)
            .map_or(
                crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                crate::SourceOrigin::Authored,
            );
        crate::reject(id, origin, rule)
    }

    /// The laws a machine with no result states, declaring them the first
    /// time. A machine that states none only cites; it is read at its call.
    pub(super) fn laws(&mut self, id: MachineId) -> Checked<Vec<u32>> {
        if self.lifted_operation(id).is_some() {
            return Err(reject_signature(
                id,
                "citation of an operation lifted to a quotient",
            ));
        }
        match self.begin(id, false, "law that reaches itself through its citations")? {
            None => {}
            Some(Read::Laws(laws)) => return Ok(laws),
            Some(Read::Cites { .. }) => return Ok(Vec::new()),
            Some(_) => {
                return Err(foreign_signature(
                    id,
                    "law table holds a non-law reading state for this machine",
                ));
            }
        }
        let outer = (
            std::mem::take(&mut self.callable_scope),
            std::mem::take(&mut self.held),
        );
        let read = self.read_laws(id);
        (self.callable_scope, self.held) = outer;
        self.finish(
            id,
            false,
            read.map(|laws| {
                let state = if laws.is_empty() {
                    Read::Cites { called: false }
                } else {
                    Read::Laws(laws.clone())
                };
                (laws, state)
            }),
        )
    }

    pub(super) fn read_laws(&mut self, id: MachineId) -> Checked<Vec<u32>> {
        let program = self.program;
        if let Some(machine) = program.typed.machine_by_symbol(program.machine_symbol(id)?)
            && let Some(expression) = program.named_law_clause(machine)
        {
            return self.named_law(id, machine, expression);
        }
        let signature = program.machine_signature(id)?;
        let names = program.machine_names(id)?;
        let formals = self.formals(id)?;
        let count = formals.len();
        let open: Vec<_> = (0..count)
            .map(|formal| self.variable((count - 1 - formal) as u32))
            .collect();
        let template = self.template(id);
        let callables = self.enter(id, count)?;
        // The premises first, each resting on the ones before it: a clause
        // may call a machine that has a premise only where that premise is
        // one of this machine's own.
        let mut premises = Vec::with_capacity(signature.requires.len());
        let witnesses = self.witness_variables(callables.len() + count, signature.requires.len());
        for (premise, proof) in signature.requires.iter().zip(witnesses) {
            let ty = self.equality(id, premise, &open, None)?;
            premises.push(ty);
            self.held.push(HeldPremise {
                ty,
                proof: Some(proof),
            });
        }
        let satisfaction = self
            .satisfactions
            .iter()
            .find(|satisfaction| satisfaction.machine == id);
        let mut declared = Vec::new();
        if let Some(satisfaction) = satisfaction {
            for clause in &satisfaction.ensures {
                declared.push(self.equality(id, clause, &open, Some(satisfaction))?);
            }
        }
        // The machine's own equalities, else the ones its requirement declares.
        let mut goals = Vec::new();
        for (clause, proposition) in signature.ensures.iter().enumerate() {
            let goal = self.equality(id, proposition, &open, None)?;
            let text = names
                .ensures
                .get(clause)
                .map(|text| (names.authored(text), text.source));
            goals.push((goal, text));
        }
        let own = !goals.is_empty();
        let declared = match (own, declared.as_slice()) {
            (false, _) => {
                goals = declared.into_iter().map(|goal| (goal, None)).collect();
                None
            }
            (true, []) => None,
            (true, [declared]) if goals.len() == 1 => Some(*declared),
            (true, _) => {
                return Err(reject_signature(
                    id,
                    "law with several equalities satisfying a requirement",
                ));
            }
        };
        if goals.is_empty() {
            return Ok(Vec::new());
        }
        let claim = program.is_admission_claim(program.machine_symbol(id)?);
        let proof = match template.filter(|template| !template.lowered) {
            // An admission claim is accepted, not proved: its statement stays
            // an assumption (contracts.md, "Axioms and receiving policy").
            _ if claim => LawProof::Assumed,
            // A machine generic over machines argues by its citations
            // alone, read as terms with its contract.
            Some(template) => {
                let (terms, _) = self.operands(id, &template.values, &open, None)?;
                let mut script = LawCase::default();
                for (cited, arguments) in &template.citations {
                    let (machine, _) = program
                        .symbols
                        .iter()
                        .find(|(_, known)| **known == *cited)
                        .ok_or_else(|| foreign_signature(id, "citation lost its machine"))?;
                    let laws = self.laws(machine)?;
                    if laws.is_empty() {
                        return Err(reject_signature(
                            id,
                            "generic mathematical machine cites a machine that states no law",
                        ));
                    }
                    for law in laws {
                        script.citations.push(Citation {
                            evidence: Evidence::Statement(
                                self.signature.laws[law as usize].statement,
                            ),
                            arguments: arguments
                                .iter()
                                .map(|&argument| terms[argument as usize])
                                .collect(),
                            descent: None,
                        });
                    }
                }
                LawProof::Direct(script)
            }
            None => {
                let body = self.body(id)?;
                self.script(id, body, &formals)?
            }
        };
        let within = self.within.take();
        let mut over_fuel = Vec::new();
        if matches!(proof, LawProof::Fuel { .. }) {
            let &(_, definition, ..) = self
                .fueled
                .iter()
                .find(|(fueled, ..)| *fueled == id)
                .expect("`script` found the machine defined on fuel");
            // The machine's result with `fuel` units: the definition over
            // fuel at a variable bound outside the formals and any machine
            // parameters, which it takes next.
            let head = self.constant(definition);
            let mut operands = vec![self.variable((count + callables.len()) as u32)];
            operands.extend(self.callable_actuals(0));
            operands.extend(open.iter().copied());
            let result = self.signature.arena.apply_arguments(head, &operands);
            self.result_as = Some((id, result));
            let read: Checked<Vec<_>> = if own {
                signature
                    .ensures
                    .iter()
                    .map(|proposition| self.equality(id, proposition, &open, None))
                    .collect()
            } else {
                let satisfaction = satisfaction
                    .expect("non-empty goals without own ensures come from a satisfaction");
                satisfaction
                    .ensures
                    .iter()
                    .map(|proposition| self.equality(id, proposition, &open, Some(satisfaction)))
                    .collect()
            };
            self.result_as = None;
            over_fuel = read?;
        }
        let symbol = program.machine_symbol(id)?;
        let formal_names: Vec<String> = template
            .iter()
            .flat_map(|template| &template.callables)
            .map(|callable| callable.name.clone())
            .chain(names.formals.iter().cloned())
            .collect();
        let mut laws = Vec::with_capacity(goals.len());
        for (clause, (goal, text)) in goals.into_iter().enumerate() {
            let (text, source) = text.unwrap_or_default();
            // A law citing itself at a computed natural: the law for every
            // amount of fuel that reaches its ranked formal, then at the
            // ranked formal itself.
            let clause_proof = match &within {
                Some(within) => {
                    let law = Law {
                        machine: symbol,
                        clause: clause as u32,
                        statement: 0,
                        formals: Vec::new(),
                        premises: premises.clone(),
                        goal,
                        declared: None,
                        proof: LawProof::Direct(LawCase::default()),
                        formal_names: formal_names.clone(),
                        machine_name: names.machine.clone(),
                        text: text.clone(),
                        source: source.or(names.declared),
                    };
                    let types: Vec<TermHandle> = callables
                        .iter()
                        .copied()
                        .chain(formals.iter().map(|(formal, _)| *formal))
                        .collect();
                    let induction = self.within_law(id, within, &types, law)?;
                    let all = types.len();
                    let ranked = self.variable((formals.len() - 1 - within.measure) as u32);
                    let mut arguments = vec![ranked];
                    arguments.extend(
                        (0..all).map(|position| self.variable((all - 1 - position) as u32)),
                    );
                    LawProof::Direct(LawCase {
                        citations: vec![
                            Citation {
                                evidence: Evidence::Statement(within.sub_self),
                                arguments: vec![ranked],
                                descent: None,
                            },
                            Citation {
                                evidence: Evidence::Statement(induction),
                                arguments,
                                descent: None,
                            },
                        ],
                        ..LawCase::default()
                    })
                }
                None => match &proof {
                    LawProof::Fuel {
                        data,
                        formal,
                        order,
                        script,
                        ..
                    } => LawProof::Fuel {
                        data: *data,
                        formal: *formal,
                        order: *order,
                        goal: over_fuel[clause],
                        script: script.clone(),
                    },
                    other => other.clone(),
                },
            };
            let law = index(id, self.signature.laws.len())?;
            index(id, self.signature.declarations.len() + 1)?;
            // For all formals, given a proof of each premise, the equality.
            let ordinary = callables.len() + count;
            let dependent = self.uses_witness(goal, ordinary, premises.len())
                || premises
                    .iter()
                    .any(|&premise| self.uses_witness(premise, ordinary, premises.len()));
            let (mut statement, goal, clause_proof) = if dependent {
                let LawProof::Direct(script) = clause_proof else {
                    return Err(reject_signature(
                        id,
                        "inductive law with proof-dependent operands",
                    ));
                };
                if declared.is_some() {
                    return Err(reject_signature(
                        id,
                        "selected requirement with proof-dependent operands",
                    ));
                }
                let body = self.under_premises(goal, ordinary, premises.len(), premises.len());
                let mut statement = body;
                for (at, &premise) in premises.iter().enumerate().rev() {
                    let domain = self.under_premises(premise, ordinary, premises.len(), at);
                    statement = self.signature.arena.insert(Term::Pi {
                        domain,
                        codomain: statement,
                    });
                }
                (
                    statement,
                    statement,
                    LawProof::UnderPremises { body, script },
                )
            } else {
                (self.implication(&premises, goal), goal, clause_proof)
            };
            for &domain in formals
                .iter()
                .map(|(formal, _)| formal)
                .rev()
                .chain(callables.iter().rev())
            {
                statement = self.signature.arena.insert(Term::Pi {
                    domain,
                    codomain: statement,
                });
            }
            let entry = self.push(
                Declaration::assumption(0, statement),
                if own && !claim && program.unapplied_type_map_body(symbol) {
                    SignatureEntryKind::BodyGuarantee { law }
                } else {
                    SignatureEntryKind::Statement { law }
                },
                names.machine.clone(),
            );
            self.signature.laws.push(Law {
                machine: symbol,
                clause: clause as u32,
                statement: entry,
                // A machine parameter is a formal of the law like any other,
                // bound before the value formals.
                formals: callables
                    .iter()
                    .copied()
                    .chain(formals.iter().map(|(formal, _)| *formal))
                    .collect(),
                premises: premises.clone(),
                goal,
                declared: declared.filter(|_| clause == 0).map(|goal| DeclaredLaw {
                    premises: Vec::new(),
                    goal,
                    refusal: "the proved equality is not the law its requirement declares"
                        .to_owned(),
                }),
                proof: clause_proof,
                formal_names: formal_names.clone(),
                machine_name: names.machine.clone(),
                text,
                source: source.or(names.declared),
            });
            laws.push(law);
        }
        Ok(laws)
    }

    /// One `ensures` equality under the law's formals.
    pub(super) fn equality(
        &mut self,
        id: MachineId,
        proposition: &Proposition,
        formals: &[TermHandle],
        satisfaction: Option<&Satisfaction>,
    ) -> Checked<TermHandle> {
        self.equality_at(id, proposition, formals, satisfaction, &[])
    }

    pub(super) fn equality_at(
        &mut self,
        id: MachineId,
        proposition: &Proposition,
        formals: &[TermHandle],
        satisfaction: Option<&Satisfaction>,
        inputs: &[(StructuralCaseSubject, TermHandle)],
    ) -> Checked<TermHandle> {
        if let Proposition::IsMere(inner) = proposition {
            let prop = self.equality_at(id, inner, formals, satisfaction, inputs)?;
            let arena = &mut self.signature.arena;
            let prop_1 = mathematical_kernel::shift(arena, prop, 0, 1);
            let prop_2 = mathematical_kernel::shift(arena, prop, 0, 2);
            let p = arena.insert(Term::Variable(1));
            let q = arena.insert(Term::Variable(0));
            let eq = arena.insert(Term::Id {
                ty: prop_2,
                left: p,
                right: q,
            });
            let inner_pi = arena.insert(Term::Pi {
                domain: prop_1,
                codomain: eq,
            });
            return Ok(arena.insert(Term::Pi {
                domain: prop,
                codomain: inner_pi,
            }));
        }
        // The squash of a proposition and the box of a strict one are the
        // kernel's own type formers over the inner statement.
        if let Proposition::Squash(inner) | Proposition::Boxed(inner) = proposition {
            let ty = self.equality_at(id, inner, formals, satisfaction, inputs)?;
            let term = match proposition {
                Proposition::Squash(_) => Term::Squash { ty },
                _ => Term::Box { ty },
            };
            return Ok(self.signature.arena.insert(term));
        }
        // For every value of the data, the body: a dependent product whose
        // body names the value as variable 0, every term of the enclosing
        // scope one binder further out.
        if let Proposition::Universal {
            carrier,
            binder,
            body,
        } = proposition
        {
            let entry = self.data(id, *carrier)?;
            let domain = self.constant(entry);
            let arena = &mut self.signature.arena;
            let mut lift = |term: TermHandle| shift(arena, term, 0, 1);
            let inner: Vec<TermHandle> = formals.iter().map(|&formal| lift(formal)).collect();
            let callables: Vec<_> = self
                .callable_scope
                .iter()
                .map(|&(symbol, term)| (symbol, lift(term)))
                .collect();
            let subjects: Vec<_> = inputs
                .iter()
                .map(|(subject, term)| (subject.clone(), lift(*term)))
                .collect();
            let mut bound: Vec<_> = self
                .bound_values
                .iter()
                .map(|&(place, term)| (place, lift(term)))
                .collect();
            let held: Vec<_> = self
                .held
                .iter()
                .map(|premise| HeldPremise {
                    ty: lift(premise.ty),
                    proof: premise.proof.map(&mut lift),
                })
                .collect();
            let result_as = self
                .result_as
                .map(|(machine, result)| (machine, lift(result)));
            bound.push((*binder, arena.insert(Term::Variable(0))));
            let outer = (
                std::mem::replace(&mut self.callable_scope, callables),
                std::mem::replace(&mut self.bound_values, bound),
                std::mem::replace(&mut self.held, held),
                std::mem::replace(&mut self.result_as, result_as),
            );
            let codomain = self.equality_at(id, body, &inner, satisfaction, &subjects);
            (
                self.callable_scope,
                self.bound_values,
                self.held,
                self.result_as,
            ) = outer;
            let codomain = codomain?;
            return Ok(self.signature.arena.insert(Term::Pi { domain, codomain }));
        }
        let clause = match proposition {
            Proposition::DeclarationIdentity(clause) if !clause.is_float_meaning() => clause,
            _ => {
                return Err(reject_signature(id, "law guarantee other than an Identity"));
            }
        };
        clause
            .validate()
            .map_err(|_| foreign_signature(id, "malformed declaration Identity"))?;
        let (terms, carriers) =
            self.operands_at(id, &clause.values, formals, satisfaction, inputs)?;
        let ty = self.constant(carriers[clause.left as usize]);
        Ok(self.signature.arena.insert(Term::Id {
            ty,
            left: terms[clause.left as usize],
            right: terms[clause.right as usize],
        }))
    }

    /// The generic machine body read for `id`, when it is one
    /// (`read::templates`).
    pub(super) fn template(
        &self,
        id: MachineId,
    ) -> Option<&'p crate::read::templates::TemplateBody> {
        let program = self.program;
        program
            .template_bodies
            .iter()
            .find(|(template, _)| *template == id)
            .map(|(_, body)| body)
    }

    /// Start reading machine `id`, which has `count` formals: the type of
    /// each of its machine parameters, in declared order, each now in scope
    /// as a variable bound before the formals.
    pub(super) fn enter(&mut self, id: MachineId, count: usize) -> Checked<Vec<TermHandle>> {
        let Some(template) = self.template(id) else {
            return Ok(Vec::new());
        };
        let parameters = template.callables.len();
        let mut types = Vec::with_capacity(parameters);
        for (position, callable) in template.callables.iter().enumerate() {
            let (mut ty, _) = self.ty(id, callable.result)?;
            for &parameter in callable.parameters.iter().rev() {
                let (domain, _) = self.ty(id, parameter)?;
                ty = self.signature.arena.insert(Term::Pi {
                    domain,
                    codomain: ty,
                });
            }
            types.push(ty);
            let variable = self.variable((count + parameters - 1 - position) as u32);
            self.callable_scope.push((callable.symbol, variable));
        }
        Ok(types)
    }

    /// The machine parameter `symbol` of the machine being read, in a
    /// scope that binds `outer` variables inside its formals: its variable,
    /// or the machine a law passed it where the law reads it in place.
    pub(super) fn callable_term(
        &mut self,
        id: MachineId,
        symbol: SymbolHandle,
        outer: u32,
    ) -> Checked<TermHandle> {
        let term = self
            .callable_scope
            .iter()
            .find(|(callable, _)| *callable == symbol)
            .map(|(_, term)| *term)
            .ok_or_else(|| {
                reject_signature(id, "machine parameter outside the machine that binds it")
            })?;
        Ok(shift(&mut self.signature.arena, term, 0, outer))
    }

    /// Every machine parameter of the machine being read, outermost first,
    /// in a scope that binds `outer` variables inside its formals.
    pub(super) fn callable_actuals(&mut self, outer: u32) -> Vec<TermHandle> {
        let terms: Vec<TermHandle> = self.callable_scope.iter().map(|(_, term)| *term).collect();
        terms
            .into_iter()
            .map(|term| shift(&mut self.signature.arena, term, 0, outer))
            .collect()
    }

    /// The machines an application passes, as terms of a scope that binds
    /// `outer` variables inside the formals of the machine being read: a
    /// machine parameter is its variable, a concrete machine its
    /// definition.
    pub(super) fn passed(
        &mut self,
        id: MachineId,
        machines: &[crate::body::PassedMachine],
        outer: u32,
    ) -> Checked<Vec<TermHandle>> {
        let mut terms = Vec::with_capacity(machines.len());
        for machine in machines {
            terms.push(match *machine {
                crate::body::PassedMachine::Parameter(symbol) => {
                    self.callable_term(id, symbol, outer)?
                }
                crate::body::PassedMachine::Machine(machine) => {
                    let function = self.function(machine)?;
                    self.constant(function)
                }
            });
        }
        Ok(terms)
    }

    /// What a call of the machine `member` at `operands` in a clause owes:
    /// each premise of that machine at those arguments must be one of the
    /// premises the machine being read already has. A clause has no body to
    /// prove a premise in.
    pub(super) fn owed_in_clause(
        &mut self,
        id: MachineId,
        member: SymbolHandle,
        operands: &[TermHandle],
    ) -> Checked<Vec<TermHandle>> {
        if self.stating_premises {
            return Ok(Vec::new());
        }
        let Some(machine) = self.machine_for_symbol(member) else {
            return Ok(Vec::new());
        };
        self.owed_by_machine(id, machine, operands)
    }

    pub(super) fn owed_by_machine(
        &mut self,
        id: MachineId,
        machine: MachineId,
        operands: &[TermHandle],
    ) -> Checked<Vec<TermHandle>> {
        if self.stating_premises {
            return Ok(Vec::new());
        }
        let program = self.program;
        let called = program.machine_signature(machine)?;
        if called.requires.is_empty() {
            return Ok(Vec::new());
        }
        // The called machine's own machine parameters stand for the
        // functions passed for them, which come first.
        let passed = self
            .template(machine)
            .map_or(&[][..], |template| template.callables.as_slice());
        if operands.len() < passed.len() {
            return Err(foreign_signature(
                id,
                "generic machine applied to too few machines",
            ));
        }
        let (functions, values) = operands.split_at(passed.len());
        let outer = std::mem::replace(
            &mut self.callable_scope,
            passed
                .iter()
                .zip(functions)
                .map(|(callable, &function)| (callable.symbol, function))
                .collect(),
        );
        self.stating_premises = true;
        let stated: Checked<Vec<_>> = called
            .requires
            .iter()
            .map(|premise| self.equality(machine, premise, values, None))
            .collect();
        self.stating_premises = false;
        self.callable_scope = outer;
        let mut witnesses = Vec::new();
        for premise in stated? {
            if self.witness_functions.contains(&machine) {
                witnesses.push(self.premise_witness(id, premise)?);
            }
            if !self
                .held
                .iter()
                .any(|held| self.signature.arena.structurally_equal(held.ty, premise))
            {
                return Err(reject_signature(
                    id,
                    "clause calls a machine whose premise is not a premise of the machine that states it",
                ));
            }
        }
        Ok(witnesses)
    }

    /// Each operand of a clause as a term under `formals`, and the entry of
    /// each one's carrier.
    pub(super) fn operands(
        &mut self,
        id: MachineId,
        values: &[ClauseValue],
        formals: &[TermHandle],
        satisfaction: Option<&Satisfaction>,
    ) -> Checked<(Vec<TermHandle>, Vec<u32>)> {
        self.operands_at(id, values, formals, satisfaction, &[])
    }

    pub(super) fn operands_at(
        &mut self,
        id: MachineId,
        values: &[ClauseValue],
        formals: &[TermHandle],
        satisfaction: Option<&Satisfaction>,
        inputs: &[(StructuralCaseSubject, TermHandle)],
    ) -> Checked<(Vec<TermHandle>, Vec<u32>)> {
        let mut terms = Vec::<TermHandle>::with_capacity(values.len());
        let mut carriers = Vec::with_capacity(values.len());
        for value in values {
            carriers.push(match value.carrier {
                ClauseCarrier::Structural(record) => self.ty(id, ValueType::record(record))?.1,
                ClauseCarrier::Parameter(parameter) => {
                    self.ty(
                        id,
                        ValueType::Rigid(terminal_check_tables::values::RigidType(parameter)),
                    )?
                    .1
                }
                ClauseCarrier::Scalar(ScalarType::Boolean) => self.boolean(id)?,
                ClauseCarrier::Scalar(ScalarType::Callable(contract)) => {
                    self.function_type(id, contract)?
                }
                // A fixed-width value is the integer it holds.
                ClauseCarrier::Scalar(ScalarType::Integer(_)) => self.declare_integers(id)?,
                _ => {
                    return Err(reject_signature(
                        id,
                        "law over a carrier other than mathematical data, `bool` or an integer",
                    ));
                }
            });
            let term = match &value.operand {
                // An index or payload value of a family, in its clause.
                ClauseOperand::Input(subject)
                    if let Some(&(_, term)) = inputs.iter().find(|(input, _)| input == subject) =>
                {
                    term
                }
                ClauseOperand::Scalar(ScalarTerm::Boolean(truth))
                    if value.carrier == ClauseCarrier::Scalar(ScalarType::Boolean) =>
                {
                    self.signature
                        .arena
                        .insert(if *truth { Term::TwoOne } else { Term::TwoZero })
                }
                // A value a for-every proposition binds.
                ClauseOperand::Input(subject)
                    if subject.path().is_empty()
                        && self
                            .bound_values
                            .iter()
                            .any(|(place, _)| *place == subject.root()) =>
                {
                    self.bound_values
                        .iter()
                        .rev()
                        .find(|(place, _)| *place == subject.root())
                        .map(|&(_, term)| term)
                        .expect("the guard found the bound value")
                }
                // The `k`-th formal that is a place, counting from zero, is
                // place `k + 1`; a fixed-width formal before it is a value,
                // not a place. The machine's own result is the place after
                // them: the definition it is read as, applied to the formals.
                ClauseOperand::Input(subject)
                    if subject.path().is_empty()
                        && self
                            .place_formal(id, subject.root(), formals.len())
                            .is_none() =>
                {
                    match self.result_as {
                        Some((machine, result)) if machine == id => result,
                        _ => {
                            let function = self.function(id)?;
                            let function = self.constant(function);
                            // A generic machine takes its machine parameters
                            // first.
                            let mut arguments = if self.template(id).is_some() {
                                self.callable_actuals(0)
                            } else {
                                Vec::new()
                            };
                            arguments.extend(formals.iter().copied());
                            if self.witness_functions.contains(&id) {
                                let member = self.program.machine_symbol(id)?;
                                let witnesses = self.owed_in_clause(id, member, &arguments)?;
                                arguments.extend(witnesses);
                            }
                            self.signature.arena.apply_arguments(function, &arguments)
                        }
                    }
                }
                ClauseOperand::Input(subject) if subject.path().is_empty() => self
                    .place_formal(id, subject.root(), formals.len())
                    .flatten()
                    .and_then(|formal| formals.get(formal))
                    .copied()
                    .ok_or_else(|| {
                        foreign_signature(id, "law names storage outside its formals")
                    })?,
                ClauseOperand::MathematicalApplication { machine, arguments } => {
                    let head = self.function(*machine)?;
                    let mut actuals: Vec<_> = arguments
                        .iter()
                        .map(|&argument| terms[argument as usize])
                        .collect();
                    let witnesses = self.owed_by_machine(id, *machine, &actuals)?;
                    actuals.extend(witnesses);
                    let head = self.constant(head);
                    self.signature.arena.apply_arguments(head, &actuals)
                }
                ClauseOperand::Application {
                    declaration:
                        semantic_vocabulary::ClauseDeclaration::Source {
                            supplier: None,
                            member,
                        },
                    arguments,
                } => {
                    let member = SymbolHandle::from_parts(member.0, member.1);
                    let operands: Vec<_> = arguments
                        .iter()
                        .map(|&argument| terms[argument as usize])
                        .collect();
                    if self.program.mathematical_definition(member).is_some() {
                        let entry = self.named_definition(id, member)?;
                        let function = self.constant(entry);
                        terms.push(self.signature.arena.apply_arguments(function, &operands));
                        continue;
                    }

                    // A field applied to a value is that component of it.
                    let field = match arguments.as_slice() {
                        &[value] => match values[value as usize].carrier {
                            ClauseCarrier::Structural(record) => terminal_check_tables::row(
                                &self.program.record_sources,
                                record,
                                id,
                                Construct::Machine,
                            )?
                            .fields
                            .iter()
                            .position(|field| *field == member)
                            .map(|at| (carriers[value as usize], at)),
                            _ => None,
                        },
                        _ => None,
                    };
                    let parameter = self
                        .callable_scope
                        .iter()
                        .find(|(symbol, _)| *symbol == member)
                        .map(|(_, variable)| *variable);
                    // A quotient's declaration applied to a representative
                    // is that representative's class.
                    if let Some(quotient) = self
                        .program
                        .quotients
                        .iter()
                        .find(|quotient| quotient.declaration == member)
                    {
                        let entry = self.data(id, quotient.record)?;
                        let SignatureEntryKind::Quotient {
                            carrier, relation, ..
                        } = self.signature.entries[entry as usize].kind
                        else {
                            return Err(foreign_signature(id, "quotient lost its declaration"));
                        };
                        let &[representative] = operands.as_slice() else {
                            return Err(foreign_signature(
                                id,
                                "quotient applied to other than one value",
                            ));
                        };
                        let family = self.family(carrier, relation);
                        terms.push(family.project(&mut self.signature.arena, representative));
                        continue;
                    }
                    match (field, parameter) {
                        (Some((entry, at)), _) => self.component(id, entry, operands[0], at)?,
                        // A machine parameter applied to its arguments, or
                        // passed whole to a generic machine.
                        (None, Some(variable)) => {
                            self.signature.arena.apply_arguments(variable, &operands)
                        }
                        (None, None) => {
                            // A case is read at the data the value is of:
                            // `Seq::Empty` names one case of every
                            // application of `Seq`.
                            let constructed = match value.carrier {
                                ClauseCarrier::Structural(record) => Some(record),
                                _ => None,
                            };
                            let head = self.declaration(id, member, constructed, satisfaction)?;
                            let mut arguments = operands;
                            let witnesses = self.owed_in_clause(id, member, &arguments)?;
                            arguments.extend(witnesses);
                            let head = self.constant(head);
                            self.signature.arena.apply_arguments(head, &arguments)
                        }
                    }
                }
                ClauseOperand::Formal(position)
                    if matches!(
                        value.carrier,
                        ClauseCarrier::Scalar(ScalarType::Callable(_))
                    ) =>
                {
                    *formals.get(*position as usize).ok_or_else(|| {
                        foreign_signature(id, "callable argument outside its formals")
                    })?
                }
                // Resolve current integer fields by their declared identities.
                // A case payload or indexed read needs its own evidence.
                ClauseOperand::Scalar(ScalarTerm::IntegerField {
                    version: semantic_vocabulary::ContentPlaceVersion::Current,
                    root,
                    path,
                    scalar_type,
                }) if !path.is_empty()
                    && inputs.is_empty()
                    && self.bound_values.is_empty()
                    && value.carrier
                        == ClauseCarrier::Scalar(ScalarType::Integer(*scalar_type)) =>
                {
                    let signature = self.program.machine_signature(id)?;
                    let formal = self
                        .place_formal(id, *root, formals.len())
                        .flatten()
                        .filter(|_| signature.parameters.len() == formals.len())
                        .ok_or_else(|| reject_signature(id, "integer field outside a formal"))?;
                    let mut term = formals[formal];
                    let mut owner = signature.parameters[formal];
                    for segment in path {
                        let (
                            ValueType::Record(record, ..),
                            CanonicalStructuralPathSegment::Field(field),
                        ) = (owner, segment)
                        else {
                            return Err(reject_signature(
                                id,
                                "integer projection outside a record",
                            ));
                        };
                        let fields = self.program.record_type(id, record)?.fields();
                        let position = fields
                            .iter()
                            .position(|known| known.id == *field)
                            .ok_or_else(|| foreign_signature(id, "unknown mathematical field"))?;
                        owner = fields[position].value_type;
                        let entry = self.data(id, record)?;
                        term = self.component(id, entry, term, position)?;
                    }
                    if owner.scalar() != Some(ScalarType::Integer(*scalar_type)) {
                        return Err(foreign_signature(id, "integer field changed carrier"));
                    }
                    term
                }
                // An integer formal denotes the exact value it holds.
                ClauseOperand::Scalar(ScalarTerm::Value { id: named, .. })
                    if matches!(value.carrier, ClauseCarrier::Scalar(ScalarType::Integer(_))) =>
                {
                    let position = self
                        .program
                        .machine_signature(id)?
                        .formal_values()
                        .iter()
                        .position(|known| *known == Some(*named));
                    position
                        .and_then(|position| formals.get(position))
                        .copied()
                        .ok_or_else(|| {
                            reject_signature(id, "law names an integer other than a formal")
                        })?
                }
                ClauseOperand::Scalar(ScalarTerm::WideInteger { value, .. }) => {
                    self.integer_literal(id, value.as_ref().clone())?
                }
                ClauseOperand::Scalar(ScalarTerm::Integer { value: literal, .. }) => self
                    .integer_literal(
                        id,
                        match *literal {
                            IntegerValue::Signed(value) => bignum::BigInt::from_i128(value),
                            IntegerValue::Unsigned(value) => bignum::BigInt::from_u128(value),
                        },
                    )?,
                _ => {
                    return Err(reject_signature(
                        id,
                        "law operand other than a formal, a constructor or a mathematical call",
                    ));
                }
            };
            terms.push(term);
        }
        Ok((terms, carriers))
    }

    /// The formal of `id` that a clause names as place `root`: `Some(None)`
    /// for a place outside its formals, and `None` for its result's place.
    /// When every formal is a place, as for any machine of data alone, the
    /// `k`-th formal is place `k + 1` and the result's place follows them.
    pub(super) fn place_formal(
        &self,
        id: MachineId,
        root: semantic_vocabulary::PlaceId,
        count: usize,
    ) -> Option<Option<usize>> {
        let place = usize::try_from(root.get().checked_sub(1)?).ok()?;
        let signature = self
            .program
            .signatures
            .get(id)
            .filter(|signature| signature.parameters.len() == count)
            .filter(|signature| (0..count).any(|position| !signature.is_place(position)));
        let Some(signature) = signature else {
            return (place != count).then_some((place < count).then_some(place));
        };
        if signature.structural_result_place() == Some(root) {
            return None;
        }
        Some(
            (0..count)
                .filter(|&position| signature.is_place(position))
                .nth(place),
        )
    }

    /// The entry a clause applies: a machine with a result, a case, or the
    /// satisfier of a trait operation under the law's own trait application.
    pub(super) fn declaration(
        &mut self,
        id: MachineId,
        member: SymbolHandle,
        constructed: Option<StructuralTypeId>,
        satisfaction: Option<&Satisfaction>,
    ) -> Checked<u32> {
        let program = self.program;
        if let Some(machine) = self.machine_for_symbol(member) {
            return self.function(machine);
        }
        // The data a case literal constructs comes first: every application
        // of generic data has the same case symbols.
        let records = constructed
            .into_iter()
            .chain(program.self_containing.iter());
        for record in records {
            let Some(source) = program.record_sources.get(record) else {
                continue;
            };
            if let Some(case) = source.cases.iter().position(|(case, _)| *case == member) {
                let entry = self.data(id, record)?;
                let SignatureEntryKind::Data { shape, .. } =
                    &self.signature.entries[entry as usize].kind
                else {
                    return Err(foreign_signature(id, "case of data without cases"));
                };
                return Ok(shape.constructor_entry(entry, case));
            }
        }
        if let Some(law) = satisfaction {
            let operation = self
                .satisfactions
                .iter()
                .find(|other| {
                    other.declaring_trait == law.declaring_trait
                        && other.scope == law.scope
                        && other.group == law.group
                        && other.requirement == member
                })
                .ok_or_else(|| {
                    reject_signature(
                        id,
                        "declared law applies an operation that no machine satisfies at these type arguments",
                    )
                })?;
            return self.function(operation.machine);
        }
        Err(reject_signature(
            id,
            "clause applies a declaration outside the mathematical signature",
        ))
    }

    /// What each slot of a body stands for before any `let`: each formal,
    /// and nothing yet for a local.
    pub(super) fn formal_slots(&mut self, formals: usize, slots: usize) -> Vec<Option<Bound>> {
        (0..slots.max(formals))
            .map(|slot| {
                (slot < formals).then(|| Bound {
                    term: self.variable((formals - 1 - slot) as u32),
                    field: None,
                    applied: None,
                })
            })
            .collect()
    }

    /// Binds each `let` of a body to the term of its value, in order.
    pub(super) fn locals(
        &mut self,
        id: MachineId,
        statements: &[&Statement],
        slots: &mut [Option<Bound>],
        aliases: &[usize],
    ) -> Checked<()> {
        for statement in statements {
            let Statement::Bind { slot, value } = statement else {
                continue;
            };
            // A law that is not about its own result returns a value only
            // so that it can be called as a statement.
            if matches!(&value.kind,
                ExpressionKind::Call { callee: CallTarget::Machine(callee), .. }
                    if self.states_law(*callee) && !self.names_result(*callee))
            {
                continue;
            }
            let bound = {
                let scope = Scope {
                    slots: &*slots,
                    aliases,
                    case: None,
                    recursion: None,
                    depth: 0,
                    induction: true,
                    value: None,
                };
                self.expression(id, value, &scope)?
            };
            *slots.get_mut(*slot).ok_or_else(|| {
                foreign_signature(id, "mathematical local outside its body's slots")
            })? = Some(bound);
        }
        Ok(())
    }
}

#[cfg(test)]
pub(super) mod test_support {
    use super::*;
    use crate::body::{CaseType, RecordField, RecordType, Signature, StorageShape};
    use crate::read::places::RecordSource;
    use crate::source_state::TypedTrees;
    use crate::source_symbols::{SymbolTableBuilder, builtin_type_symbols};
    use source_provenance::DependencyScope;
    use source_text::{SourceId, SourceSpan, Span};
    use symbols::{SymbolKind, SymbolNameRef};

    pub(in super::super) struct FixtureSymbols {
        pub(in super::super) nat: SymbolHandle,
        pub(in super::super) zero: SymbolHandle,
        pub(in super::super) succ: SymbolHandle,
        pub(in super::super) prev: SymbolHandle,
        pub(in super::super) pair: SymbolHandle,
        pub(in super::super) pair_a: SymbolHandle,
        pub(in super::super) quot: SymbolHandle,
        pub(in super::super) rel: SymbolHandle,
        pub(in super::super) trait_sym: SymbolHandle,
        pub(in super::super) req_sym: SymbolHandle,
        pub(in super::super) m1: SymbolHandle,
        pub(in super::super) m2: SymbolHandle,
        pub(in super::super) m3: SymbolHandle,
        pub(in super::super) mparam: SymbolHandle,
        pub(in super::super) external: SymbolHandle,
    }

    pub(in super::super) fn record_type(identity: &str, shape: StorageShape) -> RecordType {
        RecordType {
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            cleanup: None,
            identity: identity.to_owned(),
            shape,
            requires: Vec::new(),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: Vec::new(),
        }
    }

    pub(in super::super) fn build_typed_trees() -> (TypedTrees, FixtureSymbols) {
        let mut builder = SymbolTableBuilder::new();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let decls = builder.insert_children(
            root,
            builtin_type_symbols().into_iter().chain([
                (SymbolKind::Data, SymbolNameRef::Static("Nat")),
                (SymbolKind::Data, SymbolNameRef::Static("Pair")),
                (SymbolKind::Data, SymbolNameRef::Static("Quot")),
                (SymbolKind::Machine, SymbolNameRef::Static("rel")),
                (SymbolKind::Trait, SymbolNameRef::Static("OrderTrait")),
                (SymbolKind::Machine, SymbolNameRef::Static("m1")),
                (SymbolKind::Machine, SymbolNameRef::Static("m2")),
                (SymbolKind::Machine, SymbolNameRef::Static("m3")),
                (SymbolKind::Machine, SymbolNameRef::Static("external")),
            ]),
        );
        let base = symbols::BUILTIN_TYPE_COUNT as u32;
        let nat = decls.handle_at(base);
        let pair = decls.handle_at(base + 1);
        let quot = decls.handle_at(base + 2);
        let rel = decls.handle_at(base + 3);
        let trait_sym = decls.handle_at(base + 4);
        let m1 = decls.handle_at(base + 5);
        let m2 = decls.handle_at(base + 6);
        let m3 = decls.handle_at(base + 7);
        let external = decls.handle_at(base + 8);

        let nat_cases = builder.insert_children(
            nat,
            [
                (SymbolKind::Variant, SymbolNameRef::Static("Zero")),
                (SymbolKind::Variant, SymbolNameRef::Static("Succ")),
            ],
        );
        let zero = nat_cases.handle_at(0);
        let succ = nat_cases.handle_at(1);
        let prev = builder
            .insert_children(succ, [(SymbolKind::Field, SymbolNameRef::Static("prev"))])
            .handle_at(0);
        let pair_a = builder
            .insert_children(pair, [(SymbolKind::Field, SymbolNameRef::Static("a"))])
            .handle_at(0);
        let req_sym = builder
            .insert_children(
                trait_sym,
                [(SymbolKind::Machine, SymbolNameRef::Static("req"))],
            )
            .handle_at(0);
        let mparam = builder
            .insert_children(
                m1,
                [(SymbolKind::MachineParameter, SymbolNameRef::Static("F"))],
            )
            .handle_at(0);

        let typed = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        (
            typed,
            FixtureSymbols {
                nat,
                zero,
                succ,
                prev,
                pair,
                pair_a,
                quot,
                rel,
                trait_sym,
                req_sym,
                m1,
                m2,
                m3,
                mparam,
                external,
            },
        )
    }

    pub(in super::super) fn new_program<'t>(typed: &'t TypedTrees) -> Program<'t> {
        let mut program = Program::with_captures(
            typed,
            false,
            DependencyScope::Product,
            crate::shared_reading(typed),
        );
        program.mathematical = true;
        program
    }

    pub(in super::super) fn add_nat_record(
        program: &mut Program<'_>,
        syms: &FixtureSymbols,
    ) -> StructuralTypeId {
        let nat_id = StructuralTypeId::new(program.records.len() as u64 + 1).expect("nonzero");
        let record = record_type(
            "Nat",
            StorageShape::Sum(vec![
                CaseType {
                    id: StructuralCaseId::new(1).expect("nonzero"),
                    identity: "Zero".to_owned(),
                    fields: Vec::new(),
                },
                CaseType {
                    id: StructuralCaseId::new(2).expect("nonzero"),
                    identity: "Succ".to_owned(),
                    fields: vec![RecordField {
                        id: StructuralFieldId::new(1).expect("nonzero"),
                        identity: "prev".to_owned(),
                        value_type: ValueType::record(nat_id),
                        byte_predicates: Default::default(),
                    }],
                },
            ]),
        );
        let source = RecordSource {
            declaration: syms.nat,
            cases: vec![(syms.zero, Vec::new()), (syms.succ, vec![syms.prev])],
            ..RecordSource::default()
        };
        program.records.push(record);
        program.record_sources.push(source);
        program.self_containing.insert(nat_id);
        nat_id
    }

    pub(in super::super) fn add_machine(
        program: &mut Program<'_>,
        bodies: &mut IdTable<MachineId, Body>,
        symbol: SymbolHandle,
        signature: Signature,
        body: Body,
        name: &str,
        declared: Option<SourceSpan>,
    ) -> MachineId {
        let id = program.reserve_row(symbol).expect("reserve machine");
        *program.signatures.get_mut(id).expect("signature row") = signature;
        if let Some(names) = program.machine_names_mut(id) {
            names.machine = name.to_owned();
            names.declared = declared;
        }
        bodies.push(body);
        id
    }

    pub(in super::super) fn sample_span(start: usize, end: usize) -> SourceSpan {
        SourceSpan::new(SourceId(1), Span::new(start, end))
    }

    pub(in super::super) fn empty_body(slots: Vec<ValueType>) -> Body {
        Body {
            assembly_target_requirement: Default::default(),
            slots,
            statements: Vec::new(),
        }
    }

    pub(in super::super) fn new_converter<'p, 't>(
        program: &'p Program<'t>,
        bodies: &'p IdTable<MachineId, Body>,
        satisfactions: &'p [Satisfaction],
    ) -> Converter<'p, 't> {
        let mut machines = IdTable::default();
        let mut functions = IdTable::default();
        for _ in program.symbols.iter() {
            machines.push(Read::Unread);
            functions.push(Read::Unread);
        }
        let (symbol_to_machine, entered_to_machine) = super::super::build_symbol_indices(program);
        Converter {
            type_parameters: vec![None; program.mathematical_type_binders.len()],
            program,
            bodies,
            satisfactions,
            symbol_to_machine,
            entered_to_machine,
            signature: MathematicalSignature::default(),
            named_definitions: vec![Read::Unread; program.typed.mathematical_definitions().len()],
            named_machine_families: Vec::new(),
            data: Vec::new(),
            boolean: None,
            function_types: Vec::new(),
            machines,
            functions,
            fueled: Vec::new(),
            equations: Vec::new(),
            unfolding: None,
            within: None,
            result_as: None,
            callable_scope: Vec::new(),
            bound_values: Vec::new(),
            generic_premises: Vec::new(),
            held: Vec::new(),
            witness_functions: Vec::new(),
            pointwise_laws: Vec::new(),
            stating_premises: false,
            integers: None,
            families: Vec::new(),
            generic: Vec::new(),
            named_records: Vec::new(),
            declaring: Vec::new(),
            owner_law_buckets: super::super::OwnerLawBucketIndex::default(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::test_support::*;
    use super::*;
    use crate::body::Signature;
    use semantic_vocabulary::{
        ClauseDeclaration, ClauseIdentity, IeeeFloatFormat, PlaceId, ScalarType,
    };
    use terminal_check_tables::RefusalReason;

    fn nat_place_identity(nat: StructuralTypeId, left_place: u64, right_place: u64) -> Proposition {
        Proposition::DeclarationIdentity(ClauseIdentity {
            values: vec![
                ClauseValue {
                    carrier: ClauseCarrier::Structural(nat),
                    operand: ClauseOperand::Input(StructuralCaseSubject::new(
                        PlaceId::new(left_place).expect("nonzero"),
                        Vec::new(),
                    )),
                },
                ClauseValue {
                    carrier: ClauseCarrier::Structural(nat),
                    operand: ClauseOperand::Input(StructuralCaseSubject::new(
                        PlaceId::new(right_place).expect("nonzero"),
                        Vec::new(),
                    )),
                },
            ],
            left: 0,
            right: 1,
        })
    }

    #[test]
    fn fuel_law_from_requirement_only_lowers_with_fuel_result() {
        let (typed, syms) = build_typed_trees();
        let mut program = new_program(&typed);
        let nat = add_nat_record(&mut program, &syms);
        let mut bodies = IdTable::default();
        let mut sig = Signature::unread();
        sig.parameters = vec![ValueType::record(nat)];
        sig.result = Some(ValueType::record(nat));
        let m1 = add_machine(
            &mut program,
            &mut bodies,
            syms.m1,
            sig,
            empty_body(vec![ValueType::record(nat)]),
            "fueled_op",
            None,
        );
        let satisfactions = vec![Satisfaction {
            machine: m1,
            declaring_trait: syms.trait_sym,
            requirement: syms.req_sym,
            scope: vec![ValueType::record(nat)],
            group: None,
            ensures: vec![nat_place_identity(nat, 2, 1)],
        }];

        let mut converter = new_converter(&program, &bodies, &satisfactions);
        let nat_entry = converter.data(m1, nat).expect("declare Nat");
        let shape = converter.shape(nat_entry);
        let pred_body = converter.canonical_pred(&shape, nat_entry, 0, 1);
        let nat_ty = converter.constant(nat_entry);
        let unary_ty = converter.signature.arena.insert(Term::Pi {
            domain: nat_ty,
            codomain: nat_ty,
        });
        let pred_entry = converter.push(
            Declaration::definition(0, unary_ty, pred_body),
            SignatureEntryKind::Function {
                machine: syms.m2,
                cases: None,
            },
            "pred".to_owned(),
        );
        let monus_body = converter.canonical_monus(&shape, nat_entry, 0, 1, pred_entry);
        let binary_ty = converter.signature.arena.insert(Term::Pi {
            domain: nat_ty,
            codomain: unary_ty,
        });
        let _monus_entry = converter.push(
            Declaration::definition(0, binary_ty, monus_body),
            SignatureEntryKind::Function {
                machine: syms.m3,
                cases: None,
            },
            "saturating_sub".to_owned(),
        );
        let over_fuel = converter.push(
            Declaration::assumption(0, binary_ty),
            SignatureEntryKind::Function {
                machine: syms.m1,
                cases: None,
            },
            "fueled_op over fuel".to_owned(),
        );
        let fn_entry = converter.push(
            Declaration::assumption(0, unary_ty),
            SignatureEntryKind::Function {
                machine: syms.m1,
                cases: None,
            },
            "fueled_op".to_owned(),
        );
        *converter.functions.get_mut(m1).expect("fn row") = Read::Function(fn_entry);
        converter.fueled.push((m1, over_fuel, nat_entry, 0));

        let laws = converter
            .read_laws(m1)
            .expect("fuel law stated only by its requirement lowers");
        assert_eq!(laws.len(), 1);
        assert!(matches!(
            converter.signature.laws[laws[0] as usize].proof,
            LawProof::Fuel { .. }
        ));
    }

    #[test]
    fn laws_distinguishes_foreign_identities_and_violations() {
        let (typed, syms) = build_typed_trees();
        let mut program = new_program(&typed);
        let nat = add_nat_record(&mut program, &syms);
        let mut bodies = IdTable::default();

        let mut sig1 = Signature::unread();
        sig1.parameters = vec![ValueType::record(nat)];
        let m1 = add_machine(
            &mut program,
            &mut bodies,
            syms.m1,
            sig1,
            empty_body(vec![ValueType::record(nat)]),
            "m1",
            None,
        );
        let mut sig2 = Signature::unread();
        sig2.parameters = vec![ValueType::record(nat)];
        sig2.requires = vec![nat_place_identity(nat, 1, 1)];
        let m2 = add_machine(
            &mut program,
            &mut bodies,
            syms.m2,
            sig2,
            empty_body(vec![ValueType::record(nat)]),
            "m2",
            None,
        );
        program.template_bodies.push((
            m1,
            crate::read::templates::TemplateBody {
                callables: vec![crate::read::templates::Callable {
                    symbol: syms.mparam,
                    name: "F".to_owned(),
                    parameters: vec![ValueType::record(nat)],
                    result: ValueType::record(nat),
                }],
                values: Vec::new(),
                value: None,
                citations: vec![(syms.external, Vec::new())],
                lowered: false,
            },
        ));
        program.template_bodies.push((
            m2,
            crate::read::templates::TemplateBody {
                callables: vec![crate::read::templates::Callable {
                    symbol: syms.mparam,
                    name: "F".to_owned(),
                    parameters: vec![ValueType::record(nat)],
                    result: ValueType::record(nat),
                }],
                values: Vec::new(),
                value: None,
                citations: Vec::new(),
                lowered: false,
            },
        ));
        program
            .quotients
            .push(crate::read::quotients::QuotientRecord {
                record: nat,
                declaration: syms.quot,
                identity: "Quot".to_owned(),
                carrier: nat,
                relation: syms.rel,
                relation_name: "rel".to_owned(),
                formula: nat_place_identity(nat, 1, 2),
                rows: Vec::new(),
            });

        let mut converter = new_converter(&program, &bodies, &[]);
        let nat_entry = converter.boolean(m1).expect("declare bool placeholder");
        let nat_var = converter.variable(0);

        // ForeignIdentity: non-law reading state in `self.machines`.
        *converter.machines.get_mut(m1).expect("row") = Read::Function(0);
        let err = converter.laws(m1).unwrap_err();
        assert_eq!(err.reason, RefusalReason::ForeignIdentity);
        *converter.machines.get_mut(m1).expect("row") = Read::Unread;

        // ForeignIdentity: template citation symbol missing from `program.symbols`.
        let mut sig_with_goal = Signature::unread();
        sig_with_goal.parameters = vec![ValueType::record(nat)];
        sig_with_goal.ensures = vec![Proposition::DeclarationIdentity(ClauseIdentity {
            values: vec![ClauseValue {
                carrier: ClauseCarrier::Scalar(ScalarType::Boolean),
                operand: ClauseOperand::Scalar(ScalarTerm::Boolean(true)),
            }],
            left: 0,
            right: 0,
        })];
        let mut program_missing_cite = new_program(&typed);
        let nat_missing = add_nat_record(&mut program_missing_cite, &syms);
        let mut sig_missing = Signature::unread();
        sig_missing.parameters = vec![ValueType::record(nat_missing)];
        sig_missing.ensures = sig_with_goal.ensures;
        let mut bodies_missing_cite = IdTable::default();
        let m_cite = add_machine(
            &mut program_missing_cite,
            &mut bodies_missing_cite,
            syms.m1,
            sig_missing,
            empty_body(Vec::new()),
            "m_cite",
            None,
        );
        program_missing_cite.template_bodies.push((
            m_cite,
            crate::read::templates::TemplateBody {
                callables: Vec::new(),
                values: Vec::new(),
                value: None,
                citations: vec![(syms.external, Vec::new())],
                lowered: false,
            },
        ));
        let mut conv_cite = new_converter(&program_missing_cite, &bodies_missing_cite, &[]);
        let err = conv_cite.read_laws(m_cite).unwrap_err();
        assert_eq!(err.reason, RefusalReason::ForeignIdentity);

        // ForeignIdentity: malformed DeclarationIdentity (out-of-bounds left/right).
        let malformed = Proposition::DeclarationIdentity(ClauseIdentity {
            values: Vec::new(),
            left: 0,
            right: 0,
        });
        let err = converter
            .equality(m1, &malformed, &[nat_var], None)
            .unwrap_err();
        assert_eq!(err.reason, RefusalReason::ForeignIdentity);

        // ForeignIdentity: generic machine applied to too few machines in owed_by_machine.
        let err = converter.owed_by_machine(m1, m2, &[]).unwrap_err();
        assert_eq!(err.reason, RefusalReason::ForeignIdentity);

        // ForeignIdentity: ClauseOperand::Input naming storage outside formals.
        let outside_storage = [ClauseValue {
            carrier: ClauseCarrier::Scalar(ScalarType::Boolean),
            operand: ClauseOperand::Input(StructuralCaseSubject::new(
                PlaceId::new(9).expect("nonzero"),
                Vec::new(),
            )),
        }];
        let err = converter
            .operands(m1, &outside_storage, &[nat_var], None)
            .unwrap_err();
        assert_eq!(err.reason, RefusalReason::ForeignIdentity);

        // ForeignIdentity: quotient entry is not SignatureEntryKind::Quotient.
        converter.data.push((nat, nat_entry));
        let quot_app = [ClauseValue {
            carrier: ClauseCarrier::Scalar(ScalarType::Boolean),
            operand: ClauseOperand::Application {
                declaration: ClauseDeclaration::Source {
                    supplier: None,
                    member: (syms.quot.arena_index(), syms.quot.generation()),
                },
                arguments: Vec::new(),
            },
        }];
        let err = converter
            .operands(m1, &quot_app, &[nat_var], None)
            .unwrap_err();
        assert_eq!(err.reason, RefusalReason::ForeignIdentity);

        // ForeignIdentity: quotient applied to != 1 value.
        let quot_entry = converter.push(
            Declaration::assumption(0, nat_var),
            SignatureEntryKind::Quotient {
                declaration: syms.quot,
                carrier: nat_entry,
                relation: nat_entry,
                laws: [0; 4],
                type_identity: "Quot".to_owned(),
            },
            "Quot".to_owned(),
        );
        converter.data[0] = (nat, quot_entry);
        let err = converter
            .operands(m1, &quot_app, &[nat_var], None)
            .unwrap_err();
        assert_eq!(err.reason, RefusalReason::ForeignIdentity);

        // ForeignIdentity: callable Formal position outside formals.
        let bad_callable = [ClauseValue {
            carrier: ClauseCarrier::Scalar(ScalarType::Callable(
                semantic_vocabulary::CallableContractId::new(1).expect("nonzero"),
            )),
            operand: ClauseOperand::Formal(5),
        }];
        // Declare a dummy function_type cache hit so carrier resolves first.
        let contract = semantic_vocabulary::CallableContractId::new(1).expect("nonzero");
        converter.function_types.push((contract, nat_entry));
        let err = converter
            .operands(m1, &bad_callable, &[nat_var], None)
            .unwrap_err();
        assert_eq!(err.reason, RefusalReason::ForeignIdentity);

        // ForeignIdentity: case of data whose entry is not SignatureEntryKind::Data.
        let err = converter
            .declaration(m1, syms.zero, Some(nat), None)
            .unwrap_err();
        assert_eq!(err.reason, RefusalReason::ForeignIdentity);

        // ForeignIdentity: Bind slot outside body slots.
        let bind_out = Statement::Bind {
            slot: 99,
            value: Expression {
                call_context: None,
                kind: ExpressionKind::Boolean(true),
                result: Some(ValueType::plain(ScalarType::Boolean)),
                source: crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
            },
        };
        let mut slots = vec![None; 1];
        let err = converter
            .locals(m1, &[&bind_out], &mut slots, &[0])
            .unwrap_err();
        assert_eq!(err.reason, RefusalReason::ForeignIdentity);

        // Honest Unsupported: non-Identity proposition and float-meaning Identity.
        let non_id = Proposition::Equal(ScalarTerm::Boolean(true), ScalarTerm::Boolean(true));
        let err = converter
            .equality(m1, &non_id, &[nat_var], None)
            .unwrap_err();
        assert_eq!(err.reason, RefusalReason::Violation);

        let float_id = Proposition::DeclarationIdentity(ClauseIdentity {
            values: vec![ClauseValue {
                carrier: ClauseCarrier::FloatMeaning(IeeeFloatFormat::Binary64),
                operand: ClauseOperand::Scalar(ScalarTerm::Boolean(true)),
            }],
            left: 0,
            right: 0,
        });
        let err = converter
            .equality(m1, &float_id, &[nat_var], None)
            .unwrap_err();
        assert_eq!(err.reason, RefusalReason::Violation);

        // Honest Unsupported: float carrier, missing machine parameter, unknown declaration.
        let float_carrier = [ClauseValue {
            carrier: ClauseCarrier::Scalar(ScalarType::IeeeFloat(IeeeFloatFormat::Binary64)),
            operand: ClauseOperand::Scalar(ScalarTerm::Boolean(true)),
        }];
        let err = converter
            .operands(m1, &float_carrier, &[nat_var], None)
            .unwrap_err();
        assert_eq!(err.reason, RefusalReason::Violation);

        let err = converter.callable_term(m1, syms.mparam, 0).unwrap_err();
        assert_eq!(err.reason, RefusalReason::Violation);

        let err = converter
            .declaration(m1, syms.external, None, None)
            .unwrap_err();
        assert_eq!(err.reason, RefusalReason::Violation);
    }
}
