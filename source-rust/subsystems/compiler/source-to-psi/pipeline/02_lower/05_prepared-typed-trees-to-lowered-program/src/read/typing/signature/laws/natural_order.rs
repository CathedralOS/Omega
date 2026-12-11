use super::*;

impl<'p> Converter<'p, '_> {
    /// The scripts of the induction on fuel `k` by which a law that cites
    /// itself at a computed natural is proved: for every `k` with
    /// `x_r ∸ k = 0`, the law, where `x_r` is the ranked formal. With no
    /// fuel, each call the law makes of itself is unreachable, since it owes
    /// its descent `S e ∸ x_r = 0` (`not_lt_of_le_zero`). At `S k` the
    /// guard `x_r ∸ k` is split: at zero the hypothesis at the same
    /// arguments is the goal (`read_laws`), and otherwise the body runs,
    /// where a call is within `k` (`le_of_lt_of_sub_between`), which is the
    /// hypothesis's premise at the call's arguments. The law itself is
    /// then this at `k = x_r`, whose premise `sub_self` gives
    /// (`wiki/drafts/designs/computed_descent_recursion.md`).
    pub(super) fn within(
        &mut self,
        id: MachineId,
        formals: &[(TermHandle, u32)],
    ) -> Checked<Within> {
        let not_ranked =
            || reject_signature(id, "law that cites itself without a ranking on one formal");
        let ranking = self
            .program
            .signatures
            .get(id)
            .and_then(|signature| signature.ranking.as_ref())
            .ok_or_else(not_ranked)?;
        let [measure] = ranking.measures.as_slice() else {
            return Err(not_ranked());
        };
        let ExpressionKind::Slot(measure) = measure.kind else {
            return Err(not_ranked());
        };
        let &(_, data) = formals
            .get(measure)
            .ok_or_else(|| foreign_signature(id, "ranking measure slot outside machine formals"))?;
        let order = self.natural_order(id, data)?;
        let [exhausted, step, sub_self] = self.within_lemmas(id, data, order)?;
        let count = formals.len();
        let unfolding = Unfolding {
            machine: id,
            measure,
            formals: count,
            bound: None,
            exhausted,
            step,
            successor: false,
        };
        let zero = self.unfolding_script(id, count, None, 0, unfolding)?;
        // Under `S k`, the guard's successor names its field after `k`.
        let successor = self.unfolding_script(
            id,
            count,
            None,
            2,
            Unfolding {
                successor: true,
                ..unfolding
            },
        )?;
        Ok(Within {
            data,
            order,
            measure,
            zero,
            successor,
            sub_self,
        })
    }

    /// The law `clause` for every amount of fuel `k` that reaches the
    /// ranked formal: over `k` and then `types` (the machine parameters and
    /// formals), under the clause's premises and `x_r ∸ k = 0`, proved by
    /// induction on `k` with the scripts of `within`. Its statement entry.
    pub(super) fn within_law(
        &mut self,
        id: MachineId,
        within: &Within,
        types: &[TermHandle],
        clause: Law,
    ) -> Checked<u32> {
        let shape = self.shape(within.data);
        let (Some(zero), Some(successor)) = (
            (0..shape.cases()).find(|&case| shape.arity(case) == 0),
            (0..shape.cases()).find(|&case| shape.arity(case) == 1),
        ) else {
            return Err(foreign_signature(id, "fuel without a zero and a successor"));
        };
        let all = types.len();
        let count = self.formals(id)?.len();
        let ([zero_value, _], nat, monus) = self.natural_terms(id, within.data, within.order)?;
        // The fuel is bound outside the machine parameters and formals, so
        // the clause's premises and goal read as they stand.
        let ranked = self.variable((count - 1 - within.measure) as u32);
        let fuel = self.variable(all as u32);
        let reached = self.signature.arena.apply_arguments(monus, &[ranked, fuel]);
        let reached = self.signature.arena.insert(Term::Id {
            ty: nat,
            left: reached,
            right: zero_value,
        });
        let mut premises = clause.premises;
        premises.push(reached);
        // The case of `S k` splits on the guard `x_r ∸ k`, under `k`.
        let ranked_in = self.variable((count - 1 - within.measure) as u32 + 1);
        let rest = self.variable(0);
        let guard = self
            .signature
            .arena
            .apply_arguments(monus, &[ranked_in, rest]);
        let same = Citation {
            evidence: Evidence::Hypothesis { field: 0, at: None },
            arguments: (0..all)
                .map(|position| self.variable((all - position) as u32))
                .collect(),
            descent: None,
        };
        let mut guarded = vec![LawCase::default(); shape.cases()];
        guarded[zero].citations.push(same);
        guarded[successor] = within.successor.clone();
        let mut cases = vec![LawCase::default(); shape.cases()];
        cases[zero] = within.zero.clone();
        cases[successor].split = Some(LawSplit {
            subject: SplitSubject::Value(guard),
            data: within.data,
            cases: guarded,
        });
        let mut formals = Vec::with_capacity(types.len() + 1);
        formals.push(nat);
        formals.extend_from_slice(types);
        let mut statement = self.implication(&premises, clause.goal);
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
            format!("{} within fuel", clause.machine_name),
        );
        let mut formal_names = Vec::with_capacity(clause.formal_names.len() + 1);
        formal_names.push("fuel".to_owned());
        formal_names.extend(clause.formal_names);
        self.signature.laws.push(Law {
            statement: entry,
            formals,
            premises,
            proof: LawProof::Cases {
                formal: 0,
                data: within.data,
                cases,
                mutual: Vec::new(),
            },
            formal_names,
            ..clause
        });
        Ok(entry)
    }

    /// The statement entries of the natural order's lemmas a law's
    /// induction on fuel cites (`within`): `not_lt_of_le_zero(e, a)`
    /// (`a ∸ 0 = 0` and `S e ∸ a = 0` give `S 0 = 0`),
    /// `le_of_lt_of_sub_between(e, a, k, w)` (`a ∸ k = S w`,
    /// `a ∸ S k = 0` and `S e ∸ a = 0` give `e ∸ k = 0`) and `sub_self(a)`
    /// (`a ∸ a = 0`).
    pub(super) fn within_lemmas(
        &mut self,
        id: MachineId,
        data: u32,
        order: u32,
    ) -> Checked<[u32; 3]> {
        let ([zero, succ], nat, monus) = self.natural_terms(id, data, order)?;
        let arena = &mut self.signature.arena;
        let id_at = |arena: &mut mathematical_kernel::TermArena, left, right| {
            arena.insert(Term::Id {
                ty: nat,
                left,
                right,
            })
        };
        let monus_at = |arena: &mut mathematical_kernel::TermArena, left, right| {
            arena.apply_arguments(monus, &[left, right])
        };
        let one = arena.apply_arguments(succ, &[zero]);
        let absurd = id_at(arena, one, zero);
        // `not_lt_of_le_zero` under `e`, `a`.
        let (e, a) = (
            arena.insert(Term::Variable(1)),
            arena.insert(Term::Variable(0)),
        );
        let at_zero = monus_at(arena, a, zero);
        let at_zero = id_at(arena, at_zero, zero);
        let succ_e = arena.apply_arguments(succ, &[e]);
        let below = monus_at(arena, succ_e, a);
        let below = id_at(arena, below, zero);
        // `le_of_lt_of_sub_between` under `e`, `a`, `k`, `w`.
        let (e4, a4, k4, w4) = (
            arena.insert(Term::Variable(3)),
            arena.insert(Term::Variable(2)),
            arena.insert(Term::Variable(1)),
            arena.insert(Term::Variable(0)),
        );
        let succ_w = arena.apply_arguments(succ, &[w4]);
        let above = monus_at(arena, a4, k4);
        let above = id_at(arena, above, succ_w);
        let succ_k = arena.apply_arguments(succ, &[k4]);
        let within = monus_at(arena, a4, succ_k);
        let within = id_at(arena, within, zero);
        let succ_e4 = arena.apply_arguments(succ, &[e4]);
        let below4 = monus_at(arena, succ_e4, a4);
        let below4 = id_at(arena, below4, zero);
        let reached = monus_at(arena, e4, k4);
        let reached = id_at(arena, reached, zero);
        // `sub_self` under `a`.
        let a1 = arena.insert(Term::Variable(0));
        let itself = monus_at(arena, a1, a1);
        let itself = id_at(arena, itself, zero);
        let exhausted = self.natural_lemma(
            id,
            nat,
            NaturalLemma {
                name: "not_lt_of_le_zero",
                formals: 2,
                premises: &[at_zero, below],
                goal: absurd,
                refused: "recursive call at a computed value whose natural order has no lemma `not_lt_of_le_zero(e, a)`: `saturating_sub(a, Zero) = Zero` and `saturating_sub(Succ e, a) = Zero` give `Succ Zero = Zero`",
            },
        )?;
        let step = self.natural_lemma(
            id,
            nat,
            NaturalLemma {
                name: "le_of_lt_of_sub_between",
                formals: 4,
                premises: &[above, within, below4],
                goal: reached,
                refused: "recursive call at a computed value whose natural order has no lemma `le_of_lt_of_sub_between(e, a, k, w)`: `saturating_sub(a, k) = Succ w`, `saturating_sub(a, Succ k) = Zero` and `saturating_sub(Succ e, a) = Zero` give `saturating_sub(e, k) = Zero`",
            },
        )?;
        let sub_self = self.natural_lemma(
            id,
            nat,
            NaturalLemma {
                name: "sub_self",
                formals: 1,
                premises: &[],
                goal: itself,
                refused: "recursive call at a computed value whose natural order has no lemma `sub_self(a)`: `saturating_sub(a, a) = Zero`",
            },
        )?;
        Ok([exhausted, step, sub_self])
    }

    /// The statement entry of the natural order's lemma that a unit of fuel
    /// that does not yet reach the ranked argument is the last one it
    /// needs: `a ∸ k = S w` and `a ∸ S k = 0` give `a = S k`, over the
    /// order at `order`. Core states it as `succ_of_sub_between`.
    pub(super) fn order_lemma(&mut self, id: MachineId, data: u32, order: u32) -> Checked<u32> {
        let ([zero, succ], nat, monus) = self.natural_terms(id, data, order)?;
        // Under `a`, `k`, `w`.
        let (a, k, w) = (self.variable(2), self.variable(1), self.variable(0));
        let arena = &mut self.signature.arena;
        let succ_w = arena.apply_arguments(succ, &[w]);
        let succ_k = arena.apply_arguments(succ, &[k]);
        let above = arena.apply_arguments(monus, &[a, k]);
        let above = arena.insert(Term::Id {
            ty: nat,
            left: above,
            right: succ_w,
        });
        let within = arena.apply_arguments(monus, &[a, succ_k]);
        let within = arena.insert(Term::Id {
            ty: nat,
            left: within,
            right: zero,
        });
        let goal = arena.insert(Term::Id {
            ty: nat,
            left: a,
            right: succ_k,
        });
        self.natural_lemma(
            id,
            nat,
            NaturalLemma {
                name: "succ_of_sub_between",
                formals: 3,
                premises: &[above, within],
                goal,
                refused: "recursive call at a computed value whose natural order has no lemma `succ_of_sub_between(a, k, w)`: `saturating_sub(a, k) = Succ w` and `saturating_sub(a, Succ k) = Zero` give `a = Succ k`",
            },
        )
    }

    /// The statement entries of the natural order's lemmas a machine's
    /// recursive equation cites (`equation`), over the order at `order`:
    /// that `S p ∸ p = 0` is absurd (`not_succ_le_self(p)`), that
    /// `S e ∸ 0 = 0` is (`not_succ_le_zero(e)`), and that `S e ∸ S p = 0`
    /// gives `e ∸ p = 0` (`le_of_succ_le_succ(e, p)`). Each concludes
    /// `S 0 = 0` where it is absurd.
    pub(super) fn equation_lemmas(
        &mut self,
        id: MachineId,
        data: u32,
        order: u32,
    ) -> Checked<[u32; 3]> {
        let ([zero, succ], nat, monus) = self.natural_terms(id, data, order)?;
        let arena = &mut self.signature.arena;
        let one = arena.apply_arguments(succ, &[zero]);
        let absurd = arena.insert(Term::Id {
            ty: nat,
            left: one,
            right: zero,
        });
        let within =
            |arena: &mut mathematical_kernel::TermArena, left: TermHandle, right: TermHandle| {
                let difference = arena.apply_arguments(monus, &[left, right]);
                arena.insert(Term::Id {
                    ty: nat,
                    left: difference,
                    right: zero,
                })
            };
        // `not_succ_le_self` and `not_succ_le_zero` under one formal.
        let x = arena.insert(Term::Variable(0));
        let succ_x = arena.apply_arguments(succ, &[x]);
        let at_self = within(arena, succ_x, x);
        let at_zero = within(arena, succ_x, zero);
        // `le_of_succ_le_succ` under `e`, `p`.
        let (e, p) = (
            arena.insert(Term::Variable(1)),
            arena.insert(Term::Variable(0)),
        );
        let succ_e = arena.apply_arguments(succ, &[e]);
        let succ_p = arena.apply_arguments(succ, &[p]);
        let below = within(arena, succ_e, succ_p);
        let stepped = within(arena, e, p);
        let guard = self.natural_lemma(
            id,
            nat,
            NaturalLemma {
                name: "not_succ_le_self",
                formals: 1,
                premises: &[at_self],
                goal: absurd,
                refused: "recursive call at a computed value whose natural order has no lemma `not_succ_le_self(p)`: `saturating_sub(Succ p, p) = Zero` gives `Succ Zero = Zero`",
            },
        )?;
        let exhausted = self.natural_lemma(
            id,
            nat,
            NaturalLemma {
                name: "not_succ_le_zero",
                formals: 1,
                premises: &[at_zero],
                goal: absurd,
                refused: "recursive call at a computed value whose natural order has no lemma `not_succ_le_zero(e)`: `saturating_sub(Succ e, Zero) = Zero` gives `Succ Zero = Zero`",
            },
        )?;
        let step = self.natural_lemma(
            id,
            nat,
            NaturalLemma {
                name: "le_of_succ_le_succ",
                formals: 2,
                premises: &[below],
                goal: stepped,
                refused: "recursive call at a computed value whose natural order has no lemma `le_of_succ_le_succ(e, p)`: `saturating_sub(Succ e, Succ p) = Zero` gives `saturating_sub(e, p) = Zero`",
            },
        )?;
        Ok([guard, exhausted, step])
    }

    /// The zero and successor of the natural data at `data` as constants,
    /// the data's type, and its truncated subtraction at `order`.
    pub(super) fn natural_terms(
        &mut self,
        id: MachineId,
        data: u32,
        order: u32,
    ) -> Checked<([TermHandle; 2], TermHandle, TermHandle)> {
        let Some(SignatureEntryKind::Data { shape, .. }) = self
            .signature
            .entries
            .get(data as usize)
            .map(|entry| &entry.kind)
        else {
            return Err(foreign_signature(
                id,
                "natural order over a value without cases",
            ));
        };
        let (Some(zero), Some(successor)) = (
            (0..shape.cases()).find(|&case| shape.arity(case) == 0),
            (0..shape.cases()).find(|&case| shape.arity(case) == 1),
        ) else {
            return Err(foreign_signature(
                id,
                "natural order over data without zero and successor",
            ));
        };
        let zero = self.constant(data + 1 + zero as u32);
        let successor = self.constant(data + 1 + successor as u32);
        Ok(([zero, successor], self.constant(data), self.constant(order)))
    }

    /// The statement entry of a law of the natural order the compiler cites
    /// in the laws it states for a machine on fuel: a law of a machine named
    /// `lemma.name` read so far whose statement is exactly `lemma`'s, over
    /// formals of the natural data `nat`. Core states each; data without
    /// one is refused, naming the lemma.
    pub(super) fn natural_lemma(
        &mut self,
        id: MachineId,
        nat: TermHandle,
        lemma: NaturalLemma<'_>,
    ) -> Checked<u32> {
        let candidates: Vec<MachineId> = self
            .program
            .symbols
            .iter()
            .filter(|(_, symbol)| {
                let name = self.name(**symbol);
                name.strip_suffix(lemma.name)
                    .is_some_and(|prefix| prefix.is_empty() || prefix.ends_with("::"))
            })
            .map(|(machine, _)| machine)
            .collect();
        for machine in candidates {
            let Ok(laws) = self.laws(machine) else {
                continue;
            };
            for law in laws {
                let law = &self.signature.laws[law as usize];
                let arena = &self.signature.arena;
                // Premises in either order.
                let premises = law.premises.len() == lemma.premises.len()
                    && lemma.premises.iter().all(|&expected| {
                        law.premises
                            .iter()
                            .any(|&premise| arena.structurally_equal(premise, expected))
                    });
                if law.formals.len() == lemma.formals
                    && law
                        .formals
                        .iter()
                        .all(|&formal| arena.structurally_equal(formal, nat))
                    && premises
                    && arena.structurally_equal(law.goal, lemma.goal)
                {
                    return Ok(law.statement);
                }
            }
        }
        Err(reject_signature(id, lemma.refused))
    }

    /// The body of a machine on fuel with a unit of fuel left, guarded: by
    /// cases on `ranked ∸ rest`, the definition at the rest of the fuel when
    /// that is zero, and `body` otherwise. The cases are a definition of
    /// their own over the guard value and every variable of the fuel's case,
    /// `scope`, so that a proof's normal form computes it once the guard
    /// value is a case and leaves it folded otherwise.
    pub(super) fn guarded(
        &mut self,
        id: MachineId,
        shape: &PlainData,
        guard: Guard,
        scope: &[TermHandle],
        body: TermHandle,
    ) -> Checked<TermHandle> {
        let outer = scope.len() as u32;
        let monus = self.constant(guard.order);
        let nat = self.constant(guard.data);
        let own: Vec<_> = (0..guard.all)
            .map(|position| self.variable(guard.all - 1 - position))
            .collect();
        let variables: Vec<_> = (0..outer).map(|at| self.variable(outer - 1 - at)).collect();
        let arena = &mut self.signature.arena;
        let mut landing = guard.result;
        for &variable in scope.iter().rev() {
            landing = arena.insert(Term::Pi {
                domain: variable,
                codomain: landing,
            });
        }
        let motive = arena.insert(Term::Lambda {
            domain: nat,
            body: landing,
        });
        // Each branch binds the case's fields, then every variable of the
        // scope again in the same order, so the scope's terms are terms of
        // the branch as they stand.
        let branches: Vec<_> = (0..shape.cases())
            .map(|case| {
                let mut branch = if shape.arity(case) == 0 {
                    arena.apply_arguments(guard.step, &own)
                } else {
                    body
                };
                for &variable in scope.iter().rev() {
                    branch = arena.insert(Term::Lambda {
                        domain: variable,
                        body: branch,
                    });
                }
                shape.branch(arena, guard.data, motive, case, branch)
            })
            .collect();
        let tree = arena.insert(Term::Variable(outer));
        let induction = shape.induct(arena, guard.data, motive, &branches, tree);
        let mut term = arena.apply_arguments(induction, &variables);
        let mut function = guard.result;
        for &variable in scope.iter().rev() {
            term = arena.insert(Term::Lambda {
                domain: variable,
                body: term,
            });
            function = arena.insert(Term::Pi {
                domain: variable,
                codomain: function,
            });
        }
        term = arena.insert(Term::Lambda {
            domain: nat,
            body: term,
        });
        function = arena.insert(Term::Pi {
            domain: nat,
            codomain: function,
        });
        let subject = arena.apply_arguments(monus, &[guard.ranked, guard.rest]);
        index(id, self.signature.declarations.len() + 1)?;
        let symbol = self.program.machine_symbol(id)?;
        let name = format!("{} guarded", self.name(symbol));
        let entry = self.push(
            Declaration::definition(0, function, term),
            SignatureEntryKind::Function {
                machine: symbol,
                cases: Some(FunctionCases {
                    data: guard.data,
                    subject: 0,
                    arity: outer + 1,
                    motive,
                    branches,
                }),
            },
            name,
        );
        let head = self.constant(entry);
        let mut operands = Vec::with_capacity(variables.len() + 1);
        operands.push(subject);
        operands.extend(variables);
        Ok(self.signature.arena.apply_arguments(head, &operands))
    }

    /// The entry of the truncated subtraction that orders the data at
    /// `data`, the natural order a recursive call at a computed value of it
    /// descends under.
    ///
    /// The order is recognized by what it computes, not by its name: data
    /// with one case without fields and one case with one field, and a
    /// machine read so far whose definition is exactly core's
    /// `saturating_sub(a, b)`, by cases on `b`: `a` at zero and the
    /// predecessor of the recursion at a successor, where the predecessor is
    /// itself exactly core's `pred`. So core's `Nat` and a program's copy of
    /// it are ordered, and a lookalike that computes anything else orders
    /// nothing. Data without such a machine has no order the descent could
    /// be checked under, and its machine is refused.
    pub(super) fn natural_order(&mut self, id: MachineId, data: u32) -> Checked<u32> {
        let refused = || {
            reject_signature(
                id,
                "recursive call at a computed value whose data has no natural order: no machine read so far is the truncated subtraction `saturating_sub` that spells it",
            )
        };
        let SignatureEntryKind::Data { shape, .. } = &self.signature.entries[data as usize].kind
        else {
            return Err(refused());
        };
        let shape = shape.clone();
        let zero = (0..shape.cases()).find(|&case| shape.arity(case) == 0);
        let successor = (0..shape.cases()).find(|&case| shape.arity(case) == 1);
        let (2, Some(zero), Some(successor), false) = (
            shape.cases(),
            zero,
            successor,
            shape.has_payload() || shape.is_mutual(),
        ) else {
            return Err(refused());
        };
        let entry_count = self.signature.entries.len() as u32;
        let defines = |converter: &Self, entry: u32, expected: TermHandle| {
            matches!(
                converter.signature.entries[entry as usize].kind,
                SignatureEntryKind::Function { .. }
            ) && converter.signature.declarations[entry as usize]
                .body
                .is_some_and(|body| converter.signature.arena.structurally_equal(body, expected))
        };
        let pred = self.canonical_pred(&shape, data, zero, successor);
        for candidate in 0..entry_count {
            if !defines(self, candidate, pred) {
                continue;
            }
            let monus = self.canonical_monus(&shape, data, zero, successor, candidate);
            if let Some(order) = (0..entry_count).find(|&entry| defines(self, entry, monus)) {
                return Ok(order);
            }
        }
        Err(refused())
    }

    /// Core's `pred` over the data at `data`, as `read_function` defines it:
    /// `λ a. a`'s cases, zero at zero and the field at a successor.
    pub(super) fn canonical_pred(
        &mut self,
        shape: &PlainData,
        data: u32,
        zero: usize,
        successor: usize,
    ) -> TermHandle {
        let ty = self.constant(data);
        let motive = self.signature.arena.insert(Term::Lambda {
            domain: ty,
            body: ty,
        });
        let mut branches = vec![ty; shape.cases()];
        let at_zero = self.constant(data + 1 + zero as u32);
        branches[zero] = shape.branch(&mut self.signature.arena, data, motive, zero, at_zero);
        let field = shape.field(&mut self.signature.arena, successor, 0, 0);
        branches[successor] =
            shape.branch(&mut self.signature.arena, data, motive, successor, field);
        let tree = self.variable(0);
        let body = shape.induct(&mut self.signature.arena, data, motive, &branches, tree);
        self.signature
            .arena
            .insert(Term::Lambda { domain: ty, body })
    }

    /// Core's `saturating_sub(a, b)` over the data at `data`, as
    /// `read_function` defines it with `pred` at entry `pred`: by cases on
    /// `b`, a function of `a` that is `a` at zero and `pred` of the
    /// recursion at a successor.
    pub(super) fn canonical_monus(
        &mut self,
        shape: &PlainData,
        data: u32,
        zero: usize,
        successor: usize,
        pred: u32,
    ) -> TermHandle {
        let ty = self.constant(data);
        let landing = self.signature.arena.insert(Term::Pi {
            domain: ty,
            codomain: ty,
        });
        let motive = self.signature.arena.insert(Term::Lambda {
            domain: ty,
            body: landing,
        });
        let mut branches = vec![ty; shape.cases()];
        let left = self.variable(0);
        let at_zero = self.signature.arena.insert(Term::Lambda {
            domain: ty,
            body: left,
        });
        branches[zero] = shape.branch(&mut self.signature.arena, data, motive, zero, at_zero);
        let recursion = shape
            .hypothesis(&mut self.signature.arena, successor, 0, 1)
            .expect("the successor's one field holds the data: data with a payload is no number");
        let left = self.variable(0);
        let recursion = self.signature.arena.apply_arguments(recursion, &[left]);
        let pred = self.constant(pred);
        let at_successor = self.signature.arena.apply_arguments(pred, &[recursion]);
        let at_successor = self.signature.arena.insert(Term::Lambda {
            domain: ty,
            body: at_successor,
        });
        branches[successor] = shape.branch(
            &mut self.signature.arena,
            data,
            motive,
            successor,
            at_successor,
        );
        let tree = self.variable(0);
        let induction = shape.induct(&mut self.signature.arena, data, motive, &branches, tree);
        let left = self.variable(1);
        let mut body = self.signature.arena.apply_arguments(induction, &[left]);
        for _ in 0..2 {
            body = self
                .signature
                .arena
                .insert(Term::Lambda { domain: ty, body });
        }
        body
    }

    /// A closed value of the type at `entry`: the first case of data that
    /// has no field, for a record one such value per field, and `false`.
    pub(super) fn inhabitant(&mut self, id: MachineId, entry: u32) -> Checked<TermHandle> {
        match &self.signature.entries[entry as usize].kind {
            SignatureEntryKind::Boolean => Ok(self.signature.arena.insert(Term::TwoZero)),
            SignatureEntryKind::Data { shape, .. } => {
                let case = (0..shape.cases())
                    .find(|&case| shape.arity(case) == 0)
                    .ok_or_else(|| {
                        reject_signature(
                            id,
                            "mathematical machine recursing on fuel whose result has no case without fields",
                        )
                    })?;
                let constructor = shape.constructor_entry(entry, case);
                Ok(self.constant(constructor))
            }
            SignatureEntryKind::Record {
                strict_conditions, ..
            } if *strict_conditions != 0 => Err(reject_signature(
                id,
                "fuel recursion needs a checked initial value of its constrained result",
            )),
            SignatureEntryKind::Record { fields, .. } => {
                if fields.is_empty() {
                    return Err(foreign_signature(id, "mathematical record with no field"));
                }
                if let [field] = fields.as_slice() {
                    let Term::Constant { declaration, .. } = self.signature.arena.get(*field)
                    else {
                        return Err(reject_signature(
                            id,
                            "fuel recursion needs a checked initial value of its dependent result",
                        ));
                    };
                    return self.inhabitant(id, declaration);
                }
                let fields = fields.clone();
                let mut values = Vec::with_capacity(fields.len());
                for field in fields {
                    let Term::Constant { declaration, .. } = self.signature.arena.get(field) else {
                        return Err(reject_signature(
                            id,
                            "fuel recursion needs a checked initial value of its dependent result",
                        ));
                    };
                    values.push(self.inhabitant(id, declaration)?);
                }
                let (&last, before) = values
                    .split_last()
                    .ok_or_else(|| foreign_signature(id, "mathematical record with no field"))?;
                Ok(before.iter().rev().fold(last, |second, &first| {
                    self.signature.arena.insert(Term::Pair { first, second })
                }))
            }
            _ => Err(reject_signature(
                id,
                "mathematical machine recursing on fuel with a result that is no data",
            )),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::laws::test_support::*;
    use super::*;
    use crate::body::{Ranking, Signature};
    use terminal_check_tables::RefusalReason;

    fn slot_expr(slot: usize) -> Expression {
        Expression {
            call_context: None,
            kind: ExpressionKind::Slot(slot),
            result: None,
            source: crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
        }
    }

    #[test]
    fn natural_order_positive_foreign_identities_and_violations() {
        let (typed, syms) = build_typed_trees();
        let mut program = new_program(&typed);
        let nat = add_nat_record(&mut program, &syms);
        let mut bodies = IdTable::default();

        // Unranked machine.
        let mut unranked_sig = Signature::unread();
        unranked_sig.parameters = vec![ValueType::record(nat)];
        let m_unranked = add_machine(
            &mut program,
            &mut bodies,
            syms.m1,
            unranked_sig,
            empty_body(vec![ValueType::record(nat)]),
            "unranked",
            None,
        );
        // Machine with out-of-range ranking slot.
        let mut bad_rank_sig = Signature::unread();
        bad_rank_sig.parameters = vec![ValueType::record(nat)];
        bad_rank_sig.ranking = Some(Ranking::without_range(vec![slot_expr(5)]));
        let m_bad_rank = add_machine(
            &mut program,
            &mut bodies,
            syms.m2,
            bad_rank_sig,
            empty_body(vec![ValueType::record(nat)]),
            "bad_rank",
            None,
        );
        // Machine with two ranking measures.
        let mut multi_rank_sig = Signature::unread();
        multi_rank_sig.parameters = vec![ValueType::record(nat)];
        multi_rank_sig.ranking = Some(Ranking::without_range(vec![slot_expr(0), slot_expr(0)]));
        let m_multi = add_machine(
            &mut program,
            &mut bodies,
            syms.m3,
            multi_rank_sig,
            empty_body(vec![ValueType::record(nat)]),
            "multi_rank",
            None,
        );

        let mut converter = new_converter(&program, &bodies, &[]);
        let nat_entry = converter.data(m_unranked, nat).expect("declare Nat");
        let bool_entry = converter.boolean(m_unranked).expect("declare bool");
        let nat_ty = converter.constant(nat_entry);

        // Positive: natural_terms on valid Peano Nat succeeds.
        assert!(
            converter
                .natural_terms(m_unranked, nat_entry, nat_entry)
                .is_ok()
        );

        // Positive: inhabitant on Boolean and nullary Data succeeds.
        assert!(converter.inhabitant(m_unranked, bool_entry).is_ok());
        assert!(converter.inhabitant(m_unranked, nat_entry).is_ok());

        // ForeignIdentity: ranking measure slot outside formals.
        let err = converter
            .within(m_bad_rank, &[(nat_ty, nat_entry)])
            .err()
            .expect("ranking measure slot outside formals");
        assert_eq!(err.reason, RefusalReason::ForeignIdentity);

        // ForeignIdentity: natural_terms on non-Data entry (Boolean).
        let err = converter
            .natural_terms(m_unranked, bool_entry, nat_entry)
            .unwrap_err();
        assert_eq!(err.reason, RefusalReason::ForeignIdentity);

        // ForeignIdentity: natural_terms & within_law on Data without zero and successor.
        let no_zero_shape = PlainData::new(vec![vec![PlainField::Recursive]]).expect("1-case data");
        let no_zero_entry = converter.push(
            Declaration::assumption(0, nat_ty),
            SignatureEntryKind::Data {
                declaration: syms.nat,
                shape: no_zero_shape,
                type_identity: "NoZero".to_owned(),
            },
            "NoZero".to_owned(),
        );
        let err = converter
            .natural_terms(m_unranked, no_zero_entry, nat_entry)
            .unwrap_err();
        assert_eq!(err.reason, RefusalReason::ForeignIdentity);

        let bad_within = Within {
            data: no_zero_entry,
            order: nat_entry,
            measure: 0,
            zero: LawCase::default(),
            successor: LawCase::default(),
            sub_self: 0,
        };
        let dummy_law = Law {
            machine: syms.m1,
            clause: 0,
            statement: 0,
            formals: Vec::new(),
            premises: Vec::new(),
            goal: nat_ty,
            declared: None,
            proof: LawProof::Direct(LawCase::default()),
            formal_names: Vec::new(),
            machine_name: "unranked".to_owned(),
            text: String::new(),
            source: None,
        };
        let err = converter
            .within_law(m_unranked, &bad_within, &[nat_ty], dummy_law)
            .unwrap_err();
        assert_eq!(err.reason, RefusalReason::ForeignIdentity);

        // ForeignIdentity: mathematical Record entry with zero fields in inhabitant.
        let empty_rec = converter.push(
            Declaration::assumption(0, nat_ty),
            SignatureEntryKind::Record {
                declaration: syms.pair,
                fields: Vec::new(),
                strict_conditions: 0,
                type_identity: "EmptyRec".to_owned(),
            },
            "EmptyRec".to_owned(),
        );
        let err = converter.inhabitant(m_unranked, empty_rec).unwrap_err();
        assert_eq!(err.reason, RefusalReason::ForeignIdentity);

        // Honest Unsupported: unranked or multi-measure `within`, missing natural order,
        // missing natural lemma, non-nullary Data inhabitant, constrained Record inhabitant,
        // dependent Record field inhabitant, and non-data TypeParameter inhabitant.
        let err = converter
            .within(m_unranked, &[(nat_ty, nat_entry)])
            .err()
            .expect("unranked within");
        assert_eq!(err.reason, RefusalReason::Violation);

        let err = converter
            .within(m_multi, &[(nat_ty, nat_entry)])
            .err()
            .expect("multi-measure within");
        assert_eq!(err.reason, RefusalReason::Violation);

        let err = converter.natural_order(m_unranked, nat_entry).unwrap_err();
        assert_eq!(err.reason, RefusalReason::Violation);

        let err = converter
            .natural_lemma(
                m_unranked,
                nat_ty,
                NaturalLemma {
                    name: "sub_self",
                    formals: 1,
                    premises: &[],
                    goal: nat_ty,
                    refused: "missing sub_self",
                },
            )
            .unwrap_err();
        assert_eq!(err.reason, RefusalReason::Violation);

        let err = converter.inhabitant(m_unranked, no_zero_entry).unwrap_err();
        assert_eq!(err.reason, RefusalReason::Violation);

        let constrained_rec = converter.push(
            Declaration::assumption(0, nat_ty),
            SignatureEntryKind::Record {
                declaration: syms.pair,
                fields: vec![nat_ty],
                strict_conditions: 1,
                type_identity: "ConstrainedRec".to_owned(),
            },
            "ConstrainedRec".to_owned(),
        );
        let err = converter
            .inhabitant(m_unranked, constrained_rec)
            .unwrap_err();
        assert_eq!(err.reason, RefusalReason::Violation);

        let dep_field = converter.variable(0);
        let dep_rec = converter.push(
            Declaration::assumption(0, nat_ty),
            SignatureEntryKind::Record {
                declaration: syms.pair,
                fields: vec![dep_field],
                strict_conditions: 0,
                type_identity: "DepRec".to_owned(),
            },
            "DepRec".to_owned(),
        );
        let err = converter.inhabitant(m_unranked, dep_rec).unwrap_err();
        assert_eq!(err.reason, RefusalReason::Violation);

        let type_param_entry = converter.push(
            Declaration::assumption(0, nat_ty),
            SignatureEntryKind::TypeParameter {
                declaration: syms.mparam,
            },
            "T".to_owned(),
        );
        let err = converter
            .inhabitant(m_unranked, type_param_entry)
            .unwrap_err();
        assert_eq!(err.reason, RefusalReason::Violation);
    }
}
