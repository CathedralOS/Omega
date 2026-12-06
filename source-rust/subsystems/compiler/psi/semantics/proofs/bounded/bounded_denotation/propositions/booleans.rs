use super::*;

// ============================================================================
// Booleans: scalar denotation, case-analysis transport, and Two discriminant
// ============================================================================

#[derive(Clone, Copy)]
pub(super) enum BooleanEval {
    Literal(bool),
    Blocked(TermHandle),
    Unsupported,
}
pub(super) enum BooleanHead {
    Lambda(TermHandle),
    Neutral,
    Blocked(TermHandle),
    Unsupported,
}
#[derive(Clone, Copy)]
pub(super) enum AtomRewrite {
    Binder,
    Literal(TermHandle),
}

impl Denotation {
    pub(super) fn scalar_term(
        &mut self,
        term: &ScalarTerm,
    ) -> Result<TermHandle, BoundedDenotationError> {
        enum Pending<'a> {
            Not,
            EqL(&'a ScalarTerm),
            EqR(TermHandle),
        }
        let (mut pending, mut cur) = (Vec::new(), term);
        'enter: loop {
            let mut val = match cur {
                ScalarTerm::Boolean(false) => self.two_zero,
                ScalarTerm::Boolean(true) => self.two_one,
                ScalarTerm::BooleanNot { operand } => {
                    pending.push(Pending::Not);
                    cur = operand;
                    continue 'enter;
                }
                ScalarTerm::BooleanEqual { left, right } => {
                    pending.push(Pending::EqL(right));
                    cur = left;
                    continue 'enter;
                }
                _ => {
                    if let Some(rel) = self.integer_relation_term(cur)? {
                        rel
                    } else if matches!(
                        cur.scalar_type(),
                        ScalarType::Boolean | ScalarType::IeeeFloat(_)
                    ) && let Some(read) = self.data_payload_read(cur)?
                    {
                        read
                    } else {
                        let key = match cur.integer_value() {
                            Some((ity, v)) => {
                                ScalarTerm::integer(ity, v).unwrap_or_else(|_| cur.clone())
                            }
                            None => cur.clone(),
                        };
                        let ty = key.scalar_type();
                        let p =
                            self.interned_keyed(|s| &mut s.tables.terms, key, |s| s.carrier(ty))?;
                        self.constant(p)
                    }
                }
            };
            loop {
                match pending.pop() {
                    Some(Pending::Not) => {
                        let m = self.lam(self.two, self.two);
                        val = self.case_two(m, self.two_one, self.two_zero, val);
                    }
                    Some(Pending::EqL(r)) => {
                        pending.push(Pending::EqR(val));
                        cur = r;
                        continue 'enter;
                    }
                    Some(Pending::EqR(l)) => {
                        if !self.boolean_equality.is_valid() {
                            let (rv, lv, m) =
                                (self.var(0), self.var(1), self.lam(self.two, self.two));
                            let opp = self.case_two(m, self.two_one, self.two_zero, rv);
                            let res = self.case_two(m, opp, rv, lv);
                            let inner = self.lam(self.two, res);
                            self.boolean_equality = self.lam(self.two, inner);
                        }
                        val = self.arena.apply_binary(self.boolean_equality, l, val);
                    }
                    None => return Ok(val),
                }
            }
        }
    }

    pub(super) fn boolean_goal_transport(
        &mut self,
        prem: TermHandle,
        goal: TermHandle,
        ev: TermHandle,
        require_two_goal: bool,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        if require_two_goal
            && !self
                .identity_parts(goal)
                .is_some_and(|(c, ..)| self.arena.structurally_equal(c, self.two))
        {
            return Ok(None);
        }
        let Some((c, pl, pr)) = self.identity_parts(prem) else {
            return Ok(None);
        };
        if !self.arena.structurally_equal(c, self.two) {
            return Ok(None);
        }
        let mut rem = MAX_ELABORATION_NODES;
        Ok(self
            .boolean_goal_case(pl, pr, goal, &mut rem)?
            .map(|f| self.app(f, ev)))
    }

    pub(super) fn boolean_goal_case(
        &mut self,
        pl: TermHandle,
        pr: TermHandle,
        goal: TermHandle,
        rem: &mut u64,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let evals = [pl, pr].map(|t| self.boolean_eval(t, rem));
        if evals.iter().any(|e| matches!(e, BooleanEval::Unsupported)) {
            return Ok(None);
        }
        let atom = evals
            .iter()
            .find_map(|e| match e {
                BooleanEval::Blocked(a) => Some(*a),
                _ => None,
            })
            .or_else(|| self.first_boolean_atom(goal, rem));
        if let Some(atom) = atom {
            let (Some(apl), Some(apr), Some(ag)) = (
                self.rewrite_atom(pl, atom, 0, AtomRewrite::Binder, rem),
                self.rewrite_atom(pr, atom, 0, AtomRewrite::Binder, rem),
                self.rewrite_atom(goal, atom, 1, AtomRewrite::Binder, rem),
            ) else {
                return Ok(None);
            };
            let pty = self.id(self.two, apl, apr);
            let body = self.pi(pty, ag);
            let motive = self.lam(self.two, body);
            let Some(zb) = self.instantiated_goal_case(pl, pr, goal, atom, self.two_zero, rem)?
            else {
                return Ok(None);
            };
            let Some(ob) = self.instantiated_goal_case(pl, pr, goal, atom, self.two_one, rem)?
            else {
                return Ok(None);
            };
            return Ok(Some(self.case_two(motive, zb, ob, atom)));
        }
        let (BooleanEval::Literal(lv), BooleanEval::Literal(rv)) = (evals[0], evals[1]) else {
            return Ok(None);
        };
        let dom = self.id(self.two, pl, pr);
        let body = if let Some(inh) = self.boolean_leaf_inhabitant(goal, rem)? {
            inh
        } else {
            if lv == rv {
                return Ok(None);
            }
            let proof = self.var(0);
            self.two_identity_discriminant(pl, pr, goal, lv, proof)
        };
        Ok(Some(self.lam(dom, body)))
    }

    pub(super) fn is_two_falsehood(&self, term: TermHandle) -> bool {
        self.identity_parts(term).is_some_and(|(c, l, r)| {
            self.arena.structurally_equal(c, self.two)
                && ((self.arena.structurally_equal(l, self.two_zero)
                    && self.arena.structurally_equal(r, self.two_one))
                    || (self.arena.structurally_equal(l, self.two_one)
                        && self.arena.structurally_equal(r, self.two_zero)))
        })
    }

    pub(super) fn boolean_negation_goal_transport(
        &mut self,
        domain: TermHandle,
        codomain: TermHandle,
        goal: TermHandle,
        ev: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let Some((c, pl, pr)) = self.identity_parts(domain) else {
            return Ok(None);
        };
        if !self.arena.structurally_equal(c, self.two) {
            return Ok(None);
        }
        let mut rem = MAX_ELABORATION_NODES;
        Ok(self
            .boolean_negation_goal_case(pl, pr, codomain, goal, &mut rem)?
            .map(|f| self.app(f, ev)))
    }

    fn boolean_negation_goal_case(
        &mut self,
        pl: TermHandle,
        pr: TermHandle,
        codomain: TermHandle,
        goal: TermHandle,
        rem: &mut u64,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let evals = [pl, pr].map(|t| self.boolean_eval(t, rem));
        if evals.iter().any(|e| matches!(e, BooleanEval::Unsupported)) {
            return Ok(None);
        }
        let atom = evals
            .iter()
            .find_map(|e| match e {
                BooleanEval::Blocked(a) => Some(*a),
                _ => None,
            })
            .or_else(|| self.first_boolean_atom(goal, rem));
        if let Some(atom) = atom {
            let (Some(apl), Some(apr), Some(ag)) = (
                self.rewrite_atom(pl, atom, 0, AtomRewrite::Binder, rem),
                self.rewrite_atom(pr, atom, 0, AtomRewrite::Binder, rem),
                self.rewrite_atom(goal, atom, 1, AtomRewrite::Binder, rem),
            ) else {
                return Ok(None);
            };
            let id_ty = self.id(self.two, apl, apr);
            let pty = self.pi(id_ty, codomain);
            let body = self.pi(pty, ag);
            let motive = self.lam(self.two, body);
            let Some(zb) = self.instantiated_negation_goal_case(
                pl,
                pr,
                codomain,
                goal,
                atom,
                self.two_zero,
                rem,
            )?
            else {
                return Ok(None);
            };
            let Some(ob) = self.instantiated_negation_goal_case(
                pl,
                pr,
                codomain,
                goal,
                atom,
                self.two_one,
                rem,
            )?
            else {
                return Ok(None);
            };
            return Ok(Some(self.case_two(motive, zb, ob, atom)));
        }
        let (BooleanEval::Literal(lv), BooleanEval::Literal(rv)) = (evals[0], evals[1]) else {
            return Ok(None);
        };
        let id_ty = self.id(self.two, pl, pr);
        let dom = self.pi(id_ty, codomain);
        let body = if let Some(inh) = self.boolean_leaf_inhabitant(goal, rem)? {
            shift(&mut self.arena, inh, 0, 1)
        } else {
            if lv != rv {
                return Ok(None);
            }
            let witness = self.refl(self.two, pl);
            let neg = self.var(0);
            let absurd = self.app(neg, witness);
            let shifted_goal = shift(&mut self.arena, goal, 0, 1);
            if matches!(self.arena.get(codomain), Term::Empty) {
                self.empty_elim(shifted_goal, absurd)
            } else if let Some((_, cl, cr)) = self.identity_parts(codomain) {
                let left_is_one = self.arena.structurally_equal(cl, self.two_one);
                self.two_identity_discriminant(cl, cr, shifted_goal, left_is_one, absurd)
            } else {
                return Ok(None);
            }
        };
        Ok(Some(self.lam(dom, body)))
    }

    #[allow(clippy::too_many_arguments)]
    fn instantiated_negation_goal_case(
        &mut self,
        pl: TermHandle,
        pr: TermHandle,
        codomain: TermHandle,
        goal: TermHandle,
        atom: TermHandle,
        lit: TermHandle,
        rem: &mut u64,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let rw = AtomRewrite::Literal(lit);
        let (Some(pl), Some(pr), Some(goal)) = (
            self.rewrite_atom(pl, atom, 0, rw, rem),
            self.rewrite_atom(pr, atom, 0, rw, rem),
            self.rewrite_atom(goal, atom, 0, rw, rem),
        ) else {
            return Ok(None);
        };
        self.boolean_negation_goal_case(pl, pr, codomain, goal, rem)
    }

    pub(super) fn boolean_leaf_inhabitant(
        &mut self,
        goal: TermHandle,
        rem: &mut u64,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        if let Some((ty, l, r)) = self.identity_parts(goal)
            && self.arena.structurally_equal(ty, self.two)
        {
            let (BooleanEval::Literal(lv), BooleanEval::Literal(rv)) =
                (self.boolean_eval(l, rem), self.boolean_eval(r, rem))
            else {
                return Ok(None);
            };
            return Ok((lv == rv).then(|| self.refl(self.two, l)));
        }
        if let Term::Pi { domain, codomain } = self.arena.get(goal)
            && !self.occurs_free(codomain, 0)
            && let Some((ty, l, r)) = self.identity_parts(domain)
            && self.arena.structurally_equal(ty, self.two)
            && let (BooleanEval::Literal(lv), BooleanEval::Literal(rv)) =
                (self.boolean_eval(l, rem), self.boolean_eval(r, rem))
            && lv != rv
        {
            let proof = self.var(0);
            let body = self.two_identity_discriminant(l, r, codomain, lv, proof);
            return Ok(Some(self.lam(domain, body)));
        }
        self.closed_inhabitant(goal)
    }

    pub(super) fn instantiated_goal_case(
        &mut self,
        pl: TermHandle,
        pr: TermHandle,
        goal: TermHandle,
        atom: TermHandle,
        lit: TermHandle,
        rem: &mut u64,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let rw = AtomRewrite::Literal(lit);
        let (Some(pl), Some(pr), Some(goal)) = (
            self.rewrite_atom(pl, atom, 0, rw, rem),
            self.rewrite_atom(pr, atom, 0, rw, rem),
            self.rewrite_atom(goal, atom, 0, rw, rem),
        ) else {
            return Ok(None);
        };
        self.boolean_goal_case(pl, pr, goal, rem)
    }

    pub(super) fn first_boolean_atom(
        &mut self,
        term: TermHandle,
        rem: &mut u64,
    ) -> Option<TermHandle> {
        if let BooleanEval::Blocked(a) = self.boolean_eval(term, rem)
            && self.neutral_atom_is_two(a)
        {
            return Some(a);
        }
        let cs: &[TermHandle] = match self.arena.get(term) {
            Term::Apply { function, argument } => &[function, argument],
            Term::Id { ty, left, right } => &[left, right, ty],
            Term::Pi { domain, codomain }
            | Term::Sigma { domain, codomain }
            | Term::Lambda {
                domain,
                body: codomain,
            } => &[domain, codomain],
            Term::CaseTwo {
                motive,
                zero_branch,
                one_branch,
                scrutinee,
            } => &[scrutinee, zero_branch, one_branch, motive],
            _ => return None,
        };
        cs.iter().find_map(|&c| self.first_boolean_atom(c, rem))
    }

    pub(super) fn neutral_atom_is_two(&self, mut atom: TermHandle) -> bool {
        let mut apps = 0u32;
        let head = loop {
            match self.arena.get(atom) {
                Term::Apply { function, .. } => {
                    apps = match apps.checked_add(1) {
                        Some(n) => n,
                        None => return false,
                    };
                    atom = function;
                }
                Term::Constant { declaration, .. } => break declaration,
                _ => return false,
            }
        };
        let Some(d) = self
            .declarations
            .get(head as usize)
            .filter(|d| d.is_assumption())
        else {
            return false;
        };
        let mut ty = d.ty;
        for _ in 0..apps {
            let Term::Pi { codomain, .. } = self.arena.get(ty) else {
                return false;
            };
            ty = codomain;
        }
        self.arena.structurally_equal(ty, self.two)
    }

    pub(super) fn two_identity_discriminant(
        &mut self,
        pl: TermHandle,
        pr: TermHandle,
        at_right: TermHandle,
        pl_lit: bool,
        proof: TermHandle,
    ) -> TermHandle {
        let spl = shift(&mut self.arena, pl, 0, 1);
        let bound = self.var(0);
        let pdom = self.id(self.two, spl, bound);
        let (sl, sr) = (
            shift(&mut self.arena, pl, 0, 2),
            shift(&mut self.arena, at_right, 0, 2),
        );
        let self_id = self.id(self.two, sl, sl);
        let dm = self.lam(self.two, self.type_zero);
        let scrut = self.var(1);
        let (zb, ob) = if pl_lit { (sr, self_id) } else { (self_id, sr) };
        let disc = self.case_two(dm, zb, ob, scrut);
        let plam = self.lam(pdom, disc);
        let motive = self.lam(self.two, plam);
        let base = self.refl(self.two, pl);
        self.arena.insert(Term::IdElim {
            motive,
            base,
            endpoint: pr,
            proof,
        })
    }

    pub(super) fn boolean_eval(&mut self, mut term: TermHandle, rem: &mut u64) -> BooleanEval {
        loop {
            let Some(r) = rem.checked_sub(1) else {
                return BooleanEval::Unsupported;
            };
            *rem = r;
            match self.arena.get(term) {
                Term::TwoZero => return BooleanEval::Literal(false),
                Term::TwoOne => return BooleanEval::Literal(true),
                Term::Constant { declaration, .. } => {
                    return if self
                        .declarations
                        .get(declaration as usize)
                        .is_some_and(|d| {
                            d.is_assumption() && self.arena.structurally_equal(d.ty, self.two)
                        }) {
                        BooleanEval::Blocked(term)
                    } else {
                        BooleanEval::Unsupported
                    };
                }
                Term::CaseTwo {
                    zero_branch,
                    one_branch,
                    scrutinee,
                    ..
                } => match self.boolean_eval(scrutinee, rem) {
                    BooleanEval::Literal(false) => term = zero_branch,
                    BooleanEval::Literal(true) => term = one_branch,
                    other => return other,
                },
                Term::Apply { function, argument } => match self
                    .boolean_function_head(function, rem)
                {
                    BooleanHead::Lambda(body) => term = substitute(&mut self.arena, body, argument),
                    BooleanHead::Neutral => return BooleanEval::Blocked(term),
                    BooleanHead::Blocked(a) => return BooleanEval::Blocked(a),
                    BooleanHead::Unsupported => return BooleanEval::Unsupported,
                },
                _ => return BooleanEval::Unsupported,
            }
        }
    }

    pub(super) fn boolean_function_head(
        &mut self,
        mut term: TermHandle,
        rem: &mut u64,
    ) -> BooleanHead {
        loop {
            let Some(r) = rem.checked_sub(1) else {
                return BooleanHead::Unsupported;
            };
            *rem = r;
            match self.arena.get(term) {
                Term::Lambda { body, .. } => return BooleanHead::Lambda(body),
                Term::Constant { declaration, .. } => {
                    return if self
                        .declarations
                        .get(declaration as usize)
                        .is_some_and(Declaration::is_assumption)
                    {
                        BooleanHead::Neutral
                    } else {
                        BooleanHead::Unsupported
                    };
                }
                Term::Apply { function, argument } => match self
                    .boolean_function_head(function, rem)
                {
                    BooleanHead::Lambda(body) => term = substitute(&mut self.arena, body, argument),
                    other => return other,
                },
                Term::CaseTwo {
                    zero_branch,
                    one_branch,
                    scrutinee,
                    ..
                } => match self.boolean_eval(scrutinee, rem) {
                    BooleanEval::Literal(false) => term = zero_branch,
                    BooleanEval::Literal(true) => term = one_branch,
                    BooleanEval::Blocked(a) => return BooleanHead::Blocked(a),
                    BooleanEval::Unsupported => return BooleanHead::Unsupported,
                },
                _ => return BooleanHead::Unsupported,
            }
        }
    }

    pub(super) fn term_children(orig: &Term) -> Option<([TermHandle; 4], usize, bool)> {
        let z = TermHandle::invalid();
        Some(match *orig {
            Term::Apply {
                function: a,
                argument: b,
            } => ([a, b, z, z], 2, false),
            Term::Id {
                ty: a,
                left: b,
                right: c,
            } => ([a, b, c, z], 3, false),
            Term::Pi {
                domain: a,
                codomain: b,
            }
            | Term::Sigma {
                domain: a,
                codomain: b,
            }
            | Term::Lambda { domain: a, body: b } => ([a, b, z, z], 2, true),
            Term::CaseTwo {
                motive: a,
                zero_branch: b,
                one_branch: c,
                scrutinee: d,
            } => ([a, b, c, d], 4, false),
            _ => return None,
        })
    }

    pub(super) fn rebuild_term(
        &mut self,
        orig: &Term,
        orig_h: TermHandle,
        c: [TermHandle; 4],
    ) -> TermHandle {
        let built = match orig {
            Term::Apply { .. } => Term::Apply {
                function: c[0],
                argument: c[1],
            },
            Term::Id { .. } => Term::Id {
                ty: c[0],
                left: c[1],
                right: c[2],
            },
            Term::Pi { .. } => Term::Pi {
                domain: c[0],
                codomain: c[1],
            },
            Term::Sigma { .. } => Term::Sigma {
                domain: c[0],
                codomain: c[1],
            },
            Term::Lambda { .. } => Term::Lambda {
                domain: c[0],
                body: c[1],
            },
            Term::CaseTwo { .. } => Term::CaseTwo {
                motive: c[0],
                zero_branch: c[1],
                one_branch: c[2],
                scrutinee: c[3],
            },
            _ => unreachable!(),
        };
        if built == *orig {
            orig_h
        } else {
            self.arena.insert(built)
        }
    }

    pub(super) fn rewrite_atom(
        &mut self,
        term: TermHandle,
        atom: TermHandle,
        depth: u32,
        mode: AtomRewrite,
        rem: &mut u64,
    ) -> Option<TermHandle> {
        *rem = rem.checked_sub(1)?;
        if self.arena.structurally_equal(term, atom) {
            return Some(match mode {
                AtomRewrite::Binder => self.var(depth),
                AtomRewrite::Literal(l) => l,
            });
        }
        let orig = self.arena.get(term);
        match orig {
            Term::Variable(i) => {
                return Some(match mode {
                    AtomRewrite::Binder if i >= depth => self.var(i.checked_add(1)?),
                    _ => term,
                });
            }
            Term::Constant { .. } | Term::Sort(_) | Term::Two | Term::TwoZero | Term::TwoOne => {
                return Some(term);
            }
            _ => {}
        }
        let (mut cs, len, binds) = Self::term_children(&orig)?;
        for (idx, slot) in cs[..len].iter_mut().enumerate() {
            let d = if binds && idx == 1 {
                depth.checked_add(1)?
            } else {
                depth
            };
            *slot = self.rewrite_atom(*slot, atom, d, mode, rem)?;
        }
        Some(self.rebuild_term(&orig, term, cs))
    }
}
