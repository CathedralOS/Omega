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
                    } else if matches!(cur, ScalarTerm::StructuralRead { .. })
                        && let Some(indexed) = {
                            let carrier = self.carrier(cur.scalar_type())?;
                            self.indexed_structural_read(cur, carrier)?
                        }
                    {
                        indexed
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

    /// Constructively converts `(Id Two a b -> Falsehood)` into `Id Two a (!b)`
    /// by `case_two` on `a : Two`. This discharges the reverse direction of
    /// decidable predicate negation (such as IEEE float comparison complements)
    /// without any assumption or classical axiom.
    pub(super) fn boolean_negation_to_complement(
        &mut self,
        prem: TermHandle,
        goal: TermHandle,
        ev: TermHandle,
    ) -> Option<TermHandle> {
        let Term::Pi { domain, codomain } = self.arena.get(prem) else {
            return None;
        };
        if self.occurs_free(codomain, 0) {
            return None;
        }
        let (fc, fl, fr) = self.identity_parts(codomain)?;
        if !self.arena.structurally_equal(fc, self.two)
            || !self.arena.structurally_equal(fl, self.two_zero)
            || !self.arena.structurally_equal(fr, self.two_one)
        {
            return None;
        }
        let (dc, dl, dr) = self.identity_parts(domain)?;
        let (gc, gl, gr) = self.identity_parts(goal)?;
        if !self.arena.structurally_equal(dc, self.two)
            || !self.arena.structurally_equal(gc, self.two)
            || !self.arena.structurally_equal(dl, gl)
        {
            return None;
        }
        let negated_true = self.arena.structurally_equal(dr, self.two_one)
            && self.arena.structurally_equal(gr, self.two_zero);
        let negated_false = self.arena.structurally_equal(dr, self.two_zero)
            && self.arena.structurally_equal(gr, self.two_one);
        if !negated_true && !negated_false {
            return None;
        }
        let (b, not_b) = (dr, gr);
        let falsehood = codomain;
        let v0 = self.var(0);
        let v1 = self.var(1);
        let m_hyp = self.id(self.two, v0, b);
        let m_dom = self.pi(m_hyp, falsehood);
        let m_cod = self.id(self.two, v1, not_b);
        let m_body = self.pi(m_dom, m_cod);
        let motive = self.lam(self.two, m_body);
        let (zero_branch, one_branch) = if negated_true {
            let z_hyp = self.id(self.two, self.two_zero, self.two_one);
            let z_dom = self.pi(z_hyp, falsehood);
            let z_body = self.refl(self.two, self.two_zero);
            let o_hyp = self.id(self.two, self.two_one, self.two_one);
            let o_dom = self.pi(o_hyp, falsehood);
            let o_refl = self.refl(self.two, self.two_one);
            let o_absurd = self.app(v0, o_refl);
            let o_goal = self.id(self.two, self.two_one, self.two_zero);
            let o_body = self.two_identity_discriminant(
                self.two_zero,
                self.two_one,
                o_goal,
                false,
                o_absurd,
            );
            (self.lam(z_dom, z_body), self.lam(o_dom, o_body))
        } else {
            let z_hyp = self.id(self.two, self.two_zero, self.two_zero);
            let z_dom = self.pi(z_hyp, falsehood);
            let z_refl = self.refl(self.two, self.two_zero);
            let z_absurd = self.app(v0, z_refl);
            let z_goal = self.id(self.two, self.two_zero, self.two_one);
            let z_body = self.two_identity_discriminant(
                self.two_zero,
                self.two_one,
                z_goal,
                false,
                z_absurd,
            );
            let o_hyp = self.id(self.two, self.two_one, self.two_zero);
            let o_dom = self.pi(o_hyp, falsehood);
            let o_body = self.refl(self.two, self.two_one);
            (self.lam(z_dom, z_body), self.lam(o_dom, o_body))
        };
        let elim = self.case_two(motive, zero_branch, one_branch, dl);
        Some(self.app(elim, ev))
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
            .filter(|d| d.is_assumption() || self.is_integer_compare_bool(head))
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
                        .is_some_and(|d| {
                            d.is_assumption() || self.is_integer_compare_bool(declaration)
                        }) {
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
