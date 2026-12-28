// Boolean scalar denotation into `Two`, constructive `case_two` goal transport with convoy
// hypotheses, `Two` identity discrimination, and memoized atom rewriting inside `Denotation`.

use super::*;

#[derive(Clone, Copy)]
pub(super) enum BooleanEval {
    Literal(bool),       // reduced to `two_zero` (false) or `two_one` (true)
    Blocked(TermHandle), // stuck on a neutral boolean atom that can be case-split
    Unsupported,         // non-boolean or budget-exhausted term
}
pub(super) enum BooleanHead {
    Lambda(TermHandle),  // beta-reducible abstraction body
    Neutral,             // assumption or integer/IEEE comparison primitive
    Blocked(TermHandle), // case_two scrutinee blocked on a neutral boolean atom
    Unsupported,
}
#[derive(Clone, Copy)]
pub(super) enum AtomRewrite {
    Binder,              // replace matched atom with bound de Bruijn variable at current depth
    Literal(TermHandle), // replace matched atom with a closed `Two` literal
}

impl Denotation {
    pub(super) fn scalar_term(
        &mut self,
        term: &ScalarTerm,
    ) -> Result<TermHandle, BoundedDenotationError> {
        enum Pending<'a> {
            Not,
            EqualityLeft(&'a ScalarTerm),
            EqualityRight(TermHandle),
        }
        let (mut pending, mut current_scalar) = (Vec::new(), term);
        'enter: loop {
            let mut constructed_term = match current_scalar {
                ScalarTerm::Boolean(false) => self.two_zero,
                ScalarTerm::Boolean(true) => self.two_one,
                ScalarTerm::BooleanNot { operand } => {
                    pending.push(Pending::Not);
                    current_scalar = operand;
                    continue 'enter;
                }
                ScalarTerm::BooleanEqual { left, right } => {
                    pending.push(Pending::EqualityLeft(right));
                    current_scalar = left;
                    continue 'enter;
                }
                ScalarTerm::IeeeFloatLiteral(value) => self.ieee_float_literal_term(*value)?,
                ScalarTerm::DeclarationApplication { .. }
                | ScalarTerm::Application { .. }
                | ScalarTerm::StructuralRead { .. }
                | ScalarTerm::Value { .. }
                | ScalarTerm::BooleanField { .. }
                | ScalarTerm::IntegerField { .. }
                | ScalarTerm::IeeeFloatField { .. }
                | ScalarTerm::ViewExtent { .. }
                | ScalarTerm::IntegerEqual { .. }
                | ScalarTerm::IntegerLessThan { .. }
                | ScalarTerm::IntegerLessOrEqual { .. }
                | ScalarTerm::IntegerBitwiseAnd { .. }
                | ScalarTerm::IntegerBitwiseNot { .. }
                | ScalarTerm::IntegerWiden { .. }
                | ScalarTerm::IntegerExactCast { .. }
                | ScalarTerm::IntegerBitwiseOr { .. }
                | ScalarTerm::IntegerBitwiseXor { .. }
                | ScalarTerm::WrappingIntegerShiftLeft { .. }
                | ScalarTerm::WrappingIntegerShiftRight { .. }
                | ScalarTerm::ExactIntegerShiftLeft { .. }
                | ScalarTerm::ExactIntegerShiftRight { .. }
                | ScalarTerm::ExactIntegerAdd { .. }
                | ScalarTerm::ExactIntegerSubtract { .. }
                | ScalarTerm::ExactIntegerMultiply { .. }
                | ScalarTerm::ExactIntegerDivide { .. }
                | ScalarTerm::ExactIntegerRemainder { .. }
                | ScalarTerm::WrappingIntegerDivide { .. }
                | ScalarTerm::WrappingIntegerRemainder { .. }
                | ScalarTerm::SaturatingIntegerDivide { .. }
                | ScalarTerm::SaturatingIntegerRemainder { .. }
                | ScalarTerm::Integer { .. }
                | ScalarTerm::WrappingIntegerAdd { .. }
                | ScalarTerm::SaturatingIntegerAdd { .. }
                | ScalarTerm::WrappingIntegerSubtract { .. }
                | ScalarTerm::SaturatingIntegerSubtract { .. }
                | ScalarTerm::WrappingIntegerMultiply { .. }
                | ScalarTerm::SaturatingIntegerMultiply { .. }
                | ScalarTerm::ByteSequencePredicate { .. }
                | ScalarTerm::WideInteger { .. }
                | ScalarTerm::IeeeFloatBits { .. } => {
                    if let Some(relation) = self.integer_relation_term(current_scalar)? {
                        relation
                    } else if matches!(
                        current_scalar.scalar_type(),
                        ScalarType::Boolean | ScalarType::IeeeFloat(_)
                    ) && let Some(read) = self.data_payload_read(current_scalar)?
                    {
                        read
                    } else if matches!(current_scalar, ScalarTerm::StructuralRead { .. })
                        && let Some(indexed) = {
                            let carrier = self.carrier(current_scalar.scalar_type())?;
                            self.indexed_structural_read(current_scalar, carrier)?
                        }
                    {
                        indexed
                    } else {
                        let term_position = match current_scalar.integer_value() {
                            Some((integer_type, integer_value)) => {
                                let key = ScalarTerm::integer(integer_type, integer_value)
                                    .unwrap_or_else(|_| current_scalar.clone());
                                let scalar_type = key.scalar_type();
                                self.interned_keyed(
                                    |denotation| &mut denotation.tables.terms,
                                    key,
                                    |denotation| denotation.carrier(scalar_type),
                                )?
                            }
                            None => {
                                if let Some(&existing) = self.tables.terms.get(current_scalar) {
                                    existing
                                } else {
                                    let key = current_scalar.clone();
                                    let scalar_type = key.scalar_type();
                                    self.interned_keyed(
                                        |denotation| &mut denotation.tables.terms,
                                        key,
                                        |denotation| denotation.carrier(scalar_type),
                                    )?
                                }
                            }
                        };
                        self.constant(term_position)
                    }
                }
            };
            loop {
                let Some(pending_frame) = pending.pop() else {
                    return Ok(constructed_term);
                };
                match pending_frame {
                    Pending::Not => {
                        let boolean_motive = self.lam(self.two, self.two);
                        constructed_term = self.case_two(
                            boolean_motive,
                            self.two_one,
                            self.two_zero,
                            constructed_term,
                        );
                    }
                    Pending::EqualityLeft(right_operand) => {
                        pending.push(Pending::EqualityRight(constructed_term));
                        current_scalar = right_operand;
                        continue 'enter;
                    }
                    Pending::EqualityRight(left_term) => {
                        if !self.boolean_equality.is_valid() {
                            let (right_variable, left_variable, boolean_motive) =
                                (self.var(0), self.var(1), self.lam(self.two, self.two));
                            let negated_right = self.case_two(
                                boolean_motive,
                                self.two_one,
                                self.two_zero,
                                right_variable,
                            );
                            let equality_result = self.case_two(
                                boolean_motive,
                                negated_right,
                                right_variable,
                                left_variable,
                            );
                            let inner_lambda = self.lam(self.two, equality_result);
                            let equality_body = self.lam(self.two, inner_lambda);
                            let inner_function_type = self.pi(self.two, self.two);
                            let equality_type = self.pi(self.two, inner_function_type);
                            let declaration_position = self.position()?;
                            self.declarations.push(Declaration::definition(
                                0,
                                equality_type,
                                equality_body,
                            ));
                            self.boolean_equality = self.constant(declaration_position);
                        }
                        constructed_term = self.arena.apply_binary(
                            self.boolean_equality,
                            left_term,
                            constructed_term,
                        );
                    }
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
                .is_some_and(|(carrier, ..)| self.arena.structurally_equal(carrier, self.two))
        {
            return Ok(None);
        }
        let Some((carrier, pl, pr)) = self.identity_parts(prem) else {
            return Ok(None);
        };
        if !self.arena.structurally_equal(carrier, self.two) {
            return Ok(None);
        }
        let mut remaining = MAX_ELABORATION_NODES;
        Ok(self
            .boolean_goal_case_with_hyps(pl, pr, goal, !require_two_goal, &[], &mut remaining)?
            .map(|bridge_fn| self.app(bridge_fn, ev)))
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
        let (bool_term, not_b) = (dr, gr);
        let falsehood = codomain;
        let v0 = self.var(0);
        let v1 = self.var(1);
        let m_hyp = self.id(self.two, v0, bool_term);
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

    pub(super) fn integer_compare_atom_parts(
        &self,
        atom: TermHandle,
    ) -> Option<(u32, TermHandle, TermHandle)> {
        let Term::Apply {
            function,
            argument: right,
        } = self.arena.get(atom)
        else {
            return None;
        };
        let Term::Apply {
            function: head,
            argument: left,
        } = self.arena.get(function)
        else {
            return None;
        };
        let Term::Constant { declaration, .. } = self.arena.get(head) else {
            return None;
        };
        self.is_integer_compare_bool(declaration)
            .then_some((declaration, left, right))
    }

    fn compare_branch_hypothesis(
        &mut self,
        declaration: u32,
        left: TermHandle,
        right: TermHandle,
        is_one: bool,
        eq_ev: TermHandle,
    ) -> Result<Option<(TermHandle, TermHandle)>, BoundedDenotationError> {
        let (core, _, ops, cmp) = self.integer_compare_laws()?;
        let int = self.constant(core.int);
        let lt_fn = self.constant(core.int_lt);
        let le_fn = self.constant(core.int_le);
        let (rel_type, lemma) = if declaration == ops.int_eq_bool {
            if is_one {
                (self.id(int, left, right), ops.int_eq_bool_true_to_eq)
            } else {
                let lt_lr = self.arena.apply_binary(lt_fn, left, right);
                let lt_rl = self.arena.apply_binary(lt_fn, right, left);
                (self.tagged_sum(lt_lr, lt_rl), cmp.int_eq_bool_false_to_ne)
            }
        } else if declaration == ops.int_lt_bool {
            if is_one {
                (
                    self.arena.apply_binary(lt_fn, left, right),
                    cmp.int_lt_bool_true_to_lt,
                )
            } else {
                (
                    self.arena.apply_binary(le_fn, right, left),
                    cmp.int_lt_bool_false_to_le,
                )
            }
        } else if declaration == ops.int_le_bool {
            if is_one {
                (
                    self.arena.apply_binary(le_fn, left, right),
                    cmp.int_le_bool_true_to_le,
                )
            } else {
                (
                    self.arena.apply_binary(lt_fn, right, left),
                    cmp.int_le_bool_false_to_lt,
                )
            }
        } else {
            return Ok(None);
        };
        let head = self.constant(lemma);
        let rel_ev = self.arena.apply_arguments(head, &[left, right, eq_ev]);
        Ok(Some((rel_type, rel_ev)))
    }

    fn match_leaf_hyp(
        &mut self,
        hty: TermHandle,
        hev: TermHandle,
        goal: TermHandle,
    ) -> Option<TermHandle> {
        if self.arena.structurally_equal(hty, goal) {
            return Some(hev);
        }
        if let (Some((hc, hl, hr)), Some((gc, gl, gr))) =
            (self.identity_parts(hty), self.identity_parts(goal))
            && self.arena.structurally_equal(hc, gc)
            && self.arena.structurally_equal(hl, gr)
            && self.arena.structurally_equal(hr, gl)
        {
            return Some(self.symmetry(hc, hl, hr, hev));
        }
        if let (Some((_, hz, ho)), Some((_, gz, go))) =
            (self.tagged_sum_parts(hty), self.tagged_sum_parts(goal))
            && self.arena.structurally_equal(hz, go)
            && self.arena.structurally_equal(ho, gz)
        {
            let swapped = self.tagged_sum(ho, hz);
            let (tag, payload) = (self.fst(hev), self.snd(hev));
            let h0 = self.var(0);
            let zb = self.pair(self.two_one, h0);
            let zb = self.lam(hz, zb);
            let ob = self.pair(self.two_zero, h0);
            let ob = self.lam(ho, ob);
            let fam_motive = self.lam(self.two, self.type_zero);
            let t0 = self.var(0);
            let fam = self.case_two(fam_motive, hz, ho, t0);
            let sswapped = shift(&mut self.arena, swapped, 0, 1);
            let body = self.pi(fam, sswapped);
            let cm = self.lam(self.two, body);
            let elim = self.case_two(cm, zb, ob, tag);
            return Some(self.app(elim, payload));
        }
        None
    }

    fn inhabit_from_hyps(
        &mut self,
        goal: TermHandle,
        hyps: &[(TermHandle, TermHandle)],
        rem: &mut u64,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let Some(next_remaining) = rem.checked_sub(1) else {
            return Ok(None);
        };
        *rem = next_remaining;
        if let Some(inh) = self.boolean_leaf_inhabitant(goal, rem)? {
            return Ok(Some(inh));
        }
        for &(hty, hev) in hyps {
            if let Some(ev) = self.match_leaf_hyp(hty, hev, goal) {
                return Ok(Some(ev));
            }
        }
        // Unpack any disjunction hypothesis (e.g. `a < b \/ b < a` from `int_eq_bool = 0`)
        // so its disjuncts can inhabit flattened multi-way goal disjunctions.
        for (idx, &(hty, hev)) in hyps.iter().enumerate() {
            if let Some((motive, zero_arm, one_arm)) = self.tagged_sum_parts(hty) {
                let mut branch_hyps = Vec::with_capacity(hyps.len());
                for (hyp_index, &(ty, ev)) in hyps.iter().enumerate() {
                    if hyp_index != idx {
                        branch_hyps.push((ty, shift(&mut self.arena, ev, 0, 1)));
                    }
                }
                let v0 = self.var(0);
                branch_hyps.push((zero_arm, v0));
                let Some(zb_body) = self.inhabit_from_hyps(goal, &branch_hyps, rem)? else {
                    continue;
                };
                *branch_hyps.last_mut().expect("pushed disjunct hypothesis") = (one_arm, v0);
                let Some(ob_body) = self.inhabit_from_hyps(goal, &branch_hyps, rem)? else {
                    continue;
                };
                let zb = self.lam(zero_arm, zb_body);
                let ob = self.lam(one_arm, ob_body);
                let t0 = self.var(0);
                let fam = self.case_two(motive, zero_arm, one_arm, t0);
                let sgoal = shift(&mut self.arena, goal, 0, 2);
                let body = self.pi(fam, sgoal);
                let cm = self.lam(self.two, body);
                let (tag, payload) = (self.fst(hev), self.snd(hev));
                let elim = self.case_two(cm, zb, ob, tag);
                return Ok(Some(self.app(elim, payload)));
            }
        }
        if let Some((_, zero_arm, one_arm)) = self.tagged_sum_parts(goal) {
            if let Some(ez) = self.inhabit_from_hyps(zero_arm, hyps, rem)? {
                return Ok(Some(self.pair(self.two_zero, ez)));
            }
            if let Some(eo) = self.inhabit_from_hyps(one_arm, hyps, rem)? {
                return Ok(Some(self.pair(self.two_one, eo)));
            }
            return Ok(None);
        }
        if let Term::Sigma { domain, codomain } = self.arena.get(goal)
            && !self.occurs_free(codomain, 0)
        {
            let Some(ed) = self.inhabit_from_hyps(domain, hyps, rem)? else {
                return Ok(None);
            };
            let Some(ec) = self.inhabit_from_hyps(codomain, hyps, rem)? else {
                return Ok(None);
            };
            return Ok(Some(self.pair(ed, ec)));
        }
        if let Term::Pi { domain, codomain } = self.arena.get(goal)
            && !self.occurs_free(codomain, 0)
        {
            let mut ext = Vec::with_capacity(hyps.len() + 1);
            for &(hty, hev) in hyps {
                ext.push((hty, shift(&mut self.arena, hev, 0, 1)));
            }
            ext.push((domain, self.var(0)));
            let Some(body) = self.inhabit_from_hyps(codomain, &ext, rem)? else {
                return Ok(None);
            };
            return Ok(Some(self.lam(domain, body)));
        }
        Ok(None)
    }

    fn boolean_goal_case_with_hyps(
        &mut self,
        pl: TermHandle,
        pr: TermHandle,
        goal: TermHandle,
        allow_convoy: bool,
        hyps: &[(TermHandle, TermHandle)],
        rem: &mut u64,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let evals = [pl, pr].map(|term| self.boolean_eval(term, rem));
        if evals
            .iter()
            .any(|eval_result| matches!(eval_result, BooleanEval::Unsupported))
        {
            return Ok(None);
        }
        let atom = evals
            .iter()
            .find_map(|eval_result| match eval_result {
                BooleanEval::Blocked(blocked_atom) => Some(*blocked_atom),
                BooleanEval::Literal(_) | BooleanEval::Unsupported => None,
            })
            .or_else(|| self.first_boolean_atom(goal, rem));
        if let Some(atom) = atom {
            if allow_convoy && let Some((decl, left, right)) = self.integer_compare_atom_parts(atom)
            {
                // Convoy pattern: bind `h : Id Two atom t` so each branch carries
                // the checked integer relation for `atom = 0` or `atom = 1`.
                let (Some(apl), Some(apr), Some(ag)) = (
                    self.rewrite_atom(pl, atom, 1, AtomRewrite::Binder, rem),
                    self.rewrite_atom(pr, atom, 1, AtomRewrite::Binder, rem),
                    self.rewrite_atom(goal, atom, 2, AtomRewrite::Binder, rem),
                ) else {
                    return Ok(None);
                };
                let t0 = self.var(0);
                let h_ty = self.id(self.two, atom, t0);
                let p_ty = self.id(self.two, apl, apr);
                let inner = self.pi(p_ty, ag);
                let body = self.pi(h_ty, inner);
                let motive = self.lam(self.two, body);
                let mut branch_hyps = Vec::with_capacity(hyps.len() + 1);
                for &(hty, hev) in hyps {
                    branch_hyps.push((hty, shift(&mut self.arena, hev, 0, 1)));
                }
                let base_len = branch_hyps.len();
                let h0_ty = self.id(self.two, atom, self.two_zero);
                let h0_var = self.var(0);
                if let Some(rel0) =
                    self.compare_branch_hypothesis(decl, left, right, false, h0_var)?
                {
                    branch_hyps.push(rel0);
                }
                let Some(inner_zb) = self.instantiated_goal_case_with_hyps(
                    pl,
                    pr,
                    goal,
                    atom,
                    self.two_zero,
                    allow_convoy,
                    &branch_hyps,
                    rem,
                )?
                else {
                    return Ok(None);
                };
                let zb = self.lam(h0_ty, inner_zb);
                branch_hyps.truncate(base_len);
                let h1_ty = self.id(self.two, atom, self.two_one);
                let h1_var = self.var(0);
                if let Some(rel1) =
                    self.compare_branch_hypothesis(decl, left, right, true, h1_var)?
                {
                    branch_hyps.push(rel1);
                }
                let Some(inner_ob) = self.instantiated_goal_case_with_hyps(
                    pl,
                    pr,
                    goal,
                    atom,
                    self.two_one,
                    allow_convoy,
                    &branch_hyps,
                    rem,
                )?
                else {
                    return Ok(None);
                };
                let ob = self.lam(h1_ty, inner_ob);
                let elim = self.case_two(motive, zb, ob, atom);
                let refl_atom = self.refl(self.two, atom);
                return Ok(Some(self.app(elim, refl_atom)));
            }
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
            let Some(zb) = self.instantiated_goal_case_with_hyps(
                pl,
                pr,
                goal,
                atom,
                self.two_zero,
                allow_convoy,
                hyps,
                rem,
            )?
            else {
                return Ok(None);
            };
            let Some(ob) = self.instantiated_goal_case_with_hyps(
                pl,
                pr,
                goal,
                atom,
                self.two_one,
                allow_convoy,
                hyps,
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
        let dom = self.id(self.two, pl, pr);
        let body = if lv != rv {
            let proof = self.var(0);
            self.two_identity_discriminant(pl, pr, goal, lv, proof)
        } else if hyps.is_empty() {
            let Some(inh) = self.inhabit_from_hyps(goal, &[], rem)? else {
                return Ok(None);
            };
            inh
        } else {
            let mut leaf_hyps = Vec::with_capacity(hyps.len());
            for &(hty, hev) in hyps {
                leaf_hyps.push((hty, shift(&mut self.arena, hev, 0, 1)));
            }
            let Some(inh) = self.inhabit_from_hyps(goal, &leaf_hyps, rem)? else {
                return Ok(None);
            };
            inh
        };
        Ok(Some(self.lam(dom, body)))
    }

    pub(super) fn boolean_leaf_inhabitant(
        &mut self,
        goal: TermHandle,
        rem: &mut u64,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        if let Some((ty, left_term, right_term)) = self.identity_parts(goal)
            && self.arena.structurally_equal(ty, self.two)
        {
            let (BooleanEval::Literal(lv), BooleanEval::Literal(rv)) = (
                self.boolean_eval(left_term, rem),
                self.boolean_eval(right_term, rem),
            ) else {
                return Ok(None);
            };
            return Ok((lv == rv).then(|| self.refl(self.two, left_term)));
        }
        self.closed_inhabitant(goal)
    }

    fn instantiated_goal_case_with_hyps(
        &mut self,
        pl: TermHandle,
        pr: TermHandle,
        goal: TermHandle,
        atom: TermHandle,
        literal: TermHandle,
        allow_convoy: bool,
        hyps: &[(TermHandle, TermHandle)],
        rem: &mut u64,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let rw = AtomRewrite::Literal(literal);
        let (Some(pl), Some(pr), Some(goal)) = (
            self.rewrite_atom(pl, atom, 0, rw, rem),
            self.rewrite_atom(pr, atom, 0, rw, rem),
            self.rewrite_atom(goal, atom, 0, rw, rem),
        ) else {
            return Ok(None);
        };
        self.boolean_goal_case_with_hyps(pl, pr, goal, allow_convoy, hyps, rem)
    }

    pub(super) fn first_boolean_atom(
        &mut self,
        term: TermHandle,
        rem: &mut u64,
    ) -> Option<TermHandle> {
        if let BooleanEval::Blocked(blocked_atom) = self.boolean_eval(term, rem)
            && self.neutral_atom_is_two(blocked_atom)
        {
            return Some(blocked_atom);
        }
        let cs: [TermHandle; 4];
        let len: usize;
        match *self.arena.get_ref(term) {
            Term::Apply { function, argument } => {
                cs = [
                    function,
                    argument,
                    TermHandle::invalid(),
                    TermHandle::invalid(),
                ];
                len = 2;
            }
            Term::Id { ty, left, right } => {
                cs = [left, right, ty, TermHandle::invalid()];
                len = 3;
            }
            Term::Pi { domain, codomain }
            | Term::Sigma { domain, codomain }
            | Term::Lambda {
                domain,
                body: codomain,
            } => {
                cs = [
                    domain,
                    codomain,
                    TermHandle::invalid(),
                    TermHandle::invalid(),
                ];
                len = 2;
            }
            Term::CaseTwo {
                motive,
                zero_branch,
                one_branch,
                scrutinee,
            } => {
                cs = [scrutinee, zero_branch, one_branch, motive];
                len = 4;
            }
            Term::Dummy
            | Term::Variable(_)
            | Term::Sort(_)
            | Term::Pair { .. }
            | Term::Fst { .. }
            | Term::Snd { .. }
            | Term::Two
            | Term::TwoZero
            | Term::TwoOne
            | Term::Refl { .. }
            | Term::IdElim { .. }
            | Term::Empty
            | Term::EmptyElim { .. }
            | Term::Squash { .. }
            | Term::SquashIntro { .. }
            | Term::SquashElim { .. }
            | Term::Box { .. }
            | Term::BoxIntro { .. }
            | Term::BoxElim { .. }
            | Term::Constant { .. } => return None,
        }
        cs[..len]
            .iter()
            .find_map(|&child_term| self.first_boolean_atom(child_term, rem))
    }

    pub(super) fn neutral_atom_is_two(&self, mut atom: TermHandle) -> bool {
        let mut apps = 0u32;
        let head = loop {
            match *self.arena.get_ref(atom) {
                Term::Apply { function, .. } => {
                    apps = match apps.checked_add(1) {
                        Some(next_count) => next_count,
                        None => return false,
                    };
                    atom = function;
                }
                Term::Constant { declaration, .. } => break declaration,
                Term::Dummy
                | Term::Variable(_)
                | Term::Sort(_)
                | Term::Pi { .. }
                | Term::Lambda { .. }
                | Term::Sigma { .. }
                | Term::Pair { .. }
                | Term::Fst { .. }
                | Term::Snd { .. }
                | Term::Two
                | Term::TwoZero
                | Term::TwoOne
                | Term::CaseTwo { .. }
                | Term::Id { .. }
                | Term::Refl { .. }
                | Term::IdElim { .. }
                | Term::Empty
                | Term::EmptyElim { .. }
                | Term::Squash { .. }
                | Term::SquashIntro { .. }
                | Term::SquashElim { .. }
                | Term::Box { .. }
                | Term::BoxIntro { .. }
                | Term::BoxElim { .. } => return false,
            }
        };
        let Some(declaration) = self.declarations.get(head as usize).filter(|declaration| {
            declaration.is_assumption()
                || self.is_integer_compare_bool(head)
                || self.is_ieee_compare_bool(head)
        }) else {
            return false;
        };
        let mut value_type = declaration.ty;
        for _ in 0..apps {
            let Term::Pi { codomain, .. } = *self.arena.get_ref(value_type) else {
                return false;
            };
            value_type = codomain;
        }
        self.arena.structurally_equal(value_type, self.two)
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
            let Some(next_remaining) = rem.checked_sub(1) else {
                return BooleanEval::Unsupported;
            };
            *rem = next_remaining;
            match *self.arena.get_ref(term) {
                Term::TwoZero => return BooleanEval::Literal(false),
                Term::TwoOne => return BooleanEval::Literal(true),
                Term::Constant { declaration, .. } => {
                    return if self.declarations.get(declaration as usize).is_some_and(
                        |declaration| {
                            declaration.is_assumption()
                                && self.arena.structurally_equal(declaration.ty, self.two)
                        },
                    ) {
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
                    other @ BooleanEval::Blocked(_) | other @ BooleanEval::Unsupported => {
                        return other;
                    }
                },
                Term::Apply { function, argument } => match self
                    .boolean_function_head(function, rem)
                {
                    BooleanHead::Lambda(body) => term = substitute(&mut self.arena, body, argument),
                    BooleanHead::Neutral => return BooleanEval::Blocked(term),
                    BooleanHead::Blocked(blocked_atom) => {
                        return BooleanEval::Blocked(blocked_atom);
                    }
                    BooleanHead::Unsupported => return BooleanEval::Unsupported,
                },
                Term::Dummy
                | Term::Variable(_)
                | Term::Sort(_)
                | Term::Pi { .. }
                | Term::Lambda { .. }
                | Term::Sigma { .. }
                | Term::Pair { .. }
                | Term::Fst { .. }
                | Term::Snd { .. }
                | Term::Two
                | Term::Id { .. }
                | Term::Refl { .. }
                | Term::IdElim { .. }
                | Term::Empty
                | Term::EmptyElim { .. }
                | Term::Squash { .. }
                | Term::SquashIntro { .. }
                | Term::SquashElim { .. }
                | Term::Box { .. }
                | Term::BoxIntro { .. }
                | Term::BoxElim { .. } => return BooleanEval::Unsupported,
            }
        }
    }

    pub(super) fn boolean_function_head(
        &mut self,
        mut term: TermHandle,
        rem: &mut u64,
    ) -> BooleanHead {
        loop {
            let Some(next_remaining) = rem.checked_sub(1) else {
                return BooleanHead::Unsupported;
            };
            *rem = next_remaining;
            match *self.arena.get_ref(term) {
                Term::Lambda { body, .. } => return BooleanHead::Lambda(body),
                Term::Constant { declaration, .. } => {
                    if self.boolean_equality.is_valid()
                        && self.arena.structurally_equal(term, self.boolean_equality)
                        && let Some(body) = self
                            .declarations
                            .get(declaration as usize)
                            .and_then(|declaration| declaration.body)
                        && let Term::Lambda { body, .. } = *self.arena.get_ref(body)
                    {
                        return BooleanHead::Lambda(body);
                    }
                    return if self.declarations.get(declaration as usize).is_some_and(
                        |decl_entry| {
                            decl_entry.is_assumption()
                                || self.is_integer_compare_bool(declaration)
                                || self.is_ieee_compare_bool(declaration)
                        },
                    ) {
                        BooleanHead::Neutral
                    } else {
                        BooleanHead::Unsupported
                    };
                }
                Term::Apply { function, argument } => match self
                    .boolean_function_head(function, rem)
                {
                    BooleanHead::Lambda(body) => term = substitute(&mut self.arena, body, argument),
                    other @ BooleanHead::Neutral
                    | other @ BooleanHead::Blocked(_)
                    | other @ BooleanHead::Unsupported => return other,
                },
                Term::CaseTwo {
                    zero_branch,
                    one_branch,
                    scrutinee,
                    ..
                } => match self.boolean_eval(scrutinee, rem) {
                    BooleanEval::Literal(false) => term = zero_branch,
                    BooleanEval::Literal(true) => term = one_branch,
                    BooleanEval::Blocked(blocked_atom) => {
                        return BooleanHead::Blocked(blocked_atom);
                    }
                    BooleanEval::Unsupported => return BooleanHead::Unsupported,
                },
                Term::Dummy
                | Term::Variable(_)
                | Term::Sort(_)
                | Term::Pi { .. }
                | Term::Sigma { .. }
                | Term::Pair { .. }
                | Term::Fst { .. }
                | Term::Snd { .. }
                | Term::Two
                | Term::TwoZero
                | Term::TwoOne
                | Term::Id { .. }
                | Term::Refl { .. }
                | Term::IdElim { .. }
                | Term::Empty
                | Term::EmptyElim { .. }
                | Term::Squash { .. }
                | Term::SquashIntro { .. }
                | Term::SquashElim { .. }
                | Term::Box { .. }
                | Term::BoxIntro { .. }
                | Term::BoxElim { .. } => return BooleanHead::Unsupported,
            }
        }
    }

    pub(super) fn term_children(orig: &Term) -> Option<([TermHandle; 4], usize, bool)> {
        let (_, cs, len, binds) = Self::term_children_with_kind(orig)?;
        Some((cs, len, binds))
    }

    pub(super) fn term_children_with_kind(
        orig: &Term,
    ) -> Option<(TermRebuildKind, [TermHandle; 4], usize, bool)> {
        let invalid_handle = TermHandle::invalid();
        Some(match *orig {
            Term::Fst { pair } => (
                TermRebuildKind::Fst,
                [pair, invalid_handle, invalid_handle, invalid_handle],
                1,
                false,
            ),
            Term::Apply {
                function: first_child,
                argument: second_child,
            } => (
                TermRebuildKind::Apply,
                [first_child, second_child, invalid_handle, invalid_handle],
                2,
                false,
            ),
            Term::Id {
                ty: first_child,
                left: second_child,
                right: third_child,
            } => (
                TermRebuildKind::Id,
                [first_child, second_child, third_child, invalid_handle],
                3,
                false,
            ),
            Term::Pi {
                domain: first_child,
                codomain: second_child,
            } => (
                TermRebuildKind::Pi,
                [first_child, second_child, invalid_handle, invalid_handle],
                2,
                true,
            ),
            Term::Sigma {
                domain: first_child,
                codomain: second_child,
            } => (
                TermRebuildKind::Sigma,
                [first_child, second_child, invalid_handle, invalid_handle],
                2,
                true,
            ),
            Term::Lambda {
                domain: first_child,
                body: second_child,
            } => (
                TermRebuildKind::Lambda,
                [first_child, second_child, invalid_handle, invalid_handle],
                2,
                true,
            ),
            Term::CaseTwo {
                motive: first_child,
                zero_branch: second_child,
                one_branch: third_child,
                scrutinee: fourth_child,
            } => (
                TermRebuildKind::CaseTwo,
                [first_child, second_child, third_child, fourth_child],
                4,
                false,
            ),
            Term::Dummy
            | Term::Variable(_)
            | Term::Sort(_)
            | Term::Pair { .. }
            | Term::Snd { .. }
            | Term::Two
            | Term::TwoZero
            | Term::TwoOne
            | Term::Refl { .. }
            | Term::IdElim { .. }
            | Term::Empty
            | Term::EmptyElim { .. }
            | Term::Squash { .. }
            | Term::SquashIntro { .. }
            | Term::SquashElim { .. }
            | Term::Box { .. }
            | Term::BoxIntro { .. }
            | Term::BoxElim { .. }
            | Term::Constant { .. } => return None,
        })
    }

    #[inline]
    pub(super) fn rebuild_term_kind(
        &mut self,
        kind: TermRebuildKind,
        orig_children: [TermHandle; 4],
        orig_h: TermHandle,
        term_handle: [TermHandle; 4],
    ) -> TermHandle {
        if term_handle == orig_children {
            return orig_h;
        }
        let built = match kind {
            TermRebuildKind::Fst => Term::Fst {
                pair: term_handle[0],
            },
            TermRebuildKind::Apply => Term::Apply {
                function: term_handle[0],
                argument: term_handle[1],
            },
            TermRebuildKind::Id => Term::Id {
                ty: term_handle[0],
                left: term_handle[1],
                right: term_handle[2],
            },
            TermRebuildKind::Pi => Term::Pi {
                domain: term_handle[0],
                codomain: term_handle[1],
            },
            TermRebuildKind::Sigma => Term::Sigma {
                domain: term_handle[0],
                codomain: term_handle[1],
            },
            TermRebuildKind::Lambda => Term::Lambda {
                domain: term_handle[0],
                body: term_handle[1],
            },
            TermRebuildKind::CaseTwo => Term::CaseTwo {
                motive: term_handle[0],
                zero_branch: term_handle[1],
                one_branch: term_handle[2],
                scrutinee: term_handle[3],
            },
        };
        self.arena.insert(built)
    }

    pub(super) fn rewrite_atom(
        &mut self,
        term: TermHandle,
        atom: TermHandle,
        depth: u32,
        mode: AtomRewrite,
        rem: &mut u64,
    ) -> Option<TermHandle> {
        let mut memo = AtomRewriteTable::new();
        let all_interned = self.arena.is_all_valid_and_interned();
        self.rewrite_atom_memo(term, atom, depth, mode, all_interned, rem, &mut memo)
    }

    fn rewrite_atom_memo(
        &mut self,
        term: TermHandle,
        atom: TermHandle,
        depth: u32,
        mode: AtomRewrite,
        all_interned: bool,
        rem: &mut u64,
        memo: &mut AtomRewriteTable,
    ) -> Option<TermHandle> {
        *rem = rem.checked_sub(1)?;
        if term == atom || (!all_interned && self.arena.structurally_equal(term, atom)) {
            return Some(match mode {
                AtomRewrite::Binder => self.var(depth),
                AtomRewrite::Literal(literal_term) => literal_term,
            });
        }
        let (kind, orig_cs, len, binds) = match *self.arena.get_ref(term) {
            Term::Variable(var_index) => {
                return Some(match mode {
                    AtomRewrite::Binder if var_index >= depth => {
                        self.var(var_index.checked_add(1)?)
                    }
                    AtomRewrite::Binder | AtomRewrite::Literal(_) => term,
                });
            }
            Term::Constant { .. }
            | Term::Sort(_)
            | Term::Empty
            | Term::Two
            | Term::TwoZero
            | Term::TwoOne => {
                return Some(term);
            }
            Term::Dummy
            | Term::Pi { .. }
            | Term::Lambda { .. }
            | Term::Apply { .. }
            | Term::Sigma { .. }
            | Term::Pair { .. }
            | Term::Fst { .. }
            | Term::Snd { .. }
            | Term::CaseTwo { .. }
            | Term::Id { .. }
            | Term::Refl { .. }
            | Term::IdElim { .. }
            | Term::EmptyElim { .. }
            | Term::Squash { .. }
            | Term::SquashIntro { .. }
            | Term::SquashElim { .. }
            | Term::Box { .. }
            | Term::BoxIntro { .. }
            | Term::BoxElim { .. } => Self::term_children_with_kind(self.arena.get_ref(term))?,
        };
        let key = (term.arena_index(), depth);
        if let Some(prior) = memo.get(key) {
            return Some(prior);
        }
        let mut cs = orig_cs;
        for (idx, slot) in cs[..len].iter_mut().enumerate() {
            let child_depth = if binds && idx == 1 {
                depth.checked_add(1)?
            } else {
                depth
            };
            *slot =
                self.rewrite_atom_memo(*slot, atom, child_depth, mode, all_interned, rem, memo)?;
        }
        let rebuilt = self.rebuild_term_kind(kind, orig_cs, term, cs);
        memo.insert(key, rebuilt);
        Some(rebuilt)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum TermRebuildKind {
    Fst,
    Apply,
    Id,
    Pi,
    Sigma,
    Lambda,
    CaseTwo,
}

// Hybrid inline-array / open-addressing memo table keyed by `(term_index, binder_depth)`.
// Most boolean formulas rewrite fewer than 8 subterms, so the inline array avoids heap allocation
// until a larger DAG spills into power-of-two `buckets` storing 1-based indices into `entries`.
struct AtomRewriteTable {
    inline: [((u32, u32), TermHandle); 8],
    inline_len: usize, // active prefix of `inline` while `buckets` is empty
    entries: Vec<((u32, u32), TermHandle)>,
    buckets: Vec<u32>, // 0 = empty; k > 0 indexes `entries[k - 1]`
}

impl AtomRewriteTable {
    #[inline]
    fn new() -> Self {
        Self {
            inline: [((0, 0), TermHandle::invalid()); 8],
            inline_len: 0,
            entries: Vec::new(),
            buckets: Vec::new(),
        }
    }

    #[inline]
    fn hash_slot(key: (u32, u32)) -> usize {
        let packed = (key.0 as u64) | ((key.1 as u64) << 32);
        let mixed = packed.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        (mixed ^ (mixed >> 32)) as usize
    }

    #[inline]
    fn get(&self, key: (u32, u32)) -> Option<TermHandle> {
        if self.buckets.is_empty() {
            for &(k, v) in &self.inline[..self.inline_len] {
                if k == key {
                    return Some(v);
                }
            }
            return None;
        }
        let mask = self.buckets.len() - 1;
        let mut slot = Self::hash_slot(key) & mask;
        loop {
            let entry = self.buckets[slot];
            if entry == 0 {
                return None;
            }
            let (entry_key, entry_value) = self.entries[(entry - 1) as usize];
            if entry_key == key {
                return Some(entry_value);
            }
            slot = (slot + 1) & mask;
        }
    }

    #[inline]
    fn insert(&mut self, key: (u32, u32), value: TermHandle) {
        if self.buckets.is_empty() {
            for (k, v) in &mut self.inline[..self.inline_len] {
                if *k == key {
                    *v = value;
                    return;
                }
            }
            if self.inline_len < self.inline.len() {
                self.inline[self.inline_len] = (key, value);
                self.inline_len += 1;
                return;
            }
            self.entries
                .extend_from_slice(&self.inline[..self.inline_len]);
            self.inline_len = 0;
            self.grow_buckets(32);
        }
        if (self.entries.len() + 1) * 2 > self.buckets.len() {
            let new_len = (self.buckets.len() * 2).max(32);
            self.grow_buckets(new_len);
        }
        let mask = self.buckets.len() - 1;
        let mut slot = Self::hash_slot(key) & mask;
        loop {
            let entry = self.buckets[slot];
            if entry == 0 {
                self.entries.push((key, value));
                self.buckets[slot] = self.entries.len() as u32;
                return;
            }
            let entry_index = (entry - 1) as usize;
            if self.entries[entry_index].0 == key {
                self.entries[entry_index].1 = value;
                return;
            }
            slot = (slot + 1) & mask;
        }
    }

    #[cold]
    #[inline(never)]
    fn grow_buckets(&mut self, new_len: usize) {
        self.buckets.clear();
        self.buckets.resize(new_len, 0);
        let mask = new_len - 1;
        for (index, &(key, _)) in self.entries.iter().enumerate() {
            let mut slot = Self::hash_slot(key) & mask;
            while self.buckets[slot] != 0 {
                slot = (slot + 1) & mask;
            }
            self.buckets[slot] = (index + 1) as u32;
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::bounded_denotation::verify_bounded_proof_evidence;
    use mathematical_kernel::{Budget, proof_evidence_assumption_closure};
    use semantic_vocabulary::{
        IntegerSign, IntegerType, IntegerValue, Proposition, PropositionContext, ScalarTerm,
        ScalarType, ValueId,
    };
    use std::sync::Arc;
    use terminal_psi::{ProofNode, ProofRule};

    #[test]
    fn compound_boolean_comparison_transport_derives_flattened_disjunction_and_conjunction() {
        let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let a_id = ValueId::new(1).unwrap();
        let b_id = ValueId::new(2).unwrap();
        let eq_a_id = ValueId::new(3).unwrap();
        let eq_b_id = ValueId::new(4).unwrap();
        let same_id = ValueId::new(5).unwrap();

        let left_term = ScalarTerm::value(a_id, ScalarType::Integer(u64_ty));
        let right_term = ScalarTerm::value(b_id, ScalarType::Integer(u64_ty));
        let eq_a = ScalarTerm::value(eq_a_id, ScalarType::Boolean);
        let eq_b = ScalarTerm::value(eq_b_id, ScalarType::Boolean);
        let same = ScalarTerm::value(same_id, ScalarType::Boolean);
        let zero = ScalarTerm::integer(u64_ty, IntegerValue::Unsigned(0)).unwrap();

        let context = PropositionContext::from_value_types([
            (a_id, ScalarType::Integer(u64_ty)),
            (b_id, ScalarType::Integer(u64_ty)),
            (eq_a_id, ScalarType::Boolean),
            (eq_b_id, ScalarType::Boolean),
            (same_id, ScalarType::Boolean),
        ])
        .unwrap();

        let eq_a_def = Proposition::Equal(
            eq_a.clone(),
            ScalarTerm::IntegerEqual {
                scalar_type: u64_ty,
                left: Box::new(left_term.clone()),
                right: Box::new(zero.clone()),
            },
        );
        let eq_b_def = Proposition::Equal(
            eq_b.clone(),
            ScalarTerm::IntegerEqual {
                scalar_type: u64_ty,
                left: Box::new(right_term.clone()),
                right: Box::new(zero.clone()),
            },
        );
        let same_def = Proposition::Equal(
            same.clone(),
            ScalarTerm::BooleanEqual {
                left: Box::new(eq_a),
                right: Box::new(eq_b),
            },
        );

        // Positive case: `((a == 0) == (b == 0)) == true` transports to
        // `(a == 0 /\ b == 0) \/ ((a < 0 \/ 0 < a) /\ (b < 0 \/ 0 < b))`.
        let prem = Proposition::Equal(same.clone(), ScalarTerm::Boolean(true));
        let ne_a = Proposition::Disjunction(vec![
            Proposition::LessThan(left_term.clone(), zero.clone()),
            Proposition::LessThan(zero.clone(), left_term.clone()),
        ]);
        let ne_b = Proposition::Disjunction(vec![
            Proposition::LessThan(right_term.clone(), zero.clone()),
            Proposition::LessThan(zero.clone(), right_term.clone()),
        ]);
        let goal = Proposition::Disjunction(vec![
            Proposition::Conjunction(vec![
                Proposition::Equal(left_term.clone(), zero.clone()),
                Proposition::Equal(right_term.clone(), zero.clone()),
            ]),
            Proposition::Conjunction(vec![ne_a, ne_b]),
        ]);
        let assumptions = vec![
            prem.clone(),
            eq_a_def.clone(),
            eq_b_def.clone(),
            same_def.clone(),
        ];
        let proof = ProofNode {
            conclusion: goal.clone(),
            rule: ProofRule::ValueEqualityTransport {
                premise: Arc::new(ProofNode {
                    conclusion: prem,
                    rule: ProofRule::Assumption { index: 0 },
                }),
                equalities: vec![
                    Arc::new(ProofNode {
                        conclusion: eq_a_def.clone(),
                        rule: ProofRule::Assumption { index: 1 },
                    }),
                    Arc::new(ProofNode {
                        conclusion: eq_b_def.clone(),
                        rule: ProofRule::Assumption { index: 2 },
                    }),
                    Arc::new(ProofNode {
                        conclusion: same_def.clone(),
                        rule: ProofRule::Assumption { index: 3 },
                    }),
                ],
            },
        };
        let verified = verify_bounded_proof_evidence(
            &context,
            &goal,
            &assumptions,
            &[],
            &proof,
            &mut Budget::default(),
        )
        .expect("boolean equality of integer comparisons derives compound relation");
        assert_eq!(
            proof_evidence_assumption_closure(&verified.arena, &verified.proof_evidence).len(),
            5,
            "only the 5 program values appear in the assumption closure"
        );

        // Negative twin: `same == true` must NOT prove `a == 0 /\ b == 0` alone.
        let bad_goal = Proposition::Conjunction(vec![
            Proposition::Equal(left_term, zero.clone()),
            Proposition::Equal(right_term, zero),
        ]);
        let bad_proof = ProofNode {
            conclusion: bad_goal.clone(),
            rule: ProofRule::ValueEqualityTransport {
                premise: Arc::new(ProofNode {
                    conclusion: Proposition::Equal(same, ScalarTerm::Boolean(true)),
                    rule: ProofRule::Assumption { index: 0 },
                }),
                equalities: vec![
                    Arc::new(ProofNode {
                        conclusion: eq_a_def,
                        rule: ProofRule::Assumption { index: 1 },
                    }),
                    Arc::new(ProofNode {
                        conclusion: eq_b_def,
                        rule: ProofRule::Assumption { index: 2 },
                    }),
                    Arc::new(ProofNode {
                        conclusion: same_def,
                        rule: ProofRule::Assumption { index: 3 },
                    }),
                ],
            },
        };
        assert!(
            verify_bounded_proof_evidence(
                &context,
                &bad_goal,
                &assumptions,
                &[],
                &bad_proof,
                &mut Budget::default(),
            )
            .is_err()
        );
    }
}
