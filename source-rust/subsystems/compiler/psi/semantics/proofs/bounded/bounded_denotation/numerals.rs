use super::*;

// ============================================================================
// Binary numerals, literal ordering, discreteness, and numeral equations
// ============================================================================

#[derive(Clone, Copy)]
pub(super) struct NumeralPositions {
    pub(super) zero: u32,
    pub(super) double: u32,
    pub(super) odd: u32,
    pub(super) negate: u32,
}

impl Denotation {
    pub(super) fn numeral_zero(&mut self) -> Result<u32, BoundedDenotationError> {
        self.interned_slot(|s| &mut s.tables.numeral_zero, Self::integer_constant)
    }
    pub(super) fn numeral_ctor(&mut self, c: NumeralCtor) -> Result<u32, BoundedDenotationError> {
        self.interned_slot(
            |s| &mut s.tables.numeral_ctors[c.slot()],
            |s| {
                let int = s.integer_constant()?;
                Ok(s.pi(int, int))
            },
        )
    }
    pub(super) fn numeral_prefix(
        &mut self,
        c: NumeralCtor,
        prefix: u32,
    ) -> Result<u32, BoundedDenotationError> {
        if let Some(&p) = self.tables.numeral_prefixes.get(&(c, prefix)) {
            return Ok(p);
        }
        let fp = self.numeral_ctor(c)?;
        let (f, a, int) = (
            self.constant(fp),
            self.constant(prefix),
            self.integer_constant()?,
        );
        let body = self.app(f, a);
        let p = self.position()?;
        self.declarations
            .push(Declaration::definition(0, int, body));
        self.tables.numeral_prefixes.insert((c, prefix), p);
        Ok(p)
    }
    pub(super) fn binary_integer(
        &mut self,
        neg: bool,
        mag: u128,
    ) -> Result<u32, BoundedDenotationError> {
        self.binary_digits(
            neg,
            (0..(u128::BITS - mag.leading_zeros()))
                .rev()
                .map(|bit| mag & (1u128 << bit) != 0),
        )
    }
    pub(super) fn binary_digits(
        &mut self,
        negative: bool,
        bits: impl Iterator<Item = bool>,
    ) -> Result<u32, BoundedDenotationError> {
        let mut p = self.numeral_zero()?;
        let zero = p;
        for bit in bits {
            p = self.numeral_prefix(
                if bit {
                    NumeralCtor::Odd
                } else {
                    NumeralCtor::Double
                },
                p,
            )?;
        }
        if negative && p != zero {
            p = self.numeral_prefix(NumeralCtor::Negate, p)?;
        }
        Ok(p)
    }
    pub(super) fn binary_term(
        &mut self,
        neg: bool,
        mag: u128,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let p = self.binary_integer(neg, mag)?;
        Ok(self.constant(p))
    }
    pub(super) fn integer_numeral(
        &mut self,
        v: i128,
    ) -> Result<TermHandle, BoundedDenotationError> {
        self.binary_term(v < 0, v.unsigned_abs())
    }
    pub(super) fn declare_numerals(&mut self) -> Result<NumeralPositions, BoundedDenotationError> {
        Ok(NumeralPositions {
            zero: self.numeral_zero()?,
            double: self.numeral_ctor(NumeralCtor::Double)?,
            odd: self.numeral_ctor(NumeralCtor::Odd)?,
            negate: self.numeral_ctor(NumeralCtor::Negate)?,
        })
    }

    pub(super) fn adopt_numerals(
        &mut self,
        pos: NumeralPositions,
    ) -> Result<(), BoundedDenotationError> {
        let ctors = [
            (NumeralCtor::Double, pos.double),
            (NumeralCtor::Odd, pos.odd),
            (NumeralCtor::Negate, pos.negate),
        ];
        self.tables.numeral_zero = Some(pos.zero);
        for (c, p) in ctors {
            self.tables.numeral_ctors[c.slot()] = Some(p);
        }
        let _ = self.math_literal(BigInt::zero())?;
        let (int, base) = (self.integer_constant()?, pos.zero as usize);
        let mut vals: Vec<Option<BigInt>> =
            vec![None; self.declarations.len().saturating_sub(base)];
        if let Some(first) = vals.first_mut() {
            *first = Some(BigInt::zero());
        }
        for index in pos.negate as usize + 1..self.declarations.len() {
            let Ok(decl_pos) = u32::try_from(index) else {
                break;
            };
            let Declaration {
                level_arity,
                ty,
                body,
                ..
            } = self.declarations[index].clone();
            let Some(body) = body else {
                continue;
            };
            if level_arity != 0 || !self.arena.structurally_equal(ty, int) {
                continue;
            }
            let Term::Apply { function, argument } = self.arena.get(body) else {
                continue;
            };
            let (
                Term::Constant {
                    declaration: f,
                    levels: fl,
                },
                Term::Constant {
                    declaration: pre,
                    levels: pl,
                },
            ) = (self.arena.get(function), self.arena.get(argument))
            else {
                continue;
            };
            if !fl.is_empty() || !pl.is_empty() {
                continue;
            }
            let Some(&(ctor, _)) = ctors.iter().find(|&&(_, p)| p == f) else {
                continue;
            };
            let Some(pv) = (pre as usize)
                .checked_sub(base)
                .and_then(|o| vals.get(o))
                .cloned()
                .flatten()
            else {
                continue;
            };
            let positive = !pv.is_negative() && pv != BigInt::zero();
            let val = match ctor {
                NumeralCtor::Double if positive => Some(pv.add(&pv)),
                NumeralCtor::Odd if !pv.is_negative() => {
                    Some(pv.add(&pv).add(&BigInt::from_u64(1)))
                }
                NumeralCtor::Negate if positive => Some(BigInt::zero().sub(&pv)),
                _ => None,
            };
            self.tables
                .numeral_prefixes
                .entry((ctor, pre))
                .or_insert(decl_pos);
            if let Some(val) = val {
                vals[index - base] = Some(val.clone());
                self.record_closed_math_value(decl_pos, val.clone());
                self.tables
                    .math_terms
                    .entry(MathTermKey::Closed(val))
                    .or_insert(decl_pos);
            }
        }
        Ok(())
    }

    pub(super) fn rewrite_zero_prefix(
        &mut self,
        c: NumeralCtor,
        law: CoreLaw,
        left_side: bool,
        other: TermHandle,
        order: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let zp = self.numeral_zero()?;
        let rp = self.numeral_prefix(c, zp)?;
        let (raw, z, eq) = (self.constant(rp), self.constant(zp), self.law(law, &[])?);
        self.ord_subst(true, left_side, raw, z, other, eq, order)
    }

    pub(super) fn positive_adjacent(
        &mut self,
        lower: u128,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let half = self.binary_term(false, lower / 2)?;
        if lower & 1 != 0 {
            let ev = self.positive_adjacent(lower / 2)?;
            let next = self.binary_term(false, lower / 2 + 1)?;
            return self.law(CoreLaw::OddBeforeNextEven, &[half, next, ev]);
        }
        let ev = self.law(CoreLaw::EvenBeforeOdd, &[half])?;
        if lower != 0 {
            return Ok(ev);
        }
        let one = self.binary_term(false, 1)?;
        self.rewrite_zero_prefix(NumeralCtor::Double, CoreLaw::DoubleZero, true, one, ev)
    }

    pub(super) fn literal_adjacent(
        &mut self,
        lower: &ScalarTerm,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (_, v) = lower
            .integer_value()
            .ok_or(BoundedDenotationError::Unsupported(
                "discreteness needs a fixed literal",
            ))?;
        let (neg, mag) = integer_parts(v);
        if !neg {
            return self.positive_adjacent(mag);
        }
        let ev = self.positive_adjacent(mag - 1)?;
        let (l, r) = (
            self.binary_term(false, mag - 1)?,
            self.binary_term(false, mag)?,
        );
        let ev = self.law(CoreLaw::NegateOrder, &[l, r, ev])?;
        if mag != 1 {
            return Ok(ev);
        }
        let m1 = self.binary_term(true, 1)?;
        self.rewrite_zero_prefix(NumeralCtor::Negate, CoreLaw::NegateZero, false, m1, ev)
    }

    /// Each binary prefix already denotes its exact integer. Starting with
    /// the leading one, use 0 < 1 < 2*p and 2*p < 2*p+1 to establish
    /// positivity of the longer prefix without converting it to a host word.
    pub(super) fn positive_wide_lower_bound(
        &mut self,
        value: &BigInt,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let zero = self.binary_term(false, 0)?;
        let one = self.binary_integer(false, 1)?;
        let one_term = self.constant(one);
        let zero_lt_one = self.positive_order(0, 1)?;
        let mut prefix = one;
        let mut positive = zero_lt_one;
        for bit in magnitude_bits(value).skip(1) {
            let previous = self.constant(prefix);
            let even = self.numeral_prefix(NumeralCtor::Double, prefix)?;
            let doubled = self.constant(even);
            let one_lt_even = self.law(CoreLaw::OddBeforeNextEven, &[zero, previous, positive])?;
            positive = self.ord_trans(
                true,
                true,
                zero,
                one_term,
                doubled,
                zero_lt_one,
                one_lt_even,
            )?;
            if bit {
                let odd = self.numeral_prefix(NumeralCtor::Odd, prefix)?;
                let next = self.constant(odd);
                let even_lt_odd = self.law(CoreLaw::EvenBeforeOdd, &[previous])?;
                positive =
                    self.ord_trans(true, true, zero, doubled, next, positive, even_lt_odd)?;
                prefix = odd;
            } else {
                prefix = even;
            }
        }
        let upper = self.constant(prefix);
        self.le_of_lt(zero, upper, positive)
    }

    pub(super) fn positive_order(
        &mut self,
        lo: u128,
        hi: u128,
    ) -> Result<TermHandle, BoundedDenotationError> {
        debug_assert!(lo < hi);
        if lo == 0 {
            return self.zero_less_than_positive(hi);
        }
        let (lh, hh) = (
            self.binary_term(false, lo / 2)?,
            self.binary_term(false, hi / 2)?,
        );
        let ev = if lo / 2 == hi / 2 {
            self.law(CoreLaw::EvenBeforeOdd, &[lh])?
        } else {
            let pre = self.positive_order(lo / 2, hi / 2)?;
            let mut ev = self.law(CoreLaw::OddBeforeNextEven, &[lh, hh, pre])?;
            let (lo_odd, hi_even) = (
                self.binary_term(false, lo / 2 * 2 + 1)?,
                self.binary_term(false, hi / 2 * 2)?,
            );
            if lo & 1 == 0 {
                let p = self.binary_integer(false, lo / 2)?;
                let dp = self.numeral_prefix(NumeralCtor::Double, p)?;
                let dbl = self.constant(dp);
                let first = self.law(CoreLaw::EvenBeforeOdd, &[lh])?;
                ev = self.ord_trans(true, true, dbl, lo_odd, hi_even, first, ev)?;
            }
            if hi & 1 != 0 {
                let last = self.law(CoreLaw::EvenBeforeOdd, &[hh])?;
                let p = self.binary_integer(false, lo / 2)?;
                let c = if lo & 1 == 0 {
                    NumeralCtor::Double
                } else {
                    NumeralCtor::Odd
                };
                let rp = self.numeral_prefix(c, p)?;
                let (lraw, ht) = (self.constant(rp), self.binary_term(false, hi)?);
                ev = self.ord_trans(true, true, lraw, hi_even, ht, ev, last)?;
            }
            ev
        };
        Ok(ev)
    }

    /// Proves `0 < hi` for `hi > 0` by stepping directly through `hi`'s bits
    /// without emitting `Double(0)` or `IdElim` rewrites at every bit.
    pub(super) fn zero_less_than_positive(
        &mut self,
        hi: u128,
    ) -> Result<TermHandle, BoundedDenotationError> {
        debug_assert!(hi > 0);
        let zero_decl = self.numeral_zero()?;
        let zero = self.constant(zero_decl);
        let one = self.binary_integer(false, 1)?;
        let one_term = self.constant(one);
        let zero_lt_one = {
            let ev = self.law(CoreLaw::EvenBeforeOdd, &[zero])?;
            self.rewrite_zero_prefix(NumeralCtor::Double, CoreLaw::DoubleZero, true, one_term, ev)?
        };
        let bits = u128::BITS - hi.leading_zeros();
        let mut prefix = one;
        let mut positive = zero_lt_one;
        for shift in (0..bits - 1).rev() {
            let bit = (hi >> shift) & 1 != 0;
            let previous = self.constant(prefix);
            let even = self.numeral_prefix(NumeralCtor::Double, prefix)?;
            let doubled = self.constant(even);
            let one_lt_even = self.law(CoreLaw::OddBeforeNextEven, &[zero, previous, positive])?;
            positive = self.ord_trans(
                true,
                true,
                zero,
                one_term,
                doubled,
                zero_lt_one,
                one_lt_even,
            )?;
            if bit {
                let odd = self.numeral_prefix(NumeralCtor::Odd, prefix)?;
                let next = self.constant(odd);
                let even_lt_odd = self.law(CoreLaw::EvenBeforeOdd, &[previous])?;
                positive =
                    self.ord_trans(true, true, zero, doubled, next, positive, even_lt_odd)?;
                prefix = odd;
            } else {
                prefix = even;
            }
        }
        Ok(positive)
    }

    pub(super) fn literal_order(
        &mut self,
        lo: IntegerValue,
        hi: IntegerValue,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let ((nl, l), (nu, u)) = (integer_parts(lo), integer_parts(hi));
        if !nl {
            return self.positive_order(l, u);
        }
        if nu || u == 0 {
            let ord = self.positive_order(u, l)?;
            let (pl, pr) = (self.binary_term(false, u)?, self.binary_term(false, l)?);
            let ord = self.law(CoreLaw::NegateOrder, &[pl, pr, ord])?;
            if u != 0 {
                return Ok(ord);
            }
            let left = self.binary_term(true, l)?;
            return self.rewrite_zero_prefix(
                NumeralCtor::Negate,
                CoreLaw::NegateZero,
                false,
                left,
                ord,
            );
        }
        let lv = if l == 1_u128 << 127 {
            i128::MIN
        } else {
            -(l as i128)
        };
        let (first, second) = (
            self.literal_order(IntegerValue::Signed(lv), IntegerValue::Signed(0))?,
            self.positive_order(0, u)?,
        );
        let (lt, z, rt) = (
            self.binary_term(true, l)?,
            self.binary_term(false, 0)?,
            self.binary_term(false, u)?,
        );
        self.ord_trans(true, true, lt, z, rt, first, second)
    }

    pub(super) fn integer_le_numeral(
        &mut self,
        lo: IntegerValue,
        hi: IntegerValue,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let ((nl, lm), (nu, um)) = (integer_parts(lo), integer_parts(hi));
        let (lt, ut) = (self.binary_term(nl, lm)?, self.binary_term(nu, um)?);
        if lo == hi {
            return self.le_refl(lt).map(Some);
        }
        if unbounded_integer(lo) >= unbounded_integer(hi) {
            return Ok(None);
        }
        let s = self.literal_order(lo, hi)?;
        self.le_of_lt(lt, ut, s).map(Some)
    }

    pub(super) fn discreteness_evidence(
        &mut self,
        prem: &Proposition,
        ev: TermHandle,
        goal: &Proposition,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (Proposition::LessOrEqual(l, r), Proposition::LessThan(sl, sr)) = (prem, goal) else {
            return Err(BoundedDenotationError::Unsupported(
                "checked discreteness has integer order endpoints",
            ));
        };
        let (pt, gt) = (self.denote(prem)?, self.denote(goal)?);
        let (
            Some(IntegerRelation::LessOrEqual { left: a, right: b }),
            Some(IntegerRelation::LessThan { left: c, right: d }),
        ) = (self.integer_relation(pt), self.integer_relation(gt))
        else {
            return Err(BoundedDenotationError::Unsupported(
                "checked discreteness denotes in Int",
            ));
        };
        if r == sr {
            let adj = self.literal_adjacent(sl)?;
            self.ord_trans(true, false, c, a, b, adj, ev)
        } else {
            debug_assert_eq!(l, sl);
            let adj = self.literal_adjacent(r)?;
            self.ord_trans(false, true, a, b, d, ev, adj)
        }
    }

    /// Discreteness away from a literal: `n < 9` gives `n <= 8`, and
    /// `3 < n` gives `4 <= n`. The step adds no assumption about `n`: the
    /// difference `d` of the two sides is strictly on one side of zero, and
    /// `DivisorCaseSplit` (every integer is at most -2, -1, 0 or at least 1)
    /// leaves only the cases a unit away from zero, so `d <= -1` or `1 <= d`.
    /// Addition moves the literal back, and a numeral equation names the
    /// adjacent literal. Every law cited is closed, so the proof depends on
    /// the theorem's subjects only through its arguments and abstracts over
    /// them. Any other shape returns `None` and keeps the rule instance.
    pub(super) fn successor_evidence(
        &mut self,
        prem: &Proposition,
        ev: TermHandle,
        goal: &Proposition,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let (Proposition::LessThan(l, r), Proposition::LessOrEqual(bl, br)) = (prem, goal) else {
            return Ok(None);
        };
        let (pt, gt) = (self.denote(prem)?, self.denote(goal)?);
        let (
            Some(IntegerRelation::LessThan { left: a, right: b }),
            Some(IntegerRelation::LessOrEqual { .. }),
        ) = (self.integer_relation(pt), self.integer_relation(gt))
        else {
            return Ok(None);
        };
        let zero = self.integer_numeral(0)?;
        if r == br {
            // `k < x`: `0 < x - k`, so `1 <= x - k`, `1 + k <= x`, `k + 1 <= x`.
            let (Some((_, k)), Some((_, next))) = (l.integer_value(), bl.integer_value()) else {
                return Ok(None);
            };
            let (kn, km) = integer_parts(k);
            let (nn, nm) = integer_parts(next);
            let (kt, nt, one) = (
                self.binary_term(kn, km)?,
                self.binary_term(nn, nm)?,
                self.integer_numeral(1)?,
            );
            let Some(eq) = self.numeral_binary_equation(
                BinaryOp::Add,
                IntegerValue::Unsigned(1),
                k,
                next,
                one,
                kt,
                nt,
            )?
            else {
                return Ok(None);
            };
            let (d, same) = (
                self.binary_terms(BinaryOp::Sub, b, a)?,
                self.binary_terms(BinaryOp::Sub, b, b)?,
            );
            let order = self.law(CoreLaw::SubAntitone, &[b, a, b, ev])?;
            let to_zero = self.law(CoreLaw::SubSelfZero, &[b])?;
            let positive = self.ord_subst(true, true, same, zero, d, to_zero, order)?;
            let Some(unit) = self.unit_from_zero(d, positive, false)? else {
                return Ok(None);
            };
            let moved = self.law(CoreLaw::AddMonotone, &[one, d, a, unit])?;
            let (back, sum) = (
                self.binary_terms(BinaryOp::Add, d, a)?,
                self.binary_terms(BinaryOp::Add, one, a)?,
            );
            let cancel = self.law(CoreLaw::AddCancelSub, &[b, a])?;
            let bound = self.ord_subst(false, false, back, b, sum, cancel, moved)?;
            return self.ord_subst(false, true, sum, nt, b, eq, bound).map(Some);
        }
        if l != bl {
            return Ok(None);
        }
        // `x < k`: `x - k < 0`, so `x - k <= -1`, `x <= -1 + k`, `x <= k - 1`.
        let (Some((_, k)), Some((_, previous))) = (r.integer_value(), br.integer_value()) else {
            return Ok(None);
        };
        let (kn, km) = integer_parts(k);
        let (pn, pm) = integer_parts(previous);
        let (kt, prev_t, minus_one) = (
            self.binary_term(kn, km)?,
            self.binary_term(pn, pm)?,
            self.integer_numeral(-1)?,
        );
        let Some(eq) = self.numeral_binary_equation(
            BinaryOp::Add,
            IntegerValue::Signed(-1),
            k,
            previous,
            minus_one,
            kt,
            prev_t,
        )?
        else {
            return Ok(None);
        };
        let (d, same) = (
            self.binary_terms(BinaryOp::Sub, a, b)?,
            self.binary_terms(BinaryOp::Sub, a, a)?,
        );
        let order = self.law(CoreLaw::SubAntitone, &[a, a, b, ev])?;
        let to_zero = self.law(CoreLaw::SubSelfZero, &[a])?;
        let negative = self.ord_subst(true, false, same, zero, d, to_zero, order)?;
        let Some(unit) = self.unit_from_zero(d, negative, true)? else {
            return Ok(None);
        };
        let moved = self.law(CoreLaw::AddMonotone, &[d, minus_one, b, unit])?;
        let (back, sum) = (
            self.binary_terms(BinaryOp::Add, d, b)?,
            self.binary_terms(BinaryOp::Add, minus_one, b)?,
        );
        let cancel = self.law(CoreLaw::AddCancelSub, &[a, b])?;
        let bound = self.ord_subst(false, true, back, a, sum, cancel, moved)?;
        self.ord_subst(false, false, sum, prev_t, a, eq, bound)
            .map(Some)
    }

    /// From `d < 0` (`negative`) prove `d <= -1`, or from `0 < d` prove
    /// `1 <= d`, by `DivisorCaseSplit` on `d`. The two cases on the wrong
    /// side of zero, and zero itself, contradict the strict premise.
    pub(super) fn unit_from_zero(
        &mut self,
        d: TermHandle,
        strict: TermHandle,
        negative: bool,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        // The case types are read again under the branch binders, so `d`
        // must have no bound variable a binder would capture.
        let lifted = shift(&mut self.arena, d, 0, 1);
        if !self.arena.structurally_equal(lifted, d) {
            return Ok(None);
        }
        let int = self.integer_constant()?;
        let (z, one, m1, m2) = (
            self.integer_numeral(0)?,
            self.integer_numeral(1)?,
            self.integer_numeral(-1)?,
            self.integer_numeral(-2)?,
        );
        let goal = if negative {
            self.order_term(false, d, m1)?
        } else {
            self.order_term(false, one, d)?
        };
        let (cm2, cm1, c0, c1) = (
            self.order_term(false, d, m2)?,
            self.id(int, d, m1),
            self.id(int, d, z),
            self.order_term(false, one, d)?,
        );
        // Each branch binds its case's hypothesis as variable 0.
        let (hyp, held) = (self.var(0), shift(&mut self.arena, strict, 0, 1));
        let Some(m2_m1) =
            self.integer_le_numeral(IntegerValue::Signed(-2), IntegerValue::Signed(-1))?
        else {
            return Ok(None);
        };
        let (m2_z, m1_z, z_one) = (
            self.literal_order(IntegerValue::Signed(-2), IntegerValue::Signed(0))?,
            self.literal_order(IntegerValue::Signed(-1), IntegerValue::Signed(0))?,
            self.literal_order(IntegerValue::Unsigned(0), IntegerValue::Unsigned(1))?,
        );
        // `held` is `d < 0` or `0 < d`; `at` replaces `d` by a literal in it.
        let at = |s: &mut Self, value: TermHandle| -> Result<TermHandle, BoundedDenotationError> {
            if negative {
                s.ord_subst(true, true, d, value, z, hyp, held)
            } else {
                s.ord_subst(true, false, d, value, z, hyp, held)
            }
        };
        let m2_body = if negative {
            self.ord_trans(false, false, d, m2, m1, hyp, m2_m1)?
        } else {
            // `0 < d <= -2 < 0`.
            let below = self.ord_trans(true, false, z, d, m2, held, hyp)?;
            let loop_ = self.ord_trans(true, true, z, m2, z, below, m2_z)?;
            let e = self.irreflexive(z, loop_)?;
            self.empty_elim(goal, e)
        };
        let m1_body = if negative {
            self.le_of_eq(d, m1, hyp)?
        } else {
            // `0 < -1 < 0`.
            let below = at(self, m1)?;
            let loop_ = self.ord_trans(true, true, z, m1, z, below, m1_z)?;
            let e = self.irreflexive(z, loop_)?;
            self.empty_elim(goal, e)
        };
        let z_body = {
            let loop_ = at(self, z)?;
            let e = self.irreflexive(z, loop_)?;
            self.empty_elim(goal, e)
        };
        let one_body = if negative {
            // `1 <= d < 0 < 1`.
            let below = self.ord_trans(false, true, one, d, z, hyp, held)?;
            let loop_ = self.ord_trans(true, true, one, z, one, below, z_one)?;
            let e = self.irreflexive(one, loop_)?;
            self.empty_elim(goal, e)
        } else {
            hyp
        };
        let (m2b, m1b, zb, ob) = (
            self.lam(cm2, m2_body),
            self.lam(cm1, m1_body),
            self.lam(c0, z_body),
            self.lam(c1, one_body),
        );
        let split = self.law(CoreLaw::DivisorCaseSplit, &[d])?;
        let inner = self.tagged_sum(c0, c1);
        let mid = self.tagged_sum(cm1, inner);
        let s0 = self.var(0);
        let (zb2, ob2) = (
            shift(&mut self.arena, zb, 0, 2),
            shift(&mut self.arena, ob, 0, 2),
        );
        let l3 = self.tagged_sum_elim(c0, c1, s0, zb2, ob2, goal);
        let m1_one = self.lam(inner, l3);
        let m1l = shift(&mut self.arena, m1b, 0, 1);
        let l2 = self.tagged_sum_elim(cm1, inner, s0, m1l, m1_one, goal);
        let top_one = self.lam(mid, l2);
        Ok(Some(
            self.tagged_sum_elim(cm2, mid, split, m2b, top_one, goal),
        ))
    }

    pub(super) fn numeral_binary_equation(
        &mut self,
        op: BinaryOp,
        l: IntegerValue,
        r: IntegerValue,
        res: IntegerValue,
        lt: TermHandle,
        rt: TermHandle,
        rest: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        self.numeral_binary_equation_big(
            op,
            unbounded_integer(l),
            unbounded_integer(r),
            unbounded_integer(res),
            lt,
            rt,
            rest,
        )
    }

    pub(super) fn numeral_binary_equation_big(
        &mut self,
        op: BinaryOp,
        l: BigInt,
        r: BigInt,
        res: BigInt,
        lt: TermHandle,
        rt: TermHandle,
        rest: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        if op.eval_big(&l, &r) != res {
            return Ok(None);
        }
        let p = self.interned_keyed(
            |s| &mut s.tables.numeral_equations,
            (op, l, r, res),
            |s| {
                let (int, app) = (s.integer_constant()?, s.binary_terms(op, lt, rt)?);
                Ok(s.id(int, app, rest))
            },
        )?;
        Ok(Some(self.constant(p)))
    }

    pub(super) fn numeral_quotient(
        &mut self,
        ity: IntegerType,
        divd: IntegerValue,
        divr: IntegerValue,
        quot: IntegerValue,
        dt: TermHandle,
        rt: TermHandle,
        qt: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let Some((exact, _)) = unbounded_integer(divd).div_rem(&unbounded_integer(divr)) else {
            return Ok(None);
        };
        if exact != unbounded_integer(quot) {
            return Ok(None);
        }
        let p = self.interned_keyed(
            |s| &mut s.tables.numeral_quotients,
            (ity, divd, divr, quot),
            |s| {
                let (int, app) = (
                    s.integer_constant()?,
                    s.apply_integer_operation(IntegerOperation::exact_divide(ity), dt, Some(rt))?,
                );
                Ok(s.id(int, app, qt))
            },
        )?;
        Ok(Some(self.constant(p)))
    }
}
