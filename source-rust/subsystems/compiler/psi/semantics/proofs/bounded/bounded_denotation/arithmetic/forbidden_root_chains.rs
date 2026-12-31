// Derives `IntegerCorrelatedForbiddenRoots` by splitting on the divisor
// (`<= -2`, `-1`, `0`, `>= 1`), inverting the divisor's affine chain at `0` and
// `-1`, and refuting or bounding the correlated dividend.

use super::*;

// ============================================================================
// Correlated forbidden-root chains
// ============================================================================

#[derive(Clone)]
pub(super) struct ChainStep {
    pub(super) definition: TermHandle, // Equality `current = next op sibling`.
    pub(super) literal: Option<TermHandle>, // Optional equality `sibling = literal_term` when the literal is landed in a local.
    pub(super) op: BinaryOp,
    pub(super) next: TermHandle,
    pub(super) sibling: TermHandle,
    pub(super) literal_term: TermHandle,
    pub(super) literal_value: i128,
    pub(super) expression: TermHandle,
    pub(super) current: TermHandle,
}
pub(super) enum SolveOutcome {
    Refuted(TermHandle),
    Root {
        equality: TermHandle,
        quotient: i128,
        quotient_term: TermHandle,
    },
}

impl Denotation {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn chain_congruence(
        &mut self,
        int: TermHandle,
        operation: BinaryOp,
        fixed: TermHandle,
        fixed_left: bool,
        from: TermHandle,
        to: TermHandle,
        proof: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let op_decl = self.binary_op_position(operation)?;
        Ok(self.cong_binary_decl_side(int, op_decl, fixed_left, fixed, from, to, proof))
    }

    pub(super) fn chain_steps(
        &mut self,
        branch: &CorrelatedAffineBranchWitness,
        integer_type: IntegerType,
        evidence: &[(Proposition, TermHandle)],
        evidence_index: &mut usize,
    ) -> Result<Option<Vec<ChainStep>>, BoundedDenotationError> {
        let mut steps = Vec::with_capacity(branch.steps.len());
        for step in &branch.steps {
            let literal_evidence = if step.literal_axiom.is_some() {
                let Some(literal_entry) = evidence.get(*evidence_index) else {
                    return Ok(None);
                };
                *evidence_index += 1;
                Some(literal_entry)
            } else {
                None
            };
            let Some((definition_proposition, definition_witness)) = evidence.get(*evidence_index)
            else {
                return Ok(None);
            };
            *evidence_index += 1;
            let Some((current, expr)) = definition_proposition.as_equal() else {
                return Ok(None);
            };
            let (binary_op, next, sibling) = if let ScalarTerm::ExactIntegerAdd {
                scalar_type,
                left,
                right,
            } = expr
                && *scalar_type == integer_type
            {
                (BinaryOp::Add, left.as_ref(), right.as_ref())
            } else if let ScalarTerm::ExactIntegerSubtract {
                scalar_type,
                left,
                right,
            } = expr
                && *scalar_type == integer_type
            {
                (BinaryOp::Sub, left.as_ref(), right.as_ref())
            } else if let ScalarTerm::ExactIntegerMultiply {
                scalar_type,
                left,
                right,
            } = expr
                && *scalar_type == integer_type
            {
                (BinaryOp::Mul, left.as_ref(), right.as_ref())
            } else {
                return Ok(None);
            };
            let (current_term, next_term, sibling_term) = (
                self.fixed_scalar_term(current)?,
                self.fixed_scalar_term(next)?,
                self.fixed_scalar_term(sibling)?,
            );
            let expression_term = self.binary_terms(binary_op, next_term, sibling_term)?;
            let Some(definition) = self.directed_prop_eq(
                definition_proposition,
                *definition_witness,
                current_term,
                expression_term,
            )?
            else {
                return Ok(None);
            };
            let (literal_value, literal_term, literal_proof) = match literal_evidence {
                None => {
                    let Some(value) = signed_literal(sibling, integer_type) else {
                        return Ok(None);
                    };
                    (value, sibling_term, None)
                }
                Some((prop, ev)) => {
                    let Proposition::Equal(left_term, right_term) = prop else {
                        return Ok(None);
                    };
                    if left_term != sibling {
                        return Ok(None);
                    }
                    let Some(value) = signed_literal(right_term, integer_type) else {
                        return Ok(None);
                    };
                    let literal_term = self.integer_numeral(value)?;
                    let Some(ev) = self.directed_prop_eq(prop, *ev, sibling_term, literal_term)?
                    else {
                        return Ok(None);
                    };
                    (value, literal_term, Some(ev))
                }
            };
            steps.push(ChainStep {
                definition,
                literal: literal_proof,
                op: binary_op,
                next: next_term,
                sibling: sibling_term,
                literal_term,
                literal_value,
                expression: expression_term,
                current: current_term,
            });
        }
        Ok(Some(steps))
    }

    fn lift_step_in_place(&mut self, step: &mut ChainStep, amount: u32) {
        let mut lift = |handle| shift(&mut self.arena, handle, 0, amount);
        step.definition = lift(step.definition);
        step.literal = step.literal.map(&mut lift);
        step.next = lift(step.next);
        step.sibling = lift(step.sibling);
        step.literal_term = lift(step.literal_term);
        step.expression = lift(step.expression);
        step.current = lift(step.current);
    }

    pub(super) fn solve_divisor(
        &mut self,
        integer_type: IntegerType,
        steps: &[ChainStep],
        target: TermHandle,
        hypothesis: TermHandle,
        mut current_value: i128,
        root: TermHandle,
    ) -> Result<Option<SolveOutcome>, BoundedDenotationError> {
        let (int, mut current_term, mut eq, mut value_term) = (
            self.integer_constant()?,
            target,
            hypothesis,
            self.integer_numeral(current_value)?,
        );
        for step in steps {
            let flipped = self.symmetry(int, current_term, step.expression, step.definition);
            let mut bound_eq =
                self.transitivity(int, step.expression, current_term, value_term, flipped, eq);
            let mut expr = step.expression;
            if let Some(lit) = step.literal {
                let rewritten = self.binary_terms(step.op, step.next, step.literal_term)?;
                let cong = self.chain_congruence(
                    int,
                    step.op,
                    step.next,
                    true,
                    step.sibling,
                    step.literal_term,
                    lit,
                )?;
                let cong_sym = self.symmetry(int, step.expression, rewritten, cong);
                bound_eq = self.transitivity(
                    int,
                    rewritten,
                    step.expression,
                    value_term,
                    cong_sym,
                    bound_eq,
                );
                expr = rewritten;
            }
            match step.op {
                BinaryOp::Add | BinaryOp::Sub => {
                    let (inv_op, inv_law, next_value) = if step.op == BinaryOp::Add {
                        let Some(next_value) = current_value.checked_sub(step.literal_value) else {
                            return Ok(None);
                        };
                        (BinaryOp::Sub, CoreLaw::AddRightInv, next_value)
                    } else {
                        let Some(next_value) = current_value.checked_add(step.literal_value) else {
                            return Ok(None);
                        };
                        (BinaryOp::Add, CoreLaw::SubRightInv, next_value)
                    };
                    let (next_val_t, result_term) = (
                        self.integer_numeral(next_value)?,
                        self.binary_terms(inv_op, value_term, step.literal_term)?,
                    );
                    let inv_eq = self.law(
                        inv_law,
                        &[step.next, step.literal_term, value_term, bound_eq],
                    )?;
                    let Some(eval_eq) = self.numeral_binary_equation(
                        inv_op,
                        IntegerValue::Signed(current_value),
                        IntegerValue::Signed(step.literal_value),
                        IntegerValue::Signed(next_value),
                        value_term,
                        step.literal_term,
                        next_val_t,
                    )?
                    else {
                        return Ok(None);
                    };
                    eq =
                        self.transitivity(int, step.next, result_term, next_val_t, inv_eq, eval_eq);
                    current_value = next_value;
                    value_term = next_val_t;
                }
                BinaryOp::Mul => {
                    if step.literal_value == 0 {
                        return Ok(None);
                    }
                    let Some(quotient_value) = current_value.checked_div(step.literal_value) else {
                        return Ok(None);
                    };
                    let (quot_t, le_pv) = (
                        self.integer_numeral(quotient_value)?,
                        self.le_of_eq(expr, value_term, bound_eq)?,
                    );
                    let sym_bd = self.symmetry(int, expr, value_term, bound_eq);
                    let le_vp = self.le_of_eq(value_term, expr, sym_bd)?;
                    let literal_is_positive = step.literal_value > 0;
                    let Some(literal_sign_evidence) = (if literal_is_positive {
                        self.integer_le_numeral(
                            IntegerValue::Signed(1),
                            IntegerValue::Signed(step.literal_value),
                        )?
                    } else {
                        self.integer_le_numeral(
                            IntegerValue::Signed(step.literal_value),
                            IntegerValue::Signed(-1),
                        )?
                    }) else {
                        return Ok(None);
                    };
                    let quotient_application =
                        self.int_quot_terms(value_term, step.literal_term)?;
                    let (upper_bound_input, lower_bound_input) = if literal_is_positive {
                        (le_pv, le_vp)
                    } else {
                        (le_vp, le_pv)
                    };
                    let upper = self.law(
                        CoreLaw::QuotBound {
                            ty: integer_type,
                            upper: true,
                            positive: literal_is_positive,
                        },
                        &[
                            step.literal_term,
                            value_term,
                            step.next,
                            literal_sign_evidence,
                            upper_bound_input,
                        ],
                    )?;
                    let lower = self.law(
                        CoreLaw::QuotBound {
                            ty: integer_type,
                            upper: false,
                            positive: literal_is_positive,
                        },
                        &[
                            step.literal_term,
                            value_term,
                            step.next,
                            literal_sign_evidence,
                            lower_bound_input,
                        ],
                    )?;
                    let quotient_bound_equality = self.law(
                        CoreLaw::LeAntisym,
                        &[step.next, quotient_application, upper, lower],
                    )?;
                    let Some(numeral_quotient_evidence) = self.numeral_quotient(
                        integer_type,
                        IntegerValue::Signed(current_value),
                        IntegerValue::Signed(step.literal_value),
                        IntegerValue::Signed(quotient_value),
                        value_term,
                        step.literal_term,
                        quot_t,
                    )?
                    else {
                        return Ok(None);
                    };
                    eq = self.transitivity(
                        int,
                        step.next,
                        quotient_application,
                        quot_t,
                        quotient_bound_equality,
                        numeral_quotient_evidence,
                    );
                    if quotient_value.checked_mul(step.literal_value) != Some(current_value) {
                        let Some(product_value) = quotient_value.checked_mul(step.literal_value)
                        else {
                            return Ok(None);
                        };
                        let bound_var = self.var(1);
                        let prod_bound =
                            self.binary_terms(BinaryOp::Mul, bound_var, step.literal_term)?;
                        let body = self.id(int, prod_bound, value_term);
                        let rewritten_eq =
                            self.id_eliminate(int, step.next, quot_t, eq, bound_eq, body);
                        let product_term = self.integer_numeral(product_value)?;
                        let Some(product_eval_eq) = self.numeral_binary_equation(
                            BinaryOp::Mul,
                            IntegerValue::Signed(quotient_value),
                            IntegerValue::Signed(step.literal_value),
                            IntegerValue::Signed(product_value),
                            quot_t,
                            step.literal_term,
                            product_term,
                        )?
                        else {
                            return Ok(None);
                        };
                        let product_app =
                            self.binary_terms(BinaryOp::Mul, quot_t, step.literal_term)?;
                        let sym_rw = self.symmetry(int, product_app, value_term, rewritten_eq);
                        let to_prod = self.transitivity(
                            int,
                            value_term,
                            product_app,
                            product_term,
                            sym_rw,
                            product_eval_eq,
                        );
                        let prod_eq_val = self.symmetry(int, value_term, product_term, to_prod);
                        let (low_val, high_val, left_side) = if product_value < current_value {
                            (product_value, current_value, true)
                        } else {
                            (current_value, product_value, false)
                        };
                        let strict_ord = self.literal_order(
                            IntegerValue::Signed(low_val),
                            IntegerValue::Signed(high_val),
                        )?;
                        let diag = self.ord_subst(
                            true,
                            left_side,
                            product_term,
                            value_term,
                            value_term,
                            prod_eq_val,
                            strict_ord,
                        )?;
                        return Ok(Some(SolveOutcome::Refuted(
                            self.irreflexive(value_term, diag)?,
                        )));
                    }
                    current_value = quotient_value;
                    value_term = quot_t;
                }
            }
            current_term = step.next;
        }
        Ok(self
            .arena
            .structurally_equal(current_term, root)
            .then_some(SolveOutcome::Root {
                equality: eq,
                quotient: current_value,
                quotient_term: value_term,
            }))
    }

    pub(super) fn eval_dividend(
        &mut self,
        steps: &[ChainStep],
        mut eq: TermHandle,
        root: TermHandle,
        mut current_value: i128,
        dividend_term: TermHandle,
    ) -> Result<Option<(i128, TermHandle)>, BoundedDenotationError> {
        let (int, mut inner, mut value_term) = (
            self.integer_constant()?,
            root,
            self.integer_numeral(current_value)?,
        );
        for step in steps {
            let cong =
                self.chain_congruence(int, step.op, step.sibling, false, inner, value_term, eq)?;
            let with_sibling = self.binary_terms(step.op, value_term, step.sibling)?;
            let mut bound_eq = self.transitivity(
                int,
                step.current,
                step.expression,
                with_sibling,
                step.definition,
                cong,
            );
            let mut expr = with_sibling;
            if let Some(lit) = step.literal {
                let lit_cong = self.chain_congruence(
                    int,
                    step.op,
                    value_term,
                    true,
                    step.sibling,
                    step.literal_term,
                    lit,
                )?;
                let with_literal = self.binary_terms(step.op, value_term, step.literal_term)?;
                bound_eq = self.transitivity(
                    int,
                    step.current,
                    with_sibling,
                    with_literal,
                    bound_eq,
                    lit_cong,
                );
                expr = with_literal;
            }
            let Some(eval_val) = step.op.eval_i128(current_value, step.literal_value) else {
                return Ok(None);
            };
            let eval_term = self.integer_numeral(eval_val)?;
            let Some(eval_eq) = self.numeral_binary_equation(
                step.op,
                IntegerValue::Signed(current_value),
                IntegerValue::Signed(step.literal_value),
                IntegerValue::Signed(eval_val),
                value_term,
                step.literal_term,
                eval_term,
            )?
            else {
                return Ok(None);
            };
            eq = self.transitivity(int, step.current, expr, eval_term, bound_eq, eval_eq);
            inner = step.current;
            current_value = eval_val;
            value_term = eval_term;
        }
        Ok(self
            .arena
            .structurally_equal(inner, dividend_term)
            .then_some((current_value, eq)))
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn endpoint_contradiction(
        &mut self,
        below: bool,
        subject: TermHandle,
        value: i128,
        value_term: TermHandle,
        bound_value: i128,
        bound_term: TermHandle,
        bound_ev: TermHandle,
        value_eq: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let transported = self.ord_subst(
            false, !below, subject, value_term, bound_term, value_eq, bound_ev,
        )?;
        let (low_val, high_val) = if below {
            (value, bound_value)
        } else {
            (bound_value, value)
        };
        let strict_ord = self.literal_order(
            IntegerValue::Signed(low_val),
            IntegerValue::Signed(high_val),
        )?;
        let contradiction = if below {
            self.ord_trans(
                false,
                true,
                bound_term,
                value_term,
                bound_term,
                transported,
                strict_ord,
            )?
        } else {
            self.ord_trans(
                true,
                false,
                bound_term,
                value_term,
                bound_term,
                strict_ord,
                transported,
            )?
        };
        self.irreflexive(bound_term, contradiction)
    }

    #[allow(clippy::too_many_arguments)]
    fn refute_out_of_interval_root(
        &mut self,
        target_ty: TermHandle,
        root_t: TermHandle,
        quotient_val: i128,
        quotient_t: TermHandle,
        equality: TermHandle,
        low_val: i128,
        lo_t: TermHandle,
        lo_ev: TermHandle,
        high_val: i128,
        hi_t: TermHandle,
        hi_ev: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let below = quotient_val < low_val;
        let (bound_val, bound_t, bound_ev) = if below {
            (low_val, lo_t, lo_ev)
        } else {
            (high_val, hi_t, hi_ev)
        };
        let empty_proof = self.endpoint_contradiction(
            below,
            root_t,
            quotient_val,
            quotient_t,
            bound_val,
            bound_t,
            bound_ev,
            equality,
        )?;
        Ok(self.empty_eliminate(target_ty, empty_proof))
    }

    pub(super) fn disjunct_3(&mut self, disjunct_index: usize, payload: TermHandle) -> TermHandle {
        match disjunct_index {
            0 => self.pair(self.two_zero, payload),
            1 => {
                let inner_pair = self.pair(self.two_zero, payload);
                self.pair(self.two_one, inner_pair)
            }
            _ => {
                let inner_pair = self.pair(self.two_one, payload);
                self.pair(self.two_one, inner_pair)
            }
        }
    }

    pub(super) fn correlated_forbidden_roots_evidence(
        &mut self,
        witness: &IntegerCorrelatedForbiddenRootWitness,
        checked: &CheckedIntegerCorrelatedForbiddenRoots,
        axiom_ev: &[(Proposition, TermHandle)],
        bound_ev: &[(Proposition, TermHandle)],
        conclusion: &Proposition,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let integer_type = checked.integer_type();
        if integer_type.carrier() != IntegerCarrier::Fixed
            || integer_type.sign() != IntegerSign::Signed
        {
            return Ok(None);
        }
        let (Some(IntegerValue::Signed(min)), Some(IntegerValue::Signed(max))) =
            (integer_type.minimum_value(), integer_type.maximum_value())
        else {
            return Ok(None);
        };
        let Some(min_plus_one) = min.checked_add(1) else {
            return Ok(None);
        };
        let [lo_bound, hi_bound] = bound_ev else {
            return Ok(None);
        };
        let expected_ax_len: usize = [&witness.dividend, &witness.divisor]
            .into_iter()
            .map(|branch| {
                branch.steps.len()
                    + branch
                        .steps
                        .iter()
                        .filter(|step| step.literal_axiom.is_some())
                        .count()
            })
            .sum();
        if axiom_ev.len() != expected_ax_len {
            return Ok(None);
        }
        let (int, root_t, dividend_t, divisor_t, (low_val, high_val)) = (
            self.integer_constant()?,
            self.fixed_scalar_term(checked.root())?,
            self.fixed_scalar_term(checked.dividend())?,
            self.fixed_scalar_term(checked.divisor())?,
            checked.interval(),
        );
        let mut cursor = 0;
        let (Some(mut dividend_steps), Some(mut divisor_steps)) = (
            self.chain_steps(&witness.dividend, integer_type, axiom_ev, &mut cursor)?,
            self.chain_steps(&witness.divisor, integer_type, axiom_ev, &mut cursor)?,
        ) else {
            return Ok(None);
        };
        let chain_valid = |denotation: &Self, steps: &[ChainStep], target_term: TermHandle| {
            !steps.is_empty()
                && denotation.arena.structurally_equal(steps[0].next, root_t)
                && steps.windows(2).all(|pair| {
                    denotation
                        .arena
                        .structurally_equal(pair[0].current, pair[1].next)
                })
                && denotation
                    .arena
                    .structurally_equal(steps.last().expect("nonempty").current, target_term)
        };
        if cursor != axiom_ev.len()
            || !chain_valid(self, &dividend_steps, dividend_t)
            || !chain_valid(self, &divisor_steps, divisor_t)
        {
            return Ok(None);
        }
        let mut check_bound_side = |prop: &Proposition,
                                    bound_value: i128,
                                    root_on_right: bool|
         -> Result<Option<TermHandle>, BoundedDenotationError> {
            let denoted = self.denote(prop)?;
            let Some(IntegerRelation::LessOrEqual { left, right }) = self.integer_relation(denoted)
            else {
                return Ok(None);
            };
            let bound_t = self.integer_numeral(bound_value)?;
            let (endpoint, operand_term) = if root_on_right {
                (left, right)
            } else {
                (right, left)
            };
            Ok((self.arena.structurally_equal(endpoint, bound_t)
                && self.arena.structurally_equal(operand_term, root_t))
            .then_some(bound_t))
        };
        let (Some(lo_t), Some(hi_t)) = (
            check_bound_side(&lo_bound.0, low_val, true)?,
            check_bound_side(&hi_bound.0, high_val, false)?,
        ) else {
            return Ok(None);
        };
        let (zero_t, one_t, neg1_t, neg2_t, min_p1_t) = (
            self.integer_numeral(0)?,
            self.integer_numeral(1)?,
            self.integer_numeral(-1)?,
            self.integer_numeral(-2)?,
            self.integer_numeral(min_plus_one)?,
        );
        let (divr_le_neg2, one_le_divr, dividend_safe, divr_le_neg1) = (
            self.order_term(false, divisor_t, neg2_t)?,
            self.order_term(false, one_t, divisor_t)?,
            self.order_term(false, min_p1_t, dividend_t)?,
            self.order_term(false, divisor_t, neg1_t)?,
        );
        let conj = self.sigma(divr_le_neg1, dividend_safe);
        let rest = self.tagged_sum(one_le_divr, conj);
        let expected = self.tagged_sum(divr_le_neg2, rest);
        let goal = self.denote(conclusion)?;
        if !self.arena.structurally_equal(expected, goal) {
            return Ok(None);
        }
        let (eq_neg1, eq_zero) = (
            self.id(int, divisor_t, neg1_t),
            self.id(int, divisor_t, zero_t),
        );
        divisor_steps.reverse();
        for step in &mut divisor_steps {
            self.lift_step_in_place(step, 1);
        }
        let (lo_ev, hi_ev, hyp) = (
            shift(&mut self.arena, lo_bound.1, 0, 1),
            shift(&mut self.arena, hi_bound.1, 0, 1),
            self.var(0),
        );

        let Some(zero_outcome) =
            self.solve_divisor(integer_type, &divisor_steps, divisor_t, hyp, 0, root_t)?
        else {
            return Ok(None);
        };
        let zero_body = match zero_outcome {
            SolveOutcome::Refuted(empty_proof) => self.empty_eliminate(goal, empty_proof),
            SolveOutcome::Root {
                equality,
                quotient: quotient_val,
                quotient_term: quotient_t,
            } => {
                if quotient_val >= low_val && quotient_val <= high_val {
                    return Ok(None);
                }
                self.refute_out_of_interval_root(
                    goal,
                    root_t,
                    quotient_val,
                    quotient_t,
                    equality,
                    low_val,
                    lo_t,
                    lo_ev,
                    high_val,
                    hi_t,
                    hi_ev,
                )?
            }
        };
        let zero_branch = self.lam(eq_zero, zero_body);
        let Some(neg1_outcome) =
            self.solve_divisor(integer_type, &divisor_steps, divisor_t, hyp, -1, root_t)?
        else {
            return Ok(None);
        };
        let dividend_proof = match neg1_outcome {
            SolveOutcome::Refuted(empty_proof) => self.empty_eliminate(dividend_safe, empty_proof),
            SolveOutcome::Root {
                equality,
                quotient: quotient_val,
                quotient_term: quotient_t,
            } => {
                if quotient_val < low_val || quotient_val > high_val {
                    self.refute_out_of_interval_root(
                        dividend_safe,
                        root_t,
                        quotient_val,
                        quotient_t,
                        equality,
                        low_val,
                        lo_t,
                        lo_ev,
                        high_val,
                        hi_t,
                        hi_ev,
                    )?
                } else {
                    for step in &mut dividend_steps {
                        self.lift_step_in_place(step, 1);
                    }
                    let Some((eval_val, eval_eq)) = self.eval_dividend(
                        &dividend_steps,
                        equality,
                        root_t,
                        quotient_val,
                        dividend_t,
                    )?
                    else {
                        return Ok(None);
                    };
                    if eval_val == min {
                        return Ok(None);
                    }
                    let eval_t = self.integer_numeral(eval_val)?;
                    if eval_val > min && eval_val <= max {
                        let Some(ord) = self.integer_le_numeral(
                            IntegerValue::Signed(min_plus_one),
                            IntegerValue::Signed(eval_val),
                        )?
                        else {
                            return Ok(None);
                        };
                        let sym_eq = self.symmetry(int, dividend_t, eval_t, eval_eq);
                        self.ord_subst(false, false, eval_t, dividend_t, min_p1_t, sym_eq, ord)?
                    } else {
                        let below = eval_val < min;
                        let (ep, mem) =
                            self.carrier_bound(checked.dividend(), below, &integer_type)?;
                        let ep_t = self.fixed_scalar_term(&ep)?;
                        let empty_proof = self.endpoint_contradiction(
                            below,
                            dividend_t,
                            eval_val,
                            eval_t,
                            if below { min } else { max },
                            ep_t,
                            mem,
                            eval_eq,
                        )?;
                        self.empty_eliminate(dividend_safe, empty_proof)
                    }
                }
            }
        };
        let divr_le_neg1_ev = self.le_of_eq(divisor_t, neg1_t, hyp)?;
        let neg1_payload = self.pair(divr_le_neg1_ev, dividend_proof);
        let (neg1_body, neg_body, pos_body) = (
            self.disjunct_3(2, neg1_payload),
            self.disjunct_3(0, hyp),
            self.disjunct_3(1, hyp),
        );
        let (neg1_branch, neg_branch, pos_branch) = (
            self.lam(eq_neg1, neg1_body),
            self.lam(divr_le_neg2, neg_body),
            self.lam(one_le_divr, pos_body),
        );
        let split = self.law(CoreLaw::DivisorCaseSplit, &[divisor_t])?;
        let inner = self.tagged_sum(eq_zero, one_le_divr);
        let mid = self.tagged_sum(eq_neg1, inner);
        let s0 = self.var(0);
        let (zero_br_s2, pos_br_s2) = (
            shift(&mut self.arena, zero_branch, 0, 2),
            shift(&mut self.arena, pos_branch, 0, 2),
        );
        let level_3 = self.tagged_sum_elim(eq_zero, one_le_divr, s0, zero_br_s2, pos_br_s2, goal);
        let neg1_one = self.lam(inner, level_3);
        let neg1_br_s1 = shift(&mut self.arena, neg1_branch, 0, 1);
        let level_2 = self.tagged_sum_elim(eq_neg1, inner, s0, neg1_br_s1, neg1_one, goal);
        let top_one = self.lam(mid, level_2);
        Ok(Some(self.tagged_sum_elim(
            divr_le_neg2,
            mid,
            split,
            neg_branch,
            top_one,
            goal,
        )))
    }
}
