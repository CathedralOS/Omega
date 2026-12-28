// Transport-term normalization and closed arithmetic, division, wrap, bitwise, and
// boolean-conjunction evaluation proofs used by equality transport inside `Denotation`.

use super::transport::{DenseIndexSet, ReplacementTable};
use super::*;

impl Denotation {
    pub(super) fn normalize_transport_term_with_scratch(
        &mut self,
        mut statement: TermHandle,
        rem: &mut u64,
        visited: &mut DenseIndexSet,
        no_redex: &mut DenseIndexSet,
        no_redex_version: &mut u64,
        memo: &mut ReplacementTable,
    ) -> Result<Option<(TermHandle, Vec<Replacement>)>, BoundedDenotationError> {
        let mut reps = Vec::new();
        loop {
            let current_version = self.transport_no_redex_version();
            if current_version != *no_redex_version {
                no_redex.clear();
                *no_redex_version = current_version;
            }
            visited.clear();
            let Some(eq) = self.find_transport_rewrite_with_normal_set(
                statement,
                rem,
                visited,
                no_redex,
                *no_redex_version,
            )?
            else {
                break;
            };
            memo.clear();
            let Some((next, context)) =
                self.replacement_context_memo(statement, eq, 0, rem, memo)?
            else {
                return Ok(None);
            };
            if next == statement {
                break;
            }
            reps.push(Replacement {
                equation: eq,
                context,
            });
            statement = next;
        }
        Ok(Some((statement, reps)))
    }

    pub(super) fn find_transport_rewrite_with_normal_set(
        &mut self,
        term: TermHandle,
        rem: &mut u64,
        visited: &mut DenseIndexSet,
        no_redex: &mut DenseIndexSet,
        start_version: u64,
    ) -> Result<Option<Equation>, BoundedDenotationError> {
        let term_index = term.arena_index();
        if no_redex.contains(term_index) || !visited.insert(term_index) {
            return Ok(None);
        }
        // Closed binary numerals (including wide u4096 literals) contain no
        // reducible subterms; descending into their 4096-deep `Double`/`Odd`
        // spines would exhaust the rewrite budget without finding any redex.
        if self.is_closed_literal(term) {
            no_redex.insert(term_index);
            return Ok(None);
        }
        let Some(next_remaining) = rem.checked_sub(1) else {
            return Ok(None);
        };
        *rem = next_remaining;
        let result =
            self.find_transport_rewrite_inner(term, rem, visited, no_redex, start_version)?;
        if result.is_none() && *rem > 0 && self.transport_no_redex_version() == start_version {
            no_redex.insert(term_index);
        }
        Ok(result)
    }

    fn find_transport_rewrite_inner(
        &mut self,
        term: TermHandle,
        rem: &mut u64,
        visited: &mut DenseIndexSet,
        no_redex: &mut DenseIndexSet,
        start_version: u64,
    ) -> Result<Option<Equation>, BoundedDenotationError> {
        // A substituted float literal is a definition whose body is a
        // pair. The kernel reduces its first projection definitionally, so
        // reflexivity suffices. An open value or a meaning alone cannot fold.
        if let Term::Fst { pair } = *self.arena.get_ref(term)
            && let Term::Constant { declaration, .. } = *self.arena.get_ref(pair)
            && let Some(body) = self
                .declarations
                .get(declaration as usize)
                .and_then(|declaration| declaration.body)
            && let Term::Pair { first, .. } = *self.arena.get_ref(body)
            && self.has_closed_math_value(first)
        {
            let carrier = self.integer_constant()?;
            return Ok(Some(Equation {
                carrier,
                from: term,
                to: first,
                evidence: self.refl(carrier, first),
            }));
        }
        let orig_ref = self.arena.get_ref(term);
        let children_info = Self::term_children(orig_ref);
        let apply_parts = match *orig_ref {
            Term::Apply { function, argument } => Some((function, argument)),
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
            | Term::BoxElim { .. }
            | Term::Constant { .. } => None,
        };
        if let Some((cs, len, _)) = children_info {
            for &child in &cs[..len] {
                if let Some(eq) = self.find_transport_rewrite_with_normal_set(
                    child,
                    rem,
                    visited,
                    no_redex,
                    start_version,
                )? {
                    return Ok(Some(eq));
                }
            }
        }
        let Some((function, argument)) = apply_parts else {
            return Ok(None);
        };
        // Unary exact/widening cast identity: `cast(x) = x`, and closed `int_pow2(k) = 2^k`.
        if let Term::Constant { declaration, .. } = *self.arena.get_ref(function) {
            if let Some(
                &operation @ IntegerOperation::Unary(UnaryOp::Widen(_) | UnaryOp::ExactCast(_), _),
            ) = self.tables.integer_operation_by_decl.get(&declaration)
            {
                let int = self.integer_constant()?;
                let evidence = self.law(CoreLaw::CastId(operation), &[argument])?;
                return Ok(Some(Equation {
                    carrier: int,
                    from: term,
                    to: argument,
                    evidence,
                }));
            }
            if self
                .tables
                .integer_theory
                .pow2_laws()
                .is_some_and(|laws| laws.int_pow2 == declaration)
                && let Some(exp) = self
                    .closed_math_value_ref(argument)
                    .filter(|exponent| !exponent.is_negative())
                    .and_then(BigInt::to_u64)
                && closed_predicates::PredicateBudget::admits_literal_bits(exp as usize + 1)
            {
                let int = self.integer_constant()?;
                let (_, _, evidence) = self.pow2_binary_literal_eq(exp)?;
                let target = self.math_literal(BigInt::from_u64(1).shl_bits(exp as usize))?;
                return Ok(Some(Equation {
                    carrier: int,
                    from: term,
                    to: target,
                    evidence,
                }));
            }
            if self
                .tables
                .integer_theory
                .clamp_laws()
                .is_some_and(|clamp_laws| clamp_laws.int_clamp_nonneg == declaration)
                && let Some(value) = self.closed_math_value_ref(argument).cloned()
                && self.math_literal(value.clone())? == argument
                && let Some((_, target, evidence)) = self.clamp_nonneg_numeral_eq(&value)?
            {
                let int = self.integer_constant()?;
                return Ok(Some(Equation {
                    carrier: int,
                    from: term,
                    to: target,
                    evidence,
                }));
            }
        }
        // Ternary `int_clamp_range` and `int_wrap_range` on closed numerals.
        if let Term::Apply {
            function: f1,
            argument: a1,
        } = *self.arena.get_ref(function)
            && let Term::Apply {
                function: head3,
                argument: a0,
            } = *self.arena.get_ref(f1)
            && let Term::Constant { declaration, .. } = *self.arena.get_ref(head3)
        {
            if self
                .tables
                .integer_theory
                .clamp_laws()
                .is_some_and(|clamp_laws| clamp_laws.int_clamp_range == declaration)
                && let (Some(lo_ref), Some(hi_ref), Some(x_ref)) = (
                    self.closed_math_value_ref(a0),
                    self.closed_math_value_ref(a1),
                    self.closed_math_value_ref(argument),
                )
            {
                let (low_val, high_val, input_val) =
                    (lo_ref.clone(), hi_ref.clone(), x_ref.clone());
                if self.math_literal(low_val.clone())? == a0
                    && self.math_literal(high_val.clone())? == a1
                    && self.math_literal(input_val.clone())? == argument
                    && let Some((_, target, evidence)) =
                        self.clamp_range_numeral_eq(&low_val, &high_val, &input_val)?
                {
                    let int = self.integer_constant()?;
                    return Ok(Some(Equation {
                        carrier: int,
                        from: term,
                        to: target,
                        evidence,
                    }));
                }
            }
            if self
                .tables
                .integer_theory
                .div_ops()
                .is_some_and(|div_ops| div_ops.int_wrap_range == declaration)
                && let (Some(lo_ref), Some(mv_ref), Some(x_ref)) = (
                    self.closed_math_value_ref(a0),
                    self.closed_math_value_ref(a1),
                    self.closed_math_value_ref(argument),
                )
            {
                let (low_val, mv, input_val) = (lo_ref.clone(), mv_ref.clone(), x_ref.clone());
                if self.math_literal(low_val.clone())? == a0
                    && self.math_literal(mv.clone())? == a1
                    && self.math_literal(input_val.clone())? == argument
                    && let Some((_, target, evidence)) =
                        self.wrap_range_numeral_eq(&low_val, &mv, &input_val)?
                {
                    let int = self.integer_constant()?;
                    return Ok(Some(Equation {
                        carrier: int,
                        from: term,
                        to: target,
                        evidence,
                    }));
                }
                // Closed `int_wrap_range lo modulus x = x` when `lo <= x < lo + modulus`.
                if !mv.is_negative() && !mv.is_zero() && low_val <= input_val {
                    let hi_v = low_val.add(&mv);
                    if input_val < hi_v
                        && let Some(evidence) = self.prove_closed_int_wrap_range_id(
                            &low_val, &mv, &input_val, a0, a1, argument,
                        )?
                    {
                        let int = self.integer_constant()?;
                        return Ok(Some(Equation {
                            carrier: int,
                            from: term,
                            to: argument,
                            evidence,
                        }));
                    }
                }
            }
        }
        let Term::Apply {
            function: head,
            argument: left,
        } = *self.arena.get_ref(function)
        else {
            return Ok(None);
        };
        let Term::Constant { declaration, .. } = *self.arena.get_ref(head) else {
            return Ok(None);
        };
        let right = argument;
        // Symmetric IEEE-754 equality (`eq(a, b) = eq(b, a)`): orient operands
        // by arena index so comparisons whose operands swapped under
        // value-equality canonicalization meet at the same term.
        if let Some(format) = self.ieee_equal_comparison_format(declaration)
            && left.arena_index() > right.arena_index()
        {
            let swapped = self.arena.apply_arguments(head, &[right, left]);
            let evidence = self.ieee_equal_symmetry(format, left, right)?;
            return Ok(Some(Equation {
                carrier: self.two,
                from: term,
                to: swapped,
                evidence,
            }));
        }
        // Binary arithmetic operations (`+`, `-`, `*`): closed numeral folding and zero/one identities.
        let binary_operation = if self.tables.binary_ops[0] == Some(declaration) {
            Some(BinaryOp::Add)
        } else if self.tables.binary_ops[1] == Some(declaration) {
            Some(BinaryOp::Sub)
        } else if self.tables.binary_ops[2] == Some(declaration) {
            Some(BinaryOp::Mul)
        } else {
            None
        };
        if let Some(binary_operation) = binary_operation {
            let (left_is_zero, left_is_one, right_is_some, right_is_zero, both_values) = {
                let lv = self.closed_math_value_ref(left);
                let rv = self.closed_math_value_ref(right);
                let both = match (lv, rv) {
                    (Some(left_val), Some(right_val)) => {
                        let result_val = binary_operation.eval_big(left_val, right_val);
                        Some((left_val.clone(), right_val.clone(), result_val))
                    }
                    _ => None,
                };
                (
                    lv.is_some_and(BigInt::is_zero),
                    lv.is_some_and(|value| value.to_u64() == Some(1)),
                    rv.is_some(),
                    rv.is_some_and(BigInt::is_zero),
                    both,
                )
            };
            if let Some((left_value, right_value, result_value)) = both_values {
                let result_term = self.math_literal(result_value.clone())?;
                if let Some(evidence) = self.derive_closed_binary_eq(
                    binary_operation,
                    &left_value,
                    &right_value,
                    &result_value,
                    left,
                    right,
                    result_term,
                )? {
                    let integer_carrier = self.integer_constant()?;
                    return Ok(Some(Equation {
                        carrier: integer_carrier,
                        from: term,
                        to: result_term,
                        evidence,
                    }));
                }
            }
            if binary_operation == BinaryOp::Add && right_is_zero {
                let integer_carrier = self.integer_constant()?;
                let (_, order) = self.ensure_integer_order_laws()?;
                let lemma_fn = self.constant(order.int_add_zero_right);
                let evidence = self.app(lemma_fn, left);
                return Ok(Some(Equation {
                    carrier: integer_carrier,
                    from: term,
                    to: left,
                    evidence,
                }));
            }
            if binary_operation == BinaryOp::Add && left_is_zero {
                let integer_carrier = self.integer_constant()?;
                let (_, order) = self.ensure_integer_order_laws()?;
                let lemma_fn = self.constant(order.int_add_zero_left);
                let evidence = self.app(lemma_fn, right);
                return Ok(Some(Equation {
                    carrier: integer_carrier,
                    from: term,
                    to: right,
                    evidence,
                }));
            }
            // Reassociate `(x + c1) + c2` to `x + (c1 + c2)` when both offsets
            // are closed numerals, so the next rewrite step folds `c1 + c2`
            // (and drops `+ 0` if they cancel) without falling back to an
            // unbound primitive decision assumption on `x`.
            if binary_operation == BinaryOp::Add
                && right_is_some
                && let Term::Apply {
                    function: inner_application,
                    argument: inner_right,
                } = *self.arena.get_ref(left)
                && let Term::Apply {
                    function: inner_head,
                    argument: inner_left,
                } = *self.arena.get_ref(inner_application)
                && matches!(
                    *self.arena.get_ref(inner_head),
                    Term::Constant { declaration: inner_declaration, .. } if inner_declaration == declaration
                )
                && self.has_closed_math_value(inner_right)
            {
                let integer_carrier = self.integer_constant()?;
                let (_, order) = self.ensure_integer_order_laws()?;
                let assoc = self.constant(order.int_add_assoc);
                let evidence = self
                    .arena
                    .apply_arguments(assoc, &[inner_left, inner_right, right]);
                let reassociated_sum = self.arena.apply_binary(head, inner_right, right);
                let to = self.arena.apply_binary(head, inner_left, reassociated_sum);
                return Ok(Some(Equation {
                    carrier: integer_carrier,
                    from: term,
                    to,
                    evidence,
                }));
            }
            if binary_operation == BinaryOp::Sub && right_is_zero {
                let integer_carrier = self.integer_constant()?;
                let (_, order) = self.ensure_integer_order_laws()?;
                let lemma_fn = self.constant(order.int_sub_zero);
                let evidence = self.app(lemma_fn, left);
                return Ok(Some(Equation {
                    carrier: integer_carrier,
                    from: term,
                    to: left,
                    evidence,
                }));
            }
            if binary_operation == BinaryOp::Mul
                && left_is_one
                && self.tables.integer_theory.pow2_laws().is_some_and(|laws| {
                    matches!(
                        *self.arena.get_ref(right),
                        Term::Apply { function: lemma_fn, .. }
                            if matches!(*self.arena.get_ref(lemma_fn), Term::Constant { declaration: inner_declaration, .. } if inner_declaration == laws.int_pow2)
                    )
                })
            {
                let integer_carrier = self.integer_constant()?;
                let (_, _, mul) = self.ensure_integer_mul_laws()?;
                let lemma_fn = self.constant(mul.int_mul_one_left);
                let evidence = self.app(lemma_fn, right);
                return Ok(Some(Equation {
                    carrier: integer_carrier,
                    from: term,
                    to: right,
                    evidence,
                }));
            }
            return Ok(None);
        }
        // Closed mathematical division, remainder, and floor division (`int_quot`, `int_rem`, `int_floor_div`).
        if let Some(div_ops) = self.tables.integer_theory.div_ops()
            && (declaration == div_ops.int_quot
                || declaration == div_ops.int_rem
                || declaration == div_ops.int_floor_div)
            && let Some((lv, rv)) = self
                .closed_math_value_ref(left)
                .zip(self.closed_math_value_ref(right))
                .filter(|(_, right_val)| !right_val.is_zero())
                .map(|(left_val, right_val)| (left_val.clone(), right_val.clone()))
        {
            let int = self.integer_constant()?;
            if declaration == div_ops.int_quot {
                if let Some((_, res_t, evidence)) =
                    self.prove_closed_int_quot(&lv, &rv, left, right)?
                {
                    return Ok(Some(Equation {
                        carrier: int,
                        from: term,
                        to: res_t,
                        evidence,
                    }));
                }
            } else if declaration == div_ops.int_rem {
                if let Some((_, res_t, evidence)) =
                    self.prove_closed_int_rem(&lv, &rv, left, right)?
                {
                    return Ok(Some(Equation {
                        carrier: int,
                        from: term,
                        to: res_t,
                        evidence,
                    }));
                }
            } else if !rv.is_negative()
                && let Some((_, res_t, evidence)) =
                    self.prove_closed_int_floor_div(&lv, &rv, left, right)?
            {
                return Ok(Some(Equation {
                    carrier: int,
                    from: term,
                    to: res_t,
                    evidence,
                }));
            }
        }
        // Closed nonnegative bitwise AND and OR (`int_and`, `int_or`).
        if let Some(bw_ops) = self.tables.integer_theory.bitwise_ops()
            && (declaration == bw_ops.int_and || declaration == bw_ops.int_or)
            && let Some((lu, ru)) = self
                .closed_math_value_ref(left)
                .filter(|value| !value.is_negative())
                .and_then(BigInt::to_u128)
                .zip(
                    self.closed_math_value_ref(right)
                        .filter(|value| !value.is_negative())
                        .and_then(BigInt::to_u128),
                )
        {
            let is_and = declaration == bw_ops.int_and;
            let int = self.integer_constant()?;
            if let Some((res_t, evidence)) =
                self.prove_closed_nonneg_bitwise(is_and, lu, ru, left, right)?
            {
                return Ok(Some(Equation {
                    carrier: int,
                    from: term,
                    to: res_t,
                    evidence,
                }));
            }
        }
        // Exact integer div/rem/shl correspondence to mathematical operations.
        if let Some(&operation) = self.tables.integer_operation_by_decl.get(&declaration) {
            let int = self.integer_constant()?;
            let target = match operation {
                IntegerOperation::Arith(ArithPolicy::Exact, ArithKind::Div, _) => {
                    Some(self.int_quot_terms(left, right)?)
                }
                IntegerOperation::Arith(
                    ArithPolicy::Wrapping | ArithPolicy::Saturating,
                    ArithKind::Div,
                    ty,
                ) if ty.sign() == semantic_vocabulary::IntegerSign::Unsigned => {
                    Some(self.int_quot_terms(left, right)?)
                }
                IntegerOperation::Arith(
                    ArithPolicy::Exact | ArithPolicy::Wrapping | ArithPolicy::Saturating,
                    ArithKind::Rem,
                    _,
                ) => Some(self.int_rem_terms(left, right)?),
                IntegerOperation::Shift(ShiftOp::ExactShl, _, _) => {
                    let pow = self.pow2_term(right)?;
                    Some(self.binary_terms(BinaryOp::Mul, left, pow)?)
                }
                #[cfg(test)]
                IntegerOperation::TypedEqual(_) | IntegerOperation::MathQuot => None,
                IntegerOperation::TypedValue(_)
                | IntegerOperation::MathematicalValue(_)
                | IntegerOperation::Unary(..)
                | IntegerOperation::Bitwise(..)
                | IntegerOperation::Shift(..)
                | IntegerOperation::Arith(..) => None,
            };
            if let Some(target) = target {
                let evidence = self.law(CoreLaw::ExactOperationId(operation), &[left, right])?;
                return Ok(Some(Equation {
                    carrier: int,
                    from: term,
                    to: target,
                    evidence,
                }));
            }
            if let (Some(lv), Some(rv)) =
                (self.closed_math_value(left), self.closed_math_value(right))
                && let Some(result_val) = closed_opaque_binary_op_value(operation, lv, rv)
            {
                let target = self.math_literal(result_val)?;
                let eq = self.id(int, term, target);
                let evidence = self.decision(eq)?;
                return Ok(Some(Equation {
                    carrier: int,
                    from: term,
                    to: target,
                    evidence,
                }));
            }
        }
        // Reflexive and closed decidable integer comparisons (`int_le_bool`, `int_lt_bool`, `int_eq_bool`).
        if let Some(ops) = self.tables.integer_theory.compare_ops()
            && (declaration == ops.int_le_bool
                || declaration == ops.int_lt_bool
                || declaration == ops.int_eq_bool)
        {
            if self.arena.structurally_equal(left, right) {
                let (expected, evidence) = if declaration == ops.int_eq_bool {
                    let lemma = self.constant(ops.int_eq_bool_refl);
                    (self.two_one, self.app(lemma, left))
                } else if declaration == ops.int_le_bool {
                    let (_, _, _, cmp) = self.integer_compare_laws()?;
                    let le = self.le_refl(left)?;
                    let lemma = self.constant(cmp.int_le_to_le_bool_true);
                    (
                        self.two_one,
                        self.arena.apply_arguments(lemma, &[left, right, le]),
                    )
                } else {
                    let (_, _, _, cmp) = self.integer_compare_laws()?;
                    let le = self.le_refl(left)?;
                    let lemma = self.constant(cmp.int_le_to_lt_bool_false);
                    (
                        self.two_zero,
                        self.arena.apply_arguments(lemma, &[left, right, le]),
                    )
                };
                return Ok(Some(Equation {
                    carrier: self.two,
                    from: term,
                    to: expected,
                    evidence,
                }));
            }
            if let Some((left_value, right_value)) = self
                .closed_math_value_ref(left)
                .zip(self.closed_math_value_ref(right))
                .map(|(lv, rv)| (lv.clone(), rv.clone()))
            {
                let ord = left_value.cmp(&right_value);
                let int = self.integer_constant()?;
                let (expected, evidence) = if declaration == ops.int_eq_bool {
                    if ord == std::cmp::Ordering::Equal {
                        let eq = self.refl(int, left);
                        let lemma = self.constant(ops.int_eq_to_eq_bool_true);
                        (
                            self.two_one,
                            self.arena.apply_arguments(lemma, &[left, right, eq]),
                        )
                    } else {
                        let (_, _, _, cmp) = self.integer_compare_laws()?;
                        let ne = if ord == std::cmp::Ordering::Less {
                            let Some(lt) = self.big_lt_numeral(&left_value, &right_value)? else {
                                return Ok(None);
                            };
                            self.pair(self.two_zero, lt)
                        } else {
                            let Some(gt) = self.big_lt_numeral(&right_value, &left_value)? else {
                                return Ok(None);
                            };
                            self.pair(self.two_one, gt)
                        };
                        let lemma = self.constant(cmp.int_ne_to_eq_bool_false);
                        (
                            self.two_zero,
                            self.arena.apply_arguments(lemma, &[left, right, ne]),
                        )
                    }
                } else if declaration == ops.int_lt_bool {
                    let (_, _, _, cmp) = self.integer_compare_laws()?;
                    if ord == std::cmp::Ordering::Less {
                        let Some(lt) = self.big_lt_numeral(&left_value, &right_value)? else {
                            return Ok(None);
                        };
                        let lemma = self.constant(cmp.int_lt_to_lt_bool_true);
                        (
                            self.two_one,
                            self.arena.apply_arguments(lemma, &[left, right, lt]),
                        )
                    } else {
                        let le = if ord == std::cmp::Ordering::Equal {
                            self.le_refl(right)?
                        } else {
                            let Some(gt) = self.big_lt_numeral(&right_value, &left_value)? else {
                                return Ok(None);
                            };
                            self.le_of_lt(right, left, gt)?
                        };
                        let lemma = self.constant(cmp.int_le_to_lt_bool_false);
                        (
                            self.two_zero,
                            self.arena.apply_arguments(lemma, &[left, right, le]),
                        )
                    }
                } else {
                    let (_, _, _, cmp) = self.integer_compare_laws()?;
                    if ord != std::cmp::Ordering::Greater {
                        let le = if ord == std::cmp::Ordering::Equal {
                            self.le_refl(left)?
                        } else {
                            let Some(lt) = self.big_lt_numeral(&left_value, &right_value)? else {
                                return Ok(None);
                            };
                            self.le_of_lt(left, right, lt)?
                        };
                        let lemma = self.constant(cmp.int_le_to_le_bool_true);
                        (
                            self.two_one,
                            self.arena.apply_arguments(lemma, &[left, right, le]),
                        )
                    } else {
                        let Some(gt) = self.big_lt_numeral(&right_value, &left_value)? else {
                            return Ok(None);
                        };
                        let lemma = self.constant(cmp.int_lt_to_le_bool_false);
                        (
                            self.two_zero,
                            self.arena.apply_arguments(lemma, &[left, right, gt]),
                        )
                    }
                };
                return Ok(Some(Equation {
                    carrier: self.two,
                    from: term,
                    to: expected,
                    evidence,
                }));
            }
        }
        Ok(None)
    }

    pub(super) fn closed_literal_order(
        &mut self,
        strict: bool,
        a: &BigInt,
        b: &BigInt,
        a_t: TermHandle,
        b_t: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        if !strict && a == b {
            return Ok(Some(self.le_refl(a_t)?));
        }
        if a >= b {
            return Ok(None);
        }
        let Some(lt) = self.big_lt_numeral(a, b)? else {
            return Ok(None);
        };
        Ok(Some(if strict {
            lt
        } else {
            self.le_of_lt(a_t, b_t, lt)?
        }))
    }

    pub(super) fn int_and_parts(&self, term: TermHandle) -> Option<(TermHandle, TermHandle)> {
        let bw_ops = self.tables.integer_theory.bitwise_ops()?;
        let Term::Apply {
            function,
            argument: right,
        } = *self.arena.get_ref(term)
        else {
            return None;
        };
        let Term::Apply {
            function: head,
            argument: left,
        } = *self.arena.get_ref(function)
        else {
            return None;
        };
        let Term::Constant { declaration, .. } = *self.arena.get_ref(head) else {
            return None;
        };
        (declaration == bw_ops.int_and).then_some((left, right))
    }

    /// Discharge `int_and(x, c) <= r` (or `< r`) when `0 <= c <= r` (`c < r`) and
    /// `l <= int_and(x, c)` (or `<`) when `l <= 0` (`l < 0`) and `0 <= c`,
    /// commuting `int_and(c, x)` via `int_and_comm` when the nonnegative mask is on the left.
    pub(super) fn bitwise_and_closed_bound_inhabitant(
        &mut self,
        strict: bool,
        l: TermHandle,
        r: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        if let (Some((al, ar)), Some(rv)) = (self.int_and_parts(l), self.closed_math_value(r)) {
            let mask_side = if let Some(cv) = self.closed_math_value(ar)
                && !cv.is_negative()
            {
                Some((false, al, ar, cv))
            } else if let Some(cv) = self.closed_math_value(al)
                && !cv.is_negative()
            {
                Some((true, ar, al, cv))
            } else {
                None
            };
            if let Some((commuted, other, mask_t, mask_v)) = mask_side
                && let Some(mask_rel_r) =
                    self.closed_literal_order(strict, &mask_v, &rv, mask_t, r)?
            {
                let (core, _, _, _, _, bw_laws) = self.integer_bitwise_laws()?;
                let zero_big = BigInt::from_u64(0);
                let zero_t = self.math_literal(zero_big.clone())?;
                let Some(zero_le_mask) =
                    self.closed_literal_order(false, &zero_big, &mask_v, zero_t, mask_t)?
                else {
                    return Ok(None);
                };
                let le_head = self.constant(bw_laws.int_and_le_right_any_left);
                let mut and_le_mask = self
                    .arena
                    .apply_arguments(le_head, &[other, mask_t, zero_le_mask]);
                if commuted {
                    let int = self.constant(core.int);
                    let comm_head = self.constant(bw_laws.int_and_comm);
                    let comm_eq = self.arena.apply_binary(comm_head, mask_t, other);
                    let swapped = self.int_and_terms(other, mask_t)?;
                    let sym_eq = self.symmetry(int, l, swapped, comm_eq);
                    and_le_mask =
                        self.ord_subst(false, true, swapped, l, mask_t, sym_eq, and_le_mask)?;
                }
                return self
                    .ord_trans(false, strict, l, mask_t, r, and_le_mask, mask_rel_r)
                    .map(Some);
            }
        }
        if let (Some(lv), Some((al, ar))) = (self.closed_math_value(l), self.int_and_parts(r)) {
            let mask_side = if let Some(cv) = self.closed_math_value(ar)
                && !cv.is_negative()
            {
                Some((false, al, ar, cv))
            } else if let Some(cv) = self.closed_math_value(al)
                && !cv.is_negative()
            {
                Some((true, ar, al, cv))
            } else {
                None
            };
            if let Some((commuted, other, mask_t, mask_v)) = mask_side {
                let zero_big = BigInt::from_u64(0);
                let zero_t = self.math_literal(zero_big.clone())?;
                if let Some(l_rel_zero) =
                    self.closed_literal_order(strict, &lv, &zero_big, l, zero_t)?
                {
                    let (core, _, _, _, _, bw_laws) = self.integer_bitwise_laws()?;
                    let Some(zero_le_mask) =
                        self.closed_literal_order(false, &zero_big, &mask_v, zero_t, mask_t)?
                    else {
                        return Ok(None);
                    };
                    let nn_head = self.constant(bw_laws.int_and_nonneg_any_left);
                    let mut zero_le_and = self
                        .arena
                        .apply_arguments(nn_head, &[other, mask_t, zero_le_mask]);
                    if commuted {
                        let int = self.constant(core.int);
                        let comm_head = self.constant(bw_laws.int_and_comm);
                        let comm_eq = self.arena.apply_binary(comm_head, mask_t, other);
                        let swapped = self.int_and_terms(other, mask_t)?;
                        let sym_eq = self.symmetry(int, r, swapped, comm_eq);
                        zero_le_and =
                            self.ord_subst(false, false, swapped, r, zero_t, sym_eq, zero_le_and)?;
                    }
                    return self
                        .ord_trans(strict, false, l, zero_t, r, l_rel_zero, zero_le_and)
                        .map(Some);
                }
            }
        }
        Ok(None)
    }

    /// Derive `Id Int (op a_t b_t) res_t` in the kernel via `rem_eval_*_big`
    /// whenever all three values fit within literal-bit budget and match their
    /// canonical `math_literal` definitions, falling back to
    /// `numeral_binary_equation_big` only for opaque oversized closed values.
    pub(in crate::bounded_denotation) fn derive_closed_binary_eq(
        &mut self,
        operation: BinaryOp,
        l: &BigInt,
        r: &BigInt,
        res: &BigInt,
        lt: TermHandle,
        rt: TermHandle,
        rest: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        if operation.eval_big(l, r) != *res {
            return Ok(None);
        }
        if closed_predicates::PredicateBudget::admits_literal_bits(l.bit_length())
            && closed_predicates::PredicateBudget::admits_literal_bits(r.bit_length())
            && closed_predicates::PredicateBudget::admits_literal_bits(res.bit_length())
            && self.math_literal(l.clone())? == lt
            && self.math_literal(r.clone())? == rt
            && self.math_literal(res.clone())? == rest
        {
            match operation {
                BinaryOp::Add if l.is_zero() => {
                    let (_, order) = self.ensure_integer_order_laws()?;
                    let head = self.constant(order.int_add_zero_left);
                    return Ok(Some(self.app(head, rt)));
                }
                BinaryOp::Add if r.is_zero() => {
                    let (_, order) = self.ensure_integer_order_laws()?;
                    let head = self.constant(order.int_add_zero_right);
                    return Ok(Some(self.app(head, lt)));
                }
                BinaryOp::Sub if r.is_zero() => {
                    let (_, order) = self.ensure_integer_order_laws()?;
                    let head = self.constant(order.int_sub_zero);
                    return Ok(Some(self.app(head, lt)));
                }
                BinaryOp::Sub if l == r => {
                    let (_, order) = self.ensure_integer_order_laws()?;
                    let head = self.constant(order.int_sub_self_zero);
                    return Ok(Some(self.app(head, lt)));
                }
                BinaryOp::Mul if l.to_u64() == Some(1) => {
                    let (_, _, mul) = self.ensure_integer_mul_laws()?;
                    let head = self.constant(mul.int_mul_one_left);
                    return Ok(Some(self.app(head, rt)));
                }
                BinaryOp::Mul if l.to_u64() == Some(2) && !r.is_negative() && !r.is_zero() => {
                    let (_, _, ev) = self.double_pow_mul_eq_applied(1, rt)?;
                    return Ok(Some(ev));
                }
                BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul => {}
            }
            let ev = match operation {
                BinaryOp::Add => self.rem_eval_add_big(l, r)?,
                BinaryOp::Sub => self.rem_eval_sub_big(l, r)?,
                BinaryOp::Mul => self.rem_eval_mul_big(l, r)?,
            };
            return Ok(Some(ev));
        }
        self.numeral_binary_equation_big(operation, l.clone(), r.clone(), res.clone(), lt, rt, rest)
    }

    pub(super) fn prove_closed_mul_term_eq(
        &mut self,
        a: &BigInt,
        b: &BigInt,
        a_t: TermHandle,
        b_t: TermHandle,
    ) -> Result<Option<(BigInt, TermHandle, TermHandle, TermHandle)>, BoundedDenotationError> {
        let prod = a.mul(b);
        if !closed_predicates::PredicateBudget::admits_literal_bits(prod.bit_length()) {
            return Ok(None);
        }
        let prod_t = self.math_literal(prod.clone())?;
        let mul_t = self.binary_terms(BinaryOp::Mul, a_t, b_t)?;
        let Some(eq) =
            self.derive_closed_binary_eq(BinaryOp::Mul, a, b, &prod, a_t, b_t, prod_t)?
        else {
            return Ok(None);
        };
        Ok(Some((prod, prod_t, mul_t, eq)))
    }

    pub(super) fn prove_closed_step_mul_eq(
        &mut self,
        add: bool,
        q: &BigInt,
        b: &BigInt,
        q_t: TermHandle,
        b_t: TermHandle,
    ) -> Result<Option<(BigInt, TermHandle, TermHandle, TermHandle)>, BoundedDenotationError> {
        let one_big = BigInt::from_u64(1);
        let step_v = if add {
            q.add(&one_big)
        } else {
            q.sub(&one_big)
        };
        if !closed_predicates::PredicateBudget::admits_literal_bits(step_v.bit_length()) {
            return Ok(None);
        }
        let one_t = self.math_literal(one_big.clone())?;
        let step_t = self.math_literal(step_v.clone())?;
        let step_op = if add { BinaryOp::Add } else { BinaryOp::Sub };
        let step_expression = self.binary_terms(step_op, q_t, one_t)?;
        let Some(eq_step) =
            self.derive_closed_binary_eq(step_op, q, &one_big, &step_v, q_t, one_t, step_t)?
        else {
            return Ok(None);
        };
        let Some((prod, prod_t, step_b_t, eq_mul)) =
            self.prove_closed_mul_term_eq(&step_v, b, step_t, b_t)?
        else {
            return Ok(None);
        };
        let int = self.integer_constant()?;
        let mul_pos = self.binary_op_position(BinaryOp::Mul)?;
        let mul_head = self.constant(mul_pos);
        let expression_b_t = self.binary_terms(BinaryOp::Mul, step_expression, b_t)?;
        let eq_b_refl = self.refl(int, b_t);
        let (_, eq_cong) = self.source_binary_congruence(
            int,
            mul_head,
            expression_b_t,
            step_expression,
            b_t,
            step_t,
            eq_step,
            b_t,
            eq_b_refl,
        )?;
        let full_eq = self.transitivity(int, expression_b_t, step_b_t, prod_t, eq_cong, eq_mul);
        Ok(Some((prod, prod_t, expression_b_t, full_eq)))
    }

    /// Derive `Id Int (int_quot a_t b_t) q_t` from checked `IntegerDivLaws` bounds and `int_le_antisym`.
    pub(super) fn prove_closed_int_quot(
        &mut self,
        a: &BigInt,
        b: &BigInt,
        a_t: TermHandle,
        b_t: TermHandle,
    ) -> Result<Option<(BigInt, TermHandle, TermHandle)>, BoundedDenotationError> {
        let Some((quotient, _)) = a.div_rem(b) else {
            return Ok(None);
        };
        if !closed_predicates::PredicateBudget::admits_literal_bits(quotient.bit_length()) {
            return Ok(None);
        }
        let (core, order, _, _, div_laws) = self.integer_div_laws()?;
        let int = self.constant(core.int);
        let q_t = self.math_literal(quotient.clone())?;
        let quot_t = self.int_quot_terms(a_t, b_t)?;

        let (le_upper, le_lower) = if !b.is_negative() {
            let one_big = BigInt::from_u64(1);
            let one_t = self.math_literal(one_big.clone())?;
            let Some(one_le_b) = self.closed_literal_order(false, &one_big, b, one_t, b_t)? else {
                return Ok(None);
            };
            let le_upper = if !a.is_negative() && !a.is_zero() {
                let zero_big = BigInt::from_u64(0);
                let zero_t = self.math_literal(zero_big.clone())?;
                let Some(zero_le_q) =
                    self.closed_literal_order(false, &zero_big, &quotient, zero_t, q_t)?
                else {
                    return Ok(None);
                };
                let Some((prod, prod_t, expr_t, eq_expr)) =
                    self.prove_closed_step_mul_eq(true, &quotient, b, q_t, b_t)?
                else {
                    return Ok(None);
                };
                let Some(a_lt_prod) = self.closed_literal_order(true, a, &prod, a_t, prod_t)?
                else {
                    return Ok(None);
                };
                let reversed_equality = self.symmetry(int, expr_t, prod_t, eq_expr);
                let a_lt_expression = self.ord_subst(
                    true,
                    false,
                    prod_t,
                    expr_t,
                    a_t,
                    reversed_equality,
                    a_lt_prod,
                )?;
                let head = self.constant(div_laws.int_quot_bound_pos_upper_strict);
                self.arena
                    .apply_arguments(head, &[b_t, a_t, q_t, zero_le_q, one_le_b, a_lt_expression])
            } else {
                let Some((prod, prod_t, mul_t, eq_mul)) =
                    self.prove_closed_mul_term_eq(&quotient, b, q_t, b_t)?
                else {
                    return Ok(None);
                };
                let Some(a_le_prod) = self.closed_literal_order(false, a, &prod, a_t, prod_t)?
                else {
                    return Ok(None);
                };
                let reversed_equality = self.symmetry(int, mul_t, prod_t, eq_mul);
                let a_le_mul = self.ord_subst(
                    false,
                    false,
                    prod_t,
                    mul_t,
                    a_t,
                    reversed_equality,
                    a_le_prod,
                )?;
                let head = self.constant(div_laws.int_quot_bound_pos_upper);
                self.arena
                    .apply_arguments(head, &[b_t, a_t, q_t, one_le_b, a_le_mul])
            };
            let le_lower = if a.is_negative() {
                let zero_big = BigInt::from_u64(0);
                let zero_t = self.math_literal(zero_big.clone())?;
                let Some(q_le_zero) =
                    self.closed_literal_order(false, &quotient, &zero_big, q_t, zero_t)?
                else {
                    return Ok(None);
                };
                let Some((prod, prod_t, expr_t, eq_expr)) =
                    self.prove_closed_step_mul_eq(false, &quotient, b, q_t, b_t)?
                else {
                    return Ok(None);
                };
                let Some(prod_lt_a) = self.closed_literal_order(true, &prod, a, prod_t, a_t)?
                else {
                    return Ok(None);
                };
                let reversed_equality = self.symmetry(int, expr_t, prod_t, eq_expr);
                let expression_lt_a = self.ord_subst(
                    true,
                    true,
                    prod_t,
                    expr_t,
                    a_t,
                    reversed_equality,
                    prod_lt_a,
                )?;
                let head = self.constant(div_laws.int_quot_bound_pos_lower_strict);
                self.arena
                    .apply_arguments(head, &[b_t, a_t, q_t, q_le_zero, one_le_b, expression_lt_a])
            } else {
                let Some((prod, prod_t, mul_t, eq_mul)) =
                    self.prove_closed_mul_term_eq(&quotient, b, q_t, b_t)?
                else {
                    return Ok(None);
                };
                let Some(prod_le_a) = self.closed_literal_order(false, &prod, a, prod_t, a_t)?
                else {
                    return Ok(None);
                };
                let reversed_equality = self.symmetry(int, mul_t, prod_t, eq_mul);
                let mul_le_a = self.ord_subst(
                    false,
                    true,
                    prod_t,
                    mul_t,
                    a_t,
                    reversed_equality,
                    prod_le_a,
                )?;
                let head = self.constant(div_laws.int_quot_bound_pos_lower);
                self.arena
                    .apply_arguments(head, &[b_t, a_t, q_t, one_le_b, mul_le_a])
            };
            (le_upper, le_lower)
        } else {
            let neg_one_big = BigInt::from_i64(-1);
            let neg_one_t = self.math_literal(neg_one_big.clone())?;
            let Some(b_le_neg1) =
                self.closed_literal_order(false, b, &neg_one_big, b_t, neg_one_t)?
            else {
                return Ok(None);
            };
            let le_upper = if a.is_negative() {
                let zero_big = BigInt::from_u64(0);
                let zero_t = self.math_literal(zero_big.clone())?;
                let Some(zero_le_q) =
                    self.closed_literal_order(false, &zero_big, &quotient, zero_t, q_t)?
                else {
                    return Ok(None);
                };
                let Some((prod, prod_t, expr_t, eq_expr)) =
                    self.prove_closed_step_mul_eq(true, &quotient, b, q_t, b_t)?
                else {
                    return Ok(None);
                };
                let Some(prod_lt_a) = self.closed_literal_order(true, &prod, a, prod_t, a_t)?
                else {
                    return Ok(None);
                };
                let reversed_equality = self.symmetry(int, expr_t, prod_t, eq_expr);
                let expression_lt_a = self.ord_subst(
                    true,
                    true,
                    prod_t,
                    expr_t,
                    a_t,
                    reversed_equality,
                    prod_lt_a,
                )?;
                let head = self.constant(div_laws.int_quot_bound_neg_upper_strict);
                self.arena.apply_arguments(
                    head,
                    &[b_t, a_t, q_t, zero_le_q, b_le_neg1, expression_lt_a],
                )
            } else {
                let Some((prod, prod_t, mul_t, eq_mul)) =
                    self.prove_closed_mul_term_eq(&quotient, b, q_t, b_t)?
                else {
                    return Ok(None);
                };
                let Some(prod_le_a) = self.closed_literal_order(false, &prod, a, prod_t, a_t)?
                else {
                    return Ok(None);
                };
                let reversed_equality = self.symmetry(int, mul_t, prod_t, eq_mul);
                let mul_le_a = self.ord_subst(
                    false,
                    true,
                    prod_t,
                    mul_t,
                    a_t,
                    reversed_equality,
                    prod_le_a,
                )?;
                let head = self.constant(div_laws.int_quot_bound_neg_upper);
                self.arena
                    .apply_arguments(head, &[b_t, a_t, q_t, b_le_neg1, mul_le_a])
            };
            let le_lower = if !a.is_negative() && !a.is_zero() {
                let zero_big = BigInt::from_u64(0);
                let zero_t = self.math_literal(zero_big.clone())?;
                let Some(q_le_zero) =
                    self.closed_literal_order(false, &quotient, &zero_big, q_t, zero_t)?
                else {
                    return Ok(None);
                };
                let Some((prod, prod_t, expr_t, eq_expr)) =
                    self.prove_closed_step_mul_eq(false, &quotient, b, q_t, b_t)?
                else {
                    return Ok(None);
                };
                let Some(a_lt_prod) = self.closed_literal_order(true, a, &prod, a_t, prod_t)?
                else {
                    return Ok(None);
                };
                let reversed_equality = self.symmetry(int, expr_t, prod_t, eq_expr);
                let a_lt_expression = self.ord_subst(
                    true,
                    false,
                    prod_t,
                    expr_t,
                    a_t,
                    reversed_equality,
                    a_lt_prod,
                )?;
                let head = self.constant(div_laws.int_quot_bound_neg_lower_strict);
                self.arena.apply_arguments(
                    head,
                    &[b_t, a_t, q_t, q_le_zero, b_le_neg1, a_lt_expression],
                )
            } else {
                let Some((prod, prod_t, mul_t, eq_mul)) =
                    self.prove_closed_mul_term_eq(&quotient, b, q_t, b_t)?
                else {
                    return Ok(None);
                };
                let Some(a_le_prod) = self.closed_literal_order(false, a, &prod, a_t, prod_t)?
                else {
                    return Ok(None);
                };
                let reversed_equality = self.symmetry(int, mul_t, prod_t, eq_mul);
                let a_le_mul = self.ord_subst(
                    false,
                    false,
                    prod_t,
                    mul_t,
                    a_t,
                    reversed_equality,
                    a_le_prod,
                )?;
                let head = self.constant(div_laws.int_quot_bound_neg_lower);
                self.arena
                    .apply_arguments(head, &[b_t, a_t, q_t, b_le_neg1, a_le_mul])
            };
            (le_upper, le_lower)
        };
        let antisym = self.constant(order.int_le_antisym);
        let eq = self
            .arena
            .apply_arguments(antisym, &[quot_t, q_t, le_upper, le_lower]);
        Ok(Some((quotient, q_t, eq)))
    }

    /// Derive `Id Int (int_rem a_t b_t) r_t` from `int_quot_rem_eq`, `prove_closed_int_quot`,
    /// `int_add_comm`, and `int_sub_add_cancel_right`.
    pub(in crate::bounded_denotation) fn prove_closed_int_rem(
        &mut self,
        a: &BigInt,
        b: &BigInt,
        a_t: TermHandle,
        b_t: TermHandle,
    ) -> Result<Option<(BigInt, TermHandle, TermHandle)>, BoundedDenotationError> {
        let Some((quotient, remainder)) = a.div_rem(b) else {
            return Ok(None);
        };
        if !closed_predicates::PredicateBudget::admits_literal_bits(remainder.bit_length()) {
            return Ok(None);
        }
        let Some((_, q_t, eq_quot)) = self.prove_closed_int_quot(a, b, a_t, b_t)? else {
            return Ok(None);
        };
        let Some((qb, qb_t, q_mul_b, eq_qb)) =
            self.prove_closed_mul_term_eq(&quotient, b, q_t, b_t)?
        else {
            return Ok(None);
        };
        let r_t = self.math_literal(remainder.clone())?;
        let Some(eq_sub_r) =
            self.derive_closed_binary_eq(BinaryOp::Sub, a, &qb, &remainder, a_t, qb_t, r_t)?
        else {
            return Ok(None);
        };
        let (core, order, _, _, div_laws) = self.integer_div_laws()?;
        let (_, _, bin_add) = self.integer_binary_add_laws()?;
        let int = self.constant(core.int);
        let add_head = self.constant(core.int_add);
        let mul_head = self.constant(core.int_mul);
        let sub_head = self.constant(core.int_sub);
        let quot_t = self.int_quot_terms(a_t, b_t)?;
        let rem_t = self.int_rem_terms(a_t, b_t)?;
        let quot_mul_b = self.binary_terms(BinaryOp::Mul, quot_t, b_t)?;
        let refl_b = self.refl(int, b_t);
        let (_, eq_mul_cong) = self.source_binary_congruence(
            int, mul_head, quot_mul_b, quot_t, b_t, q_t, eq_quot, b_t, refl_b,
        )?;
        let eq_quot_mul_qb = self.transitivity(int, quot_mul_b, q_mul_b, qb_t, eq_mul_cong, eq_qb);

        let sum_orig = self.binary_terms(BinaryOp::Add, quot_mul_b, rem_t)?;
        let sum_qb_rem = self.binary_terms(BinaryOp::Add, qb_t, rem_t)?;
        let sum_rem_qb = self.binary_terms(BinaryOp::Add, rem_t, qb_t)?;
        let refl_rem = self.refl(int, rem_t);
        let (_, eq_sum_cong) = self.source_binary_congruence(
            int,
            add_head,
            sum_orig,
            quot_mul_b,
            rem_t,
            qb_t,
            eq_quot_mul_qb,
            rem_t,
            refl_rem,
        )?;
        let qr_head = self.constant(div_laws.int_quot_rem_eq);
        let eq_qr = self.arena.apply_binary(qr_head, a_t, b_t);
        let eq_sum_sym = self.symmetry(int, sum_orig, sum_qb_rem, eq_sum_cong);
        let eq_qb_rem_a = self.transitivity(int, sum_qb_rem, sum_orig, a_t, eq_sum_sym, eq_qr);
        let comm_head = self.constant(order.int_add_comm);
        let eq_comm = self.arena.apply_binary(comm_head, rem_t, qb_t);
        let eq_rem_qb_a = self.transitivity(int, sum_rem_qb, sum_qb_rem, a_t, eq_comm, eq_qb_rem_a);

        let sub_lhs = self.binary_terms(BinaryOp::Sub, sum_rem_qb, qb_t)?;
        let sub_rhs = self.binary_terms(BinaryOp::Sub, a_t, qb_t)?;
        let refl_qb = self.refl(int, qb_t);
        let (_, eq_sub_cong) = self.source_binary_congruence(
            int,
            sub_head,
            sub_lhs,
            sum_rem_qb,
            qb_t,
            a_t,
            eq_rem_qb_a,
            qb_t,
            refl_qb,
        )?;
        let cancel_head = self.constant(bin_add.int_sub_add_cancel_right);
        let eq_cancel = self.arena.apply_binary(cancel_head, rem_t, qb_t);
        let eq_cancel_sym = self.symmetry(int, sub_lhs, rem_t, eq_cancel);
        let eq_rem_sub_rhs =
            self.transitivity(int, rem_t, sub_lhs, sub_rhs, eq_cancel_sym, eq_sub_cong);
        let eq_final = self.transitivity(int, rem_t, sub_rhs, r_t, eq_rem_sub_rhs, eq_sub_r);
        Ok(Some((remainder, r_t, eq_final)))
    }

    /// Derive `Id Int (int_floor_div a_t b_t) k_t` for `b > 0` from `IntegerFloorDivLaws` + `int_le_antisym`.
    pub(super) fn prove_closed_int_floor_div(
        &mut self,
        dividend: &BigInt,
        divisor: &BigInt,
        dividend_term: TermHandle,
        divisor_term: TermHandle,
    ) -> Result<Option<(BigInt, TermHandle, TermHandle)>, BoundedDenotationError> {
        let Some((truncated_quotient, truncated_remainder)) = dividend.div_rem(divisor) else {
            return Ok(None);
        };
        let one_big = BigInt::from_u64(1);
        let floor_quotient = if truncated_remainder.is_negative() {
            truncated_quotient.sub(&one_big)
        } else {
            truncated_quotient
        };
        if !closed_predicates::PredicateBudget::admits_literal_bits(floor_quotient.bit_length()) {
            return Ok(None);
        }
        let (core, order, _, floor_laws) = self.integer_floor_div_laws()?;
        let int = self.constant(core.int);
        let zero_big = BigInt::from_u64(0);
        let zero_t = self.math_literal(zero_big.clone())?;
        let Some(zero_lt_b) =
            self.closed_literal_order(true, &zero_big, divisor, zero_t, divisor_term)?
        else {
            return Ok(None);
        };
        let quotient_term = self.math_literal(floor_quotient.clone())?;
        let floor_division_term = self.floor_div_term(dividend_term, divisor_term)?;

        let Some((kb, kb_t, kb_mul, eq_kb)) =
            self.prove_closed_mul_term_eq(&floor_quotient, divisor, quotient_term, divisor_term)?
        else {
            return Ok(None);
        };
        let Some(kb_le_a) = self.closed_literal_order(false, &kb, dividend, kb_t, dividend_term)?
        else {
            return Ok(None);
        };
        let sym_kb = self.symmetry(int, kb_mul, kb_t, eq_kb);
        let mul_le_a = self.ord_subst(false, true, kb_t, kb_mul, dividend_term, sym_kb, kb_le_a)?;
        let low_head = self.constant(floor_laws.int_floor_div_lower);
        let quotient_le_floor = self.arena.apply_arguments(
            low_head,
            &[
                dividend_term,
                divisor_term,
                quotient_term,
                zero_lt_b,
                mul_le_a,
            ],
        );

        let Some((k1b, k1b_t, k1b_expr, eq_k1b)) = self.prove_closed_step_mul_eq(
            true,
            &floor_quotient,
            divisor,
            quotient_term,
            divisor_term,
        )?
        else {
            return Ok(None);
        };
        let Some(a_lt_k1b) =
            self.closed_literal_order(true, dividend, &k1b, dividend_term, k1b_t)?
        else {
            return Ok(None);
        };
        let sym_k1b = self.symmetry(int, k1b_expr, k1b_t, eq_k1b);
        let a_lt_expression = self.ord_subst(
            true,
            false,
            k1b_t,
            k1b_expr,
            dividend_term,
            sym_k1b,
            a_lt_k1b,
        )?;
        let up_head = self.constant(floor_laws.int_floor_div_upper);
        let floor_le_quotient = self.arena.apply_arguments(
            up_head,
            &[
                dividend_term,
                divisor_term,
                quotient_term,
                zero_lt_b,
                a_lt_expression,
            ],
        );

        let antisym = self.constant(order.int_le_antisym);
        let eq = self.arena.apply_arguments(
            antisym,
            &[
                floor_division_term,
                quotient_term,
                floor_le_quotient,
                quotient_le_floor,
            ],
        );
        Ok(Some((floor_quotient, quotient_term, eq)))
    }

    pub(super) fn prove_closed_int_wrap_range_id(
        &mut self,
        lo: &BigInt,
        modulus: &BigInt,
        big_int: &BigInt,
        lo_t: TermHandle,
        mod_t: TermHandle,
        x_t: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let high_val = lo.add(modulus);
        if !closed_predicates::PredicateBudget::admits_literal_bits(high_val.bit_length()) {
            return Ok(None);
        }
        let hi_t = self.math_literal(high_val.clone())?;
        let Some(lo_le_x) = self.closed_literal_order(false, lo, big_int, lo_t, x_t)? else {
            return Ok(None);
        };
        let Some(x_lt_hi) = self.closed_literal_order(true, big_int, &high_val, x_t, hi_t)? else {
            return Ok(None);
        };
        let Some(eq_add) = self.numeral_binary_equation_big(
            BinaryOp::Add,
            lo.clone(),
            modulus.clone(),
            high_val,
            lo_t,
            mod_t,
            hi_t,
        )?
        else {
            return Ok(None);
        };
        let (core, _, wrap_laws) = self.integer_wrap_laws()?;
        let int = self.constant(core.int);
        let sum_t = self.binary_terms(BinaryOp::Add, lo_t, mod_t)?;
        let reversed_addition_equality = self.symmetry(int, sum_t, hi_t, eq_add);
        let x_lt_sum = self.ord_subst(
            true,
            false,
            hi_t,
            sum_t,
            x_t,
            reversed_addition_equality,
            x_lt_hi,
        )?;
        let head = self.constant(wrap_laws.int_wrap_range_id);
        Ok(Some(self.arena.apply_arguments(
            head,
            &[lo_t, mod_t, x_t, lo_le_x, x_lt_sum],
        )))
    }

    /// Derive `Id Int (int_{and,or} left right) res_t` for nonnegative `u128` literals
    /// using checked `IntegerBitwiseLaws` step lemmas with zero assumptions.
    pub(super) fn prove_closed_nonneg_bitwise(
        &mut self,
        is_and: bool,
        left_value: u128,
        right_value: u128,
        left_t: TermHandle,
        right_t: TermHandle,
    ) -> Result<Option<(TermHandle, TermHandle)>, BoundedDenotationError> {
        let bitwise_result = if is_and {
            left_value & right_value
        } else {
            left_value | right_value
        };
        let result_integer = BigInt::from_u128(bitwise_result);
        if !closed_predicates::PredicateBudget::admits_literal_bits(result_integer.bit_length()) {
            return Ok(None);
        }
        let (core, order, _, _, _, bw_laws) = self.integer_bitwise_laws()?;
        let int = self.constant(core.int);
        let dbl = self.constant(core.int_double);
        let odd = self.constant(core.int_odd);
        let zero = self.binary_term(false, 0)?;
        let result_term = self.math_literal(result_integer)?;

        let applied_u128 =
            |denotation: &mut Self, value: u128| -> Result<TermHandle, BoundedDenotationError> {
                let mut current = zero;
                if value == 0 {
                    return Ok(current);
                }
                let bits = 128 - value.leading_zeros();
                for bit_index in (0..bits).rev() {
                    let bit = ((value >> bit_index) & 1) != 0;
                    current = denotation.app(if bit { odd } else { dbl }, current);
                }
                Ok(current)
            };
        let nonneg_u128 =
            |denotation: &mut Self, value: u128| -> Result<TermHandle, BoundedDenotationError> {
                let mut cur_t = zero;
                let mut cur_h = denotation.le_refl(zero)?;
                if value == 0 {
                    return Ok(cur_h);
                }
                let bits = 128 - value.leading_zeros();
                for bit_index in (0..bits).rev() {
                    let bit = ((value >> bit_index) & 1) != 0;
                    let next_t = denotation.app(if bit { odd } else { dbl }, cur_t);
                    let eq_next = denotation.refl(int, next_t);
                    let declaration = if bit {
                        bw_laws.int_odd_nonneg
                    } else {
                        bw_laws.int_double_nonneg
                    };
                    let head = denotation.constant(declaration);
                    cur_h = denotation
                        .arena
                        .apply_arguments(head, &[cur_t, next_t, eq_next, cur_h]);
                    cur_t = next_t;
                }
                Ok(cur_h)
            };

        let eq = if left_value == 0 {
            let head = self.constant(if is_and {
                bw_laws.int_and_zero_left
            } else {
                bw_laws.int_or_zero_left
            });
            self.app(head, right_t)
        } else if right_value == 0 {
            let head = self.constant(if is_and {
                bw_laws.int_and_zero_right
            } else {
                bw_laws.int_or_zero_right
            });
            self.app(head, left_t)
        } else {
            let shared_bits =
                (128 - left_value.leading_zeros()).min(128 - right_value.leading_zeros());
            let (ta, tb) = if shared_bits == 128 {
                (0u128, 0u128)
            } else {
                (left_value >> shared_bits, right_value >> shared_bits)
            };
            let mut cur_res = if is_and { ta & tb } else { ta | tb };
            let mut a_hi_t = applied_u128(self, ta)?;
            let mut b_hi_t = applied_u128(self, tb)?;
            let mut res_hi_t = applied_u128(self, cur_res)?;
            let mut cur_ha = nonneg_u128(self, ta)?;
            let mut cur_hb = nonneg_u128(self, tb)?;
            let mut cur_eq = if ta == 0 {
                let head = self.constant(if is_and {
                    bw_laws.int_and_zero_left
                } else {
                    bw_laws.int_or_zero_left
                });
                self.app(head, b_hi_t)
            } else {
                let head = self.constant(if is_and {
                    bw_laws.int_and_zero_right
                } else {
                    bw_laws.int_or_zero_right
                });
                self.app(head, a_hi_t)
            };
            for bit_index in (0..shared_bits).rev() {
                let a_odd = ((left_value >> bit_index) & 1) != 0;
                let b_odd = ((right_value >> bit_index) & 1) != 0;
                let res_odd = if is_and {
                    a_odd && b_odd
                } else {
                    a_odd || b_odd
                };
                let next_res = (cur_res << 1) | u128::from(res_odd);
                let next_a_t = self.app(if a_odd { odd } else { dbl }, a_hi_t);
                let next_b_t = self.app(if b_odd { odd } else { dbl }, b_hi_t);
                let next_res_t = if next_res == 0 {
                    zero
                } else {
                    self.app(if res_odd { odd } else { dbl }, res_hi_t)
                };
                let eq_a = self.refl(int, next_a_t);
                let eq_b = self.refl(int, next_b_t);
                let eq_r = if next_res == 0 {
                    self.constant(order.int_double_zero)
                } else {
                    self.refl(int, next_res_t)
                };
                let step_declaration = match (is_and, a_odd, b_odd) {
                    (true, false, false) => bw_laws.int_and_double_double,
                    (true, false, true) => bw_laws.int_and_double_odd,
                    (true, true, false) => bw_laws.int_and_odd_double,
                    (true, true, true) => bw_laws.int_and_odd_odd,
                    (false, false, false) => bw_laws.int_or_double_double,
                    (false, false, true) => bw_laws.int_or_double_odd,
                    (false, true, false) => bw_laws.int_or_odd_double,
                    (false, true, true) => bw_laws.int_or_odd_odd,
                };
                let step_head = self.constant(step_declaration);
                cur_eq = self.arena.apply_arguments(
                    step_head,
                    &[
                        next_a_t, next_b_t, next_res_t, a_hi_t, b_hi_t, res_hi_t, eq_a, eq_b, eq_r,
                        cur_ha, cur_hb, cur_eq,
                    ],
                );
                let na_head = self.constant(if a_odd {
                    bw_laws.int_odd_nonneg
                } else {
                    bw_laws.int_double_nonneg
                });
                let nb_head = self.constant(if b_odd {
                    bw_laws.int_odd_nonneg
                } else {
                    bw_laws.int_double_nonneg
                });
                cur_ha = self
                    .arena
                    .apply_arguments(na_head, &[a_hi_t, next_a_t, eq_a, cur_ha]);
                cur_hb = self
                    .arena
                    .apply_arguments(nb_head, &[b_hi_t, next_b_t, eq_b, cur_hb]);
                a_hi_t = next_a_t;
                b_hi_t = next_b_t;
                res_hi_t = next_res_t;
                cur_res = next_res;
            }
            cur_eq
        };
        Ok(Some((result_term, eq)))
    }

    /// Discharge left_value `Two` equality goal from left_value conjunction (`Sigma`) of integer relations
    /// and/or `Two` equalities by converting each conjunct into `Id Two` rewrite equations
    /// and reducing the rewritten boolean goal.
    pub(super) fn conjunction_to_two(
        &mut self,
        prem: TermHandle,
        goal: TermHandle,
        ev: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        if !matches!(
            self.arena.get(prem),
            Term::Sigma { codomain, .. } if !self.occurs_free(codomain, 0)
        ) {
            return Ok(None);
        }
        let mut leaves = Vec::new();
        let mut stack = vec![(prem, ev)];
        while let Some((ty, term)) = stack.pop() {
            if let Term::Sigma { domain, codomain } = self.arena.get(ty)
                && !self.occurs_free(codomain, 0)
            {
                let first_proof = self.fst(term);
                let second_proof = self.snd(term);
                stack.push((codomain, second_proof));
                stack.push((domain, first_proof));
            } else {
                leaves.push((ty, term));
            }
        }
        if leaves.len() < 2 {
            return Ok(None);
        }
        let two = self.two;
        let mut eqs: Vec<Equation> = Vec::new();
        let mut push_eq = |from: TermHandle, to: TermHandle, evidence: TermHandle| {
            if from != to && !eqs.iter().any(|entry| entry.from == from) {
                eqs.push(Equation {
                    carrier: two,
                    from,
                    to,
                    evidence,
                });
            }
        };
        let is_two_lit = |second_proof: &Self, term: TermHandle| {
            second_proof
                .arena
                .structurally_equal(term, second_proof.two_zero)
                || second_proof
                    .arena
                    .structurally_equal(term, second_proof.two_one)
        };
        for &(lty, lev) in &leaves {
            if let Some((carrier, left_term, right_term)) = self.identity_parts(lty)
                && self.arena.structurally_equal(carrier, self.two)
            {
                if is_two_lit(self, right_term) && !is_two_lit(self, left_term) {
                    push_eq(left_term, right_term, lev);
                } else if is_two_lit(self, left_term) && !is_two_lit(self, right_term) {
                    let rev = self.symmetry(self.two, left_term, right_term, lev);
                    push_eq(right_term, left_term, rev);
                } else {
                    push_eq(left_term, right_term, lev);
                }
                continue;
            }
            if let Some(rel) = self.integer_relation(lty) {
                let Some(ops) = self.tables.integer_theory.compare_ops() else {
                    continue;
                };
                match rel {
                    IntegerRelation::Equality { left, right } => {
                        let (_, _, _, cmp) = self.integer_compare_laws()?;
                        let eq_head = self.constant(ops.int_eq_bool);
                        let le_head = self.constant(ops.int_le_bool);
                        let lt_head = self.constant(ops.int_lt_bool);
                        let to_eq = self.constant(ops.int_eq_to_eq_bool_true);
                        let to_le = self.constant(cmp.int_le_to_le_bool_true);
                        let to_nlt = self.constant(cmp.int_le_to_lt_bool_false);
                        let int = self.integer_constant()?;
                        let rev = self.symmetry(int, left, right, lev);
                        let le_lr = self.le_of_eq(left, right, lev)?;
                        let le_rl = self.le_of_eq(right, left, rev)?;
                        let e_eq_lr = self.arena.apply_arguments(to_eq, &[left, right, lev]);
                        let e_eq_rl = self.arena.apply_arguments(to_eq, &[right, left, rev]);
                        let e_le_lr = self.arena.apply_arguments(to_le, &[left, right, le_lr]);
                        let e_le_rl = self.arena.apply_arguments(to_le, &[right, left, le_rl]);
                        let e_lt_lr = self.arena.apply_arguments(to_nlt, &[left, right, le_rl]);
                        let e_lt_rl = self.arena.apply_arguments(to_nlt, &[right, left, le_lr]);
                        let eq_lr = self.arena.apply_binary(eq_head, left, right);
                        let eq_rl = self.arena.apply_binary(eq_head, right, left);
                        let le_lr_t = self.arena.apply_binary(le_head, left, right);
                        let le_rl_t = self.arena.apply_binary(le_head, right, left);
                        let lt_lr_t = self.arena.apply_binary(lt_head, left, right);
                        let lt_rl_t = self.arena.apply_binary(lt_head, right, left);
                        push_eq(eq_lr, self.two_one, e_eq_lr);
                        push_eq(eq_rl, self.two_one, e_eq_rl);
                        push_eq(le_lr_t, self.two_one, e_le_lr);
                        push_eq(le_rl_t, self.two_one, e_le_rl);
                        push_eq(lt_lr_t, self.two_zero, e_lt_lr);
                        push_eq(lt_rl_t, self.two_zero, e_lt_rl);
                    }
                    IntegerRelation::LessThan { left, right } => {
                        let (_, _, ops, cmp) = self.integer_compare_laws()?;
                        let eq_head = self.constant(ops.int_eq_bool);
                        let le_head = self.constant(ops.int_le_bool);
                        let lt_head = self.constant(ops.int_lt_bool);
                        let lt_true = self.constant(cmp.int_lt_to_lt_bool_true);
                        let le_false = self.constant(cmp.int_lt_to_le_bool_false);
                        let le_true = self.constant(cmp.int_le_to_le_bool_true);
                        let lt_false = self.constant(cmp.int_le_to_lt_bool_false);
                        let ne_false = self.constant(cmp.int_ne_to_eq_bool_false);
                        let le_lr = self.le_of_lt(left, right, lev)?;
                        let ne_lr = self.pair(self.two_zero, lev);
                        let ne_rl = self.pair(self.two_one, lev);
                        let e_lt_lr = self.arena.apply_arguments(lt_true, &[left, right, lev]);
                        let e_le_rl = self.arena.apply_arguments(le_false, &[right, left, lev]);
                        let e_le_lr = self.arena.apply_arguments(le_true, &[left, right, le_lr]);
                        let e_lt_rl = self.arena.apply_arguments(lt_false, &[right, left, le_lr]);
                        let e_eq_lr = self.arena.apply_arguments(ne_false, &[left, right, ne_lr]);
                        let e_eq_rl = self.arena.apply_arguments(ne_false, &[right, left, ne_rl]);
                        let lt_lr_t = self.arena.apply_binary(lt_head, left, right);
                        let le_rl_t = self.arena.apply_binary(le_head, right, left);
                        let le_lr_t = self.arena.apply_binary(le_head, left, right);
                        let lt_rl_t = self.arena.apply_binary(lt_head, right, left);
                        let eq_lr_t = self.arena.apply_binary(eq_head, left, right);
                        let eq_rl_t = self.arena.apply_binary(eq_head, right, left);
                        push_eq(lt_lr_t, self.two_one, e_lt_lr);
                        push_eq(le_rl_t, self.two_zero, e_le_rl);
                        push_eq(le_lr_t, self.two_one, e_le_lr);
                        push_eq(lt_rl_t, self.two_zero, e_lt_rl);
                        push_eq(eq_lr_t, self.two_zero, e_eq_lr);
                        push_eq(eq_rl_t, self.two_zero, e_eq_rl);
                    }
                    IntegerRelation::LessOrEqual { left, right } => {
                        let (_, _, ops, cmp) = self.integer_compare_laws()?;
                        let le_head = self.constant(ops.int_le_bool);
                        let lt_head = self.constant(ops.int_lt_bool);
                        let le_true = self.constant(cmp.int_le_to_le_bool_true);
                        let lt_false = self.constant(cmp.int_le_to_lt_bool_false);
                        let e_le_lr = self.arena.apply_arguments(le_true, &[left, right, lev]);
                        let e_lt_rl = self.arena.apply_arguments(lt_false, &[right, left, lev]);
                        let le_lr_t = self.arena.apply_binary(le_head, left, right);
                        let lt_rl_t = self.arena.apply_binary(lt_head, right, left);
                        push_eq(le_lr_t, self.two_one, e_le_lr);
                        push_eq(lt_rl_t, self.two_zero, e_lt_rl);
                    }
                }
                continue;
            }
            if let Some((_, zero_branch, one_branch)) = self.tagged_sum_parts(lty)
                && let (
                    Some(IntegerRelation::LessThan {
                        left: zl,
                        right: zr,
                    }),
                    Some(IntegerRelation::LessThan {
                        left: ol,
                        right: or,
                    }),
                ) = (
                    self.integer_relation(zero_branch),
                    self.integer_relation(one_branch),
                )
                && self.arena.structurally_equal(zl, or)
                && self.arena.structurally_equal(zr, ol)
            {
                let (_, _, ops, cmp) = self.integer_compare_laws()?;
                let eq_head = self.constant(ops.int_eq_bool);
                let ne_false = self.constant(cmp.int_ne_to_eq_bool_false);
                let swapped = self.swap_tagged_sum(zero_branch, one_branch, lev);
                let e_eq_lr = self.arena.apply_arguments(ne_false, &[zl, zr, lev]);
                let e_eq_rl = self.arena.apply_arguments(ne_false, &[zr, zl, swapped]);
                let eq_lr_t = self.arena.apply_binary(eq_head, zl, zr);
                let eq_rl_t = self.arena.apply_binary(eq_head, zr, zl);
                push_eq(eq_lr_t, self.two_zero, e_eq_lr);
                push_eq(eq_rl_t, self.two_zero, e_eq_rl);
            }
        }
        if eqs.is_empty() {
            return Ok(None);
        }
        let mut remaining = MAX_ELABORATION_NODES;
        let Some((rewritten, reps)) = self.expand_equations(goal, &eqs, &mut remaining)? else {
            return Ok(None);
        };
        let Some(mut result_proof) =
            (if let Some(inh) = self.boolean_leaf_inhabitant(rewritten, &mut remaining)? {
                Some(inh)
            } else {
                let triv = self.id(self.two, self.two_one, self.two_one);
                let triv_ev = self.refl(self.two, self.two_one);
                self.boolean_goal_transport(triv, rewritten, triv_ev, true)?
            })
        else {
            return Ok(None);
        };
        for rep in reps.into_iter().rev() {
            result_proof = self.replace_evidence(rep, result_proof, true);
        }
        Ok(Some(result_proof))
    }

    /// Constructively convert `(domain -> Empty | Id Two 0 1)` into `Id Two expr lit`
    /// by case-splitting `expr : Two` with a convoy equality and discharging `domain`
    /// from `Id Two expr (!lit)` in the refuted branch.
    pub(super) fn negated_proposition_to_two(
        &mut self,
        prem: TermHandle,
        goal: TermHandle,
        ev: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let Term::Pi { domain, codomain } = self.arena.get(prem) else {
            return Ok(None);
        };
        if self.occurs_free(codomain, 0) {
            return Ok(None);
        }
        let cod_is_empty = matches!(self.arena.get(codomain), Term::Empty);
        let cod_is_zero_eq_one = self.identity_parts(codomain).is_some_and(|(fc, fl, fr)| {
            self.arena.structurally_equal(fc, self.two)
                && self.arena.structurally_equal(fl, self.two_zero)
                && self.arena.structurally_equal(fr, self.two_one)
        });
        if !cod_is_empty && !cod_is_zero_eq_one {
            return Ok(None);
        }
        let Some((gc, gl, gr)) = self.identity_parts(goal) else {
            return Ok(None);
        };
        if !self.arena.structurally_equal(gc, self.two) {
            return Ok(None);
        }
        let (expr, want_one, lit_on_left) = if self.arena.structurally_equal(gr, self.two_zero) {
            (gl, false, false)
        } else if self.arena.structurally_equal(gr, self.two_one) {
            (gl, true, false)
        } else if self.arena.structurally_equal(gl, self.two_zero) {
            (gr, false, true)
        } else if self.arena.structurally_equal(gl, self.two_one) {
            (gr, true, true)
        } else {
            return Ok(None);
        };
        let want_lit = if want_one {
            self.two_one
        } else {
            self.two_zero
        };
        let other_lit = if want_one {
            self.two_zero
        } else {
            self.two_one
        };
        let hyp_type = self.id(self.two, expr, other_lit);
        let hyp_ty_shifted = shift(&mut self.arena, hyp_type, 0, 1);
        let domain_shifted = shift(&mut self.arena, domain, 0, 1);
        let h_var = self.var(0);
        let Some(dom_ev) =
            self.boolean_goal_transport(hyp_ty_shifted, domain_shifted, h_var, false)?
        else {
            return Ok(None);
        };
        let ev_shifted = shift(&mut self.arena, ev, 0, 1);
        let absurd = self.app(ev_shifted, dom_ev);
        let refuted_goal = if lit_on_left {
            self.id(self.two, want_lit, other_lit)
        } else {
            self.id(self.two, other_lit, want_lit)
        };
        let refuted_body = if cod_is_empty {
            self.empty_elim(refuted_goal, absurd)
        } else {
            self.two_identity_discriminant(self.two_zero, self.two_one, refuted_goal, false, absurd)
        };
        let refuted_branch = self.lam(hyp_type, refuted_body);
        let ok_hyp_type = self.id(self.two, expr, want_lit);
        let ok_body = self.refl(self.two, want_lit);
        let ok_branch = self.lam(ok_hyp_type, ok_body);
        let (zb, ob) = if want_one {
            (refuted_branch, ok_branch)
        } else {
            (ok_branch, refuted_branch)
        };
        let t0 = self.var(0);
        let t1 = self.var(1);
        let s_expr = shift(&mut self.arena, expr, 0, 1);
        let h_motive_type = self.id(self.two, s_expr, t0);
        let g_motive_type = if lit_on_left {
            self.id(self.two, want_lit, t1)
        } else {
            self.id(self.two, t1, want_lit)
        };
        let m_body = self.pi(h_motive_type, g_motive_type);
        let motive = self.lam(self.two, m_body);
        let elim = self.case_two(motive, zb, ob, expr);
        let refl_expression = self.refl(self.two, expr);
        Ok(Some(self.app(elim, refl_expression)))
    }
}

fn closed_opaque_binary_op_value(
    operation: IntegerOperation,
    left_value: BigInt,
    right_value: BigInt,
) -> Option<BigInt> {
    let operation_term = match operation {
        IntegerOperation::Arith(
            policy @ (ArithPolicy::Wrapping | ArithPolicy::Saturating),
            kind @ (ArithKind::Add | ArithKind::Sub | ArithKind::Mul),
            integer_type,
        ) => {
            let left_operand =
                Box::new(ScalarTerm::integer_literal(integer_type, left_value).ok()?);
            let right_operand =
                Box::new(ScalarTerm::integer_literal(integer_type, right_value).ok()?);
            match (policy, kind) {
                (ArithPolicy::Wrapping, ArithKind::Add) => ScalarTerm::WrappingIntegerAdd {
                    scalar_type: integer_type,
                    left: left_operand,
                    right: right_operand,
                },
                (ArithPolicy::Wrapping, ArithKind::Sub) => ScalarTerm::WrappingIntegerSubtract {
                    scalar_type: integer_type,
                    left: left_operand,
                    right: right_operand,
                },
                (ArithPolicy::Wrapping, ArithKind::Mul) => ScalarTerm::WrappingIntegerMultiply {
                    scalar_type: integer_type,
                    left: left_operand,
                    right: right_operand,
                },
                (ArithPolicy::Saturating, ArithKind::Add) => ScalarTerm::SaturatingIntegerAdd {
                    scalar_type: integer_type,
                    left: left_operand,
                    right: right_operand,
                },
                (ArithPolicy::Saturating, ArithKind::Sub) => {
                    ScalarTerm::SaturatingIntegerSubtract {
                        scalar_type: integer_type,
                        left: left_operand,
                        right: right_operand,
                    }
                }
                (ArithPolicy::Saturating, ArithKind::Mul) => {
                    ScalarTerm::SaturatingIntegerMultiply {
                        scalar_type: integer_type,
                        left: left_operand,
                        right: right_operand,
                    }
                }
                _ => return None,
            }
        }
        IntegerOperation::Shift(
            shift @ (ShiftOp::WrapShl | ShiftOp::WrapShr | ShiftOp::ExactShr),
            shift_value_type,
            shift_count_type,
        ) => {
            let value_operand =
                Box::new(ScalarTerm::integer_literal(shift_value_type, left_value).ok()?);
            let count_operand =
                Box::new(ScalarTerm::integer_literal(shift_count_type, right_value).ok()?);
            match shift {
                ShiftOp::WrapShl => ScalarTerm::WrappingIntegerShiftLeft {
                    value_type: shift_value_type,
                    count_type: shift_count_type,
                    value: value_operand,
                    count: count_operand,
                },
                ShiftOp::WrapShr => ScalarTerm::WrappingIntegerShiftRight {
                    value_type: shift_value_type,
                    count_type: shift_count_type,
                    value: value_operand,
                    count: count_operand,
                },
                ShiftOp::ExactShr => ScalarTerm::ExactIntegerShiftRight {
                    value_type: shift_value_type,
                    count_type: shift_count_type,
                    value: value_operand,
                    count: count_operand,
                },
                ShiftOp::ExactShl => return None,
            }
        }
        #[cfg(test)]
        IntegerOperation::TypedEqual(_) | IntegerOperation::MathQuot => return None,
        IntegerOperation::TypedValue(_)
        | IntegerOperation::MathematicalValue(_)
        | IntegerOperation::Unary(..)
        | IntegerOperation::Bitwise(..)
        | IntegerOperation::Shift(..)
        | IntegerOperation::Arith(..) => return None,
    };
    operation_term
        .integer_big()
        .map(|(_, integer_value)| integer_value)
}
