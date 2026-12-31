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
        if let Term::Fst { pair } = self.arena.node(term).owned(&self.arena)
            && let mathematical_kernel::KernelTerm::Constant { declaration, .. } =
                self.arena.node(pair)
            && let Some(body) = self
                .declarations
                .get(declaration as usize)
                .and_then(|declaration| declaration.body)
            && let Term::Pair { first, .. } = self.arena.node(body).owned(&self.arena)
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
        let orig_ref = &self.arena.node(term).owned(&self.arena);
        let children_info = Self::term_children(orig_ref);
        let apply_parts = if let Term::Apply { function, argument } = *orig_ref {
            Some((function, argument))
        } else {
            None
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
        let int_eq = |denotation: &mut Self,
                      to,
                      evidence|
         -> Result<Option<Equation>, BoundedDenotationError> {
            Ok(Some(Equation {
                carrier: denotation.integer_constant()?,
                from: term,
                to,
                evidence,
            }))
        };
        // Unary exact/widening cast identity: `cast(x) = x`, and closed `int_pow2(k) = 2^k`.
        if let mathematical_kernel::KernelTerm::Constant { declaration, .. } =
            self.arena.node(function)
        {
            if let Some(
                &operation @ IntegerOperation::Unary(UnaryOp::Widen(_) | UnaryOp::ExactCast(_), _),
            ) = self.tables.integer_operation_by_decl.get(&declaration)
            {
                let evidence = self.law(CoreLaw::CastId(operation), &[argument])?;
                return int_eq(self, argument, evidence);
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
                let (_, _, evidence) = self.pow2_binary_literal_eq(exp)?;
                let target = self.math_literal(BigInt::from_u64(1).shl_bits(exp as usize))?;
                return int_eq(self, target, evidence);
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
                return int_eq(self, target, evidence);
            }
        }
        // Ternary `int_clamp_range` and `int_wrap_range` on closed numerals.
        if let Term::Apply {
            function: f1,
            argument: a1,
        } = self.arena.node(function).owned(&self.arena)
            && let Term::Apply {
                function: head3,
                argument: a0,
            } = self.arena.node(f1).owned(&self.arena)
            && let mathematical_kernel::KernelTerm::Constant { declaration, .. } =
                self.arena.node(head3)
        {
            let is_clamp = self
                .tables
                .integer_theory
                .clamp_laws()
                .is_some_and(|clamp_laws| clamp_laws.int_clamp_range == declaration);
            let is_wrap = !is_clamp
                && self
                    .tables
                    .integer_theory
                    .div_ops()
                    .is_some_and(|div_ops| div_ops.int_wrap_range == declaration);
            if (is_clamp || is_wrap)
                && let (Some(v0), Some(v1), Some(v2)) = (
                    self.closed_math_value_ref(a0).cloned(),
                    self.closed_math_value_ref(a1).cloned(),
                    self.closed_math_value_ref(argument).cloned(),
                )
            {
                let all_canonical = self.math_literal(v0.clone())? == a0
                    && self.math_literal(v1.clone())? == a1
                    && self.math_literal(v2.clone())? == argument;
                if is_clamp {
                    if all_canonical
                        && let Some((_, target, evidence)) =
                            self.clamp_range_numeral_eq(&v0, &v1, &v2)?
                    {
                        return int_eq(self, target, evidence);
                    }
                } else {
                    if all_canonical
                        && let Some((_, target, evidence)) =
                            self.wrap_range_numeral_eq(&v0, &v1, &v2)?
                    {
                        return int_eq(self, target, evidence);
                    }
                    // Closed `int_wrap_range lo modulus x = x` when `lo <= x < lo + modulus`.
                    if !v1.is_negative()
                        && !v1.is_zero()
                        && v0 <= v2
                        && v2 < v0.add(&v1)
                        && let Some(evidence) =
                            self.prove_closed_int_wrap_range_id(&v0, &v1, &v2, a0, a1, argument)?
                    {
                        return int_eq(self, argument, evidence);
                    }
                }
            }
        }
        let Term::Apply {
            function: head,
            argument: left,
        } = self.arena.node(function).owned(&self.arena)
        else {
            return Ok(None);
        };
        let mathematical_kernel::KernelTerm::Constant { declaration, .. } = self.arena.node(head)
        else {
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
        let binary_operation = [BinaryOp::Add, BinaryOp::Sub, BinaryOp::Mul]
            .into_iter()
            .enumerate()
            .find_map(|(slot, op)| {
                (self.tables.binary_ops[slot] == Some(declaration)).then_some(op)
            });
        if let Some(binary_operation) = binary_operation {
            let (left_is_zero, left_is_one, right_is_some, right_is_zero, both_values) = {
                let lv = self.closed_math_value_ref(left);
                let rv = self.closed_math_value_ref(right);
                let both = lv.zip(rv).map(|(left_val, right_val)| {
                    (
                        left_val.clone(),
                        right_val.clone(),
                        binary_operation.eval_big(left_val, right_val),
                    )
                });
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
                    return int_eq(self, result_term, evidence);
                }
            }
            if binary_operation == BinaryOp::Add && right_is_zero {
                let (_, order) = self.ensure_integer_order_laws()?;
                let evidence = self.app_const1(order.int_add_zero_right, left);
                return int_eq(self, left, evidence);
            }
            if binary_operation == BinaryOp::Add && left_is_zero {
                let (_, order) = self.ensure_integer_order_laws()?;
                let evidence = self.app_const1(order.int_add_zero_left, right);
                return int_eq(self, right, evidence);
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
                } = self.arena.node(left).owned(&self.arena)
                && let Term::Apply {
                    function: inner_head,
                    argument: inner_left,
                } = self.arena.node(inner_application).owned(&self.arena)
                && matches!(
                    self.arena.node(inner_head),
                    mathematical_kernel::KernelTerm::Constant { declaration: inner_declaration, .. } if inner_declaration == declaration
                )
                && self.has_closed_math_value(inner_right)
            {
                let (_, order) = self.ensure_integer_order_laws()?;
                let evidence =
                    self.app_const(order.int_add_assoc, &[inner_left, inner_right, right]);
                let reassociated_sum = self.arena.apply_binary(head, inner_right, right);
                let to = self.arena.apply_binary(head, inner_left, reassociated_sum);
                return int_eq(self, to, evidence);
            }
            if binary_operation == BinaryOp::Sub && right_is_zero {
                let (_, order) = self.ensure_integer_order_laws()?;
                let evidence = self.app_const1(order.int_sub_zero, left);
                return int_eq(self, left, evidence);
            }
            if binary_operation == BinaryOp::Mul
                && left_is_one
                && self.tables.integer_theory.pow2_laws().is_some_and(|laws| {
                    matches!(
                        self.arena.node(right).owned(&self.arena),
                        Term::Apply { function: lemma_fn, .. }
                            if matches!(self.arena.node(lemma_fn), mathematical_kernel::KernelTerm::Constant { declaration: inner_declaration, .. } if inner_declaration == laws.int_pow2)
                    )
                })
            {
                let (_, _, mul) = self.ensure_integer_mul_laws()?;
                let evidence = self.app_const1(mul.int_mul_one_left, right);
                return int_eq(self, right, evidence);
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
            let folded = if declaration == div_ops.int_quot {
                self.prove_closed_int_quot(&lv, &rv, left, right)?
            } else if declaration == div_ops.int_rem {
                self.prove_closed_int_rem(&lv, &rv, left, right)?
            } else if !rv.is_negative() {
                self.prove_closed_int_floor_div(&lv, &rv, left, right)?
            } else {
                None
            };
            if let Some((_, result_term, evidence)) = folded {
                return int_eq(self, result_term, evidence);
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
            && let Some((result_term, evidence)) = self.prove_closed_nonneg_bitwise(
                declaration == bw_ops.int_and,
                lu,
                ru,
                left,
                right,
            )?
        {
            return int_eq(self, result_term, evidence);
        }
        // Exact integer div/rem/shl correspondence to mathematical operations.
        if let Some(&operation) = self.tables.integer_operation_by_decl.get(&declaration) {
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
                return int_eq(self, target, evidence);
            }
            if let (Some(lv), Some(rv)) =
                (self.closed_math_value(left), self.closed_math_value(right))
                && let Some(result_val) = closed_opaque_binary_op_value(operation, lv, rv)
            {
                let int = self.integer_constant()?;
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
                    (self.two_one, self.app_const1(ops.int_eq_bool_refl, left))
                } else {
                    let (_, _, _, cmp) = self.integer_compare_laws()?;
                    let le = self.le_refl(left)?;
                    if declaration == ops.int_le_bool {
                        (
                            self.two_one,
                            self.app_const(cmp.int_le_to_le_bool_true, &[left, right, le]),
                        )
                    } else {
                        (
                            self.two_zero,
                            self.app_const(cmp.int_le_to_lt_bool_false, &[left, right, le]),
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
                        (
                            self.two_one,
                            self.app_const(ops.int_eq_to_eq_bool_true, &[left, right, eq]),
                        )
                    } else {
                        let (_, _, _, cmp) = self.integer_compare_laws()?;
                        let (tag, lesser, greater) = if ord == std::cmp::Ordering::Less {
                            (self.two_zero, &left_value, &right_value)
                        } else {
                            (self.two_one, &right_value, &left_value)
                        };
                        let Some(strict_order) = self.big_lt_numeral(lesser, greater)? else {
                            return Ok(None);
                        };
                        let ne = self.pair(tag, strict_order);
                        (
                            self.two_zero,
                            self.app_const(cmp.int_ne_to_eq_bool_false, &[left, right, ne]),
                        )
                    }
                } else if declaration == ops.int_lt_bool {
                    let (_, _, _, cmp) = self.integer_compare_laws()?;
                    if ord == std::cmp::Ordering::Less {
                        let Some(lt) = self.big_lt_numeral(&left_value, &right_value)? else {
                            return Ok(None);
                        };
                        (
                            self.two_one,
                            self.app_const(cmp.int_lt_to_lt_bool_true, &[left, right, lt]),
                        )
                    } else {
                        let Some(le) = self.closed_literal_order(
                            false,
                            &right_value,
                            &left_value,
                            right,
                            left,
                        )?
                        else {
                            return Ok(None);
                        };
                        (
                            self.two_zero,
                            self.app_const(cmp.int_le_to_lt_bool_false, &[left, right, le]),
                        )
                    }
                } else {
                    let (_, _, _, cmp) = self.integer_compare_laws()?;
                    if ord != std::cmp::Ordering::Greater {
                        let Some(le) = self.closed_literal_order(
                            false,
                            &left_value,
                            &right_value,
                            left,
                            right,
                        )?
                        else {
                            return Ok(None);
                        };
                        (
                            self.two_one,
                            self.app_const(cmp.int_le_to_le_bool_true, &[left, right, le]),
                        )
                    } else {
                        let Some(gt) = self.big_lt_numeral(&right_value, &left_value)? else {
                            return Ok(None);
                        };
                        (
                            self.two_zero,
                            self.app_const(cmp.int_lt_to_le_bool_false, &[left, right, gt]),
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
        } = self.arena.node(term).owned(&self.arena)
        else {
            return None;
        };
        let Term::Apply {
            function: head,
            argument: left,
        } = self.arena.node(function).owned(&self.arena)
        else {
            return None;
        };
        let mathematical_kernel::KernelTerm::Constant { declaration, .. } = self.arena.node(head)
        else {
            return None;
        };
        (declaration == bw_ops.int_and).then_some((left, right))
    }

    fn nonneg_and_mask_side(
        &self,
        left: TermHandle,
        right: TermHandle,
    ) -> Option<(bool, TermHandle, TermHandle, BigInt)> {
        if let Some(mask_value) = self.closed_math_value(right)
            && !mask_value.is_negative()
        {
            Some((false, left, right, mask_value))
        } else if let Some(mask_value) = self.closed_math_value(left)
            && !mask_value.is_negative()
        {
            Some((true, right, left, mask_value))
        } else {
            None
        }
    }

    /// Discharge `int_and(x, c) <= r` (or `< r`) when `0 <= c <= r` (`c < r`) and
    /// `l <= int_and(x, c)` (or `<`) when `l <= 0` (`l < 0`) and `0 <= c`,
    /// commuting `int_and(c, x)` via `int_and_comm` when the nonnegative mask is on the left.
    pub(super) fn bitwise_and_closed_bound_inhabitant(
        &mut self,
        strict: bool,
        left: TermHandle,
        right: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let zero_big = BigInt::from_u64(0);
        if let (Some((and_left, and_right)), Some(right_val)) =
            (self.int_and_parts(left), self.closed_math_value(right))
            && let Some((commuted, other, mask_term, mask_val)) =
                self.nonneg_and_mask_side(and_left, and_right)
            && let Some(mask_rel_right) =
                self.closed_literal_order(strict, &mask_val, &right_val, mask_term, right)?
        {
            let (core, _, _, _, _, bw_laws) = self.integer_bitwise_laws()?;
            let zero_term = self.math_literal(zero_big.clone())?;
            let Some(zero_le_mask) =
                self.closed_literal_order(false, &zero_big, &mask_val, zero_term, mask_term)?
            else {
                return Ok(None);
            };
            let mut and_le_mask = self.app_const(
                bw_laws.int_and_le_right_any_left,
                &[other, mask_term, zero_le_mask],
            );
            if commuted {
                let int = self.constant(core.int);
                let comm_eq = self.app_const2(bw_laws.int_and_comm, mask_term, other);
                let swapped = self.int_and_terms(other, mask_term)?;
                let sym_eq = self.symmetry(int, left, swapped, comm_eq);
                and_le_mask =
                    self.ord_subst(false, true, swapped, left, mask_term, sym_eq, and_le_mask)?;
            }
            return self
                .ord_trans(
                    false,
                    strict,
                    left,
                    mask_term,
                    right,
                    and_le_mask,
                    mask_rel_right,
                )
                .map(Some);
        }
        if let (Some(left_val), Some((and_left, and_right))) =
            (self.closed_math_value(left), self.int_and_parts(right))
            && let Some((commuted, other, mask_term, mask_val)) =
                self.nonneg_and_mask_side(and_left, and_right)
        {
            let zero_term = self.math_literal(zero_big.clone())?;
            if let Some(left_rel_zero) =
                self.closed_literal_order(strict, &left_val, &zero_big, left, zero_term)?
            {
                let (core, _, _, _, _, bw_laws) = self.integer_bitwise_laws()?;
                let Some(zero_le_mask) =
                    self.closed_literal_order(false, &zero_big, &mask_val, zero_term, mask_term)?
                else {
                    return Ok(None);
                };
                let mut zero_le_and = self.app_const(
                    bw_laws.int_and_nonneg_any_left,
                    &[other, mask_term, zero_le_mask],
                );
                if commuted {
                    let int = self.constant(core.int);
                    let comm_eq = self.app_const2(bw_laws.int_and_comm, mask_term, other);
                    let swapped = self.int_and_terms(other, mask_term)?;
                    let sym_eq = self.symmetry(int, right, swapped, comm_eq);
                    zero_le_and = self.ord_subst(
                        false,
                        false,
                        swapped,
                        right,
                        zero_term,
                        sym_eq,
                        zero_le_and,
                    )?;
                }
                return self
                    .ord_trans(
                        strict,
                        false,
                        left,
                        zero_term,
                        right,
                        left_rel_zero,
                        zero_le_and,
                    )
                    .map(Some);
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
                    return Ok(Some(self.app_const1(order.int_add_zero_left, rt)));
                }
                BinaryOp::Add if r.is_zero() => {
                    let (_, order) = self.ensure_integer_order_laws()?;
                    return Ok(Some(self.app_const1(order.int_add_zero_right, lt)));
                }
                BinaryOp::Sub if r.is_zero() => {
                    let (_, order) = self.ensure_integer_order_laws()?;
                    return Ok(Some(self.app_const1(order.int_sub_zero, lt)));
                }
                BinaryOp::Sub if l == r => {
                    let (_, order) = self.ensure_integer_order_laws()?;
                    return Ok(Some(self.app_const1(order.int_sub_self_zero, lt)));
                }
                BinaryOp::Mul if l.to_u64() == Some(1) => {
                    let (_, _, mul) = self.ensure_integer_mul_laws()?;
                    return Ok(Some(self.app_const1(mul.int_mul_one_left, rt)));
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

    #[allow(clippy::too_many_arguments)]
    fn prove_closed_quot_side(
        &mut self,
        int: TermHandle,
        dividend: &BigInt,
        divisor: &BigInt,
        quotient: &BigInt,
        dividend_term: TermHandle,
        divisor_term: TermHandle,
        quotient_term: TermHandle,
        divisor_sign_bound: TermHandle,
        strict_case: bool,
        add_step: bool,
        product_on_left: bool,
        zero_on_left: bool,
        strict_law: u32,
        nonstrict_law: u32,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let (prod, prod_t, expr_t, eq_expr) = if strict_case {
            let Some(parts) = self.prove_closed_step_mul_eq(
                add_step,
                quotient,
                divisor,
                quotient_term,
                divisor_term,
            )?
            else {
                return Ok(None);
            };
            parts
        } else {
            let Some(parts) =
                self.prove_closed_mul_term_eq(quotient, divisor, quotient_term, divisor_term)?
            else {
                return Ok(None);
            };
            parts
        };
        let order_ev = if product_on_left {
            self.closed_literal_order(strict_case, &prod, dividend, prod_t, dividend_term)?
        } else {
            self.closed_literal_order(strict_case, dividend, &prod, dividend_term, prod_t)?
        };
        let Some(order_ev) = order_ev else {
            return Ok(None);
        };
        let sym = self.symmetry(int, expr_t, prod_t, eq_expr);
        let subst_order = self.ord_subst(
            strict_case,
            product_on_left,
            prod_t,
            expr_t,
            dividend_term,
            sym,
            order_ev,
        )?;
        if strict_case {
            let zero_big = BigInt::from_u64(0);
            let zero_t = self.math_literal(zero_big.clone())?;
            let zero_rel_q = if zero_on_left {
                self.closed_literal_order(false, &zero_big, quotient, zero_t, quotient_term)?
            } else {
                self.closed_literal_order(false, quotient, &zero_big, quotient_term, zero_t)?
            };
            let Some(zero_rel_q) = zero_rel_q else {
                return Ok(None);
            };
            Ok(Some(self.app_const(
                strict_law,
                &[
                    divisor_term,
                    dividend_term,
                    quotient_term,
                    zero_rel_q,
                    divisor_sign_bound,
                    subst_order,
                ],
            )))
        } else {
            Ok(Some(self.app_const(
                nonstrict_law,
                &[
                    divisor_term,
                    dividend_term,
                    quotient_term,
                    divisor_sign_bound,
                    subst_order,
                ],
            )))
        }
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
        let a_positive = !a.is_negative() && !a.is_zero();
        let a_negative = a.is_negative();
        let (le_upper, le_lower) = if !b.is_negative() {
            let one_big = BigInt::from_u64(1);
            let one_t = self.math_literal(one_big.clone())?;
            let Some(one_le_b) = self.closed_literal_order(false, &one_big, b, one_t, b_t)? else {
                return Ok(None);
            };
            let Some(upper) = self.prove_closed_quot_side(
                int,
                a,
                b,
                &quotient,
                a_t,
                b_t,
                q_t,
                one_le_b,
                a_positive,
                true,
                false,
                true,
                div_laws.int_quot_bound_pos_upper_strict,
                div_laws.int_quot_bound_pos_upper,
            )?
            else {
                return Ok(None);
            };
            let Some(lower) = self.prove_closed_quot_side(
                int,
                a,
                b,
                &quotient,
                a_t,
                b_t,
                q_t,
                one_le_b,
                a_negative,
                false,
                true,
                false,
                div_laws.int_quot_bound_pos_lower_strict,
                div_laws.int_quot_bound_pos_lower,
            )?
            else {
                return Ok(None);
            };
            (upper, lower)
        } else {
            let neg_one_big = BigInt::from_i64(-1);
            let neg_one_t = self.math_literal(neg_one_big.clone())?;
            let Some(b_le_neg1) =
                self.closed_literal_order(false, b, &neg_one_big, b_t, neg_one_t)?
            else {
                return Ok(None);
            };
            let Some(upper) = self.prove_closed_quot_side(
                int,
                a,
                b,
                &quotient,
                a_t,
                b_t,
                q_t,
                b_le_neg1,
                a_negative,
                true,
                true,
                true,
                div_laws.int_quot_bound_neg_upper_strict,
                div_laws.int_quot_bound_neg_upper,
            )?
            else {
                return Ok(None);
            };
            let Some(lower) = self.prove_closed_quot_side(
                int,
                a,
                b,
                &quotient,
                a_t,
                b_t,
                q_t,
                b_le_neg1,
                a_positive,
                false,
                false,
                false,
                div_laws.int_quot_bound_neg_lower_strict,
                div_laws.int_quot_bound_neg_lower,
            )?
            else {
                return Ok(None);
            };
            (upper, lower)
        };
        let eq = self.app_const(order.int_le_antisym, &[quot_t, q_t, le_upper, le_lower]);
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
        let eq_qr = self.app_const2(div_laws.int_quot_rem_eq, a_t, b_t);
        let eq_sum_sym = self.symmetry(int, sum_orig, sum_qb_rem, eq_sum_cong);
        let eq_qb_rem_a = self.transitivity(int, sum_qb_rem, sum_orig, a_t, eq_sum_sym, eq_qr);
        let eq_comm = self.app_const2(order.int_add_comm, rem_t, qb_t);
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
        let eq_cancel = self.app_const2(bin_add.int_sub_add_cancel_right, rem_t, qb_t);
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
        let quotient_le_floor = self.app_const(
            floor_laws.int_floor_div_lower,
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
        let floor_le_quotient = self.app_const(
            floor_laws.int_floor_div_upper,
            &[
                dividend_term,
                divisor_term,
                quotient_term,
                zero_lt_b,
                a_lt_expression,
            ],
        );

        let eq = self.app_const(
            order.int_le_antisym,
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
        let sym_add = self.symmetry(int, sum_t, hi_t, eq_add);
        let x_lt_sum = self.ord_subst(true, false, hi_t, sum_t, x_t, sym_add, x_lt_hi)?;
        Ok(Some(self.app_const(
            wrap_laws.int_wrap_range_id,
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

        let zero_side_eq = |denotation: &mut Self, left_is_zero: bool, arg: TermHandle| {
            let decl = match (is_and, left_is_zero) {
                (true, true) => bw_laws.int_and_zero_left,
                (true, false) => bw_laws.int_and_zero_right,
                (false, true) => bw_laws.int_or_zero_left,
                (false, false) => bw_laws.int_or_zero_right,
            };
            denotation.app_const1(decl, arg)
        };
        let applied_u128 =
            |denotation: &mut Self, value: u128| -> Result<TermHandle, BoundedDenotationError> {
                let mut current = zero;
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
                    cur_h = denotation.app_const(declaration, &[cur_t, next_t, eq_next, cur_h]);
                    cur_t = next_t;
                }
                Ok(cur_h)
            };

        let eq = if left_value == 0 {
            zero_side_eq(self, true, right_t)
        } else if right_value == 0 {
            zero_side_eq(self, false, left_t)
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
                zero_side_eq(self, true, b_hi_t)
            } else {
                zero_side_eq(self, false, a_hi_t)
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
                cur_eq = self.app_const(
                    step_declaration,
                    &[
                        next_a_t, next_b_t, next_res_t, a_hi_t, b_hi_t, res_hi_t, eq_a, eq_b, eq_r,
                        cur_ha, cur_hb, cur_eq,
                    ],
                );
                let nonneg_decl = |is_odd| {
                    if is_odd {
                        bw_laws.int_odd_nonneg
                    } else {
                        bw_laws.int_double_nonneg
                    }
                };
                cur_ha = self.app_const(nonneg_decl(a_odd), &[a_hi_t, next_a_t, eq_a, cur_ha]);
                cur_hb = self.app_const(nonneg_decl(b_odd), &[b_hi_t, next_b_t, eq_b, cur_hb]);
                a_hi_t = next_a_t;
                b_hi_t = next_b_t;
                res_hi_t = next_res_t;
                cur_res = next_res;
            }
            cur_eq
        };
        Ok(Some((result_term, eq)))
    }

    /// Discharge a `Two` equality goal from a conjunction (`Sigma`) of integer relations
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
        let is_two_lit = |denotation: &Self, term: TermHandle| {
            denotation
                .arena
                .structurally_equal(term, denotation.two_zero)
                || denotation
                    .arena
                    .structurally_equal(term, denotation.two_one)
        };
        for &(lty, lev) in &leaves {
            if let Some((carrier, left_term, right_term)) = self.identity_parts(lty)
                && self.arena.structurally_equal(carrier, self.two)
            {
                if is_two_lit(self, left_term) && !is_two_lit(self, right_term) {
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
                let (_, _, _, cmp) = self.integer_compare_laws()?;
                let mut push_cmp = |denotation: &mut Self,
                                    op_decl: u32,
                                    lemma_decl: u32,
                                    lhs: TermHandle,
                                    rhs: TermHandle,
                                    to_one: bool,
                                    proof: TermHandle| {
                    let from = denotation.app_const2(op_decl, lhs, rhs);
                    let evidence = denotation.app_const(lemma_decl, &[lhs, rhs, proof]);
                    let to = if to_one {
                        denotation.two_one
                    } else {
                        denotation.two_zero
                    };
                    push_eq(from, to, evidence);
                };
                match rel {
                    IntegerRelation::Equality { left, right } => {
                        let int = self.integer_constant()?;
                        let rev = self.symmetry(int, left, right, lev);
                        let le_lr = self.le_of_eq(left, right, lev)?;
                        let le_rl = self.le_of_eq(right, left, rev)?;
                        push_cmp(
                            self,
                            ops.int_eq_bool,
                            ops.int_eq_to_eq_bool_true,
                            left,
                            right,
                            true,
                            lev,
                        );
                        push_cmp(
                            self,
                            ops.int_eq_bool,
                            ops.int_eq_to_eq_bool_true,
                            right,
                            left,
                            true,
                            rev,
                        );
                        push_cmp(
                            self,
                            ops.int_le_bool,
                            cmp.int_le_to_le_bool_true,
                            left,
                            right,
                            true,
                            le_lr,
                        );
                        push_cmp(
                            self,
                            ops.int_le_bool,
                            cmp.int_le_to_le_bool_true,
                            right,
                            left,
                            true,
                            le_rl,
                        );
                        push_cmp(
                            self,
                            ops.int_lt_bool,
                            cmp.int_le_to_lt_bool_false,
                            left,
                            right,
                            false,
                            le_rl,
                        );
                        push_cmp(
                            self,
                            ops.int_lt_bool,
                            cmp.int_le_to_lt_bool_false,
                            right,
                            left,
                            false,
                            le_lr,
                        );
                    }
                    IntegerRelation::LessThan { left, right } => {
                        let le_lr = self.le_of_lt(left, right, lev)?;
                        let ne_lr = self.pair(self.two_zero, lev);
                        let ne_rl = self.pair(self.two_one, lev);
                        push_cmp(
                            self,
                            ops.int_lt_bool,
                            cmp.int_lt_to_lt_bool_true,
                            left,
                            right,
                            true,
                            lev,
                        );
                        push_cmp(
                            self,
                            ops.int_le_bool,
                            cmp.int_lt_to_le_bool_false,
                            right,
                            left,
                            false,
                            lev,
                        );
                        push_cmp(
                            self,
                            ops.int_le_bool,
                            cmp.int_le_to_le_bool_true,
                            left,
                            right,
                            true,
                            le_lr,
                        );
                        push_cmp(
                            self,
                            ops.int_lt_bool,
                            cmp.int_le_to_lt_bool_false,
                            right,
                            left,
                            false,
                            le_lr,
                        );
                        push_cmp(
                            self,
                            ops.int_eq_bool,
                            cmp.int_ne_to_eq_bool_false,
                            left,
                            right,
                            false,
                            ne_lr,
                        );
                        push_cmp(
                            self,
                            ops.int_eq_bool,
                            cmp.int_ne_to_eq_bool_false,
                            right,
                            left,
                            false,
                            ne_rl,
                        );
                    }
                    IntegerRelation::LessOrEqual { left, right } => {
                        push_cmp(
                            self,
                            ops.int_le_bool,
                            cmp.int_le_to_le_bool_true,
                            left,
                            right,
                            true,
                            lev,
                        );
                        push_cmp(
                            self,
                            ops.int_lt_bool,
                            cmp.int_le_to_lt_bool_false,
                            right,
                            left,
                            false,
                            lev,
                        );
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
                let swapped = self.swap_tagged_sum(zero_branch, one_branch, lev);
                let e_eq_lr = self.app_const(cmp.int_ne_to_eq_bool_false, &[zl, zr, lev]);
                let e_eq_rl = self.app_const(cmp.int_ne_to_eq_bool_false, &[zr, zl, swapped]);
                let eq_lr_t = self.app_const2(ops.int_eq_bool, zl, zr);
                let eq_rl_t = self.app_const2(ops.int_eq_bool, zr, zl);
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
            self.empty_eliminate(refuted_goal, absurd)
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
