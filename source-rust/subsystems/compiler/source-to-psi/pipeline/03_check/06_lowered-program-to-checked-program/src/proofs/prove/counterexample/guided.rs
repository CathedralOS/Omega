//! Disjunction-, bitfield-, and static-read-guided scalar model search.
//!
//! Runs only after the fast extremal and endpoint seed passes fail to find a
//! counterexample. Every proposed assignment is validated strictly against all
//! original assumptions, axioms, and the goal before returning `true`, so this
//! search can only prune provably-false searches and never weakens verification.

use super::*;

impl Prover<'_> {
    fn definition_rhs(&self, id: ValueId) -> Option<&ScalarTerm> {
        let fact_index = (*self.definitions.get(id)?)?;
        let (left, right) = self.facts[fact_index].proposition().as_equal()?;
        match (left, right) {
            (ScalarTerm::Value { id: lhs, .. }, rhs) if *lhs == id => Some(rhs),
            (lhs, ScalarTerm::Value { id: rhs, .. }) if *rhs == id => Some(lhs),
            _ => None,
        }
    }

    fn resolve_const_scalar(
        &self,
        term: &ScalarTerm,
        forced: &ValueRows<Option<ScalarTerm>>,
        depth: u8,
    ) -> Option<ScalarTerm> {
        if depth == 0 {
            return None;
        }
        match term {
            ScalarTerm::Boolean(_) | semantic_vocabulary::scalar_integer_literal!() => {
                Some(term.clone())
            }
            ScalarTerm::Value { id, .. } => {
                if let Some(Some(lit)) = forced.get(*id) {
                    return Some(lit.clone());
                }
                let rhs = self.definition_rhs(*id)?;
                self.resolve_const_scalar(rhs, forced, depth - 1)
            }
            _ => None,
        }
    }

    fn resolve_const_u128(
        &self,
        term: &ScalarTerm,
        forced: &ValueRows<Option<ScalarTerm>>,
        depth: u8,
    ) -> Option<(IntegerType, u128)> {
        let lit = self.resolve_const_scalar(term, forced, depth)?;
        let (integer, value) = lit.integer_value()?;
        let width = u32::from(integer.bits()?);
        if width == 0 || width > 128 {
            return None;
        }
        let all = width_mask_u128(width);
        let raw = match value {
            semantic_vocabulary::IntegerValue::Unsigned(v) => v & all,
            semantic_vocabulary::IntegerValue::Signed(v) => (v as u128) & all,
        };
        Some((integer, raw))
    }

    /// Recognize bitfield extractions like `v`, `v & mask`, `v >> shift`, and
    /// `(v >> shift) & mask` through SSA definitions. Returns
    /// `(base_value, integer_type, shift, post_shift_mask)`.
    fn extract_bitfield_view(
        &self,
        term: &ScalarTerm,
        forced: &ValueRows<Option<ScalarTerm>>,
        depth: u8,
    ) -> Option<(ValueId, IntegerType, u32, u128)> {
        if depth == 0 {
            return None;
        }
        match term {
            ScalarTerm::Value {
                id,
                scalar_type: ScalarType::Integer(integer),
            } => {
                let width = u32::from(integer.bits()?);
                if width == 0 || width > 128 {
                    return None;
                }
                if let Some(rhs) = self.definition_rhs(*id)
                    && let Some(inner) = self.extract_bitfield_view(rhs, forced, depth - 1)
                    && inner.1 == *integer
                {
                    return Some(inner);
                }
                Some((*id, *integer, 0, width_mask_u128(width)))
            }
            ScalarTerm::IntegerBitwiseAnd {
                scalar_type,
                left,
                right,
            } => {
                let width = u32::from(scalar_type.bits()?);
                if width == 0 || width > 128 {
                    return None;
                }
                if let Some((ty, mask)) = self.resolve_const_u128(right, forced, depth - 1)
                    && ty == *scalar_type
                    && let Some((id, base_ty, shift, base_mask)) =
                        self.extract_bitfield_view(left, forced, depth - 1)
                    && base_ty == *scalar_type
                {
                    return Some((id, base_ty, shift, base_mask & mask));
                }
                if let Some((ty, mask)) = self.resolve_const_u128(left, forced, depth - 1)
                    && ty == *scalar_type
                    && let Some((id, base_ty, shift, base_mask)) =
                        self.extract_bitfield_view(right, forced, depth - 1)
                    && base_ty == *scalar_type
                {
                    return Some((id, base_ty, shift, base_mask & mask));
                }
                None
            }
            ScalarTerm::ExactIntegerShiftRight {
                value_type,
                value,
                count,
                ..
            } => {
                let width = u32::from(value_type.bits()?);
                if width == 0 || width > 128 || is_signed_integer(*value_type) {
                    return None;
                }
                let (_, shift_raw) = self.resolve_const_u128(count, forced, depth - 1)?;
                let shift = u32::try_from(shift_raw).ok()?;
                if shift >= width {
                    return None;
                }
                let (id, base_ty, base_shift, base_mask) =
                    self.extract_bitfield_view(value, forced, depth - 1)?;
                if base_ty != *value_type {
                    return None;
                }
                let total_shift = base_shift.checked_add(shift)?;
                if total_shift >= width {
                    return None;
                }
                Some((id, base_ty, total_shift, base_mask >> shift))
            }
            _ => None,
        }
    }

    fn collect_term_truth(
        &self,
        term: &ScalarTerm,
        polarity: bool,
        hints: &mut GuidedHints,
        depth: u8,
    ) -> bool {
        if depth == 0 {
            return true;
        }
        match term {
            ScalarTerm::Boolean(value) => *value == polarity,
            ScalarTerm::Value {
                id,
                scalar_type: ScalarType::Boolean,
            } => {
                if let Some(rhs) = self.definition_rhs(*id) {
                    return self.collect_term_truth(rhs, polarity, hints, depth - 1);
                }
                hints.force_value(*id, ScalarTerm::Boolean(polarity))
            }
            ScalarTerm::BooleanNot { operand } => {
                self.collect_term_truth(operand, !polarity, hints, depth - 1)
            }
            ScalarTerm::BooleanEqual { left, right } => {
                if let Some(ScalarTerm::Boolean(lit)) =
                    self.resolve_const_scalar(right, &hints.forced, depth - 1)
                {
                    return self.collect_term_truth(left, polarity == lit, hints, depth - 1);
                }
                if let Some(ScalarTerm::Boolean(lit)) =
                    self.resolve_const_scalar(left, &hints.forced, depth - 1)
                {
                    return self.collect_term_truth(right, polarity == lit, hints, depth - 1);
                }
                if !polarity
                    && let (ScalarTerm::Value { id: a, .. }, ScalarTerm::Value { id: b, .. }) =
                        (left.as_ref(), right.as_ref())
                {
                    let a = self.unwrap_value_alias(*a);
                    let b = self.unwrap_value_alias(*b);
                    if a != b && hints.distinct_booleans.len() < 16 {
                        hints.distinct_booleans.push((a, b));
                    }
                }
                true
            }
            ScalarTerm::IntegerEqual {
                scalar_type,
                left,
                right,
            } => self.collect_integer_equality_hint(
                *scalar_type,
                left,
                right,
                polarity,
                hints,
                depth - 1,
            ),
            ScalarTerm::IntegerLessThan {
                scalar_type,
                left,
                right,
            } => {
                if polarity {
                    self.collect_integer_order_hint(
                        *scalar_type,
                        left,
                        right,
                        true,
                        hints,
                        depth - 1,
                    )
                } else {
                    self.collect_integer_order_hint(
                        *scalar_type,
                        right,
                        left,
                        false,
                        hints,
                        depth - 1,
                    )
                }
            }
            ScalarTerm::IntegerLessOrEqual {
                scalar_type,
                left,
                right,
            } => {
                if polarity {
                    self.collect_integer_order_hint(
                        *scalar_type,
                        left,
                        right,
                        false,
                        hints,
                        depth - 1,
                    )
                } else {
                    self.collect_integer_order_hint(
                        *scalar_type,
                        right,
                        left,
                        true,
                        hints,
                        depth - 1,
                    )
                }
            }
            _ => true,
        }
    }

    fn unwrap_value_alias(&self, mut id: ValueId) -> ValueId {
        for _ in 0..8 {
            if let Some(ScalarTerm::Value { id: next, .. }) = self.definition_rhs(id) {
                id = *next;
            } else {
                break;
            }
        }
        id
    }

    fn extract_variable_bitand(&self, term: &ScalarTerm, depth: u8) -> Option<(ValueId, ValueId)> {
        if depth == 0 {
            return None;
        }
        match term {
            ScalarTerm::Value { id, .. } => {
                let rhs = self.definition_rhs(*id)?;
                self.extract_variable_bitand(rhs, depth - 1)
            }
            ScalarTerm::IntegerBitwiseAnd { left, right, .. } => {
                let ScalarTerm::Value { id: a, .. } = left.as_ref() else {
                    return None;
                };
                let ScalarTerm::Value { id: b, .. } = right.as_ref() else {
                    return None;
                };
                Some((self.unwrap_value_alias(*a), self.unwrap_value_alias(*b)))
            }
            _ => None,
        }
    }

    fn has_computed_definition(&self, id: ValueId) -> bool {
        self.definition_rhs(id)
            .is_some_and(|rhs| !matches!(rhs, ScalarTerm::Value { .. }))
    }

    fn collect_integer_equality_hint(
        &self,
        integer: IntegerType,
        left: &ScalarTerm,
        right: &ScalarTerm,
        equal: bool,
        hints: &mut GuidedHints,
        depth: u8,
    ) -> bool {
        let Some(width) = integer.bits().map(u32::from) else {
            return true;
        };
        if width == 0 || width > 128 {
            return true;
        }
        let all = width_mask_u128(width);
        for (expr, other) in [(left, right), (right, left)] {
            let Some((ty, raw)) = self.resolve_const_u128(other, &hints.forced, depth) else {
                continue;
            };
            if ty != integer {
                continue;
            }
            if let ScalarTerm::Value { id, .. } = expr {
                let target = self.unwrap_value_alias(*id);
                if !self.has_computed_definition(target) {
                    if equal {
                        if let Some(lit) = scalar_from_raw(integer, raw) {
                            return hints.force_value(target, lit);
                        }
                    } else {
                        hints.require_not_equal(target, integer, raw);
                    }
                    return true;
                }
            }
            if let Some((base_id, base_ty, shift, mask)) =
                self.extract_bitfield_view(expr, &hints.forced, depth)
                && base_ty == integer
            {
                let shifted_mask = (mask << shift) & all;
                if equal {
                    if (raw & !mask) != 0 {
                        return false;
                    }
                    let shifted_val = ((raw & mask) << shift) & shifted_mask;
                    return hints.require_bits(base_id, integer, shifted_mask, shifted_val);
                } else if raw == 0 && shifted_mask != 0 {
                    return hints.require_nonzero(base_id, integer, shifted_mask);
                } else if shift == 0 && mask == all {
                    hints.require_not_equal(base_id, integer, raw);
                }
                return true;
            }
            if raw == 0
                && let Some((a_id, b_id)) = self.extract_variable_bitand(expr, depth)
            {
                if !equal {
                    let ok_a = hints.require_nonzero(a_id, integer, 1);
                    let ok_b = a_id == b_id || hints.require_nonzero(b_id, integer, 1);
                    return ok_a && ok_b;
                } else if !self.has_computed_definition(a_id)
                    && hints.require_bits(a_id, integer, 1, 0)
                {
                    return true;
                } else if a_id != b_id && !self.has_computed_definition(b_id) {
                    return hints.require_bits(b_id, integer, 1, 0);
                }
                return true;
            }
        }
        if !equal
            && let (ScalarTerm::Value { id: a, .. }, ScalarTerm::Value { id: b, .. }) =
                (left, right)
        {
            let a = self.unwrap_value_alias(*a);
            let b = self.unwrap_value_alias(*b);
            if a != b && hints.distinct_pairs.len() < 16 {
                hints.distinct_pairs.push((a, b, integer));
            }
        }
        true
    }

    fn collect_integer_order_hint(
        &self,
        integer: IntegerType,
        left: &ScalarTerm,
        right: &ScalarTerm,
        strict: bool,
        hints: &mut GuidedHints,
        depth: u8,
    ) -> bool {
        let Some(width) = integer.bits().map(u32::from) else {
            return true;
        };
        if width == 0 || width > 128 {
            return true;
        }
        let all = width_mask_u128(width);
        // `left < right` or `left <= right` with constant `right` -> upper bound on `left`.
        if let Some((ty, raw)) = self.resolve_const_u128(right, &hints.forced, depth)
            && ty == integer
            && let ScalarTerm::Value { id, .. } = left
        {
            let target = self.unwrap_value_alias(*id);
            if !self.has_computed_definition(target) {
                return hints.tighten_upper(target, integer, raw, strict);
            }
        }
        // `left < right` or `left <= right` with constant `left` -> lower bound on `right`.
        if let Some((ty, raw)) = self.resolve_const_u128(left, &hints.forced, depth)
            && ty == integer
        {
            if let ScalarTerm::Value { id, .. } = right {
                let target = self.unwrap_value_alias(*id);
                if !self.has_computed_definition(target) {
                    return hints.tighten_lower(target, integer, raw, strict);
                }
            }
            if raw == 0
                && strict
                && !is_signed_integer(integer)
                && let Some((base_id, base_ty, shift, mask)) =
                    self.extract_bitfield_view(right, &hints.forced, depth)
                && base_ty == integer
            {
                let shifted_mask = (mask << shift) & all;
                if shifted_mask != 0 {
                    return hints.require_nonzero(base_id, integer, shifted_mask);
                }
            }
        }
        true
    }

    fn collect_proposition_hints(
        &self,
        prop: &Proposition,
        hints: &mut GuidedHints,
        expand_nested_disj: bool,
        depth: u8,
    ) -> bool {
        if depth == 0 {
            return true;
        }
        match prop {
            Proposition::Falsehood => false,
            Proposition::Truth => true,
            Proposition::Conjunction(parts) => parts.iter().all(|part| {
                self.collect_proposition_hints(part, hints, expand_nested_disj, depth - 1)
            }),
            Proposition::Disjunction(parts) => {
                if !expand_nested_disj {
                    return true;
                }
                for part in parts {
                    let mut branch_hints = hints.clone();
                    if self.collect_proposition_hints(part, &mut branch_hints, true, depth - 1) {
                        *hints = branch_hints;
                        return true;
                    }
                }
                false
            }
            Proposition::Equal(left, right) => {
                if let ScalarTerm::Integer { scalar_type, .. }
                | ScalarTerm::Value {
                    scalar_type: ScalarType::Integer(scalar_type),
                    ..
                } = left
                {
                    let integer = *scalar_type;
                    if let (
                        ScalarTerm::Value { id: res, .. },
                        ScalarTerm::ExactIntegerMultiply {
                            left: a, right: b, ..
                        },
                    )
                    | (
                        ScalarTerm::ExactIntegerMultiply {
                            left: a, right: b, ..
                        },
                        ScalarTerm::Value { id: res, .. },
                    ) = (left, right)
                        && let (
                            ScalarTerm::Value { id: a_id, .. },
                            ScalarTerm::Value { id: b_id, .. },
                        ) = (a.as_ref(), b.as_ref())
                    {
                        hints.join_arith.push(JoinArithmeticHint {
                            kind: JoinArithmeticKind::Multiply,
                            result: *res,
                            left: *a_id,
                            right: *b_id,
                            integer,
                        });
                    } else if let (
                        ScalarTerm::Value { id: res, .. },
                        ScalarTerm::ExactIntegerAdd {
                            left: a, right: b, ..
                        },
                    )
                    | (
                        ScalarTerm::ExactIntegerAdd {
                            left: a, right: b, ..
                        },
                        ScalarTerm::Value { id: res, .. },
                    ) = (left, right)
                        && let (
                            ScalarTerm::Value { id: a_id, .. },
                            ScalarTerm::Value { id: b_id, .. },
                        ) = (a.as_ref(), b.as_ref())
                    {
                        hints.join_arith.push(JoinArithmeticHint {
                            kind: JoinArithmeticKind::Add,
                            result: *res,
                            left: *a_id,
                            right: *b_id,
                            integer,
                        });
                    } else if let (
                        ScalarTerm::Value { id: res, .. },
                        ScalarTerm::ExactIntegerSubtract {
                            left: a, right: b, ..
                        },
                    )
                    | (
                        ScalarTerm::ExactIntegerSubtract {
                            left: a, right: b, ..
                        },
                        ScalarTerm::Value { id: res, .. },
                    ) = (left, right)
                        && let (
                            ScalarTerm::Value { id: a_id, .. },
                            ScalarTerm::Value { id: b_id, .. },
                        ) = (a.as_ref(), b.as_ref())
                    {
                        hints.join_arith.push(JoinArithmeticHint {
                            kind: JoinArithmeticKind::Subtract,
                            result: *res,
                            left: *a_id,
                            right: *b_id,
                            integer,
                        });
                    }
                    return self.collect_integer_equality_hint(
                        integer,
                        left,
                        right,
                        true,
                        hints,
                        depth - 1,
                    );
                }
                if left.scalar_type() == ScalarType::Boolean {
                    if let Some(ScalarTerm::Boolean(lit)) =
                        self.resolve_const_scalar(right, &hints.forced, depth - 1)
                    {
                        return self.collect_term_truth(left, lit, hints, depth - 1);
                    }
                    if let Some(ScalarTerm::Boolean(lit)) =
                        self.resolve_const_scalar(left, &hints.forced, depth - 1)
                    {
                        return self.collect_term_truth(right, lit, hints, depth - 1);
                    }
                }
                if let Some(integer) = left.scalar_type().as_integer() {
                    return self.collect_integer_equality_hint(
                        integer,
                        left,
                        right,
                        true,
                        hints,
                        depth - 1,
                    );
                }
                true
            }
            Proposition::LessThan(left, right) => {
                if let Some(integer) = left.scalar_type().as_integer() {
                    return self.collect_integer_order_hint(
                        integer,
                        left,
                        right,
                        true,
                        hints,
                        depth - 1,
                    );
                }
                true
            }
            Proposition::LessOrEqual(left, right) => {
                if let Some(integer) = left.scalar_type().as_integer() {
                    return self.collect_integer_order_hint(
                        integer,
                        left,
                        right,
                        false,
                        hints,
                        depth - 1,
                    );
                }
                true
            }
            Proposition::Implication {
                premise,
                conclusion,
            } if **conclusion == Proposition::Falsehood => match premise.as_ref() {
                Proposition::Equal(left, right) => {
                    if let Some(integer) = left.scalar_type().as_integer() {
                        return self.collect_integer_equality_hint(
                            integer,
                            left,
                            right,
                            false,
                            hints,
                            depth - 1,
                        );
                    }
                    if left.scalar_type() == ScalarType::Boolean {
                        if let Some(ScalarTerm::Boolean(lit)) =
                            self.resolve_const_scalar(right, &hints.forced, depth - 1)
                        {
                            return self.collect_term_truth(left, !lit, hints, depth - 1);
                        }
                        if let Some(ScalarTerm::Boolean(lit)) =
                            self.resolve_const_scalar(left, &hints.forced, depth - 1)
                        {
                            return self.collect_term_truth(right, !lit, hints, depth - 1);
                        }
                    }
                    true
                }
                Proposition::LessThan(left, right) => {
                    if let Some(integer) = left.scalar_type().as_integer() {
                        return self.collect_integer_order_hint(
                            integer,
                            right,
                            left,
                            false,
                            hints,
                            depth - 1,
                        );
                    }
                    true
                }
                Proposition::LessOrEqual(left, right) => {
                    if let Some(integer) = left.scalar_type().as_integer() {
                        return self.collect_integer_order_hint(
                            integer,
                            right,
                            left,
                            true,
                            hints,
                            depth - 1,
                        );
                    }
                    true
                }
                _ => true,
            },
            _ => true,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn try_guided_assignment(
        &self,
        prep: &AssignmentPrep,
        seeds: &[Seed],
        hints: &GuidedHints,
        upper: bool,
        stagger: bool,
        has_structural_reads: bool,
        goal: &Proposition,
        observe: Option<ValueId>,
    ) -> Result<Option<semantic_vocabulary::IntegerValue>, Option<usize>> {
        let extremal = |id: ValueId| {
            if prep.is_defined.get(id) == Some(&true) {
                return None;
            }
            let ty = self.values.scalar_type(id)?;
            match ty {
                ScalarType::Boolean => Some(ScalarTerm::Boolean(upper)),
                ScalarType::Integer(integer) if integer.bits().is_some() => {
                    let direction = if upper {
                        Direction::Upper
                    } else {
                        Direction::Lower
                    };
                    if let Some(Slot::Done(Some(bound))) = self
                        .bounds
                        .as_ref()
                        .and_then(|bounds| bounds.get(id))
                        .map(|slots| &slots[direction.index()])
                    {
                        return bound.literal.scalar(integer);
                    }
                    Interval::carrier_endpoint(integer, upper)?.scalar(integer)
                }
                _ => None,
            }
        };
        let mut values = prep.base_values.clone();
        let mut read_values: Vec<(StructuralReadKey, ScalarTerm)> = Vec::new();
        // 1. Apply explicit constant hints and synthesized bitfields (including
        //    on non-entry storage contents whose only definition is a disjunction
        //    axiom such as an array load).
        for position in 0..self.values.count() {
            let Some(id) = self.values.identity(position) else {
                continue;
            };
            if self.has_computed_definition(id) {
                continue;
            }
            if let Some(Some(lit)) = hints.forced.get(id)
                && let Some(slot) = values.get_mut(id)
                && slot.is_none()
            {
                *slot = Some(lit.clone());
                continue;
            }
            if let Some(Some(bits)) = hints.bitfields.get(id)
                && let Some(lit) = bits.synthesize(upper)
                && let Some(slot) = values.get_mut(id)
                && slot.is_none()
            {
                *slot = Some(lit);
            }
        }
        // Apply two-variable boolean disequality hints (`a != b`).
        for &(a, b) in &hints.distinct_booleans {
            if self.has_computed_definition(a) || self.has_computed_definition(b) {
                continue;
            }
            let a_val = values.get(a).and_then(Option::as_ref).cloned();
            let b_val = values.get(b).and_then(Option::as_ref).cloned();
            match (a_val, b_val) {
                (None, None) => {
                    if let Some(slot) = values.get_mut(a) {
                        *slot = Some(ScalarTerm::Boolean(upper));
                    }
                    if let Some(slot) = values.get_mut(b) {
                        *slot = Some(ScalarTerm::Boolean(!upper));
                    }
                }
                (Some(ScalarTerm::Boolean(v)), None) => {
                    if let Some(slot) = values.get_mut(b) {
                        *slot = Some(ScalarTerm::Boolean(!v));
                    }
                }
                (None, Some(ScalarTerm::Boolean(v))) => {
                    if let Some(slot) = values.get_mut(a) {
                        *slot = Some(ScalarTerm::Boolean(!v));
                    }
                }
                _ => {}
            }
        }
        // Apply two-variable disequality hints (`a != b`) by giving distinct values.
        for &(a, b, integer) in &hints.distinct_pairs {
            if self.has_computed_definition(a) || self.has_computed_definition(b) {
                continue;
            }
            let a_val = values.get(a).and_then(Option::as_ref).cloned();
            let b_val = values.get(b).and_then(Option::as_ref).cloned();
            match (a_val, b_val) {
                (None, None) => {
                    let (first_raw, second_raw) = if upper {
                        (1u128, 2u128)
                    } else {
                        (0u128, 1u128)
                    };
                    if let (Some(la), Some(lb)) = (
                        scalar_from_raw(integer, first_raw),
                        scalar_from_raw(integer, second_raw),
                    ) {
                        if let Some(slot) = values.get_mut(a) {
                            *slot = Some(la);
                        }
                        if let Some(slot) = values.get_mut(b) {
                            *slot = Some(lb);
                        }
                    }
                }
                (Some(existing), None) => {
                    if let Some((_, raw)) = self.resolve_const_u128(&existing, &values, 2)
                        && let Some(other) = scalar_from_raw(integer, raw.wrapping_add(1))
                        && let Some(slot) = values.get_mut(b)
                    {
                        *slot = Some(other);
                    }
                }
                (None, Some(existing)) => {
                    if let Some((_, raw)) = self.resolve_const_u128(&existing, &values, 2)
                        && let Some(other) = scalar_from_raw(integer, raw.wrapping_add(1))
                        && let Some(slot) = values.get_mut(a)
                    {
                        *slot = Some(other);
                    }
                }
                (Some(_), Some(_)) => {}
            }
        }
        // Invert join-defined arithmetic (`res == a * b`, `a + b`, `a - b`) when
        // `res` has a tight interval target from downstream guards.
        for arith in &hints.join_arith {
            let Some(Some(target)) = hints.intervals.get(arith.result) else {
                continue;
            };
            let left_range = hints
                .intervals
                .get(arith.left)
                .and_then(Option::as_ref)
                .cloned()
                .or_else(|| TightRange::carrier(arith.integer));
            let right_range = hints
                .intervals
                .get(arith.right)
                .and_then(Option::as_ref)
                .cloned()
                .or_else(|| TightRange::carrier(arith.integer));
            let (Some(left_range), Some(right_range)) = (left_range, right_range) else {
                continue;
            };
            if let Some((a_lit, b_lit)) =
                solve_join_arithmetic(arith.kind, target, &left_range, &right_range, upper)
            {
                if prep.is_defined.get(arith.left) != Some(&true)
                    && let Some(slot) = values.get_mut(arith.left)
                    && slot.is_none()
                {
                    *slot = Some(a_lit);
                }
                if prep.is_defined.get(arith.right) != Some(&true)
                    && let Some(slot) = values.get_mut(arith.right)
                    && slot.is_none()
                {
                    *slot = Some(b_lit);
                }
            }
        }
        let mut stagger_offset = 0u128;
        for position in 0..self.values.count() {
            let Some(id) = self.values.identity(position) else {
                continue;
            };
            if prep.is_defined.get(id) == Some(&true) {
                continue;
            }
            if values.get(id).and_then(Option::as_ref).is_some() {
                continue;
            }
            if let Some(Some(range)) = hints.intervals.get(id) {
                if hints.is_join_output(id) && !range.is_point() {
                    continue;
                }
                let picked = if stagger {
                    let offset = stagger_offset;
                    stagger_offset = stagger_offset.saturating_add(1);
                    range.pick_staggered(offset, upper)
                } else {
                    range.pick(upper)
                };
                if let Some(lit) = picked
                    && let Some(slot) = values.get_mut(id)
                {
                    *slot = Some(lit);
                }
            }
        }
        for seed in seeds {
            let chosen = seed.endpoints[usize::from(upper)].as_ref();
            if let Some(endpoint) = chosen
                && prep.is_defined.get(seed.value) != Some(&true)
                && !hints.is_join_output(seed.value)
                && let Some(slot) = values.get_mut(seed.value)
                && slot.is_none()
            {
                *slot = Some(endpoint.clone());
            }
        }
        for fact in &self.facts {
            let Proposition::Disjunction(parts) = fact.proposition() else {
                continue;
            };
            let Some(names) = distinct_positive_boolean_choice(parts) else {
                continue;
            };
            if names
                .iter()
                .any(|id| self.definitions.get(*id).is_some_and(Option::is_some))
            {
                continue;
            }
            let set = |id: &ValueId| values.get(*id).and_then(Option::as_ref);
            let chosen = names
                .iter()
                .position(|id| set(id) == Some(&ScalarTerm::Boolean(true)))
                .or_else(|| {
                    let open = |id: &ValueId| set(id) != Some(&ScalarTerm::Boolean(false));
                    if upper {
                        names.iter().rposition(open)
                    } else {
                        names.iter().position(open)
                    }
                });
            let Some(chosen) = chosen else {
                continue;
            };
            for (position, id) in names.iter().enumerate() {
                if let Some(slot) = values.get_mut(*id)
                    && slot.is_none()
                {
                    *slot = Some(ScalarTerm::Boolean(position == chosen));
                }
            }
        }
        // 2. Propagate SSA equations strictly (no extremal fallback yet) interleaved
        //    with filling join-defined SSA outputs and static array-load aliases
        //    from non-falsified disjunction arms.
        let no_fallback = |_: ValueId| None;
        for _ in 0..8 {
            prep.equation_graph
                .propagate_values(self, &mut values, &no_fallback);
            if !self.fill_disjunction_join_outputs(
                &mut values,
                &mut read_values,
                &hints.intervals,
                None,
                None,
                upper,
                has_structural_reads,
            ) {
                break;
            }
        }
        // 3. Fill remaining non-defined inputs via `extremal`, resolve array-load
        //    and join-output disjunctions using concrete extremal values, and
        //    finish equation propagation.
        for _ in 0..4 {
            let changed = self.fill_disjunction_join_outputs(
                &mut values,
                &mut read_values,
                &hints.intervals,
                Some(&extremal),
                Some(upper),
                upper,
                has_structural_reads,
            );
            prep.equation_graph
                .propagate_values(self, &mut values, &extremal);
            if !changed {
                break;
            }
        }
        let assigned = |id: ValueId| values.get(id)?.clone().or_else(|| extremal(id));
        let eval = |p: &Proposition| -> Option<bool> {
            if has_structural_reads {
                eval_prop_with_reads(p, &assigned, &read_values, Some(upper))
            } else {
                known_predicate_with_literals(p, assigned)
            }
        };
        if eval(goal) != Some(false) {
            return Err(None);
        }
        for (index, assumption) in self.assumptions.iter().enumerate() {
            if eval(assumption) != Some(true) {
                return Err(Some(index));
            }
        }
        for axiom in self.axioms {
            if eval(axiom) != Some(true) {
                return Err(None);
            }
        }
        Ok(observe.and_then(|id| assigned(id)?.integer_value().map(|(_, n)| n)))
    }

    #[allow(clippy::too_many_arguments)]
    fn fill_disjunction_join_outputs(
        &self,
        values: &mut ValueRows<Option<ScalarTerm>>,
        read_values: &mut Vec<(StructuralReadKey, ScalarTerm)>,
        intervals: &ValueRows<Option<TightRange>>,
        fallback: Option<&dyn Fn(ValueId) -> Option<ScalarTerm>>,
        read_upper: Option<bool>,
        prefer_last_arm: bool,
        has_structural_reads: bool,
    ) -> bool {
        let mut changed = false;
        for assumption in self.assumptions.iter().chain(self.axioms) {
            let Proposition::Disjunction(arms) = assumption else {
                continue;
            };
            let eval_now = |p: &Proposition,
                            vals: &ValueRows<Option<ScalarTerm>>,
                            reads: &[(StructuralReadKey, ScalarTerm)]|
             -> Option<bool> {
                let lookup = |id: ValueId| {
                    vals.get(id)
                        .and_then(Option::as_ref)
                        .cloned()
                        .or_else(|| fallback.and_then(|f| f(id)))
                };
                if has_structural_reads {
                    eval_prop_with_reads(p, &lookup, reads, None)
                } else {
                    known_predicate_with_literals(p, lookup)
                }
            };
            if eval_now(assumption, values, read_values) == Some(true) {
                continue;
            }
            let find_arm = |require_interval: bool| {
                let matches = |arm: &&Proposition| {
                    eval_now(arm, values, read_values) != Some(false)
                        && (!require_interval || arm_compatible_with_intervals(arm, intervals, 4))
                };
                if prefer_last_arm {
                    arms.iter().rev().find(matches)
                } else {
                    arms.iter().find(matches)
                }
            };
            let chosen_arm = find_arm(true).or_else(|| find_arm(false));
            if let Some(arm) = chosen_arm
                && self.assign_arm_equalities(
                    arm,
                    values,
                    read_values,
                    fallback,
                    read_upper,
                    has_structural_reads,
                    6,
                )
            {
                changed = true;
            }
        }
        changed
    }

    #[allow(clippy::too_many_arguments)]
    fn assign_arm_equalities(
        &self,
        prop: &Proposition,
        values: &mut ValueRows<Option<ScalarTerm>>,
        read_values: &mut Vec<(StructuralReadKey, ScalarTerm)>,
        fallback: Option<&dyn Fn(ValueId) -> Option<ScalarTerm>>,
        read_upper: Option<bool>,
        has_structural_reads: bool,
        depth: u8,
    ) -> bool {
        if depth == 0 {
            return false;
        }
        let lookup = |id: ValueId, vals: &ValueRows<Option<ScalarTerm>>| {
            vals.get(id)
                .and_then(Option::as_ref)
                .cloned()
                .or_else(|| fallback.and_then(|f| f(id)))
        };
        match prop {
            Proposition::Conjunction(parts) => {
                let mut changed = false;
                for part in parts {
                    if self.assign_arm_equalities(
                        part,
                        values,
                        read_values,
                        fallback,
                        read_upper,
                        has_structural_reads,
                        depth - 1,
                    ) {
                        changed = true;
                    }
                }
                changed
            }
            Proposition::Disjunction(parts) => {
                let eval_part = |p: &Proposition| {
                    let lv = |id: ValueId| lookup(id, values);
                    if has_structural_reads {
                        eval_prop_with_reads(p, &lv, read_values, None)
                    } else {
                        known_predicate_with_literals(p, lv)
                    }
                };
                if eval_part(prop) == Some(true) {
                    return false;
                }
                for part in parts {
                    if eval_part(part) == Some(false) {
                        continue;
                    }
                    return self.assign_arm_equalities(
                        part,
                        values,
                        read_values,
                        fallback,
                        read_upper,
                        has_structural_reads,
                        depth - 1,
                    );
                }
                false
            }
            Proposition::Equal(left, right) => {
                // Static structural read binding (`Value(id) == StructuralRead { .. }`).
                for (val_side, read_side) in [(left, right), (right, left)] {
                    if let ScalarTerm::StructuralRead {
                        root,
                        path,
                        scalar_type,
                    } = read_side
                        && is_static_read_path(path)
                    {
                        let existing_read = find_read_value(read_values, *root, path, *scalar_type);
                        if let ScalarTerm::Value { id, .. } = val_side {
                            let val_now = lookup(*id, values);
                            match (val_now, existing_read) {
                                (Some(lit), None) if lit.scalar_type() == *scalar_type => {
                                    read_values.push((
                                        StructuralReadKey {
                                            root: *root,
                                            path: path.clone(),
                                            scalar_type: *scalar_type,
                                        },
                                        lit,
                                    ));
                                    return true;
                                }
                                (None, Some(lit)) if !self.has_computed_definition(*id) => {
                                    if let Some(slot) = values.get_mut(*id) {
                                        *slot = Some(lit);
                                        return true;
                                    }
                                }
                                (None, None)
                                    if !self.has_computed_definition(*id)
                                        && let Some(upper) = read_upper
                                        && let Some(lit) =
                                            scalar_type_extremal(*scalar_type, upper) =>
                                {
                                    read_values.push((
                                        StructuralReadKey {
                                            root: *root,
                                            path: path.clone(),
                                            scalar_type: *scalar_type,
                                        },
                                        lit.clone(),
                                    ));
                                    if let Some(slot) = values.get_mut(*id) {
                                        *slot = Some(lit);
                                    }
                                    return true;
                                }
                                _ => {}
                            }
                        } else if existing_read.is_none()
                            && let Some(lit) =
                                known_scalar_literal_with(val_side, |v| lookup(v, values))
                            && lit.scalar_type() == *scalar_type
                        {
                            read_values.push((
                                StructuralReadKey {
                                    root: *root,
                                    path: path.clone(),
                                    scalar_type: *scalar_type,
                                },
                                lit,
                            ));
                            return true;
                        }
                    }
                }
                for (lhs, rhs) in [(left, right), (right, left)] {
                    let ScalarTerm::Value { id, .. } = lhs else {
                        continue;
                    };
                    if self.has_computed_definition(*id) {
                        continue;
                    }
                    if values.get(*id).and_then(Option::as_ref).is_some() {
                        continue;
                    }
                    if let Some(calculated) = known_scalar_literal_with(rhs, |v| lookup(v, values))
                        && let Some(slot) = values.get_mut(*id)
                    {
                        *slot = Some(calculated);
                        return true;
                    }
                }
                false
            }
            _ => false,
        }
    }

    fn collect_negated_goal_hints(&self, goal: &Proposition, hints: &mut GuidedHints) -> bool {
        match goal {
            Proposition::Falsehood => true,
            Proposition::Truth => false,
            Proposition::LessOrEqual(left, right) => self.collect_proposition_hints(
                &Proposition::LessThan(right.clone(), left.clone()),
                hints,
                false,
                8,
            ),
            Proposition::LessThan(left, right) => self.collect_proposition_hints(
                &Proposition::LessOrEqual(right.clone(), left.clone()),
                hints,
                false,
                8,
            ),
            Proposition::Equal(left, right) => match left.scalar_type() {
                ScalarType::Boolean => {
                    if let Some(ScalarTerm::Boolean(lit)) =
                        self.resolve_const_scalar(right, &hints.forced, 8)
                    {
                        self.collect_term_truth(left, !lit, hints, 8)
                    } else if let Some(ScalarTerm::Boolean(lit)) =
                        self.resolve_const_scalar(left, &hints.forced, 8)
                    {
                        self.collect_term_truth(right, !lit, hints, 8)
                    } else {
                        if let (ScalarTerm::Value { id: a, .. }, ScalarTerm::Value { id: b, .. }) =
                            (left, right)
                        {
                            let a = self.unwrap_value_alias(*a);
                            let b = self.unwrap_value_alias(*b);
                            if a != b && hints.distinct_booleans.len() < 16 {
                                hints.distinct_booleans.push((a, b));
                            }
                        }
                        true
                    }
                }
                ScalarType::Integer(integer) => {
                    self.collect_integer_equality_hint(integer, left, right, false, hints, 8)
                }
                _ => true,
            },
            Proposition::Disjunction(parts) => parts
                .iter()
                .all(|part| self.collect_negated_goal_hints(part, hints)),
            _ => true,
        }
    }

    pub(super) fn fill_guided_endpoint_models(
        &self,
        id: ValueId,
        integer: IntegerType,
        prep: &AssignmentPrep,
        seeds: &[Seed],
        candidates: &[semantic_vocabulary::IntegerValue],
        models: &mut [Option<semantic_vocabulary::IntegerValue>; 2],
    ) {
        let needs_low = candidates.first().is_some_and(|&c| {
            models[0].is_none_or(|v| integer.compare(c, v) == Some(Ordering::Less))
        });
        let needs_high = candidates.last().is_some_and(|&c| {
            models[1].is_none_or(|v| integer.compare(c, v) == Some(Ordering::Greater))
        });
        if !needs_low && !needs_high {
            return;
        }
        let has_disjunction = self
            .assumptions
            .iter()
            .chain(self.axioms)
            .any(|p| matches!(p, Proposition::Disjunction(_)));
        if !has_disjunction {
            return;
        }
        let has_structural_reads = self
            .assumptions
            .iter()
            .chain(self.axioms)
            .any(proposition_has_structural_read);
        let mut base_hints = GuidedHints::new(&self.definitions);
        for assumption in self.assumptions.iter().chain(self.axioms) {
            if let Proposition::Disjunction(arms) = assumption {
                for arm in arms {
                    mark_arm_join_outputs(arm, &mut base_hints.join_outputs, 4);
                }
            } else {
                let _ = self.collect_proposition_hints(assumption, &mut base_hints, false, 8);
            }
        }
        let record_model =
            |found: semantic_vocabulary::IntegerValue,
             models: &mut [Option<semantic_vocabulary::IntegerValue>; 2]| {
                if models[0].is_none_or(|v| integer.compare(found, v) == Some(Ordering::Less)) {
                    models[0] = Some(found);
                }
                if models[1].is_none_or(|v| integer.compare(found, v) == Some(Ordering::Greater)) {
                    models[1] = Some(found);
                }
            };
        let try_with_hints = |hints: &GuidedHints,
                              upper: bool,
                              models: &mut [Option<semantic_vocabulary::IntegerValue>; 2]|
         -> Result<bool, Option<usize>> {
            match self.try_guided_assignment(
                prep,
                seeds,
                hints,
                upper,
                false,
                has_structural_reads,
                &Proposition::Falsehood,
                Some(id),
            ) {
                Ok(Some(found)) => {
                    record_model(found, models);
                    Ok(true)
                }
                Ok(None) => Ok(false),
                Err(fail) => Err(fail),
            }
        };
        // 1. Fast unconstrained low/high guided passes through the disjunction chain.
        let mut first_fail = None;
        for upper in [false, true] {
            if let Err(fail) = try_with_hints(&base_hints, upper, models)
                && first_fail.is_none()
            {
                first_fail = fail;
            }
        }
        // 2. If the weakest lower or upper candidate is still unrefuted, steer
        //    the disjunction search directly toward values that refute it.
        let subject = ScalarTerm::value(id, ScalarType::Integer(integer));
        let mut targets: Vec<(bool, Proposition)> = Vec::with_capacity(2);
        if let Some(&first) = candidates.first()
            && models[0].is_none_or(|v| integer.compare(first, v) == Some(Ordering::Less))
            && let Ok(lit) = ScalarTerm::integer(integer, first)
        {
            targets.push((false, Proposition::LessThan(subject.clone(), lit)));
        }
        if let Some(&last) = candidates.last()
            && models[1].is_none_or(|v| integer.compare(last, v) == Some(Ordering::Greater))
            && let Ok(lit) = ScalarTerm::integer(integer, last)
        {
            targets.push((true, Proposition::LessThan(lit, subject)));
        }
        let assumption_at = |idx: usize| -> Option<&Proposition> {
            self.assumptions.original.get(idx).or_else(|| {
                idx.checked_sub(self.assumptions.original.len())
                    .and_then(|offset| self.assumptions.local.get(offset).copied())
            })
        };
        let relevant_disj = self
            .assumptions
            .iter()
            .enumerate()
            .filter(|(_, p)| {
                matches!(p, Proposition::Disjunction(_)) && p.any_value_id(|v| v == id)
            })
            .map(|(idx, _)| idx)
            .last();
        for (upper, target_prop) in targets {
            let mut target_hints = base_hints.clone();
            if !self.collect_proposition_hints(&target_prop, &mut target_hints, false, 8) {
                continue;
            }
            let fail = match try_with_hints(&target_hints, upper, models) {
                Ok(true) => continue,
                Ok(false) => None,
                Err(fail) => fail,
            };
            let seed_idx = fail
                .filter(|&idx| {
                    assumption_at(idx).is_some_and(|p| matches!(p, Proposition::Disjunction(_)))
                })
                .or(relevant_disj)
                .or(first_fail.filter(|&idx| {
                    assumption_at(idx).is_some_and(|p| matches!(p, Proposition::Disjunction(_)))
                }));
            let Some(seed_idx) = seed_idx else {
                continue;
            };
            let Some(Proposition::Disjunction(seed_arms)) = assumption_at(seed_idx) else {
                continue;
            };
            let mut tried = 0usize;
            for arm in seed_arms {
                if tried >= 2 {
                    break;
                }
                if known_predicate_with_literals(arm, |v| target_hints.forced.get(v)?.clone())
                    == Some(false)
                {
                    continue;
                }
                let mut hints = target_hints.clone();
                if !self.collect_proposition_hints(arm, &mut hints, true, 8) {
                    continue;
                }
                tried += 1;
                if matches!(try_with_hints(&hints, upper, models), Ok(true)) {
                    break;
                }
            }
        }
    }

    pub(super) fn find_guided_scalar_counterexample(
        &self,
        prep: &AssignmentPrep,
        seeds: &[Seed],
        goal: &Proposition,
    ) -> bool {
        let is_falsehood = matches!(goal, Proposition::Falsehood);
        let is_speculative_scalar = self.speculative_step_limit.is_some()
            && matches!(
                goal,
                Proposition::LessOrEqual(..) | Proposition::LessThan(..) | Proposition::Equal(..)
            );
        let disjunction_count = self
            .assumptions
            .iter()
            .chain(self.axioms)
            .filter(|p| matches!(p, Proposition::Disjunction(_)))
            .count();
        if !is_falsehood && !is_speculative_scalar && disjunction_count < 2 {
            return false;
        }
        if is_speculative_scalar && disjunction_count == 0 {
            return false;
        }
        let has_structural_reads = self
            .assumptions
            .iter()
            .chain(self.axioms)
            .chain([goal])
            .any(proposition_has_structural_read);
        let mut base_hints = GuidedHints::new(&self.definitions);
        for assumption in self.assumptions.iter().chain(self.axioms) {
            if let Proposition::Disjunction(arms) = assumption {
                for arm in arms {
                    mark_arm_join_outputs(arm, &mut base_hints.join_outputs, 4);
                }
            } else {
                let _ = self.collect_proposition_hints(assumption, &mut base_hints, false, 8);
            }
        }
        if !is_falsehood && !self.collect_negated_goal_hints(goal, &mut base_hints) {
            return false;
        }
        // For non-`Falsehood`, non-speculative goals, most obligations reaching
        // `split` are genuinely provable, so spend at most 2 fast guided trials.
        // Speculative scalar bounds (`literal_bounds` / weakenable scalar joins)
        // run the arm-repair loop guided by `not(goal)` to prune false splits.
        let mut budget = if is_falsehood {
            10usize
        } else if is_speculative_scalar {
            8usize
        } else {
            2usize
        };
        let mut first_fail = None;
        let base_passes: &[(bool, bool)] = if is_falsehood {
            &[(false, false), (false, true), (true, false)]
        } else {
            &[(false, false), (true, false)]
        };
        for &(upper, stagger) in base_passes {
            if budget == 0 {
                return false;
            }
            budget -= 1;
            match self.try_guided_assignment(
                prep,
                seeds,
                &base_hints,
                upper,
                stagger,
                has_structural_reads,
                goal,
                None,
            ) {
                Ok(_) => return true,
                Err(fail) => {
                    if first_fail.is_none() {
                        first_fail = fail;
                    }
                }
            }
        }
        if budget == 0 {
            return false;
        }
        let assumption_at = |idx: usize| -> Option<&Proposition> {
            self.assumptions.original.get(idx).or_else(|| {
                idx.checked_sub(self.assumptions.original.len())
                    .and_then(|offset| self.assumptions.local.get(offset).copied())
            })
        };
        let goal_disj = (!is_falsehood).then(|| {
            let mut goal_vals = Vec::new();
            goal.visit_value_ids(|id| {
                if !goal_vals.contains(&id) {
                    goal_vals.push(id);
                }
            });
            if goal_vals.is_empty() {
                return None;
            }
            self.assumptions
                .iter()
                .enumerate()
                .filter(|(_, p)| {
                    matches!(p, Proposition::Disjunction(_))
                        && p.any_value_id(|id| goal_vals.contains(&id))
                })
                .map(|(idx, _)| idx)
                .last()
        });
        let seed_disj = first_fail
            .filter(|&idx| {
                assumption_at(idx).is_some_and(|p| matches!(p, Proposition::Disjunction(_)))
            })
            .or_else(|| goal_disj.flatten())
            .or_else(|| {
                self.assumptions
                    .iter()
                    .position(|p| matches!(p, Proposition::Disjunction(_)))
            });
        let Some(seed_idx) = seed_disj else {
            return false;
        };
        let Some(Proposition::Disjunction(seed_arms)) = assumption_at(seed_idx) else {
            return false;
        };
        let max_arms = if is_speculative_scalar {
            4usize
        } else {
            3usize
        };
        let mut tried_arms = 0usize;
        for arm in seed_arms {
            if budget == 0 || tried_arms >= max_arms {
                return false;
            }
            if known_predicate_with_literals(arm, |id| base_hints.forced.get(id)?.clone())
                == Some(false)
            {
                continue;
            }
            let mut hints = base_hints.clone();
            if !self.collect_proposition_hints(arm, &mut hints, true, 8) {
                continue;
            }
            tried_arms += 1;
            for _repair in 0..3 {
                if budget == 0 {
                    return false;
                }
                budget -= 1;
                let stagger = !hints.distinct_pairs.is_empty()
                    || !hints.distinct_booleans.is_empty()
                    || has_structural_reads;
                match self.try_guided_assignment(
                    prep,
                    seeds,
                    &hints,
                    false,
                    stagger,
                    has_structural_reads,
                    goal,
                    None,
                ) {
                    Ok(_) => return true,
                    Err(Some(fail_idx)) => {
                        let Some(Proposition::Disjunction(next_arms)) = assumption_at(fail_idx)
                        else {
                            if budget > 0 {
                                budget -= 1;
                                if self
                                    .try_guided_assignment(
                                        prep,
                                        seeds,
                                        &hints,
                                        true,
                                        stagger,
                                        has_structural_reads,
                                        goal,
                                        None,
                                    )
                                    .is_ok()
                                {
                                    return true;
                                }
                            }
                            break;
                        };
                        let mut merged = false;
                        for next_arm in next_arms {
                            if known_predicate_with_literals(next_arm, |id| {
                                hints.forced.get(id)?.clone()
                            }) == Some(false)
                            {
                                continue;
                            }
                            let mut candidate = hints.clone();
                            if self.collect_proposition_hints(next_arm, &mut candidate, true, 8) {
                                hints = candidate;
                                merged = true;
                                break;
                            }
                        }
                        if !merged {
                            break;
                        }
                    }
                    Err(None) => {
                        if budget > 0 {
                            budget -= 1;
                            if self
                                .try_guided_assignment(
                                    prep,
                                    seeds,
                                    &hints,
                                    true,
                                    stagger,
                                    has_structural_reads,
                                    goal,
                                    None,
                                )
                                .is_ok()
                            {
                                return true;
                            }
                        }
                        break;
                    }
                }
            }
        }
        false
    }
}

#[derive(Clone, PartialEq, Eq)]
struct StructuralReadKey {
    root: semantic_vocabulary::PlaceId,
    path: Vec<semantic_vocabulary::ScalarReadProjection>,
    scalar_type: ScalarType,
}

#[inline]
fn is_static_read_path(path: &[semantic_vocabulary::ScalarReadProjection]) -> bool {
    path.iter().all(|segment| {
        matches!(
            segment,
            semantic_vocabulary::ScalarReadProjection::Static(_)
        )
    })
}

fn arm_compatible_with_intervals(
    prop: &Proposition,
    intervals: &ValueRows<Option<TightRange>>,
    depth: u8,
) -> bool {
    if depth == 0 {
        return true;
    }
    match prop {
        Proposition::Conjunction(parts) => parts
            .iter()
            .all(|part| arm_compatible_with_intervals(part, intervals, depth - 1)),
        Proposition::Equal(left, right) => {
            for (lhs, rhs) in [(left, right), (right, left)] {
                if let ScalarTerm::Value { id, .. } = lhs
                    && let Some((_, lit)) = rhs.integer_value()
                    && let Some(Some(range)) = intervals.get(*id)
                    && !range.contains_integer(lit)
                {
                    return false;
                }
            }
            true
        }
        _ => true,
    }
}

fn find_read_value(
    reads: &[(StructuralReadKey, ScalarTerm)],
    root: semantic_vocabulary::PlaceId,
    path: &[semantic_vocabulary::ScalarReadProjection],
    scalar_type: ScalarType,
) -> Option<ScalarTerm> {
    reads
        .iter()
        .find(|(key, _)| key.root == root && key.scalar_type == scalar_type && key.path == path)
        .map(|(_, val)| val.clone())
}

fn scalar_type_extremal(ty: ScalarType, upper: bool) -> Option<ScalarTerm> {
    match ty {
        ScalarType::Boolean => Some(ScalarTerm::Boolean(upper)),
        ScalarType::Integer(integer) if integer.bits().is_some() => {
            Interval::carrier_endpoint(integer, upper)?.scalar(integer)
        }
        _ => None,
    }
}

fn term_has_structural_read(term: &ScalarTerm) -> bool {
    term_has_structural_read_bounded(term, 16)
}

fn term_has_structural_read_bounded(term: &ScalarTerm, depth: u8) -> bool {
    match term {
        ScalarTerm::StructuralRead { .. } => true,
        ScalarTerm::Value { .. }
        | ScalarTerm::Boolean(_)
        | semantic_vocabulary::scalar_integer_literal!() => false,
        _ if depth == 0 => false,
        _ => term
            .operands()
            .into_iter()
            .any(|operand| term_has_structural_read_bounded(operand, depth - 1)),
    }
}

fn proposition_has_structural_read(prop: &Proposition) -> bool {
    proposition_has_structural_read_bounded(prop, 16)
}

fn proposition_has_structural_read_bounded(prop: &Proposition, depth: u8) -> bool {
    if depth == 0 {
        return false;
    }
    match prop {
        Proposition::Conjunction(parts) | Proposition::Disjunction(parts) => parts
            .iter()
            .any(|part| proposition_has_structural_read_bounded(part, depth - 1)),
        Proposition::Implication {
            premise,
            conclusion,
        } => {
            proposition_has_structural_read_bounded(premise, depth - 1)
                || proposition_has_structural_read_bounded(conclusion, depth - 1)
        }
        Proposition::Equal(a, b) | Proposition::LessThan(a, b) | Proposition::LessOrEqual(a, b) => {
            term_has_structural_read(a) || term_has_structural_read(b)
        }
        _ => false,
    }
}

struct ReadAwareBindings<'a, F> {
    values: &'a F,
    reads: &'a [(StructuralReadKey, ScalarTerm)],
    default_read_upper: Option<bool>,
}

impl<F> terminal_semantics::substitution::clauses::ClauseBindings for ReadAwareBindings<'_, F>
where
    F: Fn(ValueId) -> Option<ScalarTerm>,
{
    type Error = &'static str;

    fn value(&mut self, id: ValueId, expected: ScalarType) -> Result<ScalarTerm, Self::Error> {
        let literal = (self.values)(id).ok_or("scalar value is unavailable")?;
        if literal.scalar_type() != expected {
            return Err("scalar actual has another carrier");
        }
        match literal {
            ScalarTerm::Boolean(_) => Ok(literal),
            semantic_vocabulary::scalar_integer_literal!()
                if expected.as_integer().is_some_and(|ty| ty.bits().is_some())
                    && literal.validate().is_ok() =>
            {
                Ok(literal)
            }
            _ => Err("scalar actual has no valid closed literal"),
        }
    }

    fn field(
        &mut self,
        _version: semantic_vocabulary::ContentPlaceVersion,
        _root: semantic_vocabulary::PlaceId,
        _path: &[semantic_vocabulary::CanonicalStructuralPathSegment],
        _scalar_type: ScalarType,
    ) -> Result<ScalarTerm, Self::Error> {
        Err("scalar predicate has no storage observation")
    }

    fn structural_read(
        &mut self,
        root: semantic_vocabulary::PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
        ty: ScalarType,
    ) -> Result<ScalarTerm, Self::Error> {
        if !is_static_read_path(path) {
            return Err("non-static structural read path");
        }
        if let Some(lit) = find_read_value(self.reads, root, path, ty) {
            return Ok(lit);
        }
        if let Some(upper) = self.default_read_upper
            && let Some(lit) = scalar_type_extremal(ty, upper)
        {
            return Ok(lit);
        }
        Err("structural read value unavailable")
    }

    fn case(
        &mut self,
        _root: semantic_vocabulary::PlaceId,
        _path: &[semantic_vocabulary::CanonicalStructuralPathSegment],
        _case: semantic_vocabulary::StructuralCaseId,
    ) -> Result<terminal_semantics::substitution::clauses::CaseAnswer, Self::Error> {
        Err("scalar predicate has no case observation")
    }
}

fn eval_prop_with_reads<F>(
    prop: &Proposition,
    values: &F,
    reads: &[(StructuralReadKey, ScalarTerm)],
    default_read_upper: Option<bool>,
) -> Option<bool>
where
    F: Fn(ValueId) -> Option<ScalarTerm>,
{
    match prop {
        Proposition::Truth => Some(true),
        Proposition::Falsehood => Some(false),
        Proposition::Conjunction(parts) => {
            let mut all_true = true;
            for part in parts {
                match eval_prop_with_reads(part, values, reads, default_read_upper) {
                    Some(false) => return Some(false),
                    Some(true) => {}
                    None => all_true = false,
                }
            }
            all_true.then_some(true)
        }
        Proposition::Disjunction(parts) => {
            let mut all_false = true;
            for part in parts {
                match eval_prop_with_reads(part, values, reads, default_read_upper) {
                    Some(true) => return Some(true),
                    Some(false) => {}
                    None => all_false = false,
                }
            }
            all_false.then_some(false)
        }
        Proposition::Implication {
            premise,
            conclusion,
        } => {
            let p = eval_prop_with_reads(premise, values, reads, default_read_upper);
            if p == Some(false) {
                return Some(true);
            }
            let c = eval_prop_with_reads(conclusion, values, reads, default_read_upper);
            if c == Some(true) {
                return Some(true);
            }
            if p == Some(true) && c == Some(false) {
                return Some(false);
            }
            None
        }
        Proposition::Equal(left, right) => {
            // Fast zero-allocation path for direct `Value == StructuralRead`
            // and `StructuralRead == Value` array-load leaves.
            for (val_side, read_side) in [(left, right), (right, left)] {
                if let (
                    ScalarTerm::Value { id, .. },
                    ScalarTerm::StructuralRead {
                        root,
                        path,
                        scalar_type,
                    },
                ) = (val_side, read_side)
                {
                    if !is_static_read_path(path) {
                        return None;
                    }
                    let val = values(*id)?;
                    let read_val =
                        find_read_value(reads, *root, path, *scalar_type).or_else(|| {
                            default_read_upper
                                .and_then(|upper| scalar_type_extremal(*scalar_type, upper))
                        })?;
                    return Some(val == read_val);
                }
            }
            if !term_has_structural_read(left) && !term_has_structural_read(right) {
                return known_predicate_with_literals(prop, values);
            }
            let mut bindings = ReadAwareBindings {
                values,
                reads,
                default_read_upper,
            };
            let closed =
                terminal_semantics::substitution::clauses::substitute_clause(prop, &mut bindings)
                    .ok()?;
            known_predicate_with_literals(&closed, |_| None)
        }
        _ => {
            if !proposition_has_structural_read(prop) {
                return known_predicate_with_literals(prop, values);
            }
            let mut bindings = ReadAwareBindings {
                values,
                reads,
                default_read_upper,
            };
            let closed =
                terminal_semantics::substitution::clauses::substitute_clause(prop, &mut bindings)
                    .ok()?;
            known_predicate_with_literals(&closed, |_| None)
        }
    }
}

#[inline]
fn is_signed_integer(integer: IntegerType) -> bool {
    integer.sign() == semantic_vocabulary::IntegerSign::Signed
}

#[inline]
fn width_mask_u128(width: u32) -> u128 {
    if width >= 128 {
        u128::MAX
    } else {
        (1u128 << width) - 1
    }
}

fn scalar_from_raw(integer: IntegerType, raw: u128) -> Option<ScalarTerm> {
    let width = u32::from(integer.bits()?);
    if width == 0 || width > 128 {
        return None;
    }
    let all = width_mask_u128(width);
    let masked = raw & all;
    if is_signed_integer(integer) {
        let sign_bit = 1u128 << (width - 1);
        let extended = if (masked & sign_bit) != 0 && width < 128 {
            (masked | !all) as i128
        } else {
            masked as i128
        };
        ScalarTerm::integer(integer, semantic_vocabulary::IntegerValue::Signed(extended)).ok()
    } else {
        ScalarTerm::integer(integer, semantic_vocabulary::IntegerValue::Unsigned(masked)).ok()
    }
}

#[derive(Clone)]
struct BitfieldConstraint {
    integer: IntegerType,
    mask: u128,
    value: u128,
    nonzero_masks: Vec<u128>,
    not_equal: Vec<u128>,
}

impl BitfieldConstraint {
    fn new(integer: IntegerType) -> Self {
        Self {
            integer,
            mask: 0,
            value: 0,
            nonzero_masks: Vec::new(),
            not_equal: Vec::new(),
        }
    }

    fn require_bits(&mut self, mask: u128, value: u128) -> bool {
        if (self.mask & mask & (self.value ^ value)) != 0 {
            return false;
        }
        self.mask |= mask;
        self.value |= value & mask;
        true
    }

    fn require_nonzero(&mut self, mask: u128) -> bool {
        if mask == 0 {
            return false;
        }
        if (self.mask & mask) == mask && (self.value & mask) == 0 {
            return false;
        }
        if self.nonzero_masks.len() < 8 && !self.nonzero_masks.contains(&mask) {
            self.nonzero_masks.push(mask);
        }
        true
    }

    fn require_not_equal(&mut self, raw: u128) {
        if self.not_equal.len() < 8 && !self.not_equal.contains(&raw) {
            self.not_equal.push(raw);
        }
    }

    fn synthesize(&self, fill_ones: bool) -> Option<ScalarTerm> {
        let width = u32::from(self.integer.bits()?);
        if width == 0 || width > 128 {
            return None;
        }
        let all = width_mask_u128(width);
        let mut word = if fill_ones {
            (self.value | (!self.mask & all)) & all
        } else {
            self.value & all
        };
        for &nz in &self.nonzero_masks {
            if (word & nz) == 0 {
                let free = nz & !self.mask & all;
                if free == 0 {
                    return None;
                }
                word |= free.isolate_lowest_one();
            }
        }
        if self.not_equal.contains(&word) {
            let mut free = !self.mask & all;
            let mut resolved = false;
            while free != 0 {
                let bit = free.isolate_lowest_one();
                free &= !bit;
                let trial = word ^ bit;
                if !self.not_equal.contains(&trial)
                    && self.nonzero_masks.iter().all(|&nz| (trial & nz) != 0)
                {
                    word = trial;
                    resolved = true;
                    break;
                }
            }
            if !resolved {
                return None;
            }
        }
        scalar_from_raw(self.integer, word)
    }
}

#[derive(Clone)]
enum TightRange {
    Unsigned(IntegerType, u128, u128),
    Signed(IntegerType, i128, i128),
}

// Base assignments keep using the collected hints after an individual
// comparison fails. A rejected bound must leave both endpoints intact.
impl TightRange {
    fn is_point(&self) -> bool {
        match self {
            TightRange::Unsigned(_, lo, hi) => lo == hi,
            TightRange::Signed(_, lo, hi) => lo == hi,
        }
    }

    fn contains_integer(&self, value: semantic_vocabulary::IntegerValue) -> bool {
        match (self, value) {
            (TightRange::Unsigned(_, lo, hi), semantic_vocabulary::IntegerValue::Unsigned(v)) => {
                v >= *lo && v <= *hi
            }
            (TightRange::Signed(_, lo, hi), semantic_vocabulary::IntegerValue::Signed(v)) => {
                v >= *lo && v <= *hi
            }
            _ => true,
        }
    }

    fn carrier(integer: IntegerType) -> Option<Self> {
        let width = u32::from(integer.bits()?);
        if width == 0 || width > 128 {
            return None;
        }
        if is_signed_integer(integer) {
            let min = if width == 128 {
                i128::MIN
            } else {
                -(1i128 << (width - 1))
            };
            let max = if width == 128 {
                i128::MAX
            } else {
                (1i128 << (width - 1)) - 1
            };
            Some(Self::Signed(integer, min, max))
        } else {
            Some(Self::Unsigned(integer, 0, width_mask_u128(width)))
        }
    }

    fn tighten_upper(&mut self, raw: u128, strict: bool) -> bool {
        match self {
            Self::Unsigned(_, lo, hi) => {
                let bound = if strict {
                    let Some(stepped) = raw.checked_sub(1) else {
                        return false;
                    };
                    stepped
                } else {
                    raw
                };
                if bound < *lo {
                    return false;
                }
                *hi = (*hi).min(bound);
                true
            }
            Self::Signed(integer, lo, hi) => {
                let Some(width) = integer.bits().map(u32::from) else {
                    return false;
                };
                let signed = sign_extend(raw, width);
                let bound = if strict {
                    let Some(stepped) = signed.checked_sub(1) else {
                        return false;
                    };
                    stepped
                } else {
                    signed
                };
                if bound < *lo {
                    return false;
                }
                *hi = (*hi).min(bound);
                true
            }
        }
    }

    fn tighten_lower(&mut self, raw: u128, strict: bool) -> bool {
        match self {
            Self::Unsigned(integer, lo, hi) => {
                let Some(width) = integer.bits().map(u32::from) else {
                    return false;
                };
                let max = width_mask_u128(width);
                let bound = if strict {
                    if raw >= max {
                        return false;
                    }
                    raw + 1
                } else {
                    raw
                };
                if bound > *hi {
                    return false;
                }
                *lo = (*lo).max(bound);
                true
            }
            Self::Signed(integer, lo, hi) => {
                let Some(width) = integer.bits().map(u32::from) else {
                    return false;
                };
                let signed = sign_extend(raw, width);
                let bound = if strict {
                    let Some(stepped) = signed.checked_add(1) else {
                        return false;
                    };
                    stepped
                } else {
                    signed
                };
                if bound > *hi {
                    return false;
                }
                *lo = (*lo).max(bound);
                true
            }
        }
    }

    fn pick(&self, upper: bool) -> Option<ScalarTerm> {
        match *self {
            Self::Unsigned(integer, lo, hi) => ScalarTerm::integer(
                integer,
                semantic_vocabulary::IntegerValue::Unsigned(if upper { hi } else { lo }),
            )
            .ok(),
            Self::Signed(integer, lo, hi) => ScalarTerm::integer(
                integer,
                semantic_vocabulary::IntegerValue::Signed(if upper { hi } else { lo }),
            )
            .ok(),
        }
    }

    fn pick_staggered(&self, offset: u128, upper: bool) -> Option<ScalarTerm> {
        match *self {
            Self::Unsigned(integer, lo, hi) => {
                let value = if upper {
                    hi.saturating_sub(offset).max(lo)
                } else {
                    lo.saturating_add(offset).min(hi)
                };
                ScalarTerm::integer(integer, semantic_vocabulary::IntegerValue::Unsigned(value))
                    .ok()
            }
            Self::Signed(integer, lo, hi) => {
                let step = i128::try_from(offset).unwrap_or(i128::MAX);
                let value = if upper {
                    hi.saturating_sub(step).max(lo)
                } else {
                    lo.saturating_add(step).min(hi)
                };
                ScalarTerm::integer(integer, semantic_vocabulary::IntegerValue::Signed(value)).ok()
            }
        }
    }
}

fn sign_extend(raw: u128, width: u32) -> i128 {
    let all = width_mask_u128(width);
    let masked = raw & all;
    if width < 128 && (masked & (1u128 << (width - 1))) != 0 {
        (masked | !all) as i128
    } else {
        masked as i128
    }
}

#[derive(Clone, Copy)]
enum JoinArithmeticKind {
    Multiply,
    Add,
    Subtract,
}

#[derive(Clone, Copy)]
struct JoinArithmeticHint {
    kind: JoinArithmeticKind,
    result: ValueId,
    left: ValueId,
    right: ValueId,
    integer: IntegerType,
}

fn solve_join_arithmetic(
    kind: JoinArithmeticKind,
    target: &TightRange,
    left: &TightRange,
    right: &TightRange,
    upper: bool,
) -> Option<(ScalarTerm, ScalarTerm)> {
    let (
        TightRange::Unsigned(integer, t_lo, t_hi),
        TightRange::Unsigned(_, a_lo, a_hi),
        TightRange::Unsigned(_, b_lo, b_hi),
    ) = (target, left, right)
    else {
        return None;
    };
    let desired = if upper { *t_hi } else { *t_lo };
    let pair = match kind {
        JoinArithmeticKind::Multiply => {
            let mut found = None;
            let try_b = |b: u128| -> Option<(u128, u128)> {
                if b < *b_lo || b > *b_hi {
                    return None;
                }
                if b == 0 {
                    return (*t_lo == 0).then_some((*a_lo, 0));
                }
                let a = t_lo.div_ceil(b).max(*a_lo);
                if a <= *a_hi
                    && let Some(prod) = a.checked_mul(b)
                    && prod >= *t_lo
                    && prod <= *t_hi
                {
                    return Some((a, b));
                }
                None
            };
            let try_a = |a: u128| -> Option<(u128, u128)> {
                if a < *a_lo || a > *a_hi {
                    return None;
                }
                if a == 0 {
                    return (*t_lo == 0).then_some((0, *b_lo));
                }
                let b = t_lo.div_ceil(a).max(*b_lo);
                if b <= *b_hi
                    && let Some(prod) = a.checked_mul(b)
                    && prod >= *t_lo
                    && prod <= *t_hi
                {
                    return Some((a, b));
                }
                None
            };
            for b in [*b_hi, *b_lo, 64, 32, 16, 8, 4, 2, 1] {
                if let Some(p) = try_b(b) {
                    found = Some(p);
                    break;
                }
            }
            if found.is_none() {
                for a in [*a_hi, *a_lo, 64, 32, 16, 8, 4, 2, 1] {
                    if let Some(p) = try_a(a) {
                        found = Some(p);
                        break;
                    }
                }
            }
            found
        }
        JoinArithmeticKind::Add => {
            let a = desired.saturating_sub(*b_lo).clamp(*a_lo, *a_hi);
            let b = desired.saturating_sub(a).clamp(*b_lo, *b_hi);
            a.checked_add(b)
                .filter(|&s| s >= *t_lo && s <= *t_hi)
                .map(|_| (a, b))
        }
        JoinArithmeticKind::Subtract => {
            let b = *b_lo;
            let a = desired
                .checked_add(b)
                .filter(|&a| a >= *a_lo && a <= *a_hi)?;
            Some((a, b))
        }
    }?;
    Some((
        ScalarTerm::integer(
            *integer,
            semantic_vocabulary::IntegerValue::Unsigned(pair.0),
        )
        .ok()?,
        ScalarTerm::integer(
            *integer,
            semantic_vocabulary::IntegerValue::Unsigned(pair.1),
        )
        .ok()?,
    ))
}

#[derive(Clone)]
struct GuidedHints {
    forced: ValueRows<Option<ScalarTerm>>,
    bitfields: ValueRows<Option<BitfieldConstraint>>,
    intervals: ValueRows<Option<TightRange>>,
    join_outputs: ValueRows<bool>,
    join_arith: Vec<JoinArithmeticHint>,
    distinct_pairs: Vec<(ValueId, ValueId, IntegerType)>,
    distinct_booleans: Vec<(ValueId, ValueId)>,
}

impl GuidedHints {
    fn new(template: &ValueRows<Option<usize>>) -> Self {
        Self {
            forced: template.like(None),
            bitfields: template.like(None),
            intervals: template.like(None),
            join_outputs: template.like(false),
            join_arith: Vec::new(),
            distinct_pairs: Vec::new(),
            distinct_booleans: Vec::new(),
        }
    }

    fn is_join_output(&self, id: ValueId) -> bool {
        self.join_outputs.get(id).copied().unwrap_or(false)
    }

    fn force_value(&mut self, id: ValueId, literal: ScalarTerm) -> bool {
        let Some(slot) = self.forced.get_mut(id) else {
            return true;
        };
        if let Some(existing) = slot {
            return *existing == literal;
        }
        *slot = Some(literal);
        true
    }

    fn require_bits(&mut self, id: ValueId, integer: IntegerType, mask: u128, value: u128) -> bool {
        let Some(slot) = self.bitfields.get_mut(id) else {
            return true;
        };
        let entry = slot.get_or_insert_with(|| BitfieldConstraint::new(integer));
        if entry.integer != integer {
            return true;
        }
        entry.require_bits(mask, value)
    }

    fn require_nonzero(&mut self, id: ValueId, integer: IntegerType, mask: u128) -> bool {
        let Some(slot) = self.bitfields.get_mut(id) else {
            return true;
        };
        let entry = slot.get_or_insert_with(|| BitfieldConstraint::new(integer));
        if entry.integer != integer {
            return true;
        }
        entry.require_nonzero(mask)
    }

    fn require_not_equal(&mut self, id: ValueId, integer: IntegerType, raw: u128) {
        if let Some(slot) = self.bitfields.get_mut(id) {
            let entry = slot.get_or_insert_with(|| BitfieldConstraint::new(integer));
            if entry.integer == integer {
                entry.require_not_equal(raw);
            }
        }
    }

    fn tighten_upper(
        &mut self,
        id: ValueId,
        integer: IntegerType,
        raw: u128,
        strict: bool,
    ) -> bool {
        let Some(slot) = self.intervals.get_mut(id) else {
            return true;
        };
        let Some(carrier) = TightRange::carrier(integer) else {
            return true;
        };
        let entry = slot.get_or_insert(carrier);
        entry.tighten_upper(raw, strict)
    }

    fn tighten_lower(
        &mut self,
        id: ValueId,
        integer: IntegerType,
        raw: u128,
        strict: bool,
    ) -> bool {
        let Some(slot) = self.intervals.get_mut(id) else {
            return true;
        };
        let Some(carrier) = TightRange::carrier(integer) else {
            return true;
        };
        let entry = slot.get_or_insert(carrier);
        entry.tighten_lower(raw, strict)
    }
}

fn mark_arm_join_outputs(prop: &Proposition, outputs: &mut ValueRows<bool>, depth: u8) {
    if depth == 0 {
        return;
    }
    match prop {
        Proposition::Conjunction(parts) => {
            for part in parts {
                mark_arm_join_outputs(part, outputs, depth - 1);
            }
        }
        Proposition::Equal(left, right) => {
            if let ScalarTerm::Value { id, .. } = left
                && let Some(slot) = outputs.get_mut(*id)
            {
                *slot = true;
            }
            if let ScalarTerm::Value { id, .. } = right
                && let Some(slot) = outputs.get_mut(*id)
            {
                *slot = true;
            }
        }
        _ => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use arena::IdTable;
    use semantic_vocabulary::{
        CanonicalStructuralPathSegment, IntegerSign, IntegerValue, PlaceId, ScalarReadProjection,
        StructuralFieldId,
    };
    use terminal_check_tables::values::{ValueOrigin, ValueRow};

    fn u64_ty() -> IntegerType {
        IntegerType::new(IntegerSign::Unsigned, 64).unwrap()
    }

    fn u64_lit(value: u128) -> ScalarTerm {
        ScalarTerm::integer(u64_ty(), IntegerValue::Unsigned(value)).unwrap()
    }

    fn val_row(scalar_type: ScalarType, pos: u32) -> ValueRow {
        ValueRow {
            scalar_type,
            origin: ValueOrigin::MachineParameter { position: pos },
            rigid: None,
        }
    }

    fn make_table(rows: &[(u64, ScalarType)]) -> (IdTable<ValueId, ValueRow>, PropositionContext) {
        let mut pairs = Vec::with_capacity(rows.len());
        let mut ctx_pairs = Vec::with_capacity(rows.len());
        for (idx, &(id, ty)) in rows.iter().enumerate() {
            let vid = ValueId::new(id).unwrap();
            pairs.push((vid, val_row(ty, idx as u32)));
            ctx_pairs.push((vid, ty));
        }
        (
            IdTable::from_rows(pairs).unwrap(),
            PropositionContext::from_value_types(ctx_pairs).unwrap(),
        )
    }

    #[test]
    fn guided_counterexample_checks_addition_with_conflicting_operand_bounds() {
        let integer = u64_ty();
        let scalar = ScalarType::Integer(integer);
        let (values, context) = make_table(&[(1, scalar), (2, scalar), (3, scalar)]);
        let operand = |id| ScalarTerm::value(ValueId::new(id).unwrap(), scalar);
        for (bounded, other) in [(1, 2), (2, 1)] {
            let mut assumptions = [
                Proposition::Equal(
                    operand(3),
                    ScalarTerm::ExactIntegerAdd {
                        scalar_type: integer,
                        left: Box::new(operand(1)),
                        right: Box::new(operand(2)),
                    },
                ),
                Proposition::LessOrEqual(operand(3), u64_lit(4090)),
                Proposition::LessOrEqual(operand(other), u64_lit(0)),
                Proposition::LessOrEqual(u64_lit(4090), operand(bounded)),
                Proposition::LessThan(operand(bounded), u64_lit(4091)),
            ];
            let mut activity = ProofSearchActivity::default();
            let mut has_model = |premises: &[Proposition]| {
                let prover = Prover::new(&context, premises, &[], &values, &mut activity);
                prover.has_scalar_counterexample(&Proposition::Falsehood)
            };
            assert!(has_model(&assumptions));
            assumptions[4] = Proposition::LessThan(operand(bounded), u64_lit(4089));
            assert!(!has_model(&assumptions));
            assumptions.swap(3, 4);
            assert!(!has_model(&assumptions));
        }
    }

    #[test]
    fn rejected_bounds_preserve_signed_and_unsigned_endpoints() {
        for sign in [IntegerSign::Signed, IntegerSign::Unsigned] {
            let integer = IntegerType::new(sign, 64).unwrap();
            let mut range = TightRange::carrier(integer).unwrap();
            assert!(range.tighten_lower(4090, false));
            assert!(range.tighten_upper(4092, false));
            let before = [range.pick(false), range.pick(true)];
            assert!(!range.tighten_upper(4089, true));
            assert!(!range.tighten_lower(4093, false));
            assert_eq!([range.pick(false), range.pick(true)], before);
            assert!(range.tighten_upper(4090, false));
            assert_eq!(range.pick(true), before[0]);
        }
    }

    #[test]
    fn guided_counterexample_solves_join_product_and_rejects_impossible_bound() {
        let int = u64_ty();
        let u64s = ScalarType::Integer(int);
        let (values, context) = make_table(&[
            (1, u64s),
            (2, u64s),
            (3, u64s),
            (4, ScalarType::Boolean),
            (5, ScalarType::Boolean),
        ]);
        let v1 = ScalarTerm::value(ValueId::new(1).unwrap(), u64s);
        let v2 = ScalarTerm::value(ValueId::new(2).unwrap(), u64s);
        let v3 = ScalarTerm::value(ValueId::new(3).unwrap(), u64s);
        let b_low = ScalarTerm::value(ValueId::new(4).unwrap(), ScalarType::Boolean);
        let b_high = ScalarTerm::value(ValueId::new(5).unwrap(), ScalarType::Boolean);
        let join = Proposition::Disjunction(vec![
            Proposition::Conjunction(vec![
                Proposition::Equal(
                    v3.clone(),
                    ScalarTerm::ExactIntegerMultiply {
                        scalar_type: int,
                        left: Box::new(v1.clone()),
                        right: Box::new(v2.clone()),
                    },
                ),
                Proposition::LessThan(v1.clone(), u64_lit(16)),
                Proposition::LessOrEqual(v2.clone(), u64_lit(64)),
                Proposition::LessOrEqual(v3.clone(), u64_lit(960)),
            ]),
            Proposition::Conjunction(vec![
                Proposition::Equal(v3.clone(), u64_lit(0)),
                Proposition::LessOrEqual(u64_lit(16), v1.clone()),
            ]),
        ]);
        let axioms = [
            Proposition::Equal(
                b_low.clone(),
                ScalarTerm::IntegerLessThan {
                    scalar_type: int,
                    left: Box::new(v3.clone()),
                    right: Box::new(u64_lit(128)),
                },
            ),
            Proposition::Equal(
                b_high.clone(),
                ScalarTerm::IntegerLessThan {
                    scalar_type: int,
                    left: Box::new(v3.clone()),
                    right: Box::new(u64_lit(192)),
                },
            ),
        ];
        // Positive: `128 <= v3 < 192` is satisfiable (`v1 = 2, v2 = 64, v3 = 128`).
        let sat = [
            Proposition::Equal(b_low.clone(), ScalarTerm::Boolean(false)),
            Proposition::Equal(b_high.clone(), ScalarTerm::Boolean(true)),
            join.clone(),
        ];
        let mut activity = ProofSearchActivity::default();
        let prover = Prover::new(&context, &sat, &axioms, &values, &mut activity);
        assert!(prover.has_scalar_counterexample(&Proposition::Falsehood));

        // Negative twin: `v3 >= 1000` contradicts both join arms (`<= 960` and `== 0`).
        let unsat = [Proposition::LessOrEqual(u64_lit(1000), v3), join];
        let mut activity = ProofSearchActivity::default();
        let prover = Prover::new(&context, &unsat, &axioms, &values, &mut activity);
        assert!(!prover.has_scalar_counterexample(&Proposition::Falsehood));
    }

    #[test]
    fn guided_counterexample_synthesizes_bitfields_and_rejects_conflicting_fields() {
        let int = u64_ty();
        let u64s = ScalarType::Integer(int);
        let (values, context) = make_table(&[(1, u64s), (2, ScalarType::Boolean)]);
        let v1 = ScalarTerm::value(ValueId::new(1).unwrap(), u64s);
        let flag = ScalarTerm::value(ValueId::new(2).unwrap(), ScalarType::Boolean);
        let top_bits = ScalarTerm::IntegerBitwiseAnd {
            scalar_type: int,
            left: Box::new(ScalarTerm::ExactIntegerShiftRight {
                value_type: int,
                count_type: int,
                value: Box::new(v1.clone()),
                count: Box::new(u64_lit(60)),
            }),
            right: Box::new(u64_lit(3)),
        };
        let high_bit_zero = ScalarTerm::IntegerEqual {
            scalar_type: int,
            left: Box::new(ScalarTerm::IntegerBitwiseAnd {
                scalar_type: int,
                left: Box::new(v1.clone()),
                right: Box::new(u64_lit(1u128 << 63)),
            }),
            right: Box::new(u64_lit(0)),
        };
        let axioms = [Proposition::Equal(
            flag.clone(),
            ScalarTerm::BooleanNot {
                operand: Box::new(high_bit_zero),
            },
        )];
        let sat = [
            Proposition::Equal(flag.clone(), ScalarTerm::Boolean(true)),
            Proposition::Disjunction(vec![
                Proposition::Equal(top_bits.clone(), u64_lit(1)),
                Proposition::Equal(top_bits.clone(), u64_lit(2)),
            ]),
        ];
        let mut activity = ProofSearchActivity::default();
        let prover = Prover::new(&context, &sat, &axioms, &values, &mut activity);
        assert!(prover.has_scalar_counterexample(&Proposition::Falsehood));

        // Negative twin: demanding both `((v1 >> 60) & 3) == 1` and `== 2` is unsatisfiable.
        let unsat = [
            Proposition::Equal(flag, ScalarTerm::Boolean(true)),
            Proposition::Equal(top_bits.clone(), u64_lit(1)),
            Proposition::Equal(top_bits, u64_lit(2)),
        ];
        let mut activity = ProofSearchActivity::default();
        let prover = Prover::new(&context, &unsat, &axioms, &values, &mut activity);
        assert!(!prover.has_scalar_counterexample(&Proposition::Falsehood));
    }

    #[test]
    fn guided_counterexample_handles_static_structural_reads_and_enforces_consistency() {
        let int = u64_ty();
        let u64s = ScalarType::Integer(int);
        let (values, context) = make_table(&[
            (1, u64s),
            (2, u64s),
            (3, u64s),
            (4, u64s),
            (5, ScalarType::Boolean),
        ]);
        let idx_a = ScalarTerm::value(ValueId::new(1).unwrap(), u64s);
        let idx_b = ScalarTerm::value(ValueId::new(2).unwrap(), u64s);
        let elem_a = ScalarTerm::value(ValueId::new(3).unwrap(), u64s);
        let elem_b = ScalarTerm::value(ValueId::new(4).unwrap(), u64s);
        let neq_flag = ScalarTerm::value(ValueId::new(5).unwrap(), ScalarType::Boolean);
        let read = |slot: u64| ScalarTerm::StructuralRead {
            root: PlaceId::new(1).unwrap(),
            path: vec![
                ScalarReadProjection::Static(CanonicalStructuralPathSegment::Field(
                    StructuralFieldId::new(1).unwrap(),
                )),
                ScalarReadProjection::Static(CanonicalStructuralPathSegment::FixedIndex(slot)),
            ],
            scalar_type: u64s,
        };
        let load_axiom = |idx: &ScalarTerm, dst: &ScalarTerm| {
            Proposition::Disjunction(vec![
                Proposition::Conjunction(vec![
                    Proposition::Equal(idx.clone(), u64_lit(0)),
                    Proposition::Equal(dst.clone(), read(0)),
                ]),
                Proposition::Conjunction(vec![
                    Proposition::Equal(idx.clone(), u64_lit(1)),
                    Proposition::Equal(dst.clone(), read(1)),
                ]),
            ])
        };
        let axioms = [
            load_axiom(&idx_a, &elem_a),
            load_axiom(&idx_b, &elem_b),
            Proposition::Equal(
                neq_flag.clone(),
                ScalarTerm::BooleanNot {
                    operand: Box::new(ScalarTerm::IntegerEqual {
                        scalar_type: int,
                        left: Box::new(elem_a),
                        right: Box::new(elem_b),
                    }),
                },
            ),
        ];
        // Positive: `idx_a < 2, idx_b < 2, arr[idx_a] != arr[idx_b]` is satisfiable (`0 != 1`).
        let sat = [
            Proposition::LessThan(idx_a.clone(), u64_lit(2)),
            Proposition::LessThan(idx_b.clone(), u64_lit(2)),
            Proposition::Equal(neq_flag.clone(), ScalarTerm::Boolean(true)),
        ];
        let mut activity = ProofSearchActivity::default();
        let prover = Prover::new(&context, &sat, &axioms, &values, &mut activity);
        assert!(prover.has_scalar_counterexample(&Proposition::Falsehood));

        // Negative twin: forcing `idx_a == 0` and `idx_b == 0` makes `arr[0] != arr[0]` impossible.
        let unsat = [
            Proposition::Equal(idx_a, u64_lit(0)),
            Proposition::Equal(idx_b, u64_lit(0)),
            Proposition::Equal(neq_flag, ScalarTerm::Boolean(true)),
        ];
        let mut activity = ProofSearchActivity::default();
        let prover = Prover::new(&context, &unsat, &axioms, &values, &mut activity);
        assert!(!prover.has_scalar_counterexample(&Proposition::Falsehood));
    }

    #[test]
    fn guided_counterexample_solves_variable_mask_and_boolean_disequality() {
        let int = u64_ty();
        let u64s = ScalarType::Integer(int);
        let (values, context) = make_table(&[
            (1, u64s),
            (2, u64s),
            (3, u64s),
            (4, ScalarType::Boolean),
            (5, ScalarType::Boolean),
            (6, ScalarType::Boolean),
        ]);
        let a = ScalarTerm::value(ValueId::new(1).unwrap(), u64s);
        let b = ScalarTerm::value(ValueId::new(2).unwrap(), u64s);
        let mask = ScalarTerm::value(ValueId::new(3).unwrap(), u64s);
        let fa = ScalarTerm::value(ValueId::new(4).unwrap(), ScalarType::Boolean);
        let fb = ScalarTerm::value(ValueId::new(5).unwrap(), ScalarType::Boolean);
        let diff = ScalarTerm::value(ValueId::new(6).unwrap(), ScalarType::Boolean);
        let test_nonzero = |x: &ScalarTerm| ScalarTerm::BooleanNot {
            operand: Box::new(ScalarTerm::IntegerEqual {
                scalar_type: int,
                left: Box::new(ScalarTerm::IntegerBitwiseAnd {
                    scalar_type: int,
                    left: Box::new(x.clone()),
                    right: Box::new(mask.clone()),
                }),
                right: Box::new(u64_lit(0)),
            }),
        };
        let axioms = [Proposition::Equal(
            diff.clone(),
            ScalarTerm::BooleanNot {
                operand: Box::new(ScalarTerm::BooleanEqual {
                    left: Box::new(fa.clone()),
                    right: Box::new(fb.clone()),
                }),
            },
        )];
        let join_a = Proposition::Disjunction(vec![
            Proposition::Conjunction(vec![
                Proposition::Equal(fa.clone(), ScalarTerm::Boolean(false)),
                Proposition::Equal(fa.clone(), test_nonzero(&a)),
            ]),
            Proposition::Conjunction(vec![
                Proposition::Equal(fa.clone(), ScalarTerm::Boolean(true)),
                Proposition::Equal(fa, test_nonzero(&a)),
            ]),
        ]);
        let join_b = Proposition::Disjunction(vec![
            Proposition::Conjunction(vec![
                Proposition::Equal(fb.clone(), ScalarTerm::Boolean(false)),
                Proposition::Equal(fb.clone(), test_nonzero(&b)),
            ]),
            Proposition::Conjunction(vec![
                Proposition::Equal(fb.clone(), ScalarTerm::Boolean(true)),
                Proposition::Equal(fb, test_nonzero(&b)),
            ]),
        ]);
        let sat = [
            Proposition::Equal(diff.clone(), ScalarTerm::Boolean(true)),
            join_a.clone(),
            join_b.clone(),
        ];
        let mut activity = ProofSearchActivity::default();
        let prover = Prover::new(&context, &sat, &axioms, &values, &mut activity);
        assert!(prover.has_scalar_counterexample(&Proposition::Falsehood));

        // Negative twin: when `a == b`, `(a & mask) != 0` and `(b & mask) != 0` must match.
        let unsat = [
            Proposition::Equal(diff, ScalarTerm::Boolean(true)),
            Proposition::Equal(a, b),
            join_a,
            join_b,
        ];
        let mut activity = ProofSearchActivity::default();
        let prover = Prover::new(&context, &unsat, &axioms, &values, &mut activity);
        assert!(!prover.has_scalar_counterexample(&Proposition::Falsehood));
    }

    #[test]
    fn guided_goal_negation_finds_later_falsifying_arm_and_respects_all_zero_twin() {
        let int = u64_ty();
        let u64s = ScalarType::Integer(int);
        let (values, context) = make_table(&[(1, ScalarType::Boolean), (2, u64s), (3, u64s)]);
        let flag = ScalarTerm::value(ValueId::new(1).unwrap(), ScalarType::Boolean);
        let tag = ScalarTerm::value(ValueId::new(2).unwrap(), ScalarType::Integer(int));
        let out = ScalarTerm::value(ValueId::new(3).unwrap(), ScalarType::Integer(int));
        // Five arms where arms 0..=3 assign `out == 0`, while arm 4 assigns `out == 16`.
        let join_with_16 = Proposition::Disjunction(vec![
            Proposition::Conjunction(vec![
                Proposition::Equal(flag.clone(), ScalarTerm::Boolean(false)),
                Proposition::Equal(out.clone(), u64_lit(0)),
            ]),
            Proposition::Conjunction(vec![
                Proposition::Equal(flag.clone(), ScalarTerm::Boolean(true)),
                Proposition::Equal(tag.clone(), u64_lit(1)),
                Proposition::Equal(out.clone(), u64_lit(0)),
            ]),
            Proposition::Conjunction(vec![
                Proposition::Equal(flag.clone(), ScalarTerm::Boolean(true)),
                Proposition::Equal(tag.clone(), u64_lit(2)),
                Proposition::Equal(out.clone(), u64_lit(0)),
            ]),
            Proposition::Conjunction(vec![
                Proposition::Equal(flag.clone(), ScalarTerm::Boolean(true)),
                Proposition::Equal(tag.clone(), u64_lit(3)),
                Proposition::Equal(out.clone(), u64_lit(0)),
            ]),
            Proposition::Conjunction(vec![
                Proposition::Equal(flag.clone(), ScalarTerm::Boolean(true)),
                Proposition::Equal(tag.clone(), u64_lit(4)),
                Proposition::Equal(out.clone(), u64_lit(16)),
            ]),
        ]);
        let goal = Proposition::LessOrEqual(out.clone(), u64_lit(0));
        let sat = [join_with_16];
        let mut activity = ProofSearchActivity::default();
        let prover =
            Prover::new(&context, &sat, &[], &values, &mut activity).with_speculative_join_budget();
        assert!(prover.has_scalar_counterexample(&goal));

        // Negative twin: every arm assigns `out == 0`, so `out <= 0` has no counterexample.
        let join_all_zero = Proposition::Disjunction(vec![
            Proposition::Conjunction(vec![
                Proposition::Equal(flag.clone(), ScalarTerm::Boolean(false)),
                Proposition::Equal(out.clone(), u64_lit(0)),
            ]),
            Proposition::Conjunction(vec![
                Proposition::Equal(flag, ScalarTerm::Boolean(true)),
                Proposition::Equal(tag, u64_lit(4)),
                Proposition::Equal(out, u64_lit(0)),
            ]),
        ]);
        let unsat = [join_all_zero];
        let mut activity = ProofSearchActivity::default();
        let prover = Prover::new(&context, &unsat, &[], &values, &mut activity)
            .with_speculative_join_budget();
        assert!(!prover.has_scalar_counterexample(&goal));
    }

    #[test]
    fn guided_endpoint_models_witness_low_and_high_across_chained_disjunctions() {
        let int = u64_ty();
        let u64s = ScalarType::Integer(int);
        let (values, context) = make_table(&[(1, ScalarType::Boolean), (2, u64s), (3, u64s)]);
        let cond = ScalarTerm::value(ValueId::new(1).unwrap(), ScalarType::Boolean);
        let mid = ScalarTerm::value(ValueId::new(2).unwrap(), ScalarType::Integer(int));
        let out_id = ValueId::new(3).unwrap();
        let out = ScalarTerm::value(out_id, ScalarType::Integer(int));
        let step1 = Proposition::Disjunction(vec![
            Proposition::Conjunction(vec![
                Proposition::Equal(cond.clone(), ScalarTerm::Boolean(false)),
                Proposition::Equal(mid.clone(), u64_lit(10)),
            ]),
            Proposition::Conjunction(vec![
                Proposition::Equal(cond.clone(), ScalarTerm::Boolean(true)),
                Proposition::Equal(mid.clone(), u64_lit(20)),
            ]),
        ]);
        let step2 = Proposition::Disjunction(vec![
            Proposition::Conjunction(vec![
                Proposition::Equal(mid.clone(), u64_lit(10)),
                Proposition::Equal(out.clone(), u64_lit(10)),
            ]),
            Proposition::Conjunction(vec![
                Proposition::Equal(mid, u64_lit(20)),
                Proposition::Equal(out.clone(), u64_lit(20)),
            ]),
        ]);
        let assumptions = [step1, step2];
        let mut activity = ProofSearchActivity::default();
        let prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
        let cands = [
            semantic_vocabulary::IntegerValue::Unsigned(9),
            semantic_vocabulary::IntegerValue::Unsigned(10),
            semantic_vocabulary::IntegerValue::Unsigned(20),
            semantic_vocabulary::IntegerValue::Unsigned(21),
        ];
        let models = prover.validated_endpoint_values(
            out_id,
            &out,
            int,
            semantic_vocabulary::IntegerValue::Unsigned(0),
            semantic_vocabulary::IntegerValue::Unsigned(u64::MAX as u128),
            &cands,
        );
        // Positive: concrete models witness both 10 and 20 through the two chained disjunctions.
        assert_eq!(
            models[0],
            Some(semantic_vocabulary::IntegerValue::Unsigned(10))
        );
        assert_eq!(
            models[1],
            Some(semantic_vocabulary::IntegerValue::Unsigned(20))
        );
        // Negative invariant: validated models never fabricate values outside [10, 20].
        assert!(models[0].unwrap() >= semantic_vocabulary::IntegerValue::Unsigned(10));
        assert!(models[1].unwrap() <= semantic_vocabulary::IntegerValue::Unsigned(20));
    }
}
