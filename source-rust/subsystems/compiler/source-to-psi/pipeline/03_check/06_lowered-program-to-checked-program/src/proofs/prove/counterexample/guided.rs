//! Disjunction-, bitfield-, and static-read-guided scalar model search.
//!
//! Runs only after the fast extremal and endpoint seed passes fail to find a
//! counterexample. Every proposed assignment is validated strictly against all
//! original assumptions, axioms, and the goal before returning `true`, so this
//! search can only prune provably-false searches and never weakens verification.

use super::*;

impl Prover<'_> {
    pub(super) fn definition_rhs(&self, id: ValueId) -> Option<&ScalarTerm> {
        let equation_index = (*self.definitions.get(id)?)?;
        let fact_index = *self.equations.get(equation_index)?;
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
                if let (ScalarTerm::Value { id: a, .. }, ScalarTerm::Value { id: b, .. }) =
                    (left.as_ref(), right.as_ref())
                {
                    let a = self.unwrap_value_alias(*a);
                    let b = self.unwrap_value_alias(*b);
                    if a != b {
                        if polarity {
                            if !hints.add_equal_boolean_pair(a, b) {
                                return false;
                            }
                        } else if hints.distinct_booleans.len() < 16 {
                            if hints
                                .equal_pairs
                                .iter()
                                .any(|&(x, y)| (x == a && y == b) || (x == b && y == a))
                            {
                                return false;
                            }
                            hints.distinct_booleans.push((a, b));
                        }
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

    fn is_assignable_structural_read_target(&self, id: ValueId) -> bool {
        self.definition_rhs(id).is_none_or(|rhs| {
            matches!(
                rhs,
                ScalarTerm::Value { .. } | ScalarTerm::StructuralRead { .. }
            )
        })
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
                if self.is_assignable_structural_read_target(target) {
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
        if let (ScalarTerm::Value { id: a, .. }, ScalarTerm::Value { id: b, .. }) = (left, right) {
            let a = self.unwrap_value_alias(*a);
            let b = self.unwrap_value_alias(*b);
            if a != b {
                if equal {
                    if !hints.add_equal_integer_pair(a, b, integer) {
                        return false;
                    }
                } else {
                    if hints
                        .equal_pairs
                        .iter()
                        .any(|&(x, y)| (x == a && y == b) || (x == b && y == a))
                    {
                        return false;
                    }
                    if hints.distinct_pairs.len() < 16 {
                        hints.distinct_pairs.push((a, b, integer));
                    }
                }
            }
        }
        true
    }

    fn unwrap_order_value_term(
        &self,
        term: &ScalarTerm,
        integer: IntegerType,
    ) -> Option<(ValueId, IntegerType)> {
        match term {
            ScalarTerm::Value { id, .. } => {
                let target = self.unwrap_value_alias(*id);
                if !self.is_assignable_structural_read_target(target) {
                    return None;
                }
                Some((target, integer))
            }
            ScalarTerm::IntegerWiden {
                source_type,
                target_type,
                operand,
            } if *target_type == integer => {
                if let ScalarTerm::Value { id, .. } = operand.as_ref() {
                    let target = self.unwrap_value_alias(*id);
                    if self.is_assignable_structural_read_target(target) {
                        return Some((target, *source_type));
                    }
                }
                None
            }
            _ => None,
        }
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
        {
            if let Some((target, target_ty)) = self.unwrap_order_value_term(left, integer) {
                if let Some(narrowed) = narrow_bound_raw(integer, target_ty, raw, true, strict) {
                    return hints.tighten_upper(target, target_ty, narrowed.0, narrowed.1);
                }
                return true;
            }
            if !is_signed_integer(integer)
                && let ScalarTerm::ExactIntegerAdd {
                    scalar_type,
                    left: a,
                    right: b,
                } = left
                && *scalar_type == integer
            {
                let mut ok = true;
                if let Some((a_id, a_ty)) = self.unwrap_order_value_term(a, integer)
                    && let Some((bound, s)) = narrow_bound_raw(integer, a_ty, raw, true, strict)
                {
                    ok &= hints.tighten_upper(a_id, a_ty, bound, s);
                }
                if let Some((b_id, b_ty)) = self.unwrap_order_value_term(b, integer)
                    && let Some((bound, s)) = narrow_bound_raw(integer, b_ty, raw, true, strict)
                {
                    ok &= hints.tighten_upper(b_id, b_ty, bound, s);
                }
                return ok;
            }
        }
        // `left < right` or `left <= right` with constant `left` -> lower bound on `right`.
        if let Some((ty, raw)) = self.resolve_const_u128(left, &hints.forced, depth)
            && ty == integer
        {
            if let Some((target, target_ty)) = self.unwrap_order_value_term(right, integer) {
                if let Some(narrowed) = narrow_bound_raw(integer, target_ty, raw, false, strict) {
                    return hints.tighten_lower(target, target_ty, narrowed.0, narrowed.1);
                }
                return true;
            }
            if !is_signed_integer(integer) {
                let expanded_right = match right {
                    ScalarTerm::Value { id, .. } => self.definition_rhs(*id).unwrap_or(right),
                    other => other,
                };
                if let ScalarTerm::ExactIntegerSubtract {
                    scalar_type,
                    left: sub_left,
                    right: sub_right,
                } = expanded_right
                    && *scalar_type == integer
                {
                    if let Some((ty, c2)) = self.resolve_const_u128(sub_left, &hints.forced, depth)
                        && ty == integer
                    {
                        let Some(room) = c2.checked_sub(raw) else {
                            return false;
                        };
                        if strict && room == 0 {
                            return false;
                        }
                        if let Some((r_id, r_ty)) = self.unwrap_order_value_term(sub_right, integer)
                            && let Some((bound, s)) =
                                narrow_bound_raw(integer, r_ty, room, true, strict)
                        {
                            return hints.tighten_upper(r_id, r_ty, bound, s);
                        }
                        return true;
                    }
                    // Unsigned `raw <(=) sub_left - sub_right` implies `sub_right + raw + strict <= sub_left`.
                    if let (Some((l_id, l_ty)), Some((r_id, r_ty))) = (
                        self.unwrap_order_value_term(sub_left, integer),
                        self.unwrap_order_value_term(sub_right, integer),
                    ) && l_ty == integer
                        && r_ty == integer
                    {
                        let Some(gap) = raw.checked_add(u128::from(strict)) else {
                            return false;
                        };
                        if l_id == r_id {
                            return gap == 0;
                        }
                        hints.add_var_order_gap(r_id, l_id, integer, gap);
                        return true;
                    }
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
            return true;
        }
        // Unsigned `left <= C - rhs` implies `left <= C` (or `<`) and `rhs <= C` (or `<`).
        if !is_signed_integer(integer) {
            let expanded_right = match right {
                ScalarTerm::Value { id, .. } => self.definition_rhs(*id).unwrap_or(right),
                other => other,
            };
            if let ScalarTerm::ExactIntegerSubtract {
                scalar_type,
                left: sub_left,
                right: sub_right,
            } = expanded_right
                && *scalar_type == integer
                && let Some((ty, raw)) = self.resolve_const_u128(sub_left, &hints.forced, depth)
                && ty == integer
            {
                let mut ok = true;
                if let Some((l_id, l_ty)) = self.unwrap_order_value_term(left, integer)
                    && let Some((bound, s)) = narrow_bound_raw(integer, l_ty, raw, true, strict)
                {
                    ok &= hints.tighten_upper(l_id, l_ty, bound, s);
                }
                if let Some((r_id, r_ty)) = self.unwrap_order_value_term(sub_right, integer)
                    && let Some((bound, s)) = narrow_bound_raw(integer, r_ty, raw, true, strict)
                {
                    ok &= hints.tighten_upper(r_id, r_ty, bound, s);
                }
                return ok;
            }
        }
        // Unsigned `(MAX - sub) < right` requires `sub >= 1` and `right >= 1`.
        if strict && !is_signed_integer(integer) {
            let expanded_left = match left {
                ScalarTerm::Value { id, .. } => self.definition_rhs(*id).unwrap_or(left),
                other => other,
            };
            if let ScalarTerm::ExactIntegerSubtract {
                scalar_type,
                left: sub_left,
                right: sub_right,
            } = expanded_left
                && *scalar_type == integer
                && let Some((ty, c_raw)) = self.resolve_const_u128(sub_left, &hints.forced, depth)
                && ty == integer
                && c_raw == all
            {
                let mut ok = true;
                if let Some((s_id, s_ty)) = self.unwrap_order_value_term(sub_right, integer)
                    && let Some((bound, s)) = narrow_bound_raw(integer, s_ty, 0, false, true)
                {
                    ok &= hints.tighten_lower(s_id, s_ty, bound, s);
                }
                if let Some((r_id, r_ty)) = self.unwrap_order_value_term(right, integer)
                    && let Some((bound, s)) = narrow_bound_raw(integer, r_ty, 0, false, true)
                {
                    ok &= hints.tighten_lower(r_id, r_ty, bound, s);
                }
                return ok;
            }
        }
        // Unsigned `a + c <(=) b` (including through a single SSA definition on `left`).
        if !is_signed_integer(integer)
            && let Some((b_id, b_ty)) = self.unwrap_order_value_term(right, integer)
            && b_ty == integer
        {
            let expanded_left = match left {
                ScalarTerm::Value { id, .. } => self.definition_rhs(*id).unwrap_or(left),
                other => other,
            };
            if let ScalarTerm::ExactIntegerAdd {
                scalar_type,
                left: add_left,
                right: add_right,
            } = expanded_left
                && *scalar_type == integer
            {
                let pair = if let Some((ty, c_raw)) =
                    self.resolve_const_u128(add_right, &hints.forced, depth)
                    && ty == integer
                    && let Some((a_id, a_ty)) = self.unwrap_order_value_term(add_left, integer)
                    && a_ty == integer
                {
                    Some((a_id, c_raw))
                } else if let Some((ty, c_raw)) =
                    self.resolve_const_u128(add_left, &hints.forced, depth)
                    && ty == integer
                    && let Some((a_id, a_ty)) = self.unwrap_order_value_term(add_right, integer)
                    && a_ty == integer
                {
                    Some((a_id, c_raw))
                } else {
                    None
                };
                if let Some((a_id, c_raw)) = pair {
                    let Some(gap) = c_raw.checked_add(u128::from(strict)) else {
                        return false;
                    };
                    if a_id == b_id {
                        return gap == 0;
                    }
                    hints.add_var_order_gap(a_id, b_id, integer, gap);
                    return true;
                }
            }
        }
        // Two-variable ordering `a < b` or `a <= b`.
        if let (Some((a_id, a_ty)), Some((b_id, b_ty))) = (
            self.unwrap_order_value_term(left, integer),
            self.unwrap_order_value_term(right, integer),
        ) && a_ty == integer
            && b_ty == integer
        {
            if a_id == b_id {
                return !strict;
            }
            if strict
                && hints
                    .equal_pairs
                    .iter()
                    .any(|&(x, y)| (x == a_id && y == b_id) || (x == b_id && y == a_id))
            {
                return false;
            }
            hints.add_var_order(a_id, b_id, integer, strict);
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
                if let [Proposition::LessThan(a1, b1), Proposition::LessThan(a2, b2)] =
                    parts.as_slice()
                    && a1 == b2
                    && b1 == a2
                    && let Some(integer) = a1.scalar_type().as_integer()
                {
                    if !is_signed_integer(integer) {
                        if let Some((ty, raw)) =
                            self.resolve_const_u128(a1, &hints.forced, depth - 1)
                            && ty == integer
                            && raw == 0
                        {
                            return self.collect_integer_order_hint(
                                integer,
                                a1,
                                b1,
                                true,
                                hints,
                                depth - 1,
                            );
                        }
                        if let Some((ty, raw)) =
                            self.resolve_const_u128(b1, &hints.forced, depth - 1)
                            && ty == integer
                            && raw == 0
                        {
                            return self.collect_integer_order_hint(
                                integer,
                                b1,
                                a1,
                                true,
                                hints,
                                depth - 1,
                            );
                        }
                    }
                    return self.collect_integer_equality_hint(
                        integer,
                        a1,
                        b1,
                        false,
                        hints,
                        depth - 1,
                    );
                }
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
                    if let (ScalarTerm::Value { id: a, .. }, ScalarTerm::Value { id: b, .. }) =
                        (left, right)
                    {
                        let a = self.unwrap_value_alias(*a);
                        let b = self.unwrap_value_alias(*b);
                        if a != b {
                            return hints.add_equal_boolean_pair(a, b);
                        }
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
    ) -> Result<Option<semantic_vocabulary::IntegerValue>, GuidedFail> {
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
        let relaxed_intervals = (!hints.var_orders.is_empty()).then(|| {
            let mut work = hints.intervals.clone();
            relax_var_orders(
                &mut work,
                &values,
                &prep.is_defined,
                &hints.var_orders,
                &hints.distinct_pairs,
            );
            work
        });
        let effective_intervals = relaxed_intervals.as_ref().unwrap_or(&hints.intervals);
        // 1. Apply explicit constant hints and synthesized bitfields (including
        //    on non-entry storage contents whose only definition is a disjunction
        //    axiom such as an array load).
        let mut hinted = hints.forced.matching_ids(Option::is_some);
        let bitfields = hints.bitfields.matching_ids(Option::is_some);
        if !bitfields.is_empty() {
            hinted.extend(bitfields);
            hinted.sort_unstable();
            hinted.dedup();
        }
        for id in hinted {
            if !self.is_assignable_structural_read_target(id) {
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
                && let Some(slot) = values.get_mut(id)
                && slot.is_none()
            {
                let range = effective_intervals.get(id).and_then(Option::as_ref);
                let fits = |lit: &ScalarTerm| {
                    range.is_none_or(|r| {
                        lit.integer_value()
                            .is_some_and(|(_, v)| r.contains_integer(v))
                    })
                };
                let chosen = bits
                    .synthesize(upper)
                    .filter(fits)
                    .or_else(|| bits.synthesize(!upper).filter(fits))
                    .or_else(|| {
                        range.and_then(|r| {
                            r.pick(upper)
                                .filter(|lit| bits.matches_scalar(lit))
                                .or_else(|| r.pick(!upper).filter(|lit| bits.matches_scalar(lit)))
                                .or_else(|| {
                                    r.pick_staggered(1, upper)
                                        .filter(|lit| bits.matches_scalar(lit))
                                })
                        })
                    })
                    .or_else(|| bits.synthesize(upper));
                if let Some(lit) = chosen {
                    *slot = Some(lit);
                }
            }
        }
        // Apply two-variable boolean disequality hints (`a != b`).
        for &(a, b) in &hints.distinct_booleans {
            if !self.is_assignable_structural_read_target(a)
                || !self.is_assignable_structural_read_target(b)
            {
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
        // Pairs already ordered in `var_orders` were upgraded to strict edges in
        // `relax_var_orders`, so let `effective_intervals` place them in order.
        for &(a, b, integer) in &hints.distinct_pairs {
            if !self.is_assignable_structural_read_target(a)
                || !self.is_assignable_structural_read_target(b)
            {
                continue;
            }
            if hints
                .var_orders
                .iter()
                .any(|&(l, r, _, _)| (l == a && r == b) || (l == b && r == a))
            {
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
        // `res` has a tight interval target from downstream guards (including
        // bounds propagated across variable equalities/orders).
        for arith in &hints.join_arith {
            let Some(Some(target)) = effective_intervals.get(arith.result) else {
                continue;
            };
            let left_range = effective_intervals
                .get(arith.left)
                .and_then(Option::as_ref)
                .cloned()
                .or_else(|| TightRange::carrier(arith.integer));
            let right_range = effective_intervals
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
        for id in effective_intervals.matching_ids(Option::is_some) {
            if prep.is_defined.get(id) == Some(&true)
                && !self.is_assignable_structural_read_target(id)
            {
                continue;
            }
            if values.get(id).and_then(Option::as_ref).is_some() {
                continue;
            }
            if let Some(Some(range)) = effective_intervals.get(id) {
                if hints.is_join_output(id) && !range.is_point() {
                    continue;
                }
                let ordered = !hints.var_orders.is_empty()
                    && hints
                        .var_orders
                        .iter()
                        .any(|&(l, r, _, _)| l == id || r == id);
                let picked = if stagger && !ordered {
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
        if !hints.equal_pairs.is_empty() {
            for _ in 0..4 {
                let mut eq_changed = false;
                for &(a, b) in &hints.equal_pairs {
                    let av = values.get(a).and_then(Option::as_ref).cloned();
                    let bv = values.get(b).and_then(Option::as_ref).cloned();
                    match (av, bv) {
                        (Some(v), None) if self.is_assignable_structural_read_target(b) => {
                            if let Some(slot) = values.get_mut(b) {
                                *slot = Some(v);
                                eq_changed = true;
                            }
                        }
                        (None, Some(v)) if self.is_assignable_structural_read_target(a) => {
                            if let Some(slot) = values.get_mut(a) {
                                *slot = Some(v);
                                eq_changed = true;
                            }
                        }
                        _ => {}
                    }
                }
                if !eq_changed {
                    break;
                }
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
        //    with unit-only join-output resolution so undecided disjunction arms do
        //    not prematurely commit join outputs before inputs are known.
        let no_fallback = |_: ValueId| None;
        for _ in 0..24 {
            prep.equation_graph
                .propagate_values(self, &mut values, &no_fallback);
            if !self.fill_disjunction_join_outputs(
                &mut values,
                &mut read_values,
                effective_intervals,
                &hints.join_outputs,
                None,
                None,
                upper,
                has_structural_reads,
                true,
            ) {
                break;
            }
        }
        // 3. Fill remaining non-defined inputs via `extremal`, resolve array-load
        //    and join-output disjunctions using concrete extremal values (keeping
        //    unassigned join outputs unset during arm selection), and finish
        //    equation propagation.
        let mut read_undo: Vec<ValueId> = Vec::new();
        for _ in 0..16 {
            let mut changed = false;
            if has_structural_reads {
                for prop in self.assumptions.iter().chain(self.axioms) {
                    if !matches!(prop, Proposition::Disjunction(_))
                        && proposition_has_structural_read(prop)
                    {
                        read_undo.clear();
                        if let Ok(true) = self.assign_arm_equalities(
                            prop,
                            &mut values,
                            &mut read_values,
                            &hints.join_outputs,
                            Some(&extremal),
                            Some(upper),
                            has_structural_reads,
                            &mut read_undo,
                            6,
                        ) {
                            changed = true;
                        }
                    }
                }
            }
            changed |= self.fill_disjunction_join_outputs(
                &mut values,
                &mut read_values,
                effective_intervals,
                &hints.join_outputs,
                Some(&extremal),
                Some(upper),
                upper,
                has_structural_reads,
                false,
            );
            prep.equation_graph
                .propagate_values(self, &mut values, &extremal);
            if !changed {
                break;
            }
        }
        let lookup = RowsFallbackLookup {
            rows: &values,
            fallback: &extremal,
        };
        let eval = |p: &Proposition| -> Option<bool> {
            eval_prop_fast(p, &lookup, &read_values, Some(upper), has_structural_reads)
        };
        if eval(goal) != Some(false) {
            return Err(GuidedFail::Goal);
        }
        for (index, assumption) in self.assumptions.iter().enumerate() {
            if eval(assumption) != Some(true) {
                return Err(GuidedFail::Assumption(index));
            }
        }
        for (index, axiom) in self.axioms.iter().enumerate() {
            if eval(axiom) != Some(true) {
                return Err(GuidedFail::Axiom(index));
            }
        }
        Ok(observe.and_then(|id| {
            values
                .get(id)?
                .as_ref()
                .and_then(|t| t.integer_value().map(|(_, n)| n))
                .or_else(|| extremal(id)?.integer_value().map(|(_, n)| n))
        }))
    }

    #[allow(clippy::too_many_arguments)]
    fn fill_disjunction_join_outputs(
        &self,
        values: &mut ValueRows<Option<ScalarTerm>>,
        read_values: &mut Vec<(StructuralReadKey, ScalarTerm)>,
        intervals: &ValueRows<Option<TightRange>>,
        join_outputs: &ValueRows<bool>,
        fallback: Option<&dyn Fn(ValueId) -> Option<ScalarTerm>>,
        read_upper: Option<bool>,
        prefer_last_arm: bool,
        has_structural_reads: bool,
        unit_only: bool,
    ) -> bool {
        let mut changed = false;
        let mut undo_vals: Vec<ValueId> = Vec::new();
        let eval_now = |p: &Proposition,
                        vals: &ValueRows<Option<ScalarTerm>>,
                        reads: &[(StructuralReadKey, ScalarTerm)]|
         -> Option<bool> {
            let lookup = RowsAnyFallbackLookup {
                rows: vals,
                fallback: |id: ValueId| {
                    if join_outputs.get(id).copied().unwrap_or(false) {
                        None
                    } else {
                        fallback.and_then(|f| f(id))
                    }
                },
            };
            eval_prop_fast(p, &lookup, reads, None, has_structural_reads)
        };
        for assumption in self.assumptions.iter().chain(self.axioms) {
            for_each_conjunctive_disjunction(assumption, 6, &mut |_disj, arms| {
                if unit_only {
                    let mut live_arm: Option<&Proposition> = None;
                    for arm in arms {
                        match eval_now(arm, values, read_values) {
                            Some(true) => return,
                            Some(false) => continue,
                            None => {
                                if live_arm.is_some() {
                                    return;
                                }
                                live_arm = Some(arm);
                            }
                        }
                    }
                    let Some(arm) = live_arm else {
                        return;
                    };
                    undo_vals.clear();
                    let saved_reads = read_values.len();
                    match self.assign_arm_equalities(
                        arm,
                        values,
                        read_values,
                        join_outputs,
                        fallback,
                        read_upper,
                        has_structural_reads,
                        &mut undo_vals,
                        6,
                    ) {
                        Ok(arm_changed) if eval_now(arm, values, read_values) != Some(false) => {
                            if arm_changed {
                                changed = true;
                            }
                        }
                        _ => {
                            for id in undo_vals.drain(..) {
                                if let Some(slot) = values.get_mut(id) {
                                    *slot = None;
                                }
                            }
                            read_values.truncate(saved_reads);
                        }
                    }
                    return;
                }
                // Single pass over arms: short-circuit immediately if any arm
                // already holds, try interval-compatible live arms inline, and
                // retain non-interval live arms only as a fallback.
                let mut fallback_arms: Vec<usize> = Vec::new();
                for step in 0..arms.len() {
                    let arm_idx = if prefer_last_arm {
                        arms.len() - 1 - step
                    } else {
                        step
                    };
                    let arm = &arms[arm_idx];
                    match eval_now(arm, values, read_values) {
                        Some(true) => return,
                        Some(false) => continue,
                        None => {}
                    }
                    if !arm_compatible_with_intervals(arm, intervals, 4) {
                        fallback_arms.push(arm_idx);
                        continue;
                    }
                    undo_vals.clear();
                    let saved_reads = read_values.len();
                    match self.assign_arm_equalities(
                        arm,
                        values,
                        read_values,
                        join_outputs,
                        fallback,
                        read_upper,
                        has_structural_reads,
                        &mut undo_vals,
                        6,
                    ) {
                        Ok(arm_changed) if eval_now(arm, values, read_values) != Some(false) => {
                            if arm_changed {
                                changed = true;
                            }
                            return;
                        }
                        _ => {
                            for id in undo_vals.drain(..) {
                                if let Some(slot) = values.get_mut(id) {
                                    *slot = None;
                                }
                            }
                            read_values.truncate(saved_reads);
                        }
                    }
                }
                for arm_idx in fallback_arms {
                    let arm = &arms[arm_idx];
                    undo_vals.clear();
                    let saved_reads = read_values.len();
                    match self.assign_arm_equalities(
                        arm,
                        values,
                        read_values,
                        join_outputs,
                        fallback,
                        read_upper,
                        has_structural_reads,
                        &mut undo_vals,
                        6,
                    ) {
                        Ok(arm_changed) if eval_now(arm, values, read_values) != Some(false) => {
                            if arm_changed {
                                changed = true;
                            }
                            return;
                        }
                        _ => {
                            for id in undo_vals.drain(..) {
                                if let Some(slot) = values.get_mut(id) {
                                    *slot = None;
                                }
                            }
                            read_values.truncate(saved_reads);
                        }
                    }
                }
            });
        }
        changed
    }

    #[allow(clippy::too_many_arguments)]
    fn assign_arm_equalities(
        &self,
        prop: &Proposition,
        values: &mut ValueRows<Option<ScalarTerm>>,
        read_values: &mut Vec<(StructuralReadKey, ScalarTerm)>,
        join_outputs: &ValueRows<bool>,
        fallback: Option<&dyn Fn(ValueId) -> Option<ScalarTerm>>,
        read_upper: Option<bool>,
        has_structural_reads: bool,
        undo_vals: &mut Vec<ValueId>,
        depth: u8,
    ) -> Result<bool, ()> {
        if depth == 0 {
            return Ok(false);
        }
        let lookup = |id: ValueId, vals: &ValueRows<Option<ScalarTerm>>| {
            vals.get(id).and_then(Option::as_ref).cloned().or_else(|| {
                if join_outputs.get(id).copied().unwrap_or(false) {
                    None
                } else {
                    fallback.and_then(|f| f(id))
                }
            })
        };
        match prop {
            Proposition::Conjunction(parts) => {
                let mut changed = false;
                for part in parts {
                    if self.assign_arm_equalities(
                        part,
                        values,
                        read_values,
                        join_outputs,
                        fallback,
                        read_upper,
                        has_structural_reads,
                        undo_vals,
                        depth - 1,
                    )? {
                        changed = true;
                    }
                }
                Ok(changed)
            }
            Proposition::Disjunction(parts) => {
                let eval_part =
                    |p: &Proposition,
                     vals: &ValueRows<Option<ScalarTerm>>,
                     reads: &[(StructuralReadKey, ScalarTerm)]| {
                        let lv = |id: ValueId| lookup(id, vals);
                        eval_prop_fast(p, &lv, reads, None, has_structural_reads)
                    };
                if eval_part(prop, values, read_values) == Some(true) {
                    return Ok(false);
                }
                for part in parts {
                    if eval_part(part, values, read_values) == Some(false) {
                        continue;
                    }
                    let saved_undo = undo_vals.len();
                    let saved_reads = read_values.len();
                    match self.assign_arm_equalities(
                        part,
                        values,
                        read_values,
                        join_outputs,
                        fallback,
                        read_upper,
                        has_structural_reads,
                        undo_vals,
                        depth - 1,
                    ) {
                        Ok(part_changed) if eval_part(part, values, read_values) != Some(false) => {
                            return Ok(part_changed);
                        }
                        _ => {
                            for id in undo_vals.drain(saved_undo..) {
                                if let Some(slot) = values.get_mut(id) {
                                    *slot = None;
                                }
                            }
                            read_values.truncate(saved_reads);
                        }
                    }
                }
                Err(())
            }
            Proposition::Equal(left, right) => {
                // Resolved structural read binding (`Value(id) == StructuralRead { .. }`).
                for (val_side, read_side) in [(left, right), (right, left)] {
                    if let ScalarTerm::StructuralRead {
                        root,
                        path,
                        scalar_type,
                    } = read_side
                        && let Some(resolved_path) = resolve_read_path(path, &|v| lookup(v, values))
                    {
                        let existing_read =
                            find_read_value(read_values, *root, &resolved_path, *scalar_type);
                        if let ScalarTerm::Value { id, .. } = val_side {
                            let val_now = lookup(*id, values);
                            match (val_now, existing_read) {
                                (Some(lit), None) if lit.scalar_type() == *scalar_type => {
                                    read_values.push((
                                        StructuralReadKey {
                                            root: *root,
                                            path: resolved_path,
                                            scalar_type: *scalar_type,
                                        },
                                        lit,
                                    ));
                                    return Ok(true);
                                }
                                (Some(lit), Some(read_lit)) => {
                                    return if lit == read_lit { Ok(false) } else { Err(()) };
                                }
                                (None, Some(lit))
                                    if self.is_assignable_structural_read_target(*id) =>
                                {
                                    if let Some(slot) = values.get_mut(*id) {
                                        *slot = Some(lit);
                                        undo_vals.push(*id);
                                        return Ok(true);
                                    }
                                }
                                (None, None)
                                    if self.is_assignable_structural_read_target(*id)
                                        && let Some(upper) = read_upper
                                        && let Some(lit) =
                                            scalar_type_extremal(*scalar_type, upper) =>
                                {
                                    read_values.push((
                                        StructuralReadKey {
                                            root: *root,
                                            path: resolved_path,
                                            scalar_type: *scalar_type,
                                        },
                                        lit.clone(),
                                    ));
                                    if let Some(slot) = values.get_mut(*id) {
                                        *slot = Some(lit);
                                        undo_vals.push(*id);
                                    }
                                    return Ok(true);
                                }
                                _ => {}
                            }
                        } else if let Some(lit) = eval_scalar_fast(val_side, &|v| lookup(v, values))
                            && lit.scalar_type() == *scalar_type
                        {
                            if let Some(read_lit) = existing_read {
                                return if lit == read_lit { Ok(false) } else { Err(()) };
                            }
                            read_values.push((
                                StructuralReadKey {
                                    root: *root,
                                    path: resolved_path,
                                    scalar_type: *scalar_type,
                                },
                                lit,
                            ));
                            return Ok(true);
                        }
                    }
                }
                for (lhs, rhs) in [(left, right), (right, left)] {
                    let ScalarTerm::Value { id, .. } = lhs else {
                        continue;
                    };
                    if let Some(ScalarTerm::Boolean(truth)) = lookup(*id, values)
                        && let Some(assigned_read) = self.assign_structural_read_comparison(
                            rhs,
                            truth,
                            values,
                            read_values,
                            &lookup,
                        )
                    {
                        return assigned_read;
                    }
                    let calculated = match rhs {
                        ScalarTerm::Boolean(_) | ScalarTerm::Integer { .. } => Some(rhs.clone()),
                        ScalarTerm::Value { id: rhs_id, .. } => lookup(*rhs_id, values),
                        _ => eval_scalar_fast(rhs, &|v| lookup(v, values)),
                    };
                    if let Some(calculated) = calculated {
                        if let Some(existing) = lookup(*id, values) {
                            return if existing == calculated {
                                Ok(false)
                            } else {
                                Err(())
                            };
                        }
                        if self.has_computed_definition(*id) {
                            continue;
                        }
                        if let Some(slot) = values.get_mut(*id) {
                            *slot = Some(calculated);
                            undo_vals.push(*id);
                            return Ok(true);
                        }
                    }
                }
                Ok(false)
            }
            _ => Ok(false),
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

    fn assign_structural_read_comparison<F>(
        &self,
        mut rhs: &ScalarTerm,
        mut truth: bool,
        values: &ValueRows<Option<ScalarTerm>>,
        read_values: &mut Vec<(StructuralReadKey, ScalarTerm)>,
        lookup: &F,
    ) -> Option<Result<bool, ()>>
    where
        F: Fn(ValueId, &ValueRows<Option<ScalarTerm>>) -> Option<ScalarTerm>,
    {
        for _ in 0..4 {
            if let ScalarTerm::BooleanNot { operand } = rhs {
                rhs = operand;
                truth = !truth;
            } else {
                break;
            }
        }
        enum ReadRelation {
            Equal,
            NotEqual,
            LessThan,
            LessOrEqual,
            GreaterThan,
            GreaterOrEqual,
        }
        let (integer, left, right, relation) = match rhs {
            ScalarTerm::IntegerEqual {
                scalar_type,
                left,
                right,
            } => (
                *scalar_type,
                left.as_ref(),
                right.as_ref(),
                if truth {
                    ReadRelation::Equal
                } else {
                    ReadRelation::NotEqual
                },
            ),
            ScalarTerm::IntegerLessThan {
                scalar_type,
                left,
                right,
            } => (
                *scalar_type,
                left.as_ref(),
                right.as_ref(),
                if truth {
                    ReadRelation::LessThan
                } else {
                    ReadRelation::GreaterOrEqual
                },
            ),
            ScalarTerm::IntegerLessOrEqual {
                scalar_type,
                left,
                right,
            } => (
                *scalar_type,
                left.as_ref(),
                right.as_ref(),
                if truth {
                    ReadRelation::LessOrEqual
                } else {
                    ReadRelation::GreaterThan
                },
            ),
            _ => return None,
        };
        let (read_side, other_side, relation) = match (left, right) {
            (ScalarTerm::StructuralRead { .. }, other) => (left, other, relation),
            (other, ScalarTerm::StructuralRead { .. }) => {
                let flipped = match relation {
                    ReadRelation::Equal => ReadRelation::Equal,
                    ReadRelation::NotEqual => ReadRelation::NotEqual,
                    ReadRelation::LessThan => ReadRelation::GreaterThan,
                    ReadRelation::LessOrEqual => ReadRelation::GreaterOrEqual,
                    ReadRelation::GreaterThan => ReadRelation::LessThan,
                    ReadRelation::GreaterOrEqual => ReadRelation::LessOrEqual,
                };
                (right, other, flipped)
            }
            _ => return None,
        };
        let ScalarTerm::StructuralRead {
            root,
            path,
            scalar_type,
        } = read_side
        else {
            return None;
        };
        if *scalar_type != ScalarType::Integer(integer) {
            return None;
        }
        let resolved_path = resolve_read_path(path, &|v| lookup(v, values))?;
        if find_read_value(read_values, *root, &resolved_path, *scalar_type).is_some() {
            return None;
        }
        let lit = eval_scalar_fast(other_side, &|v| lookup(v, values))?;
        let (lit_ty, lit_val) = lit.integer_value()?;
        if lit_ty != integer {
            return None;
        }
        let chosen_val = match relation {
            ReadRelation::Equal | ReadRelation::LessOrEqual | ReadRelation::GreaterOrEqual => {
                lit_val
            }
            ReadRelation::NotEqual => step(lit_val, true)
                .filter(|v| integer.admits(*v))
                .or_else(|| step(lit_val, false).filter(|v| integer.admits(*v)))?,
            ReadRelation::LessThan => step(lit_val, false).filter(|v| integer.admits(*v))?,
            ReadRelation::GreaterThan => step(lit_val, true).filter(|v| integer.admits(*v))?,
        };
        let chosen = ScalarTerm::integer(integer, chosen_val).ok()?;
        read_values.push((
            StructuralReadKey {
                root: *root,
                path: resolved_path,
                scalar_type: *scalar_type,
            },
            chosen,
        ));
        Some(Ok(true))
    }

    fn propagate_unit_disjunction_hints(&self, hints: &mut GuidedHints) {
        let mut resolved: Vec<usize> = Vec::new();
        for _ in 0..4 {
            let mut changed = false;
            let mut disj_id = 0usize;
            for assumption in self.assumptions.iter().chain(self.axioms) {
                for_each_conjunctive_disjunction(assumption, 6, &mut |_, arms| {
                    let current_id = disj_id;
                    disj_id += 1;
                    if arms.len() < 2
                        || arms.len() > 12
                        || resolved.contains(&current_id)
                        || distinct_positive_boolean_choice(arms).is_some()
                    {
                        return;
                    }
                    let mut live_indices: [usize; 5] = [0; 5];
                    let mut live_count = 0usize;
                    for (arm_idx, arm) in arms.iter().enumerate() {
                        if eval_prop_fast(
                            arm,
                            &|id| hints.forced.get(id)?.clone(),
                            &[],
                            None,
                            false,
                        ) == Some(false)
                            || !arm_compatible_with_intervals(arm, &hints.intervals, 4)
                        {
                            continue;
                        }
                        if live_count < live_indices.len() {
                            live_indices[live_count] = arm_idx;
                        }
                        live_count += 1;
                        if live_count > 4 {
                            return;
                        }
                    }
                    if live_count == 0 || (live_count > 1 && hints.var_orders.is_empty()) {
                        return;
                    }
                    let mut surviving: Option<GuidedHints> = None;
                    for &arm_idx in &live_indices[..live_count] {
                        let mut candidate = hints.clone();
                        if !self.collect_proposition_hints(
                            &arms[arm_idx],
                            &mut candidate,
                            false,
                            12,
                        ) {
                            continue;
                        }
                        if surviving.is_some() {
                            return;
                        }
                        surviving = Some(candidate);
                    }
                    if let Some(unit_hints) = surviving {
                        *hints = unit_hints;
                        resolved.push(current_id);
                        changed = true;
                    }
                });
            }
            if !changed {
                break;
            }
        }
    }

    fn find_disjunction_for_values(
        &self,
        targets: &[ValueId],
        excluded: &[usize],
    ) -> Option<usize> {
        if targets.is_empty() {
            return None;
        }
        let mut fallback = None;
        for (idx, p) in self.assumptions.iter().enumerate() {
            if excluded.contains(&idx) {
                continue;
            }
            let Some(arms) = first_conjunctive_disjunction(p, 6) else {
                continue;
            };
            if arms
                .iter()
                .any(|arm| prop_defines_any_value(arm, targets, 4))
            {
                return Some(idx);
            }
            if fallback.is_none() && p.any_value_id(|id| targets.contains(&id)) {
                fallback = Some(idx);
            }
        }
        fallback
    }

    fn find_disjunction_for_failure(
        &self,
        fail: GuidedFail,
        goal: &Proposition,
        equal_pairs: &[(ValueId, ValueId)],
        excluded: &[usize],
    ) -> Option<usize> {
        let mut vals = Vec::new();
        let collect = |p: &Proposition, out: &mut Vec<ValueId>| {
            p.visit_value_ids(|id| {
                let unwrapped = self.unwrap_value_alias(id);
                if !out.contains(&unwrapped) {
                    out.push(unwrapped);
                }
                if unwrapped != id && !out.contains(&id) {
                    out.push(id);
                }
            });
        };
        match fail {
            GuidedFail::Goal => collect(goal, &mut vals),
            GuidedFail::Axiom(idx) => {
                if let Some(axiom) = self.axioms.get(idx) {
                    collect(axiom, &mut vals);
                }
            }
            GuidedFail::Assumption(idx) => {
                if let Some(p) = self.assumptions.original.get(idx).or_else(|| {
                    idx.checked_sub(self.assumptions.original.len())
                        .and_then(|offset| self.assumptions.local.get(offset).copied())
                }) {
                    if !excluded.contains(&idx) && first_conjunctive_disjunction(p, 6).is_some() {
                        return Some(idx);
                    }
                    collect(p, &mut vals);
                }
            }
        }
        if !equal_pairs.is_empty() && !vals.is_empty() {
            let mut cursor = 0usize;
            while cursor < vals.len() && vals.len() < 32 {
                let id = vals[cursor];
                cursor += 1;
                for &(a, b) in equal_pairs {
                    if a == id && !vals.contains(&b) {
                        vals.push(b);
                    } else if b == id && !vals.contains(&a) {
                        vals.push(a);
                    }
                }
            }
        }
        self.find_disjunction_for_values(&vals, excluded)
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
                let _ = self.collect_proposition_hints(assumption, &mut base_hints, false, 16);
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
         -> Result<bool, GuidedFail> {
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
        let mut first_fail: Option<GuidedFail> = None;
        for upper in [false, true] {
            if let Err(fail) = try_with_hints(&base_hints, upper, models)
                && first_fail.is_none()
            {
                first_fail = Some(fail);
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
        let relevant_disj = self.find_disjunction_for_values(&[id], &[]);
        for (upper, target_prop) in targets {
            let mut target_hints = base_hints.clone();
            if !self.collect_proposition_hints(&target_prop, &mut target_hints, false, 16) {
                continue;
            }
            let fail = match try_with_hints(&target_hints, upper, models) {
                Ok(true) => continue,
                Ok(false) => None,
                Err(fail) => Some(fail),
            };
            let seed_idx = relevant_disj
                .or_else(|| {
                    fail.and_then(|f| {
                        self.find_disjunction_for_failure(
                            f,
                            &Proposition::Falsehood,
                            &target_hints.equal_pairs,
                            &[],
                        )
                    })
                })
                .or_else(|| {
                    first_fail.and_then(|f| {
                        self.find_disjunction_for_failure(
                            f,
                            &Proposition::Falsehood,
                            &base_hints.equal_pairs,
                            &[],
                        )
                    })
                });
            let Some(seed_idx) = seed_idx else {
                continue;
            };
            let Some(seed_arms) =
                assumption_at(seed_idx).and_then(|p| first_conjunctive_disjunction(p, 6))
            else {
                continue;
            };
            let mut tried = 0usize;
            for arm in seed_arms {
                if tried >= 2 {
                    break;
                }
                if eval_prop_fast(
                    arm,
                    &|v| target_hints.forced.get(v)?.clone(),
                    &[],
                    None,
                    false,
                ) == Some(false)
                {
                    continue;
                }
                let mut hints = target_hints.clone();
                if !self.collect_proposition_hints(arm, &mut hints, true, 16) {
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
        let mut disjunction_count = 0usize;
        for assumption in self.assumptions.iter().chain(self.axioms) {
            for_each_conjunctive_disjunction(assumption, 6, &mut |_, _| {
                disjunction_count += 1;
            });
        }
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
            for_each_conjunctive_disjunction(assumption, 6, &mut |_, arms| {
                for arm in arms {
                    mark_arm_join_outputs(arm, &mut base_hints.join_outputs, 4);
                }
            });
            if !matches!(assumption, Proposition::Disjunction(_)) {
                let _ = self.collect_proposition_hints(assumption, &mut base_hints, false, 16);
            }
        }
        // Soft-bound byte reads guarded by uninterpreted byte-sequence predicates
        // (`NoNul` -> `1u8 <= b`, `AsciiOnly` -> `b <= 127u8`) after hard hints so
        // explicit `b == 0u8` / `b >= 128u8` branch guards still take precedence.
        for axiom in self.axioms {
            if let Proposition::Implication {
                premise,
                conclusion,
            } = axiom
                && matches!(
                    premise.as_ref(),
                    Proposition::Equal(
                        ScalarTerm::ByteSequencePredicate { .. },
                        ScalarTerm::Boolean(true),
                    ) | Proposition::Equal(
                        ScalarTerm::Boolean(true),
                        ScalarTerm::ByteSequencePredicate { .. },
                    )
                )
                && let Proposition::LessOrEqual(left, right) = conclusion.as_ref()
                && let Some(integer) = left.scalar_type().as_integer()
            {
                let _ = self.collect_integer_order_hint(
                    integer,
                    left,
                    right,
                    false,
                    &mut base_hints,
                    4,
                );
            }
        }
        if !is_falsehood && !self.collect_negated_goal_hints(goal, &mut base_hints) {
            return false;
        }
        if is_falsehood || is_speculative_scalar {
            self.propagate_unit_disjunction_hints(&mut base_hints);
        }
        // For non-`Falsehood`, non-speculative goals, most obligations reaching
        // `split` are genuinely provable, so spend at most 2 fast guided trials.
        // Speculative scalar bounds (`literal_bounds` / weakenable scalar joins)
        // and `Falsehood` reachability probes run the arm-repair loop to prune
        // false splits.
        let mut budget = if is_falsehood {
            20usize
        } else if is_speculative_scalar {
            10usize
        } else {
            2usize
        };
        let mut first_fail: Option<GuidedFail> = None;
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
                        first_fail = Some(fail);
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
                let unwrapped = self.unwrap_value_alias(id);
                if !goal_vals.contains(&unwrapped) {
                    goal_vals.push(unwrapped);
                }
                if unwrapped != id && !goal_vals.contains(&id) {
                    goal_vals.push(id);
                }
            });
            self.find_disjunction_for_values(&goal_vals, &[])
        });
        let seed_disj = first_fail
            .and_then(|f| self.find_disjunction_for_failure(f, goal, &base_hints.equal_pairs, &[]))
            .or_else(|| goal_disj.flatten())
            .or_else(|| {
                self.assumptions
                    .iter()
                    .position(|p| first_conjunctive_disjunction(p, 6).is_some())
            });
        let Some(seed_idx) = seed_disj else {
            return false;
        };
        let Some(seed_arms) =
            assumption_at(seed_idx).and_then(|p| first_conjunctive_disjunction(p, 6))
        else {
            return false;
        };
        let max_arms = if is_speculative_scalar || is_falsehood {
            4usize
        } else {
            3usize
        };
        let max_repairs = if is_falsehood { 12usize } else { 8usize };
        let mut tried_arms = 0usize;
        for arm in seed_arms {
            if budget == 0 || tried_arms >= max_arms {
                return false;
            }
            if eval_prop_fast(
                arm,
                &|id| base_hints.forced.get(id)?.clone(),
                &[],
                None,
                false,
            ) == Some(false)
            {
                continue;
            }
            let mut hints = base_hints.clone();
            if !self.collect_proposition_hints(arm, &mut hints, true, 16) {
                continue;
            }
            tried_arms += 1;
            let mut tried_repair_arms: Vec<(usize, usize)> = Vec::new();
            let mut committed_disjs: Vec<usize> = vec![seed_idx];
            for _repair in 0..max_repairs {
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
                    Err(fail) => {
                        let next_idx = match fail {
                            GuidedFail::Assumption(idx)
                                if assumption_at(idx).is_some_and(|p| {
                                    first_conjunctive_disjunction(p, 6).is_some()
                                }) =>
                            {
                                Some(idx)
                            }
                            other => self.find_disjunction_for_failure(
                                other,
                                goal,
                                &hints.equal_pairs,
                                &committed_disjs,
                            ),
                        };
                        let Some(next_idx) = next_idx else {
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
                        let Some(next_arms) = assumption_at(next_idx)
                            .and_then(|p| first_conjunctive_disjunction(p, 6))
                        else {
                            break;
                        };
                        let mut merged = false;
                        for (arm_idx, next_arm) in next_arms.iter().enumerate() {
                            if tried_repair_arms.contains(&(next_idx, arm_idx)) {
                                continue;
                            }
                            if eval_prop_fast(
                                next_arm,
                                &|id| hints.forced.get(id)?.clone(),
                                &[],
                                None,
                                false,
                            ) == Some(false)
                            {
                                continue;
                            }
                            let mut candidate = hints.clone();
                            if self.collect_proposition_hints(next_arm, &mut candidate, true, 16) {
                                tried_repair_arms.push((next_idx, arm_idx));
                                if !committed_disjs.contains(&next_idx) {
                                    committed_disjs.push(next_idx);
                                }
                                hints = candidate;
                                merged = true;
                                break;
                            }
                        }
                        if !merged {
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
        }
        false
    }
}

#[derive(Clone, Copy)]
enum GuidedFail {
    Goal,
    Assumption(usize),
    Axiom(usize),
}

fn prop_defines_any_value(prop: &Proposition, targets: &[ValueId], depth: u8) -> bool {
    if depth == 0 {
        return false;
    }
    match prop {
        Proposition::Equal(ScalarTerm::Value { id, .. }, _)
        | Proposition::Equal(_, ScalarTerm::Value { id, .. }) => targets.contains(id),
        Proposition::Conjunction(parts) => parts
            .iter()
            .any(|part| prop_defines_any_value(part, targets, depth - 1)),
        _ => false,
    }
}

#[derive(Clone, PartialEq, Eq)]
enum ResolvedReadSegment {
    Static(semantic_vocabulary::CanonicalStructuralPathSegment),
    Referent,
    Index(IntegerType, semantic_vocabulary::IntegerValue),
}

#[derive(Clone, PartialEq, Eq)]
struct StructuralReadKey {
    root: semantic_vocabulary::PlaceId,
    path: Vec<ResolvedReadSegment>,
    scalar_type: ScalarType,
}

fn resolve_read_path<F>(
    path: &[semantic_vocabulary::ScalarReadProjection],
    values: &F,
) -> Option<Vec<ResolvedReadSegment>>
where
    F: Fn(ValueId) -> Option<ScalarTerm>,
{
    let mut resolved = Vec::with_capacity(path.len());
    for segment in path {
        match segment {
            semantic_vocabulary::ScalarReadProjection::Static(selector) => {
                resolved.push(ResolvedReadSegment::Static(*selector));
            }
            semantic_vocabulary::ScalarReadProjection::Referent => {
                resolved.push(ResolvedReadSegment::Referent);
            }
            semantic_vocabulary::ScalarReadProjection::Index(index_term) => {
                let (ty, val) = index_term
                    .integer_value()
                    .or_else(|| known_scalar_literal_with(index_term, values)?.integer_value())?;
                resolved.push(ResolvedReadSegment::Index(ty, val));
            }
            semantic_vocabulary::ScalarReadProjection::Extent
            | semantic_vocabulary::ScalarReadProjection::Alignment => return None,
        }
    }
    Some(resolved)
}

fn resolve_closed_read_path(
    path: &[semantic_vocabulary::ScalarReadProjection],
) -> Option<Vec<ResolvedReadSegment>> {
    let mut resolved = Vec::with_capacity(path.len());
    for segment in path {
        match segment {
            semantic_vocabulary::ScalarReadProjection::Static(selector) => {
                resolved.push(ResolvedReadSegment::Static(*selector));
            }
            semantic_vocabulary::ScalarReadProjection::Referent => {
                resolved.push(ResolvedReadSegment::Referent);
            }
            semantic_vocabulary::ScalarReadProjection::Index(index_term) => {
                let (ty, val) = index_term.integer_value()?;
                resolved.push(ResolvedReadSegment::Index(ty, val));
            }
            semantic_vocabulary::ScalarReadProjection::Extent
            | semantic_vocabulary::ScalarReadProjection::Alignment => return None,
        }
    }
    Some(resolved)
}

fn for_each_conjunctive_disjunction<'a>(
    prop: &'a Proposition,
    depth: u8,
    visit: &mut impl FnMut(&'a Proposition, &'a [Proposition]),
) {
    if depth == 0 {
        return;
    }
    match prop {
        Proposition::Disjunction(arms) => visit(prop, arms),
        Proposition::Conjunction(parts) => {
            for part in parts {
                for_each_conjunctive_disjunction(part, depth - 1, visit);
            }
        }
        _ => {}
    }
}

fn first_conjunctive_disjunction(prop: &Proposition, depth: u8) -> Option<&[Proposition]> {
    if depth == 0 {
        return None;
    }
    match prop {
        Proposition::Disjunction(arms) => Some(arms),
        Proposition::Conjunction(parts) => parts
            .iter()
            .find_map(|part| first_conjunctive_disjunction(part, depth - 1)),
        _ => None,
    }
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
    path: &[ResolvedReadSegment],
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
        let resolved_path =
            resolve_closed_read_path(path).ok_or("unresolved structural read path")?;
        if let Some(lit) = find_read_value(self.reads, root, &resolved_path, ty) {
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

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum AtomicScalar {
    Bool(bool),
    Int(IntegerType, semantic_vocabulary::IntegerValue),
}

#[inline]
fn atomic_from_term(term: &ScalarTerm) -> Option<AtomicScalar> {
    match term {
        ScalarTerm::Boolean(b) => Some(AtomicScalar::Bool(*b)),
        ScalarTerm::Integer { scalar_type, value } if scalar_type.bits().is_some() => {
            Some(AtomicScalar::Int(*scalar_type, *value))
        }
        _ => None,
    }
}

pub(super) trait ScalarLookup {
    fn get_owned(&self, id: ValueId) -> Option<ScalarTerm>;

    #[inline]
    fn get_atomic(&self, id: ValueId, expected: ScalarType) -> Option<AtomicScalar> {
        let lit = self.get_owned(id)?;
        if lit.scalar_type() != expected {
            return None;
        }
        atomic_from_term(&lit)
    }

    #[inline]
    fn is_assigned(&self, id: ValueId) -> bool {
        self.get_owned(id).is_some()
    }
}

impl<F> ScalarLookup for F
where
    F: Fn(ValueId) -> Option<ScalarTerm>,
{
    #[inline]
    fn get_owned(&self, id: ValueId) -> Option<ScalarTerm> {
        self(id)
    }
}

/// Zero-clone scalar lookup backed by `ValueRows<Option<ScalarTerm>>` with an
/// optional fallback for unassigned values inside the namespace.
pub(super) struct RowsFallbackLookup<'a, F> {
    pub(super) rows: &'a ValueRows<Option<ScalarTerm>>,
    pub(super) fallback: F,
}

impl<F> ScalarLookup for RowsFallbackLookup<'_, F>
where
    F: Fn(ValueId) -> Option<ScalarTerm>,
{
    #[inline]
    fn get_owned(&self, id: ValueId) -> Option<ScalarTerm> {
        match self.rows.get(id)? {
            Some(term) => Some(term.clone()),
            None => (self.fallback)(id),
        }
    }

    #[inline]
    fn get_atomic(&self, id: ValueId, expected: ScalarType) -> Option<AtomicScalar> {
        match self.rows.get(id)? {
            Some(term) => (term.scalar_type() == expected)
                .then(|| atomic_from_term(term))
                .flatten(),
            None => {
                let term = (self.fallback)(id)?;
                (term.scalar_type() == expected)
                    .then(|| atomic_from_term(&term))
                    .flatten()
            }
        }
    }

    #[inline]
    fn is_assigned(&self, id: ValueId) -> bool {
        match self.rows.get(id) {
            Some(Some(_)) => true,
            Some(None) => (self.fallback)(id).is_some(),
            None => false,
        }
    }
}

/// Zero-clone lookup matching `rows.get(id).and_then(Option::as_ref).cloned().or_else(fallback)`.
struct RowsAnyFallbackLookup<'a, F> {
    rows: &'a ValueRows<Option<ScalarTerm>>,
    fallback: F,
}

impl<F> ScalarLookup for RowsAnyFallbackLookup<'_, F>
where
    F: Fn(ValueId) -> Option<ScalarTerm>,
{
    #[inline]
    fn get_owned(&self, id: ValueId) -> Option<ScalarTerm> {
        if let Some(Some(term)) = self.rows.get(id) {
            return Some(term.clone());
        }
        (self.fallback)(id)
    }

    #[inline]
    fn get_atomic(&self, id: ValueId, expected: ScalarType) -> Option<AtomicScalar> {
        if let Some(Some(term)) = self.rows.get(id) {
            return (term.scalar_type() == expected)
                .then(|| atomic_from_term(term))
                .flatten();
        }
        let term = (self.fallback)(id)?;
        (term.scalar_type() == expected)
            .then(|| atomic_from_term(&term))
            .flatten()
    }

    #[inline]
    fn is_assigned(&self, id: ValueId) -> bool {
        self.rows.get(id).and_then(Option::as_ref).is_some() || (self.fallback)(id).is_some()
    }
}

#[inline]
fn eval_atomic_scalar<V: ScalarLookup>(term: &ScalarTerm, values: &V) -> Option<AtomicScalar> {
    match term {
        ScalarTerm::Boolean(b) => Some(AtomicScalar::Bool(*b)),
        ScalarTerm::Integer { scalar_type, value } if scalar_type.bits().is_some() => {
            Some(AtomicScalar::Int(*scalar_type, *value))
        }
        ScalarTerm::Value { id, scalar_type } => values.get_atomic(*id, *scalar_type),
        _ => None,
    }
}

fn eval_atomic_fast<V: ScalarLookup>(
    term: &ScalarTerm,
    values: &V,
    depth: u8,
) -> Option<AtomicScalar> {
    if let Some(atom) = eval_atomic_scalar(term, values) {
        return Some(atom);
    }
    if depth == 0 {
        return None;
    }
    match term {
        ScalarTerm::BooleanNot { operand } => {
            let AtomicScalar::Bool(b) = eval_atomic_fast(operand, values, depth - 1)? else {
                return None;
            };
            Some(AtomicScalar::Bool(!b))
        }
        ScalarTerm::BooleanEqual { left, right } => {
            let (AtomicScalar::Bool(a), AtomicScalar::Bool(b)) = (
                eval_atomic_fast(left, values, depth - 1)?,
                eval_atomic_fast(right, values, depth - 1)?,
            ) else {
                return None;
            };
            Some(AtomicScalar::Bool(a == b))
        }
        ScalarTerm::IntegerEqual {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::IntegerLessThan {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::IntegerLessOrEqual {
            scalar_type,
            left,
            right,
        } => {
            scalar_type.bits()?;
            let (AtomicScalar::Int(tl, vl), AtomicScalar::Int(tr, vr)) = (
                eval_atomic_fast(left, values, depth - 1)?,
                eval_atomic_fast(right, values, depth - 1)?,
            ) else {
                return None;
            };
            if tl != *scalar_type || tr != *scalar_type {
                return None;
            }
            let ord = scalar_type.compare(vl, vr)?;
            let result = match term {
                ScalarTerm::IntegerEqual { .. } => ord == Ordering::Equal,
                ScalarTerm::IntegerLessThan { .. } => ord == Ordering::Less,
                ScalarTerm::IntegerLessOrEqual { .. } => ord != Ordering::Greater,
                _ => unreachable!(),
            };
            Some(AtomicScalar::Bool(result))
        }
        ScalarTerm::ExactIntegerAdd {
            scalar_type,
            left,
            right,
        } => {
            scalar_type.bits()?;
            let (AtomicScalar::Int(tl, vl), AtomicScalar::Int(tr, vr)) = (
                eval_atomic_fast(left, values, depth - 1)?,
                eval_atomic_fast(right, values, depth - 1)?,
            ) else {
                return None;
            };
            if tl != *scalar_type || tr != *scalar_type {
                return None;
            }
            let sum = match (vl, vr) {
                (IntegerValue::Unsigned(a), IntegerValue::Unsigned(b)) => {
                    IntegerValue::Unsigned(a.checked_add(b)?)
                }
                (IntegerValue::Signed(a), IntegerValue::Signed(b)) => {
                    IntegerValue::Signed(a.checked_add(b)?)
                }
                _ => return None,
            };
            scalar_type
                .admits(sum)
                .then_some(AtomicScalar::Int(*scalar_type, sum))
        }
        ScalarTerm::ExactIntegerSubtract {
            scalar_type,
            left,
            right,
        } => {
            scalar_type.bits()?;
            let (AtomicScalar::Int(tl, vl), AtomicScalar::Int(tr, vr)) = (
                eval_atomic_fast(left, values, depth - 1)?,
                eval_atomic_fast(right, values, depth - 1)?,
            ) else {
                return None;
            };
            if tl != *scalar_type || tr != *scalar_type {
                return None;
            }
            let diff = match (vl, vr) {
                (IntegerValue::Unsigned(a), IntegerValue::Unsigned(b)) => {
                    IntegerValue::Unsigned(a.checked_sub(b)?)
                }
                (IntegerValue::Signed(a), IntegerValue::Signed(b)) => {
                    IntegerValue::Signed(a.checked_sub(b)?)
                }
                _ => return None,
            };
            scalar_type
                .admits(diff)
                .then_some(AtomicScalar::Int(*scalar_type, diff))
        }
        ScalarTerm::IntegerBitwiseAnd {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::IntegerBitwiseOr {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::IntegerBitwiseXor {
            scalar_type,
            left,
            right,
        } => {
            scalar_type.bits()?;
            let (AtomicScalar::Int(tl, vl), AtomicScalar::Int(tr, vr)) = (
                eval_atomic_fast(left, values, depth - 1)?,
                eval_atomic_fast(right, values, depth - 1)?,
            ) else {
                return None;
            };
            if tl != *scalar_type || tr != *scalar_type {
                return None;
            }
            let res = match (term, vl, vr) {
                (
                    ScalarTerm::IntegerBitwiseAnd { .. },
                    IntegerValue::Unsigned(a),
                    IntegerValue::Unsigned(b),
                ) => IntegerValue::Unsigned(a & b),
                (
                    ScalarTerm::IntegerBitwiseAnd { .. },
                    IntegerValue::Signed(a),
                    IntegerValue::Signed(b),
                ) => IntegerValue::Signed(a & b),
                (
                    ScalarTerm::IntegerBitwiseOr { .. },
                    IntegerValue::Unsigned(a),
                    IntegerValue::Unsigned(b),
                ) => IntegerValue::Unsigned(a | b),
                (
                    ScalarTerm::IntegerBitwiseOr { .. },
                    IntegerValue::Signed(a),
                    IntegerValue::Signed(b),
                ) => IntegerValue::Signed(a | b),
                (
                    ScalarTerm::IntegerBitwiseXor { .. },
                    IntegerValue::Unsigned(a),
                    IntegerValue::Unsigned(b),
                ) => IntegerValue::Unsigned(a ^ b),
                (
                    ScalarTerm::IntegerBitwiseXor { .. },
                    IntegerValue::Signed(a),
                    IntegerValue::Signed(b),
                ) => IntegerValue::Signed(a ^ b),
                _ => return None,
            };
            scalar_type
                .admits(res)
                .then_some(AtomicScalar::Int(*scalar_type, res))
        }
        _ => None,
    }
}

pub(super) fn eval_scalar_fast<V: ScalarLookup>(
    term: &ScalarTerm,
    values: &V,
) -> Option<ScalarTerm> {
    if let Some(atom) = eval_atomic_fast(term, values, 8) {
        return match atom {
            AtomicScalar::Bool(b) => Some(ScalarTerm::Boolean(b)),
            AtomicScalar::Int(ty, v) => ScalarTerm::integer(ty, v).ok(),
        };
    }
    // Avoid cloning and validating `term` in `known_scalar_literal_with` when
    // any referenced value is not assigned yet.
    let mut all_assigned = true;
    term.visit_value_ids(|id| {
        if !values.is_assigned(id) {
            all_assigned = false;
            return false;
        }
        true
    });
    if !all_assigned {
        return None;
    }
    known_scalar_literal_with(term, |id| values.get_owned(id))
}

pub(super) fn eval_scalar_prop_fast<V: ScalarLookup>(
    prop: &Proposition,
    values: &V,
) -> Option<bool> {
    eval_prop_fast(prop, values, &[], None, false)
}

fn eval_prop_fast<V: ScalarLookup>(
    prop: &Proposition,
    values: &V,
    reads: &[(StructuralReadKey, ScalarTerm)],
    default_read_upper: Option<bool>,
    has_structural_reads: bool,
) -> Option<bool> {
    match prop {
        Proposition::Truth => Some(true),
        Proposition::Falsehood => Some(false),
        Proposition::Conjunction(parts) => {
            let mut all_true = true;
            for part in parts {
                match eval_prop_fast(
                    part,
                    values,
                    reads,
                    default_read_upper,
                    has_structural_reads,
                ) {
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
                match eval_prop_fast(
                    part,
                    values,
                    reads,
                    default_read_upper,
                    has_structural_reads,
                ) {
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
            let p = eval_prop_fast(
                premise,
                values,
                reads,
                default_read_upper,
                has_structural_reads,
            );
            if p == Some(false) {
                return Some(true);
            }
            let c = eval_prop_fast(
                conclusion,
                values,
                reads,
                default_read_upper,
                has_structural_reads,
            );
            if c == Some(true) {
                return Some(true);
            }
            if p == Some(true) && c == Some(false) {
                return Some(false);
            }
            None
        }
        Proposition::Equal(left, right) => {
            if let Some(l) = eval_atomic_fast(left, values, 8)
                && let Some(r) = eval_atomic_fast(right, values, 8)
            {
                return match (l, r) {
                    (AtomicScalar::Bool(a), AtomicScalar::Bool(b)) => Some(a == b),
                    (AtomicScalar::Int(ta, va), AtomicScalar::Int(tb, vb)) if ta == tb => {
                        Some(ta.compare(va, vb)? == Ordering::Equal)
                    }
                    _ => None,
                };
            }
            if has_structural_reads {
                // Fast zero-allocation path for direct `Value == StructuralRead`
                // and `StructuralRead == Value` array-load leaves.
                let lookup_owned = |id: ValueId| values.get_owned(id);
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
                        let resolved_path = resolve_read_path(path, &lookup_owned)?;
                        let val = values.get_owned(*id)?;
                        let read_val = find_read_value(reads, *root, &resolved_path, *scalar_type)
                            .or_else(|| {
                                default_read_upper
                                    .and_then(|upper| scalar_type_extremal(*scalar_type, upper))
                            })?;
                        return Some(val == read_val);
                    }
                }
                if term_has_structural_read(left) || term_has_structural_read(right) {
                    let mut bindings = ReadAwareBindings {
                        values: &lookup_owned,
                        reads,
                        default_read_upper,
                    };
                    let closed = terminal_semantics::substitution::clauses::substitute_clause(
                        prop,
                        &mut bindings,
                    )
                    .ok()?;
                    return known_predicate_with_literals(&closed, |_| None);
                }
            }
            known_predicate_with_literals(prop, |id| values.get_owned(id))
        }
        Proposition::LessThan(left, right) | Proposition::LessOrEqual(left, right) => {
            if let Some(AtomicScalar::Int(ta, va)) = eval_atomic_fast(left, values, 8)
                && let Some(AtomicScalar::Int(tb, vb)) = eval_atomic_fast(right, values, 8)
                && ta == tb
            {
                let ord = ta.compare(va, vb)?;
                return Some(if matches!(prop, Proposition::LessThan(..)) {
                    ord == Ordering::Less
                } else {
                    ord != Ordering::Greater
                });
            }
            if has_structural_reads
                && (term_has_structural_read(left) || term_has_structural_read(right))
            {
                let lookup_owned = |id: ValueId| values.get_owned(id);
                let mut bindings = ReadAwareBindings {
                    values: &lookup_owned,
                    reads,
                    default_read_upper,
                };
                let closed = terminal_semantics::substitution::clauses::substitute_clause(
                    prop,
                    &mut bindings,
                )
                .ok()?;
                return known_predicate_with_literals(&closed, |_| None);
            }
            known_predicate_with_literals(prop, |id| values.get_owned(id))
        }
        _ => {
            let lookup_owned = |id: ValueId| values.get_owned(id);
            if !has_structural_reads || !proposition_has_structural_read(prop) {
                return known_predicate_with_literals(prop, lookup_owned);
            }
            let mut bindings = ReadAwareBindings {
                values: &lookup_owned,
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

    fn matches_scalar(&self, term: &ScalarTerm) -> bool {
        let Some(raw) = literal_raw_u128(term, self.integer) else {
            return false;
        };
        if (raw & self.mask) != self.value {
            return false;
        }
        if self.not_equal.contains(&raw) {
            return false;
        }
        self.nonzero_masks.iter().all(|&nz| (raw & nz) != 0)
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
    fn lo_raw(&self) -> u128 {
        match *self {
            Self::Unsigned(_, lo, _) => lo,
            Self::Signed(integer, lo, _) => {
                let width = u32::from(integer.bits().unwrap_or(128));
                (lo as u128) & width_mask_u128(width)
            }
        }
    }

    fn hi_raw(&self) -> u128 {
        match *self {
            Self::Unsigned(_, _, hi) => hi,
            Self::Signed(integer, _, hi) => {
                let width = u32::from(integer.bits().unwrap_or(128));
                (hi as u128) & width_mask_u128(width)
            }
        }
    }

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
        self.tighten_upper_gap(raw, u128::from(strict))
    }

    fn tighten_upper_gap(&mut self, raw: u128, gap: u128) -> bool {
        match self {
            Self::Unsigned(_, lo, hi) => {
                let Some(bound) = raw.checked_sub(gap) else {
                    return false;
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
                let Ok(step) = i128::try_from(gap) else {
                    return false;
                };
                let Some(bound) = signed.checked_sub(step) else {
                    return false;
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
        self.tighten_lower_gap(raw, u128::from(strict))
    }

    fn tighten_lower_gap(&mut self, raw: u128, gap: u128) -> bool {
        match self {
            Self::Unsigned(integer, lo, hi) => {
                let Some(width) = integer.bits().map(u32::from) else {
                    return false;
                };
                let max = width_mask_u128(width);
                let Some(bound) = raw.checked_add(gap) else {
                    return false;
                };
                if bound > max || bound > *hi {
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
                let Ok(step) = i128::try_from(gap) else {
                    return false;
                };
                let Some(bound) = signed.checked_add(step) else {
                    return false;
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
                let value = if !upper && lo < 0 && hi > 0 {
                    step.min(hi)
                } else if upper {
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
    equal_pairs: Vec<(ValueId, ValueId)>,
    distinct_pairs: Vec<(ValueId, ValueId, IntegerType)>,
    distinct_booleans: Vec<(ValueId, ValueId)>,
    var_orders: Vec<(ValueId, ValueId, IntegerType, u128)>,
}

impl GuidedHints {
    fn new(template: &ValueRows<Option<usize>>) -> Self {
        Self {
            forced: template.like(None),
            bitfields: template.like(None),
            intervals: template.like(None),
            join_outputs: template.like(false),
            join_arith: Vec::new(),
            equal_pairs: Vec::new(),
            distinct_pairs: Vec::new(),
            distinct_booleans: Vec::new(),
            var_orders: Vec::new(),
        }
    }

    fn add_equal_integer_pair(&mut self, a: ValueId, b: ValueId, integer: IntegerType) -> bool {
        if self
            .distinct_pairs
            .iter()
            .any(|&(x, y, _)| (x == a && y == b) || (x == b && y == a))
            || self
                .var_orders
                .iter()
                .any(|&(l, r, _, gap)| gap > 0 && ((l == a && r == b) || (l == b && r == a)))
        {
            return false;
        }
        let a_forced = self.forced.get(a).and_then(Option::as_ref).cloned();
        let b_forced = self.forced.get(b).and_then(Option::as_ref).cloned();
        match (a_forced, b_forced) {
            (Some(av), Some(bv)) => {
                if av != bv {
                    return false;
                }
            }
            (Some(av), None) => {
                if !self.force_value(b, av) {
                    return false;
                }
            }
            (None, Some(bv)) => {
                if !self.force_value(a, bv) {
                    return false;
                }
            }
            (None, None) => {}
        }
        if self.equal_pairs.len() < 64
            && !self
                .equal_pairs
                .iter()
                .any(|&(x, y)| (x == a && y == b) || (x == b && y == a))
        {
            self.equal_pairs.push((a, b));
        }
        self.add_var_order(a, b, integer, false);
        self.add_var_order(b, a, integer, false);
        true
    }

    fn add_equal_boolean_pair(&mut self, a: ValueId, b: ValueId) -> bool {
        if self
            .distinct_booleans
            .iter()
            .any(|&(x, y)| (x == a && y == b) || (x == b && y == a))
        {
            return false;
        }
        let a_forced = self.forced.get(a).and_then(Option::as_ref).cloned();
        let b_forced = self.forced.get(b).and_then(Option::as_ref).cloned();
        match (a_forced, b_forced) {
            (Some(av), Some(bv)) => {
                if av != bv {
                    return false;
                }
            }
            (Some(av), None) => {
                if !self.force_value(b, av) {
                    return false;
                }
            }
            (None, Some(bv)) => {
                if !self.force_value(a, bv) {
                    return false;
                }
            }
            (None, None) => {}
        }
        if self.equal_pairs.len() < 64
            && !self
                .equal_pairs
                .iter()
                .any(|&(x, y)| (x == a && y == b) || (x == b && y == a))
        {
            self.equal_pairs.push((a, b));
        }
        true
    }

    fn add_var_order(&mut self, left: ValueId, right: ValueId, integer: IntegerType, strict: bool) {
        self.add_var_order_gap(left, right, integer, u128::from(strict));
    }

    fn add_var_order_gap(
        &mut self,
        left: ValueId,
        right: ValueId,
        integer: IntegerType,
        min_gap: u128,
    ) {
        if let Some(existing) = self
            .var_orders
            .iter_mut()
            .find(|(l, r, ty, _)| *l == left && *r == right && *ty == integer)
        {
            existing.3 = existing.3.max(min_gap);
            return;
        }
        if self.var_orders.len() >= 256 {
            return;
        }
        self.var_orders.push((left, right, integer, min_gap));
    }

    fn is_join_output(&self, id: ValueId) -> bool {
        self.join_outputs.get(id).copied().unwrap_or(false)
    }

    fn force_value(&mut self, id: ValueId, literal: ScalarTerm) -> bool {
        let Some(existing_slot) = self.forced.get(id) else {
            return true;
        };
        if let Some(existing) = existing_slot {
            return *existing == literal;
        }
        if let Some((integer, val)) = literal.integer_value() {
            if let Some(Some(range)) = self.intervals.get(id)
                && !range.contains_integer(val)
            {
                return false;
            }
            if let Some(Some(bits)) = self.bitfields.get(id)
                && !bits.matches_scalar(&literal)
            {
                return false;
            }
            if let Some(raw) = literal_raw_u128(&literal, integer) {
                let _ = self.tighten_lower(id, integer, raw, false);
                let _ = self.tighten_upper(id, integer, raw, false);
            }
        }
        if let Some(slot) = self.forced.get_mut(id) {
            *slot = Some(literal);
        }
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
        if !entry.tighten_upper(raw, strict) {
            return false;
        }
        if let Some(Some(forced)) = self.forced.get(id)
            && let Some((_, val)) = forced.integer_value()
            && !entry.contains_integer(val)
        {
            return false;
        }
        true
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
        if !entry.tighten_lower(raw, strict) {
            return false;
        }
        if let Some(Some(forced)) = self.forced.get(id)
            && let Some((_, val)) = forced.integer_value()
            && !entry.contains_integer(val)
        {
            return false;
        }
        true
    }
}

fn narrow_bound_raw(
    wide: IntegerType,
    narrow: IntegerType,
    raw: u128,
    is_upper: bool,
    strict: bool,
) -> Option<(u128, bool)> {
    if wide == narrow {
        return Some((raw, strict));
    }
    if is_signed_integer(wide) || is_signed_integer(narrow) {
        return None;
    }
    let narrow_width = u32::from(narrow.bits()?);
    if narrow_width == 0 || narrow_width > 128 {
        return None;
    }
    let narrow_max = width_mask_u128(narrow_width);
    if is_upper {
        if raw > narrow_max {
            Some((narrow_max, false))
        } else {
            Some((raw, strict))
        }
    } else if raw > narrow_max {
        None
    } else {
        Some((raw, strict))
    }
}

fn literal_raw_u128(term: &ScalarTerm, expected: IntegerType) -> Option<u128> {
    let (ty, value) = term.integer_value()?;
    if ty != expected {
        return None;
    }
    let width = u32::from(ty.bits()?);
    if width == 0 || width > 128 {
        return None;
    }
    let all = width_mask_u128(width);
    Some(match value {
        semantic_vocabulary::IntegerValue::Unsigned(v) => v & all,
        semantic_vocabulary::IntegerValue::Signed(v) => (v as u128) & all,
    })
}

fn relax_var_orders(
    intervals: &mut ValueRows<Option<TightRange>>,
    values: &ValueRows<Option<ScalarTerm>>,
    is_defined: &ValueRows<bool>,
    var_orders: &[(ValueId, ValueId, IntegerType, u128)],
    distinct_pairs: &[(ValueId, ValueId, IntegerType)],
) {
    let passes = var_orders.len().clamp(6, 32);
    for _ in 0..passes {
        let mut changed = false;
        for &(left, right, integer, min_gap) in var_orders {
            let gap = if min_gap == 0
                && distinct_pairs
                    .iter()
                    .any(|&(a, b, _)| (a == left && b == right) || (a == right && b == left))
            {
                1
            } else {
                min_gap
            };
            let Some(carrier) = TightRange::carrier(integer) else {
                continue;
            };
            let left_lo = values
                .get(left)
                .and_then(Option::as_ref)
                .and_then(|lit| literal_raw_u128(lit, integer))
                .or_else(|| {
                    intervals
                        .get(left)
                        .and_then(Option::as_ref)
                        .map(TightRange::lo_raw)
                })
                .unwrap_or_else(|| carrier.lo_raw());
            let right_hi = values
                .get(right)
                .and_then(Option::as_ref)
                .and_then(|lit| literal_raw_u128(lit, integer))
                .or_else(|| {
                    intervals
                        .get(right)
                        .and_then(Option::as_ref)
                        .map(TightRange::hi_raw)
                })
                .unwrap_or_else(|| carrier.hi_raw());
            // Forward: `left + gap <= right` raises `right`'s lower bound.
            if is_defined.get(right) != Some(&true)
                && values.get(right).and_then(Option::as_ref).is_none()
                && let Some(slot) = intervals.get_mut(right)
            {
                let before = slot.as_ref().map(TightRange::lo_raw);
                let mut next = slot.clone().unwrap_or_else(|| carrier.clone());
                if next.tighten_lower_gap(left_lo, gap) && before != Some(next.lo_raw()) {
                    *slot = Some(next);
                    changed = true;
                }
            }
            // Backward: `left + gap <= right` lowers `left`'s upper bound.
            if is_defined.get(left) != Some(&true)
                && values.get(left).and_then(Option::as_ref).is_none()
                && let Some(slot) = intervals.get_mut(left)
            {
                let before = slot.as_ref().map(TightRange::hi_raw);
                let mut next = slot.clone().unwrap_or_else(|| carrier.clone());
                if next.tighten_upper_gap(right_hi, gap) && before != Some(next.hi_raw()) {
                    *slot = Some(next);
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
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
    fn equation_slots_only_cover_referenced_values() {
        let scalar = ScalarType::Integer(u64_ty());
        let rows: Vec<_> = (1..=1024).map(|id| (id, scalar)).collect();
        let (values, context) = make_table(&rows);
        let operand = |id| ScalarTerm::value(ValueId::new(id).unwrap(), scalar);
        let premises = [
            Proposition::Equal(operand(1024), operand(37)),
            Proposition::Equal(operand(37), u64_lit(7)),
        ];
        let mut activity = ProofSearchActivity::default();
        let prover = Prover::new(&context, &premises, &[], &values, &mut activity);
        let prep = prover.prepare_assignment();
        assert_eq!(prep.equation_graph.slot_count, 2);
        assert!(prover.has_scalar_counterexample(&Proposition::Equal(operand(1024), u64_lit(8))));
        assert!(!prover.has_scalar_counterexample(&Proposition::Equal(operand(1024), u64_lit(7))));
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

    #[test]
    fn guided_counterexample_handles_dynamic_index_structural_reads_and_congruence() {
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
        let neq = ScalarTerm::value(ValueId::new(5).unwrap(), ScalarType::Boolean);
        let read_at = |idx: &ScalarTerm| ScalarTerm::StructuralRead {
            root: semantic_vocabulary::PlaceId::new(1).unwrap(),
            path: vec![
                semantic_vocabulary::ScalarReadProjection::Static(
                    semantic_vocabulary::CanonicalStructuralPathSegment::Field(
                        semantic_vocabulary::StructuralFieldId::new(1).unwrap(),
                    ),
                ),
                semantic_vocabulary::ScalarReadProjection::Index(Box::new(idx.clone())),
            ],
            scalar_type: u64s,
        };
        let load_a = Proposition::Disjunction(vec![Proposition::Conjunction(vec![
            Proposition::LessThan(idx_a.clone(), u64_lit(64)),
            Proposition::Equal(elem_a.clone(), read_at(&idx_a)),
        ])]);
        let load_b = Proposition::Disjunction(vec![Proposition::Conjunction(vec![
            Proposition::LessThan(idx_b.clone(), u64_lit(64)),
            Proposition::Equal(elem_b.clone(), read_at(&idx_b)),
        ])]);
        let axioms = [Proposition::Equal(
            neq.clone(),
            ScalarTerm::BooleanNot {
                operand: Box::new(ScalarTerm::IntegerEqual {
                    scalar_type: int,
                    left: Box::new(elem_a),
                    right: Box::new(elem_b),
                }),
            },
        )];
        // Positive: `idx_a < 64 && idx_b < 64 && arr[idx_a] != arr[idx_b]` is satisfiable.
        let sat = [
            Proposition::LessThan(idx_a.clone(), u64_lit(64)),
            Proposition::LessThan(idx_b.clone(), u64_lit(64)),
            Proposition::Equal(neq.clone(), ScalarTerm::Boolean(true)),
            load_a.clone(),
            load_b.clone(),
        ];
        let mut activity = ProofSearchActivity::default();
        let prover = Prover::new(&context, &sat, &axioms, &values, &mut activity);
        assert!(prover.has_scalar_counterexample(&Proposition::Falsehood));

        // Negative twin: equal dynamic indices force congruent reads, so `arr[i] != arr[j]` fails.
        let unsat = [
            Proposition::Equal(idx_a, u64_lit(3)),
            Proposition::Equal(idx_b, u64_lit(3)),
            Proposition::Equal(neq, ScalarTerm::Boolean(true)),
            load_a,
            load_b,
        ];
        let mut activity = ProofSearchActivity::default();
        let prover = Prover::new(&context, &unsat, &axioms, &values, &mut activity);
        assert!(!prover.has_scalar_counterexample(&Proposition::Falsehood));
    }

    #[test]
    fn guided_counterexample_solves_var_orders_and_conjunction_wrapped_short_circuit_joins() {
        let int = u64_ty();
        let u64s = ScalarType::Integer(int);
        let (values, context) = make_table(&[
            (1, u64s),
            (2, u64s),
            (3, u64s),
            (4, u64s),
            (5, ScalarType::Boolean),
            (6, ScalarType::Boolean),
        ]);
        let a = ScalarTerm::value(ValueId::new(1).unwrap(), u64s);
        let b = ScalarTerm::value(ValueId::new(2).unwrap(), u64s);
        let c = ScalarTerm::value(ValueId::new(3).unwrap(), u64s);
        let d = ScalarTerm::value(ValueId::new(4).unwrap(), u64s);
        let ord_flag = ScalarTerm::value(ValueId::new(5).unwrap(), ScalarType::Boolean);
        let join_flag = ScalarTerm::value(ValueId::new(6).unwrap(), ScalarType::Boolean);
        let axioms = [Proposition::Equal(
            ord_flag.clone(),
            ScalarTerm::IntegerLessThan {
                scalar_type: int,
                left: Box::new(a.clone()),
                right: Box::new(b.clone()),
            },
        )];
        let short_circuit = Proposition::Conjunction(vec![
            Proposition::LessOrEqual(b.clone(), u64_lit(128)),
            Proposition::Disjunction(vec![
                Proposition::Conjunction(vec![
                    Proposition::Equal(join_flag.clone(), ScalarTerm::Boolean(false)),
                    Proposition::Equal(
                        join_flag.clone(),
                        ScalarTerm::IntegerEqual {
                            scalar_type: int,
                            left: Box::new(c.clone()),
                            right: Box::new(d.clone()),
                        },
                    ),
                ]),
                Proposition::Conjunction(vec![
                    Proposition::Equal(
                        join_flag.clone(),
                        ScalarTerm::IntegerEqual {
                            scalar_type: int,
                            left: Box::new(c.clone()),
                            right: Box::new(d.clone()),
                        },
                    ),
                    Proposition::Equal(c.clone(), d.clone()),
                ]),
            ]),
        ]);
        // Positive: `a < b <= 128` and short-circuit `join_flag` resolve without poisoning `join_flag`.
        let sat = [
            Proposition::Equal(ord_flag.clone(), ScalarTerm::Boolean(true)),
            short_circuit.clone(),
        ];
        let mut activity = ProofSearchActivity::default();
        let prover = Prover::new(&context, &sat, &axioms, &values, &mut activity);
        assert!(prover.has_scalar_counterexample(&Proposition::Falsehood));

        // Negative twin: adding `b <= a` contradicts `a < b`.
        let unsat = [
            Proposition::Equal(ord_flag, ScalarTerm::Boolean(true)),
            Proposition::LessOrEqual(b, a),
            short_circuit,
        ];
        let mut activity = ProofSearchActivity::default();
        let prover = Prover::new(&context, &unsat, &axioms, &values, &mut activity);
        assert!(!prover.has_scalar_counterexample(&Proposition::Falsehood));
    }

    #[test]
    fn guided_counterexample_resolves_equation_definitions_chained_joins_and_structural_read_axioms()
     {
        let int = u64_ty();
        let u64s = ScalarType::Integer(int);
        let u8t = IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8).unwrap();
        let u8s = ScalarType::Integer(u8t);
        let (values, context) = make_table(&[
            (1, u64s),
            (2, u64s),
            (3, u64s),
            (4, u64s),
            (5, ScalarType::Boolean),
            (6, u64s),
            (7, u8s),
            (8, ScalarType::Boolean),
        ]);
        let a = ScalarTerm::value(ValueId::new(1).unwrap(), u64s);
        let b = ScalarTerm::value(ValueId::new(2).unwrap(), u64s);
        let prod = ScalarTerm::value(ValueId::new(3).unwrap(), u64s);
        let out = ScalarTerm::value(ValueId::new(4).unwrap(), u64s);
        let guard = ScalarTerm::value(ValueId::new(5).unwrap(), ScalarType::Boolean);
        let loaded = ScalarTerm::value(ValueId::new(6).unwrap(), u64s);
        let tag = ScalarTerm::value(ValueId::new(7).unwrap(), u8s);
        let read_flag = ScalarTerm::value(ValueId::new(8).unwrap(), ScalarType::Boolean);
        let read_val = ScalarTerm::StructuralRead {
            root: semantic_vocabulary::PlaceId::new(1).unwrap(),
            path: vec![semantic_vocabulary::ScalarReadProjection::Static(
                semantic_vocabulary::CanonicalStructuralPathSegment::Field(
                    semantic_vocabulary::StructuralFieldId::new(1).unwrap(),
                ),
            )],
            scalar_type: u64s,
        };
        let read_tag = ScalarTerm::StructuralRead {
            root: semantic_vocabulary::PlaceId::new(1).unwrap(),
            path: vec![semantic_vocabulary::ScalarReadProjection::Static(
                semantic_vocabulary::CanonicalStructuralPathSegment::Field(
                    semantic_vocabulary::StructuralFieldId::new(2).unwrap(),
                ),
            )],
            scalar_type: u8s,
        };
        let u8_lit = |v: u128| {
            ScalarTerm::integer(u8t, semantic_vocabulary::IntegerValue::Unsigned(v)).unwrap()
        };
        // Leading non-equation assumption shifts `self.equations` indices relative to `self.facts`,
        // exercising `definition_rhs`'s indirection through `self.equations`.
        let join_prod = Proposition::Disjunction(vec![
            Proposition::Conjunction(vec![
                Proposition::Equal(prod.clone(), u64_lit(0)),
                Proposition::Equal(a.clone(), u64_lit(0)),
            ]),
            Proposition::Conjunction(vec![
                Proposition::Equal(
                    prod.clone(),
                    ScalarTerm::ExactIntegerMultiply {
                        scalar_type: int,
                        left: Box::new(a.clone()),
                        right: Box::new(b.clone()),
                    },
                ),
                Proposition::LessThan(u64_lit(0), a.clone()),
                Proposition::LessOrEqual(a.clone(), u64_lit(1000)),
                Proposition::LessOrEqual(b.clone(), u64_lit(1000)),
            ]),
        ]);
        let join_out = Proposition::Disjunction(vec![
            Proposition::Equal(out.clone(), prod.clone()),
            Proposition::Equal(out.clone(), u64_lit(0)),
        ]);
        let join_read = Proposition::Disjunction(vec![
            Proposition::Equal(read_flag.clone(), ScalarTerm::Boolean(false)),
            Proposition::Conjunction(vec![
                Proposition::Equal(
                    read_flag.clone(),
                    ScalarTerm::IntegerEqual {
                        scalar_type: u8t,
                        left: Box::new(read_tag.clone()),
                        right: Box::new(u8_lit(4)),
                    },
                ),
                Proposition::Disjunction(vec![
                    Proposition::LessThan(tag.clone(), u8_lit(0)),
                    Proposition::LessThan(u8_lit(0), tag.clone()),
                ]),
            ]),
        ]);
        // A later disjunction mentions `out` without defining it; failure repair must locate
        // the defining disjunction (`join_out` / `join_prod`) rather than getting stuck here.
        let later_mention = Proposition::Disjunction(vec![
            Proposition::LessOrEqual(out.clone(), u64_lit(16)),
            Proposition::LessThan(u64_lit(16), out.clone()),
        ]);
        let axioms = [
            Proposition::Equal(loaded.clone(), read_val),
            Proposition::Equal(
                guard.clone(),
                ScalarTerm::IntegerLessThan {
                    scalar_type: int,
                    left: Box::new(u64_lit(5000)),
                    right: Box::new(out.clone()),
                },
            ),
        ];
        let sat = [
            Proposition::LessOrEqual(
                u64_lit(10),
                ScalarTerm::ExactIntegerSubtract {
                    scalar_type: int,
                    left: Box::new(u64_lit(100)),
                    right: Box::new(u64_lit(0)),
                },
            ),
            Proposition::Equal(guard.clone(), ScalarTerm::Boolean(true)),
            Proposition::Equal(read_flag.clone(), ScalarTerm::Boolean(true)),
            join_prod.clone(),
            join_out.clone(),
            join_read.clone(),
            later_mention.clone(),
        ];
        let mut activity = ProofSearchActivity::default();
        let prover = Prover::new(&context, &sat, &axioms, &values, &mut activity);
        assert!(prover.has_scalar_counterexample(&Proposition::Falsehood));

        // Negative twin: bounding `out <= 5000` makes `guard == (5000 < out) == true` unsatisfiable.
        let unsat = [
            Proposition::LessOrEqual(out, u64_lit(5000)),
            Proposition::Equal(guard, ScalarTerm::Boolean(true)),
            Proposition::Equal(read_flag, ScalarTerm::Boolean(true)),
            join_prod,
            join_out,
            join_read,
            later_mention,
        ];
        let mut activity = ProofSearchActivity::default();
        let prover = Prover::new(&context, &unsat, &axioms, &values, &mut activity);
        assert!(!prover.has_scalar_counterexample(&Proposition::Falsehood));
    }

    #[test]
    fn guided_counterexample_solves_difference_gaps_byte_predicates_and_post_call_storage_loads() {
        use arena::NumericId as _;

        let int = u64_ty();
        let u64s = ScalarType::Integer(int);
        let u8t = IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8).unwrap();
        let u8s = ScalarType::Integer(u8t);
        let u8_lit = |v: u128| {
            ScalarTerm::integer(u8t, semantic_vocabulary::IntegerValue::Unsigned(v)).unwrap()
        };
        let post_call_row = |place: u64| ValueRow {
            scalar_type: u64s,
            origin: ValueOrigin::StorageContent {
                place: terminal_check_tables::ExactPlaceId::new(place).unwrap(),
                after: Some(semantic_vocabulary::OperationId::new(1).unwrap()),
            },
            rigid: None,
        };
        let rows: Vec<(ValueId, ValueRow)> = vec![
            (ValueId::new(1).unwrap(), val_row(u64s, 0)),
            (ValueId::new(2).unwrap(), val_row(u64s, 1)),
            (ValueId::new(3).unwrap(), val_row(u64s, 2)),
            (ValueId::new(4).unwrap(), val_row(u8s, 3)),
            (ValueId::new(5).unwrap(), val_row(u64s, 4)),
            (ValueId::new(6).unwrap(), post_call_row(1)),
            (ValueId::new(7).unwrap(), post_call_row(2)),
        ];
        let ctx_pairs: Vec<(ValueId, ScalarType)> = rows
            .iter()
            .map(|(id, row)| (*id, row.scalar_type))
            .collect();
        let values = IdTable::from_rows(rows).unwrap();
        let context = PropositionContext::from_value_types(ctx_pairs).unwrap();

        let pos = ScalarTerm::value(ValueId::new(1).unwrap(), u64s);
        let mid = ScalarTerm::value(ValueId::new(2).unwrap(), u64s);
        let len = ScalarTerm::value(ValueId::new(3).unwrap(), u64s);
        let byte_val = ScalarTerm::value(ValueId::new(4).unwrap(), u8s);
        let loaded_start = ScalarTerm::value(ValueId::new(5).unwrap(), u64s);
        let post_start = ScalarTerm::value(ValueId::new(6).unwrap(), u64s);
        let post_end = ScalarTerm::value(ValueId::new(7).unwrap(), u64s);

        let text_place = semantic_vocabulary::PlaceId::new(1).unwrap();
        let read_byte = ScalarTerm::StructuralRead {
            root: text_place,
            path: vec![semantic_vocabulary::ScalarReadProjection::Index(Box::new(
                pos.clone(),
            ))],
            scalar_type: u8s,
        };
        let no_nul = ScalarTerm::ByteSequencePredicate {
            predicate: semantic_vocabulary::ByteSequencePredicate::NoNul,
            root: text_place,
            path: Vec::new(),
        };
        let ascii_only = ScalarTerm::ByteSequencePredicate {
            predicate: semantic_vocabulary::ByteSequencePredicate::AsciiOnly,
            root: text_place,
            path: Vec::new(),
        };
        let axioms = [
            Proposition::Equal(byte_val.clone(), read_byte),
            Proposition::Equal(loaded_start.clone(), post_start.clone()),
            Proposition::Implication {
                premise: Box::new(Proposition::Equal(no_nul, ScalarTerm::Boolean(true))),
                conclusion: Box::new(Proposition::LessOrEqual(u8_lit(1), byte_val.clone())),
            },
            Proposition::Implication {
                premise: Box::new(Proposition::Equal(ascii_only, ScalarTerm::Boolean(true))),
                conclusion: Box::new(Proposition::LessOrEqual(byte_val.clone(), u8_lit(127))),
            },
        ];
        // Satisfiable system combining:
        // - difference constraints `2 <= len - pos`, `pos + 1 <= mid <= len`, `mid != len`,
        // - byte-read soft bounds `1 <= byte_val <= 127`,
        // - post-call storage slots `post_start <= post_end <= len` loaded by `loaded_start`.
        let sat = [
            Proposition::LessOrEqual(
                u64_lit(2),
                ScalarTerm::ExactIntegerSubtract {
                    scalar_type: int,
                    left: Box::new(len.clone()),
                    right: Box::new(pos.clone()),
                },
            ),
            Proposition::LessOrEqual(
                ScalarTerm::ExactIntegerAdd {
                    scalar_type: int,
                    left: Box::new(pos.clone()),
                    right: Box::new(u64_lit(1)),
                },
                mid.clone(),
            ),
            Proposition::LessOrEqual(mid.clone(), len.clone()),
            Proposition::Disjunction(vec![
                Proposition::LessThan(mid.clone(), len.clone()),
                Proposition::LessThan(len.clone(), mid.clone()),
            ]),
            Proposition::LessOrEqual(post_start.clone(), post_end.clone()),
            Proposition::LessOrEqual(post_end.clone(), len.clone()),
            Proposition::LessOrEqual(loaded_start.clone(), post_end.clone()),
            Proposition::LessThan(u8_lit(10), byte_val.clone()),
        ];
        let mut activity = ProofSearchActivity::default();
        let prover = Prover::new(&context, &sat, &axioms, &values, &mut activity);
        assert!(prover.has_scalar_counterexample(&Proposition::Falsehood));

        // Negative twin: bounding `len <= 1` contradicts `2 <= len - pos` on unsigned u64.
        let mut unsat = sat.to_vec();
        unsat.push(Proposition::LessOrEqual(len, u64_lit(1)));
        let mut activity = ProofSearchActivity::default();
        let prover = Prover::new(&context, &unsat, &axioms, &values, &mut activity);
        assert!(!prover.has_scalar_counterexample(&Proposition::Falsehood));
    }
}
