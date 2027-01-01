// Concrete scalar and structural-read model construction and arm-equality assignment for guided counterexample search.

use super::*;

#[derive(Clone, Copy)]
pub(super) enum GuidedFail {
    Goal,
    Assumption(usize),
    Axiom(usize),
}

impl Prover<'_> {
    pub(super) fn try_guided_assignment(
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
            let value_type = self.values.scalar_type(id)?;
            match value_type {
                ScalarType::UnsizedBoolean | ScalarType::BooleanBits(_) => {
                    Some(ScalarTerm::Boolean(upper))
                }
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
                ScalarType::Integer(_) | ScalarType::IeeeFloat(_) | ScalarType::Callable(_) => None,
            }
        };
        let mut values = self.definitions.sparse_like(None);
        for (id, literal) in &prep.base_literals {
            if let Some(slot) = values.get_mut(*id) {
                *slot = Some(literal.clone());
            }
        }
        let mut read_values: Vec<(StructuralReadKey, ScalarTerm)> = Vec::new();
        let relaxed_intervals = (!hints.var_orders.is_empty()).then(|| {
            let mut work = hints.intervals.clone();
            relax_var_orders(&mut work, &values, &prep.is_defined, hints);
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
                && !hints.is_join_output(id)
                && let Some(slot) = values.get_mut(id)
                && slot.is_none()
            {
                let range = effective_intervals.get(id).and_then(Option::as_ref);
                let fits = |lit: &ScalarTerm| {
                    !range.is_some_and(|interval| {
                        !lit.integer_value().is_some_and(|(_, integer_value)| {
                            interval.contains_integer(integer_value)
                        })
                    })
                };
                let chosen = bits
                    .synthesize(upper)
                    .filter(fits)
                    .or_else(|| bits.synthesize(!upper).filter(fits))
                    .or_else(|| {
                        range.and_then(|interval| {
                            interval
                                .pick(upper)
                                .filter(|lit| bits.matches_scalar(lit))
                                .or_else(|| {
                                    interval.pick(!upper).filter(|lit| bits.matches_scalar(lit))
                                })
                                .or_else(|| {
                                    interval
                                        .pick_staggered(1, upper)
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
        for &(first, second) in hints.distinct_booleans.iter() {
            if !self.is_assignable_structural_read_target(first)
                || !self.is_assignable_structural_read_target(second)
            {
                continue;
            }
            let a_val = values.get(first).and_then(Option::as_ref).cloned();
            let b_val = values.get(second).and_then(Option::as_ref).cloned();
            match (a_val, b_val) {
                (None, None) => {
                    if let Some(slot) = values.get_mut(first) {
                        *slot = Some(ScalarTerm::Boolean(upper));
                    }
                    if let Some(slot) = values.get_mut(second) {
                        *slot = Some(ScalarTerm::Boolean(!upper));
                    }
                }
                (Some(ScalarTerm::Boolean(flag)), None) => {
                    if let Some(slot) = values.get_mut(second) {
                        *slot = Some(ScalarTerm::Boolean(!flag));
                    }
                }
                (None, Some(ScalarTerm::Boolean(flag))) => {
                    if let Some(slot) = values.get_mut(first) {
                        *slot = Some(ScalarTerm::Boolean(!flag));
                    }
                }
                (Some(_), Some(_)) | (None, Some(_)) | (Some(_), None) => {}
            }
        }
        // Apply two-variable disequality hints (`a != b`) by giving distinct values.
        // Pairs already ordered in `var_orders` were upgraded to strict edges in
        // `relax_var_orders`, so let `effective_intervals` place them in order.
        for &(first, second, integer) in hints.distinct_pairs.iter() {
            if !self.is_assignable_structural_read_target(first)
                || !self.is_assignable_structural_read_target(second)
            {
                continue;
            }
            if hints.ordered(first, second, false) {
                continue;
            }
            let a_val = values.get(first).and_then(Option::as_ref).cloned();
            let b_val = values.get(second).and_then(Option::as_ref).cloned();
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
                        if let Some(slot) = values.get_mut(first) {
                            *slot = Some(la);
                        }
                        if let Some(slot) = values.get_mut(second) {
                            *slot = Some(lb);
                        }
                    }
                }
                (Some(existing), None) => {
                    if let Some((_, raw)) = self.resolve_const_u128(&existing, &values, 2)
                        && let Some(other) = scalar_from_raw(integer, raw.wrapping_add(1))
                        && let Some(slot) = values.get_mut(second)
                    {
                        *slot = Some(other);
                    }
                }
                (None, Some(existing)) => {
                    if let Some((_, raw)) = self.resolve_const_u128(&existing, &values, 2)
                        && let Some(other) = scalar_from_raw(integer, raw.wrapping_add(1))
                        && let Some(slot) = values.get_mut(first)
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
                        .any(|&(order_left, order_right, _, _)| {
                            order_left == id || order_right == id
                        });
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
                for &(first, second) in hints.equal_pairs.iter() {
                    let av = values.get(first).and_then(Option::as_ref).cloned();
                    let bv = values.get(second).and_then(Option::as_ref).cloned();
                    match (av, bv) {
                        (Some(assigned), None)
                            if self.is_assignable_structural_read_target(second) =>
                        {
                            if let Some(slot) = values.get_mut(second) {
                                *slot = Some(assigned);
                                eq_changed = true;
                            }
                        }
                        (None, Some(assigned))
                            if self.is_assignable_structural_read_target(first) =>
                        {
                            if let Some(slot) = values.get_mut(first) {
                                *slot = Some(assigned);
                                eq_changed = true;
                            }
                        }
                        (Some(_), Some(_)) | (None, None) | (Some(_), None) | (None, Some(_)) => {}
                    }
                }
                if !eq_changed {
                    break;
                }
            }
        }
        for span in prep.boolean_choice_offsets.windows(2) {
            let names = &prep.boolean_choice_values[span[0] as usize..span[1] as usize];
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
                prep.known_cases_if_consistent(),
                &no_fallback,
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
                            &extremal,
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
                prep.known_cases_if_consistent(),
                &extremal,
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
            known_cases: prep.known_cases_if_consistent(),
            allow_inert_opaque: prep.allow_inert_opaque,
        };
        let eval = |proposition: &Proposition| -> Option<bool> {
            eval_prop_fast(
                proposition,
                &lookup,
                &read_values,
                Some(upper),
                has_structural_reads,
            )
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
                .and_then(|term| term.integer_value().map(|(_, integer_value)| integer_value))
                .or_else(|| {
                    extremal(id)?
                        .integer_value()
                        .map(|(_, integer_value)| integer_value)
                })
        }))
    }

    pub(super) fn fill_disjunction_join_outputs<F: Fn(ValueId) -> Option<ScalarTerm>>(
        &self,
        values: &mut ValueRows<Option<ScalarTerm>>,
        read_values: &mut Vec<(StructuralReadKey, ScalarTerm)>,
        intervals: &ValueRows<Option<TightRange>>,
        join_outputs: &ValueRows<bool>,
        known_cases: Option<
            &[(
                semantic_vocabulary::StructuralCaseSubject,
                semantic_vocabulary::StructuralCaseId,
            )],
        >,
        fallback: &F,
        read_upper: Option<bool>,
        prefer_last_arm: bool,
        has_structural_reads: bool,
        unit_only: bool,
    ) -> bool {
        let mut changed = false;
        let mut undo_vals: Vec<ValueId> = Vec::new();
        let eval_now = |proposition: &Proposition,
                        vals: &ValueRows<Option<ScalarTerm>>,
                        reads: &[(StructuralReadKey, ScalarTerm)]|
         -> Option<bool> {
            let lookup = RowsAnyFallbackLookup {
                rows: vals,
                fallback: |id: ValueId| {
                    if join_outputs.get(id).copied().unwrap_or(false) {
                        None
                    } else {
                        fallback(id)
                    }
                },
                known_cases,
            };
            eval_prop_fast(proposition, &lookup, reads, None, has_structural_reads)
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

    pub(super) fn assign_arm_equalities<F: Fn(ValueId) -> Option<ScalarTerm>>(
        &self,
        prop: &Proposition,
        values: &mut ValueRows<Option<ScalarTerm>>,
        read_values: &mut Vec<(StructuralReadKey, ScalarTerm)>,
        join_outputs: &ValueRows<bool>,
        fallback: &F,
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
                    fallback(id)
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
                    |proposition: &Proposition,
                     vals: &ValueRows<Option<ScalarTerm>>,
                     reads: &[(StructuralReadKey, ScalarTerm)]| {
                        let lv = |id: ValueId| lookup(id, vals);
                        eval_prop_fast(proposition, &lv, reads, None, has_structural_reads)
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
                        version: semantic_vocabulary::ContentPlaceVersion::Current,
                        root,
                        path,
                        scalar_type,
                    } = read_side
                        && let Some(resolved_path) =
                            resolve_read_path(path, &|value_id| lookup(value_id, values))
                    {
                        let existing_read =
                            find_read_value(read_values, *root, &resolved_path, *scalar_type);
                        if let ScalarTerm::Value { id, .. } = val_side {
                            let val_now = lookup(*id, values);
                            match (val_now, existing_read) {
                                (Some(lit), None)
                                    if scalar_types_compatible(lit.scalar_type(), *scalar_type) =>
                                {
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
                                (None, _) | (Some(_), None) => {}
                            }
                        } else if let Some(lit) =
                            eval_scalar_fast(val_side, &|value_id| lookup(value_id, values))
                            && scalar_types_compatible(lit.scalar_type(), *scalar_type)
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
                for (left_operand, right_operand) in [(left, right), (right, left)] {
                    let ScalarTerm::Value { id, .. } = left_operand else {
                        continue;
                    };
                    if let Some(ScalarTerm::Boolean(truth)) = lookup(*id, values)
                        && let Some(assigned_read) = self.assign_structural_read_comparison(
                            right_operand,
                            truth,
                            values,
                            read_values,
                            &lookup,
                        )
                    {
                        return assigned_read;
                    }
                    let calculated = match right_operand {
                        ScalarTerm::Boolean(_) | ScalarTerm::Integer { .. } => {
                            Some(right_operand.clone())
                        }
                        ScalarTerm::Value { id: rhs_id, .. } => lookup(*rhs_id, values),
                        ScalarTerm::DeclarationApplication { .. }
                        | ScalarTerm::Application { .. }
                        | ScalarTerm::StructuralRead { .. }
                        | ScalarTerm::IeeeFloatLiteral(_)
                        | ScalarTerm::BooleanField { .. }
                        | ScalarTerm::IntegerField { .. }
                        | ScalarTerm::IeeeFloatField { .. }
                        | ScalarTerm::ViewExtent { .. }
                        | ScalarTerm::BooleanNot { .. }
                        | ScalarTerm::BooleanEqual { .. }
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
                        | ScalarTerm::WrappingIntegerAdd { .. }
                        | ScalarTerm::SaturatingIntegerAdd { .. }
                        | ScalarTerm::WrappingIntegerSubtract { .. }
                        | ScalarTerm::SaturatingIntegerSubtract { .. }
                        | ScalarTerm::WrappingIntegerMultiply { .. }
                        | ScalarTerm::SaturatingIntegerMultiply { .. }
                        | ScalarTerm::ByteSequencePredicate { .. }
                        | ScalarTerm::WideInteger { .. }
                        | ScalarTerm::IeeeFloatBits { .. } => {
                            eval_scalar_fast(right_operand, &|value_id| lookup(value_id, values))
                        }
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
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::LessThan(..)
            | Proposition::LessOrEqual(..)
            | Proposition::IntegerMathEqual(..)
            | Proposition::IntegerMathLessThan(..)
            | Proposition::IntegerMathLessOrEqual(..)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::Implication { .. }
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => Ok(false),
        }
    }

    pub(super) fn assign_structural_read_comparison<F>(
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
            ScalarTerm::DeclarationApplication { .. }
            | ScalarTerm::Application { .. }
            | ScalarTerm::StructuralRead { .. }
            | ScalarTerm::IeeeFloatLiteral(_)
            | ScalarTerm::Value { .. }
            | ScalarTerm::BooleanField { .. }
            | ScalarTerm::IntegerField { .. }
            | ScalarTerm::IeeeFloatField { .. }
            | ScalarTerm::ViewExtent { .. }
            | ScalarTerm::Boolean(_)
            | ScalarTerm::BooleanNot { .. }
            | ScalarTerm::BooleanEqual { .. }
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
            | ScalarTerm::IeeeFloatBits { .. } => return None,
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
            version: semantic_vocabulary::ContentPlaceVersion::Current,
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
        let resolved_path = resolve_read_path(path, &|value_id| lookup(value_id, values))?;
        if find_read_value(read_values, *root, &resolved_path, *scalar_type).is_some() {
            return None;
        }
        let lit = eval_scalar_fast(other_side, &|value_id| lookup(value_id, values))?;
        let (lit_ty, lit_val) = lit.integer_value()?;
        if lit_ty != integer {
            return None;
        }
        let chosen_val = match relation {
            ReadRelation::Equal | ReadRelation::LessOrEqual | ReadRelation::GreaterOrEqual => {
                lit_val
            }
            ReadRelation::NotEqual => step(lit_val, true)
                .filter(|candidate| integer.admits(*candidate))
                .or_else(|| step(lit_val, false).filter(|candidate| integer.admits(*candidate)))?,
            ReadRelation::LessThan => {
                step(lit_val, false).filter(|candidate| integer.admits(*candidate))?
            }
            ReadRelation::GreaterThan => {
                step(lit_val, true).filter(|candidate| integer.admits(*candidate))?
            }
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
}
