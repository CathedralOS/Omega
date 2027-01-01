// Top-level guided counterexample driver, endpoint model filling, and failure-directed disjunction arm repair.

use super::*;

impl Prover<'_> {
    pub(super) fn find_disjunction_for_values(
        &self,
        targets: &[ValueId],
        excluded: &[usize],
    ) -> Option<usize> {
        if targets.is_empty() {
            return None;
        }
        let mut fallback = None;
        for (assumption_index, proposition) in self.assumptions.iter().enumerate() {
            if excluded.contains(&assumption_index) {
                continue;
            }
            let Some(arms) = first_conjunctive_disjunction(proposition, 6) else {
                continue;
            };
            if arms
                .iter()
                .any(|arm| prop_defines_any_value(arm, targets, 4))
            {
                return Some(assumption_index);
            }
            if fallback.is_none() && proposition.any_value_id(|id| targets.contains(&id)) {
                fallback = Some(assumption_index);
            }
        }
        fallback
    }

    pub(super) fn find_disjunction_for_failure(
        &self,
        fail: GuidedFail,
        goal: &Proposition,
        equal_pairs: &[(ValueId, ValueId)],
        excluded: &[usize],
    ) -> Option<usize> {
        let mut vals = Vec::new();
        let collect = |proposition: &Proposition, out: &mut Vec<ValueId>| {
            proposition.visit_value_ids(|id| {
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
            GuidedFail::Axiom(axiom_index) => {
                if let Some(axiom) = self.axioms.get(axiom_index) {
                    collect(axiom, &mut vals);
                }
            }
            GuidedFail::Assumption(assumption_index) => {
                if let Some(proposition) =
                    self.assumptions.original.get(assumption_index).or_else(|| {
                        assumption_index
                            .checked_sub(self.assumptions.original.len())
                            .and_then(|offset| {
                                self.assumptions
                                    .local
                                    .get(offset)
                                    .map(std::borrow::Cow::as_ref)
                            })
                    })
                {
                    if !excluded.contains(&assumption_index)
                        && first_conjunctive_disjunction(proposition, 6).is_some()
                    {
                        return Some(assumption_index);
                    }
                    collect(proposition, &mut vals);
                }
            }
        }
        if !vals.is_empty() {
            let mut cursor = 0usize;
            for _hop in 0..2 {
                let hop_end = vals.len();
                while cursor < hop_end && vals.len() < 48 {
                    let id = vals[cursor];
                    cursor += 1;
                    if let Some(rhs) = self.definition_rhs(id) {
                        rhs.visit_value_ids(|operand| {
                            if vals.len() >= 48 {
                                return false;
                            }
                            let unwrapped = self.unwrap_value_alias(operand);
                            if !vals.contains(&unwrapped) {
                                vals.push(unwrapped);
                            }
                            if unwrapped != operand && !vals.contains(&operand) && vals.len() < 48 {
                                vals.push(operand);
                            }
                            vals.len() < 48
                        });
                    }
                    for &(first_value, second_value) in equal_pairs {
                        if first_value == id && !vals.contains(&second_value) && vals.len() < 48 {
                            vals.push(second_value);
                        } else if second_value == id
                            && !vals.contains(&first_value)
                            && vals.len() < 48
                        {
                            vals.push(first_value);
                        }
                    }
                }
            }
        }
        self.find_disjunction_for_values(&vals, excluded)
    }

    pub(in super::super) fn fill_guided_endpoint_models(
        &self,
        id: ValueId,
        integer: IntegerType,
        prep: &AssignmentPrep,
        seeds: &[Seed],
        weakest_bounds: [Option<semantic_vocabulary::IntegerValue>; 2],
        models: &mut [Option<semantic_vocabulary::IntegerValue>; 2],
    ) {
        let [weakest_lower, weakest_upper] = weakest_bounds;
        let needs_low = weakest_lower.is_some_and(|candidate| {
            !models[0].is_some_and(|model_value| {
                integer.compare(candidate, model_value) == Some(Ordering::Greater)
            })
        });
        let needs_high = weakest_upper.is_some_and(|candidate| {
            !models[1].is_some_and(|model_value| {
                integer.compare(candidate, model_value) == Some(Ordering::Less)
            })
        });
        if !needs_low && !needs_high {
            return;
        }
        let has_structural_reads = self
            .assumptions
            .iter()
            .chain(self.axioms)
            .any(proposition_has_structural_read);
        let mut has_disjunction = false;
        for assumption in self.assumptions.iter().chain(self.axioms) {
            for_each_conjunctive_disjunction(assumption, 6, &mut |_, _| {
                has_disjunction = true;
            });
            if has_disjunction {
                break;
            }
        }
        if !has_disjunction && !has_structural_reads {
            return;
        }
        let mut base_hints = GuidedHints::new(&self.definitions);
        for assumption in self.assumptions.iter().chain(self.axioms) {
            for_each_conjunctive_disjunction(assumption, 6, &mut |_, arms| {
                mark_disjunction_join_outputs(self, arms, &mut base_hints.join_outputs, 4);
            });
            if !matches!(assumption, Proposition::Disjunction(_)) {
                let _ = self.collect_proposition_hints(assumption, &mut base_hints, false, 16);
            }
        }
        self.propagate_unit_disjunction_hints(&mut base_hints);
        let record_model =
            |found: semantic_vocabulary::IntegerValue,
             models: &mut [Option<semantic_vocabulary::IntegerValue>; 2]| {
                if !models[0].is_some_and(|model_value| {
                    integer.compare(found, model_value) != Some(Ordering::Less)
                }) {
                    models[0] = Some(found);
                }
                if !models[1].is_some_and(|model_value| {
                    integer.compare(found, model_value) != Some(Ordering::Greater)
                }) {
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
        if let Some(first) = weakest_lower
            && !models[0].is_some_and(|model_value| {
                integer.compare(first, model_value) == Some(Ordering::Greater)
            })
            && let Ok(lit) = ScalarTerm::integer(integer, first)
        {
            targets.push((false, Proposition::LessThan(subject.clone(), lit)));
        }
        if let Some(last) = weakest_upper
            && !models[1].is_some_and(|model_value| {
                integer.compare(last, model_value) == Some(Ordering::Less)
            })
            && let Ok(lit) = ScalarTerm::integer(integer, last)
        {
            targets.push((true, Proposition::LessThan(lit, subject)));
        }
        let assumption_at = |assumption_index: usize| -> Option<&Proposition> {
            self.assumptions.original.get(assumption_index).or_else(|| {
                assumption_index
                    .checked_sub(self.assumptions.original.len())
                    .and_then(|offset| {
                        self.assumptions
                            .local
                            .get(offset)
                            .map(std::borrow::Cow::as_ref)
                    })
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
            let seed_index = relevant_disj
                .or_else(|| {
                    fail.and_then(|failure| {
                        self.find_disjunction_for_failure(
                            failure,
                            &Proposition::Falsehood,
                            target_hints.equal_pairs.as_slice(),
                            &[],
                        )
                    })
                })
                .or_else(|| {
                    first_fail.and_then(|failure| {
                        self.find_disjunction_for_failure(
                            failure,
                            &Proposition::Falsehood,
                            base_hints.equal_pairs.as_slice(),
                            &[],
                        )
                    })
                });
            let Some(seed_index) = seed_index else {
                continue;
            };
            let Some(seed_arms) = assumption_at(seed_index)
                .and_then(|proposition| first_conjunctive_disjunction(proposition, 6))
            else {
                continue;
            };
            let mut tried = 0usize;
            'arms: for arm in seed_arms {
                if tried >= 4 {
                    break;
                }
                if eval_prop_fast(
                    arm,
                    &|value_id| target_hints.forced.get(value_id)?.clone(),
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
                let mut committed = vec![seed_index];
                for _repair in 0..4 {
                    match try_with_hints(&hints, upper, models) {
                        Ok(true) => break 'arms,
                        Ok(false) => break,
                        Err(repair_fail) => {
                            let next_idx = match repair_fail {
                                GuidedFail::Assumption(assumption_index)
                                    if assumption_at(assumption_index).is_some_and(|prop| {
                                        first_conjunctive_disjunction(prop, 6).is_some()
                                    }) =>
                                {
                                    Some(assumption_index)
                                }
                                other @ GuidedFail::Goal
                                | other @ GuidedFail::Assumption(_)
                                | other @ GuidedFail::Axiom(_) => self
                                    .find_disjunction_for_failure(
                                        other,
                                        &Proposition::Falsehood,
                                        hints.equal_pairs.as_slice(),
                                        &committed,
                                    ),
                            };
                            let Some(next_idx) = next_idx else {
                                break;
                            };
                            let Some(next_arms) = assumption_at(next_idx)
                                .and_then(|prop| first_conjunctive_disjunction(prop, 6))
                            else {
                                break;
                            };
                            let mut merged = false;
                            for next_arm in next_arms {
                                if eval_prop_fast(
                                    next_arm,
                                    &|value_id| hints.forced.get(value_id)?.clone(),
                                    &[],
                                    None,
                                    false,
                                ) == Some(false)
                                {
                                    continue;
                                }
                                let mut candidate = hints.clone();
                                if self.collect_proposition_hints(
                                    next_arm,
                                    &mut candidate,
                                    true,
                                    16,
                                ) {
                                    if !committed.contains(&next_idx) {
                                        committed.push(next_idx);
                                    }
                                    hints = candidate;
                                    merged = true;
                                    break;
                                }
                            }
                            if !merged {
                                break;
                            }
                        }
                    }
                }
            }
        }
    }

    pub(in super::super) fn find_guided_scalar_counterexample(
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
                mark_disjunction_join_outputs(self, arms, &mut base_hints.join_outputs, 4);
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
            6usize
        } else if is_speculative_scalar {
            8usize
        } else {
            2usize
        };
        let mut first_fail: Option<GuidedFail> = None;
        let base_passes: &[(bool, bool)] = &[(false, false), (true, false)];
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
        let assumption_at = |assumption_index: usize| -> Option<&Proposition> {
            self.assumptions.original.get(assumption_index).or_else(|| {
                assumption_index
                    .checked_sub(self.assumptions.original.len())
                    .and_then(|offset| {
                        self.assumptions
                            .local
                            .get(offset)
                            .map(std::borrow::Cow::as_ref)
                    })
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
            .and_then(|failure| {
                self.find_disjunction_for_failure(
                    failure,
                    goal,
                    base_hints.equal_pairs.as_slice(),
                    &[],
                )
            })
            .or_else(|| goal_disj.flatten())
            .or_else(|| {
                self.assumptions
                    .iter()
                    .position(|proposition| first_conjunctive_disjunction(proposition, 6).is_some())
            });
        let Some(seed_idx) = seed_disj else {
            return false;
        };
        let Some(seed_arms) = assumption_at(seed_idx)
            .and_then(|proposition| first_conjunctive_disjunction(proposition, 6))
        else {
            return false;
        };
        let is_boolean_choice = distinct_positive_boolean_choice(seed_arms).is_some();
        let max_arms = if (is_falsehood && is_boolean_choice) || is_speculative_scalar {
            4usize
        } else {
            3usize
        };
        let max_repairs = if is_falsehood { 4usize } else { 8usize };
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
            let mut tried_implications: Vec<usize> = Vec::new();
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
                        let next_index = match fail {
                            GuidedFail::Assumption(assumption_index)
                                if assumption_at(assumption_index).is_some_and(|proposition| {
                                    first_conjunctive_disjunction(proposition, 6).is_some()
                                }) =>
                            {
                                Some(assumption_index)
                            }
                            other @ GuidedFail::Goal
                            | other @ GuidedFail::Assumption(_)
                            | other @ GuidedFail::Axiom(_) => self.find_disjunction_for_failure(
                                other,
                                goal,
                                hints.equal_pairs.as_slice(),
                                &committed_disjs,
                            ),
                        };
                        if let GuidedFail::Assumption(failed_idx) = fail
                            && !tried_implications.contains(&failed_idx)
                            && let Some(Proposition::Implication { conclusion, .. }) =
                                assumption_at(failed_idx)
                            && !matches!(conclusion.as_ref(), Proposition::Falsehood)
                        {
                            let mut candidate = hints.clone();
                            if self.collect_proposition_hints(conclusion, &mut candidate, true, 16)
                            {
                                tried_implications.push(failed_idx);
                                hints = candidate;
                                continue;
                            }
                            tried_implications.push(failed_idx);
                        }
                        let Some(next_index) = next_index else {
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
                        let Some(next_arms) = assumption_at(next_index)
                            .and_then(|proposition| first_conjunctive_disjunction(proposition, 6))
                        else {
                            break;
                        };
                        let mut merged = false;
                        for (arm_index, next_arm) in next_arms.iter().enumerate() {
                            if tried_repair_arms.contains(&(next_index, arm_index)) {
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
                                tried_repair_arms.push((next_index, arm_index));
                                if !committed_disjs.contains(&next_index) {
                                    committed_disjs.push(next_index);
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

pub(super) fn prop_defines_any_value(prop: &Proposition, targets: &[ValueId], depth: u8) -> bool {
    if depth == 0 {
        return false;
    }
    match prop {
        Proposition::Equal(ScalarTerm::Value { id, .. }, _)
        | Proposition::Equal(_, ScalarTerm::Value { id, .. }) => targets.contains(id),
        Proposition::Conjunction(parts) => parts
            .iter()
            .any(|part| prop_defines_any_value(part, targets, depth - 1)),
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::Equal(..)
        | Proposition::LessThan(..)
        | Proposition::LessOrEqual(..)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
        | Proposition::IntegerMathLessOrEqual(..)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::Disjunction(_)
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
        | Proposition::ModelSpecificWritten { .. } => false,
    }
}

pub(super) fn for_each_conjunctive_disjunction<'a>(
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
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::Equal(..)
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
        | Proposition::ModelSpecificWritten { .. } => {}
    }
}

pub(super) fn first_conjunctive_disjunction(
    prop: &Proposition,
    depth: u8,
) -> Option<&[Proposition]> {
    if depth == 0 {
        return None;
    }
    match prop {
        Proposition::Disjunction(arms) => Some(arms),
        Proposition::Conjunction(parts) => parts
            .iter()
            .find_map(|part| first_conjunctive_disjunction(part, depth - 1)),
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::Equal(..)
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
        | Proposition::ModelSpecificWritten { .. } => None,
    }
}

pub(super) fn arm_compatible_with_intervals(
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
            for (left_operand, right_operand) in [(left, right), (right, left)] {
                if let ScalarTerm::Value { id, .. } = left_operand
                    && let Some((_, lit)) = right_operand.integer_value()
                    && let Some(Some(range)) = intervals.get(*id)
                    && !range.contains_integer(lit)
                {
                    return false;
                }
            }
            true
        }
        Proposition::LessThan(left, right) | Proposition::LessOrEqual(left, right) => {
            let strict = matches!(prop, Proposition::LessThan(..));
            if let (
                ScalarTerm::Value {
                    id,
                    scalar_type: ScalarType::Integer(integer),
                },
                Some((lit_ty, lit)),
            ) = (left, right.integer_value())
                && lit_ty == *integer
            {
                let range = intervals
                    .get(*id)
                    .and_then(Option::as_ref)
                    .cloned()
                    .or_else(|| TightRange::carrier(*integer));
                if let Some(range) = range {
                    let lower_bound = match range {
                        TightRange::Unsigned(_, unsigned_low, _) => {
                            semantic_vocabulary::IntegerValue::Unsigned(unsigned_low)
                        }
                        TightRange::Signed(_, signed_low, _) => {
                            semantic_vocabulary::IntegerValue::Signed(signed_low)
                        }
                    };
                    let incompatible = match integer.compare(lower_bound, lit) {
                        Some(Ordering::Greater) => true,
                        Some(Ordering::Equal) => strict,
                        _ => false,
                    };
                    if incompatible {
                        return false;
                    }
                }
            }
            if let (
                Some((lit_ty, lit)),
                ScalarTerm::Value {
                    id,
                    scalar_type: ScalarType::Integer(integer),
                },
            ) = (left.integer_value(), right)
                && lit_ty == *integer
            {
                let range = intervals
                    .get(*id)
                    .and_then(Option::as_ref)
                    .cloned()
                    .or_else(|| TightRange::carrier(*integer));
                if let Some(range) = range {
                    let upper_bound = match range {
                        TightRange::Unsigned(_, _, unsigned_high) => {
                            semantic_vocabulary::IntegerValue::Unsigned(unsigned_high)
                        }
                        TightRange::Signed(_, _, signed_high) => {
                            semantic_vocabulary::IntegerValue::Signed(signed_high)
                        }
                    };
                    let incompatible = match integer.compare(lit, upper_bound) {
                        Some(Ordering::Greater) => true,
                        Some(Ordering::Equal) => strict,
                        _ => false,
                    };
                    if incompatible {
                        return false;
                    }
                }
            }
            true
        }
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
        | Proposition::IntegerMathLessOrEqual(..)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::Disjunction(_)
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
        | Proposition::ModelSpecificWritten { .. } => true,
    }
}

pub(super) fn scalar_type_extremal(value_type: ScalarType, upper: bool) -> Option<ScalarTerm> {
    match value_type {
        ScalarType::UnsizedBoolean | ScalarType::BooleanBits(_) => Some(ScalarTerm::Boolean(upper)),
        ScalarType::Integer(integer) if integer.bits().is_some() => {
            Interval::carrier_endpoint(integer, upper)?.scalar(integer)
        }
        ScalarType::Integer(_) | ScalarType::IeeeFloat(_) | ScalarType::Callable(_) => None,
    }
}
