use super::*;
use crate::source_state::expression::{
    CompletedValueCapture, MatchPattern, TableDestructurePattern, TableMatchArm,
    TableMatchExpression, TableSavedSubject, ValueCaptureOwner,
};

pub(in crate::read) enum ClauseMatchBinding {
    Structural {
        root: PlaceId,
        path: Vec<CanonicalStructuralPathSegment>,
        value_type: ValueType,
    },
    Value(ExpressionHandle),
}

pub(in crate::read) struct ClauseMatchSubject {
    capture: arena::Handle<CompletedValueCapture>,
    owner: SymbolHandle,
    binding: ClauseMatchBinding,
}

enum MatchSubjectKind {
    Sum {
        root: PlaceId,
        path: Vec<CanonicalStructuralPathSegment>,
        record: crate::read::authority::Opened,
    },
    Record {
        record: crate::read::authority::Opened,
    },
    Value(ExpressionHandle),
}

fn negate_conjunction(parts: Vec<Proposition>, id: MachineId) -> Checked<Proposition> {
    if parts.len() == 1 {
        return Ok(negated(parts.into_iter().next().expect("checked len == 1")));
    }
    let mut flattened = Vec::new();
    for part in parts {
        let mut neg = negated(part);
        if let Proposition::Disjunction(inner) = &mut neg {
            flattened.extend(std::mem::take(inner));
        } else {
            flattened.push(neg);
        }
    }
    canonical::disjunction(flattened, id)
}

fn nest_implications(premises: &[Proposition], mut conclusion: Proposition) -> Proposition {
    for premise in premises.iter().rev() {
        if *premise == Proposition::Truth {
            continue;
        }
        conclusion = Proposition::Implication {
            premise: Box::new(premise.clone()),
            conclusion: Box::new(conclusion),
        };
    }
    conclusion
}

impl Program<'_> {
    pub(super) fn contract_match_projection(
        &self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        saved: &TableSavedSubject,
    ) -> Checked<Option<(PlaceId, Vec<ScalarReadProjection>, ValueType)>> {
        let subject = self
            .clause_match_subjects
            .iter()
            .rev()
            .find(|subject| subject.capture == saved.capture && subject.owner == scope.owner);
        let Some(subject) =
            subject.filter(|_| saved.component == language_core::PatternComponent::Fields)
        else {
            return Err(foreign_identity(
                id,
                "match payload outside its selected subject",
            ));
        };
        match &subject.binding {
            ClauseMatchBinding::Structural {
                root,
                path,
                value_type,
            } => Ok(Some((
                *root,
                path.iter().copied().map(Into::into).collect(),
                *value_type,
            ))),
            ClauseMatchBinding::Value(_) => Ok(None),
        }
    }

    pub(in crate::read) fn contract_match_value_subject(
        &self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        saved: &TableSavedSubject,
    ) -> Checked<Option<ExpressionHandle>> {
        let subject = self
            .clause_match_subjects
            .iter()
            .rev()
            .find(|subject| subject.capture == saved.capture && subject.owner == scope.owner);
        let Some(subject) =
            subject.filter(|_| saved.component == language_core::PatternComponent::Fields)
        else {
            return Err(foreign_identity(
                id,
                "match payload outside its selected subject",
            ));
        };
        match &subject.binding {
            ClauseMatchBinding::Value(expression) => Ok(Some(*expression)),
            ClauseMatchBinding::Structural { .. } => Ok(None),
        }
    }

    fn with_enclosing_premises<T>(
        &mut self,
        premises: &[Proposition],
        read: impl FnOnce(&mut Self) -> Checked<T>,
    ) -> Checked<T> {
        let saved = self.enclosing_requires.len();
        self.enclosing_requires.extend(
            premises
                .iter()
                .filter(|premise| **premise != Proposition::Truth)
                .cloned(),
        );
        let result = read(self);
        self.enclosing_requires.truncate(saved);
        result
    }

    /// Lowers any exhaustive `match` expression in a contract (Boolean clause
    /// or operand of a comparison) by distributing `arm_body` over its arms in
    /// first-match order (`patterns.md`). Supports sum cases (including payload
    /// equality tests and guards), record destructuring, scalar/Boolean value
    /// patterns, subject bindings, subjectless matches, and tuple matches.
    pub(super) fn contract_match(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        expression: ExpressionHandle,
        matched: &TableMatchExpression,
        mut arm_body: impl FnMut(&mut Self, ExpressionHandle) -> Checked<Proposition>,
    ) -> Checked<Proposition> {
        let table = &self.typed.expression_table;
        let captures = table.match_captures(*matched);
        let match_source = SourceOrigin::of(table.source_span(expression));
        let arms = table.match_arms(matched.arms);
        if arms.is_empty() {
            return Err(crate::reject(id, match_source, "empty contract match"));
        }

        let mut seen = Vec::with_capacity(captures.len());
        let mut subjects = Vec::with_capacity(captures.len());
        let mut bindings = Vec::with_capacity(captures.len());
        for &capture in captures {
            if seen.contains(&capture) || !table.contains_value_capture(capture) {
                return Err(foreign_identity(id, "match without its contract subject"));
            }
            seen.push(capture);
            let entry = table.value_capture(capture);
            if entry.owner != ValueCaptureOwner::Match || entry.definition != expression {
                return Err(foreign_identity(id, "match without its contract subject"));
            }
            let (kind, binding) = self.classify_contract_match_subject(id, scope, entry.subject)?;
            subjects.push(kind);
            bindings.push(ClauseMatchSubject {
                capture,
                owner: scope.owner,
                binding,
            });
        }

        let mut arm_body = |program: &mut Self, body: ExpressionHandle| -> Checked<Proposition> {
            let (clause, arguments) =
                program.with_clause_arguments(id, |program| arm_body(program, body))?;
            program.form_call_arguments(id, clause, arguments)
        };
        let saved_subjects = self.clause_match_subjects.len();
        self.clause_match_subjects.extend(bindings);
        let result = match subjects.as_slice() {
            [MatchSubjectKind::Sum { root, path, record }] => self.contract_sum_match(
                id,
                scope,
                match_source,
                arms,
                *root,
                path,
                *record,
                &mut arm_body,
            ),
            _ => {
                self.contract_ordered_match(id, scope, match_source, &subjects, arms, &mut arm_body)
            }
        };
        self.clause_match_subjects.truncate(saved_subjects);
        result
    }

    /// Lowers a single-arm unconditional `match` expression (`v -> ...` or
    /// predicate-free record destructuring `Pair { lo, hi } -> ...`) in any
    /// value-term position by binding its subject captures and reading the arm.
    /// Returns `Ok(None)` when the match has multiple arms, a guard, or a
    /// conditional pattern so non-trivial dispatches stay refused as unserved.
    pub(in crate::read) fn unconditional_contract_match_term<T>(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        expression: ExpressionHandle,
        matched: &TableMatchExpression,
        read_arm: impl FnOnce(&mut Self, ExpressionHandle) -> Checked<T>,
    ) -> Checked<Option<T>> {
        let table = &self.typed.expression_table;
        let arms = table.match_arms(matched.arms);
        let [arm] = arms else {
            return Ok(None);
        };
        if arm.guard.is_valid() {
            return Ok(None);
        }
        let captures = table.match_captures(*matched);
        let patterns = table.match_patterns(arm.patterns);
        if patterns.len() != captures.len() {
            return Ok(None);
        }
        let mut seen = Vec::with_capacity(captures.len());
        let mut subjects = Vec::with_capacity(captures.len());
        let mut bindings = Vec::with_capacity(captures.len());
        for &capture in captures {
            if seen.contains(&capture) || !table.contains_value_capture(capture) {
                return Err(foreign_identity(id, "match without its contract subject"));
            }
            seen.push(capture);
            let entry = table.value_capture(capture);
            if entry.owner != ValueCaptureOwner::Match || entry.definition != expression {
                return Err(foreign_identity(id, "match without its contract subject"));
            }
            let (kind, binding) = self.classify_contract_match_subject(id, scope, entry.subject)?;
            subjects.push(kind);
            bindings.push(ClauseMatchSubject {
                capture,
                owner: scope.owner,
                binding,
            });
        }
        let arm_origin = SourceOrigin::of(arm.source_span);
        for (subject, &pattern) in subjects.iter().zip(patterns.iter()) {
            match (subject, pattern) {
                (_, MatchPattern::Wildcard) => {}
                (MatchSubjectKind::Record { record }, MatchPattern::Destructure(destructure))
                    if !self.has_pattern_predicate(&destructure) =>
                {
                    self.check_record_pattern(id, *record, &destructure, arm_origin)?;
                }
                _ => return Ok(None),
            }
        }
        let saved_subjects = self.clause_match_subjects.len();
        self.clause_match_subjects.extend(bindings);
        let result = read_arm(self, arm.value);
        self.clause_match_subjects.truncate(saved_subjects);
        result.map(Some)
    }

    fn classify_contract_match_subject(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        subject: ExpressionHandle,
    ) -> Checked<(MatchSubjectKind, ClauseMatchBinding)> {
        if let Some((root, path, value_type)) = self.projected(id, scope, subject)?
            && let Some(record) = self.opened(id, Some(value_type), Access::Read)?
        {
            let shape = &self.data_type(id, record.record())?.shape;
            if matches!(shape, StorageShape::Sum(cases) if !cases.is_empty()) {
                return Ok((
                    MatchSubjectKind::Sum {
                        root,
                        path: path.clone(),
                        record,
                    },
                    ClauseMatchBinding::Structural {
                        root,
                        path,
                        value_type,
                    },
                ));
            }
            if matches!(shape, StorageShape::Record(_)) {
                return Ok((
                    MatchSubjectKind::Record { record },
                    ClauseMatchBinding::Structural {
                        root,
                        path,
                        value_type,
                    },
                ));
            }
        }
        Ok((
            MatchSubjectKind::Value(subject),
            ClauseMatchBinding::Value(subject),
        ))
    }

    /// Reads a sum-case destructuring pattern: validates its case and payload
    /// roster, checks Stage 03's `tag && predicate` condition identity, and
    /// returns the extra predicate (payload equality tests and pattern guard)
    /// read under `premises` (which already include `membership`).
    #[allow(clippy::too_many_arguments)]
    fn read_sum_destructure_extra(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        record: crate::read::authority::Opened,
        pattern: &TableDestructurePattern,
        membership: &Proposition,
        premises: &[Proposition],
    ) -> Checked<Proposition> {
        let table = &self.typed.expression_table;
        let ExpressionNode::Binary(cond_bin) = table.expression(pattern.condition) else {
            return Err(foreign_identity(
                id,
                "contract match whose arm condition differs from its case",
            ));
        };
        if cond_bin.operator != BinaryOperator::And
            || self.clause(id, scope, cond_bin.left)? != *membership
        {
            return Err(foreign_identity(
                id,
                "contract match whose arm condition differs from its case",
            ));
        }
        let extra =
            self.with_enclosing_premises(premises, |p| p.clause(id, scope, cond_bin.right))?;
        if !self.has_pattern_predicate(pattern) && extra != Proposition::Truth {
            return Err(foreign_identity(
                id,
                "contract match whose arm condition differs from its case",
            ));
        }
        let _ = record;
        Ok(extra)
    }

    #[allow(clippy::too_many_arguments)]
    fn contract_sum_match(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        match_source: SourceOrigin,
        arms: &[TableMatchArm],
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        record: crate::read::authority::Opened,
        arm_body: &mut impl FnMut(&mut Self, ExpressionHandle) -> Checked<Proposition>,
    ) -> Checked<Proposition> {
        struct CaseFailureLists {
            case_count: usize,
            head: Vec<u32>,
            tail: Vec<u32>,
            props: Vec<Proposition>,
            next: Vec<u32>,
        }
        impl CaseFailureLists {
            fn new(case_count: usize) -> Self {
                Self {
                    case_count,
                    head: Vec::new(),
                    tail: Vec::new(),
                    props: Vec::new(),
                    next: Vec::new(),
                }
            }
            fn push(&mut self, case_index: usize, prop: Proposition) {
                if self.head.is_empty() {
                    self.head.resize(self.case_count, 0);
                    self.tail.resize(self.case_count, 0);
                }
                let node_id = (self.props.len() + 1) as u32;
                self.props.push(prop);
                self.next.push(0);
                let prev_tail = self.tail[case_index];
                if prev_tail == 0 {
                    self.head[case_index] = node_id;
                } else {
                    self.next[(prev_tail - 1) as usize] = node_id;
                }
                self.tail[case_index] = node_id;
            }
            fn extend_into(&self, case_index: usize, destination: &mut Vec<Proposition>) {
                if self.head.is_empty() {
                    return;
                }
                let mut cursor = self.head[case_index];
                while cursor != 0 {
                    let slot = (cursor - 1) as usize;
                    destination.push(self.props[slot].clone());
                    cursor = self.next[slot];
                }
            }
        }
        let table = &self.typed.expression_table;
        let case_count = self.data_type(id, record.record())?.cases().len();
        let mut covered = vec![false; case_count];
        let mut case_failures = CaseFailureLists::new(case_count);
        let mut clauses = Vec::new();

        for arm in arms {
            let arm_origin = SourceOrigin::of(arm.source_span);
            let pattern = match table.match_patterns(arm.patterns) {
                [] => MatchPattern::Wildcard,
                [pattern] => *pattern,
                _ => {
                    return Err(foreign_identity(
                        id,
                        "match row has the wrong number of components",
                    ));
                }
            };
            match pattern {
                MatchPattern::Wildcard => {
                    let mut matched_any = false;
                    for (case, is_covered) in covered.iter_mut().enumerate() {
                        if *is_covered {
                            continue;
                        }
                        matched_any = true;
                        let membership = Proposition::StructuralCaseMembership {
                            subject: StructuralCaseSubject::new(root, path.to_vec()),
                            case: self.data_type(id, record.record())?.cases()[case].id,
                        };
                        let mut premises = vec![membership];
                        case_failures.extend_into(case, &mut premises);
                        if arm.guard.is_valid() {
                            let guard = self.with_enclosing_premises(&premises, |p| {
                                p.clause(id, scope, arm.guard)
                            })?;
                            if guard != Proposition::Truth {
                                premises.push(guard.clone());
                                case_failures.push(case, negated(guard));
                            } else {
                                *is_covered = true;
                            }
                        } else {
                            *is_covered = true;
                        }
                        let conclusion =
                            self.with_enclosing_premises(&premises, |p| arm_body(p, arm.value))?;
                        clauses.push(nest_implications(&premises, conclusion));
                    }
                    if !matched_any {
                        let dead = [Proposition::Falsehood];
                        if arm.guard.is_valid() {
                            let _ = self.with_enclosing_premises(&dead, |p| {
                                p.clause(id, scope, arm.guard)
                            })?;
                        }
                        let _ = self.with_enclosing_premises(&dead, |p| arm_body(p, arm.value))?;
                    }
                }
                MatchPattern::Destructure(pattern) => {
                    let case = self.case_pattern(id, record, &pattern, arm_origin)?;
                    let membership = Proposition::StructuralCaseMembership {
                        subject: StructuralCaseSubject::new(root, path.to_vec()),
                        case: self.data_type(id, record.record())?.cases()[case].id,
                    };
                    let mut premises = Vec::new();
                    if covered[case] {
                        premises.push(Proposition::Falsehood);
                    }
                    premises.push(membership.clone());
                    case_failures.extend_into(case, &mut premises);
                    let pattern_extra = self.read_sum_destructure_extra(
                        id,
                        scope,
                        record,
                        &pattern,
                        &membership,
                        &premises,
                    )?;
                    let mut extra_parts = Vec::new();
                    if pattern_extra != Proposition::Truth {
                        premises.push(pattern_extra.clone());
                        extra_parts.push(pattern_extra);
                    }
                    if arm.guard.is_valid() {
                        let guard = self.with_enclosing_premises(&premises, |p| {
                            p.clause(id, scope, arm.guard)
                        })?;
                        if guard != Proposition::Truth {
                            premises.push(guard.clone());
                            extra_parts.push(guard);
                        }
                    }
                    let conclusion =
                        self.with_enclosing_premises(&premises, |p| arm_body(p, arm.value))?;
                    if !covered[case] {
                        clauses.push(nest_implications(&premises, conclusion));
                        if extra_parts.is_empty() {
                            covered[case] = true;
                        } else {
                            case_failures.push(case, negate_conjunction(extra_parts, id)?);
                        }
                    }
                }
                MatchPattern::Value(pattern_expr) => {
                    let Some(case_sym) = self.named_case(pattern_expr) else {
                        return Err(crate::reject(
                            id,
                            arm_origin,
                            "match pattern does not name a case of its sum subject",
                        ));
                    };
                    let case = self.case_position(id, record, case_sym)?;
                    if !self.source(id, record.record())?.cases[case].1.is_empty() {
                        return Err(crate::reject(
                            id,
                            arm_origin,
                            "case pattern requires its payload fields",
                        ));
                    }
                    let membership = Proposition::StructuralCaseMembership {
                        subject: StructuralCaseSubject::new(root, path.to_vec()),
                        case: self.data_type(id, record.record())?.cases()[case].id,
                    };
                    let mut premises = Vec::new();
                    if covered[case] {
                        premises.push(Proposition::Falsehood);
                    }
                    premises.push(membership);
                    case_failures.extend_into(case, &mut premises);
                    let mut extra_parts = Vec::new();
                    if arm.guard.is_valid() {
                        let guard = self.with_enclosing_premises(&premises, |p| {
                            p.clause(id, scope, arm.guard)
                        })?;
                        if guard != Proposition::Truth {
                            premises.push(guard.clone());
                            extra_parts.push(guard);
                        }
                    }
                    let conclusion =
                        self.with_enclosing_premises(&premises, |p| arm_body(p, arm.value))?;
                    if !covered[case] {
                        clauses.push(nest_implications(&premises, conclusion));
                        if extra_parts.is_empty() {
                            covered[case] = true;
                        } else {
                            case_failures.push(case, negate_conjunction(extra_parts, id)?);
                        }
                    }
                }
            }
        }
        if covered.contains(&false) {
            return Err(crate::reject(
                id,
                match_source,
                "contract match must be exhaustive",
            ));
        }
        canonical::conjunction(clauses, id)
    }

    fn contract_ordered_match(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        match_source: SourceOrigin,
        subjects: &[MatchSubjectKind],
        arms: &[TableMatchArm],
        arm_body: &mut impl FnMut(&mut Self, ExpressionHandle) -> Checked<Proposition>,
    ) -> Checked<Proposition> {
        let table = &self.typed.expression_table;
        let mut prior_failures: Vec<Proposition> = Vec::new();
        let mut clauses: Vec<Proposition> = Vec::with_capacity(arms.len());
        let mut exhaustive = false;
        let mut unconditional_reached = false;
        let mut covered_true = false;
        let mut covered_false = false;

        for arm in arms {
            let arm_origin = SourceOrigin::of(arm.source_span);
            let patterns = table.match_patterns(arm.patterns);
            if !patterns.is_empty() && patterns.len() != subjects.len() {
                return Err(foreign_identity(
                    id,
                    "match row has the wrong number of components",
                ));
            }
            let mut premises = Vec::new();
            if unconditional_reached {
                premises.push(Proposition::Falsehood);
            }
            premises.extend(prior_failures.iter().cloned());
            let mut extra_parts = Vec::new();
            let mut single_bool_tag = None;

            for (subject, pattern) in subjects.iter().zip(patterns.iter()) {
                let bool_tag = self.read_component_pattern(
                    id,
                    scope,
                    subject,
                    *pattern,
                    arm_origin,
                    &mut premises,
                    &mut extra_parts,
                )?;
                if subjects.len() == 1 {
                    single_bool_tag = bool_tag;
                }
            }
            if arm.guard.is_valid() {
                let guard =
                    self.with_enclosing_premises(&premises, |p| p.clause(id, scope, arm.guard))?;
                if guard != Proposition::Truth {
                    premises.push(guard.clone());
                    extra_parts.push(guard);
                }
            } else if let Some(expected) = single_bool_tag {
                if expected {
                    covered_true = true;
                } else {
                    covered_false = true;
                }
            }
            if extra_parts.is_empty() || (covered_true && covered_false) {
                exhaustive = true;
            }
            let conclusion = self.with_enclosing_premises(&premises, |p| arm_body(p, arm.value))?;
            if !unconditional_reached {
                clauses.push(nest_implications(&premises, conclusion));
                if extra_parts.is_empty() {
                    unconditional_reached = true;
                } else {
                    prior_failures.push(negate_conjunction(extra_parts, id)?);
                }
            }
        }
        if !exhaustive {
            return Err(crate::reject(
                id,
                match_source,
                "contract match must be exhaustive",
            ));
        }
        canonical::conjunction(clauses, id)
    }

    #[allow(clippy::too_many_arguments)]
    fn read_component_pattern(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        subject: &MatchSubjectKind,
        pattern: MatchPattern,
        arm_origin: SourceOrigin,
        premises: &mut Vec<Proposition>,
        extra_parts: &mut Vec<Proposition>,
    ) -> Checked<Option<bool>> {
        let table = &self.typed.expression_table;
        match (subject, pattern) {
            (_, MatchPattern::Wildcard) => Ok(None),
            (MatchSubjectKind::Sum { root, path, record }, MatchPattern::Destructure(pattern)) => {
                let case = self.case_pattern(id, *record, &pattern, arm_origin)?;
                let membership = Proposition::StructuralCaseMembership {
                    subject: StructuralCaseSubject::new(*root, path.clone()),
                    case: self.data_type(id, record.record())?.cases()[case].id,
                };
                premises.push(membership.clone());
                extra_parts.push(membership.clone());
                let extra = self.read_sum_destructure_extra(
                    id,
                    scope,
                    *record,
                    &pattern,
                    &membership,
                    premises,
                )?;
                if extra != Proposition::Truth {
                    premises.push(extra.clone());
                    extra_parts.push(extra);
                }
                Ok(None)
            }
            (MatchSubjectKind::Sum { root, path, record }, MatchPattern::Value(pattern_expr)) => {
                let Some(case_sym) = self.named_case(pattern_expr) else {
                    return Err(crate::reject(
                        id,
                        arm_origin,
                        "match pattern does not name a case of its sum subject",
                    ));
                };
                let case = self.case_position(id, *record, case_sym)?;
                if !self.source(id, record.record())?.cases[case].1.is_empty() {
                    return Err(crate::reject(
                        id,
                        arm_origin,
                        "case pattern requires its payload fields",
                    ));
                }
                let membership = Proposition::StructuralCaseMembership {
                    subject: StructuralCaseSubject::new(*root, path.clone()),
                    case: self.data_type(id, record.record())?.cases()[case].id,
                };
                premises.push(membership.clone());
                extra_parts.push(membership);
                Ok(None)
            }
            (MatchSubjectKind::Record { record }, MatchPattern::Destructure(pattern)) => {
                self.check_record_pattern(id, *record, &pattern, arm_origin)?;
                let extra = self.with_enclosing_premises(premises, |p| {
                    p.clause(id, scope, pattern.condition)
                })?;
                if !self.has_pattern_predicate(&pattern) && extra != Proposition::Truth {
                    return Err(foreign_identity(
                        id,
                        "contract record match whose arm condition is not true",
                    ));
                }
                if extra != Proposition::Truth {
                    premises.push(extra.clone());
                    extra_parts.push(extra);
                }
                Ok(None)
            }
            (MatchSubjectKind::Record { .. }, MatchPattern::Value(_)) => Err(crate::reject(
                id,
                arm_origin,
                "value pattern on a record subject",
            )),
            (MatchSubjectKind::Value(subject_expr), MatchPattern::Value(pattern_expr)) => {
                if let ExpressionNode::Boolean(expected) = table.expression(pattern_expr) {
                    let subject_clause = self.clause(id, scope, *subject_expr)?;
                    let cond = if *expected {
                        subject_clause
                    } else {
                        negated(subject_clause)
                    };
                    premises.push(cond.clone());
                    extra_parts.push(cond);
                    return Ok(Some(*expected));
                }
                let mut operands = [None, None];
                let cond = self.read_comparison_clause(
                    id,
                    scope,
                    BinaryOperator::Equal,
                    *subject_expr,
                    pattern_expr,
                    SourceOrigin::of(table.source_span(pattern_expr)),
                    &mut operands,
                )?;
                if cond != Proposition::Truth {
                    premises.push(cond.clone());
                    extra_parts.push(cond);
                }
                Ok(None)
            }
            (MatchSubjectKind::Value(_), MatchPattern::Destructure(pattern))
                if self.names_domain(&pattern) =>
            {
                if !pattern.proof_selectors.is_empty() {
                    return Err(refuse_at(
                        id,
                        Unserved::Transition("pattern with proof selectors"),
                    ));
                }
                if !table.match_fields(pattern.fields).is_empty() {
                    return Err(crate::reject(
                        id,
                        arm_origin,
                        "destructuring pattern on a scalar subject",
                    ));
                }
                if !pattern.condition.is_valid() {
                    return Err(foreign_identity(
                        id,
                        "scalar domain pattern without a membership condition",
                    ));
                }
                let cond = self.with_enclosing_premises(premises, |p| {
                    p.clause(id, scope, pattern.condition)
                })?;
                if cond != Proposition::Truth {
                    premises.push(cond.clone());
                    extra_parts.push(cond);
                }
                Ok(None)
            }
            (MatchSubjectKind::Value(_), MatchPattern::Destructure(_)) => Err(crate::reject(
                id,
                arm_origin,
                "destructuring pattern on a scalar subject",
            )),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::body::{CaseType, RecordField, RecordType};
    use crate::read::places::RecordSource;
    use crate::source_state::TypedTrees;
    use crate::source_state::expression::{
        TableBinaryExpression, TableDestructurePattern, TableMatchArm, TableNamePath,
    };
    use crate::source_state::name::Identifier;
    use crate::source_symbols::SymbolTableBuilder;
    use semantic_vocabulary::{
        ByteSequencePredicateSet, IntegerSign, IntegerType, StructuralCaseId, StructuralFieldId,
        StructuralTypeId,
    };
    use symbols::{SymbolKind, SymbolNameRef};
    use terminal_check_tables::RefusalReason::{ForeignIdentity, Violation};

    fn sum_fixture() -> (
        TypedTrees,
        SymbolHandle,
        SymbolHandle,
        SymbolHandle,
        SymbolHandle,
        SymbolHandle,
        ExpressionHandle,
    ) {
        let mut symbols = SymbolTableBuilder::default();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let mut top = symbols
            .insert_children(
                root,
                [
                    (SymbolKind::State, SymbolNameRef::Static("m")),
                    (SymbolKind::Data, SymbolNameRef::Static("Choice")),
                ],
            )
            .handles();
        let owner = top.next().unwrap();
        let data_sym = top.next().unwrap();
        let mut cases = symbols
            .insert_children(
                data_sym,
                [
                    (SymbolKind::Variant, SymbolNameRef::Static("A")),
                    (SymbolKind::Variant, SymbolNameRef::Static("B")),
                ],
            )
            .handles();
        let case_a = cases.next().unwrap();
        let case_b = cases.next().unwrap();
        let param = symbols
            .insert_children(owner, [(SymbolKind::Parameter, SymbolNameRef::Static("x"))])
            .handles()
            .next()
            .unwrap();

        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let mut members = arena::HandleSpan::empty();
        typed
            .expression_table
            .push_name_path_member(&mut members, Identifier::generated("x"));
        let subject_expr = typed
            .expression_table
            .insert(ExpressionNode::Name(TableNamePath {
                members,
                symbol: param,
                ..TableNamePath::default()
            }));
        (typed, owner, data_sym, case_a, case_b, param, subject_expr)
    }

    fn install_sum(
        program: &mut Program<'_>,
        data_sym: SymbolHandle,
        case_a: SymbolHandle,
        case_b: SymbolHandle,
    ) -> StructuralTypeId {
        let u32_ty = ValueType::plain(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
        ));
        let record = RecordType {
            multiplicity: terminal_psi::StructuralMultiplicity::Affine,
            cleanup: None,
            identity: String::from("Choice"),
            shape: StorageShape::Sum(vec![
                CaseType {
                    id: StructuralCaseId::new(1).unwrap(),
                    identity: String::from("A"),
                    fields: vec![RecordField {
                        id: StructuralFieldId::new(1).unwrap(),
                        identity: String::from("v"),
                        value_type: u32_ty,
                        byte_predicates: ByteSequencePredicateSet::EMPTY,
                    }],
                },
                CaseType {
                    id: StructuralCaseId::new(2).unwrap(),
                    identity: String::from("B"),
                    fields: Vec::new(),
                },
            ]),
            requires: Vec::new(),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: Vec::new(),
        };
        program.push_record_row(
            record,
            RecordSource {
                declaration: data_sym,
                cases: vec![
                    (case_a, vec![SymbolHandle::from_arena_index(99)]),
                    (case_b, Vec::new()),
                ],
                ..Default::default()
            },
        )
    }

    #[test]
    fn contract_match_projection_reports_missing_subject_or_wrong_component_as_foreign_identity() {
        let typed = TypedTrees::default();
        let mut program = Program::new(&typed, false);
        let id = MachineId::new(1).unwrap();
        let owner = SymbolHandle::from_arena_index(2);
        let capture = arena::Handle::from_arena_index(1);
        let scope = ClauseScope {
            slots: &[],
            values: &[],
            bound: &[],
            owner,
            result: ResultTerm::Absent("unused"),
            subject: None,
            formal_fields: false,
            logical: None,
        };

        let missing = program
            .contract_match_projection(
                id,
                &scope,
                &TableSavedSubject {
                    capture,
                    component: language_core::PatternComponent::Fields,
                    pattern_head: ExpressionHandle::invalid(),
                },
            )
            .unwrap_err();
        assert_eq!(missing.reason, ForeignIdentity);

        program.clause_match_subjects.push(ClauseMatchSubject {
            capture,
            owner,
            binding: ClauseMatchBinding::Structural {
                root: PlaceId::new(1).unwrap(),
                path: Vec::new(),
                value_type: ValueType::record(StructuralTypeId::new(1).unwrap()),
            },
        });
        let wrong_component = program
            .contract_match_projection(
                id,
                &scope,
                &TableSavedSubject {
                    capture,
                    component: language_core::PatternComponent::Case,
                    pattern_head: ExpressionHandle::invalid(),
                },
            )
            .unwrap_err();
        assert_eq!(wrong_component.reason, ForeignIdentity);
    }

    #[test]
    fn contract_match_lowers_first_match_arms_and_classifies_handoff_defects() {
        let (mut typed, owner, data_sym, case_a, case_b, param, subject_expr) = sum_fixture();
        let capture_ok = typed.expression_table.insert_match_subject(subject_expr);
        let captures_ok = typed.expression_table.insert_match_captures([capture_ok]);
        let true_expr = typed.expression_table.insert(ExpressionNode::Boolean(true));
        let false_expr = typed
            .expression_table
            .insert(ExpressionNode::Boolean(false));

        // Positive: single wildcard arm covers both cases cleanly.
        let wild_pat = typed
            .expression_table
            .insert_match_patterns([MatchPattern::Wildcard]);
        let arms_ok = typed.expression_table.insert_match_arms([TableMatchArm {
            patterns: wild_pat,
            guard: ExpressionHandle::invalid(),
            value: true_expr,
            source_span: Default::default(),
        }]);
        let match_ok = TableMatchExpression {
            subjects: captures_ok,
            arms: arms_ok,
        };
        let match_ok_expr = typed
            .expression_table
            .insert(ExpressionNode::Match(match_ok));

        // First-match semantics: trailing unreachable wildcard after an earlier
        // wildcard is skipped rather than emitting a conflicting obligation.
        let capture_dup = typed.expression_table.insert_match_subject(subject_expr);
        let captures_dup = typed.expression_table.insert_match_captures([capture_dup]);
        let arms_dup = typed.expression_table.insert_match_arms([
            TableMatchArm {
                patterns: wild_pat,
                guard: ExpressionHandle::invalid(),
                value: true_expr,
                source_span: Default::default(),
            },
            TableMatchArm {
                patterns: wild_pat,
                guard: ExpressionHandle::invalid(),
                value: false_expr,
                source_span: Default::default(),
            },
        ]);
        let match_dup = TableMatchExpression {
            subjects: captures_dup,
            arms: arms_dup,
        };
        let match_dup_expr = typed
            .expression_table
            .insert(ExpressionNode::Match(match_dup));

        // Stale capture handle -> ForeignIdentity.
        let stale_captures = typed
            .expression_table
            .insert_match_captures([arena::Handle::from_arena_index(999)]);
        let match_stale = TableMatchExpression {
            subjects: stale_captures,
            arms: arms_ok,
        };

        // Missing case -> Violation (non-exhaustive).
        let mut case_b_members = arena::HandleSpan::empty();
        typed
            .expression_table
            .push_name_path_member(&mut case_b_members, Identifier::generated("Choice"));
        typed
            .expression_table
            .push_name_path_member(&mut case_b_members, Identifier::generated("B"));
        let head_b = typed
            .expression_table
            .insert(ExpressionNode::Name(TableNamePath {
                members: case_b_members,
                symbol: case_b,
                ..TableNamePath::default()
            }));
        let saved_b =
            typed
                .expression_table
                .insert(ExpressionNode::SavedSubject(TableSavedSubject {
                    component: language_core::PatternComponent::Fields,
                    capture: capture_ok,
                    pattern_head: head_b,
                }));
        let tag_b = typed
            .expression_table
            .insert(ExpressionNode::Binary(TableBinaryExpression {
                left: saved_b,
                operator: BinaryOperator::CaseMembership,
                right: head_b,
                policy: numerics::arithmetic::ArithmeticDomain::Exact,
                policy_operands: None,
                negation: false,
            }));
        let cond_b = typed
            .expression_table
            .insert(ExpressionNode::Binary(TableBinaryExpression {
                left: tag_b,
                operator: BinaryOperator::And,
                right: true_expr,
                policy: numerics::arithmetic::ArithmeticDomain::Exact,
                policy_operands: None,
                negation: false,
            }));
        let partial_pat =
            typed
                .expression_table
                .insert_match_patterns([MatchPattern::Destructure(TableDestructurePattern {
                    head: head_b,
                    guard: ExpressionHandle::invalid(),
                    condition: cond_b,
                    ..Default::default()
                })]);
        let match_partial = TableMatchExpression {
            subjects: captures_ok,
            arms: typed.expression_table.insert_match_arms([TableMatchArm {
                patterns: partial_pat,
                guard: ExpressionHandle::invalid(),
                value: true_expr,
                source_span: Default::default(),
            }]),
        };

        // Tampered pattern.condition -> ForeignIdentity.
        let bad_cond =
            typed
                .expression_table
                .insert(ExpressionNode::Binary(TableBinaryExpression {
                    left: true_expr,
                    operator: BinaryOperator::And,
                    right: false_expr,
                    policy: numerics::arithmetic::ArithmeticDomain::Exact,
                    policy_operands: None,
                    negation: false,
                }));
        let tampered_pat =
            typed
                .expression_table
                .insert_match_patterns([MatchPattern::Destructure(TableDestructurePattern {
                    head: head_b,
                    guard: ExpressionHandle::invalid(),
                    condition: bad_cond,
                    ..Default::default()
                })]);
        let match_tampered = TableMatchExpression {
            subjects: captures_ok,
            arms: typed.expression_table.insert_match_arms([TableMatchArm {
                patterns: tampered_pat,
                guard: ExpressionHandle::invalid(),
                value: true_expr,
                source_span: Default::default(),
            }]),
        };

        let id = MachineId::new(1).unwrap();
        let mut program = Program::new(&typed, false);
        let sum_ty = install_sum(&mut program, data_sym, case_a, case_b);
        let slots = [Slot {
            symbol: param,
            value_type: ValueType::record(sum_ty),
            assignable: false,
            homed: false,
            erased: false,
            borrowed: None,
            borrowed_regions: crate::body::Regions::NONE,
        }];
        let scope = ClauseScope {
            slots: &slots,
            values: &[None],
            bound: &[],
            owner,
            result: ResultTerm::Absent("unused"),
            subject: None,
            formal_fields: true,
            logical: None,
        };

        let prop = program
            .contract_match(id, &scope, match_ok_expr, &match_ok, |program, arm| {
                program.clause(id, &scope, arm)
            })
            .expect("wildcard arm lowers over all uncovered cases");
        assert!(matches!(&prop, Proposition::Conjunction(parts) if parts.len() == 2));

        let dup_prop = program
            .contract_match(id, &scope, match_dup_expr, &match_dup, |program, arm| {
                program.clause(id, &scope, arm)
            })
            .expect("trailing unreachable wildcard arm is skipped in first-match order");
        assert_eq!(dup_prop, prop);

        let stale = program
            .contract_match(id, &scope, match_ok_expr, &match_stale, |program, arm| {
                program.clause(id, &scope, arm)
            })
            .unwrap_err();
        assert_eq!(stale.reason, ForeignIdentity);

        // Passing `match_dup_expr` with `match_ok` whose capture points to `match_ok_expr`.
        let wrong_def = program
            .contract_match(id, &scope, match_dup_expr, &match_ok, |program, arm| {
                program.clause(id, &scope, arm)
            })
            .unwrap_err();
        assert_eq!(wrong_def.reason, ForeignIdentity);

        let partial = program
            .contract_match(id, &scope, match_ok_expr, &match_partial, |program, arm| {
                program.clause(id, &scope, arm)
            })
            .unwrap_err();
        assert_eq!(partial.reason, Violation);

        let tampered = program
            .contract_match(
                id,
                &scope,
                match_ok_expr,
                &match_tampered,
                |program, arm| program.clause(id, &scope, arm),
            )
            .unwrap_err();
        assert_eq!(tampered.reason, ForeignIdentity);
    }
}
