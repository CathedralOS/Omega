//! Read ordered pattern rows over completed subjects. Each component reads its
//! own capture, and its bindings are available to its row guard and result.

use crate::body::{CaseSelector, Expression, ExpressionKind, Qualification, Selector, ValueType};
use crate::publication::identity as foreign;
use crate::read::authority::Access;
use crate::read::expressions::binary_expression;
use crate::read::{Program, Slot, refuse_at};
use crate::source_state::expression::{BinaryOperator, ExpressionHandle};
use crate::{SourceOrigin, Unserved, reject};
use semantic_vocabulary::{MachineId, ScalarType};
use terminal_check_tables::Checked;

impl Program<'_> {
    pub(in crate::read) fn match_expression(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        expression: ExpressionHandle,
        matched: &crate::source_state::expression::TableMatchExpression,
        expected: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        use crate::source_state::expression::ValueCaptureOwner;

        let table = &self.typed.expression_table;
        let captures = table.match_captures(*matched);
        let mut subjects = Vec::with_capacity(captures.len());
        let mut seen = Vec::with_capacity(captures.len());
        for &capture in captures {
            if seen.contains(&capture)
                || !table.contains_value_capture(capture)
                || table.value_capture(capture).owner != ValueCaptureOwner::Match
                || table.value_capture(capture).definition != expression
            {
                return Err(foreign(
                    id,
                    "match without its exact completed subject capture",
                ));
            }
            seen.push(capture);
            let authored = table.value_capture(capture).subject;
            let value = self.expression(id, slots, authored, None)?;
            let saved = Expression {
                call_context: None,
                kind: ExpressionKind::SavedSubject(capture),
                result: value.result,
                source: value.source,
            };
            subjects.push(MatchSubject {
                authored,
                capture,
                value,
                saved,
            });
        }
        let outer = self.captures.len();
        self.captures.extend(
            subjects
                .iter()
                .map(|subject| (subject.capture, subject.value.clone())),
        );
        let rows = table.match_arms(matched.arms);
        let read = self.read_match_rows(id, slots, subjects, rows, expected, source);
        self.captures.truncate(outer);
        read
    }

    fn read_match_rows(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        subjects: Vec<MatchSubject>,
        rows: &[crate::source_state::expression::TableMatchArm],
        expected: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        let table = &self.typed.expression_table;
        let boolean = ValueType::plain(ScalarType::Boolean);
        // A single subject can dispatch directly by tag or scalar literal.
        // Multiple subjects and guarded wildcards use ordered predicates over
        // completed captures, including the case fact needed to read a payload.
        let mut direct = subjects.len() == 1
            && rows
                .iter()
                .all(|row| match table.match_patterns(row.patterns) {
                    [crate::source_state::expression::MatchPattern::Destructure(pattern)] => {
                        !self.names_domain(pattern)
                    }
                    _ => !row.guard.is_valid(),
                });
        let mut arms: Vec<(Selector, Expression)> = Vec::new();
        let mut default = None;
        let mut result = ArmsDeliver::expected(expected);
        let mut wildcard = None;
        let mut full_cases = FullCaseTable::default();
        for row in rows {
            let patterns = table.match_patterns(row.patterns);
            if !patterns.is_empty() && patterns.len() != subjects.len() {
                return Err(foreign(id, "match row has the wrong number of components"));
            }
            let at = SourceOrigin::of(row.source_span);
            let mut selected = None;
            let mut condition = None;
            let mut excluded = None;
            for (subject, &pattern) in subjects.iter().zip(patterns) {
                if excluded.is_some() {
                    if let crate::source_state::expression::MatchPattern::Destructure(destructure) =
                        pattern
                        && destructure.condition.is_valid()
                    {
                        let owner = self.machine_symbol(id)?;
                        self.completed_operators
                            .record_vacuous(owner, destructure.condition);
                    }
                    continue;
                }
                let selector = match self.match_component(id, slots, subject, pattern, at)? {
                    MatchComponent::Wildcard => continue,
                    MatchComponent::Excluded(reason) => {
                        excluded = Some(reason);
                        continue;
                    }
                    MatchComponent::Selected(selector) => selector,
                };
                if direct {
                    selected = Some(selector);
                } else {
                    let predicate = match selector {
                        Selector::Value(value) => match (subject.saved.result, value.result) {
                            (
                                Some(ValueType::Scalar(
                                    ScalarType::IeeeFloat(left),
                                    Qualification::NONE,
                                )),
                                Some(ValueType::Scalar(
                                    ScalarType::IeeeFloat(right),
                                    Qualification::NONE,
                                )),
                            ) if left == right => Expression {
                                call_context: None,
                                kind: ExpressionKind::Strict {
                                    operation: crate::body::Strict::Equal,
                                    policy: None,
                                    left: Box::new(subject.saved.clone()),
                                    right: Box::new(value),
                                },
                                result: Some(boolean),
                                source: at,
                            },
                            _ => binary_expression(
                                id,
                                BinaryOperator::Equal,
                                subject.saved.clone(),
                                value,
                                (false, false),
                                None,
                                at,
                            )?,
                        },
                        Selector::Case(case) => case
                            .condition
                            .map(|test| *test)
                            .unwrap_or_else(|| case_test_of(&subject.saved, case.case, at)),
                        Selector::Guard(test) => test,
                    };
                    condition = Some(append_match_test(id, condition, predicate, at)?);
                }
            }
            if let Some(reason) = excluded {
                let owner = self.machine_symbol(id)?;
                if row.guard.is_valid() {
                    self.completed_operators.record_vacuous(owner, row.guard);
                }
                if row.value.is_valid() {
                    self.completed_operators.record_vacuous(owner, row.value);
                }
                // A carrier-level exclusion lowers through `StructuralCase` +
                // `EliminateEmpty`, which stage 06 proves from `Inhabitation`.
                // A named-domain exclusion leaves the carrier inhabited, so
                // ordered guards (`establish_final_guard`) make stage 06 prove
                // coverage from the subject's named-domain contract instead.
                if direct && reason == CaseExclusion::NamedDomain {
                    direct = false;
                    for (selector, value) in &mut arms {
                        if let Selector::Case(case) = selector {
                            let predicate =
                                case.condition.take().map(|test| *test).unwrap_or_else(|| {
                                    case_test_of(&subjects[0].saved, case.case, value.source)
                                });
                            *selector = Selector::Guard(predicate);
                        }
                    }
                }
                continue;
            }
            if row.guard.is_valid() {
                let guard = self.expression(id, slots, row.guard, Some(boolean))?;
                if !matches!(
                    guard.result,
                    Some(ValueType::Scalar(ScalarType::Boolean, _))
                ) {
                    return Err(reject(
                        id,
                        guard.source,
                        String::from("the condition of an arm of a match must be a `bool`"),
                    ));
                }
                match selected.take() {
                    Some(Selector::Case(mut case)) => {
                        case.condition = Some(Box::new(append_match_test(
                            id,
                            case.condition.map(|v| *v),
                            guard,
                            at,
                        )?));
                        selected = Some(Selector::Case(case));
                    }
                    Some(Selector::Guard(test)) => {
                        condition = Some(append_match_test(id, Some(test), guard, at)?)
                    }
                    None => condition = Some(append_match_test(id, condition, guard, at)?),
                    Some(Selector::Value(_)) => {
                        return Err(foreign(id, "a guarded scalar pattern lost its comparison"));
                    }
                }
            }
            let selector = selected.or_else(|| condition.map(Selector::Guard));
            let value = self.arm_value(id, slots, row.value, &mut result)?;
            self.label_match_row(id, &value, patterns, row.guard);
            let case = selector.as_ref().and_then(Selector::case);
            if let Some(earlier) = wildcard.or_else(|| case.and_then(|index| full_cases.get(index)))
            {
                if let Some(names) = self.machine_names_mut(id) {
                    names.shadowed_patterns.push((row.source_span, earlier));
                }
                continue;
            }
            if let Some(selector) = selector {
                if let Selector::Case(case) = &selector
                    && case.condition.is_none()
                {
                    full_cases.record(case.case, row.source_span);
                }
                arms.push((selector, value));
            } else {
                wildcard = Some(row.source_span);
                default = Some(Box::new(value));
            }
        }
        let Some(result) = result.result() else {
            let message = if subjects.is_empty() {
                "this match has no `_` arm: when every condition is false no arm applies, so add a `_ ->` arm"
            } else {
                "this match has no arms and does not cover every value of its subject"
            };
            return Err(reject(id, source, message.to_owned()));
        };
        let subjects = subjects
            .into_iter()
            .map(|subject| crate::body::MatchOperand {
                capture: subject.capture,
                value: subject.value,
            })
            .collect();
        Ok(Expression {
            call_context: None,
            kind: ExpressionKind::Match {
                subjects,
                arms,
                default,
            },
            result,
            source,
        })
    }

    /// Whether a sum case is statically excluded by the subject's default
    /// domain (`data ... requires`) or an attached named domain (`T in D`).
    /// `data_and_literals.md`, "Case constraints": matching a case whose
    /// type equation contradicts the instance establishes a contradiction.
    pub(in crate::read) fn case_exclusion(
        &mut self,
        id: MachineId,
        subject_type: Option<ValueType>,
        case: usize,
    ) -> Checked<CaseExclusion> {
        let Some(value_type @ ValueType::Record(record, qualification, _)) = subject_type else {
            return Ok(CaseExclusion::Live);
        };
        let Some(self_place) = crate::body::self_place() else {
            return Ok(CaseExclusion::Live);
        };
        let data = self.data_type(id, record)?;
        let Some(case_id) = data.cases().get(case).map(|variant| variant.id) else {
            return Ok(CaseExclusion::Live);
        };
        if terminal_semantics::inhabitation::predicates_exclude_case(
            &data.requires,
            self_place,
            case_id,
        ) {
            return Ok(CaseExclusion::DefaultDomain);
        }
        if !qualification.domains.is_empty() {
            let mut any_predicates = false;
            for domain in qualification.domains.members() {
                if crate::read::has_predicates(self.domain_theory(id, domain)?) {
                    any_predicates = true;
                    break;
                }
            }
            if any_predicates {
                let clauses = self.field_predicates(id, &[], value_type)?;
                if terminal_semantics::inhabitation::predicates_exclude_case(
                    &clauses, self_place, case_id,
                ) {
                    return Ok(CaseExclusion::NamedDomain);
                }
            }
        }
        Ok(CaseExclusion::Live)
    }

    fn match_component(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        subject: &MatchSubject,
        pattern: crate::source_state::expression::MatchPattern,
        at: SourceOrigin,
    ) -> Checked<MatchComponent> {
        use crate::source_state::expression::{MatchPattern, TableDestructurePattern};
        let unserved = |what| refuse_at(id, Unserved::Expression(what));
        if matches!(pattern, MatchPattern::Wildcard) {
            return Ok(MatchComponent::Wildcard);
        }
        if let Some(record) = self.opened(id, subject.value.result, Access::Read)? {
            return match pattern {
                MatchPattern::Value(head) => {
                    if !self.typed.expression_table.expression_is_valid(head) {
                        return Err(foreign(id, "match value pattern has no retained head"));
                    }
                    let case = self.case_pattern(
                        id,
                        record,
                        &TableDestructurePattern {
                            head,
                            ..Default::default()
                        },
                        at,
                    )?;
                    let exclusion = self.case_exclusion(id, subject.value.result, case)?;
                    if exclusion != CaseExclusion::Live {
                        return Ok(MatchComponent::Excluded(exclusion));
                    }
                    Ok(MatchComponent::Selected(Selector::Case(CaseSelector::tag(
                        case,
                    ))))
                }
                MatchPattern::Destructure(pattern)
                    if self.data_type(id, record.record())?.cases().is_empty()
                        || self.names_domain(&pattern) =>
                {
                    Ok(match self.record_arm(id, slots, record, &pattern, at)? {
                        Some(guard) => MatchComponent::Selected(Selector::Guard(guard)),
                        None => MatchComponent::Wildcard,
                    })
                }
                MatchPattern::Destructure(pattern) => {
                    let case = self.case_pattern(id, record, &pattern, at)?;
                    let exclusion = self.case_exclusion(id, subject.value.result, case)?;
                    if exclusion != CaseExclusion::Live {
                        if pattern.condition.is_valid() {
                            let owner = self.machine_symbol(id)?;
                            self.completed_operators
                                .record_vacuous(owner, pattern.condition);
                        }
                        return Ok(MatchComponent::Excluded(exclusion));
                    }
                    Ok(MatchComponent::Selected(Selector::Case(
                        self.case_selector(id, slots, record, &pattern, &subject.saved, at)?,
                    )))
                }
                MatchPattern::Wildcard => Ok(MatchComponent::Wildcard),
            };
        }
        self.require_explicit_operand(id, slots, subject.authored, &subject.value)?;
        if let MatchPattern::Destructure(pattern) = pattern
            && self.names_domain(&pattern)
        {
            return match subject.value.result {
                Some(ValueType::Scalar(ScalarType::Callable(_), _)) => Err(reject(
                    id,
                    at,
                    "cannot match a callable value with a pattern",
                )),
                Some(ValueType::Rigid(_)) => {
                    Err(reject(id, at, "match on a subject of a rigid type"))
                }
                Some(ValueType::Scalar(..)) => {
                    let guard =
                        self.scalar_domain_arm(id, slots, subject.value.result, &pattern, at)?;
                    Ok(MatchComponent::Selected(Selector::Guard(guard)))
                }
                _ => Err(reject(
                    id,
                    at,
                    "match on a subject that is neither data nor scalar",
                )),
            };
        }
        let carrier = match subject.value.result {
            Some(ValueType::Scalar(
                carrier @ (ScalarType::Integer(_) | ScalarType::Boolean | ScalarType::IeeeFloat(_)),
                qualification,
            )) if qualification.domains.is_empty() => carrier,
            Some(ValueType::Scalar(
                ScalarType::Integer(_) | ScalarType::Boolean | ScalarType::IeeeFloat(_),
                _,
            )) => {
                return Err(unserved("match on a subject that carries a domain"));
            }
            Some(ValueType::Scalar(ScalarType::Callable(_), _)) => {
                return Err(reject(
                    id,
                    at,
                    "cannot match a callable value with a pattern",
                ));
            }
            Some(ValueType::Rigid(_)) => {
                return Err(reject(id, at, "match on a subject of a rigid type"));
            }
            _ => {
                return Err(reject(
                    id,
                    at,
                    "match on a subject that is neither data nor scalar",
                ));
            }
        };
        let MatchPattern::Value(head) = pattern else {
            return Err(reject(id, at, "destructuring pattern on a scalar subject"));
        };
        let value = self.expression(id, slots, head, Some(ValueType::plain(carrier)))?;
        if !matches!(
            value.result,
            Some(ValueType::Scalar(found, qualification))
                if found == carrier && qualification.domains.is_empty()
        ) {
            return Err(reject(
                id,
                value.source,
                "scalar match pattern does not match the subject type",
            ));
        }
        Ok(MatchComponent::Selected(Selector::Value(value)))
    }

    /// Each returning arm transfers the destination's exact type, including
    /// its domains and regions. Structural arrival parameters carry those
    /// memberships into the match continuation.
    ///
    /// patterns.md, "Coverage and domain tests": "An intentional Unit
    /// completion is explicit" and "A result-producing context still
    /// requires a compatible result". So every arm of a `match` completes
    /// with Unit, such as a call of a Unit machine or `{}`, or every arm
    /// delivers the one value type; an arm that never returns joins either.
    fn arm_value(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        value: ExpressionHandle,
        result: &mut ArmsDeliver,
    ) -> Checked<Expression> {
        // An earlier arm that produces no value supplies no expected type
        // for a later, returning arm. Its own expression remains unchanged.
        let expected = match *result {
            ArmsDeliver::Expected(value_type) if !self.type_excludes_values(value_type) => {
                Some(self.match_arm_expected(id, value_type, false))
            }
            ArmsDeliver::Inferred(value_type) if !self.type_excludes_values(value_type) => {
                Some(self.match_arm_expected(id, value_type, true))
            }
            _ => None,
        };
        let value = self.expression(id, slots, value, expected)?;
        let value = self.retain_unannotated_mutable_view(id, slots, value)?;
        if value.diverges()
            || value
                .result
                .is_some_and(|value_type| self.type_excludes_values(value_type))
        {
            if let (ArmsDeliver::Unread, Some(value_type)) = (*result, value.result) {
                *result = ArmsDeliver::Inferred(value_type);
            }
            return Ok(value);
        }
        let earlier = match *result {
            ArmsDeliver::Inferred(value_type) if self.type_excludes_values(value_type) => {
                ArmsDeliver::Unread
            }
            ArmsDeliver::Expected(value_type) if self.type_excludes_values(value_type) => {
                ArmsDeliver::Unread
            }
            earlier => earlier,
        };
        let value_type = match value.result {
            // Every returning arm supplies the one result type, policy and
            // domains included; the join's parameter carries that type.
            Some(
                value_type @ (ValueType::Scalar(..) | ValueType::Record(..) | ValueType::Rigid(_)),
            ) => value_type,
            None => {
                if matches!(earlier, ArmsDeliver::Expected(_) | ArmsDeliver::Inferred(_)) {
                    return Err(reject(
                        id,
                        delivered_at(&value),
                        String::from(
                            "this match arm completes with Unit, but the match produces a \
                             value: every arm of a match must deliver the same result",
                        ),
                    ));
                }
                *result = ArmsDeliver::Unit;
                return Ok(value);
            }
        };
        let delivered = match earlier {
            ArmsDeliver::Unread => ArmsDeliver::Inferred(value_type),
            ArmsDeliver::Unit => {
                return Err(reject(
                    id,
                    delivered_at(&value),
                    String::from(
                        "this match arm produces a value, but an earlier arm completes with \
                         Unit: every arm of a match must deliver the same result",
                    ),
                ));
            }
            ArmsDeliver::Expected(earlier) => {
                let Some(joined) = self.join_match_arm_type(id, earlier, value_type, false) else {
                    return Err(self.mistyped(
                        id,
                        delivered_at(&value),
                        crate::read::rejections::Destination::MatchArm,
                        Some(earlier),
                        value.result,
                        "match arm value type",
                    ));
                };
                ArmsDeliver::Expected(joined)
            }
            ArmsDeliver::Inferred(earlier) => {
                let Some(joined) = self.join_match_arm_type(id, earlier, value_type, true) else {
                    return Err(self.mistyped(
                        id,
                        delivered_at(&value),
                        crate::read::rejections::Destination::MatchArm,
                        Some(earlier),
                        value.result,
                        "match arm value type",
                    ));
                };
                ArmsDeliver::Inferred(joined)
            }
        };
        *result = delivered;
        Ok(value)
    }

    /// A `match` arm yielding a mutable view formal with no expected type still
    /// produces an owned child descriptor at the join, not a move out of the
    /// formal's access-free carrier.
    fn retain_unannotated_mutable_view(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        value: Expression,
    ) -> Checked<Expression> {
        let (ExpressionKind::Slot(slot), Some(ValueType::Record(row, _, _))) =
            (&value.kind, value.result)
        else {
            return Ok(value);
        };
        if slots.get(*slot).and_then(|slot| slot.borrowed)
            != Some(language_core::ReferenceAccess::Mutable)
        {
            return Ok(value);
        }
        let needs_owned = matches!(
            self.data_type(id, row)?.shape,
            crate::body::StorageShape::ElementView { access: None, .. }
                | crate::body::StorageShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BorrowedView { access: None }
                )
        );
        if !needs_owned {
            return Ok(value);
        }
        let owner = *terminal_check_tables::row(
            &self.symbols,
            id,
            id,
            terminal_check_tables::Construct::Machine,
        )?;
        let (_, state) = self.declaration(id, owner)?;
        let Some(declared) = self
            .typed
            .declared_binding_type_by_symbol(state, slots[*slot].symbol)
        else {
            return Ok(value);
        };
        let owned = self.local_type(id, declared)?;
        self.retain_view_input(id, slots, value, Some(owned))
    }

    /// How a warning about one value `match` arm names it: its pattern as
    /// authored, or `_`, keyed by the span of the arm's value, which is how
    /// lowering knows the arm when it records the arm as an authored branch
    /// (`MachineNames::arms`). An arm whose value has no authored span is
    /// named "an arm".
    fn label_match_row(
        &mut self,
        id: MachineId,
        value: &Expression,
        patterns: &[crate::source_state::expression::MatchPattern],
        guard: ExpressionHandle,
    ) {
        use crate::source_state::expression::MatchPattern;
        let SourceOrigin::Authored(span) = value.source else {
            return;
        };
        let table = &self.typed.expression_table;
        let parts: Vec<_> = patterns
            .iter()
            .map(|pattern| match pattern {
                MatchPattern::Wildcard => String::from("_"),
                MatchPattern::Value(head) => table.display_name(*head),
                MatchPattern::Destructure(pattern) => table.display_name(pattern.head),
            })
            .collect();
        let label = match parts.as_slice() {
            [] if guard.is_valid() => table.display_name(guard),
            [] => String::from("_"),
            [one] => one.clone(),
            _ => format!("({})", parts.join(", ")),
        };
        if let Some(names) = self.machine_names_mut(id) {
            names.push_arm(span, &format!("the `{label}` arm of a match"));
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::read) enum CaseExclusion {
    Live,
    DefaultDomain,
    NamedDomain,
}

enum MatchComponent {
    Wildcard,
    Selected(Selector),
    Excluded(CaseExclusion),
}

struct MatchSubject {
    authored: ExpressionHandle,
    capture: arena::Handle<crate::source_state::expression::CompletedValueCapture>,
    value: Expression,
    saved: Expression,
}

fn append_match_test(
    id: MachineId,
    prior: Option<Expression>,
    next: Expression,
    at: SourceOrigin,
) -> Checked<Expression> {
    match prior {
        Some(prior) => binary_expression(
            id,
            BinaryOperator::And,
            prior,
            next,
            (false, false),
            None,
            at,
        ),
        None => Ok(next),
    }
}

/// What the arms of a `match` read so far deliver: nothing read yet, Unit,
/// a type pinned by the surrounding context, or a type inferred from earlier
/// arms.
#[derive(Clone, Copy)]
enum ArmsDeliver {
    Unread,
    Unit,
    Expected(ValueType),
    Inferred(ValueType),
}

impl ArmsDeliver {
    fn expected(expected: Option<ValueType>) -> Self {
        expected.map_or(Self::Unread, Self::Expected)
    }

    /// The match's result: `Some(None)` for a Unit match, `None` when no
    /// arm was read.
    fn result(self) -> Option<Option<ValueType>> {
        match self {
            Self::Unread => None,
            Self::Unit => Some(None),
            Self::Expected(value_type) | Self::Inferred(value_type) => Some(Some(value_type)),
        }
    }
}

/// Where an arm delivers its value: a block's final value, at any depth.
fn delivered_at(value: &Expression) -> SourceOrigin {
    match &value.kind {
        ExpressionKind::Block {
            value: Some(inner), ..
        } => delivered_at(inner),
        _ => value.source,
    }
}

/// `subject in case`, the test of a case arm, as the reader reads it.
pub(in crate::read) fn case_test_of(
    subject: &Expression,
    case: usize,
    source: SourceOrigin,
) -> Expression {
    Expression {
        call_context: None,
        kind: ExpressionKind::IsCase {
            subject: Box::new(subject.clone()),
            case,
        },
        result: Some(ValueType::Scalar(ScalarType::Boolean, Qualification::NONE)),
        source,
    }
}

/// `subject in case && true`: the condition stage 03 records on a case
/// pattern with no guard of its own.
pub(in crate::read) fn case_condition(subject: &Expression, case: usize) -> Expression {
    Expression {
        call_context: None,
        kind: ExpressionKind::ShortCircuit {
            conjunction: true,
            left: Box::new(case_test_of(subject, case, subject.source)),
            right: Box::new(Expression {
                call_context: None,
                kind: ExpressionKind::Boolean(true),
                result: Some(ValueType::Scalar(ScalarType::Boolean, Qualification::NONE)),
                source: subject.source,
            }),
        },
        result: Some(ValueType::Scalar(ScalarType::Boolean, Qualification::NONE)),
        source: subject.source,
    }
}

#[derive(Default)]
struct FullCaseTable {
    entries: Vec<(usize, source_text::SourceSpan)>,
    slots: Vec<Option<usize>>,
}

impl FullCaseTable {
    const INLINE_LIMIT: usize = 16;

    fn key_hash(case_index: usize) -> usize {
        let raw = case_index as u64;
        let mut mixed = raw ^ (raw >> 30);
        mixed ^= (mixed & 0xFFFF_FFFF) << 27;
        mixed ^= mixed >> 31;
        mixed as usize
    }

    fn rebuild_slots(&mut self, slot_capacity: usize) {
        let mut next_slots = vec![None; slot_capacity];
        let slot_mask = slot_capacity - 1;
        for (entry_index, &(case_index, _)) in self.entries.iter().enumerate() {
            let mut slot_index = Self::key_hash(case_index) & slot_mask;
            while next_slots[slot_index].is_some() {
                slot_index = (slot_index + 1) & slot_mask;
            }
            next_slots[slot_index] = Some(entry_index);
        }
        self.slots = next_slots;
    }

    fn get(&self, case_index: usize) -> Option<source_text::SourceSpan> {
        if self.slots.is_empty() {
            return self
                .entries
                .iter()
                .find_map(|&(existing, span)| (existing == case_index).then_some(span));
        }
        let slot_mask = self.slots.len() - 1;
        let mut slot_index = Self::key_hash(case_index) & slot_mask;
        loop {
            let entry_index = self.slots[slot_index]?;
            if self.entries[entry_index].0 == case_index {
                return Some(self.entries[entry_index].1);
            }
            slot_index = (slot_index + 1) & slot_mask;
        }
    }

    fn record(&mut self, case_index: usize, span: source_text::SourceSpan) {
        if self.slots.is_empty() {
            if let Some((_, existing_span)) = self
                .entries
                .iter_mut()
                .find(|(existing, _)| *existing == case_index)
            {
                *existing_span = span;
                return;
            }
            self.entries.push((case_index, span));
            if self.entries.len() > Self::INLINE_LIMIT {
                self.rebuild_slots(64);
            }
            return;
        }
        if (self.entries.len() + 1) * 10 >= self.slots.len() * 7 {
            self.rebuild_slots(self.slots.len() * 2);
        }
        let slot_mask = self.slots.len() - 1;
        let mut slot_index = Self::key_hash(case_index) & slot_mask;
        loop {
            match self.slots[slot_index] {
                Some(entry_index) => {
                    if self.entries[entry_index].0 == case_index {
                        self.entries[entry_index].1 = span;
                        return;
                    }
                    slot_index = (slot_index + 1) & slot_mask;
                }
                None => {
                    let entry_index = self.entries.len();
                    self.entries.push((case_index, span));
                    self.slots[slot_index] = Some(entry_index);
                    return;
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::TypedTrees;
    use crate::source_state::expression::{
        ExpressionNode, MatchPattern, TableDestructurePattern, TableMatchArm, TableMatchExpression,
        TableNamePath,
    };
    use crate::source_state::name::Identifier;
    use crate::source_symbols::SymbolTableBuilder;
    use semantic_vocabulary::{IntegerSign, IntegerType};
    use symbols::{SymbolKind, SymbolNameRef};
    use terminal_check_tables::RefusalReason;
    use terminal_check_tables::values::RigidType;

    fn name_expr(
        typed: &mut TypedTrees,
        symbol: symbols::SymbolHandle,
        text: &str,
    ) -> ExpressionHandle {
        let mut names = arena::HandleSpan::empty();
        typed
            .expression_table
            .push_name_path_member(&mut names, Identifier::generated(text));
        let mut symbols = arena::HandleSpan::empty();
        typed
            .expression_table
            .push_name_path_member_symbol(&mut symbols, symbol);
        typed
            .expression_table
            .insert(ExpressionNode::Name(TableNamePath::new(
                names, symbols, symbol, symbol,
            )))
    }

    #[test]
    fn match_reader_classifies_positive_foreign_violation_and_unsupported() {
        let mut builder = SymbolTableBuilder::new();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = builder.insert_children(
            root,
            [
                (SymbolKind::Local, SymbolNameRef::Static("subject")),
                (SymbolKind::Local, SymbolNameRef::Static("other")),
            ],
        );
        let handles: Vec<_> = children.handles().collect();
        let subject_sym = handles[0];
        let other_sym = handles[1];

        let mut typed = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let subject_expr = name_expr(&mut typed, subject_sym, "subject");
        let other_expr = name_expr(&mut typed, other_sym, "other");
        let zero = typed.expression_table.insert(ExpressionNode::Integer(
            numeric_literals::IntegerLiteral::zero(),
        ));
        let bool_true = typed.expression_table.insert(ExpressionNode::Boolean(true));
        let bool_false = typed
            .expression_table
            .insert(ExpressionNode::Boolean(false));
        let span = source_text::SourceSpan::default();

        let make_match = |typed: &mut TypedTrees,
                          pattern: MatchPattern,
                          arm_value: ExpressionHandle,
                          default_value: ExpressionHandle| {
            let capture = typed.expression_table.insert_match_subject(subject_expr);
            let subjects = typed.expression_table.insert_match_captures([capture]);
            let p1 = typed.expression_table.insert_match_patterns([pattern]);
            let p2 = typed
                .expression_table
                .insert_match_patterns([MatchPattern::Wildcard]);
            let arms = typed.expression_table.insert_match_arms([
                TableMatchArm {
                    patterns: p1,
                    guard: ExpressionHandle::invalid(),
                    value: arm_value,
                    source_span: span,
                },
                TableMatchArm {
                    patterns: p2,
                    guard: ExpressionHandle::invalid(),
                    value: default_value,
                    source_span: span,
                },
            ]);
            let matched = TableMatchExpression { subjects, arms };
            let handle = typed
                .expression_table
                .insert(ExpressionNode::Match(matched));
            (handle, matched)
        };

        let (ok_handle, ok_match) =
            make_match(&mut typed, MatchPattern::Value(zero), bool_true, bool_false);
        let (bad_type_handle, bad_type_match) = make_match(
            &mut typed,
            MatchPattern::Value(bool_true),
            bool_true,
            bool_false,
        );
        let (destructure_handle, destructure_match) = make_match(
            &mut typed,
            MatchPattern::Destructure(TableDestructurePattern::default()),
            bool_true,
            bool_false,
        );
        let (non_literal_handle, non_literal_match) = make_match(
            &mut typed,
            MatchPattern::Value(other_expr),
            bool_true,
            bool_false,
        );
        let (rigid_result_handle, rigid_result_match) = make_match(
            &mut typed,
            MatchPattern::Value(zero),
            other_expr,
            other_expr,
        );

        // Broken capture: wrong definition handle (not bound to this match expression).
        let stray_capture = typed.expression_table.insert_match_subject(subject_expr);
        let stray_subjects = typed
            .expression_table
            .insert_match_captures([stray_capture]);
        let stray_match = TableMatchExpression {
            subjects: stray_subjects,
            arms: ok_match.arms,
        };

        // Broken row arity: two patterns for one subject.
        let arity_capture = typed.expression_table.insert_match_subject(subject_expr);
        let arity_subjects = typed
            .expression_table
            .insert_match_captures([arity_capture]);
        let two_patterns = typed
            .expression_table
            .insert_match_patterns([MatchPattern::Wildcard, MatchPattern::Wildcard]);
        let arity_arms = typed.expression_table.insert_match_arms([TableMatchArm {
            patterns: two_patterns,
            guard: ExpressionHandle::invalid(),
            value: bool_true,
            source_span: span,
        }]);
        let arity_match = TableMatchExpression {
            subjects: arity_subjects,
            arms: arity_arms,
        };
        let arity_handle = typed
            .expression_table
            .insert(ExpressionNode::Match(arity_match));

        let id = MachineId::new(1).expect("nonzero machine id");
        let source = SourceOrigin::of(span);
        let u32_ty = ValueType::plain(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 32).expect("u32"),
        ));
        let u32_slots = [
            Slot {
                symbol: subject_sym,
                value_type: u32_ty,
                assignable: false,
                homed: false,
                erased: false,
                borrowed: None,
                borrowed_regions: crate::body::Regions::NONE,
            },
            Slot {
                symbol: other_sym,
                value_type: u32_ty,
                assignable: false,
                homed: false,
                erased: false,
                borrowed: None,
                borrowed_regions: crate::body::Regions::NONE,
            },
        ];

        let mut program = Program::new(&typed, false);

        // Positive: integer literal match lowers cleanly.
        let lowered = program
            .match_expression(id, &u32_slots, ok_handle, &ok_match, None, source)
            .expect("scalar literal match must lower");
        assert!(matches!(lowered.kind, ExpressionKind::Match { .. }));

        // ForeignIdentity: subject capture whose definition does not match the expression.
        let bad_capture = program
            .match_expression(id, &u32_slots, ok_handle, &stray_match, None, source)
            .expect_err("stray subject capture must refuse as ForeignIdentity");
        assert_eq!(bad_capture.reason, RefusalReason::ForeignIdentity);
        assert_eq!(
            bad_capture.detail,
            "match without its exact completed subject capture"
        );

        // ForeignIdentity: row with wrong number of pattern components.
        let bad_arity = program
            .match_expression(id, &u32_slots, arity_handle, &arity_match, None, source)
            .expect_err("wrong row component count must refuse as ForeignIdentity");
        assert_eq!(bad_arity.reason, RefusalReason::ForeignIdentity);
        assert_eq!(
            bad_arity.detail,
            "match row has the wrong number of components"
        );

        // Violation: destructuring pattern on a scalar subject.
        let bad_destructure = program
            .match_expression(
                id,
                &u32_slots,
                destructure_handle,
                &destructure_match,
                None,
                source,
            )
            .expect_err("destructuring a scalar subject must be a Violation");
        assert_eq!(bad_destructure.reason, RefusalReason::Violation);

        // Violation: scalar pattern of the wrong type (`bool` pattern on `u32` subject).
        let bad_pat_type = program
            .match_expression(
                id,
                &u32_slots,
                bad_type_handle,
                &bad_type_match,
                None,
                source,
            )
            .expect_err("mismatched scalar pattern type must be a Violation");
        assert_eq!(bad_pat_type.reason, RefusalReason::Violation);

        // Violation: matching a non-wildcard pattern against a rigid type parameter.
        let rigid_slots = [Slot {
            symbol: subject_sym,
            value_type: ValueType::Rigid(RigidType(0)),
            assignable: false,
            homed: false,
            erased: false,
            borrowed: None,
            borrowed_regions: crate::body::Regions::NONE,
        }];
        let bad_rigid_subject = program
            .match_expression(id, &rigid_slots, ok_handle, &ok_match, None, source)
            .expect_err("matching a rigid subject must be a Violation");
        assert_eq!(bad_rigid_subject.reason, RefusalReason::Violation);

        // Positive: float subject lowers to IEEE equality value patterns.
        let float_slots = [Slot {
            symbol: subject_sym,
            value_type: ValueType::plain(ScalarType::IeeeFloat(
                semantic_vocabulary::IeeeFloatFormat::Binary64,
            )),
            assignable: false,
            homed: false,
            erased: false,
            borrowed: None,
            borrowed_regions: crate::body::Regions::NONE,
        }];
        let float_match = program
            .match_expression(id, &float_slots, ok_handle, &ok_match, None, source)
            .expect("float match with anonymous numeric literal pattern lowers cleanly");
        assert!(matches!(
            float_match.kind,
            ExpressionKind::Match { ref arms, .. }
                if matches!(arms.as_slice(), [(crate::body::Selector::Value(_), _)])
        ));

        // Positive: non-literal scalar value pattern with matching unqualified carrier
        // lowers cleanly (supports qualified constants and negated literals; #9729).
        let non_lit = program
            .match_expression(
                id,
                &u32_slots,
                non_literal_handle,
                &non_literal_match,
                None,
                source,
            )
            .expect("matching-carrier unqualified scalar value pattern must lower");
        assert!(matches!(
            non_lit.kind,
            ExpressionKind::Match { ref arms, .. }
                if matches!(arms.as_slice(), [(crate::body::Selector::Value(_), _)])
        ));

        // Violation: domain-qualified scalar value pattern rejects.
        let qualified_domain = crate::body::DomainInstance {
            declaration: subject_sym,
            identity: semantic_vocabulary::SemanticDomainId(1),
        };
        let qualified_u32 = u32_ty
            .qualified(crate::body::Qualification {
                policy: None,
                domains: crate::body::DomainSet::EMPTY
                    .with(qualified_domain)
                    .expect("single domain fits"),
            })
            .expect("scalar carries domains");
        let qualified_pat_slots = [
            u32_slots[0].clone(),
            Slot {
                symbol: other_sym,
                value_type: qualified_u32,
                assignable: false,
                homed: false,
                erased: false,
                borrowed: None,
                borrowed_regions: crate::body::Regions::NONE,
            },
        ];
        let bad_qualified_pat = program
            .match_expression(
                id,
                &qualified_pat_slots,
                non_literal_handle,
                &non_literal_match,
                None,
                source,
            )
            .expect_err("domain-qualified scalar pattern must reject as Violation");
        assert_eq!(bad_qualified_pat.reason, RefusalReason::Violation);

        // Unsupported: domain-qualified scalar subject with value pattern.
        let qualified_subject_slots = [Slot {
            symbol: subject_sym,
            value_type: qualified_u32,
            assignable: false,
            homed: false,
            erased: false,
            borrowed: None,
            borrowed_regions: crate::body::Regions::NONE,
        }];
        let qualified_subject_refusal = program
            .match_expression(
                id,
                &qualified_subject_slots,
                ok_handle,
                &ok_match,
                None,
                source,
            )
            .expect_err("domain-qualified scalar match subject remains Unsupported");
        assert_eq!(qualified_subject_refusal.reason, RefusalReason::Unsupported);

        // Positive: match returning a rigid type parameter lowers with its rigid result type.
        let rigid_result_slots = [
            u32_slots[0].clone(),
            Slot {
                symbol: other_sym,
                value_type: ValueType::Rigid(RigidType(0)),
                assignable: false,
                homed: false,
                erased: false,
                borrowed: None,
                borrowed_regions: crate::body::Regions::NONE,
            },
        ];
        let rigid_res = program
            .match_expression(
                id,
                &rigid_result_slots,
                rigid_result_handle,
                &rigid_result_match,
                None,
                source,
            )
            .expect("match returning a rigid type parameter must lower");
        assert_eq!(rigid_res.result, Some(ValueType::Rigid(RigidType(0))));
    }

    #[test]
    fn full_case_table_handles_inline_overwrite_and_open_spill() {
        let mut table = FullCaseTable::default();
        let span_of = |offset: usize| {
            source_text::SourceSpan::new(
                source_text::SourceId::default(),
                source_text::Span::new(offset, offset + 1),
            )
        };
        table.record(5, span_of(50));
        table.record(2, span_of(20));
        table.record(5, span_of(55));
        assert!(table.slots.is_empty());
        assert_eq!(table.get(5), Some(span_of(55)));
        assert_eq!(table.get(2), Some(span_of(20)));
        assert_eq!(table.get(3), None);

        // Spill past 16 cases in descending order and trigger growth.
        for case_index in (10usize..=90usize).rev() {
            table.record(case_index, span_of(case_index * 10));
        }
        assert!(!table.slots.is_empty());
        table.record(42, span_of(999));
        assert_eq!(table.get(2), Some(span_of(20)));
        assert_eq!(table.get(5), Some(span_of(55)));
        assert_eq!(table.get(42), Some(span_of(999)));
        assert_eq!(table.get(77), Some(span_of(770)));
        assert_eq!(table.get(999), None);
    }
}
