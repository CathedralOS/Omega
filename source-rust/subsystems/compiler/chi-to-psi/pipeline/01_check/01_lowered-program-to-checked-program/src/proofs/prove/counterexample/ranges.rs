// Interval projection, exclusion stepping, and CSR worklist relaxation for counterexample integer seeds.

use super::*;

#[derive(Clone)]
pub(super) struct Interval {
    integer: IntegerType,
    lower: BoundLiteral, // Inclusive lower endpoint; `nonempty()` checks `lower <= upper`.
    upper: BoundLiteral, // Inclusive upper endpoint.
}

impl Interval {
    pub(super) fn new(integer: IntegerType, lower: BoundLiteral, upper: BoundLiteral) -> Self {
        Self {
            integer,
            lower,
            upper,
        }
    }

    pub(super) fn carrier_endpoint(integer: IntegerType, upper: bool) -> Option<BoundLiteral> {
        let compact = if upper {
            integer.maximum_value()
        } else {
            integer.minimum_value()
        };
        compact.map(BoundLiteral::from).or_else(|| {
            let value = if upper {
                integer.maximum_big()?
            } else {
                integer.minimum_big()?
            };
            BoundLiteral::from_big(integer, value)
        })
    }

    fn carrier(integer: IntegerType) -> Option<Self> {
        Some(Self::new(
            integer,
            Self::carrier_endpoint(integer, false)?,
            Self::carrier_endpoint(integer, true)?,
        ))
    }

    fn select(&self, left: &BoundLiteral, right: BoundLiteral, order: Ordering) -> BoundLiteral {
        if right.compare(self.integer, left) == Some(order) {
            right
        } else {
            left.clone()
        }
    }

    fn intersect(&self, other: Self) -> Self {
        Self::new(
            self.integer,
            self.select(&self.lower, other.lower, Ordering::Greater),
            self.select(&self.upper, other.upper, Ordering::Less),
        )
    }

    fn enclose(self, other: Self) -> Self {
        Self::new(
            self.integer,
            self.select(&self.lower, other.lower, Ordering::Less),
            self.select(&self.upper, other.upper, Ordering::Greater),
        )
    }

    fn nonempty(self) -> Option<Self> {
        (self.lower.compare(self.integer, &self.upper)? != Ordering::Greater).then_some(self)
    }

    pub(super) fn endpoint(&self, upper: bool) -> &BoundLiteral {
        if upper { &self.upper } else { &self.lower }
    }

    /// Unrelated atoms leave the full range possible. Intersecting enclosing
    /// intervals can lose relationships between arms, so the result is a guess.
    fn project(&self, proposition: &Proposition, subject: &ScalarTerm) -> Option<Self> {
        match proposition {
            Proposition::Falsehood => None,
            Proposition::Conjunction(parts) => {
                parts.iter().try_fold(self.clone(), |range, part| {
                    range.intersect(self.project(part, subject)?).nonempty()
                })
            }
            Proposition::Disjunction(parts) => parts
                .iter()
                .filter_map(|part| self.project(part, subject))
                .reduce(Self::enclose),
            Proposition::Equal(left, right)
            | Proposition::LessOrEqual(left, right)
            | Proposition::LessThan(left, right) => {
                let (literal, upper) = if left == subject {
                    (right, true)
                } else if right == subject {
                    (left, false)
                } else {
                    return Some(self.clone());
                };
                let Some(integer) = literal.scalar_type().as_integer() else {
                    return Some(self.clone());
                };
                if integer != self.integer {
                    return Some(self.clone());
                }
                let Some(value) = BoundLiteral::from_scalar(literal) else {
                    return Some(self.clone());
                };
                let limit = if matches!(proposition, Proposition::LessThan(_, _)) {
                    value.stepped(
                        integer,
                        if upper {
                            Direction::Upper
                        } else {
                            Direction::Lower
                        },
                    )?
                } else {
                    value
                };
                let range = match proposition {
                    Proposition::Equal(_, _) => Self::new(integer, limit.clone(), limit),
                    _ if upper => Self::new(integer, self.lower.clone(), limit),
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
                    | Proposition::Conjunction(_)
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
                    | Proposition::ModelSpecificWritten { .. } => {
                        Self::new(integer, limit, self.upper.clone())
                    }
                };
                self.intersect(range).nonempty()
            }
            Proposition::Truth
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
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
            | Proposition::ModelSpecificWritten { .. } => Some(self.clone()),
        }
    }
}

pub(super) struct Seed {
    pub(super) value: ValueId,
    /// `[lower, upper, interior]` concrete candidate literals inside the value's
    /// tightened interval (with `interior` avoiding carrier extremes that
    /// overflow checked arithmetic such as `len + 1` or `len * 8`).
    pub(super) endpoints: [Option<ScalarTerm>; 3],
}

fn scalar_value_in_math(term: &IntegerMathTerm) -> Option<&ScalarTerm> {
    match term {
        IntegerMathTerm::Embed(scalar) if matches!(scalar.as_ref(), ScalarTerm::Value { .. }) => {
            Some(scalar.as_ref())
        }
        IntegerMathTerm::IntegerLiteral(_)
        | IntegerMathTerm::MathValue { .. }
        | IntegerMathTerm::Embed(_)
        | IntegerMathTerm::Add(..)
        | IntegerMathTerm::Subtract(..)
        | IntegerMathTerm::Multiply(..)
        | IntegerMathTerm::ShiftLeft { .. }
        | IntegerMathTerm::Quotient(..)
        | IntegerMathTerm::Remainder(..) => None,
    }
}

fn interior_point(
    integer: IntegerType,
    lower: &BoundLiteral,
    upper: &BoundLiteral,
) -> Option<BoundLiteral> {
    match (lower.compact(), upper.compact()) {
        (Some(IntegerValue::Unsigned(lower_value)), Some(IntegerValue::Unsigned(upper_value))) => {
            let span = upper_value.checked_sub(lower_value)?;
            if span < 2 {
                return None;
            }
            let offset = (span / 2).min(1024);
            let candidate = IntegerValue::Unsigned(lower_value + offset);
            integer
                .admits(candidate)
                .then_some(BoundLiteral::from(candidate))
        }
        (Some(IntegerValue::Signed(lower_value)), Some(IntegerValue::Signed(upper_value))) => {
            let span = upper_value.checked_sub(lower_value)?;
            if span < 2 {
                return None;
            }
            let offset = (span / 2).min(1024);
            let candidate = IntegerValue::Signed(lower_value + offset);
            integer
                .admits(candidate)
                .then_some(BoundLiteral::from(candidate))
        }
        _ => {
            let next = lower.stepped(integer, Direction::Lower)?;
            (next.compare(integer, upper)? == Ordering::Less).then_some(next)
        }
    }
}

impl Prover<'_> {
    pub(super) fn projected_endpoints(&self, subject: &ScalarTerm, carrier: Interval) -> Interval {
        self.facts
            .iter()
            .filter_map(|fact| match fact.proposition() {
                disjunction @ Proposition::Disjunction(_) => carrier.project(disjunction, subject),
                semantic_vocabulary::Proposition::Truth
                | semantic_vocabulary::Proposition::Falsehood
                | semantic_vocabulary::Proposition::Atom(_)
                | semantic_vocabulary::Proposition::CpuSupports(_)
                | semantic_vocabulary::Proposition::Equal(..)
                | semantic_vocabulary::Proposition::LessThan(..)
                | semantic_vocabulary::Proposition::LessOrEqual(..)
                | semantic_vocabulary::Proposition::IntegerMathEqual(..)
                | semantic_vocabulary::Proposition::IntegerMathLessThan(..)
                | semantic_vocabulary::Proposition::IntegerMathLessOrEqual(..)
                | semantic_vocabulary::Proposition::IeeeFloatComparison { .. }
                | semantic_vocabulary::Proposition::ScalarIeeeFloatComparison { .. }
                | semantic_vocabulary::Proposition::StructuralCaseMembership { .. }
                | semantic_vocabulary::Proposition::Conjunction(_)
                | semantic_vocabulary::Proposition::Implication { .. }
                | semantic_vocabulary::Proposition::ContentConservation(_)
                | semantic_vocabulary::Proposition::FloatIntegerConversion(_)
                | semantic_vocabulary::Proposition::IeeeFloatIntegerExact { .. }
                | semantic_vocabulary::Proposition::IntegerIeeeFloatExact { .. }
                | semantic_vocabulary::Proposition::DeclarationIdentity(_)
                | semantic_vocabulary::Proposition::IsMere(_)
                | semantic_vocabulary::Proposition::Squash(_)
                | semantic_vocabulary::Proposition::Boxed(_)
                | semantic_vocabulary::Proposition::Universal { .. }
                | semantic_vocabulary::Proposition::PortWritten { .. }
                | semantic_vocabulary::Proposition::ModelSpecificWritten { .. } => None,
            })
            .fold(carrier.clone(), |range, other| range.intersect(other))
    }

    /// Collect scalar restrictions once. Includes literal bounds, excluded
    /// literals (`x < k || k < x`), and variable-to-variable orders (`x < y`,
    /// `x <= y`) tightened by bounded interval relaxation so multi-variable
    /// guards like `0 <= pos < len` propose a valid concrete point immediately.
    pub(super) fn integer_seeds(&self) -> Vec<Seed> {
        let mut intervals = self.definitions.like(None::<Interval>);
        let mut touched = Vec::new();
        let mut excluded = Vec::new();
        let mut var_orders: Vec<(ValueId, ValueId, IntegerType, bool)> = Vec::new();

        let ensure_touched = |intervals: &mut ValueRows<Option<Interval>>,
                              touched: &mut Vec<ValueId>,
                              id: ValueId,
                              integer: IntegerType|
         -> bool {
            let Some(carrier) = Interval::carrier(integer) else {
                return false;
            };
            let Some(slot) = intervals.get_mut(id) else {
                return false;
            };
            if slot.is_none() {
                touched.push(id);
                *slot = Some(carrier);
            }
            true
        };

        for fact in &self.facts {
            let proposition = fact.proposition();
            let (left, right, exclusion, strict) = match proposition {
                Proposition::Disjunction(arms) => {
                    let [
                        Proposition::LessThan(left, right),
                        Proposition::LessThan(other_left, other_right),
                    ] = arms.as_slice()
                    else {
                        continue;
                    };
                    if left != other_right || right != other_left {
                        continue;
                    }
                    (left, right, true, true)
                }
                Proposition::LessOrEqual(left, right) => (left, right, false, false),
                Proposition::LessThan(left, right) => (left, right, false, true),
                Proposition::IntegerMathLessOrEqual(left, right) => {
                    match (scalar_value_in_math(left), scalar_value_in_math(right)) {
                        (Some(left_term), Some(right_term)) => {
                            (left_term, right_term, false, false)
                        }
                        (None, Some(_) | None) | (Some(_), None) => continue,
                    }
                }
                Proposition::IntegerMathLessThan(left, right) => {
                    match (scalar_value_in_math(left), scalar_value_in_math(right)) {
                        (Some(left_term), Some(right_term)) => (left_term, right_term, false, true),
                        (None, Some(_) | None) | (Some(_), None) => continue,
                    }
                }
                Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::Equal(..)
                | Proposition::IntegerMathEqual(..)
                | Proposition::IeeeFloatComparison { .. }
                | Proposition::ScalarIeeeFloatComparison { .. }
                | Proposition::StructuralCaseMembership { .. }
                | Proposition::Conjunction(_)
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
                | Proposition::ModelSpecificWritten { .. } => continue,
            };
            // Record variable-to-variable orders and make sure both free integer
            // endpoints enter `touched` so relaxation and mixed-corner probing
            // can assign distinct values (e.g. `pos < len`).
            if !exclusion {
                match (left, right) {
                    (
                        ScalarTerm::Value {
                            id: left_id,
                            scalar_type: ScalarType::Integer(left_ty),
                        },
                        ScalarTerm::Value {
                            id: right_id,
                            scalar_type: ScalarType::Integer(right_ty),
                        },
                    ) if left_ty == right_ty && left_id != right_id => {
                        if ensure_touched(&mut intervals, &mut touched, *left_id, *left_ty)
                            && ensure_touched(&mut intervals, &mut touched, *right_id, *right_ty)
                        {
                            var_orders.push((*left_id, *right_id, *left_ty, strict));
                        }
                        continue;
                    }
                    (
                        ScalarTerm::Value {
                            id,
                            scalar_type: ScalarType::Integer(ty),
                        },
                        other,
                    )
                    | (
                        other,
                        ScalarTerm::Value {
                            id,
                            scalar_type: ScalarType::Integer(ty),
                        },
                    ) if BoundLiteral::from_scalar(other).is_none() => {
                        ensure_touched(&mut intervals, &mut touched, *id, *ty);
                        continue;
                    }
                    (
                        ScalarTerm::DeclarationApplication { .. }
                        | ScalarTerm::Application { .. }
                        | ScalarTerm::StructuralRead { .. }
                        | ScalarTerm::IeeeFloatLiteral(..)
                        | ScalarTerm::Value { .. }
                        | ScalarTerm::BooleanField { .. }
                        | ScalarTerm::IntegerField { .. }
                        | ScalarTerm::IeeeFloatField { .. }
                        | ScalarTerm::ViewExtent { .. }
                        | ScalarTerm::Boolean(..)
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
                        | ScalarTerm::Integer { .. }
                        | ScalarTerm::WrappingIntegerAdd { .. }
                        | ScalarTerm::SaturatingIntegerAdd { .. }
                        | ScalarTerm::WrappingIntegerSubtract { .. }
                        | ScalarTerm::SaturatingIntegerSubtract { .. }
                        | ScalarTerm::WrappingIntegerMultiply { .. }
                        | ScalarTerm::SaturatingIntegerMultiply { .. }
                        | ScalarTerm::ByteSequencePredicate { .. }
                        | ScalarTerm::WideInteger { .. }
                        | ScalarTerm::IeeeFloatBits { .. },
                        ScalarTerm::DeclarationApplication { .. }
                        | ScalarTerm::Application { .. }
                        | ScalarTerm::StructuralRead { .. }
                        | ScalarTerm::IeeeFloatLiteral(..)
                        | ScalarTerm::Value { .. }
                        | ScalarTerm::BooleanField { .. }
                        | ScalarTerm::IntegerField { .. }
                        | ScalarTerm::IeeeFloatField { .. }
                        | ScalarTerm::ViewExtent { .. }
                        | ScalarTerm::Boolean(..)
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
                        | ScalarTerm::Integer { .. }
                        | ScalarTerm::WrappingIntegerAdd { .. }
                        | ScalarTerm::SaturatingIntegerAdd { .. }
                        | ScalarTerm::WrappingIntegerSubtract { .. }
                        | ScalarTerm::SaturatingIntegerSubtract { .. }
                        | ScalarTerm::WrappingIntegerMultiply { .. }
                        | ScalarTerm::SaturatingIntegerMultiply { .. }
                        | ScalarTerm::ByteSequencePredicate { .. }
                        | ScalarTerm::WideInteger { .. }
                        | ScalarTerm::IeeeFloatBits { .. },
                    ) => {}
                }
            }
            for (subject, literal) in [(left, right), (right, left)] {
                let ScalarTerm::Value { id, .. } = subject else {
                    continue;
                };
                let Some(integer) = literal.scalar_type().as_integer() else {
                    continue;
                };
                let Some(value) = BoundLiteral::from_scalar(literal) else {
                    continue;
                };
                let Some(carrier) = Interval::carrier(integer) else {
                    continue;
                };
                let Some(slot) = intervals.get_mut(*id) else {
                    continue;
                };
                if slot.is_none() {
                    touched.push(*id)
                }
                let range = slot.get_or_insert_with(|| carrier.clone());
                if integer != range.integer {
                    continue;
                }
                if exclusion {
                    excluded.push((*id, integer, value));
                } else if let Some(restriction) = carrier.project(proposition, subject) {
                    *range = range.intersect(restriction);
                }
            }
        }
        // Sort exclusions once by `(ValueId, IntegerType)` so every lookup only
        // scans the small contiguous slice belonging to that variable.
        if !excluded.is_empty() {
            excluded.sort_unstable_by(|left_item, right_item| {
                left_item
                    .0
                    .cmp(&right_item.0)
                    .then_with(|| left_item.1.cmp(&right_item.1))
            });
        }
        let excluded_for = |value: ValueId,
                            integer: IntegerType|
         -> &[(ValueId, IntegerType, BoundLiteral)] {
            if excluded.is_empty() {
                return &[];
            }
            let start = excluded.partition_point(|(entry_id, entry_ty, _)| {
                (*entry_id, *entry_ty) < (value, integer)
            });
            let mut end = start;
            while end < excluded.len() && excluded[end].0 == value && excluded[end].1 == integer {
                end += 1;
            }
            &excluded[start..end]
        };

        // Step lower/upper endpoints past exclusions before relaxing variable
        // orders so e.g. `k != 0, k != 1, k < limit` lifts `limit.lower` past 2.
        if !excluded.is_empty() {
            for &value in &touched {
                let Some(Some(range)) = intervals.get_mut(value) else {
                    continue;
                };
                let value_excluded = excluded_for(value, range.integer);
                if value_excluded.is_empty() {
                    continue;
                }
                while value_excluded.iter().any(|(_, _, ex)| *ex == range.lower) {
                    let Some(next) = range.lower.stepped(range.integer, Direction::Lower) else {
                        break;
                    };
                    range.lower = next;
                }
                while value_excluded.iter().any(|(_, _, ex)| *ex == range.upper) {
                    let Some(next) = range.upper.stepped(range.integer, Direction::Upper) else {
                        break;
                    };
                    range.upper = next;
                }
            }
        }
        if !var_orders.is_empty() {
            let var_count = touched.len();
            let mut var_slots = self.definitions.like(None::<usize>);
            for (slot, &value_id) in touched.iter().enumerate() {
                if let Some(entry) = var_slots.get_mut(value_id) {
                    *entry = Some(slot);
                }
            }

            let mut lower_offsets = vec![0usize; var_count + 1];
            let mut upper_offsets = vec![0usize; var_count + 1];
            for &(left_id, right_id, _, _) in &var_orders {
                if let (Some(Some(left_slot)), Some(Some(right_slot))) =
                    (var_slots.get(left_id), var_slots.get(right_id))
                {
                    lower_offsets[*left_slot + 1] += 1;
                    upper_offsets[*right_slot + 1] += 1;
                }
            }
            for slot in 0..var_count {
                lower_offsets[slot + 1] += lower_offsets[slot];
                upper_offsets[slot + 1] += upper_offsets[slot];
            }
            let lower_total = lower_offsets[var_count];
            let upper_total = upper_offsets[var_count];
            let mut lower_cursor = lower_offsets[..var_count].to_vec();
            let mut upper_cursor = upper_offsets[..var_count].to_vec();
            let mut lower_edges = vec![0usize; lower_total];
            let mut upper_edges = vec![0usize; upper_total];
            for (order_index, &(left_id, right_id, _, _)) in var_orders.iter().enumerate() {
                if let (Some(Some(left_slot)), Some(Some(right_slot))) =
                    (var_slots.get(left_id), var_slots.get(right_id))
                {
                    let lower_pos = lower_cursor[*left_slot];
                    lower_edges[lower_pos] = order_index;
                    lower_cursor[*left_slot] = lower_pos + 1;

                    let upper_pos = upper_cursor[*right_slot];
                    upper_edges[upper_pos] = order_index;
                    upper_cursor[*right_slot] = upper_pos + 1;
                }
            }

            // Forward CSR worklist for lower bounds (`left.lower` -> `right.lower`),
            // capped at 4 pops per variable to stay bounded on cyclic premises.
            let mut in_worklist = vec![false; var_count];
            let mut pop_counts = vec![0u8; var_count];
            let mut worklist = std::collections::VecDeque::with_capacity(var_count);
            for slot in 0..var_count {
                if lower_offsets[slot] < lower_offsets[slot + 1] {
                    in_worklist[slot] = true;
                    worklist.push_back(slot);
                }
            }
            while let Some(left_slot) = worklist.pop_front() {
                in_worklist[left_slot] = false;
                if pop_counts[left_slot] >= 4 {
                    continue;
                }
                pop_counts[left_slot] += 1;
                let edge_start = lower_offsets[left_slot];
                let edge_end = lower_offsets[left_slot + 1];
                for &order_index in &lower_edges[edge_start..edge_end] {
                    let (left_id, right_id, integer, strict) = var_orders[order_index];
                    let new_right_lower = {
                        let Some(left_range) = intervals.get(left_id).and_then(Option::as_ref)
                        else {
                            continue;
                        };
                        let Some(right_range) = intervals.get(right_id).and_then(Option::as_ref)
                        else {
                            continue;
                        };
                        if left_range.integer != integer || right_range.integer != integer {
                            continue;
                        }
                        if strict {
                            left_range
                                .lower
                                .stepped(integer, Direction::Lower)
                                .filter(|req| {
                                    req.compare(integer, &right_range.lower)
                                        == Some(Ordering::Greater)
                                })
                        } else if left_range.lower.compare(integer, &right_range.lower)
                            == Some(Ordering::Greater)
                        {
                            Some(left_range.lower.clone())
                        } else {
                            None
                        }
                    };
                    if let Some(req) = new_right_lower
                        && let Some(Some(slot)) = intervals.get_mut(right_id)
                    {
                        slot.lower = req;
                        if let Some(Some(right_slot)) = var_slots.get(right_id)
                            && lower_offsets[*right_slot] < lower_offsets[*right_slot + 1]
                            && !in_worklist[*right_slot]
                            && pop_counts[*right_slot] < 4
                        {
                            in_worklist[*right_slot] = true;
                            worklist.push_back(*right_slot);
                        }
                    }
                }
            }

            // Backward CSR worklist for upper bounds (`right.upper` -> `left.upper`),
            // independent of lower bounds and capped at 4 pops per variable.
            in_worklist.fill(false);
            pop_counts.fill(0);
            for slot in 0..var_count {
                if upper_offsets[slot] < upper_offsets[slot + 1] {
                    in_worklist[slot] = true;
                    worklist.push_back(slot);
                }
            }
            while let Some(right_slot) = worklist.pop_front() {
                in_worklist[right_slot] = false;
                if pop_counts[right_slot] >= 4 {
                    continue;
                }
                pop_counts[right_slot] += 1;
                let edge_start = upper_offsets[right_slot];
                let edge_end = upper_offsets[right_slot + 1];
                for &order_index in &upper_edges[edge_start..edge_end] {
                    let (left_id, right_id, integer, strict) = var_orders[order_index];
                    let new_left_upper = {
                        let Some(left_range) = intervals.get(left_id).and_then(Option::as_ref)
                        else {
                            continue;
                        };
                        let Some(right_range) = intervals.get(right_id).and_then(Option::as_ref)
                        else {
                            continue;
                        };
                        if left_range.integer != integer || right_range.integer != integer {
                            continue;
                        }
                        if strict {
                            right_range
                                .upper
                                .stepped(integer, Direction::Upper)
                                .filter(|req| {
                                    req.compare(integer, &left_range.upper) == Some(Ordering::Less)
                                })
                        } else if right_range.upper.compare(integer, &left_range.upper)
                            == Some(Ordering::Less)
                        {
                            Some(right_range.upper.clone())
                        } else {
                            None
                        }
                    };
                    if let Some(req) = new_left_upper
                        && let Some(Some(slot)) = intervals.get_mut(left_id)
                    {
                        slot.upper = req;
                        if let Some(Some(left_slot)) = var_slots.get(left_id)
                            && upper_offsets[*left_slot] < upper_offsets[*left_slot + 1]
                            && !in_worklist[*left_slot]
                            && pop_counts[*left_slot] < 4
                        {
                            in_worklist[*left_slot] = true;
                            worklist.push_back(*left_slot);
                        }
                    }
                }
            }
        }
        let mut seeds = Vec::with_capacity(touched.len());
        for value in touched {
            if self.definitions.get(value).is_some_and(Option::is_some) {
                continue;
            }
            let Some(range) = intervals
                .get(value)
                .cloned()
                .flatten()
                .and_then(Interval::nonempty)
            else {
                continue;
            };
            let value_excluded = excluded_for(value, range.integer);
            let is_excluded = |candidate: &BoundLiteral| {
                !value_excluded.is_empty()
                    && value_excluded.iter().any(|(_, _, ex)| ex == candidate)
            };
            let [lower, upper] = [false, true].map(|upper| {
                let mut endpoint = range.endpoint(upper).clone();
                while is_excluded(&endpoint) {
                    endpoint = endpoint.stepped(
                        range.integer,
                        if upper {
                            Direction::Upper
                        } else {
                            Direction::Lower
                        },
                    )?;
                }
                let inside = endpoint.compare(range.integer, &range.lower)? != Ordering::Less
                    && endpoint.compare(range.integer, &range.upper)? != Ordering::Greater;
                inside.then(|| endpoint.scalar(range.integer)).flatten()
            });
            let interior =
                interior_point(range.integer, &range.lower, &range.upper).and_then(|mut mid| {
                    while is_excluded(&mid) {
                        mid = mid.stepped(range.integer, Direction::Lower)?;
                    }
                    let inside = mid.compare(range.integer, &range.lower)? != Ordering::Less
                        && mid.compare(range.integer, &range.upper)? != Ordering::Greater;
                    inside.then(|| mid.scalar(range.integer)).flatten()
                });
            seeds.push(Seed {
                value,
                endpoints: [lower, upper, interior],
            });
        }
        seeds
    }

    /// Build full-carrier `[min, max, interior]` seeds for an unconstrained
    /// fixed-width computational integer input so mixed-corner counterexample
    /// checks explore boundary combinations such as `(0, MAX)`.
    pub(super) fn unconstrained_seed(&self, value: ValueId) -> Option<Seed> {
        if self.definitions.get(value).is_some_and(Option::is_some) {
            return None;
        }
        let integer = self.values.scalar_type(value)?.as_integer()?;
        if !integer.is_computational() || integer.bits().is_none() {
            return None;
        }
        let range = Interval::carrier(integer)?;
        let lower = range.lower.scalar(integer);
        let upper = range.upper.scalar(integer);
        let interior = interior_point(integer, &range.lower, &range.upper)
            .and_then(|point| point.scalar(integer));
        if lower.is_none() && upper.is_none() {
            return None;
        }
        Some(Seed {
            value,
            endpoints: [lower, upper, interior],
        })
    }
}
