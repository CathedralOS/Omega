//! Integer ranges propose concrete assignments for optional bound searches.
//! Only an assignment satisfying the original premises can exclude a bound.

use super::*;

#[derive(Clone)]
pub(super) struct Interval {
    integer: IntegerType,
    lower: BoundLiteral,
    upper: BoundLiteral,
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
                    _ => Self::new(integer, limit, self.upper.clone()),
                };
                self.intersect(range).nonempty()
            }
            _ => Some(self.clone()),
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
        _ => None,
    }
}

fn interior_point(
    integer: IntegerType,
    lower: &BoundLiteral,
    upper: &BoundLiteral,
) -> Option<BoundLiteral> {
    match (lower.compact(), upper.compact()) {
        (Some(IntegerValue::Unsigned(lo)), Some(IntegerValue::Unsigned(hi))) => {
            let span = hi.checked_sub(lo)?;
            if span < 2 {
                return None;
            }
            let offset = (span / 2).min(1024);
            let candidate = IntegerValue::Unsigned(lo + offset);
            integer
                .admits(candidate)
                .then_some(BoundLiteral::from(candidate))
        }
        (Some(IntegerValue::Signed(lo)), Some(IntegerValue::Signed(hi))) => {
            let span = hi.checked_sub(lo)?;
            if span < 2 {
                return None;
            }
            let offset = (span / 2).min(1024);
            let candidate = IntegerValue::Signed(lo + offset);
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
                p @ Proposition::Disjunction(_) => carrier.project(p, subject),
                _ => None,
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
                        (Some(l), Some(r)) => (l, r, false, false),
                        _ => continue,
                    }
                }
                Proposition::IntegerMathLessThan(left, right) => {
                    match (scalar_value_in_math(left), scalar_value_in_math(right)) {
                        (Some(l), Some(r)) => (l, r, false, true),
                        _ => continue,
                    }
                }
                _ => continue,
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
                    _ => {}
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
        // Step lower/upper endpoints past exclusions before relaxing variable
        // orders so e.g. `k != 0, k != 1, k < limit` lifts `limit.lower` past 2.
        if !excluded.is_empty() {
            for &value in &touched {
                let Some(Some(range)) = intervals.get_mut(value) else {
                    continue;
                };
                while excluded
                    .iter()
                    .any(|(id, ty, ex)| *id == value && *ty == range.integer && *ex == range.lower)
                {
                    let Some(next) = range.lower.stepped(range.integer, Direction::Lower) else {
                        break;
                    };
                    range.lower = next;
                }
                while excluded
                    .iter()
                    .any(|(id, ty, ex)| *id == value && *ty == range.integer && *ex == range.upper)
                {
                    let Some(next) = range.upper.stepped(range.integer, Direction::Upper) else {
                        break;
                    };
                    range.upper = next;
                }
            }
        }
        if !var_orders.is_empty() {
            for _ in 0..4 {
                let mut changed = false;
                for &(left_id, right_id, integer, strict) in &var_orders {
                    let (new_right_lower, new_left_upper) = {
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
                        let new_right_lower = if strict {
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
                        };
                        let new_left_upper = if strict {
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
                        };
                        (new_right_lower, new_left_upper)
                    };
                    if let Some(req) = new_right_lower
                        && let Some(Some(slot)) = intervals.get_mut(right_id)
                    {
                        slot.lower = req;
                        changed = true;
                    }
                    if let Some(req) = new_left_upper
                        && let Some(Some(slot)) = intervals.get_mut(left_id)
                    {
                        slot.upper = req;
                        changed = true;
                    }
                }
                if !changed {
                    break;
                }
            }
        }
        let has_excluded = !excluded.is_empty();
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
            let is_excluded = |candidate: &BoundLiteral| {
                has_excluded
                    && excluded
                        .iter()
                        .any(|(id, ty, ex)| *id == value && *ty == range.integer && ex == candidate)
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
}
