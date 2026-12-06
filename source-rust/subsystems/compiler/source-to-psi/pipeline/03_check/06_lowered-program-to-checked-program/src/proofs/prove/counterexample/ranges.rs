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
    pub(super) endpoints: [Option<ScalarTerm>; 2],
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

    /// Collect scalar restrictions once. Both assignments use the same facts,
    /// including literals excluded by a fact such as x < 3 or 3 < x.
    pub(super) fn integer_seeds(&self) -> Vec<Seed> {
        let mut intervals = self.definitions.like(None::<Interval>);
        let mut touched = Vec::new();
        let mut excluded = Vec::new();
        for fact in &self.facts {
            let proposition = fact.proposition();
            let (left, right, exclusion) = match proposition {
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
                    (left, right, true)
                }
                Proposition::LessOrEqual(left, right) | Proposition::LessThan(left, right) => {
                    (left, right, false)
                }
                _ => continue,
            };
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
            let endpoints = [false, true].map(|upper| {
                let mut endpoint = range.endpoint(upper).clone();
                while excluded.iter().any(|(id, ty, excluded)| {
                    *id == value && *ty == range.integer && *excluded == endpoint
                }) {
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
            seeds.push(Seed { value, endpoints });
        }
        seeds
    }
}
