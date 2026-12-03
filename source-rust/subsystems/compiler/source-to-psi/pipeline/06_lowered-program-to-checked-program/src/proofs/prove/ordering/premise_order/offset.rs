//! A difference constraint relates two fixed integer values with unit
//! coefficients. Keep the carrier with the value for certificate replay.
use super::{IntegerMathTerm as Term, Proposition};
use bignum::BigInt;
use semantic_vocabulary::{IntegerMathLiteral, IntegerSign, IntegerType, ScalarTerm, ValueId};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Subject {
    Value(ValueId, IntegerType),
    /// All literal endpoints are offsets from the same mathematical zero.
    Zero,
}

impl Subject {
    fn new(id: ValueId, ty: IntegerType) -> Option<Self> {
        ty.is_computational().then_some(Self::Value(id, ty))
    }

    pub fn shifted(&self, offset: &BigInt) -> Term {
        let Self::Value(value, source_type) = *self else {
            return constant(offset);
        };
        let base = Term::MathValue { value, source_type };
        if offset.is_zero() {
            base
        } else {
            Term::Add(Box::new(base), Box::new(constant(offset)))
        }
    }
}

pub(super) fn constant(offset: &BigInt) -> Term {
    if let Some(magnitude) = offset.abs().to_u128() {
        return Term::IntegerLiteral(
            IntegerMathLiteral::new(offset.is_negative(), magnitude).expect("canonical integer"),
        );
    }
    // A sum of offsets can exceed every fixed carrier on the path.
    let literal =
        ScalarTerm::integer_literal(IntegerType::unbounded(IntegerSign::Signed), offset.clone())
            .expect("the unbounded signed carrier admits every integer");
    Term::Embed(Box::new(literal))
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Relation {
    Equal,
    LessOrEqual,
    LessThan,
}

pub(super) struct Endpoint {
    pub subject: Subject,
    pub offset: BigInt,
}

impl Endpoint {
    fn math(term: &Term) -> Option<Self> {
        if let Some((id, ty, offset)) = proof_admission::integer_subject_offset(term) {
            return Some(Self {
                subject: Subject::new(id, ty)?,
                offset,
            });
        }
        Some(Self {
            subject: Subject::Zero,
            offset: proof_admission::ClosedIntegerEvaluator::default()
                .evaluate_closed(term)
                .ok()??,
        })
    }

    fn scalar(term: &ScalarTerm) -> Option<Self> {
        match term {
            ScalarTerm::Value { id, scalar_type } => Some(Self {
                subject: Subject::new(*id, scalar_type.as_integer()?)?,
                offset: BigInt::zero(),
            }),
            semantic_vocabulary::scalar_integer_literal!() => {
                let (ty, offset) = term.integer_big()?;
                ty.is_computational().then_some(Self {
                    subject: Subject::Zero,
                    offset,
                })
            }
            term => Self::math(&Term::embed(term.clone())?),
        }
    }
}

pub(super) struct Edge {
    pub left: Endpoint,
    pub right: Endpoint,
    pub relation: Relation,
}

impl Edge {
    pub fn of(proposition: &Proposition) -> Option<Self> {
        use Relation::{Equal, LessOrEqual, LessThan};
        let (left, right, relation) = match proposition {
            Proposition::IntegerMathEqual(l, r) => (Endpoint::math(l)?, Endpoint::math(r)?, Equal),
            Proposition::IntegerMathLessThan(l, r) => {
                (Endpoint::math(l)?, Endpoint::math(r)?, LessThan)
            }
            Proposition::IntegerMathLessOrEqual(l, r) => {
                (Endpoint::math(l)?, Endpoint::math(r)?, LessOrEqual)
            }
            Proposition::Equal(l, r) => (Endpoint::scalar(l)?, Endpoint::scalar(r)?, Equal),
            Proposition::LessThan(l, r) => (Endpoint::scalar(l)?, Endpoint::scalar(r)?, LessThan),
            Proposition::LessOrEqual(l, r) => {
                (Endpoint::scalar(l)?, Endpoint::scalar(r)?, LessOrEqual)
            }
            _ => return None,
        };
        Some(Self {
            left,
            right,
            relation,
        })
    }

    pub fn required(&self) -> BigInt {
        let delta = self.left.offset.sub(&self.right.offset);
        if self.relation == Relation::LessThan {
            delta.add(&BigInt::from_u64(1))
        } else {
            delta
        }
    }

    pub fn positive_start(&self) -> Option<Subject> {
        match self.required().cmp(&BigInt::zero()) {
            std::cmp::Ordering::Greater => Some(self.left.subject),
            std::cmp::Ordering::Less if self.relation == Relation::Equal => {
                Some(self.right.subject)
            }
            _ => None,
        }
    }

    pub fn outgoing(&self, at: Subject) -> impl Iterator<Item = (Subject, BigInt, bool)> {
        let forward =
            (self.left.subject == at).then(|| (self.right.subject, self.required(), false));
        let backward = (self.relation == Relation::Equal && self.right.subject == at)
            .then(|| (self.left.subject, self.required().negate(), true));
        forward.into_iter().chain(backward)
    }

    pub fn ordinary(&self) -> bool {
        self.left.offset.is_zero() && self.right.offset.is_zero()
    }
}
