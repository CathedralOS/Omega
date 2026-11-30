//! A difference constraint relates two fixed integer values with unit
//! coefficients. Keep the carrier with the value for certificate replay.
use super::{IntegerMathTerm as Term, Proposition};
use bignum::BigInt;
use semantic_vocabulary::{
    IntegerCarrier, IntegerMathLiteral, IntegerType, IntegerValue, ScalarTerm, ValueId,
};

#[derive(Clone)]
pub(super) struct Subject {
    pub id: ValueId,
    ty: IntegerType,
}

impl Subject {
    fn new(id: ValueId, ty: IntegerType) -> Option<Self> {
        (ty.carrier() == IntegerCarrier::Fixed && !ty.is_address()).then_some(Self { id, ty })
    }

    pub fn shifted(&self, offset: &BigInt) -> Term {
        let base = Term::MathValue {
            value: self.id,
            source_type: self.ty,
        };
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
    // A path sum may exceed the largest individual literal.
    let unsigned = |magnitude| Term::literal(IntegerValue::Unsigned(magnitude));
    let mut words = offset.magnitude_words().iter().rev().copied();
    let first = unsigned(u128::from(words.next().expect("nonzero integer")));
    let magnitude = words.fold(first, |higher, word| {
        let higher = Term::Multiply(Box::new(higher), Box::new(unsigned(1 << 64)));
        Term::Add(Box::new(higher), Box::new(unsigned(u128::from(word))))
    });
    if offset.is_negative() {
        Term::Subtract(Box::new(unsigned(0)), Box::new(magnitude))
    } else {
        magnitude
    }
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
        let (id, ty, offset) = proof_admission::integer_subject_offset(term)?;
        Some(Self {
            subject: Subject::new(id, ty)?,
            offset,
        })
    }

    fn scalar(term: &ScalarTerm) -> Option<Self> {
        match term {
            ScalarTerm::Value { id, scalar_type } => Some(Self {
                subject: Subject::new(*id, scalar_type.as_integer()?)?,
                offset: BigInt::zero(),
            }),
            ScalarTerm::Integer { .. } => None,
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

    pub fn positive_start(&self) -> Option<ValueId> {
        match self.required().cmp(&BigInt::zero()) {
            std::cmp::Ordering::Greater => Some(self.left.subject.id),
            std::cmp::Ordering::Less if self.relation == Relation::Equal => {
                Some(self.right.subject.id)
            }
            _ => None,
        }
    }

    pub fn outgoing(&self, at: ValueId) -> impl Iterator<Item = (ValueId, BigInt, bool)> {
        let forward =
            (self.left.subject.id == at).then(|| (self.right.subject.id, self.required(), false));
        let backward = (self.relation == Relation::Equal && self.right.subject.id == at)
            .then(|| (self.left.subject.id, self.required().negate(), true));
        forward.into_iter().chain(backward)
    }

    pub fn ordinary(&self) -> bool {
        self.left.offset.is_zero() && self.right.offset.is_zero()
    }
}
