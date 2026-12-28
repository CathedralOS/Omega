// Support for `premise_order`: parses integer order and equality propositions
// into unit-coefficient difference constraints (`subject + offset`) while
// preserving each value's carrier type for proof reconstruction.
use super::{IntegerMathTerm as Term, Proposition};
use bignum::BigInt;
use semantic_vocabulary::{IntegerType, ScalarTerm, ValueId};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Subject {
    Value(ValueId, IntegerType), // Computational integer value paired with its carrier type.
    Zero, // Shared mathematical zero; all literal endpoints are offsets from here.
}

impl Subject {
    fn new(id: ValueId, value_type: IntegerType) -> Option<Self> {
        value_type
            .is_computational()
            .then_some(Self::Value(id, value_type))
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
    Term::big_literal(offset)
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Relation {
    Equal,
    LessOrEqual,
    LessThan,
}

pub(super) struct Endpoint {
    pub subject: Subject, // Either a `Value` or `Subject::Zero` for a closed constant.
    pub offset: BigInt,   // Exact mathematical constant added to `subject`.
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
                let (value_type, offset) = term.integer_big()?;
                value_type.is_computational().then_some(Self {
                    subject: Subject::Zero,
                    offset,
                })
            }
            term @ semantic_vocabulary::ScalarTerm::DeclarationApplication { .. }
            | term @ semantic_vocabulary::ScalarTerm::Application { .. }
            | term @ semantic_vocabulary::ScalarTerm::StructuralRead { .. }
            | term @ semantic_vocabulary::ScalarTerm::IeeeFloatLiteral(_)
            | term @ semantic_vocabulary::ScalarTerm::BooleanField { .. }
            | term @ semantic_vocabulary::ScalarTerm::IntegerField { .. }
            | term @ semantic_vocabulary::ScalarTerm::IeeeFloatField { .. }
            | term @ semantic_vocabulary::ScalarTerm::ViewExtent { .. }
            | term @ semantic_vocabulary::ScalarTerm::Boolean(_)
            | term @ semantic_vocabulary::ScalarTerm::BooleanNot { .. }
            | term @ semantic_vocabulary::ScalarTerm::BooleanEqual { .. }
            | term @ semantic_vocabulary::ScalarTerm::IntegerEqual { .. }
            | term @ semantic_vocabulary::ScalarTerm::IntegerLessThan { .. }
            | term @ semantic_vocabulary::ScalarTerm::IntegerLessOrEqual { .. }
            | term @ semantic_vocabulary::ScalarTerm::IntegerBitwiseAnd { .. }
            | term @ semantic_vocabulary::ScalarTerm::IntegerBitwiseNot { .. }
            | term @ semantic_vocabulary::ScalarTerm::IntegerWiden { .. }
            | term @ semantic_vocabulary::ScalarTerm::IntegerExactCast { .. }
            | term @ semantic_vocabulary::ScalarTerm::IntegerBitwiseOr { .. }
            | term @ semantic_vocabulary::ScalarTerm::IntegerBitwiseXor { .. }
            | term @ semantic_vocabulary::ScalarTerm::WrappingIntegerShiftLeft { .. }
            | term @ semantic_vocabulary::ScalarTerm::WrappingIntegerShiftRight { .. }
            | term @ semantic_vocabulary::ScalarTerm::ExactIntegerShiftLeft { .. }
            | term @ semantic_vocabulary::ScalarTerm::ExactIntegerShiftRight { .. }
            | term @ semantic_vocabulary::ScalarTerm::ExactIntegerAdd { .. }
            | term @ semantic_vocabulary::ScalarTerm::ExactIntegerSubtract { .. }
            | term @ semantic_vocabulary::ScalarTerm::ExactIntegerMultiply { .. }
            | term @ semantic_vocabulary::ScalarTerm::ExactIntegerDivide { .. }
            | term @ semantic_vocabulary::ScalarTerm::ExactIntegerRemainder { .. }
            | term @ semantic_vocabulary::ScalarTerm::WrappingIntegerDivide { .. }
            | term @ semantic_vocabulary::ScalarTerm::WrappingIntegerRemainder { .. }
            | term @ semantic_vocabulary::ScalarTerm::SaturatingIntegerDivide { .. }
            | term @ semantic_vocabulary::ScalarTerm::SaturatingIntegerRemainder { .. }
            | term @ semantic_vocabulary::ScalarTerm::WrappingIntegerAdd { .. }
            | term @ semantic_vocabulary::ScalarTerm::SaturatingIntegerAdd { .. }
            | term @ semantic_vocabulary::ScalarTerm::WrappingIntegerSubtract { .. }
            | term @ semantic_vocabulary::ScalarTerm::SaturatingIntegerSubtract { .. }
            | term @ semantic_vocabulary::ScalarTerm::WrappingIntegerMultiply { .. }
            | term @ semantic_vocabulary::ScalarTerm::SaturatingIntegerMultiply { .. }
            | term @ semantic_vocabulary::ScalarTerm::ByteSequencePredicate { .. }
            | term @ semantic_vocabulary::ScalarTerm::IeeeFloatBits { .. } => {
                Self::math(&Term::embed(term.clone())?)
            }
        }
    }
}

pub(super) struct Edge {
    pub left: Endpoint,     // Lower side (`left R right`).
    pub right: Endpoint,    // Upper side (`left R right`).
    pub relation: Relation, // `Equal`, `LessOrEqual`, or `LessThan`.
}

impl Edge {
    pub fn of(proposition: &Proposition) -> Option<Self> {
        use Relation::{Equal, LessOrEqual, LessThan};
        let (left, right, relation) = match proposition {
            Proposition::IntegerMathEqual(left_term, right_term) => (
                Endpoint::math(left_term)?,
                Endpoint::math(right_term)?,
                Equal,
            ),
            Proposition::IntegerMathLessThan(left_term, right_term) => (
                Endpoint::math(left_term)?,
                Endpoint::math(right_term)?,
                LessThan,
            ),
            Proposition::IntegerMathLessOrEqual(left_term, right_term) => (
                Endpoint::math(left_term)?,
                Endpoint::math(right_term)?,
                LessOrEqual,
            ),
            Proposition::Equal(left_term, right_term) => (
                Endpoint::scalar(left_term)?,
                Endpoint::scalar(right_term)?,
                Equal,
            ),
            Proposition::LessThan(left_term, right_term) => (
                Endpoint::scalar(left_term)?,
                Endpoint::scalar(right_term)?,
                LessThan,
            ),
            Proposition::LessOrEqual(left_term, right_term) => (
                Endpoint::scalar(left_term)?,
                Endpoint::scalar(right_term)?,
                LessOrEqual,
            ),
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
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
            | Proposition::ModelSpecificWritten { .. } => return None,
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
            std::cmp::Ordering::Less | std::cmp::Ordering::Equal => None,
        }
    }

    pub fn ordinary(&self) -> bool {
        self.left.offset.is_zero() && self.right.offset.is_zero()
    }
}
