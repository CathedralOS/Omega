use crate::read::refuse_at;
/*
`clause_term` reads every term a clause writes: an operand of a comparison
in a `requires` or `ensures`, a domain or data predicate, the body of a
transparent `let` definition, a logical invocation input, an argument of a
clause call and an operand of Identity. It is the only reader of each term
form, so a form it serves is served at every one of those positions.

The clause's `ClauseScope` says what each name denotes where the clause
stands: a formal's input value, a logical input, a value parameter bound to
its argument, `result`, or a field of the value a data clause is about. The
caller says which sort of term it needs (`ClauseUse`): a carrier value
(`Scalar`), a mathematical integer (`Integer`), a general operand of Identity
or of a clause application (`Operand`), a proposition or a proof-relevant
type. A refusal here states why the form has no term of that sort, or why
the name has no meaning in that scope, never which reader the clause reached.
*/

use crate::source_state::expression::{
    BinaryOperator, ExpressionHandle, ExpressionNode, UnaryOperator,
};
use semantic_vocabulary::{
    CanonicalStructuralPathSegment, ClauseCarrier, ClauseDeclaration, ClauseOperand, ClauseValue,
    IntegerMathLiteral, IntegerMathTerm, MachineId, Proposition, ScalarTerm, ScalarType,
};
use symbols::{SymbolHandle, SymbolKind};
use terminal_check_tables::{Checked, Construct};

use crate::body::{Qualification, ValueType};
use crate::read::Program;
use crate::read::authority::Access;
use crate::read::contracts::{ClauseScope, ResultTerm, formal_place, static_read_path};
use crate::read::types::{OPEN_CARRIER_FAMILY, TypeTruth};
use crate::{SourceOrigin, Unserved, reject};

/// The sort of term the caller needs.
pub(in crate::read) enum ClauseUse<'a> {
    /// A value of the written carrier, recorded in the clause's value table.
    Operand(ValueType, &'a mut Vec<ClauseValue>),
    /// An abstract application's value at the carrier its declaration
    /// returns, recorded in the clause's value table.
    InferredOperand(&'a mut Vec<ClauseValue>),
    Proposition,
    ProofRelevantType,
    /// A carrier value. An anonymous literal lands in the given carrier.
    Scalar(Option<ScalarType>),
    /// The carrier value of a call: what the selected declaration returns,
    /// or what the called machine's body computes. A result or field
    /// declaration supplies the expected type of its expression.
    Value(Option<ValueType>),
    /// An exact core Nat projection with a nonnegative integer denotation.
    Natural,
    /// A closed natural equation over its declaration inputs. Mark each
    /// input read so the caller can account for every formation obligation.
    NaturalEquation(&'a mut [(SymbolHandle, IntegerMathTerm, bool)]),
    /// A mathematical integer, which no carrier bounds.
    Integer,
}

pub(in crate::read) enum ClauseTerm {
    Operand(u32),
    TypeParameter(u32),
    Proposition(Proposition),
    Scalar(ScalarTerm, ValueType),
    Place(semantic_vocabulary::StructuralCaseSubject, ValueType),
    Constructed(ValueType, Vec<ClauseTerm>),
    Integer(IntegerMathTerm),
}

impl ClauseTerm {
    pub(in crate::read) fn type_body(
        self,
        id: MachineId,
    ) -> Checked<terminal_psi::MathematicalPredicateBody> {
        match self {
            Self::Proposition(body) => {
                Ok(terminal_psi::MathematicalPredicateBody::Proposition(body))
            }
            Self::TypeParameter(slot) => {
                Ok(terminal_psi::MathematicalPredicateBody::TypeParameter(slot))
            }
            _ => Err(crate::publication::identity(
                id,
                "expected a proof-relevant mathematical type",
            )),
        }
    }

    fn from_type(body: terminal_psi::MathematicalPredicateBody) -> Self {
        match body {
            terminal_psi::MathematicalPredicateBody::Proposition(body) => Self::Proposition(body),
            terminal_psi::MathematicalPredicateBody::TypeParameter(slot) => {
                Self::TypeParameter(slot)
            }
        }
    }

    pub(in crate::read) fn operand(self, id: MachineId) -> Checked<u32> {
        match self {
            Self::Operand(position) => Ok(position),
            _ => Err(reject(
                id,
                SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                "expected a value operand of Identity",
            )),
        }
    }

    pub(in crate::read) fn scalar(self, id: MachineId) -> Checked<(ScalarTerm, ValueType)> {
        match self {
            Self::Scalar(term, value_type) => Ok((term, value_type)),
            _ => Err(reject(
                id,
                SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                "expected a scalar operand",
            )),
        }
    }

    pub(in crate::read) fn integer(self, id: MachineId) -> Checked<IntegerMathTerm> {
        match self {
            Self::Integer(term) => Ok(term),
            _ => Err(crate::publication::identity(
                id,
                "expected a mathematical integer",
            )),
        }
    }
}

mod applied_operations;
mod mathematical_callees;
mod term;
