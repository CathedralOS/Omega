/*
Data indexed by values.

`data Vector<Length: u64, Total: u64> requires .. { case Nil; case
Cons(previous: u64, previous_total: u64, head: u64, tail [erased]:
Vector<previous, previous_total>); }` contains itself, so it has no layout
and no value of it is stored: a value is evidence that such a list exists.
Its parameters are values, and the type a case holds of itself is the
declaration at other values (`Vector<previous, previous_total>`), so the
declaration is a family of types, one per choice of its parameters
(wiki/spec/proofs/inductive_profile.md, "Derived indexed families").

It is read here for the mathematical signature: the parameters as the
family's indices, each case with its payload values and the index every
child sits at, and the declaration's `requires`, which say what a value of
each case needs of the indices and its payload. In the bodies the
mathematical reader reads, every application of the declaration is one
record type; which index a value is at is the signature's to track.

A theorem over such data is a machine that returns nothing and takes one
erased value of it:

    machine vector_bound<Length: u64, Total: u64>(evidence [erased]: Vector<Length, Total>)
    ensures embed(Total) <= 10 * embed(Length)
    {
        transition evidence {
            Vector::Nil { .. } -> done(),
            Vector::Cons { previous, previous_total, head, tail, .. } -> step(previous, previous_total, head, tail)
        }
        machine done() requires Length == 0 && Total == 0 {}
        machine step(previous: u64, .., tail [erased]: Vector<previous, previous_total>)
        requires .. { vector_bound::<previous, previous_total>(tail); }
    }

Its body is an induction over the evidence and is not lowered. It is read
here as, for each case of the data, what the step that case calls requires
and which children the step cites the theorem at. Only this shape is read:
one dispatch on the evidence with one arm per case, each arm ending or
calling a machine declared inside the theorem with the case's own payload,
and that machine's body a list of calls of the theorem at a child.
*/

use semantic_vocabulary::{
    IntegerType, Proposition, ScalarTerm, ScalarType, StructuralCaseId, StructuralCaseSubject,
    StructuralFieldId, StructuralTypeId,
};
use source_text::SourceSpan;
use symbols::SymbolHandle;

/// What a machine that runs does with evidence of indexed data: each value
/// it builds, checked to be passed and held only at the index it has.
#[derive(Debug, Clone)]
pub(crate) struct EvidenceUse {
    pub(crate) machine: SymbolHandle,
    pub(crate) name: String,
    /// The machine's value parameters, in declared order.
    pub(crate) parameters: Vec<FamilyValue>,
    /// What the machine requires of its value parameters: parameter `i` is
    /// the scalar value numbered `i + 1`. A requirement about anything else
    /// is left out; it is no hypothesis here.
    pub(crate) requires: Vec<Proposition>,
    pub(crate) constructions: Vec<Construction>,
    pub(crate) index_equalities: Vec<IndexEquality>,
}

/// One index equality obligation between two computed indices of the same
/// indexed family, proved via `LawProof::Integers`.
#[derive(Debug, Clone)]
pub(crate) struct IndexEquality {
    pub(crate) left: EvidenceTerm,
    pub(crate) right: EvidenceTerm,
    pub(crate) source: Option<SourceSpan>,
}

/// One value of indexed data a machine builds with a case literal.
#[derive(Debug, Clone)]
pub(crate) struct Construction {
    pub(crate) record: StructuralTypeId,
    /// The case's position in the family.
    pub(crate) case: usize,
    /// The index the value is declared at.
    pub(crate) at: Vec<EvidenceTerm>,
    /// The payload values, in declared order.
    pub(crate) payload: Vec<EvidenceTerm>,
    pub(crate) source: Option<SourceSpan>,
}

/// An index or payload value where a running machine names evidence: one
/// of the machine's own value parameters, a number, or integer arithmetic.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum EvidenceTerm {
    Parameter(u32),
    Literal(i128),
    Binary(IndexOp, Box<EvidenceTerm>, Box<EvidenceTerm>),
}

use crate::body::ValueType;

/// A data declaration indexed by values, as the signature needs it.
#[derive(Debug, Clone)]
pub(crate) struct FamilyRecord {
    pub(crate) record: StructuralTypeId,
    pub(crate) declaration: SymbolHandle,
    /// The declaration's value parameters, in declared order.
    pub(crate) indices: Vec<FamilyValue>,
    /// The declaration's type parameters, each with its position among all
    /// the declared parameters. No clause of the family can say anything of
    /// a value of such a type and no index depends on one, so the
    /// signature's family leaves them out: forgetting the types and the
    /// values of them maps every value of the declared data to a value of
    /// that family at the same index, and a theorem about the indices holds
    /// whatever the types are. That the types agree where evidence is built
    /// or passed is typed preparation's check, as for any generic data.
    pub(crate) types: Vec<(u32, SymbolHandle)>,
    pub(crate) cases: Vec<FamilyCase>,
    /// The declaration's `requires`: the value itself is the data subject,
    /// and parameter `i` is the scalar value numbered `i + 1`.
    pub(crate) requires: Vec<Proposition>,
}

impl FamilyRecord {
    /// How many parameters the declaration has, values and types.
    pub(super) fn arity(&self) -> usize {
        self.indices.len() + self.types.len()
    }

    /// The type parameter declared at `position`, when that parameter is a
    /// type.
    pub(super) fn type_at(&self, position: usize) -> Option<SymbolHandle> {
        let position = u32::try_from(position).ok()?;
        let index = self
            .types
            .binary_search_by_key(&position, |(declared, _)| *declared)
            .ok()?;
        Some(self.types[index].1)
    }
}

/// An index of a family or a payload value of one of its cases.
#[derive(Debug, Clone)]
pub(crate) struct FamilyValue {
    pub(crate) symbol: SymbolHandle,
    pub(crate) name: String,
    pub(crate) domain: FamilyDomain,
    /// The field of the case this value is, for a payload value.
    pub(crate) field: Option<StructuralFieldId>,
}

/// What an index or a payload value of a family ranges over: an integer,
/// or mathematical data (`data Lookup<C: Ctx, T: Ty>`, a derivation indexed
/// by a context and a type).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum FamilyDomain {
    Integer(IntegerType),
    Data(StructuralTypeId),
}

impl FamilyValue {
    /// The integer type the value holds, when it is an integer.
    pub(crate) fn integer(&self) -> Option<IntegerType> {
        match self.domain {
            FamilyDomain::Integer(integer) => Some(integer),
            FamilyDomain::Data(_) => None,
        }
    }

    /// The value as a clause names it: an integer is the scalar `scalar`
    /// says it is, and data is the input at `subject`.
    pub(super) fn binding(
        &self,
        scalar: impl FnOnce(IntegerType) -> ScalarTerm,
        subject: impl FnOnce() -> StructuralCaseSubject,
    ) -> IndexBinding {
        match self.domain {
            FamilyDomain::Integer(integer) => IndexBinding::Scalar(self.symbol, scalar(integer)),
            FamilyDomain::Data(record) => {
                IndexBinding::Data(self.symbol, ValueType::record(record), subject())
            }
        }
    }
}

/// How a clause over a family names one of its values.
pub(super) enum IndexBinding {
    Scalar(SymbolHandle, ScalarTerm),
    Data(SymbolHandle, ValueType, StructuralCaseSubject),
}

/// The place that stands for index `position` of a family when it is
/// data, in a clause over the family: after `self`, which is place 1
/// (`body::self_place`).
pub(crate) fn index_place(position: usize) -> Option<semantic_vocabulary::PlaceId> {
    semantic_vocabulary::PlaceId::new(position as u64 + 2)
}

#[derive(Debug, Clone)]
pub(crate) struct FamilyCase {
    pub(crate) symbol: SymbolHandle,
    pub(crate) name: String,
    pub(crate) case: StructuralCaseId,
    /// The payload fields that are values, in declared order.
    pub(crate) payload: Vec<FamilyValue>,
    /// The payload fields whose type is one of the family's type
    /// parameters. A literal writes them; the signature's family has none.
    pub(crate) carried: Vec<SymbolHandle>,
    /// The payload fields that are values of the family itself, in declared
    /// order.
    pub(crate) children: Vec<FamilyChild>,
}

/// A value of the family held by one of its cases.
#[derive(Debug, Clone)]
pub(crate) struct FamilyChild {
    pub(crate) symbol: SymbolHandle,
    /// The index the child sits at: one term per index of the family.
    pub(crate) at: Vec<FamilyTerm>,
}

/// An integer operator in a computed index (`Length + 1`, `Length - 1`, `2 * N`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum IndexOp {
    Add,
    Sub,
    Mul,
}

/// What a type argument of the family is, where a case or a formal names
/// the family at arguments.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum FamilyTerm {
    /// The declaration's own parameter at this position.
    Index(u32),
    /// The payload value at this position of the case that holds the child.
    Payload(u32),
    Literal(i128),
    /// Any other name: a formal or a local of the machine that names the
    /// type, by its symbol.
    Name(SymbolHandle),
    Binary(IndexOp, Box<FamilyTerm>, Box<FamilyTerm>),
}

impl FamilyTerm {
    pub(super) fn map_names<E>(
        &self,
        f: &mut impl FnMut(SymbolHandle) -> Result<FamilyTerm, E>,
    ) -> Result<FamilyTerm, E> {
        Ok(match self {
            Self::Name(symbol) => f(*symbol)?,
            Self::Binary(op, left, right) => Self::Binary(
                *op,
                Box::new(left.map_names(f)?),
                Box::new(right.map_names(f)?),
            ),
            other => other.clone(),
        })
    }

    pub(super) fn try_to_evidence<E>(
        &self,
        f: &mut impl FnMut(&FamilyTerm) -> Result<EvidenceTerm, E>,
    ) -> Result<EvidenceTerm, E> {
        match self {
            Self::Binary(op, left, right) => Ok(EvidenceTerm::Binary(
                *op,
                Box::new(left.try_to_evidence(f)?),
                Box::new(right.try_to_evidence(f)?),
            )),
            leaf => f(leaf),
        }
    }
}

/// A theorem over a family, as the signature needs it.
#[derive(Debug, Clone)]
pub(crate) struct FamilyTheorem {
    pub(crate) record: StructuralTypeId,
    /// What the theorem guarantees of the indices: index `i` is the scalar
    /// value numbered `i + 1`, as in the family's `requires`.
    pub(crate) ensures: Vec<Proposition>,
    /// Each `ensures` clause as authored. A theorem over a family indexed
    /// by data states no contract of its own signature, so the signature's
    /// names do not hold these.
    pub(crate) ensures_text: Vec<crate::ClauseText>,
    /// One per case of the family, in declared order.
    pub(crate) cases: Vec<FamilyTheoremCase>,
    /// What the theorem is ranked on. A theorem that cites itself has a rank.
    pub(crate) rank: Option<FamilyRank>,
}

/// What a theorem over indexed data is ranked on (`terminates by ..`).
/// termination.md, "Ranking": a ranking view may be "a proper subtree",
/// and contracts.md, "Citation and induction": "Proof/compile-time
/// recursion may rank on mathematical structure".
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum FamilyRank {
    /// One of the family's indices, by position, of an unsigned type
    /// (`terminates by Length`). Each cited child's value of it is shown
    /// to be smaller.
    Index(u32),
    /// The evidence itself (`terminates by evidence`). The theorem is cited
    /// only at a child of the case it dispatched on, which is a proper part
    /// of the evidence, so nothing more is owed.
    Evidence,
}

/// What a theorem's body does in one case of the family.
#[derive(Debug, Clone, Default)]
pub(crate) struct FamilyTheoremCase {
    /// What the step this case calls requires, over the indices and this
    /// case's payload, written as the family's `requires` write them.
    pub(crate) requires: Vec<Proposition>,
    /// For each child of the case, whether the step cites the theorem at it.
    pub(crate) cited: Vec<bool>,
    pub(crate) source: Option<SourceSpan>,
}

/// What a machine that runs holds in place of an erased value of indexed
/// data: an erased Boolean nothing reads. The value itself has no layout
/// and exists only for the checker, and what it is evidence of is the
/// mathematical signature's to check.
pub(in crate::read) fn evidence_witness() -> ValueType {
    ValueType::Scalar(ScalarType::Boolean, crate::body::Qualification::NONE)
}
