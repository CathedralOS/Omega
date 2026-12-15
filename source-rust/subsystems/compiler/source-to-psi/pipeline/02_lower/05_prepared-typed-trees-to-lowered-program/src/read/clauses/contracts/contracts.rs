use crate::read::refuse_at;
/*
The contract family of the reader: `requires`, `ensures` and `crashes` clauses
read into propositions over the formals, and the identity of the reserved
`result`. A data declaration's `requires` is read by the same clause reader,
with `self` and its fields as the names in scope (`ClauseScope::subject`).
*/

mod case_matches;
pub(in crate::read) use case_matches::ClauseMatchSubject;
mod identity_type;

use crate::body::Qualification;
use crate::source_state::domain::ProofFact;
use crate::source_state::expression::{
    BinaryOperator, ExpressionHandle, ExpressionNode, TableCallExpression, UnaryOperator,
};
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use semantic_vocabulary::{
    CanonicalStructuralPathSegment, IntegerMathTerm, MachineId, PlaceId, Proposition,
    ScalarReadProjection, ScalarTerm, ScalarType, StructuralCaseSubject, ValueId,
};
use symbols::SymbolHandle;
use terminal_check_tables::{Checked, Construct};

use crate::StorageShape;
use crate::body::ValueType;
use crate::canonical;
use crate::publication::identity as foreign_identity;
use crate::read::authority::Access;
use crate::read::clause_terms::{ClauseTerm, ClauseUse};
use crate::read::places::Member;
use crate::read::types::TypeTruth;
use crate::read::{Program, Slot};
use crate::{ClauseText, Piece, SourceOrigin, Unserved, reject};

impl Program<'_> {
    /// Read one authored callable predicate at the observation its contract
    /// chooses. Both ordinary and projected refinement signatures use this
    /// owner; naming a logical membership never introduces its own evidence.
    pub(in crate::read) fn contract_clause(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        fact: &ProofFact,
        requirement: bool,
    ) -> Checked<Option<(Proposition, ClauseText)>> {
        if let ProofFact::Membership(membership) = fact {
            return match scope.logical {
                Some(logical) => {
                    let ((clause, text), arguments) = self
                        .with_clause_arguments(id, |program| {
                            logical.membership_clause(program, scope, membership)
                        })?;
                    Ok(Some((
                        self.form_call_arguments(id, clause, arguments)?,
                        text,
                    )))
                }
                None => self.runtime_membership_clause(id, scope, membership),
            };
        }
        if let ProofFact::Proposition(application) = fact {
            return self.named_proposition(id, scope, application).map(Some);
        }
        let expression = self.fact(id, fact)?;
        if self.states_nothing(id, expression, requirement)? {
            let owner = self.contract_operator_owner(id, scope)?;
            let _ =
                self.read_static_truth(id, owner, expression, crate::read::types::Reading::Clause)?;
            return Ok(None);
        }
        Ok(Some((
            self.clause(id, scope, expression)?,
            self.clause_text(scope.slots, expression),
        )))
    }

    pub(in crate::read) fn clause(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        expression: ExpressionHandle,
    ) -> Checked<Proposition> {
        let (clause, arguments) = self.with_clause_arguments(id, |program| {
            program.check_executable_domain_tests(id, scope, expression)?;
            let mut operands = [None, None];
            let clause = program.read_clause(id, scope, expression, &mut operands)?;
            program.complete_contract_operator(id, scope, expression, operands)?;
            Ok(clause)
        })?;
        self.form_call_arguments(id, clause, arguments)
    }
}

fn compare_conditions(
    id: MachineId,
    left: Proposition,
    right: Proposition,
    comparison: BinaryOperator,
) -> Checked<Proposition> {
    if left == right {
        // The operands can contain projections or partial arithmetic. Keep
        // the predicate in the obligation so formation checks its terms.
        let reflexive = Proposition::Implication {
            premise: Box::new(left),
            conclusion: Box::new(right),
        };
        return Ok(if comparison == BinaryOperator::Equal {
            reflexive
        } else {
            Proposition::Implication {
                premise: Box::new(reflexive),
                conclusion: Box::new(Proposition::Falsehood),
            }
        });
    }
    let not = |condition: Proposition| Proposition::Implication {
        premise: Box::new(condition),
        conclusion: Box::new(Proposition::Falsehood),
    };
    let not_left = not(left.clone());
    let not_right = not(right.clone());
    let (first, second) = if comparison == BinaryOperator::Equal {
        (vec![left, right], vec![not_left, not_right])
    } else {
        (vec![left, not_right], vec![not_left, right])
    };
    let first = canonical::conjunction(first, id)?;
    let second = canonical::conjunction(second, id)?;
    canonical::disjunction(vec![first, second], id)
}

/// Names a clause is being read through, each standing for an expression.
/// For a named proposition: its declaration, which owns what its formula
/// writes, and each parameter with the argument written for it where the
/// proposition was applied. For the body of a generic mathematical machine:
/// no declaration, and each `let` with its value.
pub(in crate::read) struct AppliedProposition {
    pub(in crate::read) declaration: Option<SymbolHandle>,
    /// Actual arguments are written in the caller, outside this definition.
    pub(in crate::read) argument_owner: Option<SymbolHandle>,
    pub(in crate::read) arguments: Vec<(SymbolHandle, ExpressionHandle)>,
}

/// What a contract clause may name: the formals, and the result pseudo-value
/// only in a normal-return guarantee of its owning callable.
#[derive(Clone, Copy)]
pub(in crate::read) struct ClauseScope<'s> {
    pub(in crate::read) slots: &'s [Slot],
    /// Each formal's immutable logical input identity, by slot
    /// (`body::formal_values`); `None` for a record or borrowed formal.
    /// Body assignments change working slots, never these contract inputs.
    /// The signature owner constructs this roster from declaration formals
    /// only. `old` excludes erased inputs; borrowed inputs use their exact
    /// storage observation instead of a scalar input identity.
    pub(in crate::read) values: &'s [Option<ValueId>],
    /// The value parameters this reading of the clause has bound, each to
    /// its literal: a requirement read at the static arguments of one call
    /// (`requirement_signature`). A name that resolves to one is that
    /// literal.
    pub(in crate::read) bound: &'s [(SymbolHandle, ScalarTerm)],
    /// The declaration that owns the clause. For a machine contract this is
    /// the state whose reserved `result` the clause may name.
    pub(in crate::read) owner: SymbolHandle,
    pub(in crate::read) result: ResultTerm,
    /// Set for a clause of a data declaration's `requires`: the type whose
    /// value `self` is. Such a clause may also test a case and be a
    /// disjunction, because it never enters the module's contracts: the
    /// checker replaces its names by values before it is a goal.
    pub(in crate::read) subject: Option<DataSubject<'s>>,
    /// Whether a term may project a formal (`p.first`). Entry requirements
    /// and crash guards read the invocation input. Normal guarantees keep
    /// owned inline input fields, but read borrowed storage at completion.
    /// `old` explicitly selects the input observation.
    pub(in crate::read) formal_fields: bool,
    pub(in crate::read) logical: Option<crate::read::logical::LogicalScope<'s>>,
}

/// The stored value a `requires` clause is about: the value of a data
/// declaration for its own clauses, or the field a named domain qualifies
/// for that domain's clauses (`predicates`).
#[derive(Clone, Copy)]
pub(in crate::read) struct DataSubject<'s> {
    /// The type of the value `self` is. In a domain's clause it is the
    /// carrier without the domain being defined (domains.md, "Operands").
    pub(in crate::read) value_type: ValueType,
    /// The symbol stage 02 gave the clause's `self`; invalid when the
    /// declaration never names it.
    pub(in crate::read) symbol: SymbolHandle,
    /// The root that stands for the owning data value in the clause
    /// (`body::self_place`).
    pub(in crate::read) root: PlaceId,
    /// From the root down to the value `self` is: empty for a data
    /// declaration's own clause.
    pub(in crate::read) path: &'s [CanonicalStructuralPathSegment],
    /// Whether a name written bare is a field of `self`: so in a data
    /// declaration (domains.md: "Existing unqualified data-field names in
    /// data predicates remain field references"), never in a domain's.
    pub(in crate::read) bare_fields: bool,
}

#[derive(Clone, Copy)]
pub(in crate::read) enum ResultTerm {
    /// The result's identity, scalar carrier and complete qualification.
    Named(ValueId, ScalarType, Qualification),
    /// The declared result root, shared with structural result lowering.
    Structural(PlaceId, ValueType),
    /// Why this clause cannot name `result` by language rule (`Violation`).
    Absent(&'static str),
    /// Why this valid `result` shape is not served by the clause reader yet (`Unsupported`).
    Unsupported(&'static str),
}

/// Integer order has an ordered complement. Other propositions can express
/// negation by implication to false, including unordered IEEE comparisons.
pub(in crate::read) fn negated(mut clause: Proposition) -> Proposition {
    match &mut clause {
        Proposition::Truth => Proposition::Falsehood,
        Proposition::Falsehood => Proposition::Truth,
        Proposition::Equal(left, right)
            if left.scalar_type() == right.scalar_type()
                && left.scalar_type().as_integer().is_some() =>
        {
            let left = std::mem::replace(left, ScalarTerm::Boolean(false));
            let right = std::mem::replace(right, ScalarTerm::Boolean(false));
            Proposition::Disjunction(vec![
                Proposition::LessThan(left.clone(), right.clone()),
                Proposition::LessThan(right, left),
            ])
        }
        Proposition::LessThan(left, right) => {
            let left = std::mem::replace(left, ScalarTerm::Boolean(false));
            let right = std::mem::replace(right, ScalarTerm::Boolean(false));
            Proposition::LessOrEqual(right, left)
        }
        Proposition::LessOrEqual(left, right) => {
            let left = std::mem::replace(left, ScalarTerm::Boolean(false));
            let right = std::mem::replace(right, ScalarTerm::Boolean(false));
            Proposition::LessThan(right, left)
        }
        Proposition::IntegerMathEqual(left, right) => {
            let zero = semantic_vocabulary::IntegerMathTerm::literal(
                semantic_vocabulary::IntegerValue::Unsigned(0),
            );
            let left = std::mem::replace(left, zero.clone());
            let right = std::mem::replace(right, zero);
            Proposition::Disjunction(vec![
                Proposition::IntegerMathLessThan(left.clone(), right.clone()),
                Proposition::IntegerMathLessThan(right, left),
            ])
        }
        Proposition::IntegerMathLessThan(left, right) => {
            let zero = semantic_vocabulary::IntegerMathTerm::literal(
                semantic_vocabulary::IntegerValue::Unsigned(0),
            );
            let left = std::mem::replace(left, zero.clone());
            let right = std::mem::replace(right, zero);
            Proposition::IntegerMathLessOrEqual(right, left)
        }
        Proposition::IntegerMathLessOrEqual(left, right) => {
            let zero = semantic_vocabulary::IntegerMathTerm::literal(
                semantic_vocabulary::IntegerValue::Unsigned(0),
            );
            let left = std::mem::replace(left, zero.clone());
            let right = std::mem::replace(right, zero);
            Proposition::IntegerMathLessThan(right, left)
        }
        Proposition::Disjunction(parts) if parts.len() == 2 => {
            let [first, second] = parts.as_mut_slice() else {
                unreachable!("len checked above")
            };
            match (first, second) {
                (Proposition::LessThan(a, b), Proposition::LessThan(c, d)) if a == d && b == c => {
                    let a = std::mem::replace(a, ScalarTerm::Boolean(false));
                    let b = std::mem::replace(b, ScalarTerm::Boolean(false));
                    if a <= b {
                        Proposition::Equal(a, b)
                    } else {
                        Proposition::Equal(b, a)
                    }
                }
                (
                    Proposition::IntegerMathLessThan(a, b),
                    Proposition::IntegerMathLessThan(c, d),
                ) if a == d && b == c => {
                    let zero = semantic_vocabulary::IntegerMathTerm::literal(
                        semantic_vocabulary::IntegerValue::Unsigned(0),
                    );
                    let a = std::mem::replace(a, zero.clone());
                    let b = std::mem::replace(b, zero);
                    if a <= b {
                        Proposition::IntegerMathEqual(a, b)
                    } else {
                        Proposition::IntegerMathEqual(b, a)
                    }
                }
                _ => Proposition::Implication {
                    premise: Box::new(clause),
                    conclusion: Box::new(Proposition::Falsehood),
                },
            }
        }
        _ => Proposition::Implication {
            premise: Box::new(clause),
            conclusion: Box::new(Proposition::Falsehood),
        },
    }
}

/// A supplied value or checked literal already forms. More complex terms
/// need their formation obligations retained with the owning proposition.
pub(in crate::read) fn needs_call_argument_formation(term: &ScalarTerm) -> bool {
    !matches!(
        term,
        ScalarTerm::Value { .. }
            | ScalarTerm::Boolean(_)
            | semantic_vocabulary::scalar_integer_literal!()
            | ScalarTerm::IeeeFloatLiteral(_)
    )
}

impl Program<'_> {
    /// An applied body keeps its declaration's clause trees. Both a whole
    /// scalar result and a projected result must name that exact owner.
    pub(in crate::read) fn require_result_owner(
        &self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        owner: SymbolHandle,
    ) -> Checked<()> {
        if owner == scope.owner {
            return Ok(());
        }
        let declared = self
            .typed
            .executable_callable_template(scope.owner)
            .map_err(|what| foreign_identity(id, what))?;
        if declared == Some(owner) {
            Ok(())
        } else {
            Err(foreign_identity(id, "contract result of another callable"))
        }
    }
}

/// The place of the formal in `slot`: lowering mints the formals that are
/// places first, in position order (a record formal, and a borrowed formal
/// of any referent), so the `k`-th of them is place `k + 1`
/// (`Signature::is_place`).
pub(in crate::read) fn formal_place(
    id: MachineId,
    slots: &[Slot],
    slot: usize,
) -> Checked<PlaceId> {
    // The result place sits immediately after the last formal.
    if slots
        .get(slot)
        .is_some_and(|formal| formal.erased && formal.borrowed.is_some())
    {
        return Err(refuse_at(
            id,
            Unserved::Contract("erased reference has no storage address"),
        ));
    }
    if slots.get(slot).is_some_and(|formal| formal.erased) {
        return Err(refuse_at(
            id,
            Unserved::Contract("erased value has no storage address"),
        ));
    }
    let earlier = slots
        .get(..slot)
        .ok_or_else(|| foreign_identity(id, "formal place identity"))?
        .iter()
        .filter(|formal| {
            crate::body::formal_is_place(
                formal.value_type,
                formal.borrowed.is_some(),
                formal.erased,
            )
        })
        .count();
    Ok(PlaceId::new(earlier as u64 + 1).expect("formal place id is nonzero"))
}

mod bytes_and_comparisons;
mod family_alternatives;
mod identity;
mod natural_identity;
mod projections;
mod reading;

use bytes_and_comparisons::mathematical_relation;
pub(in crate::read) use projections::{static_read_path, stored_referent_read};

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::TypedTrees;
    use crate::source_symbols::SymbolTableBuilder;
    use semantic_vocabulary::{IntegerSign, IntegerType, StructuralTypeId};
    use symbols::{SymbolKind, SymbolNameRef};
    use terminal_check_tables::RefusalReason::{ForeignIdentity, Unsupported};

    fn test_machine() -> MachineId {
        MachineId::new(1).unwrap()
    }

    fn test_slot(
        symbol: SymbolHandle,
        value_type: ValueType,
        borrowed: Option<language_core::ReferenceAccess>,
        erased: bool,
    ) -> Slot {
        Slot {
            symbol,
            value_type,
            assignable: false,
            homed: false,
            erased,
            borrowed,
            borrowed_regions: crate::body::Regions::NONE,
        }
    }

    #[test]
    fn require_result_owner_classifies_foreign_and_invalid_owners_as_foreign_identity() {
        let mut symbols = SymbolTableBuilder::default();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let mut children = symbols
            .insert_children(
                root,
                [
                    (SymbolKind::State, SymbolNameRef::Static("owner")),
                    (SymbolKind::State, SymbolNameRef::Static("other")),
                ],
            )
            .handles();
        let owner = children.next().unwrap();
        let other = children.next().unwrap();
        let typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let program = Program::new(&typed, false);
        let id = test_machine();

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
        assert!(program.require_result_owner(id, &scope, owner).is_ok());

        let foreign_result = program.require_result_owner(id, &scope, other).unwrap_err();
        assert_eq!(foreign_result.reason, ForeignIdentity);
        assert_eq!(foreign_result.detail, "contract result of another callable");

        let invalid_scope = ClauseScope {
            owner: SymbolHandle::invalid(),
            ..scope
        };
        let invalid_owner = program
            .require_result_owner(id, &invalid_scope, other)
            .unwrap_err();
        assert_eq!(invalid_owner.reason, ForeignIdentity);
    }

    #[test]
    fn formal_place_distinguishes_valid_places_out_of_bounds_and_erased_formals() {
        let id = test_machine();
        let u32_ty = ValueType::plain(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
        ));
        let rec_ty = ValueType::record(StructuralTypeId::new(1).unwrap());
        let slots = [
            test_slot(SymbolHandle::from_arena_index(1), u32_ty, None, false),
            test_slot(SymbolHandle::from_arena_index(2), rec_ty, None, false),
            test_slot(
                SymbolHandle::from_arena_index(3),
                u32_ty,
                Some(language_core::ReferenceAccess::Shared),
                false,
            ),
            test_slot(SymbolHandle::from_arena_index(4), rec_ty, None, true),
            test_slot(
                SymbolHandle::from_arena_index(5),
                u32_ty,
                Some(language_core::ReferenceAccess::Shared),
                true,
            ),
        ];

        assert_eq!(formal_place(id, &slots, 1).unwrap().get(), 1);
        assert_eq!(formal_place(id, &slots, 2).unwrap().get(), 2);
        // Result place sits immediately after the last place-bearing formal.
        assert_eq!(formal_place(id, &slots, slots.len()).unwrap().get(), 3);

        let erased_value = formal_place(id, &slots, 3).unwrap_err();
        assert_eq!(erased_value.reason, Unsupported);
        let erased_ref = formal_place(id, &slots, 4).unwrap_err();
        assert_eq!(erased_ref.reason, Unsupported);

        let oob = formal_place(id, &slots, slots.len() + 1).unwrap_err();
        assert_eq!(oob.reason, ForeignIdentity);
    }
}
