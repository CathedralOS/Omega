//! Call-site actuals, clause substitution and result/storage knowledge equations.

use super::{Discharged, refusal};
use crate::calls::call_contracts;
use crate::obligations::minted;
use crate::storage::places;
use arena::IdTable;
use semantic_vocabulary::{
    CanonicalStructuralPathSegment, IntegerMathTerm, InvocationSite, MachineId, ObligationId,
    OperationId, PlaceId, Proposition, ScalarTerm, ScalarType, StructuralCaseId, ValueId,
};
use terminal_check_tables::edges::{Actual, Destination};
use terminal_check_tables::values::{Justification, KnowledgeRow};
use terminal_check_tables::{
    Checked, Construct, KnowledgeId, MachineTables, ProgramPoint, Refusal, RefusalReason,
    UnprovedCause,
};
use terminal_psi::{TerminalMachine, TerminalModule};

/// A published `ensures` clause holds when every `Destination::Return` edge
/// has a certificate-discharged `NormalGuarantee` for it naming this
/// published identity; vacuously when there is no return edge.
/// control_flow.md: "All normal returns, including returns after a cycle,
/// must establish the published guarantees."
pub(crate) fn published(
    tables: &MachineTables,
    guarantees: &minted::NormalGuarantees,
    id: MachineId,
    published: ObligationId,
    clause: u32,
    decided: &[Option<Checked<Discharged>>],
) -> Checked<Discharged> {
    let unproved = |detail: &str| {
        refusal(
            RefusalReason::Unproved(UnprovedCause::ReturnDoesNotEstablish),
            id,
            Construct::Obligation(published),
            detail,
        )
    };
    let mut exits = Vec::new();
    for (edge, row) in tables.edges.iter() {
        if row.destination != Destination::Return {
            continue;
        }
        let Some(obligation) = guarantees.get(edge, clause, published) else {
            return Err(unproved(
                "a normal return owes no guarantee for this clause",
            ));
        };
        let position = usize::try_from(obligation.get() - 1).unwrap_or(usize::MAX);
        match decided.get(position) {
            Some(Some(Ok(
                Discharged::Certificate(_)
                | Discharged::Identity(_)
                | Discharged::Identities(_)
                | Discharged::MixedConjunction { .. }
                | Discharged::Law(_)
                | Discharged::ConservedContent(_)
                | Discharged::TargetCondition(_),
            ))) => exits.push(obligation),
            _ => return Err(unproved("a normal return does not establish this clause")),
        }
    }
    Ok(Discharged::EveryExit(exits))
}

pub(crate) fn push_knowledge(
    tables: &mut MachineTables,
    proposition: Proposition,
    available_from: ProgramPoint,
    justification: Justification,
) {
    let proposition = tables.propositions.intern(proposition);
    tables.knowledge.push(KnowledgeRow {
        proposition,
        available_from,
        justification,
        premises: Vec::new(),
    });
}

/// The proposition a knowledge row states.
pub(crate) fn knowledge_proposition(
    tables: &MachineTables,
    row: KnowledgeId,
) -> Option<Proposition> {
    let row = tables.knowledge.get(row)?;
    tables.propositions.get(row.proposition)
}

pub(crate) fn position(index: usize, machine: MachineId) -> Checked<u32> {
    u32::try_from(index).map_err(|_| {
        refusal(
            RefusalReason::Unsupported,
            machine,
            Construct::Machine,
            "clause position exceeds u32",
        )
    })
}

pub(crate) fn semantics_refusal(
    machine: MachineId,
    operation: semantic_vocabulary::OperationId,
) -> impl Fn(terminal_semantics::OperationSemanticError) -> Refusal {
    move |error| Refusal {
        reason: RefusalReason::Unsupported,
        site: terminal_check_tables::RefusalSite::Machine(machine, Construct::Operation(operation)),
        source_span: None,
        detail: format!("operation semantics {error:?}"),
        obligation: None,
    }
}

/// The equation an operation establishes on its normal successor, as
/// Terminal semantics states it, or `None` for an operation with none (a
/// call).
pub(crate) fn result_equation(
    module: &TerminalModule,
    lowered: &TerminalMachine,
    operation: &terminal_psi::Operation,
    types: &IdTable<ValueId, ScalarType>,
) -> Checked<Option<Proposition>> {
    let machine = lowered.id;
    let malformed = |reason| {
        refusal(
            RefusalReason::ForeignIdentity,
            machine,
            Construct::Operation(operation.id),
            reason,
        )
    };
    if let Some(fact) = terminal_semantics::storage_alignment_fact(
        &module.types.structural_types,
        lowered,
        operation,
    )
    .map_err(malformed)?
    {
        return Ok(Some(fact));
    }
    if let Some(equation) = terminal_semantics::scalar_application_read_equation(
        &module.scalars.scalar_applications,
        operation,
    )
    .map_err(malformed)?
    {
        return Ok(Some(equation));
    }
    let refuse = semantics_refusal(machine, operation.id);
    if let Some(semantics) =
        terminal_semantics::proof_bearing_scalar_leaf_semantics(operation, types)
            .map_err(&refuse)?
    {
        return Ok(Some(semantics.result_equation().clone()));
    }
    // A Trapping operation's normal successor is reached only where it did
    // not trap, and there it computed the Exact primitive's result.
    if let Some(semantics) =
        terminal_semantics::trapping_integer_semantics(operation, types).map_err(&refuse)?
    {
        return Ok(Some(semantics.result_equation().clone()));
    }
    Ok(
        terminal_semantics::goal_free_scalar_leaf_semantics(operation, types)
            .map_err(&refuse)?
            .map(|semantics| semantics.result_equation().clone()),
    )
}

/// A call's scalar lane: the actuals a callee clause's formals stand for.
/// Elaboration numbers a machine's scalar formals apart from its record
/// formals (the `k`-th scalar formal is its value `k + 1`), so a clause term
/// is replaced by position in this lane. A record actual is a place and has
/// no value identity: a clause names a field of it, which stands for what
/// that field of the actual holds at the call (`places`, `AtCall`).
pub(crate) fn scalar_actuals(actuals: &[Actual]) -> Vec<ValueId> {
    let mut scalars = Vec::with_capacity(actuals.len());
    for actual in actuals {
        match actual {
            Actual::Value(value) => scalars.push(*value),
            Actual::Place(_) => {}
        }
    }
    scalars
}

/// Why a clause could not be stated over this machine's values.
pub(crate) enum Unbound {
    /// The clause has a form or names something this route does not serve.
    Unsupported(&'static str),
    /// A name of the clause stands for nothing with a value identity where
    /// the clause is used, so the clause cannot be proved there.
    Unproved(&'static str),
    /// Resolving a name refused.
    Refused(Refusal),
}

impl Unbound {
    pub(crate) fn refusal(self, machine: MachineId, concerns: Construct) -> Refusal {
        match self {
            Self::Unsupported(detail) => {
                refusal(RefusalReason::Unsupported, machine, concerns, detail)
            }
            // The clause cannot be stated over values here, so no derivation
            // of it exists from what this point knows.
            Self::Unproved(detail) => refusal(
                RefusalReason::Unproved(UnprovedCause::NoDerivation),
                machine,
                concerns,
                detail,
            ),
            Self::Refused(refusal) => refusal,
        }
    }
}

use terminal_semantics::substitution::clauses::substitute_sufficient_clause;
pub(crate) use terminal_semantics::substitution::clauses::{
    CaseAnswer, ClauseBindings as Bindings, substitute_clause as substitute,
    substitute_clause_term as bound,
};

/// A callee must prove every guarantee. A caller can use a guarantee as
/// knowledge only when its post-call storage gives every term an identity.
pub(crate) fn returned_guarantee(
    clause: &Proposition,
    bindings: &mut dyn Bindings<Error = Unbound>,
) -> Result<Option<Proposition>, Unbound> {
    match substitute_observed_premise(clause, bindings) {
        Ok(Proposition::Truth) => Ok(None),
        Ok(proposition) => Ok(Some(proposition)),
        Err(Unbound::Unproved(_)) => Ok(None),
        Err(error) => Err(error),
    }
}

/// Express a machine input contract in the same vocabulary when assuming it
/// at entry and when proving it is forwarded intact. An observable field has
/// an SSA identity. An unread field still names its original entry snapshot.
pub(crate) fn entry_snapshot_conjuncts(
    clause: &Proposition,
    bindings: &mut dyn Bindings<Error = Unbound>,
) -> Result<Vec<Proposition>, Unbound> {
    storage_conjuncts(clause, bindings, |unread| Some(unread.clone()))
}

/// States one of this machine's own entry clauses as a goal over its entry
/// storage. An atomic part the entry binding cannot state
/// (`Unbound::Unproved`: an element no operation reads at entry) keeps its
/// form over the machine's own formals, the form `entry_snapshot_conjuncts`
/// gives the same part of a `requires` premise and a call gives a shared
/// input it reads. The goal then names the same unread entry observation as
/// the premises about it, and nothing else proves it.
pub(crate) fn entry_goal(
    clause: &Proposition,
    bindings: &mut dyn Bindings<Error = Unbound>,
) -> Result<Proposition, Unbound> {
    let parts = |parts: &[Proposition], bindings: &mut dyn Bindings<Error = Unbound>| {
        parts
            .iter()
            .map(|part| entry_goal(part, bindings))
            .collect::<Result<Vec<_>, _>>()
    };
    match clause {
        Proposition::Conjunction(conjuncts) => {
            Ok(Proposition::Conjunction(parts(conjuncts, bindings)?))
        }
        Proposition::Disjunction(disjuncts) => {
            Ok(Proposition::Disjunction(parts(disjuncts, bindings)?))
        }
        part => match substitute_goal(part, bindings) {
            Err(Unbound::Unproved(_)) => Ok(part.clone()),
            stated => stated,
        },
    }
}

/// A conjunction admits independent projections. A disjunction must remain
/// whole even if only one of its alternatives mentions an unread field;
/// weakening an unread conjunct inside a disjunct via
/// `substitute_observed_premise` still follows soundly from the original
/// premise while keeping the observed SSA values connected.
pub(crate) fn storage_conjuncts(
    clause: &Proposition,
    bindings: &mut dyn Bindings<Error = Unbound>,
    unobserved: fn(&Proposition) -> Option<Proposition>,
) -> Result<Vec<Proposition>, Unbound> {
    let mut pending = vec![clause];
    let mut stated = Vec::new();
    while let Some(part) = pending.pop() {
        if let Proposition::Conjunction(parts) = part {
            pending.extend(parts);
            continue;
        }
        match substitute(part, bindings) {
            Ok(part) => stated.push(part),
            Err(Unbound::Unproved(_)) => {
                stated.extend(unobserved(part));
                match substitute_observed_premise(part, bindings) {
                    Ok(Proposition::Truth) | Err(Unbound::Unproved(_)) => {}
                    Ok(observed) => stated.push(observed),
                    Err(error) => return Err(error),
                }
            }
            Err(error) => return Err(error),
        }
    }
    Ok(stated)
}

/// States a clause the checker must prove: a goal, never a premise.
///
/// A disjunct this point cannot state over its values counts as false, and
/// the rest of the disjunction must hold. Proving the remaining disjuncts
/// proves the whole clause, because each disjunct only adds ways for it to
/// hold. An inferred input condition (`entry_inputs`) needs this: it joins
/// what each caller establishes, so one caller's disjunct can name a field
/// that another caller never reads and so has no value for.
///
/// Only `Unbound::Unproved` parts are dropped. A clause form this route does
/// not serve, or a refused name, still refuses.
pub(crate) fn substitute_goal(
    clause: &Proposition,
    bindings: &mut dyn Bindings<Error = Unbound>,
) -> Result<Proposition, Unbound> {
    // A single reaching alternative may decide the whole disjunction. Keep
    // that correlation before trying the branches this arrival can observe.
    match substitute_sufficient_clause(clause, bindings) {
        Err(Unbound::Unproved(_))
            if matches!(
                clause,
                Proposition::Conjunction(_)
                    | Proposition::Disjunction(_)
                    | Proposition::Implication { .. }
            ) =>
        {
            from_observed_parts(clause, bindings, Observation::Goal)
        }
        // An erased actual can make a previously scalar equality mention
        // a declaration application. Use the same typed form as authored
        // clause applications, and keep the ordinary scalar route otherwise.
        Ok(mut substituted) => {
            if let Proposition::Equal(left, right) = &mut substituted
                && (matches!(left, ScalarTerm::DeclarationApplication { .. })
                    || matches!(right, ScalarTerm::DeclarationApplication { .. }))
            {
                let left = std::mem::replace(left, ScalarTerm::Boolean(false));
                let right = std::mem::replace(right, ScalarTerm::Boolean(false));
                terminal_codec::contract_forms::equal(left, right)
                    .map_err(|_| Unbound::Unsupported("an erased equality has no canonical form"))
            } else {
                Ok(substituted)
            }
        }
        result => result,
    }
}

/// A read may name one leaf of a value whose type constrains several.
/// Observing fewer conjuncts weakens a premise. Each still follows from
/// the original clause; every alternative of a disjunction remains necessary.
pub(crate) fn substitute_observed_premise(
    clause: &Proposition,
    bindings: &mut dyn Bindings<Error = Unbound>,
) -> Result<Proposition, Unbound> {
    match substitute(clause, bindings) {
        Err(Unbound::Unproved(_))
            if matches!(
                clause,
                Proposition::Conjunction(_)
                    | Proposition::Disjunction(_)
                    | Proposition::Implication { .. }
            ) =>
        {
            from_observed_parts(clause, bindings, Observation::Premise)
        }
        result => result,
    }
    .map(without_reflexive_premises)
}

/// A clause that calls a one-expression machine, such as `requires
/// bounded(self.value)`, arrives as `parameter == argument` implying the
/// machine's body. Once the observed value stands for both, that premise is
/// `value == value`, and a reader should learn the body outright: the prover
/// does not discharge a hypothesis's premise by reflexivity. Float equality
/// is not reflexive, so only integer and Boolean terms qualify.
fn without_reflexive_premises(mut proposition: Proposition) -> Proposition {
    while let Proposition::Implication {
        premise,
        conclusion,
    } = &proposition
    {
        let reflexive = |part: &Proposition| {
            matches!(part, Proposition::Equal(left, right)
                if left == right
                    && matches!(left.scalar_type(), ScalarType::Integer(_) | ScalarType::Boolean))
        };
        let holds = match premise.as_ref() {
            Proposition::Conjunction(parts) => parts.iter().all(reflexive),
            part => reflexive(part),
        };
        if !holds {
            break;
        }
        proposition = conclusion.as_ref().clone();
    }
    proposition
}

#[derive(Clone, Copy)]
enum Observation {
    Goal,
    Premise,
}

fn from_observed_parts(
    clause: &Proposition,
    bindings: &mut dyn Bindings<Error = Unbound>,
    observation: Observation,
) -> Result<Proposition, Unbound> {
    if let Proposition::Implication {
        premise,
        conclusion,
    } = clause
    {
        let premise = from_observed_parts(premise, bindings, observation)?;
        if premise == Proposition::Falsehood {
            return Ok(Proposition::Truth);
        }
        if premise == Proposition::Truth {
            return from_observed_parts(conclusion, bindings, observation);
        }
        let conclusion = match from_observed_parts(conclusion, bindings, observation) {
            Ok(conclusion) => conclusion,
            Err(Unbound::Unproved(_)) if matches!(observation, Observation::Premise) => {
                return Ok(Proposition::Truth);
            }
            Err(error) => return Err(error),
        };
        if conclusion == Proposition::Truth {
            return Ok(Proposition::Truth);
        }
        return Ok(Proposition::Implication {
            premise: Box::new(premise),
            conclusion: Box::new(conclusion),
        });
    }
    let (parts, conjunction) = match clause {
        Proposition::Conjunction(parts) => (parts, true),
        Proposition::Disjunction(parts) => (parts, false),
        _ => {
            return match observation {
                Observation::Goal => substitute_sufficient_clause(clause, bindings),
                Observation::Premise => substitute(clause, bindings),
            };
        }
    };
    let (deciding, unit) = if conjunction {
        (Proposition::Falsehood, Proposition::Truth)
    } else {
        (Proposition::Truth, Proposition::Falsehood)
    };
    let mut kept = Vec::with_capacity(parts.len());
    let mut unstated = None;
    for part in parts {
        match from_observed_parts(part, bindings, observation) {
            Ok(part) if part == deciding => return Ok(deciding),
            Ok(part) if part == unit => {}
            Ok(mut part) => match &mut part {
                Proposition::Conjunction(nested) if conjunction => {
                    kept.extend(std::mem::take(nested));
                }
                Proposition::Disjunction(nested) if !conjunction => {
                    kept.extend(std::mem::take(nested));
                }
                _ => kept.push(part),
            },
            Err(Unbound::Unproved(detail)) => {
                unstated = unstated.or(Some(Unbound::Unproved(detail)))
            }
            Err(unbound) => return Err(unbound),
        }
    }
    if let Some(unbound) = unstated
        && (matches!(observation, Observation::Goal) == conjunction || kept.is_empty())
    {
        return Err(unbound);
    }
    kept.sort();
    kept.dedup();
    Ok(match kept.len() {
        0 => unit,
        1 => kept.remove(0),
        _ if conjunction => Proposition::Conjunction(kept),
        _ => Proposition::Disjunction(kept),
    })
}

impl From<&'static str> for Unbound {
    fn from(detail: &'static str) -> Self {
        Self::Unsupported(detail)
    }
}

/// A call's erased lane: each `[erased]` scalar formal of the callee with the
/// term the call supplies for it. `wiki/spec/proofs/contracts.md`, "Explicit
/// erased bindings": "Construction supplies the erased term". The check
/// tables hold no row for such an actual, because it is a term and not a
/// value or a place, so it is read from the call in the lowered form, where
/// Terminal Psi keeps it (`erased_arguments`). A term names values of the
/// caller or literals; any other form is refused, as in `substitute`.
pub(crate) fn erased_actuals(
    module: &TerminalModule,
    contract: &call_contracts::PublicContract<'_>,
    inputs: call_contracts::Inputs<'_>,
    id: MachineId,
    invocation: terminal_check_tables::InvocationId,
) -> Checked<Vec<(ValueId, ScalarTerm)>> {
    let refuse = |reason, detail| refusal(reason, id, Construct::Invocation(invocation), detail);
    if contract.erased_proof_formals.len() != inputs.erased_proof_arguments.len()
        || !contract
            .erased_proof_formals
            .iter()
            .zip(inputs.erased_proof_arguments)
            .all(|(formal, actual)| match formal.source {
                terminal_psi::ProofFormalSource::GenericParameter(_) => matches!(
                    actual,
                    semantic_vocabulary::ProofTerm::Mathematical { .. }
                        | semantic_vocabulary::ProofTerm::InvocationFormal { .. }
                ),
                terminal_psi::ProofFormalSource::ValueParameter(_) => {
                    terminal_semantics::aggregate_proof_matches(module, id, formal, actual)
                }
            })
    {
        return Err(refuse(
            RefusalReason::Unsupported,
            "erased proof argument does not supply its declared evidence",
        ));
    }
    let supplied = inputs.erased_arguments;
    if supplied.len() != contract.erased_scalar_formals.len() {
        return Err(refuse(
            RefusalReason::ForeignIdentity,
            "call supplies another number of erased terms than its callee declares",
        ));
    }
    contract
        .erased_scalar_formals
        .iter()
        .zip(supplied)
        .map(|(formal, term)| match term {
            term if term.scalar_type() != formal.scalar_type => Err(refuse(
                RefusalReason::ForeignIdentity,
                "erased actual type differs from its formal",
            )),
            ScalarTerm::BooleanField {
                version: semantic_vocabulary::ContentPlaceVersion::Current,
                ..
            }
            | ScalarTerm::IntegerField {
                version: semantic_vocabulary::ContentPlaceVersion::Current,
                ..
            }
            | ScalarTerm::IeeeFloatField {
                version: semantic_vocabulary::ContentPlaceVersion::Current,
                ..
            }
            | ScalarTerm::Value { .. }
            | ScalarTerm::Integer { .. }
            | ScalarTerm::Boolean(_)
            | ScalarTerm::DeclarationApplication { .. } => Ok((formal.id, term.clone())),
            _ => Err(refuse(
                RefusalReason::Unsupported,
                "erased actual is not a scalar proof input",
            )),
        })
        .collect()
}

/// A call's erased terms standing for the callee's `[erased]` scalar
/// formals, over the bindings of its runtime formals. An erased formal's
/// identity follows the callee's result pseudo-value
/// (`Signature::formal_values`), so it never collides with a runtime formal;
/// every other name is the runtime bindings' to resolve.
pub(crate) struct ErasedTerms<'a> {
    pub(crate) terms: &'a [(ValueId, ScalarTerm)],
    pub(crate) runtime: &'a mut dyn Bindings<Error = Unbound>,
}

impl Bindings for ErasedTerms<'_> {
    type Error = Unbound;
    fn whole_input(&mut self, root: PlaceId) -> Result<PlaceId, Unbound> {
        self.runtime.whole_input(root)
    }
    fn projected_identity(
        &mut self,
        subject: &semantic_vocabulary::ProjectedClauseInput,
    ) -> Result<semantic_vocabulary::ProjectedClauseInput, Unbound> {
        self.runtime.projected_identity(subject)
    }
    fn identity_input(
        &mut self,
        subject: &semantic_vocabulary::StructuralCaseSubject,
    ) -> Result<semantic_vocabulary::StructuralCaseSubject, Unbound> {
        self.runtime.identity_input(subject)
    }
    fn validate_float_meaning_source(&mut self, source: &ScalarTerm) -> Result<(), Self::Error> {
        self.runtime.validate_float_meaning_source(source)
    }

    fn value(&mut self, id: ValueId, scalar_type: ScalarType) -> Result<ScalarTerm, Unbound> {
        let Some((_, supplied)) = self.terms.iter().find(|(formal, _)| *formal == id) else {
            return self.runtime.value(id, scalar_type);
        };
        if supplied.scalar_type() != scalar_type {
            return Err(Unbound::Unsupported(
                "erased actual type differs from the formal's",
            ));
        }
        Ok(supplied.clone())
    }

    fn value_alternatives(
        &mut self,
        id: ValueId,
        scalar_type: ScalarType,
    ) -> Result<Vec<ScalarTerm>, Unbound> {
        if self.terms.iter().any(|(formal, _)| *formal == id) {
            self.value(id, scalar_type).map(|value| vec![value])
        } else {
            self.runtime.value_alternatives(id, scalar_type)
        }
    }

    fn field(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, Unbound> {
        self.runtime.field(version, root, path, scalar_type)
    }

    fn structural_read(
        &mut self,
        root: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, Unbound> {
        self.runtime.structural_read(root, path, scalar_type)
    }

    fn structural_read_alternatives(
        &mut self,
        root: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
        scalar_type: ScalarType,
    ) -> Result<Vec<ScalarTerm>, Unbound> {
        self.runtime
            .structural_read_alternatives(root, path, scalar_type)
    }

    fn field_alternatives(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<Vec<ScalarTerm>, Unbound> {
        self.runtime
            .field_alternatives(version, root, path, scalar_type)
    }

    fn extent(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: semantic_vocabulary::IntegerType,
    ) -> Result<ScalarTerm, Unbound> {
        self.runtime.extent(root, path, scalar_type)
    }

    fn byte_predicate(
        &mut self,
        predicate: semantic_vocabulary::ByteSequencePredicate,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<ScalarTerm, Unbound> {
        self.runtime.byte_predicate(predicate, root, path)
    }

    fn case(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        case: StructuralCaseId,
    ) -> Result<crate::CaseAnswer, Unbound> {
        self.runtime.case(root, path, case)
    }
}

/// The caller's scalar actual a callee's scalar formal stands for.
pub(crate) fn scalar_actual(
    actuals: &[ValueId],
    tables: &MachineTables,
    id: ValueId,
    scalar_type: ScalarType,
) -> Result<ScalarTerm, Unbound> {
    let actual = usize::try_from(id.get() - 1)
        .ok()
        .and_then(|position| actuals.get(position))
        .ok_or(Unbound::Unsupported(
            "clause names a value that is not a formal",
        ))?;
    let row = tables.values.get(*actual).ok_or(Unbound::Unsupported(
        "actual is past the end of the caller's values",
    ))?;
    if row.scalar_type != scalar_type {
        return Err(Unbound::Unsupported(
            "actual type differs from the formal's",
        ));
    }
    Ok(ScalarTerm::value(*actual, scalar_type))
}

/// Bindings for substituting one `CollectionOperationContract`'s `requires`
/// clauses over the exact scalar actuals and measured/declared collection
/// extent at its occurrence (`wiki/spec/language/expressions.md#contract-gated-core-operations`).
pub(crate) struct CollectionContractBindings<'a> {
    pub(crate) contract: &'a terminal_check_tables::contracts::CollectionOperationContract,
    pub(crate) tables: &'a MachineTables,
}

impl Bindings for CollectionContractBindings<'_> {
    type Error = Unbound;

    fn value(&mut self, id: ValueId, scalar_type: ScalarType) -> Result<ScalarTerm, Unbound> {
        scalar_actual(&self.contract.scalar_actuals, self.tables, id, scalar_type)
    }

    fn field(
        &mut self,
        _version: semantic_vocabulary::ContentPlaceVersion,
        _root: PlaceId,
        _path: &[CanonicalStructuralPathSegment],
        _scalar_type: ScalarType,
    ) -> Result<ScalarTerm, Unbound> {
        Err(Unbound::Unsupported(
            "core collection contract cannot project arbitrary storage fields",
        ))
    }

    fn extent(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: semantic_vocabulary::IntegerType,
    ) -> Result<ScalarTerm, Unbound> {
        if root.get() != 1 || !path.is_empty() {
            return Err(Unbound::Unsupported(
                "core collection contract extent must name the collection parameter",
            ));
        }
        let expected = ScalarType::Integer(scalar_type);
        if let Some(length) = self.contract.collection_length {
            let row = self.tables.values.get(length).ok_or(Unbound::Unsupported(
                "collection length value is past the end of this machine's values",
            ))?;
            if row.scalar_type != expected {
                return Err(Unbound::Unsupported(
                    "collection length carrier differs from contract extent type",
                ));
            }
            return Ok(ScalarTerm::value(length, expected));
        }
        if let Some(extent) = &self.contract.extent {
            if extent.scalar_type() != expected {
                return Err(Unbound::Unsupported(
                    "collection extent carrier differs from contract extent type",
                ));
            }
            return Ok(extent.clone());
        }
        Err(Unbound::Unsupported(
            "core collection contract has neither a measured length nor a declared extent",
        ))
    }

    fn case(
        &mut self,
        _root: PlaceId,
        _path: &[CanonicalStructuralPathSegment],
        _case: StructuralCaseId,
    ) -> Result<crate::CaseAnswer, Unbound> {
        Err(Unbound::Unsupported(
            "core collection contract cannot inspect sum cases",
        ))
    }
}

/// States one of a callee's entry clauses (a `requires` or a published crash
/// route) over one call with `state`. A scalar formal is the scalar actual in
/// its lane, an `[erased]` formal is the term the call supplies, and a field
/// or element of a record formal is what that storage of the record actual
/// holds when the call is made (calls_and_outcomes.md: "Declared
/// requirements and published crash routes describe invocation entry").
pub(crate) fn at_call_actuals<'a>(
    (storage, references): (
        &places::Storage<'a>,
        &mut terminal_semantics::descriptor_results::DescriptorAnalysis<'a>,
    ),
    tables: &MachineTables,
    (invocation, row, call): (
        terminal_check_tables::InvocationId,
        &terminal_check_tables::edges::InvocationRow,
        &call_contracts::Invocation<'_>,
    ),
    id: MachineId,
    concerns: Construct,
    clause: &Proposition,
    state: impl FnOnce(&Proposition, &mut dyn Bindings<Error = Unbound>) -> Result<Proposition, Unbound>,
) -> Checked<Proposition> {
    let mut erased = erased_actuals(
        storage.module(),
        &call.contract,
        call.inputs,
        id,
        invocation,
    )?;
    let formals = call.structural_inputs();
    match row.site {
        InvocationSite::Cleanup {
            edge,
            action_ordinal,
        } => {
            let mut runtime = storage.at_cleanup_call(
                references,
                tables,
                &row.actuals,
                formals,
                edge,
                action_ordinal,
                concerns,
            )?;
            state(
                clause,
                &mut ErasedTerms {
                    terms: &erased,
                    runtime: &mut runtime,
                },
            )
        }
        site => {
            let mut runtime =
                storage.at_call(references, tables, &row.actuals, formals, site, concerns)?;
            runtime
                .freeze_erased_terms(&mut erased, |id| clause.any_value_id(|found| found == id))
                .and_then(|()| {
                    state(
                        clause,
                        &mut ErasedTerms {
                            terms: &erased,
                            runtime: &mut runtime,
                        },
                    )
                })
        }
    }
    .map_err(|unbound| unbound.refusal(id, concerns))
}

/// The scalar value an operation defines, if any: a call's result value.
pub(crate) fn operation_result(
    lowered: &TerminalMachine,
    operation: OperationId,
) -> Option<ValueId> {
    lowered
        .blocks
        .iter()
        .flat_map(|block| &block.operations)
        .find(|candidate| candidate.id == operation)
        .and_then(|found| match &found.result {
            terminal_psi::OperationResult::Scalar(declaration) => Some(declaration.id),
            _ => None,
        })
}

/// `clause` with the result pseudo-value `result` replaced by `value`, in
/// the comparison and connective forms a clause over scalars or mathematical
/// integers has. Any other form is left as it is: it then still names the pseudo-value, which no
/// knowledge row describes, so it is unproved and never wrongly accepted.
pub(crate) fn returned_for_result(
    clause: &Proposition,
    result: ValueId,
    value: ValueId,
) -> Proposition {
    let term = |term: &ScalarTerm| match term {
        ScalarTerm::Value { id, scalar_type } if *id == result => {
            ScalarTerm::value(value, *scalar_type)
        }
        other => other.clone(),
    };
    let parts = |parts: &[Proposition]| {
        parts
            .iter()
            .map(|part| returned_for_result(part, result, value))
            .collect()
    };
    // An embedded `result` is the returned value embedded: the embedding
    // keeps the carrier, and the two have the same one.
    fn mathematical(term: &IntegerMathTerm, result: ValueId, value: ValueId) -> IntegerMathTerm {
        let mut returned = term.clone();
        match &mut returned {
            IntegerMathTerm::MathValue { value: id, .. } if *id == result => *id = value,
            other => {
                for operand in other.operands_mut() {
                    *operand = mathematical(operand, result, value);
                }
            }
        }
        returned
    }
    let math = |term: &IntegerMathTerm| mathematical(term, result, value);
    match clause {
        Proposition::Equal(left, right) => Proposition::Equal(term(left), term(right)),
        Proposition::LessThan(left, right) => Proposition::LessThan(term(left), term(right)),
        Proposition::LessOrEqual(left, right) => Proposition::LessOrEqual(term(left), term(right)),
        Proposition::IntegerMathEqual(left, right) => {
            Proposition::IntegerMathEqual(math(left), math(right))
        }
        Proposition::IntegerMathLessThan(left, right) => {
            Proposition::IntegerMathLessThan(math(left), math(right))
        }
        Proposition::IntegerMathLessOrEqual(left, right) => {
            Proposition::IntegerMathLessOrEqual(math(left), math(right))
        }
        Proposition::ScalarIeeeFloatComparison {
            kind,
            format,
            left,
            right,
        } => Proposition::ScalarIeeeFloatComparison {
            kind: *kind,
            format: *format,
            left: term(left),
            right: term(right),
        },
        Proposition::DeclarationIdentity(identity) if identity.is_float_meaning() => {
            Proposition::DeclarationIdentity(identity.map_float_sources_or_invalid(term))
        }
        Proposition::Implication {
            premise,
            conclusion,
        } => Proposition::Implication {
            premise: Box::new(returned_for_result(premise, result, value)),
            conclusion: Box::new(returned_for_result(conclusion, result, value)),
        },
        Proposition::Conjunction(conjuncts) => Proposition::Conjunction(parts(conjuncts)),
        Proposition::Disjunction(disjuncts) => Proposition::Disjunction(parts(disjuncts)),
        other => other.clone(),
    }
}
