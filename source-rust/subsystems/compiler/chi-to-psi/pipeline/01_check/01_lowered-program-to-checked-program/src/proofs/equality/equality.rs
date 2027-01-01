// Mathematical equality prover for `ClauseIdentity` goals: we translate the
// goal and its dominating equality hypotheses (entry requirements, callee and
// realization guarantees, call congruences, scalar copy axioms, and same-type
// integer identity bridges) into a kernel `TermArena` signature, search for a
// chain of `IdEliminate` rewrites from the left endpoint to the right, and verify
// the resulting `MathematicalProofEvidence` through the proof kernel before
// encoding it.
//
// Each submodule owns one step of that pipeline:
// - `declarations`: lowers carriers, field-product records, finite sums, law
//   citations, and quotient soundness into `TermArena` declarations and drives
//   recursive field-by-field `prove_identity`.
// - `normalization`: classifies signature entries (`Definitions`), derives
//   constructor disjointness and injectivity, and normalizes terms while
//   leaving functions-by-cases folded until applied to a concrete constructor.
// - `rearrangement`: canonicalizes terms under licensed associativity,
//   commutativity, and distributivity laws within the `index_expansion_terms`
//   summand budget.
// - `search`: runs bounded rewrite search (with ground Knuth-Bendix completion
//   fallback when BFS exhausts its step budget) to produce a candidate kernel
//   proof term.
// - `finite_sum`: synthesizes kernel case-test functions and payload-free sum
//   reconstruction proofs.

// Scope boundary: this module decides kernel `Id` equalities (plus quotient
// soundness reductions to representative identities). Arithmetic inequalities,
// linear bounds, and `FloatMeaning` identities belong to `proofs::prove` and
// are skipped here.

use proof_admission::PlainData;
use proof_admission::{
    Budget, Context, CoreError, Term, TermArena, TermHandle, infer_type, shift, weak_head_normalize,
};
use terminal_check_tables::mathematics::{FunctionCases, SignatureEntry, SignatureEntryKind};

/// Which proof-work limit stopped an equality proof search.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum BudgetLimit {
    SearchSteps,
    KernelSteps,
    IndexExpansionTerms {
        limit: usize,
        summands: Option<usize>,
    },
}

impl BudgetLimit {
    pub(crate) fn unproved_cause(self) -> UnprovedCause {
        match self {
            Self::IndexExpansionTerms { limit, summands } => {
                UnprovedCause::IndexExpansionTermsExhausted {
                    limit: limit as u64,
                    requested: summands.map_or(u64::MAX, |count| count as u64),
                }
            }
            Self::SearchSteps | Self::KernelSteps => UnprovedCause::BudgetExhausted,
        }
    }

    pub(crate) fn describe(self) -> String {
        match self {
            Self::SearchSteps => {
                "mathematical equality proof budget exhausted (search step limit)".to_owned()
            }
            Self::KernelSteps => {
                "mathematical equality proof budget exhausted (kernel conversion step limit)"
                    .to_owned()
            }
            Self::IndexExpansionTerms {
                limit,
                summands: Some(count),
            } => format!(
                "mathematical equality proof budget exhausted: product expansion requires {count} summands, exceeding `index_expansion_terms` limit {limit}"
            ),
            Self::IndexExpansionTerms {
                limit,
                summands: None,
            } => format!(
                "mathematical equality proof budget exhausted: product expansion summand count overflows, exceeding `index_expansion_terms` limit {limit}"
            ),
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum SearchError {
    NoProof,
    Budget(BudgetLimit),
    Kernel(CoreError),
}

impl From<CoreError> for SearchError {
    fn from(error: CoreError) -> Self {
        match error {
            CoreError::StepCeiling => Self::Budget(BudgetLimit::KernelSteps),
            error @ CoreError::DummyTerm
            | error @ CoreError::UnboundVariable { .. }
            | error @ CoreError::LevelOverflow
            | error @ CoreError::UnboundLevelParameter { .. }
            | error @ CoreError::NotASort { .. }
            | error @ CoreError::NotAFunction { .. }
            | error @ CoreError::NotAPair { .. }
            | error @ CoreError::StrictCaseMotiveCodomain { .. }
            | error @ CoreError::CaseMotiveCodomainNotAUniverse { .. }
            | error @ CoreError::StrictIdentityDomain { .. }
            | error @ CoreError::NotAnIdentity { .. }
            | error @ CoreError::IdentityMotiveCodomainNotAFunction { .. }
            | error @ CoreError::StrictIdentityMotiveCodomain { .. }
            | error @ CoreError::IdentityMotiveCodomainNotAUniverse { .. }
            | error @ CoreError::StrictSquashDomain { .. }
            | error @ CoreError::NotASquash { .. }
            | error @ CoreError::SquashTargetNotStrict { .. }
            | error @ CoreError::NonStrictBoxDomain { .. }
            | error @ CoreError::NotABox { .. }
            | error @ CoreError::BoxMotiveCodomainNotAUniverse { .. }
            | error @ CoreError::UnknownDeclaration { .. }
            | error @ CoreError::DeclarationArityMismatch { .. }
            | error @ CoreError::ArgumentTypeMismatch { .. }
            | error @ CoreError::TypeMismatch { .. }
            | error @ CoreError::InvalidInductiveDeclaration
            | error @ CoreError::InductiveSortNotRelevant
            | error @ CoreError::InductiveParameterMismatch
            | error @ CoreError::InductiveUniverseViolation
            | error @ CoreError::NonStrictlyPositiveOccurrence
            | error @ CoreError::InvalidConstructorReturnType
            | error @ CoreError::InvalidRecursorType => Self::Kernel(error),
        }
    }
}

#[derive(Clone, Copy)]
struct Equality {
    carrier: TermHandle, // Kernel type `T` of both endpoints.
    from: TermHandle,    // Left endpoint of the directed rewrite rule.
    to: TermHandle,      // Right endpoint of the directed rewrite rule.
    proof: TermHandle,   // Kernel term of type `Id carrier from to`.
}

impl Equality {
    /// Eliminate this equality with a conclusion under two new binders:
    /// the destination and the proof that the source equals it.
    fn eliminate(
        self,
        arena: &mut TermArena,
        conclusion: TermHandle,
        base: TermHandle,
    ) -> TermHandle {
        let ty = shift(arena, self.carrier, 0, 1);
        let left = shift(arena, self.from, 0, 1);
        let right = arena.insert(Term::Variable(0));
        let domain = arena.insert(Term::Id { ty, left, right });
        let body = arena.insert(Term::Lambda {
            domain,
            body: conclusion,
        });
        let motive = arena.insert(Term::Lambda {
            domain: self.carrier,
            body,
        });
        arena.insert(Term::IdEliminate {
            motive,
            base,
            endpoint: self.to,
            proof: self.proof,
        })
    }

    fn reversed(self, arena: &mut TermArena) -> Self {
        let ty = shift(arena, self.carrier, 0, 2);
        let left = arena.insert(Term::Variable(1));
        let right = shift(arena, self.from, 0, 2);
        let conclusion = arena.insert(Term::Id { ty, left, right });
        let base = arena.insert(Term::Refl {
            ty: self.carrier,
            value: self.from,
        });
        Self {
            from: self.to,
            to: self.from,
            proof: self.eliminate(arena, conclusion, base),
            ..self
        }
    }
}

/// One step from a term into one of its subterms: the term, which slot was
/// entered, and how many binders of the whole expression lie above the term.
#[derive(Clone, Copy)]
struct Surrounding {
    parent: TermHandle,
    slot: usize,
    depth: u32,
}

/// Rebuild the expression around `value`, as seen under `binders` more
/// binders than the expression itself.
fn plug(
    arena: &mut TermArena,
    path: &[Surrounding],
    mut value: TermHandle,
    binders: u32,
) -> TermHandle {
    for frame in path.iter().rev() {
        let node = arena.get(frame.parent);
        // Almost all kernel nodes have <= 8 children; keep them on the stack
        // and spill to a Vec only for unusually wide nodes.
        let mut inline = [value; 8];
        let mut len = 0usize;
        let mut overflow: Option<Vec<TermHandle>> = None;
        for (slot, (child, bound)) in node.bound_children().enumerate() {
            let next = if slot == frame.slot {
                value
            } else {
                shift(arena, child, frame.depth + bound, binders)
            };
            if let Some(extra) = overflow.as_mut() {
                extra.push(next);
            } else if len < inline.len() {
                inline[len] = next;
                len += 1;
            } else {
                let mut extra = Vec::with_capacity(len + 1);
                extra.extend_from_slice(&inline);
                extra.push(next);
                overflow = Some(extra);
            }
        }
        let rebuilt = match overflow.as_deref() {
            Some(children) => node.rebuilt(children),
            None => node.rebuilt(&inline[..len]),
        };
        value = arena.insert(rebuilt);
    }
    value
}

fn abstract_subterm(
    arena: &mut TermArena,
    focus: TermHandle,
    target: TermHandle,
    depth: u32,
) -> TermHandle {
    if arena.structurally_equal_shifted(target, focus, depth) {
        return arena.insert(Term::Variable(depth));
    }
    let node = arena.get(focus);
    let mut inline = [focus; 8];
    let mut len = 0usize;
    let mut overflow: Option<Vec<TermHandle>> = None;
    let mut changed = false;
    for (child, bound) in node.bound_children() {
        let rewritten = abstract_subterm(arena, child, target, depth + bound);
        changed |= rewritten != child;
        if let Some(extra) = overflow.as_mut() {
            extra.push(rewritten);
        } else if len < inline.len() {
            inline[len] = rewritten;
            len += 1;
        } else {
            let mut extra = Vec::with_capacity(len + 1);
            extra.extend_from_slice(&inline);
            extra.push(rewritten);
            overflow = Some(extra);
        }
    }
    if !changed {
        return focus;
    }
    let rebuilt = match overflow.as_deref() {
        Some(children) => node.rebuilt(children),
        None => node.rebuilt(&inline[..len]),
    };
    arena.insert(rebuilt)
}

/// `term` with every occurrence of `target` replaced by one new variable,
/// stated under that variable: bound just outside the term, it gives back
/// `term` when it is `target`. Both terms are in normal form, so an
/// occurrence is a subterm equal to `target` as written.
pub(crate) fn abstracted(
    arena: &mut TermArena,
    term: TermHandle,
    target: TermHandle,
) -> TermHandle {
    let current = shift(arena, term, 0, 1);
    let target = shift(arena, target, 0, 1);
    abstract_subterm(arena, current, target, 0)
}

/// Whether `needle` is a proper subterm of `term`.
fn occurs(arena: &TermArena, needle: TermHandle, term: TermHandle) -> bool {
    occurs_at(arena, needle, term, 0)
}

fn occurs_at(arena: &TermArena, needle: TermHandle, term: TermHandle, depth: u32) -> bool {
    arena.get(term).bound_children().any(|(child, bound)| {
        let child_depth = depth + bound;
        arena.structurally_equal_shifted(needle, child, child_depth)
            || occurs_at(arena, needle, child, child_depth)
    })
}

/// How many term nodes the term has.
fn size(arena: &TermArena, term: TermHandle) -> usize {
    1 + arena
        .get(term)
        .children()
        .map(|child| size(arena, child))
        .sum::<usize>()
}

fn charge(remaining: &mut usize) -> Result<(), SearchError> {
    *remaining = remaining
        .checked_sub(1)
        .ok_or(SearchError::Budget(BudgetLimit::SearchSteps))?;
    Ok(())
}

use crate::{call_contracts, graph::Graph, hypotheses};
use proof_admission::{
    Declaration, DeclarationKind, Level, MathematicalCoreDecision, MathematicalJudgmentReceipt,
    MathematicalProofEvidence, Signature, Sort, check_signature, extend_signature,
};
use semantic_vocabulary::{
    CanonicalStructuralPathSegment, ClauseCarrier, ClauseDeclaration, ClauseIdentity,
    ClauseOperand, IntegerType, MachineId, ObligationId, PlaceId, Proposition, ScalarTerm,
    ScalarType, StructuralFieldId, StructuralTypeId, TargetMachineCallable,
};
use terminal_check_tables::mathematics::IdentityTable;
use terminal_check_tables::{
    Checked, Construct, KnowledgeId, MachineTables, ProgramPoint, RefusalReason, UnprovedCause,
};
use terminal_check_tables::{edges::Callee, values::Justification};
use terminal_psi::{TerminalIdentityIndex, TerminalMachine, TerminalModule};

mod declarations;
mod finite_sum;
mod normalization;
mod rearrangement;
mod search;

pub use declarations::Judgment;
use declarations::{Declarations, FieldCarrier, Named, Unproved, bridged_integer};
pub(crate) use declarations::{IdentityTables, LawScope, check_identity_table};
use normalization::UnfoldingMode;
pub(crate) use normalization::{Definitions, normal, spine};
pub(crate) use rearrangement::{Distribution, License, Licenses, MAX_SUMMANDS};
use rearrangement::{
    Rewriting, exchange, mentions, order, paired, rearrange, rearrange_bounded, rewrite,
};
pub(crate) use search::{EqualitySearchEnv, prove, prove_licensed};

fn declaration_refusal(
    machine: MachineId,
    obligation: ObligationId,
    why: &str,
) -> terminal_check_tables::Refusal {
    let core = why
        .strip_prefix("the machine's Identity table cannot be declared: ")
        .unwrap_or(why);
    let reason = match core {
        "an Identity table for a module with no machine"
        | "a named signature entry has no declaration"
        | "the same signature entry has two different types"
        | "a trait operation that is not in the form's Identity table"
        | "a cited law that is not in the form's Identity table"
        | "a field outside its record"
        | "an input whose root has no declared record"
        | "law names storage outside its telescope"
        | "Identity operand does not match its declared type"
        | "an Identity table names no input"
        | "law scalar names a foreign input"
        | "mathematical machine outside its signature"
        | "a construction whose fields differ from its record's"
        | "a case outside its sum"
        | "a case construction has the wrong number of fields"
        | "citation changed the law's endpoints or term table"
        | "law has no declaration identities for its scalar inputs"
        | "proof citation changed a type"
        | "citation changed the selected law operation"
        | "law has a foreign formal"
        | "one formal received different values at a single citation"
        | "law needs a supplied term for each formal" => RefusalReason::ForeignIdentity,
        _ => RefusalReason::Unsupported,
    };
    crate::refusal(reason, machine, Construct::Obligation(obligation), why)
}

pub(crate) fn discharge(
    module: &TerminalModule,
    machine: &TerminalMachine,
    tables: &MachineTables,
    graph: &Graph,
    storage: &crate::places::Storage<'_>,
    point: ProgramPoint,
    obligation: ObligationId,
    goal: &ClauseIdentity,
    law_instances: &[MachineId],
    identities: Option<&IdentityTables>,
    auto_licenses: Option<usize>,
    entry: &mut (impl crate::Bindings<Error = crate::Unbound> + ?Sized),
) -> Checked<Judgment> {
    let known = hypotheses(graph, tables, machine.id, obligation, point)?;
    let unavailable = |why: &str| {
        crate::refusal(
            RefusalReason::Unsupported,
            machine.id,
            Construct::Obligation(obligation),
            why,
        )
    };
    let foreign = |why: &str| {
        crate::refusal(
            RefusalReason::ForeignIdentity,
            machine.id,
            Construct::Obligation(obligation),
            why,
        )
    };
    let declaration_error = |why: &str| declaration_refusal(machine.id, obligation, why);
    // A machine of a generic check form with const record parameters
    // starts from the form's Identity table, which the kernel checked once.
    // Any other machine has no trait operation or law to share and declares
    // what each obligation names.
    let table = identities
        .map(|table| table.as_ref().map_err(|why| declaration_error(why)))
        .transpose()?;
    let mut declarations = match table {
        Some(table) => Declarations::from_table(module, machine, table, entry),
        None => Declarations::new(module, machine, Some(entry)),
    };
    let mut proofs = Vec::new();
    let mut citations = Vec::new();
    let mut premises = Vec::new();
    fn push_conjuncts<'a>(proposition: &'a Proposition, out: &mut Vec<&'a Proposition>) {
        if let Proposition::Conjunction(parts) = proposition {
            for part in parts {
                push_conjuncts(part, out);
            }
        } else {
            out.push(proposition);
        }
    }
    let mut flattened_assumptions = Vec::with_capacity(known.assumptions.len());
    for (&row, premise) in known.assumption_rows.iter().zip(&known.assumptions) {
        let mut parts = Vec::new();
        push_conjuncts(premise, &mut parts);
        for part in parts {
            flattened_assumptions.push((row, part));
        }
    }
    for &(row, premise) in &flattened_assumptions {
        let justification = tables.knowledge.get(row).map(|row| &row.justification);
        // FloatMeaning and ByteContents identities belong to `proofs::prove`.
        if matches!(
            premise,
            Proposition::DeclarationIdentity(actual)
                if actual.is_float_meaning() || actual.is_byte_contents()
        ) {
            continue;
        }
        if let Some(Justification::EntryRequirement { clause }) = justification
            && let Proposition::DeclarationIdentity(actual) = premise
        {
            // Only the caller owes this hypothesis. Rejoin the row to this
            // machine's published input clause before binding its proof.
            // A clause over an input's field, such as a raw float Identity
            // of `a.x`, is known over the value that field held, as these
            // bindings state it.
            let mut current = true;
            for value in &actual.values {
                current = match &value.operand {
                    ClauseOperand::Input(subject) => {
                        storage.entry_borrow_is_current(&subject.clone().into(), point)?
                    }
                    ClauseOperand::ProjectedInput(subject) => {
                        storage.entry_borrow_is_current(subject, point)?
                    }
                    ClauseOperand::Scalar(_)
                    | ClauseOperand::Formal(_)
                    | ClauseOperand::Application { .. }
                    | ClauseOperand::MathematicalApplication { .. }
                    | ClauseOperand::FloatMeaning(_)
                    | ClauseOperand::ByteContents(_)
                    | ClauseOperand::Construction { .. }
                    | ClauseOperand::CaseTest { .. } => true,
                };
                if !current {
                    break;
                }
            }
            if !current {
                continue;
            }
            let declared = machine.requires.get(*clause as usize);
            let mut stated = || {
                let declared = declared?;
                let entry = declarations.entry.as_deref_mut()?;
                crate::entry_snapshot_conjuncts(declared, entry).ok()
            };
            if declared != Some(premise) && !stated().is_some_and(|stated| stated.contains(premise))
            {
                return Err(foreign(
                    "entry equality differs from its declared requirement",
                ));
            }
            premises.push(
                declarations
                    .identity(actual, &[])
                    .map_err(declaration_error)?,
            );
            citations.push(row);
            continue;
        }
        let Proposition::DeclarationIdentity(actual) = premise else {
            continue;
        };
        // The result of an earlier call of a total comparison is the same
        // application of its operation to the same, unmodified inputs
        // (`contracts.md#equality-bridges-and-comparison-facts`).
        let (invocation, clause, congruence) = match justification {
            Some(Justification::CalleeGuarantee { invocation, clause }) => {
                (invocation, Some(clause), false)
            }
            // A sibling's own guarantee names no clause of the call's
            // contract, so it cites no law; it is still owed by that body.
            Some(Justification::RealizationGuarantee { invocation, .. }) => {
                (invocation, None, false)
            }
            Some(Justification::CallCongruence { invocation }) => (invocation, None, true),
            Some(
                Justification::OperationSemantics(..)
                | Justification::EntryRequirement { .. }
                | Justification::FormalType
                | Justification::TheoremGuarantee { .. }
                | Justification::BranchCondition { .. }
                | Justification::DispatchBinding { .. }
                | Justification::ExcludedDispatchCase { .. }
                | Justification::BlockInvariant { .. }
                | Justification::Derived { .. },
            )
            | None => continue,
        };
        let call = tables
            .invocations
            .get(*invocation)
            .ok_or_else(|| foreign("citation lost its invocation"))?;
        if let Some(clause) = clause
            && let Callee::Declared(TargetMachineCallable::Machine(callee)) = call.callee
            && law_instances.binary_search(&callee).is_ok()
        {
            let call = call_contracts::invocation(module, machine, tables, *invocation, call)?;
            if call.contract.requires.is_empty() {
                let Some(Proposition::DeclarationIdentity(original)) =
                    call.contract.ensures.iter().nth(*clause as usize)
                else {
                    return Err(foreign("citation lost its declared equality"));
                };
                proofs.push(
                    declarations
                        .cite(callee, *clause, original, actual, &call.contract)
                        .map_err(declaration_error)?,
                );
                citations.push(row);
                continue;
            }
        }
        // A cited theorem or helper whose requirements were already proved at
        // the call site supplies the same field or value identity premise as
        // an entry requirement (`contracts.md#record-identity-from-field-identities`),
        // provided its observations still describe the storage at this use.
        let mut fresh = true;
        for value in &actual.values {
            let subject = match &value.operand {
                ClauseOperand::Input(subject) => subject.clone().into(),
                ClauseOperand::ProjectedInput(subject) => subject.clone(),
                ClauseOperand::Scalar(_)
                | ClauseOperand::Formal(_)
                | ClauseOperand::Application { .. }
                | ClauseOperand::MathematicalApplication { .. }
                | ClauseOperand::FloatMeaning(_)
                | ClauseOperand::ByteContents(_)
                | ClauseOperand::Construction { .. }
                | ClauseOperand::CaseTest { .. } => continue,
            };
            let formal = machine.structural_parameter(subject.root);
            let invocation = match call.site {
                terminal_check_tables::InvocationSite::Operation(operation) => Some(operation),
                terminal_check_tables::InvocationSite::ExternalCompletion(_)
                | terminal_check_tables::InvocationSite::InvokeNoNormal(_)
                | terminal_check_tables::InvocationSite::Cleanup { .. } => None,
            };
            // A borrowed scalar names its exact place. A call with a shared
            // borrow observes that place at invocation, even if another field
            // or element of the same formal changes.
            let selected_borrow = !subject.path.is_empty()
                && formal.is_some_and(|formal| {
                    matches!(
                        value.carrier,
                        ClauseCarrier::Structural(leaf)
                            if terminal_semantics::indexed_borrowed_scalar_declaration(
                                declarations.type_index(),
                                formal.structural_type,
                                &subject.path,
                            ) == Some(leaf)
                    )
                });
            fresh = if selected_borrow && invocation.is_some() {
                storage.borrowed_payload_is_current(&subject, invocation, point)?
            } else {
                (!congruence && formal.is_some())
                    || invocation
                        .is_some_and(|operation| storage.unmodified_since(subject.root, operation))
            };
            if !fresh {
                break;
            }
        }
        if !fresh {
            continue;
        }
        premises.push(
            declarations
                .identity(actual, &[])
                .map_err(declaration_error)?,
        );
        citations.push(row);
    }
    let expected = declarations
        .identity(goal, &[])
        .map_err(declaration_error)?;
    // An equality of a value an input's field held at entry, such as the
    // instantiated requirement `a.x == b.x`, is a field identity the goal
    // may rebuild a record from. Other scalar equalities stay with the
    // arithmetic prover.
    let value_or_literal = |term: &ScalarTerm| {
        matches!(
            term,
            ScalarTerm::Value { .. }
                | ScalarTerm::Boolean(_)
                | semantic_vocabulary::scalar_integer_literal!()
                | ScalarTerm::IeeeFloatLiteral(_)
        )
    };
    let realized_term = |term: &ScalarTerm| {
        value_or_literal(term)
            || matches!(
                term,
                ScalarTerm::IntegerEqual {
                    scalar_type,
                    left,
                    right,
                } if bridged_integer(*scalar_type, left, right)
                    && value_or_literal(left)
                    && value_or_literal(right)
            )
    };
    let mut connected_contents = declarations.contents.clone();
    let mut remaining_equalities = Vec::new();
    for &(row, premise) in &flattened_assumptions {
        let Proposition::Equal(left, right) = premise else {
            continue;
        };
        // What a sibling member or callee ensures of a call's scalar result
        // (such as `ensures result`, `ensures result == 3u64`, or
        // `ensures result == (left.value == right.value)`) is an identity
        // that joins the call's congruence fact (`CallCongruence`).
        let realized =
            declarations::same_equality_scalar_type(left.scalar_type(), right.scalar_type())
                && realized_term(left)
                && realized_term(right)
                && matches!(
                    tables.knowledge.get(row).map(|known| &known.justification),
                    Some(
                        Justification::RealizationGuarantee { .. }
                            | Justification::CalleeGuarantee { .. }
                    )
                );
        if realized {
            if let Ok(premise) = declarations.scalar_identity(left, right) {
                premises.push(premise);
                citations.push(row);
                if connected_contents
                    .iter()
                    .any(|held| held == left || held == right)
                {
                    if !connected_contents.contains(left) {
                        connected_contents.push(left.clone());
                    }
                    if !connected_contents.contains(right) {
                        connected_contents.push(right.clone());
                    }
                }
            }
            continue;
        }
        remaining_equalities.push((row, left, right, false));
    }
    loop {
        let mut progressed = false;
        for (row, left, right, used) in &mut remaining_equalities {
            if *used
                || !declarations::same_equality_scalar_type(left.scalar_type(), right.scalar_type())
            {
                continue;
            }
            if !connected_contents
                .iter()
                .any(|held| held == *left || held == *right)
            {
                continue;
            }
            premises.push(
                declarations
                    .scalar_identity(left, right)
                    .map_err(declaration_error)?,
            );
            citations.push(*row);
            if !connected_contents.contains(left) {
                connected_contents.push((*left).clone());
            }
            if !connected_contents.contains(right) {
                connected_contents.push((*right).clone());
            }
            *used = true;
            progressed = true;
        }
        if !progressed {
            break;
        }
    }
    // An operation that copies a scalar or loads a literal preserves its
    // exact identity, including the bits of a floating-point value.
    // Arithmetic and comparisons have their own proof rules.
    for (&row, axiom) in known.axiom_rows.iter().zip(&known.axioms) {
        let Proposition::Equal(left, right) = axiom else {
            continue;
        };
        if !declarations::same_equality_scalar_type(left.scalar_type(), right.scalar_type())
            || !value_or_literal(left)
            || !value_or_literal(right)
        {
            continue;
        }
        // Only bring a non-floating operand into this judgment if the
        // obligation or one of its hypotheses already names its value.
        if !matches!(left.scalar_type(), ScalarType::IeeeFloat(_))
            && [left, right].into_iter().any(|term| {
                matches!(term, ScalarTerm::Value { .. })
                    && !declarations
                        .entries
                        .iter()
                        .any(|(name, _)| matches!(name, Named::Scalar(held) if held == term))
            })
        {
            continue;
        }
        premises.push(
            declarations
                .scalar_identity(left, right)
                .map_err(declaration_error)?,
        );
        citations.push(row);
    }
    // Two classes of a quotient of data that has storage: the soundness
    // that relates them, declared with everything else the obligation
    // names.
    let soundness = match tables
        .quotient_soundness
        .iter()
        .position(|row| row.classes == *goal)
    {
        Some(position) => {
            let related = &tables.quotient_soundness[position].related;
            let (statement, sound) = declarations
                .soundness(position, related, expected)
                .map_err(declaration_error)?;
            let carrier = FieldCarrier::Clause(related.values[related.left as usize].carrier);
            Some((statement, sound, carrier))
        }
        None => None,
    };
    let mut budget = Budget::default();
    let field_name = |identity: TerminalIdentityIndex| {
        let text = module.identities.text(identity).unwrap_or("?");
        text.rsplit(['.', ':', '\\'])
            .next()
            .unwrap_or(text)
            .to_owned()
    };
    let kernel_error = |error| match error {
        SearchError::Budget(limit) => crate::unproved(
            machine.id,
            obligation,
            limit.unproved_cause(),
            limit.describe(),
        ),
        SearchError::NoProof => crate::unproved(
            machine.id,
            obligation,
            UnprovedCause::NoDerivation,
            "no available equality proves the stated Identity".into(),
        ),
        SearchError::Kernel(error) => crate::unproved(
            machine.id,
            obligation,
            UnprovedCause::KernelRefused,
            format!("mathematical kernel: {error:?}"),
        ),
    };
    // A record Identity that no equality proves names the first field
    // whose identity is missing.
    let refused = |unproved: Unproved| {
        if unproved.error != SearchError::NoProof || unproved.field.is_empty() {
            return kernel_error(unproved.error);
        }
        let path: Vec<_> = unproved
            .field
            .iter()
            .map(|&field| field_name(field))
            .collect();
        crate::unproved(
            machine.id,
            obligation,
            UnprovedCause::NoDerivation,
            format!(
                "no available equality proves the stated Identity: \
                 nothing proves the identity of field `{}`",
                path.join(".")
            ),
        )
    };
    declarations
        .declare_integer_bridges()
        .map_err(declaration_error)?;
    // A table of ordinary declarations can be extended directly. Rechecking
    // an inductive block also reconstructs its constructor and recursor tables.
    let signature = match table {
        Some(table) if table.all_ordinary => extend_signature(
            &mut declarations.arena,
            &Signature::from_declarations(table.declarations.clone()),
            &declarations.signature[table.declarations.len()..],
            &mut budget,
        )
        .map_err(|refused| refused.error),
        _ => check_signature(
            &mut declarations.arena,
            &declarations.signature,
            &mut budget,
        ),
    }
    .map_err(|error| kernel_error(error.into()))?;
    let mut context = Context::empty().with_signature(signature);
    for index in 0..premises.len() {
        let index =
            u32::try_from(index).map_err(|_| unavailable("too many equality hypotheses"))?;
        proofs.push(declarations.arena.insert(Term::Variable(index)));
    }
    for &premise in &premises {
        context = context.extend(premise);
    }
    // What the premises give through the same-type integer identity bridge.
    let bridged = declarations
        .integer_bridges(&context, &proofs, &mut budget)
        .map_err(declaration_error)?;
    proofs.extend(bridged);
    let licenses = match (auto_licenses, table) {
        (Some(index_expansion_terms), Some(table)) => {
            proofs.extend(table.unit_laws.iter().copied());
            Licenses {
                operations: &table.licenses,
                distributions: &table.distributions,
                index_expansion_terms,
            }
        }
        _ => Licenses::default(),
    };
    let Term::Id { left, right, .. } = declarations.arena.get(expected) else {
        unreachable!("an Identity denotes kernel Id")
    };
    let proved = declarations.prove_identity(
        &context,
        FieldCarrier::Clause(goal.values[goal.left as usize].carrier),
        left,
        right,
        &proofs,
        licenses,
        &mut budget,
    );
    let proof = match proved {
        Ok(proof) => proof,
        // Two classes of a quotient of data that has storage are equal when
        // their representatives are related: the quotient's soundness at
        // them, applied to a proof of the relation.
        Err(unproved) if unproved.error == SearchError::NoProof => {
            let Some((statement, sound, carrier)) = soundness else {
                return Err(refused(unproved));
            };
            let Term::Id { left, right, .. } = declarations.arena.get(statement) else {
                unreachable!("an Identity denotes kernel Id")
            };
            let evidence = declarations
                .prove_identity(
                    &context,
                    carrier,
                    left,
                    right,
                    &proofs,
                    licenses,
                    &mut budget,
                )
                .map_err(refused)?;
            declarations.arena.apply_arguments(sound, &[evidence])
        }
        Err(unproved) => return Err(refused(unproved)),
    };
    let proof_evidence = MathematicalProofEvidence::with_signature(
        declarations.signature,
        premises,
        proof,
        expected,
    );
    let receipt =
        MathematicalJudgmentReceipt::verify(&mut declarations.arena, &proof_evidence, &mut budget)
            .map_err(|error| kernel_error(error.into()))?;
    let bytes =
        terminal_codec::encode_mathematical_proof_evidence(&declarations.arena, &proof_evidence)
            .map_err(|_| unavailable("could not encode the judged mathematical term"))?;
    Ok(Judgment {
        goal: goal.clone(),
        citations,
        decision: MathematicalCoreDecision::Judged(receipt),
        proof_evidence: bytes,
    })
}

#[cfg(test)]
mod integer_bridge_tests {
    use super::bridged_integer;
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarTerm, ScalarType, ValueId};

    fn subject(position: u64, scalar_type: IntegerType) -> ScalarTerm {
        ScalarTerm::value(
            ValueId::new(position).expect("a value id"),
            ScalarType::Integer(scalar_type),
        )
    }

    /// The bridge has two subjects of the comparison's own integer type.
    /// `7i == 7u` is true, but its operands cannot form one identity.
    #[test]
    fn the_bridge_takes_only_two_operands_of_one_integer_type() {
        let narrow = IntegerType::new(IntegerSign::Signed, 32).expect("i32");
        let wide = IntegerType::new(IntegerSign::Signed, 64).expect("i64");
        let unsigned = IntegerType::new(IntegerSign::Unsigned, 32).expect("u32");
        let address = IntegerType::supported_address_representation();
        assert!(bridged_integer(
            narrow,
            &subject(1, narrow),
            &subject(2, narrow)
        ));
        assert!(!bridged_integer(
            narrow,
            &subject(1, narrow),
            &subject(2, wide)
        ));
        assert!(!bridged_integer(
            wide,
            &subject(1, narrow),
            &subject(2, wide)
        ));
        assert!(!bridged_integer(
            narrow,
            &subject(1, narrow),
            &subject(2, unsigned)
        ));
        assert!(!bridged_integer(
            address,
            &subject(1, address),
            &subject(2, address)
        ));
    }

    #[test]
    fn declaration_refusal_separates_foreign_table_defects_from_unserved_forms() {
        use super::declaration_refusal;
        use semantic_vocabulary::{MachineId, ObligationId};
        use terminal_check_tables::RefusalReason;

        let machine = MachineId::new(1).expect("nonzero machine id");
        let obligation = ObligationId::new(1).expect("nonzero obligation id");

        for defect in [
            "a cited law that is not in the form's Identity table",
            "a trait operation that is not in the form's Identity table",
            "citation changed the law's endpoints or term table",
            "law has a foreign formal",
            "an input whose root has no declared record",
        ] {
            assert_eq!(
                declaration_refusal(machine, obligation, defect).reason,
                RefusalReason::ForeignIdentity,
                "{defect}"
            );
        }

        for unserved in [
            "a path step other than a field has no kernel term",
            "a product of no fields",
            "no whole-value mathematical input for this clause operand",
        ] {
            assert_eq!(
                declaration_refusal(machine, obligation, unserved).reason,
                RefusalReason::Unsupported,
                "{unserved}"
            );
        }
    }

    #[test]
    fn abstracted_replaces_all_occurrences_under_binders_in_one_pass() {
        use super::{Term, TermArena, abstracted, shift};

        let mut arena = TermArena::new();
        let f = arena.insert(Term::Constant {
            declaration: 1,
            levels: Vec::new(),
        });
        let a = arena.insert(Term::Constant {
            declaration: 2,
            levels: Vec::new(),
        });
        let b = arena.insert(Term::Constant {
            declaration: 3,
            levels: Vec::new(),
        });
        let value_type = arena.insert(Term::Two);
        // target = f(a)
        let target = arena.insert(Term::Apply {
            function: f,
            argument: a,
        });
        // body = (lambda x: Two. f(f(a))(x))(f(a))
        let inner_var = arena.insert(Term::Variable(0));
        let inner_app1 = arena.insert(Term::Apply {
            function: f,
            argument: target,
        });
        let inner_app2 = arena.insert(Term::Apply {
            function: inner_app1,
            argument: inner_var,
        });
        let lam = arena.insert(Term::Lambda {
            domain: value_type,
            body: inner_app2,
        });
        let whole = arena.insert(Term::Apply {
            function: lam,
            argument: target,
        });

        let result = abstracted(&mut arena, whole, target);
        // Expected: (lambda x: Two. f(Var(1))(Var(0)))(Var(0))
        let hole_outer = arena.insert(Term::Variable(0));
        let hole_inner = arena.insert(Term::Variable(1));
        let exp_inner1 = arena.insert(Term::Apply {
            function: f,
            argument: hole_inner,
        });
        let exp_inner2 = arena.insert(Term::Apply {
            function: exp_inner1,
            argument: inner_var,
        });
        let exp_lam = arena.insert(Term::Lambda {
            domain: value_type,
            body: exp_inner2,
        });
        let expected = arena.insert(Term::Apply {
            function: exp_lam,
            argument: hole_outer,
        });
        assert!(arena.structurally_equal(result, expected));

        // Unchanged term when target does not occur.
        let other = arena.insert(Term::Apply {
            function: f,
            argument: b,
        });
        let unchanged = abstracted(&mut arena, other, target);
        let shifted_other = shift(&mut arena, other, 0, 1);
        assert!(arena.structurally_equal(unchanged, shifted_other));
    }
}
