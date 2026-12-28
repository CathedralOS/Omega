// The lowered-form checker's single verdict boundary (`RouteVerdict`).
//
// Whole-compilation routing takes its answer from this module and nowhere else.
// For a single closure, `examination` runs pre-checks, owned cleanup, affine
// verification (`affine`), proof discharge, ceiling checks, and synchronization
// progress checks, then assembles one `RouteVerdict`. For a full compilation,
// `compilation` sequences callable arrivals, compilation-wide laws, generic
// check forms and conformance witnesses (`witnesses`), the root closure, and
// Pass 2 post-optimization rechecking. Accepted closures flow into `accepted`
// (advisories, publication handoff, and proof-callable acceptance via
// `ranked_calls`), while `diagnostics` locates refusals via `Roster` and
// formats rejection messages.
//
// Verdict precedence is strict:
// - `Unsupported` (`RouteVerdict::FallBack`) wins over `Unproved`, because we
//   have not judged a closure we cannot lower whole and must report the
//   unsupported construct rather than a partial failure list.
// - `Rejected` wins over `Incomplete` whenever any obligation failed a rule the
//   prover owns, or when any structural failure (`Unestablished`, `Violation`,
//   `ConflictingLoan`, `ExceededCeiling`, or formation failure) occurred.
// - Only when every remaining failure is a missing prover rule or exhausted
//   budget do we return `RouteVerdict::Incomplete`.
// - Any other refusal (such as `ForeignIdentity`) is an internal route defect
//   returned as `Err`; a router must never accept a program on it.

// An undischarged obligation is always a compile error, never a runtime guard
// or fallback. Omega 00 trusts every obligation in the module it receives and
// attaches evidence only where a seal arrives, so a module with an undischarged
// obligation must never leave this boundary.
//
// `RouteVerdict::FallBack` keeps its historical name, but since the owner's
// ruling of 2026-11-12 nothing falls back to another checker: the router
// refuses the compilation naming the unsupported construct. `Incomplete`
// intentionally has no `Diagnostic` constructor here because the closed
// `Incomplete` resource table has no entry for proof goal forms yet, and an
// ordinary error diagnostic would misclassify it as `Reject`.

// Governing specifications and rulings:
// - `wiki/drafts/designs/check_on_lowered_form.md` ("Route one", Build)
// - `wiki/spec/packages/review.md` ("Unproved source contracts reject in Psi checking")
// - `wiki/spec/build/configuration.md` (unproved obligations grant no runtime fallback)
// - `wiki/spec/build/compiler_request.md` ("Outcomes": `Reject` vs `Incomplete`,
//   and failure to prove is not proof of falsehood)
// - `wiki/spec/terminal-psi/fact_validity.md` (falsehood must be proved, not
//   inferred from search failure)

mod accepted;
pub(crate) mod affine;
mod compilation;
mod diagnostics;
mod examination;
mod witnesses;

use terminal_check_tables::RootPurpose;
use terminal_check_tables::program::Elaboration;
use terminal_check_tables::{Checked, Refusal};

pub(crate) use accepted::AcceptedProgram;
pub use compilation::CompilationRefusal;
pub(crate) use compilation::{
    CompilationJudgment, CompilationJudgmentOptions, CompilationJudgmentRequest,
    OptimizationChanges, Recheck, judge_compilation_judgment, rejudge_optimized_closure,
};
#[cfg(any(test, feature = "test-support"))]
pub use compilation::{judge_compilation, judge_compilation_with_policy};
#[cfg(any(test, feature = "test-support"))]
pub use diagnostics::ConsumptionSite;
pub(crate) use diagnostics::Roster;
pub use diagnostics::{
    ConflictingUse, ExceededReach, ObligationSource, RuleViolation, UnestablishedUse,
    UnprovedObligation,
};

/// The checker's verdict for one closure.
#[derive(Debug)]
pub enum RouteVerdict {
    /// The kernel accepted a proof for every requirement in every machine.
    /// `seals` hold the operation proof evidence for Omega 00.
    Accepted(std::sync::Arc<AcceptedClosure>),
    /// The checker rejected the program. At least one list is non-empty:
    /// `unproved` lists requirements the prover could not prove (in machine
    /// and requirement order); `unestablished` lists storage uses reached
    /// without initialization on some path; `conflicts` lists invalid borrows;
    /// `exceeded` lists calls outside their caller's service reach; and
    /// `formations` lists invalid bound calling shapes.
    Rejected {
        /// Calling-shape failures found before lowering any body.
        formations: Vec<crate::CallableFormationFailure>,
        /// Language rule violations found while reading the typed trees.
        violations: Vec<RuleViolation>,
        unproved: Vec<UnprovedObligation>,
        unestablished: Vec<UnestablishedUse>,
        /// Invalid borrows that conflict with active access.
        conflicts: Vec<ConflictingUse>,
        /// Calls that exceed their caller's declared service reach.
        exceeded: Vec<ExceededReach>,
    },
    /// Every remaining proof check needs a missing rule or more search
    /// budget. Each entry records what stopped the prover.
    Incomplete(Vec<UnprovedObligation>),
    /// The checker does not support some construct or check in this closure
    /// yet. Holds the first unsupported refusal.
    FallBack(Refusal),
    /// The kernel checked every mathematical declaration once and judged
    /// every law. Reported after every closure.
    Laws(std::sync::Arc<crate::laws::SignatureJudgment>),
    /// Mathematical laws the checker could not prove. Refuses compilation.
    UnprovedLaws(Vec<crate::laws::UnprovedLaw>),
}

pub use super::publication::AcceptedClosure;
#[cfg(any(test, feature = "test-support"))]
pub use checked_program::{PublicationError, RoutePublication};

/// Checks a lowered closure and returns its verdict. Takes elaboration's
/// result directly, so an `Unsupported` elaboration produces `FallBack`.
pub fn judge(elaborated: Checked<Elaboration>) -> Checked<RouteVerdict> {
    judge_owing(elaborated, AppliedContracts::Undecided)
}

/// Controls how bodyless requirement rows are checked. Applied generic
/// helpers have bodies and always use the ordinary verdict.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum AppliedContracts {
    /// No implementation proof is available; a missing body keeps its
    /// ordinary refusal with no unchecked guarantee assumed.
    Undecided,
    /// Implementation proofs in this compilation check abstract requirement
    /// bodies. Callers still prove the complete contract.
    OwnCheckForms,
}

pub(crate) fn judge_owing(
    elaborated: Checked<Elaboration>,
    applied: AppliedContracts,
) -> Checked<RouteVerdict> {
    judge_owing_with_activity(
        elaborated,
        applied,
        &mut crate::ProofSearchActivity::default(),
    )
}

pub(super) fn judge_owing_with_activity(
    elaborated: Checked<Elaboration>,
    applied: AppliedContracts,
    activity: &mut crate::ProofSearchActivity,
) -> Checked<RouteVerdict> {
    let mut further = Vec::new();
    match examination::examine(
        elaborated,
        &[],
        &[],
        None,
        examination::ExamineOptions::default(),
        activity,
        &mut further,
    ) {
        Ok(examined) => examination::conclude(
            examined,
            applied,
            examination::JudgmentSubject::SelectedClosure(RootPurpose::Execution, &[]),
            &mut further,
        ),
        Err(decided) => decided,
    }
}
