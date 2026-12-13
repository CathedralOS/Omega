/*
The route's verdict on one program: the one result a whole-compilation router
takes from the lowered-form route, and the only way it should take one.

`wiki/drafts/designs/check_on_lowered_form.md` ("Route one", Build): "An
obligation the prover cannot discharge is a compile error for the program,
never a slower guarded form." Omega 00 trusts every obligation of the module
it is given and fills evidence only where a seal arrives, so a module with an
undischarged obligation must never reach it: Omega 00 would accept that
obligation with no evidence. A complete closure is accepted only after the
kernel has discharged every obligation and established every use of storage.
Suspension leaves the complete checked code in place. A program can also be
rejected for an unproved obligation or unestablished use, left incomplete
because the prover has no rule for a goal's form, or refused whole because
the route does not serve some construct in it
(`RefusalReason::Unsupported`). The variant is still named `FallBack`, but
nothing falls back since the owner's ruling of 2026-11-12: the router refuses
the compilation with an error naming the construct, and no other checker
judges it.

The specification says the same: `wiki/spec/packages/review.md`, "Unproved
source contracts reject in Psi checking"; `wiki/spec/build/configuration.md`,
an unproved obligation "grants no equality, inequality, implementation
selection or runtime fallback". A rejection names what was not proved and
why, and never claims the obligation is false
(`wiki/spec/build/compiler_request.md`, "Outcomes": "Failure to find a proof
is not proof of falsehood"; `wiki/spec/terminal-psi/fact_validity.md`: "The
false premise must be proved, not inferred from search failure"). The
diagnostic is an ordinary `Reject` error; no new outcome tag or exit code.

The two unproved outcomes, by the owner's ruling on
`unproved-goal-form-outcome`: a goal whose form the prover has rules for but
cannot establish from what the program states is `Reject`; a goal whose form
it has no rule for is `Incomplete`, the outcome table's "unsupported valid
case", with "no claim that the unproved conclusion is false"
(`wiki/spec/build/compiler_request.md`, "Outcomes"). Neither publishes an
artifact or a runtime fallback. `Reject` wins when both occur: the program
fails a checking rule whatever the other obligations hold. `Incomplete` has
no `Diagnostic` constructor here, because the closed `Incomplete` resource
table has no provision for a proof goal form yet, and a plain error would
publish it as `Reject`.

`Unsupported` wins over `Unproved`: the route has not judged a closure it
cannot lower whole, so it reports what it does not support rather than a
partial list of failures. Either way the program is not accepted. Any other
refusal is a defect of the route itself (an identity that does not resolve)
and is returned as `Err`; a router must not accept the program on it.

A use of storage that some path reaches with nothing established in it
(`RefusalReason::Unestablished`) is a compile error of the same standing as an
unproved obligation, but it is a structural judgment with no obligation row,
so a rejection carries the two lists side by side. One such use makes the
verdict `Rejected` even when every unproved obligation is merely incomplete:
the program fails a checking rule whatever the prover could or could not do.

A rule of the language that the source form breaks
(`RefusalReason::Violation`: a value whose type carries other domains than its
destination declares, a cast that adds a routed domain outside its routes) is
found by the reader of the typed trees, which refuses the closure with it.
`fall_back_or_defect` is the one place a refusal becomes a verdict, so that
refusal is a rejection with its own list, `violations`, and the same standing
as the others; only `RefusalReason::Unsupported` says "not supported yet".

A loan that may not be formed (`RefusalReason::Conflict`: two loans of one
call that may share storage with one of them exclusive, or an exclusive
reborrow of storage held shared) has the same standing, and is listed beside
the other two as a `ConflictingUse`.
*/

mod accepted;
mod affine;
mod compilation;
mod diagnostics;
mod examination;
mod witnesses;

use terminal_check_tables::RootPurpose;
use terminal_check_tables::program::Elaboration;
use terminal_check_tables::{Checked, Refusal};

pub(crate) use accepted::AcceptedProgram;
pub use compilation::CompilationRefusal;
#[cfg(test)]
pub(crate) use compilation::judge_compilation_with_activity;
pub(crate) use compilation::{
    CompilationJudgment, CompilationJudgmentOptions, PassOneReuse,
    judge_compilation_judgment_with_options_and_reuse, rejudge_optimized_closure,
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
    Accepted(Box<AcceptedClosure>),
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
    Laws(Box<crate::laws::SignatureJudgment>),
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
    match examination::examine(elaborated, &[], &[], None, activity, &mut further) {
        Ok(examined) => examination::conclude(
            examined,
            applied,
            examination::JudgmentSubject::SelectedClosure(RootPurpose::Execution, &[]),
            &mut further,
        ),
        Err(decided) => decided,
    }
}
