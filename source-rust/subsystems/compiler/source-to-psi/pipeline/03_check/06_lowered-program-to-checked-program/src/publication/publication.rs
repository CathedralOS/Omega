// Stage 06's public publication gate (`judge_publication`). We take a lowered
// `CompilationForPublication`, run Pass 1 judgment over the root closure, generic
// forms, conformance witnesses, callable arrivals, and mathematical laws, and
// issue a `CheckedPublication` plus lazy `AcceptedAdvisories` only when every
// part is accepted. Selected optimizations run in the accepted elaboration,
// after recording source advisories and the checked input identity. The second
// judgment uses only those machine results whose inputs still match.
//
// Scope boundary: this module owns verdict aggregation, diagnostic deduplication,
// witness-only retry classification (`PublicationRejection::failing_witnesses`),
// and Pass 1 -> optimize -> Pass 2 orchestration. Proof search and per-machine
// discharge live in `verdict`; IR rewrites live in `optimization`.
//
// Why materialize Pass 1 advisories before optimizing instead of warning on
// Pass 2's optimized IR? Optimization can fold branches or expose new constants,
// so warning on the rewritten IR would misreport unreachable arms that were not
// unreachable as written. Likewise, because Pass 1 already accepted the original
// program, any non-incomplete error during Pass 2 re-checking is upgraded to
// `CheckingRefusalKind::CheckerDefect` rather than blamed on the user.

mod accepted_closure;
mod advisories;
mod mathematics;
mod optimization;
pub(crate) mod prelude_reuse;
pub use accepted_closure::AcceptedClosure;
pub use advisories::{AcceptedAdvisories, AdvisoryRequest};
pub use checked_program::CheckedPublication;
pub use prelude_reuse::{VerifiedBuildPreludes, VerifiedPreludeRequest};

use super::verdict::{
    CompilationJudgment, CompilationJudgmentOptions, CompilationJudgmentRequest,
    CompilationRefusal, RouteVerdict, judge_compilation_judgment, rejudge_optimized_closure,
};
use checked_program::issuer::CHECKER;
use checked_program::{CheckedProgram, CheckedProgramJudgment};
use diagnostics::{CheckingRefusalKind, Diagnostic};
use std::sync::Arc;
use terminal_check_tables::UnprovedCause;
use terminal_check_tables::compilation::CompilationForPublication;

/// Diagnostics returned when Stage 06 rejects a lowered compilation, together
/// with the failing 0-based conformance witness indices when every other part
/// of the compilation (root closure, generic forms, callable arrivals, laws,
/// and secondary refusals) passed.
#[derive(Debug)]
pub struct PublicationRejection {
    pub diagnostics: Vec<Diagnostic>, // Deduplicated checking-stage diagnostics in traversal order.
    pub failing_witnesses: Option<Vec<usize>>, // `Some` only when every non-witness part passed so the driver may retry those witnesses.
}

impl PublicationRejection {
    fn non_witness(diagnostics: Vec<Diagnostic>) -> Self {
        Self {
            diagnostics,
            failing_witnesses: None,
        }
    }

    pub fn into_diagnostics(self) -> Vec<Diagnostic> {
        self.diagnostics
    }
}

impl From<PublicationRejection> for Vec<Diagnostic> {
    fn from(rejection: PublicationRejection) -> Self {
        rejection.diagnostics
    }
}

/// Options governing a single Stage 06 [`judge_publication`] call.
#[derive(Default)]
pub struct PublicationJudgmentRequest<'a> {
    pub selections: ::optimization::PsiOptimizationSelections,
    pub policy: crate::ProofWorkPolicy,
    /// When to collect optional warnings for the caller. Refusals always report.
    pub advisories: AdvisoryRequest,
    /// Record accepted Stage 06 semantic facts at the publication boundary
    /// before proof trees are released (default `false`: zero overhead).
    pub fact_accounting: bool,
    /// Borrow frozen results from matching Build preludes when available.
    pub proof_session: Option<&'a crate::ProofSession>,
    pub verified_prelude: Option<VerifiedPreludeRequest<'a>>,
    /// Warm Stage 05 `ReusableModuleAnalyses` and dirty slots for Pass 1 reuse.
    pub retained_analyses: Option<(terminal_semantics::ReusableModuleAnalyses, Box<[usize]>)>,
}

/// Judge the whole lowered compilation under `request`.
/// An accepted compilation returns the source of `input` beside the checked root
/// program, and the advisories of every accepted part for whoever reports the
/// compilation.
///
/// The lower-level checking helpers are private in production. The `test-support`
/// feature exposes them for constructing and checking test fixtures.
///
#[cfg_attr(not(feature = "test-support"), doc = "```compile_fail,E0603")]
#[cfg_attr(feature = "test-support", doc = "```")]
/// use lowered_program_to_checked_program::discharge;
/// ```
///
#[cfg_attr(not(feature = "test-support"), doc = "```compile_fail,E0432")]
#[cfg_attr(feature = "test-support", doc = "```")]
/// use lowered_program_to_checked_program::judge_compilation_with_policy;
/// ```
pub fn judge_publication<Input: CompilationForPublication>(
    input: Input,
    request: PublicationJudgmentRequest<'_>,
) -> Result<(CheckedPublication<Input>, AcceptedAdvisories), PublicationRejection> {
    let (publication, advisories, _analyses) = judge_publication_with_analyses(input, request)?;
    Ok((publication, advisories))
}

/// Like [`judge_publication`], also returning the checked root module's warm
/// `ReusableModuleAnalyses` so downstream provider-reach admission can reuse it
/// without rebuilding module analyses from scratch.
pub fn judge_publication_with_analyses<Input: CompilationForPublication>(
    input: Input,
    request: PublicationJudgmentRequest<'_>,
) -> Result<
    (
        CheckedPublication<Input>,
        AcceptedAdvisories,
        Option<terminal_semantics::ReusableModuleAnalyses>,
    ),
    PublicationRejection,
> {
    let PublicationJudgmentRequest {
        selections,
        policy,
        advisories,
        fact_accounting,
        proof_session,
        verified_prelude,
        retained_analyses,
    } = request;
    let options = CompilationJudgmentOptions::production(
        advisories,
        if fact_accounting {
            crate::FactAccountingMode::AccountPublicationBoundary
        } else {
            crate::FactAccountingMode::Disabled
        },
    );
    let (program, source) = input.into_program_and_source();
    let optimize = !selections.is_empty();
    let outcome = judge_compilation_judgment(
        program,
        CompilationJudgmentRequest {
            policy,
            options,
            retain_reuse: optimize,
            proof_session,
            verified_prelude,
            retained_analyses,
        },
    );
    let mut reusable_analyses = outcome.reusable_analyses;
    let AcceptedCompilation {
        mut closure,
        mut additional,
    } = accept_compilation_judgment(outcome.judgment)?;
    let mut original_advisories = None;
    if optimize {
        // Pass 2 recomputes `reusable_analyses` on the optimized closure; drop
        // Pass 1's copy before `PendingOptimization`, `apply_closure`, and Pass 2.
        drop(reusable_analyses.take());
        let reuse = outcome.reuse.ok_or_else(|| {
            PublicationRejection::non_witness(vec![route_defect(
                "accepted compilation lost Pass 1 reuse metadata",
            )])
        })?;
        // Both consumers see the accepted closure before restoration or optimization.
        let (optimization, warnings) = worker_budget::join(
            || {
                terminal_codec::PendingOptimization::new(
                    selections.clone(),
                    &closure.elaboration.module,
                )
            },
            || {
                (advisories != AdvisoryRequest::Discard).then(|| {
                    let warnings = closure.discharge.take_branch_warnings();
                    crate::verdict::AcceptedProgram::advisories_from_warnings(
                        &closure.elaboration,
                        &warnings,
                    )
                })
            },
        );
        original_advisories = warnings;
        // Requested source advisories are now materialized. Strip Pass-1-only diagnostic
        // tables (`~110 MiB` on large products) while retaining provenance
        // (`machine`, `declared`, `state`) for Pass 2 and Stage 07.
        if let Some(names_table) = closure.elaboration.names.get_mut_if_unique() {
            for (_, entry) in names_table.iter_mut() {
                entry.strip_to_provenance();
            }
        }
        #[cfg(feature = "publication-profile")]
        crate::reports::profile::boundary("advisories_ready");

        let optimization = optimization
            .map_err(optimization_publication_failure)
            .map_err(PublicationRejection::non_witness)?;
        #[cfg(feature = "publication-profile")]
        crate::reports::profile::boundary("original_released");
        // Release deferred diagnostic data and restore the exact pre-discharge
        // lowering inputs in-place without cloning `MachineTables`. Inferred
        // knowledge may never become its own premise.
        reuse.restore_lowered_inputs(&mut closure.elaboration.tables.machines);
        // Reclaim Pass-1 tables, stripped diagnostic names, and worker-side
        // Format 330 fingerprint buffers from `PendingOptimization::new` before
        // `apply_closure` allocates optimization workspaces.
        let purge_large_module = closure.elaboration.module.machines.len() > 16_384;
        if purge_large_module {
            worker_budget::purge_phase_memory();
        }
        let monitor = crate::reports::slow_check::ClosureMonitor::start(&closure.elaboration);
        #[cfg(feature = "publication-profile")]
        let sample = crate::reports::profile::OPTIMIZE.start(1);
        let changes =
            optimization::apply_closure(&mut closure.elaboration, &selections, monitor.handle())
                .map_err(PublicationRejection::non_witness)?;
        closure.elaboration.module.pack_mutated_machine_waves(256);
        if closure.elaboration.module.machines.len() >= 256
            && !closure.elaboration.tables.is_packed_for_checking()
        {
            closure.elaboration.tables.pack_for_checking();
        }
        if purge_large_module {
            worker_budget::purge_phase_memory();
        }
        #[cfg(feature = "publication-profile")]
        drop(sample);
        #[cfg(feature = "publication-profile")]
        crate::reports::profile::boundary("optimized");

        drop(monitor);
        let (rejudged, pass_two_analyses) = rejudge_optimized_closure(
            closure,
            &mut additional,
            reuse,
            changes,
            policy,
            options.fact_accounting,
            proof_session,
        );
        closure = accept_compilation_judgment(rejudged)
            .map_err(|rejection| {
                PublicationRejection::non_witness(optimization_recheck_errors(
                    rejection.diagnostics,
                ))
            })?
            .closure;
        reusable_analyses = pass_two_analyses;
        // Withhold before any consumer observes the semantic identity.
        let (withheld, _) = checked_program::withhold_unpublishable_guarantees(
            &mut closure.elaboration.module,
            closure.semantic_facts.is_some(),
        );
        if !withheld.is_empty()
            && let Some(existing) = &mut closure.semantic_facts
        {
            existing.withheld_guarantees.extend(withheld);
            existing.sort_by_machine();
        }
        closure.optimization = Some(optimization);
    }
    let AcceptedClosure {
        elaboration,
        mut discharge,
        seals,
        optimization: executed,
        semantic_facts,
    } = closure;
    let issue_program = || {
        CheckedProgram::from_judgment(
            CHECKER,
            CheckedProgramJudgment {
                elaboration,
                seals: terminal_codec::EvidenceSealList::new(seals),
                optimization: executed,
                semantic_facts: semantic_facts.map(Arc::new),
            },
        )
    };
    let (program, discharge) = if optimize {
        worker_budget::join(issue_program, || {
            drop(discharge);
            crate::Discharge::default()
        })
    } else {
        discharge.release_accepted_proofs();
        (issue_program(), discharge)
    };
    let program = Arc::new(
        program
            .map_err(optimization_publication_failure)
            .map_err(PublicationRejection::non_witness)?,
    );
    let additional: Vec<_> = additional
        .into_iter()
        .map(|mut part| {
            part.discharge.release_accepted_proofs();
            (Arc::new(part.elaboration), part.discharge)
        })
        .collect();
    let forms: Arc<[_]> = additional
        .iter()
        .map(|(form, _)| Arc::clone(form))
        .collect();
    let warnings = match advisories {
        AdvisoryRequest::Discard => AcceptedAdvisories::discarded(),
        AdvisoryRequest::Deferred | AdvisoryRequest::Eager => AcceptedAdvisories::new(
            Arc::clone(&program),
            discharge,
            original_advisories,
            additional,
        ),
    };
    let publication = CheckedPublication::from_judgment(CHECKER, source, program, forms);
    Ok((publication, warnings, reusable_analyses))
}

/// The root, generic forms and witnesses of a completely accepted compilation.
#[derive(Debug)]
struct AcceptedCompilation {
    closure: AcceptedClosure, // Root executable closure (verdict position 0).
    additional: Vec<AcceptedClosure>, // Accepted generic forms and conformance witnesses in judgment order.
}

#[cfg(test)]
fn accept_compilation(
    verdicts: Vec<Result<RouteVerdict, CompilationRefusal>>,
) -> Result<AcceptedCompilation, Vec<Diagnostic>> {
    accept_compilation_judgment(CompilationJudgment {
        verdicts,
        witness_start: 0,
        witness_count: 0,
    })
    .map_err(|rejection| rejection.diagnostics)
}

fn accept_compilation_judgment(
    judgment: CompilationJudgment,
) -> Result<AcceptedCompilation, PublicationRejection> {
    let CompilationJudgment {
        verdicts,
        witness_start,
        witness_count,
    } = judgment;
    let witness_end = witness_start.saturating_add(witness_count);
    let mut first = None;
    let mut additional = Vec::new();
    let mut signature = None;
    let mut diagnostics = Vec::new();
    let mut non_witness_failed = false;
    let mut failing_witnesses = Vec::new();
    for (position, verdict) in verdicts.into_iter().enumerate() {
        let before_verdict = diagnostics.len();
        match verdict {
            Ok(RouteVerdict::Accepted(accepted)) => {
                let accepted =
                    Arc::try_unwrap(accepted).expect("AcceptedClosure uniquely owned by verdict");
                if position == 0 {
                    first = Some(accepted);
                } else {
                    additional.push(accepted);
                }
            }
            Ok(RouteVerdict::Rejected {
                formations,
                violations,
                unproved,
                unestablished,
                conflicts,
                exceeded,
            }) => {
                let before = diagnostics.len();
                diagnostics.extend(formations.iter().map(|entry| entry.reject_diagnostic()));
                for entry in &unestablished {
                    diagnostics.push(entry.reject_diagnostic());
                    diagnostics.extend(entry.opening_note());
                }
                diagnostics.extend(violations.iter().map(|entry| entry.reject_diagnostic()));
                for entry in unproved.iter().filter(|entry| !entry.cause.is_incomplete()) {
                    diagnostics.push(entry.reject_diagnostic());
                    diagnostics.extend(entry.opening_diagnostic());
                }
                diagnostics.extend(conflicts.iter().map(|entry| entry.reject_diagnostic()));
                diagnostics.extend(exceeded.iter().map(|entry| entry.reject_diagnostic()));
                if before == diagnostics.len() {
                    diagnostics.push(route_defect("a rejection names no failure"));
                }
                diagnostics.extend(
                    unproved
                        .iter()
                        .filter(|entry| entry.cause.is_incomplete())
                        .map(incomplete_diagnostic),
                );
            }
            Ok(RouteVerdict::Incomplete(unproved)) => {
                if unproved.is_empty() {
                    diagnostics.push(route_defect("an incomplete verdict names no goal"));
                }
                diagnostics.extend(unproved.iter().map(incomplete_diagnostic));
            }
            // The signature publishes nothing executable. Its tables are
            // written into the root module once every part is accepted.
            Ok(RouteVerdict::Laws(judged)) => {
                let judged =
                    Arc::try_unwrap(judged).expect("SignatureJudgment uniquely owned by verdict");
                if signature.replace(judged).is_some() {
                    diagnostics.push(route_defect("a compilation judged two signatures"));
                }
            }
            Ok(RouteVerdict::UnprovedLaws(unproved)) => {
                if unproved.is_empty() {
                    diagnostics.push(route_defect("an unproved signature names no law"));
                }
                diagnostics.extend(unproved.iter().map(|law| {
                    goal_form_provision(
                        law.reject_diagnostic(),
                        law.cause,
                        law.statement_row.map(u64::from),
                    )
                }));
            }
            Ok(RouteVerdict::FallBack(refused)) => {
                let mut diagnostic = Diagnostic::error(format!(
                    "not supported yet: {}; the checker does not support this construct yet, so the program is refused, with no claim that it is wrong",
                    refused.detail
                ))
                .with_refusal_kind(CheckingRefusalKind::UnsupportedConstruct);
                diagnostic.source_span = refused.source_span;
                diagnostics.push(diagnostic);
            }
            Err(CompilationRefusal::Elaboration(
                refused @ terminal_check_tables::Refusal {
                    reason: terminal_check_tables::RefusalReason::Unproved(cause),
                    ..
                },
            )) => {
                let message = format!("{} ({})", refused.detail, cause.describe());
                let (kind, message) = if cause.is_incomplete() {
                    (
                        CheckingRefusalKind::IncompleteProof,
                        format!("not supported yet: {message}"),
                    )
                } else {
                    (CheckingRefusalKind::UnprovedElaborationObligation, message)
                };
                let mut diagnostic = Diagnostic::error(message).with_refusal_kind(kind);
                diagnostic.source_span = refused.source_span;
                diagnostics.push(goal_form_provision(
                    diagnostic,
                    cause,
                    refused.unproved_obligation().map(|row| row.get()),
                ));
            }
            Err(CompilationRefusal::Elaboration(
                refused @ terminal_check_tables::Refusal {
                    reason: terminal_check_tables::RefusalReason::Conflict,
                    ..
                },
            )) => {
                let mut diagnostic = Diagnostic::error(refused.detail)
                    .with_refusal_kind(CheckingRefusalKind::RuleViolation);
                diagnostic.source_span = refused.source_span;
                diagnostics.push(diagnostic);
            }
            Err(CompilationRefusal::Elaboration(refused)) if refused.source_span.is_some() => {
                let mut diagnostic = route_defect(&refused.detail);
                diagnostic.source_span = refused.source_span;
                diagnostics.push(diagnostic);
            }
            Err(defect) => diagnostics.push(route_defect(&format!("{defect:?}"))),
        }
        if diagnostics.len() > before_verdict {
            if position >= witness_start && position < witness_end {
                failing_witnesses.push(position - witness_start);
            } else {
                non_witness_failed = true;
            }
        }
    }
    if !diagnostics.is_empty() {
        // A template and its applications can report the same error at the
        // same authored site. Keep the first occurrence in traversal order.
        deduplicate_reported_diagnostics(&mut diagnostics);
        return Err(PublicationRejection {
            diagnostics: diagnostics::DiagnosticStage::Checking.attribute(diagnostics),
            failing_witnesses: (!non_witness_failed && !failing_witnesses.is_empty())
                .then_some(failing_witnesses),
        });
    }
    let mut closure = first.ok_or_else(|| {
        PublicationRejection::non_witness(vec![route_defect("no accepted compilation root")])
    })?;
    if let Some(signature) = &signature {
        mathematics::publish(&mut closure.elaboration.module, signature)
            .map_err(|detail| PublicationRejection::non_witness(vec![route_defect(detail)]))?;
    }
    // Classification requests no warnings. The source owner finishes its
    // correspondence checks before consuming these transient parts.
    Ok(AcceptedCompilation {
        closure,
        additional,
    })
}

#[cold]
#[inline(never)]
fn incomplete_diagnostic(entry: &crate::UnprovedObligation) -> Diagnostic {
    let mut diagnostic = entry
        .reject_diagnostic()
        .with_refusal_kind(CheckingRefusalKind::IncompleteProof);
    let note = match entry.cause {
        UnprovedCause::BudgetExhausted | UnprovedCause::GoalStepsExhausted { .. } => {
            "proof search ran out of steps, so the checker could not judge it either way"
        }
        UnprovedCause::IndexExpansionTermsExhausted { .. } => {
            "the attempted expansion exceeds the summand allowance"
        }
        UnprovedCause::NoDerivation
        | UnprovedCause::OrderCounterexample
        | UnprovedCause::NoRuleForGoalForm
        | UnprovedCause::KernelRefused
        | UnprovedCause::ReturnDoesNotEstablish => "the checker could not judge it either way",
    };
    diagnostic.message = format!("not supported yet: {}; {note}", diagnostic.message);
    let row = match entry.source {
        crate::ObligationSource::Lowered(row) => Some(row.get()),
        crate::ObligationSource::SynchronizationProgress(_) => None,
    };
    goal_form_provision(diagnostic, entry.cause, row)
}

/// A proof provision names the row that owns the goal in the lowered program or mathematical signature.
fn goal_form_provision(
    diagnostic: Diagnostic,
    cause: UnprovedCause,
    obligation: Option<u64>,
) -> Diagnostic {
    use diagnostics::CoverageForm;
    let Some(obligation) = obligation else {
        return diagnostic;
    };
    let (form, provision) = match cause {
        UnprovedCause::NoRuleForGoalForm => (
            CoverageForm::ProofGoalForm,
            CoverageForm::ProofGoalForm.exceeded(obligation),
        ),
        UnprovedCause::GoalStepsExhausted { limit } => (
            CoverageForm::ProofGoalSteps,
            CoverageForm::ProofGoalSteps.exceeded_at(obligation, u64::from(limit)),
        ),
        UnprovedCause::IndexExpansionTermsExhausted { limit, requested } => (
            CoverageForm::ProofIndexExpansionTerms,
            CoverageForm::ProofIndexExpansionTerms.requested_at(obligation, limit, requested),
        ),
        UnprovedCause::NoDerivation
        | UnprovedCause::OrderCounterexample
        | UnprovedCause::BudgetExhausted
        | UnprovedCause::KernelRefused
        | UnprovedCause::ReturnDoesNotEstablish => return diagnostic,
    };
    Diagnostic {
        message: format!(
            "{} [Incomplete code {} ({}): obligation {}]",
            diagnostic.message,
            form.code(),
            form.resource(),
            obligation
        ),
        exceeded_provision: Some(provision),
        ..diagnostic
    }
}

fn optimization_publication_failure(error: impl std::fmt::Display) -> Vec<Diagnostic> {
    vec![
        Diagnostic::error(format!(
            "compiler defect: could not publish accepted Psi optimization: {error}"
        ))
        .with_refusal_kind(CheckingRefusalKind::OptimizationPublicationFailed),
    ]
}

/// The original program already passed. A failed check of the rewrite belongs
/// to the compiler. An unfinished proof still reports its own search limit.
fn optimization_recheck_errors(mut findings: Vec<Diagnostic>) -> Vec<Diagnostic> {
    for finding in &mut findings {
        if !finding.is_error()
            || finding.exceeded_provision.is_some()
            || matches!(
                finding.refusal_kind,
                Some(diagnostics::RefusalKind::Checking(
                    CheckingRefusalKind::IncompleteLawProof | CheckingRefusalKind::IncompleteProof
                ))
            )
        {
            continue;
        }
        finding.refusal_kind = Some(CheckingRefusalKind::CheckerDefect.into());
        finding.message = format!(
            "compiler defect: optimized Psi failed the lowered-form check: {}",
            finding.message
        );
    }
    findings
}

#[cold]
#[inline(never)]
fn route_defect(detail: &str) -> Diagnostic {
    Diagnostic::error(format!(
        "internal compiler error: checker could not verify this program ({detail})"
    ))
    .with_refusal_kind(CheckingRefusalKind::CheckerDefect)
}

#[cfg(test)]
pub(crate) fn apply_closure_for_test(
    closure: &mut terminal_check_tables::program::Elaboration,
    selections: &::optimization::PsiOptimizationSelections,
    monitor: &crate::reports::slow_check::SlowCheckMonitor,
) -> Result<crate::verdict::OptimizationChanges, Vec<diagnostics::Diagnostic>> {
    optimization::apply_closure(closure, selections, monitor)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Arc;
    use terminal_check_tables::{PreparedCompilation, RootPurpose, TerminalCompilation};

    #[test]
    fn an_unsupported_contract_goal_identifies_its_proof_limit() {
        use semantic_vocabulary::{ObligationId, Proposition, PropositionContext, PropositionId};
        use terminal_check_tables::{RefusalReason, RefusalSite, UnprovedCause};

        let identity = PropositionId::new(1).unwrap();
        let refusal = crate::derive_contract_obligation(
            RefusalSite::Program,
            &PropositionContext::default(),
            ObligationId::new(7).unwrap(),
            &Proposition::Atom(identity),
            &[],
            &mut Default::default(),
        )
        .expect_err("an opaque proposition without premises has no proof");
        assert_eq!(
            refusal.reason,
            RefusalReason::Unproved(UnprovedCause::NoRuleForGoalForm)
        );
        let diagnostics =
            accept_compilation(vec![Err(CompilationRefusal::Elaboration(refusal))]).unwrap_err();
        let [diagnostic] = diagnostics.as_slice() else {
            panic!("expected one proof limit")
        };
        assert_eq!(
            diagnostic.refusal_kind,
            Some(diagnostics::RefusalKind::Checking(
                CheckingRefusalKind::IncompleteProof
            ))
        );
        assert!(diagnostic.message.starts_with("not supported yet:"));
        assert!(
            diagnostic
                .message
                .contains(UnprovedCause::NoRuleForGoalForm.describe())
        );
        // Code 36 names the obligation the prover has no rule for.
        assert_eq!(
            diagnostic.exceeded_provision,
            Some(diagnostics::CoverageForm::ProofGoalForm.exceeded(7))
        );
        assert!(
            diagnostic
                .message
                .contains("[Incomplete code 36 (coverage_proof_goal_forms): obligation 7]"),
            "{}",
            diagnostic.message
        );
        assert_eq!(
            optimization_recheck_errors(diagnostics.clone()),
            diagnostics
        );
    }

    #[test]
    fn incomplete_lowered_goals_keep_their_provision_and_authored_span() {
        use diagnostics::{CoverageForm, RefusalKind};
        use semantic_vocabulary::{MachineId, ObligationId};
        use source_text::{SourceId, SourceSpan, Span};
        use terminal_check_tables::{obligations::ObligationKind, program::SourceOrigin};

        let row = ObligationId::new(7).unwrap();
        let span = SourceSpan::new(SourceId(2), Span::new(10, 15));
        for (cause, provision) in [
            (
                UnprovedCause::NoRuleForGoalForm,
                CoverageForm::ProofGoalForm.exceeded(row.get()),
            ),
            (
                UnprovedCause::GoalStepsExhausted { limit: 8192 },
                CoverageForm::ProofGoalSteps.exceeded_at(row.get(), 8192),
            ),
        ] {
            let obligation = crate::UnprovedObligation {
                machine: MachineId::new(1).unwrap(),
                source: crate::ObligationSource::Lowered(row),
                site: SourceOrigin::Authored(span),
                kind: ObligationKind::RecordIndexCompatibility { index: 0 },
                cause,
                statement: std::sync::Arc::from(
                    "cannot prove same-family record indices are equal",
                ),
                detail: std::sync::Arc::from(cause.describe()),
                consumed: None,
            };
            let diagnostics =
                accept_compilation(vec![Ok(RouteVerdict::Incomplete(vec![obligation]))])
                    .unwrap_err();
            let [diagnostic] = diagnostics.as_slice() else {
                panic!("expected one unfinished proof")
            };
            assert_eq!(
                diagnostic.refusal_kind,
                Some(RefusalKind::Checking(CheckingRefusalKind::IncompleteProof))
            );
            assert_eq!(diagnostic.source_span, Some(span));
            assert_eq!(diagnostic.exceeded_provision, Some(provision));
            assert!(diagnostic.message.contains("same-family record indices"));
        }
    }

    #[test]
    fn an_index_expansion_reports_its_summands_at_the_unproved_row() {
        let diagnostic = goal_form_provision(
            Diagnostic::error("record indices could not be proved equal"),
            UnprovedCause::IndexExpansionTermsExhausted {
                limit: 1,
                requested: 4,
            },
            Some(7),
        );
        assert_eq!(
            diagnostic.exceeded_provision,
            Some(diagnostics::ExceededProvision {
                resource: "proof_index_expansion_terms",
                coordinate: 7,
                limit: 1,
                requested: 4,
            })
        );
        assert!(diagnostic.message.contains("Incomplete code 38"));
    }

    /// A goal of a form the prover has rules for, left unproved, is a
    /// refusal: it names no coverage provision, so the request rejects.
    #[test]
    fn an_unproved_goal_with_rules_names_no_coverage_provision() {
        use semantic_vocabulary::{ObligationId, Proposition, PropositionContext};
        use terminal_check_tables::{RefusalReason, RefusalSite, UnprovedCause};

        let refusal = crate::derive_contract_obligation(
            RefusalSite::Program,
            &PropositionContext::default(),
            ObligationId::new(7).unwrap(),
            &Proposition::Falsehood,
            &[],
            &mut Default::default(),
        )
        .expect_err("nothing proves falsehood without premises");
        assert_eq!(
            refusal.reason,
            RefusalReason::Unproved(UnprovedCause::NoDerivation)
        );
        assert_eq!(refusal.unproved_obligation(), ObligationId::new(7));
        let diagnostics =
            accept_compilation(vec![Err(CompilationRefusal::Elaboration(refusal))]).unwrap_err();
        let [diagnostic] = diagnostics.as_slice() else {
            panic!("expected one refusal")
        };
        assert_eq!(
            diagnostic.refusal_kind,
            Some(diagnostics::RefusalKind::Checking(
                CheckingRefusalKind::UnprovedElaborationObligation
            ))
        );
        assert_eq!(diagnostic.exceeded_provision, None);
        assert!(!diagnostic.message.contains("coverage_proof_goal_forms"));

        let optimized = optimization_recheck_errors(diagnostics.clone());
        assert_eq!(
            optimized[0].refusal_kind,
            Some(CheckingRefusalKind::CheckerDefect.into())
        );
        assert!(optimized[0].message.ends_with(&diagnostic.message));
        assert!(
            optimized[0]
                .message
                .starts_with("compiler defect: optimized Psi")
        );
        assert_eq!(optimized[0].source_span, diagnostic.source_span);
    }

    #[test]
    fn checker_defect_retains_its_authored_location() {
        use terminal_check_tables::{Refusal, RefusalReason, RefusalSite};

        let span =
            source_text::SourceSpan::new(source_text::SourceId(3), source_text::Span::new(12, 19));
        let refusal = Refusal::at(
            RefusalReason::ForeignIdentity,
            RefusalSite::Program,
            "a structural result lost its declared domain",
        )
        .with_source_span(Some(span));

        let diagnostics =
            accept_compilation(vec![Err(CompilationRefusal::Elaboration(refusal))]).unwrap_err();
        let [diagnostic] = diagnostics.as_slice() else {
            panic!("expected one checker defect")
        };
        assert_eq!(
            diagnostic.refusal_kind,
            Some(diagnostics::RefusalKind::Checking(
                CheckingRefusalKind::CheckerDefect
            ))
        );
        assert_eq!(diagnostic.source_span, Some(span));
        assert!(
            diagnostic
                .message
                .contains("a structural result lost its declared domain")
        );
    }

    fn elaboration(
        publication: terminal_codec::TerminalPublication,
    ) -> terminal_check_tables::program::Elaboration {
        let package = semantic_vocabulary::PackageKeyIdentity::from_digest([0xa7; 32]).unwrap();
        let mut sources = crate::source_inputs::SourceMap::default();
        let text = "machine entry() {}";
        let source = sources
            .add_checked_instance(
                "accepted/source.omg".into(),
                text,
                "accepted".into(),
                Some(package),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        let tokens = crate::frontend_fixture::Lexer::new(text)
            .tokenize()
            .unwrap();
        let syntax = crate::frontend_fixture::parse_syntax_trees_with_id(source, &tokens).unwrap();
        let mut elaboration =
            crate::lower_request_via_side_tables(crate::resolution::ResolutionRequest {
                syntax,
                sources: Some(Arc::new(sources)),
                top_level_bindings: Vec::new(),
            })
            .unwrap();
        if publication != terminal_codec::TerminalPublication::Portable {
            let mut builder = terminal_psi::TerminalIdentityTableBuilder::for_invocation();
            for entry in elaboration.module.identities.entries() {
                builder.intern(entry);
            }
            elaboration.module.identities = builder.build();
        }
        elaboration
    }

    fn elaboration_with(
        publication: terminal_codec::TerminalPublication,
        text: &str,
    ) -> terminal_check_tables::program::Elaboration {
        crate::test_pipeline::lower_source_with_core_and_publication(text, None, publication)
    }

    fn accepted() -> RouteVerdict {
        crate::judge(Ok(elaboration(
            terminal_codec::TerminalPublication::Portable,
        )))
        .unwrap()
    }

    #[test]
    fn duplicate_machine_in_accepted_psi_is_an_optimization_publication_defect() {
        let mut accepted = accept_compilation(vec![Ok(accepted())]).unwrap().closure;
        let module = &mut accepted.elaboration.module;
        terminal_codec::ClosedTerminalModule::new(module.clone())
            .map_err(optimization_publication_failure)
            .unwrap();
        module.machines.push(module.machines[0].clone());
        let findings = terminal_codec::ClosedTerminalModule::new(module.clone())
            .map_err(optimization_publication_failure)
            .unwrap_err();
        assert_eq!(findings.len(), 1);
        assert_eq!(
            findings[0].refusal_kind,
            Some(CheckingRefusalKind::OptimizationPublicationFailed.into())
        );
        assert!(findings[0].message.starts_with("compiler defect:"));
        assert!(
            findings[0].message.contains("machines by MachineId"),
            "{}",
            findings[0].message
        );
    }

    #[test]
    fn invocation_publication_keeps_the_judged_module_and_scope() {
        let stated = elaboration(terminal_codec::TerminalPublication::Invocation);
        let closure = accept_compilation(vec![
            crate::judge(Ok(stated)).map_err(CompilationRefusal::Elaboration),
        ])
        .unwrap()
        .closure;
        let (artifact, seals, _) = closure
            .prepare_publication()
            .unwrap()
            .publish_invocation()
            .unwrap();
        assert_eq!(artifact.view().module(), &closure.elaboration().module);
        assert_eq!(seals.module, artifact.view().identity());
        assert_eq!(seals.seals, closure.seals());
        assert!(closure.prepare_publication().unwrap().publish().is_err());
        let portable = accept_compilation(vec![Ok(accepted())]).unwrap().closure;
        assert!(
            portable
                .prepare_publication()
                .unwrap()
                .publish_invocation()
                .is_err()
        );
    }

    #[test]
    fn a_suspending_call_keeps_the_normal_successor_for_owned_and_copied_arguments() {
        let source = "data Ticket MARK { code: i32; } machine entry() suspends? { suspends? pause(Ticket { code: 3 }); } machine pause(ticket: Ticket) suspends? {}";
        for marker in ["", "[copy]"] {
            let source = source.replace("MARK", marker);
            let stated = elaboration_with(terminal_codec::TerminalPublication::Invocation, &source);
            let RouteVerdict::Accepted(closure) = crate::judge(Ok(stated)).unwrap() else {
                panic!("the call and its normal successor must check together");
            };
            let (artifact, _, _) = closure
                .prepare_publication()
                .unwrap()
                .publish_invocation()
                .unwrap();
            let view = artifact.view();
            let entry = &view.module().machines[0];
            let (block, call) = entry
                .blocks
                .iter()
                .find_map(|block| {
                    let call = block.operations.last()?;
                    call.suspension_crossing.map(|_| (block, call))
                })
                .expect("the complete entry has one suspending call");
            let [argument] = call.kind.structural_arguments() else {
                panic!("the call passes the temporary Ticket");
            };
            let terminal_psi::Terminator::Jump {
                target,
                cleanup_actions,
                ..
            } = &block.terminator
            else {
                panic!("the call must reach its normal successor");
            };
            if marker == "[copy]" {
                assert!(
                    cleanup_actions.contains(
                        &terminal_psi::TerminalAffineCleanupAction::RetireHome(argument.place)
                    ),
                    "{cleanup_actions:?}"
                );
            }
            assert!(entry.blocks.iter().any(|next| next.id == *target
                && matches!(next.terminator, terminal_psi::Terminator::ReturnUnit { .. })));
        }
    }

    #[test]
    fn a_field_borrow_used_after_suspension_excludes_conflicting_reads() {
        let source = r"
machine entry() suspends? {
    mutable gauge: Gauge = Gauge { amount: 3, neighbor: 19 };
    let held: @mutable i32 = @mutable gauge.amount;
    OBSERVE
    suspends? pause();
    $held = 7;
}
data Gauge { amount: i32; neighbor: i32; }
machine pause() suspends? {}
";
        for (observe, legal) in [("", true), ("let conflict: i32 = gauge.amount;", false)] {
            let stated = elaboration_with(
                terminal_codec::TerminalPublication::Invocation,
                &source.replace("OBSERVE", observe),
            );
            let verdict = crate::judge(Ok(stated)).unwrap();
            if legal {
                assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
            } else {
                let diagnostics = accept_compilation(vec![Ok(verdict)]).unwrap_err();
                assert!(
                    diagnostics.iter().any(|diagnostic| {
                        diagnostic.refusal_kind
                            == Some(diagnostics::RefusalKind::Checking(
                                CheckingRefusalKind::ConflictingLoan,
                            ))
                    }),
                    "{diagnostics:?}"
                );
            }
        }
    }

    #[test]
    fn later_undecided_part_cannot_publish_the_accepted_primary_closure() {
        assert!(matches!(accepted(), RouteVerdict::Accepted(_)));
        let diagnostics = accept_compilation(vec![
            Ok(accepted()),
            Ok(RouteVerdict::Incomplete(Vec::new())),
        ])
        .unwrap_err();
        assert!(diagnostics.iter().any(|entry| {
            entry.refusal_kind
                == Some(diagnostics::RefusalKind::Checking(
                    CheckingRefusalKind::CheckerDefect,
                ))
        }));
        assert!(accept_compilation(Vec::new()).is_err());
    }

    #[test]
    fn retry_info_only_names_failing_witnesses_when_root_forms_and_extras_pass() {
        let witness_fail = || Ok(RouteVerdict::Incomplete(Vec::new()));
        // Witness-only failure: root (0) and form (1) passed; witness 1 (pos 3) failed.
        let rejection = accept_compilation_judgment(CompilationJudgment {
            verdicts: vec![
                Ok(accepted()),
                Ok(accepted()),
                Ok(accepted()),
                witness_fail(),
                Ok(accepted()),
            ],
            witness_start: 2,
            witness_count: 3,
        })
        .unwrap_err();
        assert_eq!(rejection.failing_witnesses, Some(vec![1]));

        // Root failure alongside witness failure must NOT request a witness retry.
        let root_rejection = accept_compilation_judgment(CompilationJudgment {
            verdicts: vec![witness_fail(), Ok(accepted()), witness_fail()],
            witness_start: 2,
            witness_count: 1,
        })
        .unwrap_err();
        assert_eq!(root_rejection.failing_witnesses, None);

        // Generic form failure alongside witness failure must NOT request a witness retry.
        let form_rejection = accept_compilation_judgment(CompilationJudgment {
            verdicts: vec![Ok(accepted()), witness_fail(), witness_fail()],
            witness_start: 2,
            witness_count: 1,
        })
        .unwrap_err();
        assert_eq!(form_rejection.failing_witnesses, None);

        // Extra refusal after witnesses alongside witness failure must NOT request a retry.
        let extra_rejection = accept_compilation_judgment(CompilationJudgment {
            verdicts: vec![Ok(accepted()), witness_fail(), witness_fail()],
            witness_start: 1,
            witness_count: 1,
        })
        .unwrap_err();
        assert_eq!(extra_rejection.failing_witnesses, None);
    }

    #[test]
    fn deduplicate_reported_diagnostics_preserves_order_across_inline_and_open_spill() {
        use source_text::{SourceId, SourceSpan, Span};

        let make_diag = |source: usize, start: usize, end: usize, message: &str| {
            Diagnostic::error(message)
                .with_source_span(SourceSpan::new(SourceId(source), Span::new(start, end)))
        };
        let mut diagnostics = Vec::new();
        // Spanless diagnostics are always kept even with repeated messages.
        diagnostics.push(Diagnostic::error("spanless"));
        diagnostics.push(Diagnostic::error("spanless"));
        // Insert 24 distinct spanned diagnostics (spilling past inline-16) plus duplicates.
        for ordinal in (1usize..=24usize).rev() {
            diagnostics.push(make_diag(
                1,
                ordinal * 10,
                ordinal * 10 + 5,
                "duplicate check",
            ));
        }
        diagnostics.push(make_diag(1, 100, 105, "duplicate check"));
        diagnostics.push(make_diag(1, 240, 245, "duplicate check"));
        diagnostics.push(make_diag(1, 100, 105, "different message"));

        deduplicate_reported_diagnostics(&mut diagnostics);
        assert_eq!(diagnostics.len(), 27);
        assert_eq!(diagnostics[0].message, "spanless");
        assert_eq!(diagnostics[1].message, "spanless");
        assert_eq!(diagnostics[2].source_span.unwrap().span.start, 240);
        assert_eq!(diagnostics[25].source_span.unwrap().span.start, 10);
        assert_eq!(diagnostics[26].message, "different message");
    }

    fn lower_source_for_publication(text: &str) -> impl CompilationForPublication {
        let package = semantic_vocabulary::PackageKeyIdentity::from_digest([0xb7; 32]).unwrap();
        let mut sources = crate::source_inputs::SourceMap::default();
        let source = sources
            .add_checked_instance(
                "accepted/f5.omg".into(),
                text,
                "accepted".into(),
                Some(package),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        let tokens = crate::frontend_fixture::Lexer::new(text)
            .tokenize()
            .unwrap();
        let syntax = crate::frontend_fixture::parse_syntax_trees_with_id(source, &tokens).unwrap();
        let elaboration =
            crate::lower_request_via_side_tables(crate::resolution::ResolutionRequest {
                syntax,
                sources: Some(Arc::new(sources)),
                top_level_bindings: Vec::new(),
            })
            .expect("fixture must lower");
        TerminalCompilation::Prepared(PreparedCompilation::new(
            RootPurpose::Execution,
            elaboration,
        ))
    }

    #[test]
    fn post_optimization_check_refuses_a_changed_definition_at_the_same_proof_slot() {
        use crate::verdict::Recheck;
        use semantic_vocabulary::IntegerValue;
        use terminal_psi::OperationKind;

        let (program, _) = lower_source_for_publication(
            "machine entry(base: u64) -> u64 { (base % 1000u64) + 1u64 }",
        )
        .into_program_and_source();
        let policy = crate::ProofWorkPolicy::default();
        let accounting = crate::FactAccountingMode::Disabled;
        let outcome = judge_compilation_judgment(
            program,
            CompilationJudgmentRequest {
                policy,
                options: CompilationJudgmentOptions::production(
                    AdvisoryRequest::Deferred,
                    accounting,
                ),
                retain_reuse: true,
                proof_session: None,
                verified_prelude: None,
                retained_analyses: None,
            },
        );
        let mut accepted = accept_compilation_judgment(outcome.judgment).expect("valid addition");
        let reuse = outcome.reuse.expect("captured proof inputs");
        let elaboration = &mut accepted.closure.elaboration;
        reuse.restore_lowered_inputs(&mut elaboration.tables.machines);
        let mut changes = vec![Recheck::None; elaboration.module.machines.len()];
        for (slot, machine) in elaboration.module.machines.iter_mut().enumerate() {
            let before = machine.clone();
            for operation in machine
                .blocks
                .iter_mut()
                .flat_map(|block| &mut block.operations)
            {
                if matches!(
                    operation.kind,
                    OperationKind::IntegerConstant {
                        value: IntegerValue::Unsigned(1)
                    }
                ) {
                    operation.kind = OperationKind::IntegerConstant {
                        value: IntegerValue::Unsigned(u128::from(u64::MAX)),
                    };
                }
            }
            changes[slot] = optimization::classify_changes(
                before,
                machine,
                elaboration.tables.machines.get(machine.id).unwrap(),
                &elaboration.module.types.scalar_qualifications,
            );
        }
        assert!(changes.contains(&Recheck::ScalarInputs));
        let (judgment, _) = rejudge_optimized_closure(
            accepted.closure,
            &mut accepted.additional,
            reuse,
            crate::verdict::OptimizationChanges::from_rechecks(changes),
            policy,
            accounting,
            None,
        );
        assert!(matches!(
            judgment.verdicts.first(),
            Some(Ok(RouteVerdict::Rejected { unproved, .. })) if !unproved.is_empty()
        ));
    }

    #[test]
    fn stage06_preserves_semantic_facts_across_sites_and_enforces_firewall_a() {
        use ::optimization::{PsiOptimization, PsiOptimizationSelections};
        use semantic_vocabulary::{FactFamily, SupportingEvidenceKind};

        let program_source = "
            data Pair [copy] requires first > 0u64 {
                first: u64;
                second: u64;
            }
            machine helper(value: u64) -> u64
            requires value > 0u64 && value < 100u64
            ensures result > 0u64 && result < 100u64
            {
                value
            }
            machine touch_second(pair: @mutable Pair) -> u64
            ensures result > 0u64
            {
                pair.second = 7u64;
                pair.first
            }
            machine entry(input: u64, pair: @mutable Pair) -> u64
            requires input > 0u64 && input < 100u64
            {
                let checked: u64 = helper(input);
                pair.first = checked;
                let preserved: u64 = touch_second(pair);
                transition input == 0u64 {
                    true -> 0u64,
                    false -> preserved,
                }
            }
        ";

        // 1. Default `judge_publication`: collects NO semantic facts (zero default overhead).
        let (default_pub, _) = judge_publication(
            lower_source_for_publication(program_source),
            PublicationJudgmentRequest::default(),
        )
        .expect("valid program must pass default judge_publication");
        assert!(
            default_pub.program().semantic_facts().is_none(),
            "default judge_publication must not allocate CheckedSemanticFacts"
        );

        // 2. Opt-in `fact_accounting`: records facts with honest evidence kinds.
        let (audited_pub, _) = judge_publication(
            lower_source_for_publication(program_source),
            PublicationJudgmentRequest {
                fact_accounting: true,
                ..Default::default()
            },
        )
        .expect("valid program must pass judge_publication with fact accounting");
        let audited_facts = audited_pub
            .program()
            .semantic_facts()
            .expect("opt-in accounting must populate CheckedSemanticFacts");
        assert!(
            !audited_facts.facts.is_empty(),
            "opt-in accounting must record accepted Stage 06 facts"
        );
        assert!(
            audited_facts.facts.iter().any(|fact| {
                matches!(
                    fact.evidence_kind,
                    SupportingEvidenceKind::KernelProofDigest(digest) if digest != [0u8; 32]
                )
            }),
            "unsealed kernel proofs must be labelled KernelProofDigest, never SealedObligation"
        );
        assert!(
            audited_facts
                .facts
                .iter()
                .filter(|fact| matches!(
                    fact.evidence_kind,
                    SupportingEvidenceKind::SealedObligation(_)
                ))
                .all(|fact| matches!(
                    fact.transport,
                    checked_program::CheckedFactTransport::Sealed
                )),
            "SealedObligation evidence must correspond strictly to sealed transport rows"
        );

        // 3. Firewall A: with non-empty PsiOptimizationSelections, Pass-1 facts are dropped and
        // Pass-2 builds fresh facts from scratch with zero PsiOptimize references.
        let opt_selections =
            PsiOptimizationSelections::new([PsiOptimization::ControlFlowCleanup]).unwrap();
        let (opt_pub, _) = judge_publication(
            lower_source_for_publication(program_source),
            PublicationJudgmentRequest {
                selections: opt_selections,
                fact_accounting: true,
                ..Default::default()
            },
        )
        .expect("optimized publication with fact accounting must succeed");
        let opt_facts = opt_pub
            .program()
            .semantic_facts()
            .expect("Pass-2 recheck must build fresh CheckedSemanticFacts");
        assert!(opt_facts.facts.iter().any(|fact| {
            fact.fact_family == FactFamily::OperationSafetyObligation
                || fact.fact_family == FactFamily::RelationalOrderEquality
        }));

        // 4. Zero-weakening negative twin: invalid program (unproved CallRequirement) MUST still reject.
        let invalid_source = "
            machine helper(value: u64) -> u64
            requires value > 0u64
            {
                value
            }
            machine entry(input: u64) -> u64 {
                helper(input)
            }
        ";
        assert!(
            judge_publication(
                lower_source_for_publication(invalid_source),
                PublicationJudgmentRequest {
                    fact_accounting: true,
                    ..Default::default()
                },
            )
            .is_err(),
            "invalid program must still be rejected by Stage 06 verdict"
        );
    }

    #[test]
    fn post_optimization_check_preserves_materialized_owned_cleanup_invocations() {
        use ::optimization::{PsiOptimization, PsiOptimizationSelections};

        let valid_source = "
            use {omega}/language/core/memory/layout.omg;
            use {omega}/language/core/types/reflect.omg;

            data Counter {
                value: u64;
            }

            data Resource<'view>
                access |layout|::DroppedBy<|reflect|::callable(drop_resource)> {
                dropped: @'view mutable Counter;
                valid: u64;
                value: u64;
            }

            machine drop_resource(resource: Resource)
                requires resource.valid == 1u64 {
                let { dropped, valid, value as _ } = move resource;
                dropped.value = valid;
            }

            machine exercise(dropped: @mutable Counter) -> u64
                ensures result <= 50u64 {
                let outcome: Resource = Resource { dropped: dropped, valid: 1u64, value: 30u64 };
                outcome.value
            }

            machine entry() -> u64 {
                mutable dropped: Counter = Counter { value: 0u64 };
                let result: u64 = exercise(@mutable dropped);
                result
            }
        ";
        let selections =
            PsiOptimizationSelections::new([PsiOptimization::ControlFlowCleanup]).unwrap();
        judge_publication(
            TerminalCompilation::Prepared(PreparedCompilation::new(
                RootPurpose::Execution,
                crate::test_pipeline::lower_entry_with_core(valid_source),
            )),
            PublicationJudgmentRequest {
                selections: selections.clone(),
                ..Default::default()
            },
        )
        .expect("owned cleanup with requires must pass Pass 1, optimization, and Pass 2 recheck");

        // Negative twin: violating the owned cleanup `requires` contract must still be refused.
        let invalid_source = valid_source.replace("valid: 1u64", "valid: 0u64");
        assert!(
            judge_publication(
                TerminalCompilation::Prepared(PreparedCompilation::new(
                    RootPurpose::Execution,
                    crate::test_pipeline::lower_entry_with_core(&invalid_source)
                )),
                PublicationJudgmentRequest {
                    selections,
                    ..Default::default()
                },
            )
            .is_err(),
            "unproved owned cleanup requires contract must remain refused"
        );
    }

    #[test]
    fn proof_check_elision_preserves_mutual_tail_scanner_entry_invariant() {
        let source = r#"
machine scan_end(text: @[u8], position: u64) -> u64
    requires position <= text.length
    ensures result >= position && result <= text.length
    terminates by text.length - position
    reaches none
{
    transition position >= text.length {
        true -> position,
        false -> scan_end(text, position + 1u64)
    }
}

machine scan_outer(text: @[u8], position: u64)
    requires position <= text.length
    terminates?
    reaches none
{
    let finished: bool8 = position >= text.length;
    let is_comment: bool8 = !finished && text[position] == 47u8 && text.length > 1u64 && position < text.length - 1u64 && text[position + 1u64] == 47u8;
    let enter_string: bool8 = !finished && !is_comment && text[position] == 34u8;
    let next_position: u64 = match finished {
        true -> text.length,
        false ->
            match is_comment {
                true -> {
                    let newline_at: u64 = scan_end(text, position + 2u64);
                    match newline_at < text.length {
                        true -> newline_at + 1u64,
                        false -> text.length
                    }
                },
                false -> position + 1u64
            }
    };
    let out_of_bounds: bool8 = finished || next_position > text.length;
    transition {
        out_of_bounds -> {},
        enter_string -> scan_string(text, next_position, next_position),
        _ -> scan_outer(text, next_position)
    }
}

machine scan_string(text: @[u8], string_start: u64, position: u64)
    requires string_start <= position && position <= text.length
    terminates?
    reaches none
{
    let finished: bool8 = position >= text.length;
    let is_escape: bool8 = !finished && text[position] == 92u8 && text.length > 1u64 && position < text.length - 1u64;
    let exit_string: bool8 = !finished && !is_escape && text[position] == 34u8;
    let next_position: u64 = match finished {
        true -> text.length,
        false ->
            match is_escape {
                true -> position + 2u64,
                false ->
                    match exit_string {
                        true -> position + 1u64,
                        false -> {
                            let at_flag_start: bool8 = text[position] == 45u8 && text.length > 2u64 && position < text.length - 2u64 && text[position + 1u64] == 45u8;
                            match at_flag_start {
                                false -> position + 1u64,
                                true -> scan_end(text, position + 3u64)
                            }
                        }
                    }
            }
    };
    let stop_scan: bool8 = finished || next_position > text.length;
    transition {
        stop_scan -> {},
        exit_string -> scan_outer(text, next_position),
        _ -> scan_string(text, string_start, next_position)
    }
}

machine entry() terminates? reaches none {
    scan_outer("hello", 0u64);
}
"#;
        use ::optimization::{PsiOptimization, PsiOptimizationSelections};
        let elaboration = crate::test_pipeline::lower_entry_with_core(source);
        for selections in [
            PsiOptimizationSelections::new([
                PsiOptimization::ControlFlowCleanup,
                PsiOptimization::ProofCheckElision,
            ])
            .unwrap(),
            PsiOptimizationSelections::new(PsiOptimization::ALL).unwrap(),
        ] {
            judge_publication(
                TerminalCompilation::Prepared(PreparedCompilation::new(
                    RootPurpose::Execution,
                    elaboration.clone(),
                )),
                PublicationJudgmentRequest {
                    selections,
                    ..Default::default()
                },
            )
            .expect("ProofCheckElision must preserve the mutual tail scanner entry invariant");
        }
    }
}

// Deduplicates spanned diagnostics while preserving first-seen order via lazy open-addressed lookup.
#[derive(Default)]
struct ReportedDiagnosticsSet<'a> {
    entries: arena::InlineProbeTable<((usize, usize, usize), &'a str)>,
}

impl<'a> ReportedDiagnosticsSet<'a> {
    fn key_hash(span_key: (usize, usize, usize), message: &str) -> u64 {
        use std::hash::BuildHasher;
        arena::BuildIndexHasher.hash_one((span_key, message))
    }

    fn insert(&mut self, span_key: (usize, usize, usize), message: &'a str) -> bool {
        let hash = Self::key_hash(span_key, message);
        self.entries.insert_unique(
            hash,
            |&(existing_span, existing_message)| {
                existing_span == span_key && existing_message == message
            },
            (span_key, message),
        )
    }
}

fn deduplicate_reported_diagnostics(diagnostics: &mut Vec<Diagnostic>) {
    if diagnostics.len() <= 1 {
        return;
    }
    let mut reported = ReportedDiagnosticsSet::default();
    let mut keep = vec![true; diagnostics.len()];
    let mut has_duplicate = false;
    for (diagnostic_index, diagnostic) in diagnostics.iter().enumerate() {
        let Some(span) = diagnostic.source_span else {
            continue;
        };
        let span_key = (span.source_id.0, span.span.start, span.span.end);
        if !reported.insert(span_key, diagnostic.message.as_str()) {
            keep[diagnostic_index] = false;
            has_duplicate = true;
        }
    }
    if has_duplicate {
        let mut keep_iter = keep.into_iter();
        diagnostics.retain(|_| keep_iter.next() == Some(true));
    }
}
