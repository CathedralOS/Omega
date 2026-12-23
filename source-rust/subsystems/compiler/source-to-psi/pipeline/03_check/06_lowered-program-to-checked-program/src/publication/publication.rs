// Stage 06's public publication gate (`judge_publication*`). We take a lowered
// `CompilationForPublication`, run Pass 1 judgment over the root closure, generic
// forms, conformance witnesses, callable arrivals, and mathematical laws, and
// issue a `CheckedPublication` plus lazy `AcceptedAdvisories` only when every
// part is accepted. When `PsiOptimizationSelections` is non-empty, we clone the
// unsealed root closure before Pass 1, materialize Pass 1's source warnings,
// drop Pass 1's checked root closure so two root `Elaboration`s are never live
// together, run `optimization::apply_closure`, and re-verify the optimized
// closure from scratch in Pass 2 while reusing Pass 1's invariant forms,
// witnesses, and mathematical signature.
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
pub use advisories::AcceptedAdvisories;
pub use checked_program::CheckedPublication;
pub use prelude_reuse::VerifiedBuildPreludes;

use super::verdict::{
    CompilationJudgment, CompilationJudgmentOptions, CompilationRefusal, PassOneReuse,
    RouteVerdict, judge_compilation_judgment_with_options_and_reuse, rejudge_optimized_closure,
};
use checked_program::CheckedProgram;
use checked_program::issuer::CHECKER;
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
}

/// Judge the whole lowered compilation under `policy`.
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
    selections: ::optimization::PsiOptimizationSelections,
    policy: crate::ProofWorkPolicy,
) -> Result<(CheckedPublication<Input>, AcceptedAdvisories), Vec<Diagnostic>> {
    judge_publication_with_retry_info(input, selections, policy)
        .map_err(|rejection| rejection.diagnostics)
}

/// Judge a lowered Build compilation, borrowing the frozen results in `preludes`
/// when everything outside its entry matches one, and freezing its own otherwise.
pub fn judge_publication_with_verified_prelude<Input: CompilationForPublication>(
    input: Input,
    selections: ::optimization::PsiOptimizationSelections,
    policy: crate::ProofWorkPolicy,
    preludes: &VerifiedBuildPreludes,
    prelude_source_mask: &[bool],
) -> Result<(CheckedPublication<Input>, AcceptedAdvisories), Vec<Diagnostic>> {
    judge_publication_inner(
        input,
        selections,
        policy,
        CompilationJudgmentOptions::PRODUCTION_LAZY_ADVISORIES,
        Some(prelude_reuse::VerifiedPreludeContext {
            preludes,
            prelude_source_mask,
        }),
    )
    .map_err(|rejection| rejection.diagnostics)
}

/// Judge a lowered compilation in check-only mode: skips operation seal
/// synthesis, materializes branch warnings inline per machine so checking
/// tables release immediately, and returns `(checked_instruction_count, advisories)`.
pub fn judge_publication_check_only(
    program: terminal_check_tables::TerminalCompilation,
    policy: crate::ProofWorkPolicy,
) -> Result<(u64, AcceptedAdvisories), Vec<Diagnostic>> {
    let (judgment, _) = judge_compilation_judgment_with_options_and_reuse(
        program,
        policy,
        CompilationJudgmentOptions::CHECK_ONLY,
        false,
        None,
    );
    let accepted =
        accept_compilation_judgment(judgment, None).map_err(|rejection| rejection.diagnostics)?;
    let AcceptedCompilation {
        closure,
        additional,
    } = accepted;
    let AcceptedClosure {
        elaboration,
        mut discharge,
        seals,
        optimization: executed,
        semantic_facts: _,
    } = *closure;
    let checked_instructions = elaboration
        .module
        .machines
        .iter()
        .map(|machine| {
            machine
                .blocks
                .iter()
                .map(|block| block.operations.len() as u64)
                .sum::<u64>()
        })
        .sum::<u64>();
    discharge.release_accepted_proofs();
    let program = Arc::new(CheckedProgram::from_judgment(
        CHECKER,
        elaboration,
        seals,
        executed,
    ));
    let additional: Vec<_> = additional
        .into_iter()
        .map(|mut part| {
            part.discharge.release_accepted_proofs();
            (Arc::new(part.elaboration), part.discharge)
        })
        .collect();
    Ok((
        checked_instructions,
        AcceptedAdvisories::new(program, discharge, None, additional),
    ))
}

/// Judge the whole lowered compilation under `policy` and report whether a
/// rejection was confined strictly to conformance witnesses (so the driver may
/// retry only those witnesses with concrete mutable callees).
pub fn judge_publication_with_retry_info<Input: CompilationForPublication>(
    input: Input,
    selections: ::optimization::PsiOptimizationSelections,
    policy: crate::ProofWorkPolicy,
) -> Result<(CheckedPublication<Input>, AcceptedAdvisories), PublicationRejection> {
    judge_publication_inner(
        input,
        selections,
        policy,
        CompilationJudgmentOptions::PRODUCTION_LAZY_ADVISORIES,
        None,
    )
}

/// Same as [`judge_publication_with_retry_info`], but materializes branch
/// warnings inline per machine during discharge so per-machine checking tables
/// and branch-warning inputs are released immediately instead of staying live
/// across all machines until `AcceptedAdvisories::get`.
pub fn judge_publication_with_retry_info_eager_advisories<Input: CompilationForPublication>(
    input: Input,
    selections: ::optimization::PsiOptimizationSelections,
    policy: crate::ProofWorkPolicy,
) -> Result<(CheckedPublication<Input>, AcceptedAdvisories), PublicationRejection> {
    judge_publication_inner(
        input,
        selections,
        policy,
        CompilationJudgmentOptions::PRODUCTION_EAGER_ADVISORIES,
        None,
    )
}

/// Opt-in Stage 06 judgment with full semantic fact boundary accounting enabled.
/// Opt-in Stage 06 judgment with semantic fact boundary accounting enabled.
///
/// Records accepted Stage 06 facts before proof trees are released so Stage 07
/// can verify them against the published artifact. Default builds never run
/// this path and pay zero accounting overhead.
pub fn judge_publication_with_fact_accounting<Input: CompilationForPublication>(
    input: Input,
    selections: ::optimization::PsiOptimizationSelections,
    policy: crate::ProofWorkPolicy,
) -> Result<(CheckedPublication<Input>, AcceptedAdvisories), Vec<Diagnostic>> {
    judge_publication_inner(
        input,
        selections,
        policy,
        CompilationJudgmentOptions::PRODUCTION_FACT_ACCOUNTING,
        None,
    )
    .map_err(|rejection| rejection.diagnostics)
}

fn judge_publication_inner<Input: CompilationForPublication>(
    input: Input,
    selections: ::optimization::PsiOptimizationSelections,
    policy: crate::ProofWorkPolicy,
    options: CompilationJudgmentOptions,
    verified_prelude: Option<prelude_reuse::VerifiedPreludeContext<'_>>,
) -> Result<(CheckedPublication<Input>, AcceptedAdvisories), PublicationRejection> {
    let (program, source) = input.into_program_and_source();
    // Preserve only the unsealed root closure when there is a transformation to run.
    // Generic forms, witnesses, arrivals, and laws are invariant under closure-only
    // Psi optimization passes and are reused from Pass 1.
    let candidate_closure = if !selections.is_empty() {
        match &program {
            terminal_check_tables::compilation::TerminalCompilation::Prepared(prepared) => {
                prepared.closure.as_ref().ok().cloned()
            }
            terminal_check_tables::compilation::TerminalCompilation::FormationFailures(_)
            | terminal_check_tables::compilation::TerminalCompilation::FormationDefect(_) => None,
        }
    } else {
        None
    };
    let (judgment, mut reuse) = judge_compilation_judgment_with_options_and_reuse(
        program,
        policy,
        options,
        candidate_closure.is_some(),
        verified_prelude,
    );
    let mut accepted = accept_compilation_judgment(judgment, reuse.as_mut())?;
    let mut original_advisories = None;
    let mut pre_encoded_output = None;
    if let Some(candidate_closure) = candidate_closure {
        // Each examination owns its watcher. Account for the work between
        // them without reporting it as time spent checking either closure.
        let monitor = crate::reports::slow_check::ClosureMonitor::start(&candidate_closure);
        let mut additional = accepted.additional;
        let AcceptedClosure {
            elaboration: pass1_elaboration,
            discharge: mut pass1_discharge,
            seals: pass1_seals,
            semantic_facts: pass1_facts,
            ..
        } = *accepted.closure;
        let pass1_branch_warnings = pass1_discharge.take_branch_warnings();
        let mut reuse = reuse.ok_or_else(|| {
            PublicationRejection::non_witness(vec![route_defect(
                "accepted compilation lost Pass 1 reuse metadata",
            )])
        })?;
        let run_pass1_tail = || {
            let input_res = accepted_optimization_identity(&pass1_elaboration.module)
                .map_err(PublicationRejection::non_witness);
            let advisories = crate::verdict::AcceptedProgram::advisories_from_warnings(
                &pass1_elaboration,
                &pass1_branch_warnings,
            );
            #[cfg(feature = "publication-profile")]
            crate::reports::profile::boundary("advisories_ready");
            drop(pass1_branch_warnings);
            drop_elaboration_parallel(pass1_elaboration);
            #[cfg(feature = "publication-profile")]
            crate::reports::profile::boundary("original_released");
            (input_res, advisories)
        };
        let run_optimize_and_recheck = || -> Result<_, PublicationRejection> {
            #[cfg(feature = "publication-profile")]
            let sample = crate::reports::profile::OPTIMIZE.start(1);
            let (optimized, change_report) =
                optimization::apply_closure(candidate_closure, &selections, monitor.handle())
                    .map_err(PublicationRejection::non_witness)?;
            let machine_reuse = {
                let _p = monitor.handle().phase("build_machine_reuse");
                if let Some(snapshots) = reuse.snapshots.take() {
                    Some(crate::PassOneMachineReuse::build(
                        snapshots,
                        pass1_discharge,
                        pass1_seals,
                        pass1_facts,
                        change_report.changed_machines,
                        change_report.changed_cfg_or_non_scalar,
                        change_report.changed_structure,
                        change_report.has_runtime_index,
                    ))
                } else {
                    drop_discharge_parallel(pass1_discharge);
                    None
                }
            };
            drop(monitor);
            #[cfg(feature = "publication-profile")]
            drop(sample);
            #[cfg(feature = "publication-profile")]
            crate::reports::profile::boundary("optimized");
            let rechecked = accept_compilation_judgment(
                rejudge_optimized_closure(
                    optimized,
                    &mut additional,
                    &reuse,
                    machine_reuse.as_ref(),
                    policy,
                    options.fact_accounting,
                ),
                None,
            )
            .map_err(|rejection| {
                PublicationRejection::non_witness(optimization_recheck_errors(
                    rejection.diagnostics,
                ))
            })?;
            if let Some(reuse_box) = machine_reuse {
                reuse_box.drop_parallel();
            }
            Ok(rechecked)
        };
        // Overlap Pass 1 `input_identity` + `advisories` + `drop_elaboration`
        // with optimization and Pass 2 rechecking. `pass1_branch_warnings` was
        // detached above (Pass 2 never reads it), and `pass1_elaboration` is
        // immutable and dropped immediately once advisories finish.
        let ((input_res, advisories), rechecked_res) = if worker_budget::current_workers() > 1 {
            worker_budget::join(run_pass1_tail, run_optimize_and_recheck)
        } else {
            let tail = run_pass1_tail();
            let opt = run_optimize_and_recheck();
            (tail, opt)
        };
        let input = input_res?;
        original_advisories = Some(advisories);
        let rechecked = rechecked_res?;
        let mut closure = rechecked.closure;
        if let Some(signature) = &reuse.signature {
            mathematics::publish(&mut closure.elaboration.module, signature)
                .map_err(|detail| PublicationRejection::non_witness(vec![route_defect(detail)]))?;
        }
        // Withhold unpublishable guarantees before `pre_encode_module` so Stage 07
        // reuses the single canonical encoding instead of re-encoding the module.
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
        let encoded_output = terminal_codec::pre_encode_module(&closure.elaboration.module)
            .map_err(optimization_publication_failure)
            .map_err(PublicationRejection::non_witness)?;
        let output = encoded_output.identity();
        pre_encoded_output = Some(encoded_output);
        closure.optimization = Some(
            terminal_codec::PsiOptimizationExecutionRecord::new(selections, input, output)
                .map_err(|err| {
                    PublicationRejection::non_witness(optimization_publication_failure(err))
                })?,
        );
        accepted = AcceptedCompilation {
            closure,
            additional,
        };
    }
    let AcceptedCompilation {
        closure,
        additional,
    } = accepted;
    let AcceptedClosure {
        elaboration,
        mut discharge,
        seals,
        optimization: executed,
        semantic_facts,
    } = *closure;
    if original_advisories.is_some() {
        drop_discharge_parallel(discharge);
        discharge = crate::Discharge::default();
    } else {
        discharge.release_accepted_proofs();
    }
    let program = Arc::new(CheckedProgram::from_judgment_with_facts_and_pre_encoded(
        CHECKER,
        elaboration,
        seals,
        executed,
        semantic_facts.map(Arc::new),
        pre_encoded_output,
    ));
    let additional: Vec<_> = additional
        .into_iter()
        .map(|mut part| {
            part.discharge.release_accepted_proofs();
            (Arc::new(part.elaboration), part.discharge)
        })
        .collect();
    let forms = additional
        .iter()
        .map(|(form, _)| Arc::clone(form))
        .collect();
    let publication =
        CheckedPublication::from_judgment(CHECKER, source, Arc::clone(&program), forms);
    Ok((
        publication,
        AcceptedAdvisories::new(program, discharge, original_advisories, additional),
    ))
}

/// The root, generic forms and witnesses of a completely accepted compilation.
#[derive(Debug)]
struct AcceptedCompilation {
    closure: Box<AcceptedClosure>, // Root executable closure (verdict position 0).
    additional: Vec<Box<AcceptedClosure>>, // Accepted generic forms and conformance witnesses in judgment order.
}

#[cfg(test)]
fn accept_compilation(
    verdicts: Vec<Result<RouteVerdict, CompilationRefusal>>,
) -> Result<AcceptedCompilation, Vec<Diagnostic>> {
    accept_compilation_judgment(
        CompilationJudgment {
            verdicts,
            witness_start: 0,
            witness_count: 0,
        },
        None,
    )
    .map_err(|rejection| rejection.diagnostics)
}

fn accept_compilation_judgment(
    judgment: CompilationJudgment,
    reuse: Option<&mut PassOneReuse>,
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
    if let Some(reuse) = reuse {
        reuse.signature = signature;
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

fn drop_elaboration_parallel(mut elaboration: terminal_check_tables::program::Elaboration) {
    if worker_budget::current_workers() <= 1 || elaboration.module.machines.len() < 64 {
        drop(elaboration);
        return;
    }
    use worker_budget::prelude::*;
    let machines = std::mem::take(&mut elaboration.module.machines);
    let tables = std::mem::take(&mut elaboration.tables.machines).into_values();
    machines.into_par_iter().for_each(drop);
    tables.into_par_iter().for_each(drop);
    drop(elaboration);
}

fn drop_discharge_parallel(discharge: crate::Discharge) {
    if worker_budget::current_workers() <= 1 || discharge.machines.len() < 64 {
        drop(discharge);
        return;
    }
    use worker_budget::prelude::*;
    discharge
        .machines
        .into_values()
        .into_par_iter()
        .for_each(drop);
}

fn accepted_optimization_identity(
    module: &terminal_psi::TerminalModule,
) -> Result<terminal_codec::TerminalPsiIdentity, Vec<Diagnostic>> {
    terminal_codec::terminal_psi_identity(module).map_err(optimization_publication_failure)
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
mod tests {
    use super::*;
    use std::sync::Arc;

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
                statement: "cannot prove same-family record indices are equal".to_owned(),
                detail: cause.describe().to_owned(),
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
        accepted_optimization_identity(module).unwrap();
        module.machines.push(module.machines[0].clone());
        let findings = accepted_optimization_identity(module).unwrap_err();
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
        let published = closure.publish_invocation().unwrap();
        assert_eq!(
            published.artifact.view().module(),
            &closure.elaboration().module
        );
        assert_eq!(published.seals.module, published.artifact.view().identity());
        assert_eq!(published.seals.seals, closure.seals());
        assert!(closure.publish().is_err());
        let portable = accept_compilation(vec![Ok(accepted())]).unwrap().closure;
        assert!(portable.publish_invocation().is_err());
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
            let invocation = closure.publish_invocation().unwrap();
            let view = invocation.artifact.view();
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
                    diagnostics.iter().any(|d| {
                        d.refusal_kind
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
        let rejection = accept_compilation_judgment(
            CompilationJudgment {
                verdicts: vec![
                    Ok(accepted()),
                    Ok(accepted()),
                    Ok(accepted()),
                    witness_fail(),
                    Ok(accepted()),
                ],
                witness_start: 2,
                witness_count: 3,
            },
            None,
        )
        .unwrap_err();
        assert_eq!(rejection.failing_witnesses, Some(vec![1]));

        // Root failure alongside witness failure must NOT request a witness retry.
        let root_rejection = accept_compilation_judgment(
            CompilationJudgment {
                verdicts: vec![witness_fail(), Ok(accepted()), witness_fail()],
                witness_start: 2,
                witness_count: 1,
            },
            None,
        )
        .unwrap_err();
        assert_eq!(root_rejection.failing_witnesses, None);

        // Generic form failure alongside witness failure must NOT request a witness retry.
        let form_rejection = accept_compilation_judgment(
            CompilationJudgment {
                verdicts: vec![Ok(accepted()), witness_fail(), witness_fail()],
                witness_start: 2,
                witness_count: 1,
            },
            None,
        )
        .unwrap_err();
        assert_eq!(form_rejection.failing_witnesses, None);

        // Extra refusal after witnesses alongside witness failure must NOT request a retry.
        let extra_rejection = accept_compilation_judgment(
            CompilationJudgment {
                verdicts: vec![Ok(accepted()), witness_fail(), witness_fail()],
                witness_start: 1,
                witness_count: 1,
            },
            None,
        )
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
        crate::SideTableTestCompilation::from_elaboration(elaboration)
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
                match input == 0u64 {
                    true -> 0u64,
                    false -> preserved,
                }
            }
        ";

        // 1. Default `judge_publication`: collects NO semantic facts (zero default overhead).
        let (default_pub, _) = judge_publication(
            lower_source_for_publication(program_source),
            PsiOptimizationSelections::default(),
            Default::default(),
        )
        .expect("valid program must pass default judge_publication");
        assert!(
            default_pub.program().semantic_facts().is_none(),
            "default judge_publication must not allocate CheckedSemanticFacts"
        );

        // 2. Opt-in `judge_publication_with_fact_accounting`: records facts with honest evidence kinds.
        let (audited_pub, _) = judge_publication_with_fact_accounting(
            lower_source_for_publication(program_source),
            PsiOptimizationSelections::default(),
            Default::default(),
        )
        .expect("valid program must pass judge_publication_with_fact_accounting");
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
        let (opt_pub, _) = judge_publication_with_fact_accounting(
            lower_source_for_publication(program_source),
            opt_selections,
            Default::default(),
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
            judge_publication_with_fact_accounting(
                lower_source_for_publication(invalid_source),
                PsiOptimizationSelections::default(),
                Default::default(),
            )
            .is_err(),
            "invalid program must still be rejected by Stage 06 verdict"
        );
    }
}

const REPORTED_DIAG_INLINE_THRESHOLD: usize = 16;
const EMPTY_REPORTED_DIAG_SLOT: u32 = u32::MAX;

struct ReportedDiagnosticKey<'a> {
    hash: u64,
    span_key: (usize, usize, usize),
    message: &'a str,
}

// Deduplicates spanned diagnostics while preserving first-seen order; stays
// linear-scan up to `REPORTED_DIAG_INLINE_THRESHOLD` before allocating a
// power-of-two open-addressed index.
#[derive(Default)]
struct ReportedDiagnosticsSet<'a> {
    entries: Vec<ReportedDiagnosticKey<'a>>, // Distinct `(span_key, message)` keys in insertion order.
    slots: Option<Box<[u32]>>, // `None` below threshold; otherwise power-of-two index into `entries`.
}

impl<'a> ReportedDiagnosticsSet<'a> {
    fn key_hash(span_key: (usize, usize, usize), message: &str) -> u64 {
        use std::hash::BuildHasher;
        arena::BuildIndexHasher.hash_one((span_key, message))
    }

    fn place_slot(slots: &mut [u32], hash: u64, entry_index: usize) {
        let slot_value = u32::try_from(entry_index)
            .ok()
            .filter(|&slot| slot != EMPTY_REPORTED_DIAG_SLOT)
            .expect("ReportedDiagnosticsSet entry index fits in u32 slot");
        let mask = slots.len() - 1;
        let mut slot_position = (hash as usize) & mask;
        loop {
            if slots[slot_position] == EMPTY_REPORTED_DIAG_SLOT {
                slots[slot_position] = slot_value;
                return;
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn contains(&self, span_key: (usize, usize, usize), message: &str, hash: u64) -> bool {
        let Some(slots) = self.slots.as_deref() else {
            return self.entries.iter().any(|entry| {
                entry.hash == hash && entry.span_key == span_key && entry.message == message
            });
        };
        let mask = slots.len() - 1;
        let mut slot_position = (hash as usize) & mask;
        loop {
            let slot_value = slots[slot_position];
            if slot_value == EMPTY_REPORTED_DIAG_SLOT {
                return false;
            }
            let entry = &self.entries[slot_value as usize];
            if entry.hash == hash && entry.span_key == span_key && entry.message == message {
                return true;
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn rebuild_slots(&mut self, capacity: usize) {
        let mut slots = vec![EMPTY_REPORTED_DIAG_SLOT; capacity].into_boxed_slice();
        for (entry_index, entry) in self.entries.iter().enumerate() {
            Self::place_slot(&mut slots, entry.hash, entry_index);
        }
        self.slots = Some(slots);
    }

    fn insert(&mut self, span_key: (usize, usize, usize), message: &'a str) -> bool {
        let hash = Self::key_hash(span_key, message);
        if self.contains(span_key, message, hash) {
            return false;
        }
        let entry_index = self.entries.len();
        self.entries.push(ReportedDiagnosticKey {
            hash,
            span_key,
            message,
        });
        let entry_count = self.entries.len();
        if entry_count > REPORTED_DIAG_INLINE_THRESHOLD {
            match self.slots.as_deref_mut() {
                None => {
                    let capacity = entry_count
                        .saturating_mul(2)
                        .max(REPORTED_DIAG_INLINE_THRESHOLD * 2)
                        .next_power_of_two();
                    self.rebuild_slots(capacity);
                }
                Some(slots) if entry_count.saturating_mul(4) >= slots.len().saturating_mul(3) => {
                    let capacity = slots.len().saturating_mul(2);
                    self.rebuild_slots(capacity);
                }
                Some(slots) => {
                    Self::place_slot(slots, hash, entry_index);
                }
            }
        }
        true
    }
}

fn deduplicate_reported_diagnostics(diagnostics: &mut Vec<Diagnostic>) {
    if diagnostics.len() <= 1 {
        return;
    }
    let mut reported = ReportedDiagnosticsSet::default();
    let mut keep = vec![true; diagnostics.len()];
    let mut has_duplicate = false;
    for (pos, diagnostic) in diagnostics.iter().enumerate() {
        let Some(span) = diagnostic.source_span else {
            continue;
        };
        let span_key = (span.source_id.0, span.span.start, span.span.end);
        if !reported.insert(span_key, diagnostic.message.as_str()) {
            keep[pos] = false;
            has_duplicate = true;
        }
    }
    if has_duplicate {
        let mut keep_iter = keep.into_iter();
        diagnostics.retain(|_| keep_iter.next().unwrap_or(true));
    }
}
