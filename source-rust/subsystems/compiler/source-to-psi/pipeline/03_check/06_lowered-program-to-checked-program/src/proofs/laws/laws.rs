// Judges the compilation's mathematical signature in two passes. First, we ask
// the kernel to check every declaration once under a conversion budget scaled
// to `declarations.len() + 1`, then encode a prefix-stable carrier key for each
// data, record, and quotient declaration. Second, we prove every non-assumed
// law against only the declarations preceding its own statement, so a law can
// never appear among its own evidence. Induction laws split a formal into
// per-case equalities proved by rewriting with cited laws and the law itself at
// recursive fields, assemble the cases through the data's induction principle,
// and hand the finished term to the kernel once as the published proof
// evidence. Even when some laws fail, we still return every proved
// `LawJudgment::theorem` alongside the `UnprovedLaw` list so unrelated
// machines keep their independent guarantees.

// Scope boundary: `LawProof::Assumed` admission claims are skipped here because
// they have no proof to construct; their statements stay kernel assumptions in
// the closure of any law that cites them. Generic check forms' `identities`
// tables are checked with their own modules rather than in this pass.

mod argument_diagnostic;
mod citations;
mod family;
mod judgment;
mod pointwise;
mod proving;

pub(crate) use citations::projected_representatives;
use judgment::{Judged, carriers};
pub use judgment::{LawJudgment, SignatureJudgment, UnprovedLaw};

use citations::{Cited, licenses, projected_representative, quotient_family};
use family::{Extras, arrow_binders, judged, law_frame, prove_family, prove_integers, rename};
use judgment::{
    Failure, SEARCH_COMPUTING, SEARCH_STEPS, Uncited, constant, failure, kernel, variable,
};
use pointwise::{prove_law, statement};
use proving::{Frame, Proving, Split};

use proof_admission::{
    Budget, Context, CoreError, DEFAULT_CONVERSION_STEPS, Declaration, Level,
    MathematicalCoreDecision, MathematicalJudgmentReceipt, MathematicalProofEvidence, Signature,
    Sort, Term, TermArena, TermHandle, check_signature_with_attribution, convertible, instantiate,
    shift,
};
use terminal_check_tables::UnprovedCause;
use terminal_check_tables::mathematics::{
    Citation, Evidence, FamilyLawCase, IntegerPositions, Law, LawCase, LawProof,
    MathematicalSignature, OperandLaw, OperandLicense, SignatureEntry, SignatureEntryKind,
    SplitSubject,
};

use super::equality::{
    BudgetLimit, Definitions, Distribution, License, Licenses, SearchError, abstracted, normal,
    prove_licensed,
};

pub(crate) fn judge_with_policy(
    signature: MathematicalSignature,
    policy: crate::ProofWorkPolicy,
) -> Judged {
    let theorems = |laws: &[LawJudgment]| {
        laws.iter()
            .filter(|law| law.theorem.is_some())
            .cloned()
            .collect::<Vec<_>>()
    };
    match judge_laws(signature, policy) {
        Ok(judged) => Judged {
            theorems: theorems(&judged.laws),
            verdict: Ok(judged),
        },
        Err((unproved, proved)) => Judged {
            theorems: theorems(&proved),
            verdict: Err(unproved),
        },
    }
}

/// `Err` holds what is unproved and every law that was proved beside it.
fn judge_laws(
    signature: MathematicalSignature,
    policy: crate::ProofWorkPolicy,
) -> Result<SignatureJudgment, (Vec<UnprovedLaw>, Vec<LawJudgment>)> {
    let MathematicalSignature {
        mut arena,
        declarations,
        entries,
        argument_sources,
        laws,
        licenses,
        integers,
        quotients,
        families,
        // Each generic check form's tables are checked with its module.
        identities: _,
    } = signature;
    if let Some(scheme) = quotients
        && !scheme.verify(&mut arena, &declarations)
    {
        return Err((
            vec![UnprovedLaw {
                statement_row: None,
                machine: std::sync::Arc::from("quotient"),
                site: None,
                cause: UnprovedCause::KernelRefused,
                statement: std::sync::Arc::from(
                    "the quotient scheme handles do not match the mathematical signature",
                ),
                detail: std::sync::Arc::from(
                    "allocated quotient theory handles point to an unrelated or malformed declaration range",
                ),
            }],
            Vec::new(),
        ));
    }
    let extras = Extras {
        integers,
        quotients,
        families: &families,
    };
    let steps = DEFAULT_CONVERSION_STEPS.saturating_mul(declarations.len() as u32 + 1);
    let checked_signature = match check_signature_with_attribution(
        &mut arena,
        &declarations,
        &mut Budget::new(steps),
    ) {
        Ok(checked) => checked,
        Err(refused) => {
            let name = entries
                .get(refused.declaration)
                .map_or("?", |entry| entry.name.as_ref());
            let described = argument_diagnostic::describe(
                &refused.error,
                refused.declaration,
                &argument_sources,
                &entries,
                &arena,
            );
            let Failure {
                cause,
                detail,
                call,
                ..
            } = match described {
                Some((span, detail)) => Failure {
                    case: None,
                    cause: terminal_check_tables::UnprovedCause::KernelRefused,
                    detail: detail.into(),
                    call: Some(span),
                },
                None => kernel(refused.error),
            };
            return Err((
                vec![UnprovedLaw {
                    statement_row: None,
                    machine: std::sync::Arc::from(name),
                    site: call,
                    cause,
                    statement: std::sync::Arc::from(format!(
                        "the mathematical declaration `{name}` is not well formed"
                    )),
                    detail,
                }],
                Vec::new(),
            ));
        }
    };
    let carriers = carriers(&mut arena, &declarations, &entries).map_err(|_| {
        (
            vec![UnprovedLaw {
                statement_row: None,
                machine: std::sync::Arc::from(""),
                site: None,
                cause: UnprovedCause::KernelRefused,
                statement: std::sync::Arc::from(
                    "the mathematical declarations cannot be published",
                ),
                detail: std::sync::Arc::from("could not encode a data declaration's carrier key"),
            }],
            Vec::new(),
        )
    })?;
    let mut judged = Vec::with_capacity(laws.len());
    let mut unproved = Vec::new();
    for law in &laws {
        // An admission claim has no proof to check. Its statement stays the
        // kernel assumption the signature declares, and the proof evidence of
        // every law that cites it carries that assumption in its closure.
        if matches!(law.proof, LawProof::Assumed) {
            continue;
        }
        let proved = match &law.proof {
            LawProof::Family {
                family,
                invariant,
                cases,
            } => prove_family(
                &mut arena,
                &checked_signature,
                &declarations,
                &entries,
                &extras,
                law,
                *family,
                *invariant,
                cases,
            ),
            LawProof::Integers => prove_integers(&mut arena, &declarations, &extras, law),
            LawProof::Direct(_)
            | LawProof::UnderPremises { .. }
            | LawProof::AppliedCases { .. }
            | LawProof::Cases { .. }
            | LawProof::Fuel { .. }
            | LawProof::Assumed
            | LawProof::Pointwise { .. }
            | LawProof::QuotientInduction { .. } => prove_law(
                &mut arena,
                &checked_signature,
                &declarations,
                &entries,
                &laws,
                &licenses,
                extras.quotients,
                policy,
                law,
            ),
        };
        match proved {
            Ok(judgment) => judged.push(judgment),
            Err(Failure {
                cause,
                detail,
                call: Some(call),
                ..
            }) => unproved.push(UnprovedLaw {
                statement_row: Some(law.statement),
                machine: std::sync::Arc::from(law.machine_name.as_ref()),
                site: Some(call),
                cause,
                statement: std::sync::Arc::from(format!(
                    "cannot prove ensures contract for `{0}`: the descent of `{0}` at its recursive call",
                    law.machine_name
                )),
                detail,
            }),
            Err(Failure {
                case,
                cause,
                detail,
                call: None,
            }) => unproved.push(UnprovedLaw {
                statement_row: Some(law.statement),
                machine: std::sync::Arc::from(law.machine_name.as_ref()),
                site: case
                    .and_then(|case| match &law.proof {
                        LawProof::Family { cases, .. } => {
                            cases.get(case).and_then(|case| case.source)
                        }
                        LawProof::Direct(_)
                        | LawProof::UnderPremises { .. }
                        | LawProof::AppliedCases { .. }
                        | LawProof::Cases { .. }
                        | LawProof::Fuel { .. }
                        | LawProof::Integers
                        | LawProof::Assumed
                        | LawProof::Pointwise { .. }
                        | LawProof::QuotientInduction { .. } => {
                            judgment::script(law, case).and_then(|script| script.source)
                        }
                    })
                    .or(law.source),
                cause,
                statement: std::sync::Arc::from(statement(&mut arena, &entries, law, case)),
                detail,
            }),
        }
    }
    if unproved.is_empty() {
        Ok(SignatureJudgment {
            declarations: declarations.len(),
            carriers,
            laws: judged,
        })
    } else {
        Err((unproved, judged))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proof_admission::{Declaration as CoreDeclaration, Level, QuotientScheme, Sort, Term};

    #[test]
    fn judge_with_policy_fails_closed_when_quotient_scheme_points_to_unrelated_declarations() {
        let mut signature = MathematicalSignature::default();
        let type0 = signature
            .arena
            .insert(Term::Sort(Sort::Type(Level::Constant(0))));
        signature
            .declarations
            .push(CoreDeclaration::assumption(0, type0));
        signature.quotients = QuotientScheme::at(0);

        let judged = judge_with_policy(signature, crate::ProofWorkPolicy::default());
        let unproved = judged
            .verdict
            .expect_err("malformed quotient scheme handles must be refused before checking laws");
        assert_eq!(unproved.len(), 1);
        assert_eq!(unproved[0].cause, UnprovedCause::KernelRefused);
        assert!(
            unproved[0].statement.contains("quotient scheme handles"),
            "unexpected diagnostic: {}",
            unproved[0].statement
        );
    }
}
