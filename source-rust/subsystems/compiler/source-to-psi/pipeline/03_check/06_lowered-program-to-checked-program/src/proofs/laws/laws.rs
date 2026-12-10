//! Judges the compilation's mathematical signature.
//!
//! The kernel checks every declaration once. Each law is then proved against
//! the declarations before its own statement, so a law is never among its own
//! evidence. A law whose body dispatches on a formal is an induction: each
//! case is an equality over an arbitrary value of that case, proved by
//! rewriting with the laws the case cites and with the law itself at a field
//! of the case, and the cases are assembled with the data's induction
//! principle. The kernel checks that term once, as the proof evidence the
//! judgment reports.

mod citations;
mod family;
mod judgment;
mod pointwise;
mod proving;

pub(crate) use citations::projected_representatives;
use judgment::{Judged, carriers};
pub use judgment::{LawJudgment, SignatureJudgment, UnprovedLaw};

use citations::{Cited, licenses};
use family::{Extras, arrow_binders, judged, law_frame, prove_family, prove_integers, rename};
use judgment::{
    Failure, SEARCH_COMPUTING, SEARCH_STEPS, Uncited, constant, failure, kernel, variable,
};
use pointwise::{prove_law, statement};
use proving::{Frame, Proving, Split};

use proof_admission::{
    Budget, Context, CoreError, DEFAULT_CONVERSION_STEPS, Declaration, Level,
    MathematicalProofEvidence, MathematicalCoreDecision, MathematicalJudgmentReceipt, Signature,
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
        laws,
        licenses,
        integers,
        families,
        // Each generic check form's tables are checked with its module.
        identities: _,
    } = signature;
    let extras = Extras {
        integers,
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
                .map_or("?", |entry| entry.name.as_str());
            let Failure { cause, detail, .. } = kernel(refused.error);
            return Err((
                vec![UnprovedLaw {
                    statement_row: None,
                    machine: name.to_owned(),
                    site: None,
                    cause,
                    statement: format!("the mathematical declaration `{name}` is not well formed"),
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
                machine: String::new(),
                site: None,
                cause: UnprovedCause::KernelRefused,
                statement: "the mathematical declarations cannot be published".to_owned(),
                detail: "could not encode a data declaration's carrier key".to_owned(),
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
            _ => prove_law(
                &mut arena,
                &checked_signature,
                &declarations,
                &entries,
                &laws,
                &licenses,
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
                machine: law.machine_name.clone(),
                site: Some(call),
                cause,
                statement: format!(
                    "cannot prove ensures contract for `{0}`: the descent of `{0}` at its recursive call",
                    law.machine_name
                ),
                detail,
            }),
            Err(Failure {
                case,
                cause,
                detail,
                call: None,
            }) => unproved.push(UnprovedLaw {
                statement_row: Some(law.statement),
                machine: law.machine_name.clone(),
                site: case
                    .and_then(|case| match &law.proof {
                        LawProof::Family { cases, .. } => {
                            cases.get(case).and_then(|case| case.source)
                        }
                        _ => judgment::script(law, case).and_then(|script| script.source),
                    })
                    .or(law.source),
                cause,
                statement: statement(&mut arena, &entries, law, case),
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
