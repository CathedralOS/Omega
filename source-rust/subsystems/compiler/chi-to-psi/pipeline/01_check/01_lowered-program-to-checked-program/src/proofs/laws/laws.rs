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
    Budget, CheckedSignaturePrefix, Context, CoreError, DEFAULT_CONVERSION_STEPS, Declaration,
    Level, MathematicalCoreDecision, MathematicalJudgmentReceipt, MathematicalProofEvidence,
    Signature, Sort, Term, TermArena, TermHandle, check_signature_with_attribution, convertible,
    instantiate, shift,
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
        selected_exports,
        assumption_identities,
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
    let checked_prefix = match CheckedSignaturePrefix::check_and_seal_with_attribution(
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
    let named_exports = judgment::build_named_exports(
        &arena,
        &declarations,
        &entries,
        quotients,
        &selected_exports,
        &assumption_identities,
    )
    .map_err(|refusals| (refusals, Vec::new()))?;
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
    checked_prefix.reset_delta(&mut arena);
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
                &checked_prefix,
                &declarations,
                &entries,
                &extras,
                law,
                *family,
                *invariant,
                cases,
            ),
            LawProof::Integers => {
                prove_integers(&mut arena, &checked_prefix, &declarations, &extras, law)
            }
            LawProof::Direct(_)
            | LawProof::UnderPremises { .. }
            | LawProof::AppliedCases { .. }
            | LawProof::Cases { .. }
            | LawProof::Fuel { .. }
            | LawProof::Assumed
            | LawProof::Pointwise { .. }
            | LawProof::QuotientInduction { .. } => prove_law(
                &mut arena,
                &checked_prefix,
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
        // Every proved law has already been verified and serialized into bytes,
        // and any unproved diagnostic has already been formatted; reclaim
        // transient search terms so arena memory stays O(signature + single law).
        checked_prefix.reset_delta(&mut arena);
    }
    if unproved.is_empty() {
        Ok(SignatureJudgment {
            declarations: declarations.len(),
            carriers,
            laws: judged,
            named_exports,
        })
    } else {
        Err((unproved, judged))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proof_admission::{Declaration as CoreDeclaration, Level, QuotientScheme, Sort, Term};
    use semantic_vocabulary::PackageKeyIdentity;
    use symbols::SymbolHandle;
    use terminal_check_tables::mathematics::{
        AssumptionIdentity, QuotientSchemeAssumption, SelectedMathematicalExport,
    };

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

    #[test]
    fn named_exports_fast_path_returns_none_when_empty() {
        let mut signature = MathematicalSignature::default();
        let two = signature.arena.insert(Term::Two);
        let zero = signature.arena.insert(Term::TwoZero);
        signature
            .declarations
            .push(CoreDeclaration::definition(0, two, zero));
        signature.entries.push(SignatureEntry {
            kind: SignatureEntryKind::Function {
                machine: SymbolHandle::from_parts(1, 1),
                cases: None,
            },
            name: Box::from("unselected"),
        });

        let judged = judge_with_policy(signature, crate::ProofWorkPolicy::default());
        let verdict = judged.verdict.expect("valid signature should pass");
        assert!(verdict.named_exports.is_none());
    }

    #[test]
    fn named_exports_compacts_shared_signature_excludes_unrelated_and_computes_conversion_independent_assumptions()
     {
        let mut signature = MathematicalSignature::default();
        let package_a = PackageKeyIdentity::from_digest([0xA1; 32]).unwrap();
        let package_b = PackageKeyIdentity::from_digest([0xB2; 32]).unwrap();
        let two = signature.arena.insert(Term::Two);
        let zero = signature.arena.insert(Term::TwoZero);
        let one = signature.arena.insert(Term::TwoOne);
        let type0 = signature
            .arena
            .insert(Term::Sort(Sort::Type(Level::Constant(0))));

        // 0: unrelated declaration (must be excluded from compacted signature)
        signature
            .declarations
            .push(CoreDeclaration::definition(0, two, zero));
        signature.entries.push(SignatureEntry {
            kind: SignatureEntryKind::Function {
                machine: SymbolHandle::from_parts(10, 1),
                cases: None,
            },
            name: Box::from("unrelated"),
        });

        // 1: opaque assumption A (referenced via alias in statement only)
        signature
            .declarations
            .push(CoreDeclaration::assumption(0, type0));
        signature.entries.push(SignatureEntry {
            kind: SignatureEntryKind::Assumption {
                declaration: SymbolHandle::from_parts(11, 1),
            },
            name: Box::from("axiom_carrier"),
        });

        // 2: opaque assumption B (erased by beta-normalization in body)
        signature
            .declarations
            .push(CoreDeclaration::assumption(0, two));
        signature.entries.push(SignatureEntry {
            kind: SignatureEntryKind::Assumption {
                declaration: SymbolHandle::from_parts(12, 1),
            },
            name: Box::from("axiom_erased"),
        });

        // 3: private transparent alias over axiom_carrier (not a root)
        let axiom_carrier_const = signature.arena.insert(Term::Constant {
            declaration: 1,
            levels: Vec::new(),
        });
        signature
            .declarations
            .push(CoreDeclaration::definition(0, type0, axiom_carrier_const));
        signature.entries.push(SignatureEntry {
            kind: SignatureEntryKind::Function {
                machine: SymbolHandle::from_parts(13, 1),
                cases: None,
            },
            name: Box::from("alias_carrier"),
        });

        // 4: shared private transparent helper used by clean_a and clean_b (not a root)
        signature
            .declarations
            .push(CoreDeclaration::definition(0, two, one));
        signature.entries.push(SignatureEntry {
            kind: SignatureEntryKind::Function {
                machine: SymbolHandle::from_parts(14, 1),
                cases: None,
            },
            name: Box::from("shared_helper"),
        });

        // 5: exported root `with_assumptions`: statement mentions alias_carrier (`alias_carrier -> Two`),
        //    body applies `(\x: Two. shared_helper) axiom_erased` (erased by normalization!)
        let alias_const = signature.arena.insert(Term::Constant {
            declaration: 3,
            levels: Vec::new(),
        });
        let helper_const = signature.arena.insert(Term::Constant {
            declaration: 4,
            levels: Vec::new(),
        });
        let erased_const = signature.arena.insert(Term::Constant {
            declaration: 2,
            levels: Vec::new(),
        });
        let discard_lambda = signature.arena.insert(Term::Lambda {
            domain: two,
            body: helper_const,
        });
        let redex_body = signature.arena.insert(Term::Apply {
            function: discard_lambda,
            argument: erased_const,
        });
        let root_ty = signature.arena.insert(Term::Pi {
            domain: alias_const,
            codomain: two,
        });
        let root_body = signature.arena.insert(Term::Lambda {
            domain: alias_const,
            body: redex_body,
        });
        signature
            .declarations
            .push(CoreDeclaration::definition(0, root_ty, root_body));
        signature.entries.push(SignatureEntry {
            kind: SignatureEntryKind::Function {
                machine: SymbolHandle::from_parts(15, 1),
                cases: None,
            },
            name: Box::from("with_assumptions"),
        });

        // 6 & 7: two distinct clean roots with IDENTICAL type (`Two`) sharing `shared_helper`
        signature
            .declarations
            .push(CoreDeclaration::definition(0, two, helper_const));
        signature.entries.push(SignatureEntry {
            kind: SignatureEntryKind::Function {
                machine: SymbolHandle::from_parts(16, 1),
                cases: None,
            },
            name: Box::from("clean_b"),
        });
        signature
            .declarations
            .push(CoreDeclaration::definition(0, two, helper_const));
        signature.entries.push(SignatureEntry {
            kind: SignatureEntryKind::Function {
                machine: SymbolHandle::from_parts(17, 1),
                cases: None,
            },
            name: Box::from("clean_a"),
        });

        let id_carrier = AssumptionIdentity::Declared {
            package_identity: Some(package_a),
            module_path: Box::from("axioms.omg"),
            canonical_name: Box::from("axiom_carrier"),
            source_content_digest: [0x11; 32],
        };
        let id_erased = AssumptionIdentity::Declared {
            package_identity: Some(package_b),
            module_path: Box::from("erased.omg"),
            canonical_name: Box::from("axiom_erased"),
            source_content_digest: [0x22; 32],
        };
        signature.assumption_identities =
            Box::from([(1, id_carrier.clone()), (2, id_erased.clone())]);
        // Supply roots intentionally out of canonical order to verify canonical sorting.
        signature.selected_exports = Box::from([
            SelectedMathematicalExport {
                symbol: SymbolHandle::from_parts(15, 1),
                declaration_index: 5,
                package_identity: Some(package_a),
                module_path: Box::from("theorems.omg"),
                canonical_name: Box::from("with_assumptions"),
                source_content_digest: [0x33; 32],
            },
            SelectedMathematicalExport {
                symbol: SymbolHandle::from_parts(16, 1),
                declaration_index: 6,
                package_identity: Some(package_a),
                module_path: Box::from("theorems.omg"),
                canonical_name: Box::from("clean_b"),
                source_content_digest: [0x33; 32],
            },
            SelectedMathematicalExport {
                symbol: SymbolHandle::from_parts(17, 1),
                declaration_index: 7,
                package_identity: Some(package_a),
                module_path: Box::from("theorems.omg"),
                canonical_name: Box::from("clean_a"),
                source_content_digest: [0x33; 32],
            },
        ]);

        let judged = judge_with_policy(signature, crate::ProofWorkPolicy::default());
        let verdict = judged
            .verdict
            .expect("valid signature with exports should pass");
        let exports = verdict
            .named_exports
            .expect("selected exports should produce compacted payload");

        // Unrelated declaration 0 excluded -> 7 declarations remain (1..=7 remapped to 0..=6).
        assert_eq!(exports.declarations.len(), 7);
        assert_eq!(exports.assumptions.len(), 2);
        assert_eq!(exports.assumptions[0].declaration_index, 0);
        assert_eq!(exports.assumptions[0].identity, id_carrier);
        assert_eq!(exports.assumptions[1].declaration_index, 1);
        assert_eq!(exports.assumptions[1].identity, id_erased);

        // Roots sorted canonically: clean_a, clean_b, with_assumptions.
        // Private helpers (`alias_carrier`, `shared_helper`) never appear in `roots`.
        assert_eq!(exports.roots.len(), 3);
        assert_eq!(exports.roots[0].canonical_name.as_ref(), "clean_a");
        assert_eq!(exports.roots[1].canonical_name.as_ref(), "clean_b");
        assert_eq!(exports.roots[2].canonical_name.as_ref(), "with_assumptions");
        assert_ne!(
            exports.roots[0].declaration_index,
            exports.roots[1].declaration_index
        );
        assert!(exports.roots[0].assumption_closure.is_empty());
        assert!(exports.roots[1].assumption_closure.is_empty());
        assert_eq!(exports.roots[2].assumption_closure.len(), 2);
        assert_eq!(exports.roots[2].assumption_closure[0].identity, id_carrier);
        assert_eq!(exports.roots[2].assumption_closure[1].identity, id_erased);
    }

    #[test]
    fn named_exports_relocates_quotient_scheme_and_attributes_scheme_assumptions() {
        let mut signature = MathematicalSignature::default();
        let two = signature.arena.insert(Term::Two);
        let zero = signature.arena.insert(Term::TwoZero);
        // 0: unrelated declaration before quotient scheme (will be compacted out!)
        signature
            .declarations
            .push(CoreDeclaration::definition(0, two, zero));
        signature.entries.push(SignatureEntry {
            kind: SignatureEntryKind::Function {
                machine: SymbolHandle::from_parts(1, 1),
                cases: None,
            },
            name: Box::from("unrelated_prefix"),
        });

        let scheme = signature
            .ensure_quotient_scheme()
            .expect("declare quotient scheme");
        assert_eq!(scheme.is_set, 1);
        // Build a simple transparent definition referencing `scheme.quotient` (1 level arg, 0 value args).
        let q_ref = signature.arena.insert(Term::Constant {
            declaration: scheme.quotient,
            levels: vec![Level::Constant(0), Level::Constant(0)],
        });
        let q_ty = {
            let checked = check_signature_with_attribution(
                &mut signature.arena,
                &signature.declarations,
                &mut Budget::new(DEFAULT_CONVERSION_STEPS * 32),
            )
            .expect("prefix checks");
            let ctx = Context::empty().with_signature(checked);
            proof_admission::infer_type(
                &mut signature.arena,
                &ctx,
                q_ref,
                &mut Budget::new(DEFAULT_CONVERSION_STEPS),
            )
            .expect("infer quotient type")
        };
        let root_index = signature.declarations.len();
        signature
            .declarations
            .push(CoreDeclaration::definition(0, q_ty, q_ref));
        signature.entries.push(SignatureEntry {
            kind: SignatureEntryKind::Function {
                machine: SymbolHandle::from_parts(2, 1),
                cases: None,
            },
            name: Box::from("quotient_alias"),
        });
        signature.selected_exports = Box::from([SelectedMathematicalExport {
            symbol: SymbolHandle::from_parts(2, 1),
            declaration_index: root_index,
            package_identity: None,
            module_path: Box::from("quot.omg"),
            canonical_name: Box::from("quotient_alias"),
            source_content_digest: [0x44; 32],
        }]);

        let judged = judge_with_policy(signature, crate::ProofWorkPolicy::default());
        let verdict = judged.verdict.expect("quotient export should succeed");
        let mut exports = verdict.named_exports.expect("expected named exports");
        // Unrelated prefix 0 was removed: 20 quotient scheme declarations + 1 root = 21.
        assert_eq!(exports.declarations.len(), 21);
        let relocated = QuotientScheme::locate(&mut exports.arena, &exports.declarations)
            .expect("relocated quotient scheme must remain valid");
        assert_eq!(relocated.is_set, 0);
        assert_eq!(exports.roots.len(), 1);
        assert_eq!(exports.roots[0].assumption_closure.len(), 1);
        assert_eq!(
            exports.roots[0].assumption_closure[0].identity,
            AssumptionIdentity::QuotientScheme(QuotientSchemeAssumption::Quotient)
        );
    }

    #[test]
    fn named_exports_fails_closed_on_bodyless_root_or_unattributed_assumption() {
        // Case 1: bodyless assumption selected as root -> fail closed.
        {
            let mut signature = MathematicalSignature::default();
            let two = signature.arena.insert(Term::Two);
            signature
                .declarations
                .push(CoreDeclaration::assumption(0, two));
            signature.entries.push(SignatureEntry {
                kind: SignatureEntryKind::Assumption {
                    declaration: SymbolHandle::from_parts(1, 1),
                },
                name: Box::from("opaque_root"),
            });
            signature.selected_exports = Box::from([SelectedMathematicalExport {
                symbol: SymbolHandle::from_parts(1, 1),
                declaration_index: 0,
                package_identity: None,
                module_path: Box::from("bad.omg"),
                canonical_name: Box::from("opaque_root"),
                source_content_digest: [0x55; 32],
            }]);
            let judged = judge_with_policy(signature, crate::ProofWorkPolicy::default());
            assert!(
                judged.verdict.is_err(),
                "bodyless assumption selected as export root must fail closed"
            );
        }

        // Case 2: transparent root referencing an assumption with NO trust identity -> fail closed.
        {
            let mut signature = MathematicalSignature::default();
            let two = signature.arena.insert(Term::Two);
            signature
                .declarations
                .push(CoreDeclaration::assumption(0, two));
            signature.entries.push(SignatureEntry {
                kind: SignatureEntryKind::Assumption {
                    declaration: SymbolHandle::from_parts(1, 1),
                },
                name: Box::from("unattributed"),
            });
            let axiom_ref = signature.arena.insert(Term::Constant {
                declaration: 0,
                levels: Vec::new(),
            });
            signature
                .declarations
                .push(CoreDeclaration::definition(0, two, axiom_ref));
            signature.entries.push(SignatureEntry {
                kind: SignatureEntryKind::Function {
                    machine: SymbolHandle::from_parts(2, 1),
                    cases: None,
                },
                name: Box::from("uses_unattributed"),
            });
            signature.selected_exports = Box::from([SelectedMathematicalExport {
                symbol: SymbolHandle::from_parts(2, 1),
                declaration_index: 1,
                package_identity: None,
                module_path: Box::from("bad.omg"),
                canonical_name: Box::from("uses_unattributed"),
                source_content_digest: [0x55; 32],
            }]);
            let judged = judge_with_policy(signature, crate::ProofWorkPolicy::default());
            assert!(
                judged.verdict.is_err(),
                "assumption without verified trust identity must fail closed"
            );
        }
    }
}
