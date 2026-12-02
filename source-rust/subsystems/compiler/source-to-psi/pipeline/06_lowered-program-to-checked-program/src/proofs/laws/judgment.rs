use super::*;

/// How many rewrite attempts one case of one law may make.
pub(super) const SEARCH_STEPS: usize = 65_536;
/// What one search for a proof may spend computing with the kernel's
/// reduction: normalizing the terms it reaches. This bounds the search. It is
/// no part of what the finished proof costs the kernel to check, which
/// [`DEFAULT_CONVERSION_STEPS`] bounds.
pub(super) const SEARCH_COMPUTING: u32 = 1 << 20;

/// One law the kernel judged.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LawJudgment {
    /// The machine that states the law, as authored.
    pub machine: String,
    pub clause: u32,
    pub decision: MathematicalCoreDecision,
    /// The proof, its statement and the declarations they depend on.
    pub certificate: Vec<u8>,
    /// Kernel conversion steps spent finding and checking the proof.
    pub conversion_steps: u32,
    /// The machine whose `ensures` clause `clause` this law proves for every
    /// value of the machine's formals, when the law is a theorem over data
    /// indexed by values (`prove_family`). A running machine that cites the
    /// theorem calls that machine, and its guarantee is this proof.
    pub theorem: Option<symbols::SymbolHandle>,
}

/// The signature after the kernel checked its declarations and every law.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SignatureJudgment {
    pub declarations: usize,
    /// One row per data declaration, in signature order, for the Psi
    /// mathematical carrier table.
    pub carriers: Vec<DataCarrier>,
    pub laws: Vec<LawJudgment>,
}

/// A data declaration's kernel type, under the source identity Psi names it by.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DataCarrier {
    /// The data's source type identity text.
    pub type_identity: String,
    /// The carrier key the encoding specifies: a closed certificate whose term
    /// and expected type are both the data's type. Its signature is the
    /// declarations up to and including the data's own, the prefix the type
    /// depends on, so the key does not change when the program adds a later
    /// declaration.
    pub carrier_key: Vec<u8>,
}

/// The carrier of every data declaration the kernel has checked, a record
/// of mathematical data and a quotient of it included.
pub(super) fn carriers(
    arena: &mut TermArena,
    declarations: &[Declaration],
    entries: &[SignatureEntry],
) -> Result<Vec<DataCarrier>, terminal_codec::CodecError> {
    let mut carriers = Vec::new();
    for (position, entry) in entries.iter().enumerate() {
        let (SignatureEntryKind::Data { type_identity, .. }
        | SignatureEntryKind::Record { type_identity, .. }
        | SignatureEntryKind::Quotient { type_identity, .. }) = &entry.kind
        else {
            continue;
        };
        let ty = constant(arena, position as u32);
        let prefix_end = match declarations
            .get(position)
            .map(|declaration| &declaration.kind)
        {
            Some(proof_admission::DeclarationKind::Inductive {
                num_mutual,
                mutual_index,
                num_constructors,
                ..
            }) => {
                let base = position - *mutual_index as usize;
                base + 2 * (*num_mutual as usize) + (*num_constructors as usize)
            }
            _ => position + 1,
        };
        let certificate = MathematicalCertificate::with_signature(
            declarations[..prefix_end].to_vec(),
            Vec::new(),
            ty,
            ty,
        );
        carriers.push(DataCarrier {
            type_identity: type_identity.clone(),
            carrier_key: terminal_codec::mathematical_carrier_key(arena, &certificate)?,
        });
    }
    Ok(carriers)
}

/// One law, or one case of it, the checker could not prove.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnprovedLaw {
    pub machine: String,
    /// The case arm that was left unproved, else the law's `ensures` clause.
    pub site: Option<source_text::SourceSpan>,
    pub cause: UnprovedCause,
    /// What was not proved, in the program's own names. Diagnostic text only.
    pub statement: String,
    pub detail: String,
}

impl UnprovedLaw {
    pub fn message(&self) -> String {
        format!(
            "{}. ({}: {})",
            self.statement,
            self.cause.describe(),
            self.detail
        )
    }

    /// An exhausted budget says nothing about the law, so its diagnostic
    /// states that the program is refused without a claim that it is wrong.
    pub fn reject_diagnostic(&self) -> diagnostics::Diagnostic {
        let (kind, message) = if self.cause.is_incomplete() {
            (
                diagnostics::CheckingRefusalKind::IncompleteLawProof,
                format!(
                    "not supported yet: {}; the checker ran out of proof budget, so the program is refused, with no claim that it is wrong",
                    self.message()
                ),
            )
        } else {
            (
                diagnostics::CheckingRefusalKind::UnprovedLaw,
                self.message(),
            )
        };
        let diagnostic = diagnostics::Diagnostic::error(message).with_refusal_kind(kind);
        match self.site {
            Some(span) => diagnostic.with_source_span(span),
            None => diagnostic,
        }
    }
}

pub(super) struct Failure {
    pub(super) case: Option<usize>,
    pub(super) cause: UnprovedCause,
    pub(super) detail: String,
    /// Where the body wrote the recursive call whose descent is unproved,
    /// when that is what failed: the refusal names that call.
    pub(super) call: Option<source_text::SourceSpan>,
}

pub(super) fn failure(case: Option<usize>, error: SearchError) -> Failure {
    let (cause, detail) = match error {
        SearchError::Budget(limit) => (UnprovedCause::BudgetExhausted, limit.describe()),
        SearchError::NoProof => (
            UnprovedCause::NoDerivation,
            "no available equality proves the stated Identity".to_owned(),
        ),
        SearchError::Kernel(error) => (
            UnprovedCause::KernelRefused,
            format!("mathematical kernel: {error:?}"),
        ),
    };
    Failure {
        case,
        cause,
        detail,
        call: None,
    }
}

/// Why a case's citations gave no evidence.
pub(super) enum Uncited {
    Search(SearchError),
    /// A cited law requires an equality the case cannot prove at the cited
    /// arguments.
    Premise,
    /// That equality is the descent of a recursive call the body wrote, at
    /// `call`, and its search ran out of budget when `spent` says so.
    Descent {
        call: source_text::SourceSpan,
        spent: Option<BudgetLimit>,
    },
}

impl Uncited {
    pub(super) fn failure(self, case: Option<usize>) -> Failure {
        match self {
            Self::Search(error) => failure(case, error),
            Self::Premise => Failure {
                case,
                cause: UnprovedCause::NoDerivation,
                detail: "a cited law's premise is not established at its citation".to_owned(),
                call: None,
            },
            Self::Descent { call, spent } => {
                let (cause, detail) = match spent {
                    Some(limit) => (UnprovedCause::BudgetExhausted, limit.describe()),
                    None => (
                        UnprovedCause::NoDerivation,
                        "no fact in scope at the call shows its ranked argument strictly below the law's"
                            .to_owned(),
                    ),
                };
                Failure {
                    case,
                    cause,
                    detail,
                    call: Some(call),
                }
            }
        }
    }
}

pub(super) fn kernel(error: CoreError) -> Failure {
    failure(None, error.into())
}

/// The signature's verdict, and the theorems over indexed data it proved.
pub(crate) struct Judged {
    pub(crate) verdict: Result<SignatureJudgment, Vec<UnprovedLaw>>,
    /// Every proved law that is a theorem's guarantee (`LawJudgment::theorem`),
    /// also when another law is unproved. Each is checked by the kernel on
    /// its own and rests on no other law, so a machine that states it keeps
    /// its proof, and the refusal names the law that is unproved.
    pub(crate) theorems: Vec<LawJudgment>,
}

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
pub(super) fn judge_laws(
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
        closure_identities: _,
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
                machine: law.machine_name.clone(),
                site: case
                    .and_then(|case| match &law.proof {
                        LawProof::Family { cases, .. } => {
                            cases.get(case).and_then(|case| case.source)
                        }
                        _ => script(law, case).and_then(|script| script.source),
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

pub(super) fn script(law: &Law, case: usize) -> Option<&LawCase> {
    match &law.proof {
        LawProof::Direct(_)
        | LawProof::UnderPremises { .. }
        | LawProof::Fuel { .. }
        | LawProof::Family { .. }
        | LawProof::Integers
        | LawProof::Pointwise { .. } => None,
        LawProof::Cases { cases, .. } => cases.get(case),
        LawProof::AppliedCases { cases, .. } => cases.get(case).map(|branch| &branch.script),
    }
}

pub(super) fn variable(arena: &mut TermArena, index: usize) -> TermHandle {
    arena.insert(Term::Variable(index as u32))
}

pub(super) fn constant(arena: &mut TermArena, declaration: u32) -> TermHandle {
    arena.insert(Term::Constant {
        declaration,
        levels: Vec::new(),
    })
}
