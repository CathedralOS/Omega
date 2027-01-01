// Result types, search budgets, diagnostic formatting, and carrier-key encoding for mathematical law judgments.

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
    pub machine: std::sync::Arc<str>,
    pub clause: u32,
    pub decision: MathematicalCoreDecision,
    /// The proof, its statement and the declarations they depend on.
    pub proof_evidence: Vec<u8>,
    /// Kernel conversion steps spent finding and checking the proof.
    pub conversion_steps: u32,
    /// The machine whose `ensures` clause `clause` this law proves for every
    /// value of the machine's formals. Indexed-data theorems and selected quotient
    /// laws supply these guarantees.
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
    pub type_identity: std::sync::Arc<str>,
    /// The carrier key the encoding specifies: a closed proof evidence record whose term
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
        let value_type = constant(arena, position as u32);
        let prefix_end = match declarations
            .get(position)
            .map(|declaration| &declaration.kind)
        {
            // A mutual inductive block lays out its type declarations,
            // recursors, and constructors contiguously; include the whole block
            // so the carrier key's signature prefix is self-contained.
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
        let proof_evidence = MathematicalProofEvidence::with_signature(
            declarations[..prefix_end].to_vec(),
            Vec::new(),
            value_type,
            value_type,
        );
        carriers.push(DataCarrier {
            type_identity: std::sync::Arc::from(type_identity.as_ref()),
            carrier_key: terminal_codec::mathematical_carrier_key(arena, &proof_evidence)?,
        });
    }
    Ok(carriers)
}

/// One law, or one case of it, the checker could not prove.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnprovedLaw {
    /// The signature declaration that states this obligation, when a law was being proved.
    pub statement_row: Option<u32>,
    pub machine: std::sync::Arc<str>,
    /// The case arm that was left unproved, else the law's `ensures` clause.
    pub site: Option<source_text::SourceSpan>,
    pub cause: UnprovedCause,
    /// What was not proved, in the program's own names. Diagnostic text only.
    pub statement: std::sync::Arc<str>,
    pub detail: std::sync::Arc<str>,
}

impl UnprovedLaw {
    #[cold]
    #[inline(never)]
    pub fn message(&self) -> String {
        [
            self.statement.as_ref(),
            ". (",
            self.cause.describe(),
            ": ",
            &self.detail,
            ")",
        ]
        .concat()
    }

    /// An exhausted budget says nothing about the law, so its diagnostic
    /// states that the program is refused without a claim that it is wrong.
    #[cold]
    #[inline(never)]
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
    pub(super) detail: std::sync::Arc<str>,
    /// The refused argument or recursive call, when known.
    pub(super) call: Option<source_text::SourceSpan>,
}

pub(super) fn failure(case: Option<usize>, error: SearchError) -> Failure {
    let (cause, detail) = match error {
        SearchError::Budget(limit) => (
            limit.unproved_cause(),
            std::sync::Arc::from(limit.describe()),
        ),
        SearchError::NoProof => (
            UnprovedCause::NoDerivation,
            std::sync::Arc::from("no available equality proves the stated Identity"),
        ),
        // Without a written argument, retain the original mismatch diagnostic.
        // The scope is for resolving names only and can be arbitrarily large.
        SearchError::Kernel(CoreError::ArgumentTypeMismatch {
            expected, actual, ..
        }) => (
            UnprovedCause::KernelRefused,
            std::sync::Arc::from(format!(
                "mathematical kernel: ArgumentTypeMismatch {{ expected: {expected:?}, actual: {actual:?} }}"
            )),
        ),
        SearchError::Kernel(error) => (
            UnprovedCause::KernelRefused,
            std::sync::Arc::from(format!("mathematical kernel: {error:?}")),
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
                detail: std::sync::Arc::from(
                    "a cited law's premise is not established at its citation",
                ),
                call: None,
            },
            Self::Descent { call, spent } => {
                let (cause, detail) = match spent {
                    Some(limit) => (
                        limit.unproved_cause(),
                        std::sync::Arc::from(limit.describe()),
                    ),
                    None => (
                        UnprovedCause::NoDerivation,
                        std::sync::Arc::from(
                            "no fact in scope at the call shows its ranked argument strictly below the law's",
                        ),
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

pub(super) fn script(law: &Law, case: usize) -> Option<&LawCase> {
    match &law.proof {
        LawProof::Direct(_)
        | LawProof::UnderPremises { .. }
        | LawProof::Fuel { .. }
        | LawProof::Family { .. }
        | LawProof::Integers
        | LawProof::Assumed
        | LawProof::Pointwise { .. }
        | LawProof::QuotientInduction { .. } => None,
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
