//! Judges the compilation's mathematical signature.
//!
//! The kernel checks every declaration once. Each law is then proved against
//! the declarations before its own statement, so a law is never among its own
//! evidence. A law whose body dispatches on a formal is an induction: each
//! case is an equality over an arbitrary value of that case, proved by
//! rewriting with the laws the case cites and with the law itself at a field
//! of the case, and the cases are assembled with the data's induction
//! principle. The kernel checks that term once, as the certificate the
//! judgment reports.

mod citations;
mod family;
mod judgment;
mod pointwise;
mod proving;

pub(crate) use citations::projected_representatives;
pub(crate) use judgment::judge_with_policy;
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
    MathematicalCertificate, MathematicalCoreDecision, MathematicalJudgmentReceipt, Signature,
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
    BudgetLimit, ConstantAlias, Definitions, Distribution, License, Licenses, SearchError, UnitLaw,
    abstracted, normal, prove_licensed,
};
