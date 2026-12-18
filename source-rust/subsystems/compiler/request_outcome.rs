//! The four outcomes of a compiler request and their specified halt values.
// Support module for `compiler`: maps compilation diagnostics and stage-validator
// failures onto the four CLI/request outcome categories and their exit codes.

use diagnostics::{CheckingRefusalKind, Diagnostic, ExceededProvision, RefusalKind};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CompilerRequestOutcome {
    Complete,                      // Halt value 0: requested product published cleanly.
    Reject,                        // Halt value 1: source, target, or invocation refusal.
    Incomplete(ExceededProvision), // Halt value 2: every error is a bounded provision exhaustion (no definitive source error or defect).
    /// The compiler detected a defect in itself, such as its own stage output
    /// failing an independent validator. It says nothing about the source and
    /// grants no artifact authority.
    InternalFailure, // Halt value 3: compiler defect; overrides Reject and Incomplete.
}

impl CompilerRequestOutcome {
    pub fn of_refusal(diagnostics: &[Diagnostic]) -> Self {
        // Only error-severity diagnostics govern the outcome; warnings and notes
        // (even notes carrying a defect refusal kind) never escalate a refusal.
        let mut errors = diagnostics
            .iter()
            .filter(|diagnostic| diagnostic.is_error());
        // Precedence: any compiler defect wins over source errors and provision limits
        // so internal bugs are never masked as user refusals.
        if errors.clone().any(|error| {
            matches!(
                error.refusal_kind,
                Some(RefusalKind::Checking(
                    CheckingRefusalKind::CheckerDefect
                        | CheckingRefusalKind::OptimizationPublicationFailed
                ))
            )
        }) {
            return Self::InternalFailure;
        }
        let Some(first) = errors.next().and_then(|error| error.exceeded_provision) else {
            return Self::Reject;
        };
        if errors.all(|error| error.exceeded_provision.is_some()) {
            Self::Incomplete(first)
        } else {
            Self::Reject
        }
    }

    /// Keep compiler invariant failures distinct from invocation errors and
    /// source refusals when a Build requested independent validation.
    pub fn of_stage_validation(error: &crate::stage_validators::NativeValidationError) -> Self {
        use crate::stage_validators::NativeValidationError;
        match error {
            NativeValidationError::Compilation(diagnostics) => Self::of_refusal(diagnostics),
            NativeValidationError::Unavailable(_) => Self::Reject,
            NativeValidationError::Failed(_) => Self::InternalFailure,
        }
    }

    pub const fn halt_value(self) -> u8 {
        match self {
            Self::Complete => 0,
            Self::Reject => 1,
            Self::Incomplete(_) => 2,
            Self::InternalFailure => 3,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use diagnostics::CoverageForm;

    #[test]
    fn bounded_refusal_retains_the_first_provision_among_errors() {
        let first = CoverageForm::EntrySignature.exceeded(13);
        let diagnostics = [
            Diagnostic::warning("unused declaration"),
            Diagnostic::incomplete("first uncovered entry", first),
            Diagnostic::note("while checking the entry"),
            Diagnostic::incomplete("uncovered call", CoverageForm::CallForm.exceeded(23)),
        ];
        assert_eq!(
            CompilerRequestOutcome::of_refusal(&diagnostics),
            CompilerRequestOutcome::Incomplete(first)
        );
    }

    #[test]
    fn a_definitive_error_or_absence_of_errors_rejects() {
        let error = Diagnostic::error("invalid entry");
        let limit =
            Diagnostic::incomplete("uncovered entry", CoverageForm::EntrySignature.exceeded(13));
        for diagnostics in [
            vec![error.clone(), limit.clone()],
            vec![limit, error],
            vec![Diagnostic::warning("unused declaration")],
            vec![],
        ] {
            assert_eq!(
                CompilerRequestOutcome::of_refusal(&diagnostics),
                CompilerRequestOutcome::Reject
            );
        }
    }

    #[test]
    fn a_checker_or_optimization_publication_defect_halts_as_internal_failure() {
        let limit =
            Diagnostic::incomplete("proof budget", CoverageForm::EntrySignature.exceeded(13));
        let source = Diagnostic::error("caller violates its contract")
            .with_refusal_kind(CheckingRefusalKind::RuleViolation);
        for kind in [
            CheckingRefusalKind::CheckerDefect,
            CheckingRefusalKind::OptimizationPublicationFailed,
        ] {
            let defect = Diagnostic::error("cannot publish accepted Psi").with_refusal_kind(kind);
            for findings in [
                vec![defect.clone()],
                vec![source.clone(), limit.clone(), defect.clone()],
                vec![defect, limit.clone(), source.clone()],
            ] {
                assert_eq!(
                    CompilerRequestOutcome::of_refusal(&findings).halt_value(),
                    3
                );
            }
            let note = Diagnostic::note("while checking the caller").with_refusal_kind(kind);
            assert_eq!(
                CompilerRequestOutcome::of_refusal(&[note, source.clone()]),
                CompilerRequestOutcome::Reject
            );
        }
    }

    #[test]
    fn compiler_halt_values_follow_the_request_contract() {
        use CompilerRequestOutcome::*;
        let provision = CoverageForm::EntrySignature.exceeded(13);
        assert_eq!(
            [Complete, Reject, Incomplete(provision), InternalFailure]
                .map(CompilerRequestOutcome::halt_value),
            [0, 1, 2, 3]
        );
    }
}
