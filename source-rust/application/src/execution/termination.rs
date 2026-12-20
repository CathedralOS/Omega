// Classifies the observed end of a Psi execution into structured outcomes and TSV columns shared by single and batch runs.
pub enum TerminalOutcome {
    Completed(terminal_runtime::TerminalRuntimeObservation),
    Unavailable(String), // Refused before any guest effects ran.
    Failed(String),      // Failed during or after execution.
}
use terminal_runtime::{
    TerminalExecutionResult, TerminalExecutionStatus, TerminalRuntimeError,
    TerminalRuntimeObservation,
};

impl From<Result<TerminalRuntimeObservation, TerminalRuntimeError>> for TerminalOutcome {
    fn from(result: Result<TerminalRuntimeObservation, TerminalRuntimeError>) -> Self {
        match result {
            Ok(observation) => Self::Completed(observation),
            Err(error) if error.unavailable_before_guest_effects() => {
                Self::Unavailable(error.to_string())
            }
            Err(error) => Self::Failed(error.to_string()),
        }
    }
}

pub enum PsiTermination {
    Returned,                          // Complete: entry returned unit.
    Exited(i32),                       // Complete: explicit external exit with status code.
    Crashed(terminal_psi::CrashCause), // Complete: guest terminated with a checked crash cause.
    Incomplete(String), // Stopped before completion (exhausted, awaiting effect, or non-unit return).
    Unavailable(String), // Refused before guest effects.
    Failed(String),     // Runtime failure outside guest semantics.
}

impl PsiTermination {
    pub fn of(outcome: &TerminalOutcome) -> Self {
        let observation = match outcome {
            TerminalOutcome::Completed(observation) => observation,
            TerminalOutcome::Unavailable(reason) => return Self::Unavailable(reason.clone()),
            TerminalOutcome::Failed(reason) => return Self::Failed(reason.clone()),
        };
        match &observation.status {
            TerminalExecutionStatus::ExternalCompletion(completion) => {
                Self::Exited(completion.return_code)
            }
            TerminalExecutionStatus::Crashed(crash) => Self::Crashed(crash.cause),
            TerminalExecutionStatus::Complete(result) => {
                let kind = match result {
                    TerminalExecutionResult::Unit => return Self::Returned,
                    TerminalExecutionResult::Scalar(_) => "scalar",
                    TerminalExecutionResult::Structural(_) => "structural value",
                    TerminalExecutionResult::ScalarCase(_) => "scalar case",
                    TerminalExecutionResult::ScalarArray(_) => "scalar array",
                };
                Self::Incomplete(format!(
                    "program entry returned a non-process result: {kind}"
                ))
            }
            TerminalExecutionStatus::SponsorExhausted(exhaustion) => {
                Self::Incomplete(exhaustion.to_string())
            }
            TerminalExecutionStatus::AwaitingEffect(suspension) => {
                let site = &suspension.site;
                Self::Incomplete(format!(
                    "execution awaits host readiness at machine {}, block {}, operation {}, boundary {}",
                    site.machine.get(),
                    site.block.get(),
                    site.operation.get(),
                    site.boundary.get()
                ))
            }
            TerminalExecutionStatus::HostComputationPending(site) => Self::Incomplete(format!(
                "execution has an unfinished host computation at machine {}, block {}, operation {}, boundary {}",
                site.machine.get(),
                site.block.get(),
                site.operation.get(),
                site.boundary.get()
            )),
        }
    }

    pub fn complete(&self) -> bool {
        matches!(self, Self::Returned | Self::Exited(_) | Self::Crashed(_))
    }

    pub fn columns(&self) -> (&'static str, std::borrow::Cow<'_, str>) {
        use std::borrow::Cow;
        match self {
            Self::Returned => ("return", Cow::Borrowed("")),
            Self::Exited(code) => ("exit", Cow::Owned(code.to_string())),
            Self::Crashed(terminal_psi::CrashCause::Trap) => ("crash", Cow::Borrowed("Trap")),
            Self::Crashed(terminal_psi::CrashCause::Abort) => ("crash", Cow::Borrowed("Abort")),
            Self::Incomplete(reason) => ("incomplete", Cow::Borrowed(reason.as_str())),
            Self::Unavailable(reason) => ("unavailable", Cow::Borrowed(reason.as_str())),
            Self::Failed(reason) => ("failed", Cow::Borrowed(reason.as_str())),
        }
    }
}
