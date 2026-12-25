// Defines the shared observation and termination-matching model used by Psi, native, and Wasm registered test engines.
use crate::observations::ProcessExitObservation;
use std::sync::Arc;
use terminal_psi::CrashCause;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum EngineError {
    Failed(Arc<str>),      // Definitive test or harness failure.
    Incomplete(Arc<str>),  // Resource/timeout/ambiguity prevented a verdict.
    Unavailable(Arc<str>), // Engine cannot run this target or host configuration.
}

/// Explicit distinction between an absent file and a present (possibly empty) file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum FileObservation {
    Absent,
    Present(Vec<u8>),
}

impl FileObservation {
    pub(super) fn from_option(bytes: Option<Vec<u8>>) -> Self {
        match bytes {
            None => Self::Absent,
            Some(bytes) => Self::Present(bytes),
        }
    }

    pub(super) fn as_bytes(&self) -> Option<&[u8]> {
        match self {
            Self::Absent => None,
            Self::Present(bytes) => Some(bytes),
        }
    }

    pub(super) fn describe(&self) -> String {
        match self {
            Self::Absent => "missing".into(),
            Self::Present(bytes) if bytes.is_empty() => "empty file (0 bytes)".into(),
            Self::Present(bytes) => format!("{} bytes", bytes.len()),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum PsiTermination {
    Returned,
    Crashed(CrashCause),
    Exited(i32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct NativeTermination {
    pub target: target::TargetProfile,
    pub status: ProcessExitObservation,
    pub can_exit: bool, // True when the program can call explicit process exit, making numeric status codes ambiguous.
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum TestTermination {
    Psi(PsiTermination),
    Native(NativeTermination),
}

impl PsiTermination {
    pub(super) fn expect_return(&self) -> Result<(), EngineError> {
        match self {
            Self::Returned => Ok(()),
            Self::Exited(code) => Err(EngineError::Failed(
                format!("exited the process with status {code} instead of returning to the runner")
                    .into(),
            )),
            Self::Crashed(cause) => Err(EngineError::Failed(
                format!("crashed with {cause:?}").into(),
            )),
        }
    }
}

impl NativeTermination {
    /// A unit return, an explicit exit and (on Windows) a trap can share a numeric status.
    /// If the program can explicitly exit, a matching number alone cannot distinguish them.
    pub(super) fn matches(&self, psi: &PsiTermination) -> Option<bool> {
        let returned = self.status == ProcessExitObservation::Exited(0);
        let (matches, ambiguous) = match psi {
            PsiTermination::Returned => (Some(returned), self.can_exit),
            PsiTermination::Crashed(cause) => (
                self.status
                    .matches_crash_presentation_for_target(self.target, *cause),
                self.can_exit && self.status.code().is_some(),
            ),
            PsiTermination::Exited(code) if self.can_exit => (
                self.status.matches_host_presentation(*code),
                // Another native i32 can have the same low byte even when Psi's status fits in it.
                cfg!(unix)
                    || returned
                    || self
                        .status
                        .matches_crash_presentation_for_target(self.target, CrashCause::Trap)
                        == Some(true),
            ),
            PsiTermination::Exited(_) => return Some(false),
        };
        // Return `None` (inconclusive) instead of `Some(true)` whenever the observed
        // status could have come from an explicit exit, Unix low-byte truncation, or trap.
        match matches {
            Some(true) if ambiguous => None,
            decided => decided,
        }
    }

    pub(super) fn expect_return(&self) -> Result<(), EngineError> {
        match self.status {
            ProcessExitObservation::Exited(0) if self.can_exit => Err(EngineError::Incomplete(
                "exit 0 cannot distinguish a normal return from explicit process exit".into(),
            )),
            ProcessExitObservation::Exited(0) => Ok(()),
            ProcessExitObservation::Exited(code) => Err(EngineError::Failed(
                format!("terminated with status {code} instead of returning normally").into(),
            )),
            other @ ProcessExitObservation::Signaled(_)
            | other @ ProcessExitObservation::Terminated
            | other @ ProcessExitObservation::WasmTrap => Err(EngineError::Failed(
                format!("terminated abnormally: {}", other.describe()).into(),
            )),
        }
    }
}

impl TestTermination {
    pub(super) fn expect_return(&self) -> Result<(), EngineError> {
        match self {
            Self::Psi(termination) => termination.expect_return(),
            Self::Native(termination) => termination.expect_return(),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct TestObservation {
    pub termination: TestTermination,
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
    pub files: Vec<(Vec<u8>, FileObservation)>, // Declared output paths paired with their observed presence/bytes.
}

pub(super) type EngineRun = Result<TestObservation, EngineError>;
