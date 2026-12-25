// Provides `OptimizationRollback` constructors, phase-scope validation
// (`RollbackScope`), and input errors (`OptimizationRollbackInputError`).

use crate::optimization_requests::{Optimization, OptimizationSelections};

use super::OptimizationRollback;

/// Phases that can run for the requested product. Validate before opening sources.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RollbackScope {
    Check,
    Psi,
    Native,
}

impl RollbackScope {
    pub fn validate(self, request: &OptimizationRollback) -> Result<(), String> {
        match self {
            Self::Check if !request.is_empty() => {
                Err("--check does not accept optimization rollback".into())
            }
            Self::Psi => {
                if let Some(rule) = request
                    .requested_disabled()
                    .as_slice()
                    .iter()
                    .find(|rule| rule.execution_phase().is_post_terminal())
                {
                    return Err(format!(
                        "--emit-psi accepts only Psi optimization rollback, but `{}` is a native rule",
                        rule.build_case_name()
                    ));
                }
                Ok(())
            }
            Self::Check | Self::Native => Ok(()),
        }
    }
}

impl OptimizationRollback {
    pub fn new(
        requested_disabled: impl IntoIterator<Item = Optimization>,
    ) -> Result<Self, OptimizationRollbackInputError> {
        OptimizationSelections::new(requested_disabled)
            .map(|requested_disabled| Self { requested_disabled })
            .map_err(|error| OptimizationRollbackInputError::DuplicateRule(error.0))
    }

    pub fn from_exact_names<'name>(
        names: impl IntoIterator<Item = &'name str>,
    ) -> Result<Self, OptimizationRollbackInputError> {
        let iter = names.into_iter();
        let mut requested_disabled = Vec::with_capacity(iter.size_hint().0);
        for name in iter {
            requested_disabled.push(
                Optimization::from_build_case_name(name)
                    .ok_or_else(|| OptimizationRollbackInputError::UnknownName(name.into()))?,
            );
        }
        Self::new(requested_disabled)
    }

    /// Request rollback of every optimization in the closed catalog (`--no-opt`).
    pub fn disable_all() -> Self {
        // Cache the canonical full-catalog selection once; `--no-opt` always disables the same fixed set.
        static ALL: std::sync::OnceLock<OptimizationSelections> = std::sync::OnceLock::new();
        let requested_disabled = ALL
            .get_or_init(|| {
                OptimizationSelections::new(Optimization::ALL)
                    .expect("closed optimization catalog has no duplicates")
            })
            .clone();
        Self { requested_disabled }
    }

    /// Expand the existing all-rules shorthand only over portable phases.
    pub fn disable_all_psi() -> Self {
        Self::new(
            Optimization::ALL
                .into_iter()
                .filter(|rule| !rule.execution_phase().is_post_terminal()),
        )
        .expect("closed optimization catalog has no duplicates")
    }

    pub fn is_empty(&self) -> bool {
        self.requested_disabled.is_empty()
    }

    pub const fn requested_disabled(&self) -> &OptimizationSelections {
        &self.requested_disabled
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OptimizationRollbackInputError {
    UnknownName(std::sync::Arc<str>),
    DuplicateRule(Optimization),
}

impl std::fmt::Display for OptimizationRollbackInputError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::UnknownName(name) => write!(
                formatter,
                "unknown exact optimization rollback name `{name}`"
            ),
            Self::DuplicateRule(optimization) => write!(
                formatter,
                "optimization rollback repeats `{}`",
                optimization.build_case_name()
            ),
        }
    }
}

impl std::error::Error for OptimizationRollbackInputError {}
