// Dispatches explicit post-compilation stage validators (`TargetOperationCorrespondence`, `FixedFrameCorrespondence`, `FactTransportAccounting`) over finished native images and retained stage inputs.

use diagnostics::Diagnostic;
use native_artifact::{FinishedNativeImage, RequestedNativeArtifact};
use published_object_verification::{self as verify, RetainedStageInputs};

/// One registered stage-output check, with its reported scope.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum StageValidator {
    /// Rejoin the retained target execution plan to its optimized abstract operations.
    TargetOperationCorrespondence,
    /// Compare fixed-frame machine output with its original allocation,
    /// encoding and baseline layout inputs.
    FixedFrameCorrespondence,
    /// Verify that established semantic facts are accounted for without silent
    /// loss or tampering across retained native stage boundaries.
    FactTransportAccounting,
}

impl StageValidator {
    /// Every registered validator, in report order.
    pub const ROSTER: &'static [Self] = &[
        Self::TargetOperationCorrespondence,
        Self::FixedFrameCorrespondence,
        Self::FactTransportAccounting,
    ];

    pub const fn name(self) -> &'static str {
        match self {
            Self::TargetOperationCorrespondence => "TargetOperationCorrespondence",
            Self::FixedFrameCorrespondence => "FixedFrameCorrespondence",
            Self::FactTransportAccounting => "FactTransportAccounting",
        }
    }

    /// The stage output the validator checks.
    pub const fn stage(self) -> &'static str {
        match self {
            Self::TargetOperationCorrespondence => "target operations",
            Self::FixedFrameCorrespondence => "fixed-frame machine code",
            Self::FactTransportAccounting => "semantic fact transport",
        }
    }

    pub fn from_exact_name(name: &str) -> Option<Self> {
        Self::ROSTER
            .iter()
            .copied()
            .find(|validator| validator.name() == name)
    }

    fn check(
        self,
        image: &FinishedNativeImage,
        retained_inputs: &RetainedStageInputs,
    ) -> Result<bool, Diagnostic> {
        let (artifact, runtime) = image.parts();
        let object = match artifact {
            RequestedNativeArtifact::Direct(native) => native.object(),
            RequestedNativeArtifact::DynamicElf(native) => native.object(),
            RequestedNativeArtifact::Riscv64(executable) => {
                // The RISC-V scalar pipeline emits an executable without published
                // object correspondence records, so only target-operation checks apply.
                if self != Self::TargetOperationCorrespondence {
                    return Ok(false);
                }
                let original = retained_inputs.scalar_target().ok_or_else(|| {
                    Diagnostic::error("missing retained RISC-V target operations")
                })?;
                let facts = executable
                    .audit_publication()
                    .ok_or_else(|| Diagnostic::error("missing RISC-V target publication"))?;
                if !original.belongs_to_target(facts, target::NativeTarget::linux_riscv64())
                    || facts.program.psi != executable.psi_artifact().view().identity()
                    || facts.program.entry != executable.entry()
                {
                    return Err(Diagnostic::error(
                        "RISC-V target plan belongs to a different executable",
                    ));
                }
                verify::verify_prepared_target_operations(original)?;
                return Ok(true);
            }
            RequestedNativeArtifact::Wasm(_) | RequestedNativeArtifact::Alpha(_) => {
                return Ok(false);
            }
        };
        match self {
            Self::TargetOperationCorrespondence => {
                verify::verify_retained_target_operations(object, retained_inputs)?
            }
            Self::FixedFrameCorrespondence => {
                verify::verify_retained_fixed_frame(object, retained_inputs)?
            }
            Self::FactTransportAccounting => {
                verify::verify_archive_fact_transport_accounting(object, retained_inputs)?
            }
        }
        for product in runtime
            .into_iter()
            .flat_map(|runtime| runtime.component_products())
        {
            let component = product.image();
            let originals = retained_inputs
                .component(component.slot_commitment(), component.body())
                .ok_or_else(|| {
                    Diagnostic::error(
                        "component audit requires retained originals (ReplayUnavailable)",
                    )
                    .with_refusal_kind(diagnostics::NativeRefusalKind::StageValidationFailed)
                })?;
            match self {
                Self::TargetOperationCorrespondence => {
                    verify::verify_body_target_operations(component.body(), originals)?
                }
                Self::FixedFrameCorrespondence => {
                    verify::verify_body_fixed_frame(component.body(), originals)?
                }
                Self::FactTransportAccounting => {
                    verify::verify_component_fact_transport_accounting(
                        component.body(),
                        originals,
                        retained_inputs,
                    )?
                }
            }
        }
        Ok(true)
    }
}

/// The validators one compilation was asked to run.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct StageValidatorRequest {
    named: Vec<StageValidator>, // Sorted, deduplicated explicitly requested validators (must apply or fail Unavailable).
    every: bool, // `--every-validator`: runs the full roster and reports inapplicable stages instead of failing.
}

impl StageValidatorRequest {
    /// Resolve exact names (repeats allowed and merged) and the
    /// `--every-validator` quantifier. An unknown name rejects.
    pub fn from_exact_names<'a>(
        names: impl IntoIterator<Item = &'a str>,
        every: bool,
    ) -> Result<Self, String> {
        let mut named = Vec::new();
        for name in names {
            let validator = StageValidator::from_exact_name(name).ok_or_else(|| {
                format!(
                    "unknown stage validator `{name}`; registered validators: {}",
                    StageValidator::ROSTER
                        .iter()
                        .map(|validator| validator.name())
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            })?;
            if !named.contains(&validator) {
                named.push(validator);
            }
        }
        named.sort();
        Ok(Self { named, every })
    }

    /// Whether `--every-validator` asked for the whole roster.
    pub const fn enumerates_every(&self) -> bool {
        self.every
    }

    pub fn is_empty(&self) -> bool {
        self.named.is_empty() && !self.every
    }

    /// Record that this product stops before the requested stages. An explicitly
    /// named check must apply even when the caller also enumerates the roster.
    pub fn stages_not_produced(
        &self,
        targets: &[&str],
        reason: impl Fn(StageValidator) -> &'static str,
    ) -> Result<Vec<StageValidationRow>, NativeValidationError> {
        if let Some(&validator) = self.named.first() {
            return Err(NativeValidationError::Unavailable(
                Diagnostic::error(format!(
                    "stage validator `{}` cannot run in this compilation: {}",
                    validator.name(),
                    reason(validator),
                ))
                .with_refusal_kind(diagnostics::NativeRefusalKind::StageValidationFailed),
            ));
        }
        let mut rows = Vec::new();
        if self.every {
            // A target-independent Psi publication has one set of rows with no deployment.
            let deployments = targets.iter().copied().map(Some);
            for target in deployments.chain(targets.is_empty().then_some(None)) {
                for &validator in StageValidator::ROSTER {
                    rows.push(StageValidationRow {
                        validator,
                        target: target.map(std::sync::Arc::from),
                        result: StageValidationResult::Inapplicable(reason(validator)),
                    });
                }
            }
        }
        Ok(rows)
    }

    pub(super) fn check(
        &self,
        target: target::TargetProfile,
        image: &FinishedNativeImage,
        retained_inputs: &RetainedStageInputs,
    ) -> Result<Vec<StageValidationRow>, NativeValidationError> {
        if !self.is_empty()
            && let RequestedNativeArtifact::Riscv64(executable) = image.parts().0
        {
            executable
                .validate()
                .map_err(|error| NativeValidationError::Compilation(vec![error]))?;
        }
        let mut rows = Vec::new();
        for &validator in StageValidator::ROSTER {
            if !self.every && !self.named.contains(&validator) {
                continue;
            }
            let result = match validator.check(image, retained_inputs) {
                Ok(true) => StageValidationResult::Passed,
                Ok(false) => StageValidationResult::Inapplicable(match image.parts().0 {
                    RequestedNativeArtifact::Riscv64(_) => {
                        "the RISC-V scalar pipeline does not issue published object correspondence records"
                    }
                    RequestedNativeArtifact::Alpha(_) => "Alpha emits a raw tape",
                    RequestedNativeArtifact::Direct(_)
                    | RequestedNativeArtifact::DynamicElf(_)
                    | RequestedNativeArtifact::Wasm(_) => {
                        "WebAssembly does not produce native machine code"
                    }
                }),
                Err(diagnostic) => StageValidationResult::Failed(diagnostic.to_string().into()),
            };
            rows.push(StageValidationRow {
                validator,
                target: Some(std::sync::Arc::from(target.target_name())),
                result,
            });
        }

        // Report compiler defects (`Failed`) before invocation errors (`Inapplicable`)
        // so an inapplicable named validator never masks a real correspondence failure.
        if rows
            .iter()
            .any(|row| matches!(row.result, StageValidationResult::Failed(_)))
        {
            return Err(NativeValidationError::Failed(rows));
        }
        for row in &rows {
            if self.named.contains(&row.validator)
                && let StageValidationResult::Inapplicable(reason) = row.result
            {
                return Err(NativeValidationError::Unavailable(
                    Diagnostic::error(format!(
                        "stage validator `{}` cannot run for target {}: {reason}",
                        row.validator.name(),
                        target.target_name()
                    ))
                    .with_refusal_kind(diagnostics::NativeRefusalKind::StageValidationFailed),
                ));
            }
        }
        Ok(rows)
    }
}

/// Failed correspondence is a compiler defect. An unavailable explicitly requested
/// check is an invocation error. Neither error releases the native image.
#[derive(Debug)]
pub enum NativeValidationError {
    Compilation(Vec<Diagnostic>),
    Unavailable(Diagnostic),
    Failed(Vec<StageValidationRow>),
}

impl NativeValidationError {
    pub fn into_diagnostics(self) -> Vec<Diagnostic> {
        match self {
            Self::Compilation(diagnostics) => diagnostics,
            Self::Unavailable(diagnostic) => vec![diagnostic],
            Self::Failed(rows) => rows
                .iter()
                .filter(|row| matches!(row.result, StageValidationResult::Failed(_)))
                .map(|row| {
                    Diagnostic::error(row.to_string())
                        .with_refusal_kind(diagnostics::NativeRefusalKind::StageValidationFailed)
                })
                .collect(),
        }
    }
}

impl From<Vec<Diagnostic>> for NativeValidationError {
    fn from(diagnostics: Vec<Diagnostic>) -> Self {
        Self::Compilation(diagnostics)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StageValidationResult {
    Passed,
    Failed(std::sync::Arc<str>),
    Inapplicable(&'static str),
}

/// One validator's result for one target.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StageValidationRow {
    pub validator: StageValidator,
    /// Absent for a portable Psi publication with no selected deployment.
    pub target: Option<std::sync::Arc<str>>,
    pub result: StageValidationResult,
}

impl std::fmt::Display for StageValidationRow {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "stage validator {} (", self.validator.name())?;
        if let Some(target) = &self.target {
            write!(formatter, "target {target}, ")?;
        }
        write!(formatter, "stage {}): ", self.validator.stage())?;
        match &self.result {
            StageValidationResult::Passed => write!(formatter, "passed"),
            StageValidationResult::Failed(reason) => write!(formatter, "failed: {reason}"),
            StageValidationResult::Inapplicable(reason) => {
                write!(formatter, "inapplicable: {reason}")
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Arc;

    fn emit_saved_linux_fixture_with_retained_inputs() -> (FinishedNativeImage, RetainedStageInputs)
    {
        let bytes = include_bytes!(
            "../tests/fixtures/physical_publication/positive/scalar_contract_route_exit/checked.psi"
        );
        let artifact = Arc::new(
            terminal_codec::CanonicalTerminalArtifact::from_bytes(bytes)
                .expect("decode saved scalar contract route fixture"),
        );
        let trust = psi_authorization::HostProducerTrust::accept("stage validator accounting test");
        let authorized =
            psi_authorization::authorize_terminal_artifact(Arc::clone(&artifact), Some(&trust))
                .expect("authorize saved fixture");
        let profile = target::TargetProfile::LinuxX64;
        let optimizations = Default::default();
        let program = crate::prepare_saved_program(
            authorized,
            crate::SavedProgramTarget {
                profile,
                installation: crate::TargetProviderInstallation::new(
                    artifact.manifest().identity(),
                    profile,
                    Default::default(),
                ),
                requested_boundaries: Vec::new(),
                application: Default::default(),
                optimizations: &optimizations,
                behavior_exclusions: &[],
                x86_features: target::X86FeatureSet::EMPTY,
                x86_scalar_fma_provider: None,
            },
        )
        .expect("prepare saved program");
        let timings = artifacts::compile_timings::CompileTimings::default();
        let clock = crate::driver::observations::NativeTimings::for_request(&timings);
        program
            .finish(&[], &mut Vec::new(), true, |terminal, request| {
                crate::driver::compile(&terminal, request, &clock)
            })
            .expect("compile saved program with retained stage inputs")
    }

    #[test]
    fn roster_registers_fact_transport_accounting_at_index_two() {
        assert_eq!(StageValidator::ROSTER.len(), 3);
        assert_eq!(
            StageValidator::ROSTER[2],
            StageValidator::FactTransportAccounting
        );
        assert_eq!(
            StageValidator::FactTransportAccounting.name(),
            "FactTransportAccounting"
        );
        assert_eq!(
            StageValidator::FactTransportAccounting.stage(),
            "semantic fact transport"
        );
        assert_eq!(
            StageValidator::from_exact_name("FactTransportAccounting"),
            Some(StageValidator::FactTransportAccounting)
        );
    }

    #[test]
    fn request_resolution_and_stages_not_produced_handle_fact_transport_accounting() {
        let named = StageValidatorRequest::from_exact_names(
            ["FactTransportAccounting", "FactTransportAccounting"],
            false,
        )
        .expect("exact name should resolve");
        assert!(!named.is_empty());
        assert!(!named.enumerates_every());

        let unavailable = named
            .stages_not_produced(&["linux_x86_64"], |_| "stops before native lowering")
            .expect_err("named validator on non-native output must fail as Unavailable");
        assert!(matches!(unavailable, NativeValidationError::Unavailable(_)));

        let every = StageValidatorRequest::from_exact_names([], true).expect("every request");
        let rows = every
            .stages_not_produced(&["linux_x86_64"], |_| "stops before native lowering")
            .expect("every-validator should report inapplicable rows");
        assert_eq!(rows.len(), 3);
        assert_eq!(rows[2].validator, StageValidator::FactTransportAccounting);
        assert_eq!(
            rows[2].result,
            StageValidationResult::Inapplicable("stops before native lowering")
        );
    }

    #[test]
    fn fact_transport_accounting_passes_bound_image_and_refuses_missing_or_mismatched_originals() {
        let (first_image, first_retained) = emit_saved_linux_fixture_with_retained_inputs();
        let (second_image, second_retained) = emit_saved_linux_fixture_with_retained_inputs();

        // Real bound image passes cross-stage FactTransportAccounting.
        assert!(
            StageValidator::FactTransportAccounting
                .check(&first_image, &first_retained)
                .expect("bound image must pass cross-stage FactTransportAccounting")
        );

        // Missing root retained originals fail closed with ReplayUnavailable (closes D2).
        let empty_retained = RetainedStageInputs::default();
        let missing_error = StageValidator::FactTransportAccounting
            .check(&first_image, &empty_retained)
            .expect_err("missing retained originals must fail closed");
        assert!(
            missing_error.to_string().contains("ReplayUnavailable"),
            "unexpected missing-originals diagnostic: {missing_error}"
        );
        assert_eq!(
            missing_error.refusal_kind,
            Some(diagnostics::RefusalKind::from(
                diagnostics::NativeRefusalKind::PublishedObjectInvalid
            ))
        );

        // Retained originals from a different object fail closed on object binding (closes D2).
        let mismatch_error = StageValidator::FactTransportAccounting
            .check(&first_image, &second_retained)
            .expect_err("retained originals from another object must fail closed");
        assert!(
            mismatch_error.to_string().contains("another object"),
            "unexpected object-mismatch diagnostic: {mismatch_error}"
        );
        assert_eq!(
            mismatch_error.refusal_kind,
            Some(diagnostics::RefusalKind::from(
                diagnostics::NativeRefusalKind::PublishedObjectInvalid
            ))
        );

        // Ensure second image also passes with its own originals.
        assert!(
            StageValidator::FactTransportAccounting
                .check(&second_image, &second_retained)
                .expect("second bound image must pass with its own retained originals")
        );
    }
}
