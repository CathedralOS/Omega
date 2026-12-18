// We construct, seal, and replay the Terminal/object/image join for direct
// native artifacts (`NativeArtifact`), dispatch requested image emission across
// authority-distinct targets (`RequestedNativeArtifact`: Direct, Dynamic-ELF,
// Wasm, Alpha, and RISC-V 64), and coordinate cohort emission (`CohortImageInput`).
//
// On ordinary emission (`NativeArtifact::from_emitted_parts`), we seal the
// emitted image and compute `NativeArtifactIdentity` in a single pass without
// re-deriving physical evidence. Receivers and explicit audits call `validate`
// or `physical_evidence`, which replay the direct image, verify mixed
// structural/scalar ABIs, D29 boundary-application coverage, and provider
// executions, and re-derive physical evidence directly from canonical Terminal
// bytes and emitted `.text`.

// We keep `NativeArtifact` (installable direct image) separate from
// `DynamicElfNativeArtifact`, `WasmNativeArtifact`, `AlphaTape`, and
// `Riscv64Executable` at the type level so non-installable or foreign-format
// outputs cannot slip into direct native installation paths. Physical evidence
// derivation stays outside the artifact identity preimage so emission never
// needs a second pass over the emitted bytes just to compute an identity.

// Submodules own format-specific artifacts (`alpha`, `dynamic_elf`, `riscv64`,
// `wasm`), the canonical identity preimage (`identity`), mixed structural/scalar
// ABI rejoining (`mixed_structural_scalar`), and provider-execution replay
// (`provider_execution`). Unit tests live in `tests.rs` and
// `mixed_structural_scalar/tests.rs`.

use ::boundary_applications::TerminalBoundaryApplicationCoverage;
use build_providers::selections::{
    SelectedExternalRequirementApplication, SelectedProviderPlanFacts,
};
use diagnostics::Diagnostic;
use image_emission::{ExecutableImageEmissionRequest, RequestedExecutableImage};
use provider_admission::AdmittedNativeProviders;
use provider_admission::ProviderExecutionEvidence;
use terminal_authority_receipts::{
    TerminalAuthorityClosureReviewReceipt, TerminalAuthorityPermissionPolicyIdentity,
    TerminalAuthorityPolicyIdentity,
};
use terminal_psi::{TerminalIdentityTable, TerminalModule};

mod alpha;
mod dynamic_elf;
mod identity;
mod mixed_structural_scalar;
pub(crate) mod provider_execution;
mod riscv64;
#[cfg(test)]
mod tests;
mod wasm;

pub use alpha::{AlphaTape, AlphaTapeIdentity};
pub use riscv64::{Riscv64Executable, Riscv64ExecutableIdentity};

pub use crate::physical::NativePhysicalEvidenceDerivation;
use crate::physical::{
    self, ValidatedOptimizedNativePhysicalEvidenceScope, derive_physical_evidence,
};
use crate::publication::publication_digest;
pub use dynamic_elf::{
    DynamicElfNativeArtifact, DynamicElfNativeArtifactIdentity, RetainedDynamicElfArtifact,
};
use identity::{
    NativeArtifactIdentityFields, derive_native_artifact_identity, foreign_call_custody_digest,
};
pub use wasm::{
    RetainedWasmArtifact, WasmArtifactInput, WasmNativeArtifact, WasmNativeArtifactIdentity,
};

const CUSTODY_IDENTITY_DOMAIN: &[u8] = b"omega.native-artifact.d29-custody.blake3.v3\0";

#[derive(Debug)]
pub enum NativeArtifactValidationError {
    Invariant(&'static str),
    ImageReplay(Diagnostic),
}

impl From<&'static str> for NativeArtifactValidationError {
    fn from(reason: &'static str) -> Self {
        Self::Invariant(reason)
    }
}

impl std::fmt::Display for NativeArtifactValidationError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Invariant(reason) => f.write_str(reason),
            Self::ImageReplay(diagnostic) => {
                write!(f, "native artifact image replay: {}", diagnostic.message)
            }
        }
    }
}

impl std::error::Error for NativeArtifactValidationError {}

impl From<NativeArtifactValidationError> for String {
    fn from(error: NativeArtifactValidationError) -> Self {
        error.to_string()
    }
}

impl NativeArtifactValidationError {
    pub fn into_diagnostic(self) -> Diagnostic {
        match self {
            Self::ImageReplay(diagnostic) => diagnostic,
            Self::Invariant(reason) => Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::NativeRefusalKind::ObjectPublicationFailed),
        }
    }
}

pub(super) fn validate_boundary_application_coverage(
    module: &terminal_psi::TerminalModule,
    terminal: terminal_psi::TerminalPsiIdentity,
    coverage: Option<&TerminalBoundaryApplicationCoverage>,
    physical_evidence_scope: &NativePhysicalEvidenceScope,
    execution_scope: Option<&native_execution_reach::ExecutionReach>,
) -> Result<(), &'static str> {
    // A native execution scope limits which calls need selected rows.
    // Without one, check the full module instead of treating it as empty.
    let expected = execution_scope
        .map(|scope| module.boundary_application_demands_for_machines(scope.machines()))
        .transpose()?;
    let demands = expected
        .as_deref()
        .unwrap_or(&module.interfaces.boundary_application_demands);
    let Some(coverage) = coverage else {
        if !demands.is_empty() || physical_evidence_scope.requires_boundary_application_coverage() {
            return Err(
                "native artifact claims an exact empty D29 scope without retained coverage",
            );
        }
        return Ok(());
    };
    coverage.validate_for_terminal(terminal)?;
    if coverage.demands().rows() != demands {
        return Err("native boundary coverage does not match canonical executable demands");
    }
    let references = coverage.references();
    match references.len() {
        0 => {}
        1 => {
            let target = references[0].terminal_operation();
            let matching_operations = module
                .operations()
                .filter(|operation| operation.id == target)
                .take(2)
                .count();
            if matching_operations != 1 {
                return Err(
                    "native artifact boundary application does not rejoin one Terminal operation",
                );
            }
        }
        _ => {
            let mut targets: Vec<_> = references
                .iter()
                .map(|reference| reference.terminal_operation())
                .collect();
            targets.sort_unstable();
            targets.dedup();
            let mut counts = vec![0u8; targets.len()];
            for operation in module.operations() {
                if let Ok(index) = targets.binary_search(&operation.id) {
                    counts[index] = counts[index].saturating_add(1);
                    if counts[index] > 1 {
                        return Err(
                            "native artifact boundary application does not rejoin one Terminal operation",
                        );
                    }
                }
            }
            if counts.into_iter().any(|count| count != 1) {
                return Err(
                    "native artifact boundary application does not rejoin one Terminal operation",
                );
            }
        }
    }
    Ok(())
}

pub(crate) fn boundary_application_coverage_identity(
    coverage: Option<&TerminalBoundaryApplicationCoverage>,
) -> Option<[u8; 32]> {
    let coverage = coverage?;
    let mut digest = crate::digest_encoder::DomainDigestEncoder::new(CUSTODY_IDENTITY_DOMAIN);
    digest.len(coverage.references().len());
    for reference in coverage.references() {
        digest.raw(&reference.terminal().vocabulary_marker.get().to_le_bytes());
        digest.raw(reference.terminal().program_fingerprint.as_bytes());
        digest.raw(&reference.terminal_operation().get().to_le_bytes());
        digest.raw(reference.coverage().as_bytes());
    }
    let applications = coverage.opaque_applications();
    digest.len(applications.rows().len());
    for application in applications.rows() {
        digest.raw(&application.requirement_identity.0.to_le_bytes());
        digest.string(&application.abi.requirement_identity);
        digest.string(&application.abi.declaring_application);
        digest.len(application.abi.operands.len());
        for operand in &application.abi.operands {
            digest.raw(&operand.ordinal.to_le_bytes());
            digest.byte(operand.kind as u8);
            digest.string(&operand.identity);
        }
        digest.raw(&application.shape_root.to_le_bytes());
        digest.raw(&application.application_report_fingerprint.to_le_bytes());
        digest.raw(&application.selected_application_commitment);
    }
    Some(digest.finish())
}

#[derive(Debug)]
#[must_use = "requested native realization retains its authority-distinct image custody"]
pub enum RequestedNativeArtifact {
    Direct(NativeArtifact),
    DynamicElf(DynamicElfNativeArtifact),
    Wasm(WasmNativeArtifact),
    Alpha(AlphaTape),
    Riscv64(Riscv64Executable),
}

/// The emitted image paired with runtime provisions for the same program and components.
pub struct FinishedNativeImage {
    artifact: RequestedNativeArtifact,
    runtime: Option<crate::TerminalRuntimeProvisions>,
}

impl FinishedNativeImage {
    pub fn from_alpha(tape: AlphaTape, runtime: Option<crate::TerminalRuntimeProvisions>) -> Self {
        Self {
            artifact: RequestedNativeArtifact::Alpha(tape),
            runtime,
        }
    }

    pub fn from_wasm(
        artifact: WasmNativeArtifact,
        runtime: Option<crate::TerminalRuntimeProvisions>,
    ) -> Self {
        Self {
            artifact: RequestedNativeArtifact::Wasm(artifact),
            runtime,
        }
    }

    pub fn parts(
        &self,
    ) -> (
        &RequestedNativeArtifact,
        Option<&crate::TerminalRuntimeProvisions>,
    ) {
        (&self.artifact, self.runtime.as_ref())
    }

    pub fn emitted_byte_count(&self) -> u64 {
        match &self.artifact {
            RequestedNativeArtifact::Direct(artifact) => {
                artifact.image().output().bytes.len() as u64
            }
            RequestedNativeArtifact::DynamicElf(artifact) => {
                artifact.image().output().bytes.len() as u64
            }
            RequestedNativeArtifact::Wasm(artifact) => artifact.wasm_bytes().len() as u64,
            RequestedNativeArtifact::Alpha(tape) => tape.bytes().len() as u64,
            RequestedNativeArtifact::Riscv64(executable) => executable.bytes().len() as u64,
        }
    }

    pub fn into_parts(
        self,
    ) -> (
        RequestedNativeArtifact,
        Option<crate::TerminalRuntimeProvisions>,
    ) {
        (self.artifact, self.runtime)
    }
}

/// Pairs the root object with its accepted runtime requirements.
pub struct ProgramImageInput {
    pub components: Vec<std::sync::Arc<crate::NativeComponentProduct>>,
    pub terminal: std::sync::Arc<terminal_codec::CanonicalTerminalArtifact>,
    pub published: crate::PublishedFragmentObject,
    pub image: ExecutableImageEmissionRequest,
    pub providers: NativeImageProviders,
    pub coverage: Option<TerminalBoundaryApplicationCoverage>,
    pub physical_originals: crate::NativePhysicalOriginals,
}

impl ProgramImageInput {
    pub fn emit(self) -> Result<FinishedNativeImage, Vec<Diagnostic>> {
        let crate::PublishedFragmentObject { object, runtime } = self.published;
        if runtime.as_ref().is_some_and(|plan| {
            !plan.matches_image(
                &self.terminal,
                self.providers.entry,
                self.providers.profile,
                self.providers.selected_provider_closure_digest.as_bytes(),
            )
        }) {
            return Err(crate::native_artifact_error(
                "runtime provisions",
                "runtime admission differs from the image manifest, native entry, target or provider selection",
            ));
        }
        let runtime = match runtime {
            Some(plan) => Some(
                crate::TerminalRuntimeProvisions::from_plan(
                    plan.map_adapters(crate::emit_runtime_adapter),
                )
                .with_component_products(self.components)
                .map_err(|why| crate::native_artifact_error("runtime component roster", why))?,
            ),
            None if self.components.is_empty() => None,
            None => {
                return Err(crate::native_artifact_error(
                    "runtime component roster",
                    "component products have no receiving runtime",
                ));
            }
        };
        crate::TerminalRuntimeProvisions::validate_root_object(&object, runtime.as_ref())
            .map_err(|reason| crate::native_artifact_error("runtime provisions", reason))?;
        let artifact = RequestedNativeArtifact::emit_admitted(
            self.terminal,
            object,
            self.image,
            self.providers,
            self.coverage,
            self.physical_originals,
        )?;
        Ok(FinishedNativeImage { artifact, runtime })
    }
}

pub struct CohortImageInput {
    pub components: Vec<std::sync::Arc<crate::NativeComponentProduct>>,
    pub terminal: std::sync::Arc<terminal_codec::CanonicalTerminalArtifact>,
    pub published: crate::CohortFragmentObject,
    pub image: ExecutableImageEmissionRequest,
    pub elf_interpreter: Option<target::NormalizedElfInterpreterPlan>,
    pub providers: NativeImageProviders,
    pub coverage: Option<TerminalBoundaryApplicationCoverage>,
    pub physical_originals: crate::NativePhysicalOriginals,
}

impl CohortImageInput {
    pub fn emit_cohort(
        self,
        entries: Vec<(
            semantic_vocabulary::MachineId,
            Option<image_emission::EncodedHostedProgramEntry>,
        )>,
        mut on_entry: impl FnMut(usize, FinishedNativeImage) -> Result<(), Vec<Diagnostic>>,
    ) -> Result<
        (
            std::sync::Arc<terminal_codec::CanonicalTerminalArtifact>,
            Option<crate::TerminalRuntimeProvisions>,
        ),
        Vec<Diagnostic>,
    > {
        let crate::CohortFragmentObject {
            base_object,
            runtime,
        } = self.published;
        if runtime.as_ref().is_some_and(|plan| {
            !plan.matches_image(
                &self.terminal,
                self.providers.entry,
                self.providers.profile,
                self.providers.selected_provider_closure_digest.as_bytes(),
            )
        }) {
            return Err(crate::native_artifact_error(
                "runtime provisions",
                "runtime admission differs from the image manifest, native entry, target or provider selection",
            ));
        }
        let runtime = match runtime {
            Some(plan) => Some(
                crate::TerminalRuntimeProvisions::from_plan(
                    plan.map_adapters(crate::emit_runtime_adapter),
                )
                .with_component_products(self.components)
                .map_err(|why| crate::native_artifact_error("runtime component roster", why))?,
            ),
            None if self.components.is_empty() => None,
            None => {
                return Err(crate::native_artifact_error(
                    "runtime component roster",
                    "component products have no receiving runtime",
                ));
            }
        };
        crate::TerminalRuntimeProvisions::validate_root_object(&base_object, runtime.as_ref())
            .map_err(|reason| crate::native_artifact_error("runtime provisions", reason))?;
        let target = self.providers.profile.native_target();
        if self.terminal.view().identity() != self.providers.psi
            || base_object.psi() != self.providers.psi
            || base_object.target() != target
            || base_object
                .profile()
                .is_some_and(|profile| profile != self.providers.profile)
        {
            return Err(crate::native_artifact_error(
                "native image providers",
                "provider admission differs from the published program, entry or target",
            ));
        }
        if base_object
            .emission_facts()
            .admission
            .entry_facts()
            .selected_provider_closure
            != Some(*self.providers.selected_provider_closure_digest.as_bytes())
        {
            return Err(crate::native_artifact_error(
                "native image providers",
                "published object and provider admission name different selections",
            ));
        }
        let coverage = self.coverage.as_ref().ok_or_else(|| {
            crate::native_artifact_error(
                "physical publication",
                "missing boundary-application coverage",
            )
        })?;
        let physical_evidence_scope =
            NativePhysicalEvidenceScope::from_fragment_publication(coverage, &base_object)
                .map_err(|reason| crate::native_artifact_error("physical publication", reason))?;

        let worker_count = worker_budget::current_workers().max(1);
        if entries.len() >= 2 && worker_count > 1 {
            use worker_budget::prelude::*;
            let emit_one = |index: usize,
                            entry_id: semantic_vocabulary::MachineId,
                            hosted_entry: Option<image_emission::EncodedHostedProgramEntry>|
             -> Result<(usize, FinishedNativeImage), Vec<Diagnostic>> {
                let mut object = base_object.clone();
                object
                    .select_hosted_cohort_entry(entry_id)
                    .map_err(|error| vec![error])?;
                if let Some(hosted) = hosted_entry {
                    image_emission::bind_hosted_program_entry(&mut object, hosted)
                        .map_err(|error| vec![error])?;
                }
                let settled_request = object
                    .settle_elf_loader(self.image.clone(), self.elf_interpreter.as_ref())
                    .map_err(|error| vec![error.diagnostic().clone()])?;
                let emitted = image_emission::emit_executable_image(&object, settled_request)
                    .map_err(|error| vec![error.diagnostic().clone()])?;
                let parts = NativeArtifactParts {
                    target,
                    psi_artifact: std::sync::Arc::clone(&self.terminal),
                    object,
                    image: (),
                    selected_provider_closure_report_identity: self
                        .providers
                        .selected_provider_closure_report_identity,
                    selected_provider_closure_digest: self
                        .providers
                        .selected_provider_closure_digest,
                    selected_provider_plans: self.providers.selected_provider_plans.clone(),
                    native_bindings: self.providers.native_bindings.clone(),
                    native_calling: self.providers.native_calling.clone(),
                    provider_executions: self.providers.provider_executions.clone(),
                    terminal_authority_policy_identity: self
                        .providers
                        .terminal_authority_policy_identity,
                    terminal_authority_permission_policy_identity: self
                        .providers
                        .terminal_authority_permission_policy_identity,
                    terminal_authority_closure_review: self
                        .providers
                        .terminal_authority_closure_review
                        .clone(),
                    behavior_exclusion_receipt: self.providers.behavior_exclusion_receipt.clone(),
                    boundary_application_coverage: self.coverage.clone(),
                    physical_evidence_scope: physical_evidence_scope.clone(),
                    physical_originals: self.physical_originals.clone(),
                };
                let artifact = match emitted {
                    RequestedExecutableImage::Direct(image) => {
                        let parts = parts.with_image(image);
                        image_emission::validate_direct_executable_image(
                            &parts.object,
                            &parts.image,
                        )
                        .map_err(|error| vec![error])?;
                        NativeArtifact::from_emitted_parts(parts)
                            .map(RequestedNativeArtifact::Direct)
                            .map_err(|error| {
                                vec![
                                    Diagnostic::error(format!(
                                        "native artifact publication failed: {error}"
                                    ))
                                    .with_refusal_kind(
                                        diagnostics::NativeRefusalKind::ObjectPublicationFailed,
                                    ),
                                ]
                            })?
                    }
                    RequestedExecutableImage::DynamicElf(image) => {
                        RequestedNativeArtifact::DynamicElf(
                            DynamicElfNativeArtifact::from_emitted_parts(parts.with_image(image)),
                        )
                    }
                };
                Ok((
                    index,
                    FinishedNativeImage {
                        artifact,
                        runtime: None,
                    },
                ))
            };
            let mut remaining: Vec<_> = entries.into_iter().enumerate().collect();
            let mut offset = 0usize;
            while offset < remaining.len() {
                let end = (offset + worker_count).min(remaining.len());
                let chunk: Vec<_> = remaining[offset..end]
                    .iter_mut()
                    .map(|(idx, pair)| (*idx, pair.0, pair.1.take()))
                    .collect();
                offset = end;
                let emitted_chunk = chunk
                    .into_par_iter()
                    .map(|(index, entry_id, hosted_entry)| emit_one(index, entry_id, hosted_entry))
                    .collect::<Result<Vec<_>, Vec<Diagnostic>>>()?;
                for (index, finished) in emitted_chunk {
                    on_entry(index, finished)?;
                }
            }
            return Ok((self.terminal, runtime));
        }

        let last_index = entries.len().saturating_sub(1);
        let mut base_object = Some(base_object);
        let mut coverage = self.coverage;
        let mut physical_originals = Some(self.physical_originals);
        let mut selected_provider_plans = Some(self.providers.selected_provider_plans);
        let mut native_bindings = Some(self.providers.native_bindings);
        let mut native_calling = Some(self.providers.native_calling);
        let mut provider_executions = Some(self.providers.provider_executions);
        let mut terminal_authority_closure_review =
            Some(self.providers.terminal_authority_closure_review);
        let mut behavior_exclusion_receipt = self.providers.behavior_exclusion_receipt;
        let mut physical_evidence_scope = Some(physical_evidence_scope);
        // Move owned fields on the final iteration instead of cloning them one last time.
        for (index, (entry_id, hosted_entry)) in entries.into_iter().enumerate() {
            let is_last = index == last_index;
            let mut object = if is_last {
                base_object
                    .take()
                    .expect("last iteration takes base object")
            } else {
                base_object
                    .as_ref()
                    .expect("base object present before last iteration")
                    .clone()
            };
            object
                .select_hosted_cohort_entry(entry_id)
                .map_err(|error| vec![error])?;
            if let Some(hosted) = hosted_entry {
                image_emission::bind_hosted_program_entry(&mut object, hosted)
                    .map_err(|error| vec![error])?;
            }
            let settled_request = object
                .settle_elf_loader(self.image.clone(), self.elf_interpreter.as_ref())
                .map_err(|error| vec![error.diagnostic().clone()])?;
            let emitted = image_emission::emit_executable_image(&object, settled_request)
                .map_err(|error| vec![error.diagnostic().clone()])?;
            let parts = NativeArtifactParts {
                target,
                psi_artifact: std::sync::Arc::clone(&self.terminal),
                object,
                image: (),
                selected_provider_closure_report_identity: self
                    .providers
                    .selected_provider_closure_report_identity,
                selected_provider_closure_digest: self.providers.selected_provider_closure_digest,
                selected_provider_plans: if is_last {
                    selected_provider_plans.take().unwrap()
                } else {
                    selected_provider_plans.as_ref().unwrap().clone()
                },
                native_bindings: if is_last {
                    native_bindings.take().unwrap()
                } else {
                    native_bindings.as_ref().unwrap().clone()
                },
                native_calling: if is_last {
                    native_calling.take().unwrap()
                } else {
                    native_calling.as_ref().unwrap().clone()
                },
                provider_executions: if is_last {
                    provider_executions.take().unwrap()
                } else {
                    provider_executions.as_ref().unwrap().clone()
                },
                terminal_authority_policy_identity: self
                    .providers
                    .terminal_authority_policy_identity,
                terminal_authority_permission_policy_identity: self
                    .providers
                    .terminal_authority_permission_policy_identity,
                terminal_authority_closure_review: if is_last {
                    terminal_authority_closure_review.take().unwrap()
                } else {
                    terminal_authority_closure_review.as_ref().unwrap().clone()
                },
                behavior_exclusion_receipt: if is_last {
                    behavior_exclusion_receipt.take()
                } else {
                    behavior_exclusion_receipt.clone()
                },
                boundary_application_coverage: if is_last {
                    coverage.take()
                } else {
                    coverage.clone()
                },
                physical_evidence_scope: if is_last {
                    physical_evidence_scope.take().unwrap()
                } else {
                    physical_evidence_scope.as_ref().unwrap().clone()
                },
                physical_originals: if is_last {
                    physical_originals.take().unwrap()
                } else {
                    physical_originals.as_ref().unwrap().clone()
                },
            };
            let artifact = match emitted {
                RequestedExecutableImage::Direct(image) => {
                    let parts = parts.with_image(image);
                    image_emission::validate_direct_executable_image(&parts.object, &parts.image)
                        .map_err(|error| vec![error])?;
                    NativeArtifact::from_emitted_parts(parts)
                        .map(RequestedNativeArtifact::Direct)
                        .map_err(|error| {
                            vec![
                                Diagnostic::error(format!(
                                    "native artifact publication failed: {error}"
                                ))
                                .with_refusal_kind(
                                    diagnostics::NativeRefusalKind::ObjectPublicationFailed,
                                ),
                            ]
                        })?
                }
                RequestedExecutableImage::DynamicElf(image) => RequestedNativeArtifact::DynamicElf(
                    DynamicElfNativeArtifact::from_emitted_parts(parts.with_image(image)),
                ),
            };
            on_entry(
                index,
                FinishedNativeImage {
                    artifact,
                    runtime: None,
                },
            )?;
        }
        Ok((self.terminal, runtime))
    }
}

/// Provider records published with an accepted root. Image emission consumes
/// them after native planning finishes resolving providers.
pub struct NativeImageProviders {
    psi: terminal_psi::TerminalPsiIdentity,
    entry: semantic_vocabulary::MachineId,
    profile: target::TargetProfile,
    selected_provider_closure_report_identity: u64,
    selected_provider_closure_digest: NativeSelectedProviderClosureDigest,
    selected_provider_plans: Vec<NativeSelectedProviderPlan>,
    provider_executions: Vec<NativeProviderExecution>,
    native_bindings: native_binding_admission::RetainedNativeBindings,
    native_calling: Vec<calling_conventions::BoundaryCallingApplication>,
    terminal_authority_policy_identity: TerminalAuthorityPolicyIdentity,
    terminal_authority_permission_policy_identity:
        Option<TerminalAuthorityPermissionPolicyIdentity>,
    terminal_authority_closure_review: TerminalAuthorityClosureReviewReceipt,
    behavior_exclusion_receipt: Option<native_behavior_exclusions::BehaviorExclusionReceipt>,
}

impl NativeImageProviders {
    pub fn from_admission(
        providers: AdmittedNativeProviders<'_>,
        selected: &SelectedProviderPlanFacts,
    ) -> Result<Self, Vec<Diagnostic>> {
        let psi = providers.callable_authority().subject();
        let entry = providers.callable_authority().entry();
        let context = providers.program_provider_context();
        let profile = context.profile();
        context
            .require(psi, profile, selected)
            .map_err(|reason| crate::native_artifact_error("native image providers", reason))?;
        let native_bindings = providers.native_bindings().clone();
        let native_calling = providers.native_calling().to_vec();
        let terminal_authority_closure_review =
            providers.terminal_authority_closure_review().clone();
        Ok(Self {
            psi,
            entry,
            profile,
            selected_provider_closure_report_identity: selected.compatibility_report_identity(),
            selected_provider_closure_digest: NativeSelectedProviderClosureDigest::from_digest(
                *selected.identity_digest().as_bytes(),
            ),
            selected_provider_plans: NativeSelectedProviderPlan::project_selection(selected),
            native_bindings,
            native_calling,
            provider_executions: providers
                .executions
                .into_iter()
                .map(NativeProviderExecution::from_evidence)
                .collect(),
            terminal_authority_policy_identity: providers.terminal_authority_policy_identity,
            terminal_authority_permission_policy_identity: providers
                .terminal_authority_permission_policy_identity,
            terminal_authority_closure_review,
            behavior_exclusion_receipt: None,
        })
    }

    pub fn with_behavior_exclusion_receipt(
        mut self,
        receipt: native_behavior_exclusions::BehaviorExclusionReceipt,
    ) -> Self {
        self.behavior_exclusion_receipt = Some(receipt);
        self
    }
}

impl RequestedNativeArtifact {
    fn emit_admitted(
        terminal: std::sync::Arc<terminal_codec::CanonicalTerminalArtifact>,
        object: image_emission::ObjectArtifact,
        image: ExecutableImageEmissionRequest,
        providers: NativeImageProviders,
        boundary_application_coverage: Option<TerminalBoundaryApplicationCoverage>,
        physical_originals: crate::NativePhysicalOriginals,
    ) -> Result<Self, Vec<Diagnostic>> {
        let target = providers.profile.native_target();
        if terminal.view().identity() != providers.psi
            || object.psi() != providers.psi
            || object.entry() != providers.entry
            || object.target() != target
            || object
                .profile()
                .is_some_and(|profile| profile != providers.profile)
        {
            return Err(crate::native_artifact_error(
                "native image providers",
                "provider admission differs from the published program, entry or target",
            ));
        }
        if object
            .emission_facts()
            .admission
            .entry_facts()
            .selected_provider_closure
            != Some(*providers.selected_provider_closure_digest.as_bytes())
        {
            return Err(crate::native_artifact_error(
                "native image providers",
                "published object and provider admission name different selections",
            ));
        }
        let coverage = boundary_application_coverage.as_ref().ok_or_else(|| {
            crate::native_artifact_error(
                "physical publication",
                "missing boundary-application coverage",
            )
        })?;
        let physical_evidence_scope =
            NativePhysicalEvidenceScope::from_fragment_publication(coverage, &object)
                .map_err(|reason| crate::native_artifact_error("physical publication", reason))?;
        Self::emit(NativeArtifactParts {
            target,
            psi_artifact: terminal,
            object,
            image,
            selected_provider_closure_report_identity: providers
                .selected_provider_closure_report_identity,
            selected_provider_closure_digest: providers.selected_provider_closure_digest,
            selected_provider_plans: providers.selected_provider_plans,
            native_bindings: providers.native_bindings,
            native_calling: providers.native_calling,
            provider_executions: providers.provider_executions,
            terminal_authority_policy_identity: providers.terminal_authority_policy_identity,
            terminal_authority_permission_policy_identity: providers
                .terminal_authority_permission_policy_identity,
            terminal_authority_closure_review: providers.terminal_authority_closure_review,
            behavior_exclusion_receipt: providers.behavior_exclusion_receipt,
            boundary_application_coverage,
            physical_evidence_scope,
            physical_originals,
        })
    }

    fn emit(
        parts: NativeArtifactParts<ExecutableImageEmissionRequest>,
    ) -> Result<Self, Vec<Diagnostic>> {
        let (parts, request) = parts.take_image();
        let image = image_emission::emit_executable_image(&parts.object, request)
            .map_err(|error| vec![error.diagnostic().clone()])?;
        match image {
            RequestedExecutableImage::Direct(image) => {
                NativeArtifact::from_emitted_parts(parts.with_image(image))
                    .map(Self::Direct)
                    .map_err(|error| {
                        vec![
                            Diagnostic::error(format!(
                                "native artifact publication failed: {error}"
                            ))
                            .with_refusal_kind(
                                diagnostics::NativeRefusalKind::ObjectPublicationFailed,
                            ),
                        ]
                    })
            }
            RequestedExecutableImage::DynamicElf(image) => Ok(Self::DynamicElf(
                DynamicElfNativeArtifact::from_emitted_parts(parts.with_image(image)),
            )),
        }
    }
}

#[derive(Debug)]
#[must_use = "a native artifact owns the canonical semantic and target artifact join"]
pub struct NativeArtifact(RetainedNativeArtifact);

/// Sealed image with read-only inspection methods. Audits derive physical
/// evidence on demand from these parts so emission and identity need one pass.
#[derive(Debug)]
pub struct RetainedNativeArtifact {
    parts: NativeArtifactParts,
    identity: NativeArtifactIdentity,
}

/// Inputs for one native build plus its emitted image or emission request.
#[derive(Debug)]
pub struct NativeArtifactParts<Image = image_emission::ExecutableImage> {
    pub target: target::NativeTarget,
    pub psi_artifact: std::sync::Arc<terminal_codec::CanonicalTerminalArtifact>,
    pub object: image_emission::ObjectArtifact,
    pub image: Image, // Parameterized so the same carrier moves from `ExecutableImageEmissionRequest` to emitted `ExecutableImage` / `RequestedDynamicElfImage`.
    pub selected_provider_closure_report_identity: u64, // Non-zero report identity for the selected provider closure.
    pub selected_provider_closure_digest: NativeSelectedProviderClosureDigest,
    pub selected_provider_plans: Vec<NativeSelectedProviderPlan>, // Sorted strictly by `report_identity` with deduplicated `requirement_identities`.
    pub provider_executions: Vec<NativeProviderExecution>, // Canonical order by `(requirement_identity, plan_report_identity, exec_report_identity)`.
    pub native_bindings: native_binding_admission::RetainedNativeBindings,
    pub native_calling: Vec<calling_conventions::BoundaryCallingApplication>,
    pub terminal_authority_policy_identity: TerminalAuthorityPolicyIdentity,
    pub terminal_authority_permission_policy_identity:
        Option<TerminalAuthorityPermissionPolicyIdentity>,
    pub terminal_authority_closure_review: TerminalAuthorityClosureReviewReceipt,
    pub behavior_exclusion_receipt: Option<native_behavior_exclusions::BehaviorExclusionReceipt>,
    pub boundary_application_coverage: Option<TerminalBoundaryApplicationCoverage>,
    pub physical_evidence_scope: NativePhysicalEvidenceScope,
    pub physical_originals: crate::NativePhysicalOriginals,
}

impl<Image> NativeArtifactParts<Image> {
    fn take_image(self) -> (NativeArtifactParts<()>, Image) {
        let image = self.image;
        (
            NativeArtifactParts {
                target: self.target,
                psi_artifact: self.psi_artifact,
                object: self.object,
                image: (),
                selected_provider_closure_report_identity: self
                    .selected_provider_closure_report_identity,
                selected_provider_closure_digest: self.selected_provider_closure_digest,
                selected_provider_plans: self.selected_provider_plans,
                provider_executions: self.provider_executions,
                native_bindings: self.native_bindings,
                native_calling: self.native_calling,
                terminal_authority_policy_identity: self.terminal_authority_policy_identity,
                terminal_authority_permission_policy_identity: self
                    .terminal_authority_permission_policy_identity,
                terminal_authority_closure_review: self.terminal_authority_closure_review,
                behavior_exclusion_receipt: self.behavior_exclusion_receipt,
                boundary_application_coverage: self.boundary_application_coverage,
                physical_evidence_scope: self.physical_evidence_scope,
                physical_originals: self.physical_originals,
            },
            image,
        )
    }

    fn with_image<EmittedImage>(self, image: EmittedImage) -> NativeArtifactParts<EmittedImage> {
        NativeArtifactParts {
            target: self.target,
            psi_artifact: self.psi_artifact,
            object: self.object,
            image,
            selected_provider_closure_report_identity: self
                .selected_provider_closure_report_identity,
            selected_provider_closure_digest: self.selected_provider_closure_digest,
            selected_provider_plans: self.selected_provider_plans,
            provider_executions: self.provider_executions,
            native_bindings: self.native_bindings,
            native_calling: self.native_calling,
            terminal_authority_policy_identity: self.terminal_authority_policy_identity,
            terminal_authority_permission_policy_identity: self
                .terminal_authority_permission_policy_identity,
            terminal_authority_closure_review: self.terminal_authority_closure_review,
            behavior_exclusion_receipt: self.behavior_exclusion_receipt,
            boundary_application_coverage: self.boundary_application_coverage,
            physical_evidence_scope: self.physical_evidence_scope,
            physical_originals: self.physical_originals,
        }
    }

    /// Verifies the object against its Terminal Psi module: structural scalars,
    /// boundary coverage, fused multiply-add uses, and the entry point.
    fn validate_terminal_module(&self) -> Result<(), &'static str> {
        let module = self.psi_artifact.semantic_module();
        mixed_structural_scalar::validate(module, &self.object)?;
        let execution_scope = self.object.native_execution_scope(
            self.psi_artifact.view().identity(),
            *self.selected_provider_closure_digest.as_bytes(),
        )?;
        validate_boundary_application_coverage(
            module,
            self.psi_artifact.manifest().semantic(),
            self.boundary_application_coverage.as_ref(),
            &self.physical_evidence_scope,
            execution_scope,
        )?;
        validate_ieee_float_fma_occurrences(module, execution_scope)?;
        self.object
            .validate_terminal_entry(self.psi_artifact.view().identity())
    }

    fn terminal_authority_closure_matches(&self) -> bool {
        self.terminal_authority_closure_review
            .terminal_artifact_identity()
            == *self.psi_artifact.manifest().identity().as_bytes()
            && self.terminal_authority_closure_review.target() == self.target
            && self
                .terminal_authority_closure_review
                .selected_provider_closure()
                .as_bytes()
                == self.selected_provider_closure_digest.as_bytes()
            && self.terminal_authority_closure_review.physical_policy()
                == self.terminal_authority_policy_identity
            && self.terminal_authority_closure_review.permission_policy()
                == self.terminal_authority_permission_policy_identity
    }

    fn identity_fields<'a>(
        &'a self,
        output: &'a image::EmittedImageOutput,
        final_image_symbol_digest: [u8; 32],
        foreign_calls: &[image_emission::ObjectForeignCall],
        image_subsystem: Option<u16>,
    ) -> NativeArtifactIdentityFields<'a> {
        NativeArtifactIdentityFields {
            installation_assumptions: self.object.installation_environment_assumptions(),
            physical_entry_requirements: self
                .object
                .physical_entry_binding()
                .map(|binding| binding.requirements()),
            terminal_artifact_identity: *self.psi_artifact.manifest().identity().as_bytes(),
            target: self.target,
            object_text_bytes: self.object.text_bytes(),
            image_bytes: &output.bytes,
            final_text_bytes: &output.final_text_bytes,
            image_subsystem,
            output_file_name: &output.file_name,
            output_format: &output.format,
            output_counts: [
                output.text_bytes,
                output.data_bytes,
                output.bss_bytes,
                output.symbols,
                output.relocations,
                output.final_image_symbols,
                output.final_image_imports,
                output.final_image_relocations,
            ],
            callback_placement_identity_report_fingerprint: output
                .callback_placement_identity_report_fingerprint,
            final_image_symbol_digest,
            executable_region_inventory_digest: *output
                .executable_regions
                .inventory_digest
                .as_bytes(),
            executable_region_inventory_report_fingerprint: output
                .executable_regions
                .inventory_report_fingerprint,
            selected_provider_closure_digest: *self.selected_provider_closure_digest.as_bytes(),
            foreign_call_custody_digest: foreign_call_custody_digest(foreign_calls),
            selected_provider_plans: &self.selected_provider_plans,
            provider_executions: &self.provider_executions,
            native_supply_digest: native_supply_identity(
                &self.native_bindings,
                &self.native_calling,
            ),
            terminal_authority_policy_identity: self.terminal_authority_policy_identity,
            terminal_authority_permission_policy_identity: self
                .terminal_authority_permission_policy_identity,
            terminal_authority_closure_review_identity: self
                .terminal_authority_closure_review
                .identity(),
            boundary_application_coverage_identity: boundary_application_coverage_identity(
                self.boundary_application_coverage.as_ref(),
            ),
            physical_evidence_scope: &self.physical_evidence_scope,
        }
    }

    /// Re-derives physical evidence from the emitted bytes for receivers and
    /// audits; normal emission does not run this.
    fn audit_physical_evidence(
        &self,
        image_output: &image::EmittedImageOutput,
        final_image_symbol_digest: [u8; 32],
        seal_digests: bool,
    ) -> Result<NativePhysicalEvidenceDerivation, &'static str> {
        derive_physical_evidence(
            &self.physical_evidence_scope,
            self.psi_artifact.view().into(),
            self.target,
            &self.object,
            &image_output.final_text_bytes,
            final_image_symbol_digest,
            &self.selected_provider_plans,
            &self.provider_executions,
            &self.native_bindings,
            &self.native_calling,
            self.boundary_application_coverage.as_ref(),
            &self.physical_originals,
            seal_digests,
        )
    }
}

impl std::ops::Deref for NativeArtifact {
    type Target = RetainedNativeArtifact;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl NativeArtifact {
    /// Seals the emitted bytes directly. Ordinary builds publish without
    /// replaying checks or deriving physical evidence.
    pub fn from_emitted_parts(parts: NativeArtifactParts) -> Result<Self, &'static str> {
        if parts.image.foreign_calls() != parts.object.foreign_calls() {
            return Err("native artifact image differs from fragment foreign call custody");
        }
        Ok(Self::seal(parts))
    }

    pub fn from_replayed_parts(
        parts: NativeArtifactParts,
    ) -> Result<Self, NativeArtifactValidationError> {
        let artifact = Self::seal(parts);
        artifact.validate()?;
        Ok(artifact)
    }

    fn seal(parts: NativeArtifactParts) -> Self {
        let mut artifact = RetainedNativeArtifact {
            parts,
            identity: NativeArtifactIdentity([0; 32]),
        };
        artifact.identity = artifact.recomputed_identity();
        if let Some(receipt) = artifact.parts.behavior_exclusion_receipt.take() {
            let bound = if receipt.realization_identity().is_none() {
                receipt.with_realization_identity(*artifact.identity.as_bytes())
            } else {
                receipt
            };
            artifact.parts.behavior_exclusion_receipt = Some(bound);
        }
        Self(artifact)
    }

    pub fn into_retained(self) -> RetainedNativeArtifact {
        self.0
    }

    pub fn into_parts(self) -> NativeArtifactParts {
        self.0.parts
    }
}

impl RetainedNativeArtifact {
    pub fn validate(&self) -> Result<(), NativeArtifactValidationError> {
        let semantic = self.parts.psi_artifact.manifest().semantic();
        if self.parts.object.psi() != semantic || self.parts.image.psi() != semantic {
            return Err(
                "native artifact semantic identity disagrees with its object or image".into(),
            );
        }
        if self.parts.object.target() != self.parts.target
            || self.parts.image.target() != self.parts.target
        {
            return Err("native artifact target disagrees with its object or image".into());
        }
        if !self.parts.terminal_authority_closure_matches() {
            return Err("native artifact terminal-authority closure receipt drifted from its exact realization inputs".into());
        }
        if let Some(receipt) = self.parts.behavior_exclusion_receipt.as_ref()
            && (receipt.artifact_identity()
                != self.parts.psi_artifact.manifest().identity().as_bytes()
                || receipt.terminal_psi() != self.parts.psi_artifact.manifest().semantic()
                || receipt.selected_provider_closure()
                    != self.parts.selected_provider_closure_digest.as_bytes()
                || receipt.terminal_authority_closure_review()
                    != &self.parts.terminal_authority_closure_review.identity()
                || receipt.realization_identity() != Some(self.identity.as_bytes()))
        {
            return Err("native artifact behavior exclusion receipt drifted from its exact realization inputs".into());
        }
        image_emission::validate_direct_executable_image(&self.parts.object, &self.parts.image)
            .map_err(NativeArtifactValidationError::ImageReplay)?;
        let module = self.parts.psi_artifact.semantic_module();
        self.parts.validate_terminal_module()?;
        if self.parts.selected_provider_closure_report_identity == 0 {
            return Err(
                "native artifact selected provider closure has the reserved zero identity".into(),
            );
        }

        provider_execution::replay_provider_executions(
            module,
            self.parts.image.boundary_settlements(),
            self.parts.image.foreign_calls(),
            &self.parts.selected_provider_plans,
            &self.parts.provider_executions,
            &self.parts.native_bindings,
            &self.parts.native_calling,
        )
        .map_err(provider_execution::ProviderExecutionReplayError::direct_message)?;
        // Re-verify physical spans and custody against emitted bytes without
        // computing throwaway child/composition digests that validate discards.
        self.parts.audit_physical_evidence(
            self.parts.image.output(),
            *self.parts.image.final_image_symbol_digest().as_bytes(),
            false,
        )?;
        if self.identity != self.recomputed_identity() {
            return Err("native artifact identity disagrees with its retained authority".into());
        }
        Ok(())
    }

    fn recomputed_identity(&self) -> NativeArtifactIdentity {
        derive_native_artifact_identity(self.parts.identity_fields(
            self.parts.image.output(),
            *self.parts.image.final_image_symbol_digest().as_bytes(),
            self.parts.image.foreign_calls(),
            self.parts.image.subsystem(),
        ))
    }

    pub const fn target(&self) -> target::NativeTarget {
        self.parts.target
    }

    pub fn semantic_bytes(&self) -> &[u8] {
        self.parts.psi_artifact.semantic_bytes()
    }

    pub fn psi_artifact(&self) -> &terminal_codec::CanonicalTerminalArtifact {
        &self.parts.psi_artifact
    }

    pub fn shared_psi_artifact(
        &self,
    ) -> &std::sync::Arc<terminal_codec::CanonicalTerminalArtifact> {
        &self.parts.psi_artifact
    }

    pub const fn object(&self) -> &image_emission::ObjectArtifact {
        &self.parts.object
    }

    pub const fn image(&self) -> &image_emission::ExecutableImage {
        &self.parts.image
    }

    pub fn inspect_native_code_layouts(
        &self,
    ) -> Result<Vec<image_emission::LinkedNativeCodeLayout>, diagnostics::Diagnostic> {
        self.validate()
            .map_err(NativeArtifactValidationError::into_diagnostic)?;
        image_emission::inspect_native_code_layouts(&self.parts.object, &self.parts.image)
    }

    pub const fn selected_provider_closure_report_identity(&self) -> u64 {
        self.parts.selected_provider_closure_report_identity
    }

    pub const fn selected_provider_closure_digest(&self) -> NativeSelectedProviderClosureDigest {
        self.parts.selected_provider_closure_digest
    }

    pub const fn identity(&self) -> NativeArtifactIdentity {
        self.identity
    }

    pub fn selected_provider_plans(&self) -> &[NativeSelectedProviderPlan] {
        &self.parts.selected_provider_plans
    }

    pub fn provider_executions(&self) -> &[NativeProviderExecution] {
        &self.parts.provider_executions
    }

    pub const fn terminal_authority_policy_identity(&self) -> TerminalAuthorityPolicyIdentity {
        self.parts.terminal_authority_policy_identity
    }

    pub const fn terminal_authority_permission_policy_identity(
        &self,
    ) -> Option<TerminalAuthorityPermissionPolicyIdentity> {
        self.parts.terminal_authority_permission_policy_identity
    }

    pub const fn terminal_authority_closure_review(
        &self,
    ) -> &TerminalAuthorityClosureReviewReceipt {
        &self.parts.terminal_authority_closure_review
    }

    pub const fn behavior_exclusion_receipt(
        &self,
    ) -> Option<&native_behavior_exclusions::BehaviorExclusionReceipt> {
        self.parts.behavior_exclusion_receipt.as_ref()
    }

    pub const fn boundary_application_coverage(
        &self,
    ) -> Option<&TerminalBoundaryApplicationCoverage> {
        self.parts.boundary_application_coverage.as_ref()
    }

    pub fn physical_evidence_scope(&self) -> NativePhysicalEvidenceScope {
        self.parts.physical_evidence_scope.clone()
    }

    /// Derives physical evidence (or reports what blocks it) for an explicit
    /// audit by re-reading the emitted bytes.
    pub fn physical_evidence(&self) -> Result<NativePhysicalEvidenceDerivation, &'static str> {
        self.parts.audit_physical_evidence(
            self.parts.image.output(),
            *self.parts.image.final_image_symbol_digest().as_bytes(),
            true,
        )
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NativeArtifactIdentity([u8; 32]);

impl NativeArtifactIdentity {
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

impl std::fmt::Debug for NativeArtifactIdentity {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Display::fmt(self, formatter)
    }
}

impl std::fmt::Display for NativeArtifactIdentity {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(&crate::digest_encoder::hex(&self.0))
    }
}

publication_digest!(NativeSelectedProviderClosureDigest);
publication_digest!(NativeSelectedProviderPlanDigest);

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NativePhysicalEvidenceScope {
    Unavailable,
    UnoptimizedCompleteBoundaryEvidence,
    ValidatedOptimizedProjection(ValidatedOptimizedNativePhysicalEvidenceScope),
}

impl NativePhysicalEvidenceScope {
    pub(crate) fn from_fragment_publication(
        boundary_application_coverage: &TerminalBoundaryApplicationCoverage,
        object: &image_emission::ObjectArtifact,
    ) -> Result<Self, &'static str> {
        let coverage_identity =
            boundary_application_coverage_identity(Some(boundary_application_coverage))
                .ok_or("present boundary-application coverage has no identity")?;
        physical::derive_fragment_publication_scope(
            boundary_application_coverage,
            coverage_identity,
            object,
        )
        .map(Self::ValidatedOptimizedProjection)
    }

    const fn requires_boundary_application_coverage(&self) -> bool {
        matches!(
            self,
            Self::UnoptimizedCompleteBoundaryEvidence | Self::ValidatedOptimizedProjection(_)
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NativeSelectedProviderPlan {
    report_identity: u64,
    plan_digest: NativeSelectedProviderPlanDigest,
    requirement_identities: Vec<String>,
    external_requirement_applications: Vec<SelectedExternalRequirementApplication>,
    identities: TerminalIdentityTable,
    closed_requirement_rows: Vec<(String, String)>,
}

impl NativeSelectedProviderPlan {
    pub(crate) fn project_selection(selection: &SelectedProviderPlanFacts) -> Vec<Self> {
        let mut plans = selection
            .plans()
            .iter()
            .map(|plan| {
                let report_identity = plan.report_fingerprint();
                let mut requirement_identities: Vec<String> = plan
                    .rows
                    .iter()
                    .flat_map(|row| {
                        selection.selected_row_requirement_identities(
                            report_identity,
                            plan.identities.text(row.requirement_identity),
                        )
                    })
                    .map(str::to_owned)
                    .collect();
                if requirement_identities.len() > 1 {
                    if !requirement_identities.is_sorted() {
                        requirement_identities.sort_unstable();
                    }
                    requirement_identities.dedup();
                }
                let mut closed_requirement_rows: Vec<(String, String)> =
                    if selection.specialized_requirement_rows().is_empty() {
                        Vec::new()
                    } else {
                        selection
                            .specialized_requirement_rows()
                            .iter()
                            .filter(|row| row.provider_plan_report_identity == report_identity)
                            .map(|row| {
                                let text = |identity| {
                                    selection
                                        .identities()
                                        .text(identity)
                                        .unwrap_or_default()
                                        .to_owned()
                                };
                                (
                                    text(row.requirement_identity),
                                    text(row.selected_requirement_identity),
                                )
                            })
                            .collect()
                    };
                if closed_requirement_rows.len() > 1
                    && !closed_requirement_rows
                        .windows(2)
                        .all(|pair| pair[0].0 <= pair[1].0)
                {
                    closed_requirement_rows.sort_by(|left, right| left.0.cmp(&right.0));
                }
                let external_requirement_applications =
                    if selection.external_requirement_applications().is_empty() {
                        Vec::new()
                    } else {
                        selection
                            .external_requirement_applications()
                            .iter()
                            .filter(|row| row.provider_plan_report_identity == report_identity)
                            .cloned()
                            .collect()
                    };
                Self {
                    report_identity,
                    plan_digest: NativeSelectedProviderPlanDigest::from_digest(
                        *plan.identity_digest().as_bytes(),
                    ),
                    requirement_identities,
                    external_requirement_applications,
                    identities: selection.identities().clone(),
                    closed_requirement_rows,
                }
            })
            .collect::<Vec<_>>();
        if plans.len() > 1 && !plans.is_sorted_by_key(Self::report_identity) {
            plans.sort_unstable_by_key(Self::report_identity);
        }
        plans
    }

    pub fn new(
        report_identity: u64,
        plan_digest: NativeSelectedProviderPlanDigest,
        mut requirement_identities: Vec<String>,
    ) -> Self {
        if requirement_identities.len() > 1 {
            if !requirement_identities.is_sorted() {
                requirement_identities.sort_unstable();
            }
            requirement_identities.dedup();
        }
        Self {
            report_identity,
            plan_digest,
            requirement_identities,
            external_requirement_applications: Vec::new(),
            identities: TerminalIdentityTable::from(vec![String::new()]),
            closed_requirement_rows: Vec::new(),
        }
    }

    pub const fn report_identity(&self) -> u64 {
        self.report_identity
    }

    pub const fn plan_digest(&self) -> NativeSelectedProviderPlanDigest {
        self.plan_digest
    }

    pub fn requirement_identities(&self) -> &[String] {
        &self.requirement_identities
    }

    pub fn external_requirement_applications(&self) -> &[SelectedExternalRequirementApplication] {
        &self.external_requirement_applications
    }

    pub(crate) fn validate_external_requirement_applications(&self) -> Result<(), &'static str> {
        let closed_sorted = self.closed_requirement_rows.len() <= 1
            || self
                .closed_requirement_rows
                .windows(2)
                .all(|pair| pair[0].0 <= pair[1].0);
        let mut previous = None;
        for row in &self.external_requirement_applications {
            let requirement = self
                .identities
                .text(row.requirement_identity)
                .filter(|identity| !identity.is_empty())
                .ok_or("native external coordinate lost its closed requirement")?;
            let selected = self
                .identities
                .text(row.selected_requirement_identity)
                .filter(|identity| !identity.is_empty())
                .ok_or("native external coordinate lost its selected requirement")?;
            let conflicts_with_closed = if closed_sorted {
                let start = self
                    .closed_requirement_rows
                    .partition_point(|(closed, _)| closed.as_str() < requirement);
                self.closed_requirement_rows[start..]
                    .iter()
                    .take_while(|(closed, _)| closed.as_str() == requirement)
                    .any(|(_, closed_selected)| closed_selected.as_str() != selected)
            } else {
                self.closed_requirement_rows
                    .iter()
                    .any(|(closed, closed_selected)| {
                        closed == requirement && closed_selected.as_str() != selected
                    })
            };
            if previous.is_some_and(|previous| previous >= requirement)
                || requirement == selected
                || row.provider_plan_report_identity != self.report_identity
                || row.provider_plan_digest.as_bytes() != self.plan_digest.as_bytes()
                || self
                    .requirement_identities
                    .binary_search_by(|identity| identity.as_str().cmp(requirement))
                    .is_err()
                || conflicts_with_closed
            {
                return Err(
                    "native external coordinate changed its exact selected plan or requirement roster",
                );
            }
            previous = Some(requirement);
        }
        Ok(())
    }

    pub fn identities(&self) -> &TerminalIdentityTable {
        &self.identities
    }

    pub fn selected_requirement_identity<'a>(&'a self, requirement: &'a str) -> &'a str {
        if let Some(row) = self
            .external_requirement_applications
            .iter()
            .find(|row| self.identities.text(row.requirement_identity) == Some(requirement))
        {
            return self
                .identities
                .text(row.selected_requirement_identity)
                .unwrap_or(requirement);
        }
        if self.closed_requirement_rows.len() <= 4 {
            return self
                .closed_requirement_rows
                .iter()
                .find(|(closed, _)| closed == requirement)
                .map_or(requirement, |(_, selected)| selected.as_str());
        }
        let start = self
            .closed_requirement_rows
            .partition_point(|(closed, _)| closed.as_str() < requirement);
        self.closed_requirement_rows
            .get(start)
            .filter(|(closed, _)| closed.as_str() == requirement)
            .map_or(requirement, |(_, selected)| selected.as_str())
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NativeProviderExecution {
    requirement_identity: String,
    provider_plan_report_identity: u64,
    provider_execution_report_identity: u64,
    provider_execution_report_fingerprint: u64,
    normalized_root_report_identity: u64,
    boundary_contract_report_fingerprint: u64,
}

impl NativeProviderExecution {
    pub fn from_evidence(evidence: &dyn ProviderExecutionEvidence) -> Self {
        Self {
            requirement_identity: evidence.requirement_identity().to_owned(),
            provider_plan_report_identity: evidence.provider_plan_report_identity(),
            provider_execution_report_identity: evidence.provider_execution_report_identity(),
            provider_execution_report_fingerprint: evidence.provider_execution_report_fingerprint(),
            normalized_root_report_identity: evidence.normalized_root_report_identity(),
            boundary_contract_report_fingerprint: evidence.boundary_contract_report_fingerprint(),
        }
    }
}

impl ProviderExecutionEvidence for NativeProviderExecution {
    fn requirement_identity(&self) -> &str {
        &self.requirement_identity
    }

    fn provider_plan_report_identity(&self) -> u64 {
        self.provider_plan_report_identity
    }

    fn provider_execution_report_identity(&self) -> u64 {
        self.provider_execution_report_identity
    }

    fn provider_execution_report_fingerprint(&self) -> u64 {
        self.provider_execution_report_fingerprint
    }

    fn normalized_root_report_identity(&self) -> u64 {
        self.normalized_root_report_identity
    }

    fn boundary_contract_report_fingerprint(&self) -> u64 {
        self.boundary_contract_report_fingerprint
    }
}

fn validate_ieee_float_fma_occurrences(
    module: &TerminalModule,
    execution_scope: Option<&native_execution_reach::ExecutionReach>,
) -> Result<(), &'static str> {
    if module
        .machines
        .iter()
        .filter(|machine| execution_scope.is_none_or(|scope| scope.contains_machine(machine.id)))
        .any(|machine| {
            machine.operations().any(|operation| {
                matches!(
                    operation.kind,
                    terminal_psi::OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                )
            })
        })
    {
        return Err(
            "native target lowering does not support nearest IEEE floating-point fused multiply-add",
        );
    }
    Ok(())
}

fn native_supply_identity(
    bindings: &native_binding_admission::RetainedNativeBindings,
    calling: &[calling_conventions::BoundaryCallingApplication],
) -> [u8; 32] {
    let mut digest = crate::digest_encoder::DomainDigestEncoder::new(
        b"omega.native-artifact.native-supply.v1\0",
    );
    digest.raw(&bindings.identity_digest());
    digest.len(calling.len());
    for application in calling {
        digest.raw(&application.commitment);
    }
    digest.finish()
}
