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
// executions, and derive physical evidence from the admitted operations
// and emitted `.text`.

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
use build_providers::selections::SelectedProviderPlanFacts;
use diagnostics::Diagnostic;
use image_emission::{ExecutableImageEmissionRequest, RequestedExecutableImage};
use provider_admission::AdmittedNativeProviders;
use provider_admission::ProviderExecutionEvidence;
use terminal_authority_receipts::{
    TerminalAuthorityClosureReviewReceipt, TerminalAuthorityPermissionPolicyIdentity,
    TerminalAuthorityPolicyIdentity,
};

mod alpha;
mod dynamic_elf;
mod identity;
mod mixed_structural_scalar;
pub(crate) mod provider_execution;
mod riscv64;
mod symbol_map;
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
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Invariant(reason) => formatter.write_str(reason),
            Self::ImageReplay(diagnostic) => {
                write!(
                    formatter,
                    "native artifact image replay: {}",
                    diagnostic.message
                )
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

pub(crate) fn boundary_application_coverage_identity(
    coverage: Option<&TerminalBoundaryApplicationCoverage>,
) -> Option<[u8; 32]> {
    use crate::physical::derivation::hashing::DigestEncoderExt;
    let coverage = coverage?;
    let mut digest = crate::digest_encoder::DomainDigestEncoder::new(CUSTODY_IDENTITY_DOMAIN);
    digest.slice(coverage.references(), |digest, reference| {
        digest.le(reference.terminal().vocabulary_marker.get());
        digest.raw(reference.terminal().program_fingerprint.as_bytes());
        digest.le(reference.terminal_operation().get());
        digest.raw(reference.coverage().as_bytes());
    });
    digest.slice(
        coverage.opaque_applications().rows(),
        |digest, application| {
            digest.le(application.requirement_identity.0);
            digest.string(&application.abi.requirement_identity);
            digest.string(&application.abi.declaring_application);
            digest.slice(&application.abi.operands, |digest, operand| {
                digest.le(operand.ordinal);
                digest.byte(operand.kind as u8);
                digest.string(&operand.identity);
            });
            digest.le(application.shape_root);
            digest.le(application.application_report_fingerprint);
            digest.raw(&application.selected_application_commitment);
        },
    );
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

/// Stage 15 consumes only the published fragment and the requested image format.
pub struct ProgramImageInput {
    pub published: crate::PublishedFragmentObject,
    pub image: ExecutableImageEmissionRequest,
}

pub struct EmittedProgramImage {
    published: crate::PublishedFragmentObject,
    image: RequestedExecutableImage,
}

impl ProgramImageInput {
    pub fn emit(self) -> Result<EmittedProgramImage, Vec<Diagnostic>> {
        let image = image_emission::emit_executable_image(self.published.object(), self.image)
            .map_err(|error| vec![error.diagnostic().clone()])?;
        verify_post_link_verbatim_functions(
            self.published.object(),
            &image.output().final_text_bytes,
        )?;
        Ok(EmittedProgramImage {
            published: self.published,
            image,
        })
    }
}

fn layout_diagnostic(message: String) -> Vec<Diagnostic> {
    vec![
        Diagnostic::error(message)
            .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed),
    ]
}

fn check_verbatim_slice(
    machine: semantic_vocabulary::MachineId,
    pre_link_text: &[u8],
    final_text_bytes: &[u8],
    start: usize,
    end: usize,
) -> Result<(), Vec<Diagnostic>> {
    if start < end && pre_link_text[start..end] != final_text_bytes[start..end] {
        let offset = start
            + pre_link_text[start..end]
                .iter()
                .zip(&final_text_bytes[start..end])
                .position(|(before, after)| before != after)
                .unwrap_or(0);
        return Err(layout_diagnostic(format!(
            "post-link verbatim verification failed for machine {machine:?}: non-relocated byte at .text offset {offset:#x} drifted from {:#04x} to {:#04x}",
            pre_link_text[offset], final_text_bytes[offset]
        )));
    }
    Ok(())
}

fn verify_post_link_verbatim_functions(
    object: &image_emission::ObjectArtifact,
    final_text_bytes: &[u8],
) -> Result<(), Vec<Diagnostic>> {
    if !object
        .functions()
        .iter()
        .any(|function| function.assembly_verbatim)
    {
        return Ok(());
    }
    let pre_link_text = object.text_bytes();
    let mut text_relocations: Vec<(usize, usize)> = object
        .relocations()
        .records()
        .filter(|(_, relocation)| relocation.section == native_object::SectionKind::Text)
        .filter_map(|(_, relocation)| {
            let end = relocation.offset.checked_add(relocation.byte_width)?;
            Some((relocation.offset, end))
        })
        .collect();
    if text_relocations.len() > 1 && !text_relocations.is_sorted() {
        text_relocations.sort_unstable();
    }
    for function in object.functions() {
        if !function.assembly_verbatim {
            continue;
        }
        let start = function.text_offset;
        let Some(end) = start.checked_add(function.byte_count) else {
            return Err(layout_diagnostic(format!(
                "post-link verbatim verification overflowed bounds for machine {:?}",
                function.machine
            )));
        };
        if end > pre_link_text.len() || end > final_text_bytes.len() {
            return Err(layout_diagnostic(format!(
                "post-link verbatim verification: machine {:?} span [{start}..{end}) exceeds .text length (pre-link {}, post-link {})",
                function.machine,
                pre_link_text.len(),
                final_text_bytes.len()
            )));
        }
        let mut cursor = start;
        for &(rel_start, rel_end) in &text_relocations {
            if rel_end <= cursor {
                continue;
            }
            if rel_start >= end {
                break;
            }
            check_verbatim_slice(
                function.machine,
                pre_link_text,
                final_text_bytes,
                cursor,
                rel_start.min(end),
            )?;
            cursor = rel_end.min(end);
        }
        check_verbatim_slice(
            function.machine,
            pre_link_text,
            final_text_bytes,
            cursor,
            end,
        )?;
    }
    Ok(())
}

/// Publication retains the original artifact for independent receiver checks.
/// No image emitter receives the archive or can consult its source graph.
pub struct NativeImageArchive {
    terminal: std::sync::Arc<terminal_codec::CanonicalTerminalArtifact>,
    providers: NativeImageProviders,
    components: Vec<std::sync::Arc<crate::NativeComponentProduct>>,
}

impl NativeImageArchive {
    pub fn new(
        terminal: std::sync::Arc<terminal_codec::CanonicalTerminalArtifact>,
        providers: NativeImageProviders,
        components: Vec<std::sync::Arc<crate::NativeComponentProduct>>,
    ) -> Self {
        Self {
            terminal,
            providers,
            components,
        }
    }

    /// Compact the retained Psi artifact to its Format 330 wire bytes once all
    /// stages that inspect `TerminalModule` (Native 01..03) have completed.
    pub fn compact_psi_artifact(&mut self) -> Result<(), Vec<Diagnostic>> {
        let compacted = self.terminal.compact_to_wire().map_err(|error| {
            vec![
                Diagnostic::error(format!("failed to compact Psi artifact to wire: {error}"))
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed),
            ]
        })?;
        self.terminal = std::sync::Arc::new(compacted);
        Ok(())
    }

    pub fn publish(
        self,
        emitted: EmittedProgramImage,
    ) -> Result<FinishedNativeImage, Vec<Diagnostic>> {
        if emitted.published.object.entry() != self.providers.entry {
            return Err(crate::native_artifact_error(
                "native image providers",
                "provider admission differs from the published entry",
            ));
        }
        let (parts, runtime) = self.bind_archive(emitted.published)?;
        let artifact = RequestedNativeArtifact::publish(parts, emitted.image)?;
        Ok(FinishedNativeImage { artifact, runtime })
    }

    fn bind_archive(
        self,
        published: crate::PublishedFragmentObject,
    ) -> Result<
        (
            NativeArtifactParts<()>,
            Option<crate::TerminalRuntimeProvisions>,
        ),
        Vec<Diagnostic>,
    > {
        let Self {
            components,
            terminal,
            providers,
        } = self;
        let crate::PublishedFragmentObject { object, runtime } = published;
        if runtime.as_ref().is_some_and(|plan| {
            !plan.matches_image(
                &terminal,
                providers.entry,
                providers.profile,
                providers.selected_provider_closure_digest.as_bytes(),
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
                .with_component_products(components)
                .map_err(|why| crate::native_artifact_error("runtime component roster", why))?,
            ),
            None if components.is_empty() => None,
            None => {
                return Err(crate::native_artifact_error(
                    "runtime component roster",
                    "component products have no receiving runtime",
                ));
            }
        };
        crate::TerminalRuntimeProvisions::validate_root_object(&object, runtime.as_ref())
            .map_err(|reason| crate::native_artifact_error("runtime provisions", reason))?;
        let target = providers.profile.native_target();
        if terminal.view().identity() != providers.psi
            || object.psi() != providers.psi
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
        let calls = object.emission_facts().admission.calls().ok_or_else(|| {
            crate::native_artifact_error("physical publication", "missing admitted boundary calls")
        })?;
        if calls.native_digest != providers.native_bindings.identity_digest()
            || calls.calling.as_ref() != providers.native_calling.as_ref()
        {
            return Err(crate::native_artifact_error(
                "native image providers",
                "published object changed its native binding or calling authority",
            ));
        }
        let selected_provider_plans = std::sync::Arc::clone(&calls.plans);
        let boundary_application_coverage = calls.operations.coverage.clone();
        let coverage = boundary_application_coverage.as_ref().ok_or_else(|| {
            crate::native_artifact_error(
                "physical publication",
                "missing boundary-application coverage",
            )
        })?;
        let physical_evidence_scope =
            NativePhysicalEvidenceScope::from_fragment_publication(coverage, &object)
                .map_err(|reason| crate::native_artifact_error("physical publication", reason))?;
        let parts = NativeArtifactParts {
            target,
            psi_artifact: terminal,
            object,
            image: (),
            selected_provider_closure_report_identity: providers
                .selected_provider_closure_report_identity,
            selected_provider_closure_digest: providers.selected_provider_closure_digest,
            selected_provider_plans,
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
        };
        Ok((parts, runtime))
    }
}

pub struct CohortImageInput {
    pub published: crate::CohortFragmentObject,
    pub image: ExecutableImageEmissionRequest,
    pub elf_interpreter: Option<target::NormalizedElfInterpreterPlan>,
}

impl NativeImageArchive {
    pub fn publish_cohort(
        self,
        input: CohortImageInput,
        dispatch: image_emission::HostedCohortDispatch,
    ) -> Result<FinishedNativeImage, Vec<Diagnostic>> {
        let crate::CohortFragmentObject {
            base_object,
            runtime,
        } = input.published;
        let (mut parts, runtime) = self.bind_archive(crate::PublishedFragmentObject {
            object: base_object,
            runtime,
        })?;
        image_emission::bind_hosted_cohort_dispatch(&mut parts.object, dispatch)
            .map_err(|error| vec![error])?;
        let request = parts
            .object
            .settle_elf_loader(input.image, input.elf_interpreter.as_ref())
            .map_err(|error| vec![error.diagnostic().clone()])?;
        let emitted = image_emission::emit_executable_image(&parts.object, request)
            .map_err(|error| vec![error.diagnostic().clone()])?;
        verify_post_link_verbatim_functions(&parts.object, &emitted.output().final_text_bytes)?;
        let artifact = RequestedNativeArtifact::publish(parts, emitted)?;
        match &artifact {
            RequestedNativeArtifact::Direct(direct) => {
                image_emission::validate_direct_executable_image(direct.object(), direct.image())
                    .map_err(|error| vec![error])?;
            }
            RequestedNativeArtifact::DynamicElf(dynamic) => {
                image_emission::validate_requested_dynamic_elf_image(
                    dynamic.object(),
                    dynamic.image(),
                )
                .map_err(|error| vec![error])?;
            }
            RequestedNativeArtifact::Wasm(_)
            | RequestedNativeArtifact::Alpha(_)
            | RequestedNativeArtifact::Riscv64(_) => {}
        }
        Ok(FinishedNativeImage { artifact, runtime })
    }
}

/// Retained receiver authority for publication. The emitted object supplies
/// the selected plans and the admission digest that binds them to this authority.
pub struct NativeImageProviders {
    psi: terminal_psi::TerminalPsiIdentity,
    entry: semantic_vocabulary::MachineId,
    profile: target::TargetProfile,
    selected_provider_closure_report_identity: u64,
    selected_provider_closure_digest: NativeSelectedProviderClosureDigest,
    provider_executions: Vec<NativeProviderExecution>,
    native_bindings: native_binding_admission::RetainedNativeBindings,
    native_calling: std::sync::Arc<[calling_conventions::BoundaryCallingApplication]>,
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
        Self::retain(&providers, selected)
    }

    pub fn retain(
        providers: &AdmittedNativeProviders<'_>,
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
        let native_calling = providers.native_calling_shared();
        let terminal_authority_closure_review =
            providers.terminal_authority_closure_review().clone();
        Ok(Self {
            psi,
            entry,
            profile,
            selected_provider_closure_report_identity: selected.report_fingerprint(),
            selected_provider_closure_digest: NativeSelectedProviderClosureDigest::from_digest(
                *selected.identity_digest().as_bytes(),
            ),
            native_bindings,
            native_calling,
            provider_executions: providers
                .executions
                .iter()
                .copied()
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
    fn publish(
        parts: NativeArtifactParts<()>,
        image: RequestedExecutableImage,
    ) -> Result<Self, Vec<Diagnostic>> {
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
#[derive(Clone, Debug)]
pub struct NativeArtifactParts<Image = image_emission::ExecutableImage> {
    pub target: target::NativeTarget,
    pub psi_artifact: std::sync::Arc<terminal_codec::CanonicalTerminalArtifact>,
    pub object: image_emission::ObjectArtifact,
    pub image: Image, // Parameterized so the same carrier moves from `ExecutableImageEmissionRequest` to emitted `ExecutableImage` / `RequestedDynamicElfImage`.
    pub selected_provider_closure_report_identity: u64, // Non-zero report identity for the selected provider closure.
    pub selected_provider_closure_digest: NativeSelectedProviderClosureDigest,
    pub selected_provider_plans: std::sync::Arc<[NativeSelectedProviderPlan]>, // Sorted strictly by `report_identity` with deduplicated `requirement_identities`.
    pub provider_executions: Vec<NativeProviderExecution>, // Canonical order by `(requirement_identity, plan_report_identity, exec_report_identity)`.
    pub native_bindings: native_binding_admission::RetainedNativeBindings,
    pub native_calling: std::sync::Arc<[calling_conventions::BoundaryCallingApplication]>,
    pub terminal_authority_policy_identity: TerminalAuthorityPolicyIdentity,
    pub terminal_authority_permission_policy_identity:
        Option<TerminalAuthorityPermissionPolicyIdentity>,
    pub terminal_authority_closure_review: TerminalAuthorityClosureReviewReceipt,
    pub behavior_exclusion_receipt: Option<native_behavior_exclusions::BehaviorExclusionReceipt>,
    pub boundary_application_coverage: Option<TerminalBoundaryApplicationCoverage>,
    pub physical_evidence_scope: NativePhysicalEvidenceScope,
}

impl<Image> NativeArtifactParts<Image> {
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
        }
    }

    fn validate_admitted_facts(&self) -> Result<(), &'static str> {
        mixed_structural_scalar::validate(&self.object)?;
        self.object.native_execution_scope(
            self.psi_artifact.view().identity(),
            *self.selected_provider_closure_digest.as_bytes(),
        )?;
        let calls = self
            .object
            .emission_facts()
            .admission
            .calls()
            .ok_or("missing admitted call facts")?;
        if self.boundary_application_coverage != calls.operations.coverage
            || (self.boundary_application_coverage.is_none()
                && self
                    .physical_evidence_scope
                    .requires_boundary_application_coverage())
        {
            return Err("native boundary coverage differs from admitted executable demands");
        }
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
            self.target,
            &self.object,
            &image_output.final_text_bytes,
            final_image_symbol_digest,
            &self.provider_executions,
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
        self.parts.validate_admitted_facts()?;
        if self.parts.selected_provider_closure_report_identity == 0 {
            return Err(
                "native artifact selected provider closure has the reserved zero identity".into(),
            );
        }

        provider_execution::replay_provider_executions(
            &self.parts.object.emission_facts().admission,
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

    /// Renders the `omega-symbols.tsv` sidecar mapping emitted symbol names
    /// back to Terminal machine IDs, `.text` offsets, sizes, provenance labels,
    /// and declaration identities.
    pub fn machine_symbol_map_tsv(&self) -> String {
        symbol_map::render_machine_symbol_map(&self.parts.psi_artifact, &self.parts.object)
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

    /// Tears down the retained native artifact's large IR, proof-evidence, and
    /// placed-object tables concurrently across the active worker pool after publication.
    pub fn parallel_drop(self) {
        self.parts.parallel_drop();
    }

    /// Clones the installable executable image bytes, synchronously releases the
    /// emitted `ExecutableImage` (retiring all mapped section views so `bytes`
    /// holds exclusive ownership before installation), and returns the heavy IR
    /// and object remainder so callers can drop it concurrently with disk install.
    pub fn into_install_bytes_and_drop_remainder(
        self,
    ) -> (image::ImageBytes, RetainedNativeArtifactDropRemainder) {
        let bytes = self.parts.image.output().bytes.clone();
        let remainder = self.parts.with_image(());
        (bytes, RetainedNativeArtifactDropRemainder(remainder))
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
pub use target_vocabulary::provider_plans::{
    NativeSelectedProviderPlan, NativeSelectedProviderPlanDigest,
};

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

/// Heavy IR, proof-evidence, and placed-object tables detached from a
/// `RetainedNativeArtifact` after releasing its `ExecutableImage`, ready to be
/// dropped concurrently with executable installation.
pub struct RetainedNativeArtifactDropRemainder(NativeArtifactParts<()>);

impl RetainedNativeArtifactDropRemainder {
    pub fn parallel_drop(self) {
        self.0.parallel_drop();
    }
}

impl<Image: Send> NativeArtifactParts<Image> {
    pub(crate) fn parallel_drop(self) {
        let Self {
            target: _,
            psi_artifact,
            object,
            image,
            selected_provider_closure_report_identity: _,
            selected_provider_closure_digest: _,
            selected_provider_plans,
            provider_executions,
            native_bindings,
            native_calling,
            terminal_authority_policy_identity: _,
            terminal_authority_permission_policy_identity: _,
            terminal_authority_closure_review,
            behavior_exclusion_receipt,
            boundary_application_coverage,
            physical_evidence_scope,
        } = self;
        worker_budget::join(
            move || {
                worker_budget::join(move || drop(psi_artifact), move || drop(object));
            },
            move || {
                worker_budget::join(
                    move || drop(image),
                    move || {
                        drop((
                            selected_provider_plans,
                            provider_executions,
                            native_bindings,
                            native_calling,
                            terminal_authority_closure_review,
                            behavior_exclusion_receipt,
                            boundary_application_coverage,
                            physical_evidence_scope,
                        ));
                    },
                );
            },
        );
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NativeProviderExecution {
    requirement_identity: std::sync::Arc<str>,
    provider_plan_report_identity: u64,
    provider_execution_report_identity: u64,
    provider_execution_report_fingerprint: u64,
    normalized_root_report_identity: u64,
    boundary_contract_report_fingerprint: u64,
}

impl NativeProviderExecution {
    pub fn from_evidence(evidence: &(impl ProviderExecutionEvidence + ?Sized)) -> Self {
        Self {
            requirement_identity: std::sync::Arc::from(evidence.requirement_identity()),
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
