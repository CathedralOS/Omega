// Defines the `CompletedProduct` state machine, Psi spill/reload handles, and
// publication receipt transitions for `product_publication`.

use crate::{
    DynamicElfPublicationReceipt, ExecutablePublicationReceipt, NativePackagePublicationReceipt,
    RetainedDynamicElfArtifact, RetainedNativeArtifact, RetainedWasmArtifact,
    TerminalRuntimeProvisions, WasmPublicationReceipt,
};
use native_artifact::{
    AlphaTape, AlphaTapeIdentity, DynamicElfNativeArtifactIdentity, NativeArtifactIdentity,
    Riscv64Executable, Riscv64ExecutableIdentity, WasmNativeArtifactIdentity,
};
use std::path::Path;
use target::NativeApplicationMetadata;
use target_bound_proposal::RetainedTerminalArtifact;
use terminal_codec::CanonicalTerminalArtifact;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RetainedNativeProgramIdentity {
    Direct(NativeArtifactIdentity),
    DynamicElf(DynamicElfNativeArtifactIdentity),
    Alpha(AlphaTapeIdentity),
    Riscv64(Riscv64ExecutableIdentity),
    Wasm(WasmNativeArtifactIdentity),
}

impl std::fmt::Display for RetainedNativeProgramIdentity {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Direct(identity) => std::fmt::Display::fmt(identity, formatter),
            Self::DynamicElf(identity) => std::fmt::Display::fmt(identity, formatter),
            Self::Alpha(identity) => std::fmt::Display::fmt(identity, formatter),
            Self::Riscv64(identity) => std::fmt::Display::fmt(identity, formatter),
            Self::Wasm(identity) => std::fmt::Display::fmt(identity, formatter),
        }
    }
}

pub struct RetainedNativeProgram<'artifact> {
    artifact: &'artifact CanonicalTerminalArtifact, // Canonical Psi artifact the native image was compiled from.
    identity: RetainedNativeProgramIdentity, // Container-specific identity of the retained native output.
}

impl<'artifact> RetainedNativeProgram<'artifact> {
    pub fn psi_artifact(&self) -> &'artifact CanonicalTerminalArtifact {
        self.artifact
    }

    pub fn identity(&self) -> RetainedNativeProgramIdentity {
        self.identity
    }
}

/// Minimal Psi program and execution provisions extracted from a `CompletedProduct`
/// so callers can drop native object, executable image, and physical-original payloads.
#[derive(Debug)]
pub struct RetainedPsiProgram {
    artifact: std::sync::Arc<CanonicalTerminalArtifact>, // Shared canonical Psi artifact retained after dropping native payloads.
    execution_provisions: Option<published_runtime_input::RuntimeExecutionProvisions>, // Optional runtime plan and component roster bound to `artifact`.
}

impl RetainedPsiProgram {
    pub fn from_cohort_parts(
        artifact: std::sync::Arc<CanonicalTerminalArtifact>,
        provisions: Option<TerminalRuntimeProvisions>,
    ) -> Self {
        let execution_provisions = provisions.map(|runtime| runtime.execution().clone());
        Self {
            artifact,
            execution_provisions,
        }
    }

    pub fn psi_artifact(&self) -> &CanonicalTerminalArtifact {
        &self.artifact
    }

    pub const fn execution_provisions(
        &self,
    ) -> Option<&published_runtime_input::RuntimeExecutionProvisions> {
        self.execution_provisions.as_ref()
    }

    // A cohort can be supplied independently of the source compiler.
    // Check the root and every component before authorizing or spilling any.
    fn admit_publication(&self) -> Result<(), String> {
        terminal_codec::admit_psi_cohort(self.artifact.semantic_module())?;
        if let Some(execution) = &self.execution_provisions {
            // A separately supplied plan must name this complete publication.
            // The same executable module can occur in different manifests.
            if !execution.matches_artifact(&self.artifact) {
                return Err("cohort runtime provisions name another Psi publication".into());
            }
            for component in execution.components()? {
                terminal_codec::admit_psi_publication(component.artifact().semantic_module())?;
            }
        }
        Ok(())
    }

    /// Authorize this in-process Psi program directly without spilling to disk
    /// and re-decoding bytes. Used for an active in-memory cohort so `O(1 cohort)`
    /// execution avoids redundant wire decoding and sealing.
    pub fn into_loaded(self) -> Result<LoadedPsiProgram, String> {
        self.admit_publication()?;
        let producer = psi_authorization::HostProducerTrust::accept(
            "registered test compilation in this build",
        );
        let artifact =
            psi_authorization::authorize_terminal_artifact(self.artifact, Some(&producer))
                .map_err(|reason| reason.to_string())?;
        Ok(LoadedPsiProgram {
            artifact,
            execution_provisions: self.execution_provisions,
        })
    }

    /// Persist the canonical Psi bytes (and any component Psi bytes) to a private
    /// temporary directory and drop all in-memory `CanonicalTerminalArtifact` /
    /// `TerminalModule` tables until one execution reloads them.
    pub fn spill(self) -> Result<SpilledPsiProgram, String> {
        self.admit_publication()?;
        let directory =
            platform_custody::temporary_directory::TemporaryDirectory::create("test-psi", false)
                .map_err(|error| format!("cannot create temporary Psi directory: {error}"))?;
        let psi_path = directory.path().join("program.psi");
        let expected_identity = self.artifact.manifest().identity();
        let expected_semantic = self.artifact.view().identity();
        let bytes = self.artifact.to_bytes();
        std::fs::write(&psi_path, &bytes)
            .map_err(|error| format!("cannot write temporary Psi artifact: {error}"))?;
        drop(bytes);

        let provisions = match self.execution_provisions {
            None => None,
            Some(execution) => {
                let (plan, components) = execution.into_parts();
                let components = components?;
                let mut spilled_components = Vec::with_capacity(components.len());
                for (index, component) in components.iter().enumerate() {
                    let path = directory.path().join(format!("component-{index}.psi"));
                    std::fs::write(&path, component.artifact().to_bytes()).map_err(|error| {
                        format!("cannot write temporary component Psi artifact: {error}")
                    })?;
                    spilled_components.push((component.to_spilled(), std::sync::Arc::from(path)));
                }
                Some(SpilledRuntimeProvisions {
                    plan,
                    components: std::sync::Arc::from(spilled_components),
                })
            }
        };

        Ok(SpilledPsiProgram {
            _directory: directory,
            psi_path: std::sync::Arc::from(psi_path),
            expected_identity,
            expected_semantic,
            provisions,
        })
    }
}

#[derive(Debug)]
struct SpilledRuntimeProvisions {
    plan: published_runtime_input::runtime_provisions::NativeRuntimePlan<
        published_runtime_input::RuntimeAdapterIdentity,
    >,
    components: std::sync::Arc<
        [(
            published_runtime_input::SpilledRuntimeComponent,
            std::sync::Arc<Path>,
        )],
    >,
}

/// Disk-spilled Psi program retaining only lightweight host execution metadata
/// and temporary `.psi` paths until the test executes.
pub struct SpilledPsiProgram {
    _directory: platform_custody::temporary_directory::TemporaryDirectory, // Held for RAII cleanup of the spilled `.psi` files on drop.
    psi_path: std::sync::Arc<Path>, // Path to the spilled root `program.psi` inside `_directory`.
    expected_identity: terminal_codec::TerminalArtifactIdentity, // Manifest identity checked on reload to catch on-disk substitution.
    expected_semantic: terminal_codec::TerminalPsiIdentity, // Semantic module identity checked on reload alongside the manifest.
    provisions: Option<SpilledRuntimeProvisions>, // Spilled component `.psi` paths and runtime plan, if any.
}

/// Host-authorized Psi program reloaded for a single test execution.
#[derive(Debug)]
pub struct LoadedPsiProgram {
    artifact: psi_authorization::AuthorizedTerminalArtifact, // Host-authorized Psi artifact ready for interpretation.
    execution_provisions: Option<published_runtime_input::RuntimeExecutionProvisions>, // Reloaded runtime plan and authorized component roster, if any.
}

impl LoadedPsiProgram {
    pub fn from_authorized(artifact: psi_authorization::AuthorizedTerminalArtifact) -> Self {
        Self {
            artifact,
            execution_provisions: None,
        }
    }

    pub fn authorized_artifact(&self) -> &psi_authorization::AuthorizedTerminalArtifact {
        &self.artifact
    }

    pub fn psi_artifact(&self) -> &CanonicalTerminalArtifact {
        self.artifact.artifact()
    }

    pub const fn runtime_provisions(
        &self,
    ) -> Option<&published_runtime_input::RuntimeExecutionProvisions> {
        self.execution_provisions.as_ref()
    }
}

#[cfg(test)]
impl SpilledPsiProgram {
    pub(crate) fn psi_path(&self) -> &Path {
        &self.psi_path
    }
}

fn reload_psi_artifact(
    path: &Path,
    expected_identity: terminal_codec::TerminalArtifactIdentity,
) -> Result<std::sync::Arc<CanonicalTerminalArtifact>, String> {
    let bytes = std::fs::read(path)
        .map_err(|error| format!("cannot read temporary Psi artifact: {error}"))?;
    let decoded = CanonicalTerminalArtifact::from_bytes(&bytes)
        .map_err(|error| format!("cannot decode temporary Psi artifact: {error}"))?;
    drop(bytes);
    if decoded.manifest().identity() != expected_identity {
        return Err(
            "temporary Psi artifact manifest differs from the host-compiled test program".into(),
        );
    }
    Ok(std::sync::Arc::new(decoded))
}

impl SpilledPsiProgram {
    pub fn reload(&self) -> Result<LoadedPsiProgram, String> {
        let artifact = reload_psi_artifact(&self.psi_path, self.expected_identity)?;
        if artifact.view().identity() != self.expected_semantic {
            return Err("temporary Psi program differs from the host-compiled test program".into());
        }
        let execution_provisions = match &self.provisions {
            None => None,
            Some(provisions) => {
                let mut components = Vec::with_capacity(provisions.components.len());
                for (spilled, path) in provisions.components.iter() {
                    let decoded = reload_psi_artifact(path, spilled.expected_identity())?;
                    let component =
                        RetainedPsiProgram::from_cohort_parts(decoded, None).into_loaded()?;
                    let reloaded = spilled.reload(component.authorized_artifact())?;
                    components.push(std::sync::Arc::new(reloaded));
                }
                Some(
                    published_runtime_input::RuntimeExecutionProvisions::from_plan(
                        provisions.plan.clone(),
                        components,
                    ),
                )
            }
        };
        // Rebuilding a roster can fail. Apply the same publication checks
        // as an in-memory cohort before exposing the reloaded program.
        RetainedPsiProgram {
            artifact,
            execution_provisions,
        }
        .into_loaded()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CompileOutputKind {
    TerminalArtifact,
    RetainedNativeArtifact,
    NativeExecutable,
}

#[derive(Debug)]
struct TerminalProduct {
    artifact: RetainedTerminalArtifact,
    runtime_provisions: TerminalRuntimeProvisions,
}

/// A native image (direct or dynamic ELF) retained before publication.
#[derive(Debug)]
struct NativeProduct<Artifact> {
    artifact: Artifact,
    runtime_provisions: Option<TerminalRuntimeProvisions>,
    application: NativeApplicationMetadata,
}

/// A published native image. Direct images keep their macOS .app package
/// receipt (flat publications retain None); dynamic ELF images have none (`()`).
#[derive(Debug)]
struct PublishedNativeProduct<Receipt, Package = Option<NativePackagePublicationReceipt>> {
    runtime_provisions: Option<TerminalRuntimeProvisions>,
    executable: Receipt,
    package: Package,
    application: NativeApplicationMetadata,
}

impl<Artifact> NativeProduct<Artifact> {
    fn published<Receipt, Package>(
        self,
        executable: Receipt,
        package: Package,
    ) -> PublishedNativeProduct<Receipt, Package> {
        PublishedNativeProduct {
            runtime_provisions: self.runtime_provisions,
            executable,
            package,
            application: self.application,
        }
    }
}

#[derive(Debug)]
enum CompileProduct {
    TerminalArtifact(TerminalProduct),
    PublishedPsi(std::sync::Arc<CanonicalTerminalArtifact>),
    RetainedNativeArtifact(NativeProduct<RetainedNativeArtifact>),
    NativeExecutable(PublishedNativeProduct<ExecutablePublicationReceipt>),
    RetainedDynamicElfArtifact(NativeProduct<RetainedDynamicElfArtifact>),
    DynamicElfExecutable(PublishedNativeProduct<DynamicElfPublicationReceipt, ()>),
    RetainedAlphaTape(NativeProduct<AlphaTape>),
    RetainedRiscv64(NativeProduct<Riscv64Executable>),
    PublishedStandalone(PublishedNativeProduct<std::sync::Arc<Path>, ()>),
    RetainedWasmArtifact(NativeProduct<RetainedWasmArtifact>),
    WasmExecutable(PublishedNativeProduct<WasmPublicationReceipt, ()>),
}

impl CompileProduct {
    const fn kind(&self) -> CompileOutputKind {
        match self {
            Self::TerminalArtifact(_) | Self::PublishedPsi(_) => {
                CompileOutputKind::TerminalArtifact
            }
            Self::RetainedNativeArtifact(_)
            | Self::RetainedDynamicElfArtifact(_)
            | Self::RetainedAlphaTape(_)
            | Self::RetainedRiscv64(_)
            | Self::RetainedWasmArtifact(_) => CompileOutputKind::RetainedNativeArtifact,
            Self::NativeExecutable(_)
            | Self::DynamicElfExecutable(_)
            | Self::PublishedStandalone(_)
            | Self::WasmExecutable(_) => CompileOutputKind::NativeExecutable,
        }
    }

    fn application(&self) -> Option<&NativeApplicationMetadata> {
        match self {
            Self::RetainedNativeArtifact(product) => Some(&product.application),
            Self::NativeExecutable(product) => Some(&product.application),
            Self::RetainedDynamicElfArtifact(product) => Some(&product.application),
            Self::DynamicElfExecutable(product) => Some(&product.application),
            Self::RetainedAlphaTape(product) => Some(&product.application),
            Self::RetainedRiscv64(product) => Some(&product.application),
            Self::PublishedStandalone(product) => Some(&product.application),
            Self::RetainedWasmArtifact(product) => Some(&product.application),
            Self::WasmExecutable(product) => Some(&product.application),
            Self::TerminalArtifact(_) | Self::PublishedPsi(_) => None,
        }
    }
}

#[derive(Debug)]
pub struct CompletedProduct {
    product: CompileProduct, // Current lifecycle state (retained artifact before publish, receipt after).
    wrote_output: bool,      // Guards against publishing or saving the same product more than once.
}

impl CompletedProduct {
    /// Publication accepts the completed image and its admitted runtime as a single input.
    ///
    /// ```compile_fail,E0308
    /// fn detach(image: native_artifact::RequestedNativeArtifact, app: target::NativeApplicationMetadata) {
    ///     let _ = product_publication::CompletedProduct::from_native(image, app);
    /// }
    /// ```
    ///
    /// ```compile_fail,E0599
    /// fn replace(product: product_publication::CompletedProduct, runtime: product_publication::TerminalRuntimeProvisions) {
    ///     let _ = product.with_runtime_provisions(Some(runtime));
    /// }
    /// ```
    ///
    /// ```compile_fail,E0599
    /// use product_publication::RetainedNativeArtifact;
    /// let _ = RetainedNativeArtifact::from_emitted_parts;
    /// ```
    pub fn from_native(
        image: native_artifact::FinishedNativeImage,
        application: NativeApplicationMetadata,
    ) -> Self {
        let (artifact, runtime_provisions) = image.into_parts();
        let product = match artifact {
            native_artifact::RequestedNativeArtifact::Direct(artifact) => {
                CompileProduct::RetainedNativeArtifact(NativeProduct {
                    artifact: artifact.into_retained(),
                    runtime_provisions,
                    application,
                })
            }
            native_artifact::RequestedNativeArtifact::DynamicElf(artifact) => {
                CompileProduct::RetainedDynamicElfArtifact(NativeProduct {
                    artifact: artifact.into_retained(),
                    runtime_provisions,
                    application,
                })
            }
            native_artifact::RequestedNativeArtifact::Alpha(artifact) => {
                CompileProduct::RetainedAlphaTape(NativeProduct {
                    artifact,
                    runtime_provisions,
                    application,
                })
            }
            native_artifact::RequestedNativeArtifact::Riscv64(artifact) => {
                CompileProduct::RetainedRiscv64(NativeProduct {
                    artifact,
                    runtime_provisions,
                    application,
                })
            }
            native_artifact::RequestedNativeArtifact::Wasm(artifact) => {
                CompileProduct::RetainedWasmArtifact(NativeProduct {
                    artifact: artifact.into_retained(),
                    runtime_provisions,
                    application,
                })
            }
        };
        Self {
            product,
            wrote_output: false,
        }
    }

    pub fn from_published_psi(
        artifact: std::sync::Arc<CanonicalTerminalArtifact>,
    ) -> Result<Self, &'static str> {
        if artifact.publication_metadata().is_none() {
            return Err("saving a program requires its checked publication");
        }
        Ok(Self {
            product: CompileProduct::PublishedPsi(artifact),
            wrote_output: false,
        })
    }
    pub fn from_runtime(program: native_artifact::AdmittedRuntimeProgram) -> Self {
        let (artifact, runtime_provisions) = program.into_parts();
        Self {
            product: CompileProduct::TerminalArtifact(TerminalProduct {
                artifact,
                runtime_provisions,
            }),
            wrote_output: false,
        }
    }

    pub const fn output_kind(&self) -> CompileOutputKind {
        self.product.kind()
    }

    pub const fn retained_native_artifact(&self) -> Option<&RetainedNativeArtifact> {
        match &self.product {
            CompileProduct::RetainedNativeArtifact(product) => Some(&product.artifact),
            CompileProduct::TerminalArtifact(_)
            | CompileProduct::PublishedPsi(_)
            | CompileProduct::RetainedDynamicElfArtifact(_)
            | CompileProduct::RetainedAlphaTape(_)
            | CompileProduct::RetainedRiscv64(_)
            | CompileProduct::RetainedWasmArtifact(_)
            | CompileProduct::NativeExecutable(_)
            | CompileProduct::DynamicElfExecutable(_)
            | CompileProduct::PublishedStandalone(_)
            | CompileProduct::WasmExecutable(_) => None,
        }
    }

    pub fn retained_native_program(&self) -> Option<RetainedNativeProgram<'_>> {
        match &self.product {
            CompileProduct::RetainedNativeArtifact(product) => Some(RetainedNativeProgram {
                artifact: product.artifact.psi_artifact(),
                identity: RetainedNativeProgramIdentity::Direct(product.artifact.identity()),
            }),
            CompileProduct::RetainedDynamicElfArtifact(product) => Some(RetainedNativeProgram {
                artifact: product.artifact.psi_artifact(),
                identity: RetainedNativeProgramIdentity::DynamicElf(product.artifact.identity()),
            }),
            CompileProduct::RetainedAlphaTape(product) => Some(RetainedNativeProgram {
                artifact: product.artifact.psi_artifact(),
                identity: RetainedNativeProgramIdentity::Alpha(product.artifact.identity()),
            }),
            CompileProduct::RetainedRiscv64(product) => Some(RetainedNativeProgram {
                artifact: product.artifact.psi_artifact(),
                identity: RetainedNativeProgramIdentity::Riscv64(product.artifact.identity()),
            }),
            CompileProduct::RetainedWasmArtifact(product) => Some(RetainedNativeProgram {
                artifact: product.artifact.psi_artifact(),
                identity: RetainedNativeProgramIdentity::Wasm(product.artifact.identity()),
            }),
            CompileProduct::TerminalArtifact(_)
            | CompileProduct::PublishedPsi(_)
            | CompileProduct::NativeExecutable(_)
            | CompileProduct::DynamicElfExecutable(_)
            | CompileProduct::PublishedStandalone(_)
            | CompileProduct::WasmExecutable(_) => None,
        }
    }

    pub const fn retained_dynamic_elf_artifact(&self) -> Option<&RetainedDynamicElfArtifact> {
        match &self.product {
            CompileProduct::RetainedDynamicElfArtifact(product) => Some(&product.artifact),
            CompileProduct::TerminalArtifact(_)
            | CompileProduct::PublishedPsi(_)
            | CompileProduct::RetainedNativeArtifact(_)
            | CompileProduct::RetainedAlphaTape(_)
            | CompileProduct::RetainedRiscv64(_)
            | CompileProduct::RetainedWasmArtifact(_)
            | CompileProduct::NativeExecutable(_)
            | CompileProduct::DynamicElfExecutable(_)
            | CompileProduct::PublishedStandalone(_)
            | CompileProduct::WasmExecutable(_) => None,
        }
    }

    pub const fn retained_alpha_tape(&self) -> Option<&AlphaTape> {
        match &self.product {
            CompileProduct::RetainedAlphaTape(product) => Some(&product.artifact),
            CompileProduct::TerminalArtifact(_)
            | CompileProduct::PublishedPsi(_)
            | CompileProduct::RetainedNativeArtifact(_)
            | CompileProduct::RetainedDynamicElfArtifact(_)
            | CompileProduct::RetainedRiscv64(_)
            | CompileProduct::RetainedWasmArtifact(_)
            | CompileProduct::NativeExecutable(_)
            | CompileProduct::DynamicElfExecutable(_)
            | CompileProduct::PublishedStandalone(_)
            | CompileProduct::WasmExecutable(_) => None,
        }
    }

    pub const fn retained_wasm_artifact(&self) -> Option<&RetainedWasmArtifact> {
        match &self.product {
            CompileProduct::RetainedWasmArtifact(product) => Some(&product.artifact),
            CompileProduct::TerminalArtifact(_)
            | CompileProduct::PublishedPsi(_)
            | CompileProduct::RetainedNativeArtifact(_)
            | CompileProduct::RetainedDynamicElfArtifact(_)
            | CompileProduct::RetainedAlphaTape(_)
            | CompileProduct::RetainedRiscv64(_)
            | CompileProduct::NativeExecutable(_)
            | CompileProduct::DynamicElfExecutable(_)
            | CompileProduct::PublishedStandalone(_)
            | CompileProduct::WasmExecutable(_) => None,
        }
    }

    fn record_component_publications(
        &mut self,
        receipts: Vec<native_artifact::NativeComponentPublicationReceipt>,
    ) -> Result<(), String> {
        let runtime = match &mut self.product {
            CompileProduct::RetainedDynamicElfArtifact(product) => {
                product.runtime_provisions.as_mut()
            }
            CompileProduct::RetainedWasmArtifact(product) => product.runtime_provisions.as_mut(),
            CompileProduct::RetainedNativeArtifact(product)
                if matches!(
                    product.artifact.target().object_format,
                    target::ObjectFormat::MachO | target::ObjectFormat::Coff
                ) =>
            {
                product.runtime_provisions.as_mut()
            }
            CompileProduct::RetainedNativeArtifact(_)
            | CompileProduct::TerminalArtifact(_)
            | CompileProduct::PublishedPsi(_)
            | CompileProduct::RetainedAlphaTape(_)
            | CompileProduct::RetainedRiscv64(_)
            | CompileProduct::NativeExecutable(_)
            | CompileProduct::DynamicElfExecutable(_)
            | CompileProduct::PublishedStandalone(_)
            | CompileProduct::WasmExecutable(_) => {
                return Err(
                    "component files require an ELF, Mach-O, Windows PE, or Wasm executable output"
                        .into(),
                );
            }
        }
        .ok_or("component publication lost its exact runtime product roster")?;
        runtime
            .record_component_publications(receipts)
            .map_err(str::to_owned)
    }

    pub fn validate_component_product_inputs(&self) -> Result<(), String> {
        let object = self
            .retained_native_artifact()
            .map(|artifact| artifact.object())
            .or_else(|| {
                self.retained_dynamic_elf_artifact()
                    .map(|artifact| artifact.object())
            });
        match object {
            Some(object) => {
                TerminalRuntimeProvisions::validate_root_object(object, self.runtime_provisions())
                    .map_err(str::to_owned)
            }
            None => self.runtime_provisions().map_or(Ok(()), |runtime| {
                runtime
                    .validate_component_product_roster()
                    .map_err(str::to_owned)
            }),
        }
    }

    pub fn validate_component_process_inputs(
        &self,
        executable: &std::path::Path,
    ) -> Result<(), String> {
        self.validate_component_product_inputs()?;
        if self
            .runtime_provisions()
            .is_none_or(|runtime| runtime.component_products().is_empty())
        {
            return Ok(());
        }
        if self.checked_native_executable_path() != Some(executable) {
            return Err(
                "internal compiler error: component process root does not match its native build record".into(),
            );
        }
        self.runtime_provisions()
            .ok_or("component process lost runtime provisions")?
            .validate_component_process_inputs(executable)
    }

    pub const fn runtime_provisions(&self) -> Option<&TerminalRuntimeProvisions> {
        match &self.product {
            CompileProduct::RetainedNativeArtifact(product) => product.runtime_provisions.as_ref(),
            CompileProduct::RetainedDynamicElfArtifact(product) => {
                product.runtime_provisions.as_ref()
            }
            CompileProduct::RetainedAlphaTape(product) => product.runtime_provisions.as_ref(),
            CompileProduct::RetainedRiscv64(product) => product.runtime_provisions.as_ref(),
            CompileProduct::PublishedStandalone(product) => product.runtime_provisions.as_ref(),
            CompileProduct::RetainedWasmArtifact(product) => product.runtime_provisions.as_ref(),
            CompileProduct::NativeExecutable(product) => product.runtime_provisions.as_ref(),
            CompileProduct::DynamicElfExecutable(product) => product.runtime_provisions.as_ref(),
            CompileProduct::WasmExecutable(product) => product.runtime_provisions.as_ref(),
            CompileProduct::TerminalArtifact(product) => Some(&product.runtime_provisions),
            CompileProduct::PublishedPsi(_) => None,
        }
    }

    pub fn application_name(&self) -> Option<&str> {
        self.product
            .application()
            .and_then(|application| application.name.as_deref())
    }

    pub fn application_intent(&self) -> Option<target::HostedApplicationIntent> {
        self.product
            .application()
            .and_then(|application| application.intent)
    }

    pub fn application_identifier(&self) -> Option<&target::ApplicationIdentifier> {
        self.product
            .application()
            .and_then(|application| application.identifier.as_ref())
    }

    pub fn artifact(&self) -> Option<&terminal_codec::CanonicalTerminalArtifact> {
        match &self.product {
            CompileProduct::PublishedPsi(artifact) => Some(artifact),
            CompileProduct::TerminalArtifact(product) => Some(product.artifact.artifact()),
            CompileProduct::RetainedNativeArtifact(_)
            | CompileProduct::RetainedDynamicElfArtifact(_)
            | CompileProduct::RetainedAlphaTape(_)
            | CompileProduct::RetainedRiscv64(_)
            | CompileProduct::RetainedWasmArtifact(_)
            | CompileProduct::NativeExecutable(_)
            | CompileProduct::DynamicElfExecutable(_)
            | CompileProduct::PublishedStandalone(_)
            | CompileProduct::WasmExecutable(_) => None,
        }
    }

    /// The contained admission of a runtime product made from saved Psi the
    /// host does not trust. Such a product runs only on the contained route.
    pub fn contained_artifact(&self) -> Option<&psi_authorization::ContainedTerminalArtifact> {
        match &self.product {
            CompileProduct::TerminalArtifact(product) => {
                product.artifact.authorization().contained()
            }
            CompileProduct::PublishedPsi(_)
            | CompileProduct::RetainedNativeArtifact(_)
            | CompileProduct::RetainedDynamicElfArtifact(_)
            | CompileProduct::RetainedAlphaTape(_)
            | CompileProduct::RetainedRiscv64(_)
            | CompileProduct::RetainedWasmArtifact(_)
            | CompileProduct::NativeExecutable(_)
            | CompileProduct::DynamicElfExecutable(_)
            | CompileProduct::PublishedStandalone(_)
            | CompileProduct::WasmExecutable(_) => None,
        }
    }

    pub fn into_retained_terminal_artifact(self) -> Option<RetainedTerminalArtifact> {
        match self.product {
            CompileProduct::TerminalArtifact(product) => Some(product.artifact),
            CompileProduct::PublishedPsi(_)
            | CompileProduct::RetainedNativeArtifact(_)
            | CompileProduct::RetainedDynamicElfArtifact(_)
            | CompileProduct::RetainedAlphaTape(_)
            | CompileProduct::RetainedRiscv64(_)
            | CompileProduct::RetainedWasmArtifact(_)
            | CompileProduct::NativeExecutable(_)
            | CompileProduct::DynamicElfExecutable(_)
            | CompileProduct::PublishedStandalone(_)
            | CompileProduct::WasmExecutable(_) => None,
        }
    }

    pub fn retain_psi_program(&self) -> Option<RetainedPsiProgram> {
        let artifact = match &self.product {
            CompileProduct::TerminalArtifact(product) => {
                std::sync::Arc::clone(product.artifact.shared_artifact())
            }
            CompileProduct::PublishedPsi(artifact) => std::sync::Arc::clone(artifact),
            CompileProduct::RetainedNativeArtifact(product) => {
                std::sync::Arc::clone(product.artifact.shared_psi_artifact())
            }
            CompileProduct::RetainedDynamicElfArtifact(product) => {
                std::sync::Arc::clone(product.artifact.shared_psi_artifact())
            }
            CompileProduct::RetainedAlphaTape(product) => product.artifact.psi_arc(),
            CompileProduct::RetainedRiscv64(product) => product.artifact.psi_arc(),
            CompileProduct::RetainedWasmArtifact(product) => product.artifact.psi_arc(),
            CompileProduct::NativeExecutable(_)
            | CompileProduct::DynamicElfExecutable(_)
            | CompileProduct::PublishedStandalone(_)
            | CompileProduct::WasmExecutable(_) => {
                return None;
            }
        };
        Some(RetainedPsiProgram {
            artifact,
            execution_provisions: self
                .runtime_provisions()
                .map(|runtime| runtime.execution().clone()),
        })
    }

    pub fn into_retained_psi_program(self) -> Option<RetainedPsiProgram> {
        match self.product {
            CompileProduct::TerminalArtifact(product) => Some(RetainedPsiProgram {
                artifact: std::sync::Arc::clone(product.artifact.shared_artifact()),
                execution_provisions: Some(product.runtime_provisions.execution().clone()),
            }),
            CompileProduct::PublishedPsi(artifact) => Some(RetainedPsiProgram {
                artifact,
                execution_provisions: None,
            }),
            CompileProduct::RetainedNativeArtifact(product) => Some(RetainedPsiProgram {
                artifact: std::sync::Arc::clone(product.artifact.shared_psi_artifact()),
                execution_provisions: product
                    .runtime_provisions
                    .as_ref()
                    .map(|runtime| runtime.execution().clone()),
            }),
            CompileProduct::RetainedDynamicElfArtifact(product) => Some(RetainedPsiProgram {
                artifact: std::sync::Arc::clone(product.artifact.shared_psi_artifact()),
                execution_provisions: product
                    .runtime_provisions
                    .as_ref()
                    .map(|runtime| runtime.execution().clone()),
            }),
            CompileProduct::RetainedAlphaTape(product) => Some(RetainedPsiProgram {
                artifact: product.artifact.psi_arc(),
                execution_provisions: product
                    .runtime_provisions
                    .as_ref()
                    .map(|runtime| runtime.execution().clone()),
            }),
            CompileProduct::RetainedRiscv64(product) => Some(RetainedPsiProgram {
                artifact: product.artifact.psi_arc(),
                execution_provisions: product
                    .runtime_provisions
                    .as_ref()
                    .map(|runtime| runtime.execution().clone()),
            }),
            CompileProduct::RetainedWasmArtifact(product) => Some(RetainedPsiProgram {
                artifact: product.artifact.psi_arc(),
                execution_provisions: product
                    .runtime_provisions
                    .as_ref()
                    .map(|runtime| runtime.execution().clone()),
            }),
            CompileProduct::NativeExecutable(_)
            | CompileProduct::DynamicElfExecutable(_)
            | CompileProduct::PublishedStandalone(_)
            | CompileProduct::WasmExecutable(_) => None,
        }
    }

    fn package_is_consistent(
        application: &NativeApplicationMetadata,
        executable: &ExecutablePublicationReceipt,
        package: &NativePackagePublicationReceipt,
    ) -> bool {
        let retained_identity_matches = application.name.as_deref()
            == Some(package.application_name())
            && application.identifier.as_ref() == Some(package.application_identifier());
        retained_identity_matches && package.binds_executable(executable)
    }

    fn checked_package_receipt(&self) -> Option<&NativePackagePublicationReceipt> {
        let CompileProduct::NativeExecutable(product) = &self.product else {
            return None;
        };
        let package = product.package.as_ref()?;
        Self::package_is_consistent(&product.application, &product.executable, package)
            .then_some(package)
    }

    pub fn checked_native_executable_path(&self) -> Option<&std::path::Path> {
        match &self.product {
            CompileProduct::NativeExecutable(product) => {
                if let Some(package) = product.package.as_ref()
                    && !Self::package_is_consistent(
                        &product.application,
                        &product.executable,
                        package,
                    )
                {
                    return None;
                }
                Some(product.executable.output_path())
            }
            CompileProduct::DynamicElfExecutable(product) => Some(product.executable.output_path()),
            CompileProduct::PublishedStandalone(product) => Some(&product.executable),
            CompileProduct::WasmExecutable(product) => Some(product.executable.output_path()),
            CompileProduct::TerminalArtifact(_)
            | CompileProduct::PublishedPsi(_)
            | CompileProduct::RetainedNativeArtifact(_)
            | CompileProduct::RetainedDynamicElfArtifact(_)
            | CompileProduct::RetainedAlphaTape(_)
            | CompileProduct::RetainedRiscv64(_)
            | CompileProduct::RetainedWasmArtifact(_) => None,
        }
    }

    pub fn checked_native_package_path(&self) -> Option<&std::path::Path> {
        self.checked_package_receipt()
            .map(NativePackagePublicationReceipt::package_root)
    }

    pub fn package_publication(&self) -> Option<&NativePackagePublicationReceipt> {
        self.checked_package_receipt()
    }

    fn record_native_publication(
        mut self,
        receipt: ExecutablePublicationReceipt,
        platform: Option<target::MachoPlatform>,
        build_dir: &Path,
    ) -> Result<Self, String> {
        const REFUSAL: &str = "native publication requires exactly one retained native artifact";
        let CompileProduct::RetainedNativeArtifact(product) = self.product else {
            return Err(REFUSAL.into());
        };
        if self.wrote_output {
            return Err(REFUSAL.into());
        }
        let NativeProduct {
            artifact,
            runtime_provisions,
            application,
        } = product;
        // Drop the final section views before unmapping and installing the file.
        let bytes = artifact.image().output().bytes.clone();
        artifact.parallel_drop();
        let package = if let Some(platform) = platform {
            let package = native_artifact::publish_apple_application_package(
                platform,
                build_dir,
                application
                    .name
                    .as_deref()
                    .ok_or("Apple package requires an application name")?,
                application
                    .identifier
                    .as_ref()
                    .ok_or("Apple package requires an application identifier")?,
                bytes,
                receipt.container_digest(),
            )?;
            if !Self::package_is_consistent(&application, &receipt, &package) {
                return Err("internal compiler error: Apple package manifest disagrees with the application identity or built executable".into());
            }
            Some(package)
        } else {
            bytes.install(receipt.output_path(), true)?;
            None
        };
        self.product = CompileProduct::NativeExecutable(PublishedNativeProduct {
            runtime_provisions,
            executable: receipt,
            package,
            application,
        });
        self.wrote_output = true;
        Ok(self)
    }

    fn record_dynamic_elf_publication(
        mut self,
        receipt: DynamicElfPublicationReceipt,
    ) -> Result<Self, String> {
        const REFUSAL: &str =
            "dynamic ELF publication requires exactly one retained dynamic ELF artifact";
        let CompileProduct::RetainedDynamicElfArtifact(product) = self.product else {
            return Err(REFUSAL.into());
        };
        if self.wrote_output {
            return Err(REFUSAL.into());
        }
        let NativeProduct {
            artifact,
            runtime_provisions,
            application,
        } = product;
        artifact.parallel_drop();
        self.product = CompileProduct::DynamicElfExecutable(PublishedNativeProduct {
            runtime_provisions,
            executable: receipt,
            package: (),
            application,
        });
        self.wrote_output = true;
        Ok(self)
    }

    fn record_wasm_publication(mut self, receipt: WasmPublicationReceipt) -> Result<Self, String> {
        const REFUSAL: &str = "wasm publication requires exactly one retained wasm artifact";
        let CompileProduct::RetainedWasmArtifact(product) = self.product else {
            return Err(REFUSAL.into());
        };
        if self.wrote_output {
            return Err(REFUSAL.into());
        }
        self.product = CompileProduct::WasmExecutable(product.published(receipt, ()));
        self.wrote_output = true;
        Ok(self)
    }

    fn record_terminal_publication(mut self) -> Result<Self, String> {
        if self.output_kind() != CompileOutputKind::TerminalArtifact || self.wrote_output {
            return Err(
                "internal compiler error: final build output requires exactly one compiled artifact".into(),
            );
        }
        self.wrote_output = true;
        Ok(self)
    }

    fn unpublished_psi(&self) -> Result<&std::sync::Arc<CanonicalTerminalArtifact>, String> {
        match &self.product {
            CompileProduct::PublishedPsi(artifact) if !self.wrote_output => Ok(artifact),
            CompileProduct::PublishedPsi(_)
            | CompileProduct::TerminalArtifact(_)
            | CompileProduct::RetainedNativeArtifact(_)
            | CompileProduct::RetainedDynamicElfArtifact(_)
            | CompileProduct::RetainedAlphaTape(_)
            | CompileProduct::RetainedRiscv64(_)
            | CompileProduct::RetainedWasmArtifact(_)
            | CompileProduct::NativeExecutable(_)
            | CompileProduct::DynamicElfExecutable(_)
            | CompileProduct::PublishedStandalone(_)
            | CompileProduct::WasmExecutable(_) => {
                Err("saving requires an unpublished portable program".into())
            }
        }
    }

    /// Publish one file after every target produces the same portable bytes.
    pub fn save_shared_psi(products: &mut [&mut Self], path: &Path) -> Result<(), String> {
        Self::save_shared_psi_with_quota(products, path, None)
    }

    /// Apply the caller's output quota to the encoded artifact before touching the destination.
    pub fn save_shared_psi_with_quota(
        products: &mut [&mut Self],
        path: &Path,
        maximum_bytes: Option<u64>,
    ) -> Result<(), String> {
        use platform_custody::record_file::RecordFileRoot;
        let (first, rest) = products
            .split_first()
            .ok_or("saving requires a portable program")?;
        let artifact = first.unpublished_psi()?;
        // Every other target must produce these same canonical bytes below.
        terminal_codec::admit_psi_publication(artifact.semantic_module())?;
        if !path
            .extension()
            .is_some_and(|ext| ext.eq_ignore_ascii_case("psi"))
        {
            return Err("saving requires an unpublished program and a .psi output file".into());
        }
        let bytes = artifact.to_bytes();
        if let Some(limit) = maximum_bytes
            && bytes.len() as u64 > limit
        {
            return Err(format!(
                "Psi artifact requires {} bytes, exceeding the {limit}-byte output quota",
                bytes.len()
            ));
        }
        let expected_manifest = artifact.manifest();
        let expected_identity = artifact.view().identity();
        for other in rest {
            let other = other.unpublished_psi()?;
            if !std::sync::Arc::ptr_eq(artifact, other) {
                let sections_match = other.with_encoded_sections(|sections| {
                    let mut offset = 0usize;
                    for section in sections {
                        let Some(end) = offset.checked_add(section.len()) else {
                            return false;
                        };
                        if bytes.get(offset..end) != Some(*section) {
                            return false;
                        }
                        offset = end;
                    }
                    offset == bytes.len()
                });
                if other.manifest() != expected_manifest
                    || other.view().identity() != expected_identity
                    || !sections_match
                {
                    return Err("the requested targets produce different Psi programs and cannot share one output file".into());
                }
            }
        }
        let parent = path
            .parent()
            .filter(|dir| !dir.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        let file = Path::new(path.file_name().ok_or("missing Psi output file name")?);
        std::fs::create_dir_all(parent).map_err(|error| {
            format!("cannot open output directory {}: {error}", parent.display())
        })?;
        let refuse = |error| format!("cannot save {}: {error:?}", path.display());
        let directory = RecordFileRoot::open_directory(parent).map_err(refuse)?;
        directory.publish_output(file, &bytes).map_err(refuse)?;
        for product in products {
            product.wrote_output = true;
        }
        Ok(())
    }

    /// Install the primary artifact and retain the receipts for these exact bytes.
    pub fn publish(self, root: &Path, build_dir: &Path) -> Result<Self, String> {
        if self.wrote_output {
            return Err("publication requires an unpublished product".into());
        }
        match self.output_kind() {
            CompileOutputKind::RetainedNativeArtifact => self.publish_native(build_dir),
            CompileOutputKind::TerminalArtifact => {
                let artifact = self.artifact().ok_or_else(|| {
                    "internal compiler error: final build output requires exactly one compiled artifact"
                        .to_owned()
                })?;
                terminal_codec::admit_psi_publication(artifact.semantic_module())?;
                crate::publish_psi(root, artifact, build_dir)?;
                self.record_terminal_publication()
            }
            _ => Err("compilation did not retain a publishable product".into()),
        }
    }
    fn publish_native(mut self, build_dir: &Path) -> Result<Self, String> {
        self.validate_component_product_inputs()?;
        let components = self
            .runtime_provisions()
            .map(|runtime| runtime.component_products())
            .unwrap_or_default();
        let root = self
            .retained_native_program()
            .ok_or("native publication requires a retained Psi program")?;
        // Native publication writes an executable image, not a portable `.psi`
        // file. Checked local fences are already verified under `Admission::Native`
        // during lowering; keep `admit_psi_publication` for saved `.psi` images.
        root.psi_artifact().admit_psi_preparation()?;
        for component in components {
            component.artifact().admit_psi_preparation()?;
        }
        if !components.is_empty() && self.retained_alpha_tape().is_some() {
            return Err("Alpha tapes cannot include linked components".into());
        }
        if let CompileProduct::RetainedAlphaTape(product) = self.product {
            let path = crate::publish_alpha_tape(&product.artifact, build_dir)?;
            self.product = CompileProduct::PublishedStandalone(
                product.published(std::sync::Arc::from(path), ()),
            );
            self.wrote_output = true;
            return Ok(self);
        }
        if let CompileProduct::RetainedRiscv64(product) = self.product {
            let application = &product.application;
            if application.intent == Some(target::HostedApplicationIntent::Gui)
                || application.subsystem != 3
                || application.identifier.is_some()
                || application.elf_interpreter.is_some()
                || application.foreign_shared_library.is_some()
            {
                return Err(
                    "linux_riscv64 supports only unsigned static console executables".into(),
                );
            }
            let path =
                crate::publish_riscv64(&product.artifact, application.name.as_deref(), build_dir)?;
            let bytes = product.artifact.bytes().clone();
            self.product = CompileProduct::PublishedStandalone(
                product.published(std::sync::Arc::from(path.as_path()), ()),
            );
            bytes.install(&path, true)?;
            self.wrote_output = true;
            return Ok(self);
        }
        let name = self
            .product
            .application()
            .filter(|application| application.foreign_shared_library.is_none())
            .and_then(|application| application.name.as_deref());
        if let Some(artifact) = self.retained_wasm_artifact() {
            let (receipt, companions) = crate::publish_wasm(artifact, name, components, build_dir)?;
            if !companions.is_empty() {
                self.record_component_publications(companions)?;
            }
            return self.record_wasm_publication(receipt);
        }
        if let Some(artifact) = self.retained_dynamic_elf_artifact() {
            let bytes = artifact.image().output().bytes.clone();
            let (receipt, companions) =
                crate::publish_dynamic_elf(artifact, name, components, build_dir)?;
            if !companions.is_empty() {
                self.record_component_publications(companions)?;
            }
            let path = receipt.output_path().to_owned();
            let published = self.record_dynamic_elf_publication(receipt)?;
            bytes.install(&path, true)?;
            return Ok(published);
        }
        let artifact = self.retained_native_artifact().ok_or_else(|| {
            "native publication requires exactly one retained native artifact".to_owned()
        })?;
        let published = crate::publish_executable(
            crate::ExecutableProduct {
                artifact,
                components,
                intent: self.application_intent(),
                name,
            },
            build_dir,
        )?;
        if !published.components.is_empty() {
            self.record_component_publications(published.components)?;
        }
        self.record_native_publication(published.receipt, published.package, build_dir)
    }
}

#[cfg(test)]
mod package_path_tests;
