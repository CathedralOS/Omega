// Borrows admitted artifact, target, and native-scope custody behind a capability-gated issuer token.

//! Runtime capture borrows admitted artifact and selection custody, not the
//! executable abstract graph. Only `verified-optimization-input` holds the
//! issuer token that lends this projection; its private fields preserve the
//! association admission established.
//!
//! ```compile_fail,E0308
//! fn forge_runtime_input<'a>(
//!     artifact: &'a psi_authorization::AdmittedTerminalArtifact,
//!     entry: semantic_vocabulary::MachineId,
//!     borrowed_storage: &'a runtime_abi::NativeBorrowedStorageLayouts,
//! ) {
//!     let _ = published_runtime_input::AdmittedRuntimeInput::issue(
//!         (),
//!         published_runtime_input::AdmittedRuntimeInputParts {
//!             artifact,
//!             entry,
//!             boundaries: &[],
//!             borrowed_storage,
//!             target: None,
//!             scalar_applications: None,
//!             native_scope: None,
//!         },
//!     );
//! }
//! ```

use crate::issuer::RuntimeInputIssuer;
use psi_authorization::AdmittedTerminalArtifact;
use psi_scalar_applications::AdmittedScalarApplications;
use psi_target_layouts::TerminalTargetContext;
use semantic_vocabulary::MachineId;
use target_bound_program::{NativeExecutionScope, ScopedProviderSelection};

#[derive(Clone, Copy)]
pub struct AdmittedRuntimeInputParts<'input> {
    pub artifact: &'input AdmittedTerminalArtifact,
    pub entry: MachineId,
    pub boundaries: &'input [terminal_psi::BoundaryMachineDeclaration],
    pub borrowed_storage: &'input runtime_abi::NativeBorrowedStorageLayouts,
    pub target: Option<&'input TerminalTargetContext>,
    pub scalar_applications: Option<&'input AdmittedScalarApplications>,
    pub native_scope: Option<&'input NativeExecutionScope>,
}

#[derive(Clone, Copy)]
pub struct AdmittedRuntimeInput<'input> {
    artifact: &'input AdmittedTerminalArtifact, // Admitted artifact whose manifest and module anchor all checks.
    entry: MachineId, // Physical or semantic entry machine bound by admission.
    boundaries: &'input [terminal_psi::BoundaryMachineDeclaration], // Canonical boundary declarations for host matching.
    borrowed_storage: &'input runtime_abi::NativeBorrowedStorageLayouts, // Admitted borrowed-storage geometry.
    target: Option<&'input TerminalTargetContext>, // Target context when lowered for a concrete deployment.
    scalar_applications: Option<&'input AdmittedScalarApplications>, // Completed scalar applications if present.
    native_scope: Option<&'input NativeExecutionScope>, // Lowered scope binding provider selection and native bindings.
}

impl<'input> AdmittedRuntimeInput<'input> {
    pub const fn issue(
        _issuer: RuntimeInputIssuer,
        parts: AdmittedRuntimeInputParts<'input>,
    ) -> Self {
        Self {
            artifact: parts.artifact,
            entry: parts.entry,
            boundaries: parts.boundaries,
            borrowed_storage: parts.borrowed_storage,
            target: parts.target,
            scalar_applications: parts.scalar_applications,
            native_scope: parts.native_scope,
        }
    }
}

impl AdmittedRuntimeInput<'_> {
    pub(super) fn borrowed_storage(&self) -> &runtime_abi::NativeBorrowedStorageLayouts {
        self.borrowed_storage
    }

    pub(super) fn require_native_providers(
        &self,
        providers: &ScopedProviderSelection,
        bindings: &native_binding_admission::RetainedNativeBindings,
    ) -> Result<&NativeExecutionScope, String> {
        providers
            .authorization()
            .require_artifact(self.artifact.artifact())
            .map_err(|error| error.to_string())?;
        let scope = self
            .native_scope
            .ok_or("runtime provisions require the lowered native execution scope")?;
        if scope != providers.scope()
            || scope.source_native_bindings() != bindings.identity_digest()
        {
            return Err(
                "runtime providers differ from their lowered artifact, selection or native bindings"
                    .into(),
            );
        }
        Ok(scope)
    }

    pub fn identity(&self) -> terminal_psi::TerminalPsiIdentity {
        self.artifact.artifact().view().identity()
    }

    pub fn manifest_identity(&self) -> [u8; 32] {
        *self.artifact.artifact().manifest().identity().as_bytes()
    }

    pub const fn entry(&self) -> MachineId {
        self.entry
    }

    pub const fn boundary_machines(&self) -> &[terminal_psi::BoundaryMachineDeclaration] {
        self.boundaries
    }

    pub fn module(&self) -> &terminal_psi::TerminalModule {
        self.artifact.artifact().semantic_module()
    }

    pub const fn target_context(&self) -> Option<&TerminalTargetContext> {
        self.target
    }

    pub const fn scalar_applications(&self) -> Option<&AdmittedScalarApplications> {
        self.scalar_applications
    }
}
