// Authenticates the exact set of reachable terminal-authority leaves reviewed
// against a physical classification policy and an optional receiving permission
// policy, committing them into a deterministic `TerminalAuthorityClosureReviewReceipt`.
//
// Each `TerminalAuthorityClosureLeaf` binds a custody record (selected
// requirement, Build native binding, or checked program root), a role-tagged
// `TerminalMechanismIdentity` (defined in `mechanisms.rs`), its call-site
// origin, and the optional exercised/permitted authority dispositions.
// `TerminalAuthorityClosureLeaf::validate` enforces strict mechanism-to-origin
// pairing (for example, `CheckedBoundary` requires a non-zero context and a
// `NormalizedForeign` mechanism with a checked argument contract;
// `CheckedPhysical` pairs 1:1 with `CheckedPhysical` origin; `ProgramRoot`
// requires a checked root origin and forbids a permission axis) and verifies
// that every exercised class is permitted when a permission policy is active.
// `TerminalAuthorityClosureReviewReceipt::from_reviewed_leaves` canonically
// sorts the leaves, rejects duplicate keys or mixed permission-axis presence,
// and hashes the closure under `omega.terminal-authority.closure-review.v6\0`.
//
// Scope boundary: this crate owns only the receipt vocabulary, structural
// invariants, and canonical digest. Call-graph reachability and operation
// classification live in `provider-admission`.
//
// Inline `physical_leaf_tests` pin the published v6 BLAKE3 digest, independent
// classification vs. permission axes, and duplicate-site rejection.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]
use semantic_vocabulary::{TerminalAuthorityClass, TerminalAuthorityDisposition};

mod mechanisms;
pub use mechanisms::{
    CheckedPhysicalOperationIdentity, CheckedPhysicalTerminalMechanismIdentity,
    CheckedSyscallArgumentContractIdentity, NormalizedForeignArgumentContract,
    NormalizedForeignTerminalMechanismIdentity, SyscallTerminalMechanismIdentity,
    TableBindingAuthority, TerminalMechanismIdentity, terminal_mechanism_identity_bytes,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct TerminalAuthorityPolicyIdentity {
    version: u32,
    commitment: [u8; 32],
}

impl TerminalAuthorityPolicyIdentity {
    pub const fn from_parts(version: u32, commitment: [u8; 32]) -> Self {
        Self {
            version,
            commitment,
        }
    }

    pub const fn version(self) -> u32 {
        self.version
    }

    pub const fn commitment(self) -> [u8; 32] {
        self.commitment
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct TerminalAuthorityPermissionPolicyIdentity {
    version: u32,
    commitment: [u8; 32],
}

impl TerminalAuthorityPermissionPolicyIdentity {
    pub const fn from_parts(version: u32, commitment: [u8; 32]) -> Self {
        Self {
            version,
            commitment,
        }
    }

    pub const fn version(self) -> u32 {
        self.version
    }

    pub const fn commitment(self) -> [u8; 32] {
        self.commitment
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum TerminalAuthorityClosureLeafOrigin {
    SelectedBoundary,
    CheckedBoundary {
        machine: semantic_vocabulary::MachineId,
        site: semantic_vocabulary::InvocationSite,
        context: [u8; 32],
    },
    CheckedPhysical {
        machine: semantic_vocabulary::MachineId,
        operation: semantic_vocabulary::OperationId,
    },
    CheckedIntrinsic {
        machine: semantic_vocabulary::MachineId,
        operation: semantic_vocabulary::OperationId,
    },
    CheckedTerminator {
        machine: semantic_vocabulary::MachineId,
        edge: semantic_vocabulary::EdgeId,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum CheckedRootSite {
    Operation(
        semantic_vocabulary::MachineId,
        semantic_vocabulary::OperationId,
    ),
    Terminator(semantic_vocabulary::MachineId, semantic_vocabulary::EdgeId),
}

impl TerminalAuthorityClosureLeafOrigin {
    pub const fn checked_root_site(self) -> Option<CheckedRootSite> {
        match self {
            Self::SelectedBoundary | Self::CheckedBoundary { .. } => None,
            Self::CheckedPhysical { machine, operation }
            | Self::CheckedIntrinsic { machine, operation } => {
                Some(CheckedRootSite::Operation(machine, operation))
            }
            Self::CheckedTerminator { machine, edge } => {
                Some(CheckedRootSite::Terminator(machine, edge))
            }
        }
    }

    pub const fn is_checked_root(self) -> bool {
        matches!(
            self,
            Self::CheckedPhysical { .. }
                | Self::CheckedIntrinsic { .. }
                | Self::CheckedTerminator { .. }
        )
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TerminalAuthorityClosureCustody {
    SelectedRequirement {
        service_schema: build_providers::plans::ServiceSchemaDigest,
        requirement_identity: terminal_psi::TerminalIdentityIndex,
        declared_requirement_identity: terminal_psi::TerminalIdentityIndex,
        provider_plan: build_providers::plans::ProviderPlanDigest,
    },
    NativeBinding {
        service_schema: build_providers::plans::ServiceSchemaDigest,
        requirement_identity: terminal_psi::TerminalIdentityIndex,
        declared_requirement_identity: terminal_psi::TerminalIdentityIndex,
        receipt: [u8; 32],
    },
    ProgramRoot {
        service_identity: terminal_psi::TerminalIdentityIndex,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalAuthorityClosureLeaf {
    custody: TerminalAuthorityClosureCustody,
    mechanism: TerminalMechanismIdentity,
    origin: TerminalAuthorityClosureLeafOrigin, // Must pair with `mechanism` and `custody`; enforced by `validate`.
    exercised: Option<TerminalAuthorityDisposition>, // `Some` once classified; required whenever `permitted` is `Some`.
    permitted: Option<TerminalAuthorityDisposition>, // `Some` iff the enclosing receipt carries a `permission_policy`.
}

impl TerminalAuthorityClosureLeaf {
    pub fn new(
        service_schema: build_providers::plans::ServiceSchemaDigest,
        requirement_identity: terminal_psi::TerminalIdentityIndex,
        declared_requirement_identity: terminal_psi::TerminalIdentityIndex,
        provider_plan: build_providers::plans::ProviderPlanDigest,
        mechanism: TerminalMechanismIdentity,
        origin: TerminalAuthorityClosureLeafOrigin,
        exercised: Option<TerminalAuthorityDisposition>,
        permitted: Option<TerminalAuthorityDisposition>,
    ) -> Result<Self, TerminalAuthorityClosureReviewBuildError> {
        let leaf = Self {
            custody: TerminalAuthorityClosureCustody::SelectedRequirement {
                service_schema,
                requirement_identity,
                declared_requirement_identity,
                provider_plan,
            },
            mechanism,
            origin,
            exercised,
            permitted,
        };
        leaf.validate()?;
        Ok(leaf)
    }

    pub fn native_binding(
        service_schema: build_providers::plans::ServiceSchemaDigest,
        requirement_identity: terminal_psi::TerminalIdentityIndex,
        declared_requirement_identity: terminal_psi::TerminalIdentityIndex,
        receipt: [u8; 32],
        mechanism: TerminalMechanismIdentity,
        origin: TerminalAuthorityClosureLeafOrigin,
        exercised: Option<TerminalAuthorityDisposition>,
        permitted: Option<TerminalAuthorityDisposition>,
    ) -> Result<Self, TerminalAuthorityClosureReviewBuildError> {
        let leaf = Self {
            custody: TerminalAuthorityClosureCustody::NativeBinding {
                service_schema,
                requirement_identity,
                declared_requirement_identity,
                receipt,
            },
            mechanism,
            origin,
            exercised,
            permitted,
        };
        leaf.validate()?;
        Ok(leaf)
    }

    pub fn program_root(
        service_identity: terminal_psi::TerminalIdentityIndex,
        mechanism: TerminalMechanismIdentity,
        origin: TerminalAuthorityClosureLeafOrigin,
        exercised: Option<TerminalAuthorityDisposition>,
    ) -> Result<Self, TerminalAuthorityClosureReviewBuildError> {
        let leaf = Self {
            custody: TerminalAuthorityClosureCustody::ProgramRoot { service_identity },
            mechanism,
            origin,
            exercised,
            permitted: None,
        };
        leaf.validate()?;
        Ok(leaf)
    }

    fn validate(&self) -> Result<(), TerminalAuthorityClosureReviewBuildError> {
        if let TerminalAuthorityClosureLeafOrigin::CheckedBoundary { site, context, .. } =
            self.origin
            && (context == [0; 32]
                || matches!(site, semantic_vocabulary::InvocationSite::InvokeNoNormal(_))
                || !matches!(
                    self.mechanism,
                    TerminalMechanismIdentity::NormalizedForeign(foreign)
                        if matches!(foreign.argument_contract(),
                            NormalizedForeignArgumentContract::Checked(checked)
                                if !checked.is_zero())
                ))
        {
            return Err(TerminalAuthorityClosureReviewBuildError::MechanismOriginMismatch);
        }
        if matches!(
            self.mechanism,
            TerminalMechanismIdentity::CheckedPhysical(_)
        ) != matches!(
            self.origin,
            TerminalAuthorityClosureLeafOrigin::CheckedPhysical { .. }
        ) {
            return Err(TerminalAuthorityClosureReviewBuildError::MechanismOriginMismatch);
        }
        if matches!(
            self.origin,
            TerminalAuthorityClosureLeafOrigin::CheckedIntrinsic { .. }
                | TerminalAuthorityClosureLeafOrigin::CheckedTerminator { .. }
        ) && !matches!(
            self.mechanism,
            TerminalMechanismIdentity::CompilerIntrinsic(_)
        ) {
            return Err(TerminalAuthorityClosureReviewBuildError::MechanismOriginMismatch);
        }
        if matches!(self.custody, TerminalAuthorityClosureCustody::SelectedRequirement { declared_requirement_identity, .. } | TerminalAuthorityClosureCustody::NativeBinding { declared_requirement_identity, .. } if declared_requirement_identity.is_absent())
            || self.subject_identity().is_absent()
        {
            return Err(TerminalAuthorityClosureReviewBuildError::EmptyRequirement);
        }
        if matches!(
            self.custody,
            TerminalAuthorityClosureCustody::ProgramRoot { .. }
        ) {
            if !self.origin.is_checked_root() {
                return Err(TerminalAuthorityClosureReviewBuildError::MechanismOriginMismatch);
            }
            if self.permitted.is_some() {
                return Err(TerminalAuthorityClosureReviewBuildError::AdmissionAxisInconsistent);
            }
        }
        if matches!(self.custody, TerminalAuthorityClosureCustody::NativeBinding { receipt, .. } if receipt == [0; 32])
        {
            return Err(TerminalAuthorityClosureReviewBuildError::MechanismOriginMismatch);
        }
        if let Some(permitted) = &self.permitted {
            let exercised = self
                .exercised
                .as_ref()
                .ok_or(TerminalAuthorityClosureReviewBuildError::UnclassifiedAuthority)?;
            if let Some(class) = permitted.first_missing_class(exercised) {
                return Err(
                    TerminalAuthorityClosureReviewBuildError::ExercisedAuthorityNotPermitted {
                        class,
                    },
                );
            }
        }
        Ok(())
    }

    pub const fn custody(&self) -> TerminalAuthorityClosureCustody {
        self.custody
    }

    pub const fn subject_identity(&self) -> terminal_psi::TerminalIdentityIndex {
        match self.custody {
            TerminalAuthorityClosureCustody::SelectedRequirement {
                requirement_identity,
                ..
            }
            | TerminalAuthorityClosureCustody::NativeBinding {
                requirement_identity,
                ..
            } => requirement_identity,
            TerminalAuthorityClosureCustody::ProgramRoot { service_identity } => service_identity,
        }
    }

    pub const fn service_schema(&self) -> Option<build_providers::plans::ServiceSchemaDigest> {
        match self.custody {
            TerminalAuthorityClosureCustody::SelectedRequirement { service_schema, .. }
            | TerminalAuthorityClosureCustody::NativeBinding { service_schema, .. } => {
                Some(service_schema)
            }
            TerminalAuthorityClosureCustody::ProgramRoot { .. } => None,
        }
    }

    pub const fn provider_plan(&self) -> Option<build_providers::plans::ProviderPlanDigest> {
        match self.custody {
            TerminalAuthorityClosureCustody::SelectedRequirement { provider_plan, .. } => {
                Some(provider_plan)
            }
            TerminalAuthorityClosureCustody::ProgramRoot { .. }
            | TerminalAuthorityClosureCustody::NativeBinding { .. } => None,
        }
    }

    pub const fn native_binding_receipt(&self) -> Option<[u8; 32]> {
        match self.custody {
            TerminalAuthorityClosureCustody::NativeBinding { receipt, .. } => Some(receipt),
            TerminalAuthorityClosureCustody::ProgramRoot { .. }
            | TerminalAuthorityClosureCustody::SelectedRequirement { .. } => None,
        }
    }

    pub const fn origin(&self) -> TerminalAuthorityClosureLeafOrigin {
        self.origin
    }

    pub const fn mechanism(&self) -> TerminalMechanismIdentity {
        self.mechanism
    }

    pub const fn exercised(&self) -> Option<&TerminalAuthorityDisposition> {
        self.exercised.as_ref()
    }

    pub const fn permitted(&self) -> Option<&TerminalAuthorityDisposition> {
        self.permitted.as_ref()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalAuthorityClosureReviewReceipt {
    terminal_artifact_identity: [u8; 32],
    target: target::NativeTarget,
    selected_provider_closure: build_providers::selections::SelectedProviderClosureDigest,
    physical_policy: TerminalAuthorityPolicyIdentity,
    permission_policy: Option<TerminalAuthorityPermissionPolicyIdentity>,
    leaves: std::sync::Arc<[TerminalAuthorityClosureLeaf]>, // Canonically sorted and deduplicated by `same_closure_leaf_key`.
    identities: std::sync::Arc<terminal_psi::TerminalIdentityTable>, // Interning table backing all `TerminalIdentityIndex` fields in `leaves`.
    identity: [u8; 32], // Domain-separated `omega.terminal-authority.closure-review.v6\0` BLAKE3 digest.
}

impl TerminalAuthorityClosureReviewReceipt {
    pub fn from_reviewed_leaves(
        terminal_artifact_identity: [u8; 32],
        target: target::NativeTarget,
        selected_provider_closure: build_providers::selections::SelectedProviderClosureDigest,
        physical_policy: TerminalAuthorityPolicyIdentity,
        permission_policy: Option<TerminalAuthorityPermissionPolicyIdentity>,
        mut leaves: Vec<TerminalAuthorityClosureLeaf>,
        identities: &terminal_psi::TerminalIdentityTable,
    ) -> Result<Self, TerminalAuthorityClosureReviewBuildError> {
        leaves.sort_by(|left, right| compare_closure_leaves(left, right, identities));
        if leaves
            .windows(2)
            .any(|rows| same_closure_leaf_key(&rows[0], &rows[1]))
        {
            return Err(TerminalAuthorityClosureReviewBuildError::DuplicateRequirementLeaf);
        }
        if leaves
            .iter()
            .any(|leaf| leaf.permitted.is_some() != permission_policy.is_some())
        {
            return Err(TerminalAuthorityClosureReviewBuildError::AdmissionAxisInconsistent);
        }
        for leaf in &leaves {
            leaf.validate()?;
            if identities
                .text(leaf.subject_identity())
                .is_none_or(str::is_empty)
                || matches!(leaf.custody, TerminalAuthorityClosureCustody::SelectedRequirement { declared_requirement_identity, .. } | TerminalAuthorityClosureCustody::NativeBinding { declared_requirement_identity, .. } if identities.text(declared_requirement_identity).is_none_or(str::is_empty))
            {
                return Err(TerminalAuthorityClosureReviewBuildError::EmptyRequirement);
            }
        }
        let identity = terminal_authority_closure_review_identity(
            terminal_artifact_identity,
            target,
            selected_provider_closure,
            physical_policy,
            permission_policy,
            &leaves,
            identities,
        );
        Ok(Self {
            terminal_artifact_identity,
            target,
            selected_provider_closure,
            physical_policy,
            permission_policy,
            leaves: leaves.into(),
            identities: std::sync::Arc::new(identities.clone()),
            identity,
        })
    }

    pub fn identities(&self) -> &terminal_psi::TerminalIdentityTable {
        &self.identities
    }

    pub const fn terminal_artifact_identity(&self) -> [u8; 32] {
        self.terminal_artifact_identity
    }

    pub const fn target(&self) -> target::NativeTarget {
        self.target
    }

    pub const fn selected_provider_closure(
        &self,
    ) -> build_providers::selections::SelectedProviderClosureDigest {
        self.selected_provider_closure
    }

    pub const fn physical_policy(&self) -> TerminalAuthorityPolicyIdentity {
        self.physical_policy
    }

    pub const fn permission_policy(&self) -> Option<TerminalAuthorityPermissionPolicyIdentity> {
        self.permission_policy
    }

    pub fn leaves(&self) -> &[TerminalAuthorityClosureLeaf] {
        &self.leaves
    }

    pub const fn identity(&self) -> [u8; 32] {
        self.identity
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TerminalAuthorityClosureReviewBuildError {
    MechanismOriginMismatch,
    EmptyRequirement,
    DuplicateRequirementLeaf,
    AdmissionAxisInconsistent,
    UnclassifiedAuthority,
    ExercisedAuthorityNotPermitted { class: TerminalAuthorityClass },
}

fn compare_closure_leaves(
    left: &TerminalAuthorityClosureLeaf,
    right: &TerminalAuthorityClosureLeaf,
    identities: &terminal_psi::TerminalIdentityTable,
) -> std::cmp::Ordering {
    if matches!(
        left.custody,
        TerminalAuthorityClosureCustody::ProgramRoot { .. }
    ) && matches!(
        right.custody,
        TerminalAuthorityClosureCustody::ProgramRoot { .. }
    ) {
        return left
            .origin
            .checked_root_site()
            .cmp(&right.origin.checked_root_site())
            .then_with(|| {
                identities
                    .text(left.subject_identity())
                    .cmp(&identities.text(right.subject_identity()))
            })
            .then_with(|| {
                mechanisms::compare_terminal_mechanism_identity_bytes(
                    left.mechanism,
                    right.mechanism,
                )
            });
    }
    left.service_schema()
        .map(|schema| *schema.as_bytes())
        .cmp(&right.service_schema().map(|schema| *schema.as_bytes()))
        .then_with(|| {
            identities
                .text(left.subject_identity())
                .cmp(&identities.text(right.subject_identity()))
        })
        .then_with(|| {
            left.provider_plan()
                .map(|plan| *plan.as_bytes())
                .cmp(&right.provider_plan().map(|plan| *plan.as_bytes()))
        })
        .then_with(|| {
            left.native_binding_receipt()
                .cmp(&right.native_binding_receipt())
        })
        .then_with(|| left.origin.cmp(&right.origin))
        .then_with(|| {
            mechanisms::compare_terminal_mechanism_identity_bytes(left.mechanism, right.mechanism)
        })
}

fn same_closure_leaf_key(
    left: &TerminalAuthorityClosureLeaf,
    right: &TerminalAuthorityClosureLeaf,
) -> bool {
    match (left.custody, right.custody) {
        (
            TerminalAuthorityClosureCustody::ProgramRoot { .. },
            TerminalAuthorityClosureCustody::ProgramRoot { .. },
        ) => left.origin.checked_root_site() == right.origin.checked_root_site(),
        (
            TerminalAuthorityClosureCustody::SelectedRequirement {
                service_schema: left_schema,
                requirement_identity: left_requirement,
                provider_plan: left_plan,
                ..
            },
            TerminalAuthorityClosureCustody::SelectedRequirement {
                service_schema: right_schema,
                requirement_identity: right_requirement,
                provider_plan: right_plan,
                ..
            },
        ) => {
            left_schema == right_schema
                && left_requirement == right_requirement
                && left_plan == right_plan
                && left.origin == right.origin
        }
        (
            TerminalAuthorityClosureCustody::NativeBinding {
                service_schema: left_schema,
                requirement_identity: left_requirement,
                receipt: left_receipt,
                ..
            },
            TerminalAuthorityClosureCustody::NativeBinding {
                service_schema: right_schema,
                requirement_identity: right_requirement,
                receipt: right_receipt,
                ..
            },
        ) => {
            left_schema == right_schema
                && left_requirement == right_requirement
                && left_receipt == right_receipt
                && left.origin == right.origin
        }
        _ => false,
    }
}

fn terminal_authority_closure_review_identity(
    terminal_artifact_identity: [u8; 32],
    target: target::NativeTarget,
    selected_provider_closure: build_providers::selections::SelectedProviderClosureDigest,
    physical_policy: TerminalAuthorityPolicyIdentity,
    permission_policy: Option<TerminalAuthorityPermissionPolicyIdentity>,
    leaves: &[TerminalAuthorityClosureLeaf],
    identities: &terminal_psi::TerminalIdentityTable,
) -> [u8; 32] {
    let mut digest = wire::digest_encoder::DomainDigestEncoder::new(
        b"omega.terminal-authority.closure-review.v6\0",
    );
    digest.raw(&terminal_artifact_identity);
    digest.byte(match target.architecture {
        target::Architecture::Aarch64 => 0,
        target::Architecture::X86_64 => 1,
        target::Architecture::Wasm32 => 2,
        target::Architecture::Wasm64 => 3,
        target::Architecture::Alpha => 4,
        target::Architecture::Riscv64 => 5,
    });
    digest.byte(match target.object_format {
        target::ObjectFormat::Elf => 0,
        target::ObjectFormat::MachO => 1,
        target::ObjectFormat::Coff => 2,
        target::ObjectFormat::WasmModule => 3,
        target::ObjectFormat::WasmComponent => 4,
        target::ObjectFormat::AlphaTape => 5,
    });
    digest.raw(&(target.pointer_size as u64).to_be_bytes());
    digest.raw(&(target.pointer_alignment as u64).to_be_bytes());
    digest.raw(selected_provider_closure.as_bytes());
    digest.raw(&physical_policy.version().to_be_bytes());
    digest.raw(&physical_policy.commitment());
    match permission_policy {
        None => digest.byte(0),
        Some(permission_policy) => {
            digest.byte(1);
            digest.raw(&permission_policy.version().to_be_bytes());
            digest.raw(&permission_policy.commitment());
        }
    }
    digest.raw(&(leaves.len() as u64).to_be_bytes());
    for leaf in leaves {
        match leaf.custody {
            TerminalAuthorityClosureCustody::SelectedRequirement {
                service_schema,
                declared_requirement_identity,
                ..
            } => {
                digest.byte(0);
                digest.raw(service_schema.as_bytes());
                let declared = identities
                    .text(declared_requirement_identity)
                    .unwrap_or_default();
                digest.raw(&(declared.len() as u64).to_be_bytes());
                digest.raw(declared.as_bytes());
            }
            TerminalAuthorityClosureCustody::NativeBinding {
                service_schema,
                declared_requirement_identity,
                receipt,
                ..
            } => {
                digest.byte(2);
                digest.raw(service_schema.as_bytes());
                let declared = identities
                    .text(declared_requirement_identity)
                    .unwrap_or_default();
                digest.raw(&(declared.len() as u64).to_be_bytes());
                digest.raw(declared.as_bytes());
                digest.raw(&receipt);
            }
            TerminalAuthorityClosureCustody::ProgramRoot { .. } => digest.byte(1),
        }
        let requirement = identities.text(leaf.subject_identity()).unwrap_or_default();
        digest.raw(&(requirement.len() as u64).to_be_bytes());
        digest.raw(requirement.as_bytes());
        if let Some(provider_plan) = leaf.provider_plan() {
            digest.raw(provider_plan.as_bytes());
        }
        match leaf.origin {
            TerminalAuthorityClosureLeafOrigin::SelectedBoundary => digest.byte(0),
            TerminalAuthorityClosureLeafOrigin::CheckedBoundary {
                machine,
                site,
                context,
            } => {
                digest.byte(3);
                digest.raw(&machine.get().to_be_bytes());
                match site {
                    semantic_vocabulary::InvocationSite::Operation(operation) => {
                        digest.byte(0);
                        digest.raw(&operation.get().to_be_bytes());
                    }
                    semantic_vocabulary::InvocationSite::ExternalCompletion(edge) => {
                        digest.byte(1);
                        digest.raw(&edge.get().to_be_bytes());
                    }
                    semantic_vocabulary::InvocationSite::InvokeNoNormal(edge) => {
                        digest.byte(2);
                        digest.raw(&edge.get().to_be_bytes());
                    }
                    semantic_vocabulary::InvocationSite::Cleanup {
                        edge,
                        action_ordinal,
                    } => {
                        digest.byte(3);
                        digest.raw(&edge.get().to_be_bytes());
                        digest.raw(&action_ordinal.to_be_bytes());
                    }
                }
                digest.raw(&context);
            }
            TerminalAuthorityClosureLeafOrigin::CheckedPhysical { machine, operation } => {
                digest.byte(1);
                digest.raw(&machine.get().to_be_bytes());
                digest.raw(&operation.get().to_be_bytes());
            }
            TerminalAuthorityClosureLeafOrigin::CheckedIntrinsic { machine, operation } => {
                digest.byte(2);
                digest.raw(&machine.get().to_be_bytes());
                digest.raw(&operation.get().to_be_bytes());
            }
            TerminalAuthorityClosureLeafOrigin::CheckedTerminator { machine, edge } => {
                digest.byte(4);
                digest.raw(&machine.get().to_be_bytes());
                digest.raw(&edge.get().to_be_bytes());
            }
        }
        mechanisms::encode_terminal_mechanism_identity_to_digest(&mut digest, leaf.mechanism);
        match &leaf.exercised {
            None => digest.byte(0),
            Some(exercised) => {
                digest.byte(1);
                encode_authority_classes(&mut digest, exercised);
            }
        }
        match &leaf.permitted {
            None => digest.byte(0),
            Some(permitted) => {
                digest.byte(1);
                encode_authority_classes(&mut digest, permitted);
            }
        }
    }
    digest.finish()
}

fn encode_authority_classes(
    digest: &mut wire::digest_encoder::DomainDigestEncoder,
    disposition: &TerminalAuthorityDisposition,
) {
    digest.raw(&(disposition.classes().len() as u64).to_be_bytes());
    for class in disposition.classes() {
        digest.byte(class.canonical_tag());
    }
}

#[cfg(test)]
mod physical_leaf_tests {
    use super::*;

    #[test]
    fn physical_classification_and_receiver_permission_are_independent() {
        let mut identities = terminal_psi::TerminalIdentityTable::default().into_builder();
        let requirement = identities.intern("PortSequence::emit");
        let identities = identities.build();
        let profile = target::TargetProfile::LinuxX64;
        let port_io = TerminalAuthorityDisposition::from_classes([TerminalAuthorityClass::PortIo]);
        let leaf = |exercised, permitted| {
            TerminalAuthorityClosureLeaf::new(
                build_providers::plans::ServiceSchemaDigest::from_digest([1; 32]),
                requirement,
                requirement,
                build_providers::plans::ProviderPlanDigest::from_digest([2; 32]),
                CheckedPhysicalTerminalMechanismIdentity::port_write(profile, 0x3f8).into(),
                TerminalAuthorityClosureLeafOrigin::CheckedPhysical {
                    machine: semantic_vocabulary::MachineId::new(1).unwrap(),
                    operation: semantic_vocabulary::OperationId::new(2).unwrap(),
                },
                exercised,
                permitted,
            )
        };
        let review = |leaf, permission| {
            TerminalAuthorityClosureReviewReceipt::from_reviewed_leaves(
                [3; 32],
                profile.native_target(),
                build_providers::selections::SelectedProviderPlanFacts::default().identity_digest(),
                TerminalAuthorityPolicyIdentity::from_parts(1, [5; 32]),
                permission,
                vec![leaf],
                &identities,
            )
        };
        let classified = leaf(Some(port_io.clone()), None).unwrap();
        let granted = leaf(Some(port_io.clone()), Some(port_io.clone())).unwrap();
        let policy = Some(TerminalAuthorityPermissionPolicyIdentity::from_parts(
            1, [6; 32],
        ));
        assert_ne!(
            review(classified.clone(), None).unwrap().identity(),
            review(granted.clone(), policy).unwrap().identity(),
        );
        assert_eq!(
            review(classified, policy),
            Err(TerminalAuthorityClosureReviewBuildError::AdmissionAxisInconsistent)
        );
        assert_eq!(
            review(granted, None),
            Err(TerminalAuthorityClosureReviewBuildError::AdmissionAxisInconsistent)
        );
        assert_eq!(
            leaf(None, Some(port_io.clone())),
            Err(TerminalAuthorityClosureReviewBuildError::UnclassifiedAuthority)
        );
        assert_eq!(
            leaf(
                Some(port_io),
                Some(TerminalAuthorityDisposition::from_classes([]))
            ),
            Err(
                TerminalAuthorityClosureReviewBuildError::ExercisedAuthorityNotPermitted {
                    class: TerminalAuthorityClass::PortIo
                }
            ),
        );
    }

    #[test]
    fn physical_sites_distinguish_events_without_allowing_mechanism_substitution() {
        let mut identities = terminal_psi::TerminalIdentityTable::default().into_builder();
        let requirement = identities.intern("PortSequence::emit");
        let identities = identities.build();
        let machine = semantic_vocabulary::MachineId::new(1).unwrap();
        let operation = semantic_vocabulary::OperationId::new(2).unwrap();
        let schema = build_providers::plans::ServiceSchemaDigest::from_digest([1; 32]);
        let plan = build_providers::plans::ProviderPlanDigest::from_digest([2; 32]);
        let profile = target::TargetProfile::LinuxX64;
        let leaf = |operation, port| {
            TerminalAuthorityClosureLeaf::new(
                schema,
                requirement,
                requirement,
                plan,
                CheckedPhysicalTerminalMechanismIdentity::port_write(profile, port).into(),
                TerminalAuthorityClosureLeafOrigin::CheckedPhysical { machine, operation },
                None,
                None,
            )
            .unwrap()
        };
        let receipt = |leaves| {
            TerminalAuthorityClosureReviewReceipt::from_reviewed_leaves(
                [3; 32],
                profile.native_target(),
                build_providers::selections::SelectedProviderPlanFacts::default().identity_digest(),
                TerminalAuthorityPolicyIdentity::from_parts(1, [5; 32]),
                None,
                leaves,
                &identities,
            )
        };
        let first = leaf(operation, 0x3f8);
        let next_operation = semantic_vocabulary::OperationId::new(3).unwrap();
        let second = leaf(next_operation, 0x2f8);
        let ordered = receipt(vec![first.clone(), second.clone()]).unwrap();
        // The published v6 BLAKE3 digest binds the sorted leaves to this selected closure.
        assert_eq!(
            ordered.identity(),
            [
                0xd1, 0x74, 0x22, 0xeb, 0xe4, 0x6e, 0xe4, 0x6c, 0x07, 0xfa, 0x47, 0xfd, 0xb6, 0x72,
                0xcf, 0x31, 0xdf, 0x2f, 0x1d, 0xe2, 0x0b, 0xeb, 0x75, 0x7b, 0xaf, 0x8c, 0x8a, 0xac,
                0x00, 0xcc, 0xdf, 0xf6
            ]
        );
        assert_eq!(
            receipt(vec![]).unwrap().identity(),
            [
                0xbb, 0x55, 0xca, 0x7d, 0x9e, 0xb0, 0xa0, 0x68, 0x95, 0x20, 0xbf, 0x35, 0x4e, 0xb6,
                0x71, 0x4b, 0x37, 0xde, 0xd2, 0x70, 0x55, 0x25, 0x32, 0xd8, 0xc0, 0x56, 0xe4, 0xae,
                0xb1, 0x8c, 0x93, 0xdd
            ]
        );
        assert_eq!(ordered, receipt(vec![second, first.clone()]).unwrap());
        assert_ne!(
            ordered.identity(),
            receipt(vec![first.clone()]).unwrap().identity()
        );
        assert_eq!(
            receipt(vec![first, leaf(operation, 0x2f8)]),
            Err(TerminalAuthorityClosureReviewBuildError::DuplicateRequirementLeaf)
        );
        assert_eq!(
            TerminalAuthorityClosureLeaf::new(
                schema,
                requirement,
                requirement,
                plan,
                CheckedPhysicalTerminalMechanismIdentity::port_write(profile, 0x3f8).into(),
                TerminalAuthorityClosureLeafOrigin::SelectedBoundary,
                None,
                None,
            ),
            Err(TerminalAuthorityClosureReviewBuildError::MechanismOriginMismatch)
        );
    }

    #[test]
    fn distinct_checked_terminator_leaves_order_independently_and_reject_duplicate_edge() {
        let mut builder = terminal_psi::TerminalIdentityTableBuilder::default();
        let service = builder.intern("MachineControl");
        let identities = builder.build();
        let profile = target::TargetProfile::UefiX64;
        let machine = semantic_vocabulary::MachineId::new(1).unwrap();
        let first_edge = semantic_vocabulary::EdgeId::new(1).unwrap();
        let second_edge = semantic_vocabulary::EdgeId::new(2).unwrap();
        let leaf = |edge, kind| {
            let intrinsic =
                native_intrinsics::CompilerIntrinsicExecutionIdentity::checked_register(
                    terminal_psi::RegisterOperation::PrivilegeExit(kind),
                )
                .expect("privilege exit intrinsic");
            TerminalAuthorityClosureLeaf::program_root(
                service,
                intrinsic.into(),
                TerminalAuthorityClosureLeafOrigin::CheckedTerminator { machine, edge },
                None,
            )
            .unwrap()
        };
        let receipt = |leaves| {
            TerminalAuthorityClosureReviewReceipt::from_reviewed_leaves(
                [3; 32],
                profile.native_target(),
                build_providers::selections::SelectedProviderPlanFacts::default().identity_digest(),
                TerminalAuthorityPolicyIdentity::from_parts(1, [5; 32]),
                None,
                leaves,
                &identities,
            )
        };
        let iret_leaf = leaf(
            first_edge,
            terminal_psi::PrivilegeExitKind::InterruptReturnFullContext,
        );
        let sysret_leaf = leaf(
            second_edge,
            terminal_psi::PrivilegeExitKind::SystemReturnFullContext,
        );
        let ordered = receipt(vec![iret_leaf.clone(), sysret_leaf.clone()]).unwrap();
        assert_eq!(
            ordered,
            receipt(vec![sysret_leaf, iret_leaf.clone()]).unwrap()
        );
        assert_eq!(
            receipt(vec![
                iret_leaf,
                leaf(
                    first_edge,
                    terminal_psi::PrivilegeExitKind::SystemReturnFullContext,
                ),
            ]),
            Err(TerminalAuthorityClosureReviewBuildError::DuplicateRequirementLeaf)
        );
    }
}
