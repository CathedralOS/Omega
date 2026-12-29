// We define the portable consent vocabulary a Build presents to its receiving
// host before executing restricted operations: confined program launches
// (`RestrictedProgramLaunch`), UDP datagram sends/receives (`SendDatagram`,
// `ReceiveDatagram`), and scoped or unscoped real-filesystem execution
// (`RestrictedBuildGrant`, `RestrictedBuildBounds`).
//
// Scope boundary: this crate describes what is being requested and serializes
// portable approval keys; it does not prompt users, persist consent decisions,
// or execute host operations.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

#[path = "../../../inputs/trees/trees.rs"]
pub mod build_output;
#[path = "../filesystem/filesystem_authority.rs"]
pub mod filesystem_authority;
#[doc(hidden)]
#[path = "../../../inputs/sorted_slice.rs"]
pub mod sorted_slice;
#[path = "../../../../../package-manager/source-acquisition/source_acquisition.rs"]
pub mod source_acquisition;

use build_model::contracts::BuildEvaluationSponsorLimits;
use build_output::BuildCapturedSourceInventory;
use std::sync::Arc;

/// The source occurrence identified by the host asking for a package decision.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RestrictedBuildSubject {
    Root,
    Dependency {
        digest: [u8; 32],
        description: Arc<str>,
    },
}

/// The checked executable and selected entry that would perform a restricted
/// operation during this review. Portable policy records the operation itself.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RestrictedBuildSite {
    pub subject: Option<RestrictedBuildSubject>,
    pub program: [u8; 32],
    pub entry: Arc<str>,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub enum RestrictedBuildOperation {
    ProgramLaunch(Arc<RestrictedProgramLaunch>),
    SendDatagram,
    ReceiveDatagram,
    ScopedFilesystemExecution, // Execute against scoped real filesystem read/write roots.
    UnscopedFilesystemExecution, // Execute against the real filesystem without path grants.
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum DatagramAccess {
    Send,
    ReceiveReply,
}

impl RestrictedBuildOperation {
    /// Physical network authority classes implied by live Build datagram
    /// operations. Because the Build supplies the destination peer at runtime,
    /// both host-stack and off-machine transmission apply.
    pub fn datagram_physical_authority(
        &self,
    ) -> Option<&'static [semantic_vocabulary::TerminalAuthorityClass]> {
        use semantic_vocabulary::TerminalAuthorityClass::{
            HostNetworkStack, OffMachineNetworkTransmit,
        };
        match self {
            Self::SendDatagram | Self::ReceiveDatagram => {
                Some(&[HostNetworkStack, OffMachineNetworkTransmit])
            }
            Self::ProgramLaunch(_)
            | Self::ScopedFilesystemExecution
            | Self::UnscopedFilesystemExecution => None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, record_storage::Record)]
pub enum RestrictedBuildGrantRoot {
    SourceInventory, // Package's source inventory.
    StagedOutput,    // Activation's staged build-output tree.
    Other(u32),      // Compiler-issued grant root identity.
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct RestrictedBuildGrant {
    root: RestrictedBuildGrantRoot,
    narrowed: bool, // Canonical metadata index narrows every operation to captured membership and kind.
    captured: Option<BuildCapturedSourceInventory>, // Immutable captured inventory bound to the root, when one exists.
}

impl RestrictedBuildGrant {
    #[doc(hidden)]
    pub const fn from_retained(
        root: RestrictedBuildGrantRoot,
        narrowed: bool,
        captured: Option<BuildCapturedSourceInventory>,
    ) -> Self {
        Self {
            root,
            narrowed,
            captured,
        }
    }

    pub const fn root(&self) -> RestrictedBuildGrantRoot {
        self.root
    }

    pub const fn narrowed(&self) -> bool {
        self.narrowed
    }

    pub const fn captured(&self) -> Option<BuildCapturedSourceInventory> {
        self.captured
    }
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct RestrictedBuildBounds {
    filesystem_sponsor_limits: Option<filesystem_authority::FilesystemSponsorLimits>,
    evaluation_sponsor_limits: Option<BuildEvaluationSponsorLimits>,
    required_outputs: Vec<Vec<u8>>,
    artifact_only: bool,
}

impl RestrictedBuildBounds {
    #[doc(hidden)]
    pub const fn from_retained(
        filesystem_sponsor_limits: Option<filesystem_authority::FilesystemSponsorLimits>,
        evaluation_sponsor_limits: Option<BuildEvaluationSponsorLimits>,
        required_outputs: Vec<Vec<u8>>,
        artifact_only: bool,
    ) -> Self {
        Self {
            filesystem_sponsor_limits,
            evaluation_sponsor_limits,
            required_outputs,
            artifact_only,
        }
    }

    pub const fn filesystem_sponsor_limits(
        &self,
    ) -> Option<filesystem_authority::FilesystemSponsorLimits> {
        self.filesystem_sponsor_limits
    }

    pub const fn evaluation_sponsor_limits(&self) -> Option<BuildEvaluationSponsorLimits> {
        self.evaluation_sponsor_limits
    }

    pub fn required_outputs(&self) -> &[Vec<u8>] {
        &self.required_outputs
    }

    pub const fn artifact_only(&self) -> bool {
        self.artifact_only
    }
}

/// Portable review meaning for one bound executable grant. The installed image
/// digest pins its bytes at grant creation.
#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct RestrictedProgramLaunch {
    pub logical_path: Arc<str>,
    pub image_blake3: [u8; 32], // BLAKE3 digest of the executable image pinned when the grant was created.
    pub readable: Vec<Vec<u8>>, // Canonical relative input paths granted read-only.
    pub writable: Vec<Vec<u8>>, // Canonical relative output paths granted for staging.
    pub timeout_ms: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct RestrictedBuildRequest {
    /// The checked path is evidence for the current proposal. Persistent
    /// approval compares the operation, resources, bounds and profiles.
    call_path: Option<Arc<str>>,
    operation: RestrictedBuildOperation,
    read_grants: Vec<RestrictedBuildGrant>,
    write_grants: Vec<RestrictedBuildGrant>,
    bounds: RestrictedBuildBounds,
    build_execution_profile: Option<target::TargetProfile>,
    selected_target_profile: Option<target::TargetProfile>,
}

impl RestrictedBuildRequest {
    pub fn for_program(
        program: RestrictedProgramLaunch,
        bounds: RestrictedBuildBounds,
        profile: Option<target::TargetProfile>,
    ) -> Self {
        Self {
            call_path: None,
            operation: RestrictedBuildOperation::ProgramLaunch(Arc::new(program)),
            read_grants: Vec::new(),
            write_grants: Vec::new(),
            bounds,
            build_execution_profile: profile,
            selected_target_profile: None,
        }
    }

    pub fn for_udp(
        access: DatagramAccess,
        call_path: Arc<str>,
        bounds: RestrictedBuildBounds,
        profile: Option<target::TargetProfile>,
    ) -> Self {
        let operation = match access {
            DatagramAccess::Send => RestrictedBuildOperation::SendDatagram,
            DatagramAccess::ReceiveReply => RestrictedBuildOperation::ReceiveDatagram,
        };
        Self {
            call_path: Some(call_path),
            operation,
            read_grants: Vec::new(),
            write_grants: Vec::new(),
            bounds,
            build_execution_profile: profile,
            selected_target_profile: None,
        }
    }

    pub fn call_path(&self) -> Option<&str> {
        self.call_path.as_deref()
    }

    pub const fn operation(&self) -> &RestrictedBuildOperation {
        &self.operation
    }

    pub fn read_grants(&self) -> &[RestrictedBuildGrant] {
        &self.read_grants
    }

    pub fn write_grants(&self) -> &[RestrictedBuildGrant] {
        &self.write_grants
    }

    pub const fn bounds(&self) -> &RestrictedBuildBounds {
        &self.bounds
    }

    pub const fn build_execution_profile(&self) -> Option<target::TargetProfile> {
        self.build_execution_profile
    }

    pub const fn selected_target_profile(&self) -> Option<target::TargetProfile> {
        self.selected_target_profile
    }

    #[doc(hidden)]
    pub const fn from_retained(
        operation: RestrictedBuildOperation,
        read_grants: Vec<RestrictedBuildGrant>,
        write_grants: Vec<RestrictedBuildGrant>,
        bounds: RestrictedBuildBounds,
        build_execution_profile: Option<target::TargetProfile>,
        selected_target_profile: Option<target::TargetProfile>,
    ) -> Self {
        Self {
            call_path: None,
            operation,
            read_grants,
            write_grants,
            bounds,
            build_execution_profile,
            selected_target_profile,
        }
    }

    #[must_use]
    pub const fn for_target(mut self, profile: Option<target::TargetProfile>) -> Self {
        self.selected_target_profile = profile;
        self
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use target::TargetProfile::{LinuxArm64, LinuxX64};

    #[test]
    fn assigning_a_product_target_preserves_the_required_grants_and_execution_profile() {
        let request = RestrictedBuildRequest::from_retained(
            RestrictedBuildOperation::ScopedFilesystemExecution,
            vec![RestrictedBuildGrant::from_retained(
                RestrictedBuildGrantRoot::SourceInventory,
                true,
                None,
            )],
            vec![RestrictedBuildGrant::from_retained(
                RestrictedBuildGrantRoot::StagedOutput,
                false,
                None,
            )],
            RestrictedBuildBounds::from_retained(None, None, vec![b"release.img".to_vec()], true),
            Some(LinuxX64),
            None,
        );
        let scoped = request.clone().for_target(Some(LinuxArm64));
        assert_eq!(scoped.selected_target_profile(), Some(LinuxArm64));
        assert_eq!(scoped.build_execution_profile(), Some(LinuxX64));
        assert_eq!(scoped.read_grants(), request.read_grants());
        assert_eq!(scoped.write_grants(), request.write_grants());
        assert_eq!(scoped.bounds(), request.bounds());
    }

    #[test]
    fn datagram_operations_report_host_and_off_machine_network_authority() {
        use semantic_vocabulary::TerminalAuthorityClass::{
            HostNetworkStack, OffMachineNetworkTransmit,
        };
        for operation in [
            RestrictedBuildOperation::SendDatagram,
            RestrictedBuildOperation::ReceiveDatagram,
        ] {
            assert_eq!(
                operation.datagram_physical_authority(),
                Some(&[HostNetworkStack, OffMachineNetworkTransmit][..])
            );
        }
        assert_eq!(
            RestrictedBuildOperation::ScopedFilesystemExecution.datagram_physical_authority(),
            None
        );
    }
}
