// We define the portable consent vocabulary a Build presents to its receiving
// host before executing restricted operations: confined program launches
// (`RestrictedProgramLaunch`), fixed-peer UDP datagrams (`BuildNetworkPeer`),
// and scoped or unscoped real-filesystem execution (`RestrictedBuildGrant`,
// `RestrictedBuildBounds`). Every wire-persisted record re-validates its
// invariants on `Record::read` (for instance, `BuildNetworkPeer::new` rejects
// unspecified addresses, port 0, nonzero IPv6 flowinfo, and payloads above
// 65,507 bytes) so forged wire bytes cannot widen an approval.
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
#[path = "../../../../../package-manager/source-acquisition/source_acquisition.rs"]
pub mod source_acquisition;

use build_model::contracts::BuildEvaluationSponsorLimits;
use build_output::BuildCapturedSourceInventory;

/// The source occurrence identified by the host asking for a package decision.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RestrictedBuildSubject {
    Root,
    Dependency {
        digest: [u8; 32],
        description: String,
    },
}

/// The checked executable and selected entry that would perform a restricted
/// operation during this review. Portable policy records the operation itself.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RestrictedBuildSite {
    pub subject: Option<RestrictedBuildSubject>,
    pub program: [u8; 32],
    pub entry: String,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub enum RestrictedBuildOperation {
    ProgramLaunch(Box<RestrictedProgramLaunch>),
    SendDatagram { peer: BuildNetworkPeer },
    ReceiveDatagram { peer: BuildNetworkPeer },
    ScopedFilesystemExecution, // Execute against scoped real filesystem read/write roots.
    UnscopedFilesystemExecution, // Execute against the real filesystem without path grants.
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum DatagramAccess {
    Send,
    ReceiveReply,
}

impl RestrictedBuildOperation {
    pub const fn datagram_peer(&self) -> Option<BuildNetworkPeer> {
        match self {
            Self::SendDatagram { peer } | Self::ReceiveDatagram { peer } => Some(*peer),
            Self::ProgramLaunch(_)
            | Self::ScopedFilesystemExecution
            | Self::UnscopedFilesystemExecution => None,
        }
    }
}

/// The complete scope of a fixed-peer UDP installation. The reviewed endpoint
/// cannot be redirected by the caller of the send operation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BuildNetworkPeer {
    address: std::net::SocketAddr, // Nonzero port, non-unspecified IP, zero IPv6 flowinfo.
    max_datagram_bytes: u16,       // Bounded by `MAX_DATAGRAM_BYTES` (65,507).
}

impl BuildNetworkPeer {
    pub const MAX_DATAGRAM_BYTES: u16 = 65_507;

    pub fn new(address: std::net::SocketAddr, max_datagram_bytes: u16) -> Result<Self, String> {
        if address.port() == 0 || address.ip().to_canonical().is_unspecified() {
            return Err(
                "a fixed UDP peer requires a destination address and a nonzero port".into(),
            );
        }
        if matches!(address, std::net::SocketAddr::V6(peer) if peer.flowinfo() != 0) {
            return Err("a fixed UDP peer cannot specify IPv6 flow information".into());
        }
        if max_datagram_bytes > Self::MAX_DATAGRAM_BYTES {
            return Err("the maximum UDP datagram payload is 65507 bytes".into());
        }
        Ok(Self {
            address,
            max_datagram_bytes,
        })
    }

    pub const fn address(self) -> std::net::SocketAddr {
        self.address
    }

    /// A fixed UDP socket always uses the host stack. Only a destination confined
    /// to loopback proves that this provider cannot transmit off the machine.
    pub fn physical_authority(self) -> &'static [semantic_vocabulary::TerminalAuthorityClass] {
        use semantic_vocabulary::TerminalAuthorityClass::{
            HostNetworkStack, OffMachineNetworkTransmit,
        };
        if self.address.ip().to_canonical().is_loopback() {
            &[HostNetworkStack]
        } else {
            &[HostNetworkStack, OffMachineNetworkTransmit]
        }
    }

    pub const fn max_datagram_bytes(self) -> u16 {
        self.max_datagram_bytes
    }
}

fn read_octets<const N: usize, Context>(
    input: &mut record_storage::RecordReader<'_, Context>,
) -> Result<[u8; N], record_storage::RecordError> {
    let length = input.sequence::<u8>()?;
    if length != N {
        return Err(input.error("fixed array has another length"));
    }
    input
        .take(N)?
        .try_into()
        .map_err(|_| input.error("fixed array construction failed"))
}

impl record_storage::Record for BuildNetworkPeer {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.record(|output| {
            match self.address {
                std::net::SocketAddr::V4(v4) => {
                    0u8.write(output)?;
                    output.sequence(4)?;
                    output.extend(&v4.ip().octets())?;
                    v4.port().write(output)?;
                }
                std::net::SocketAddr::V6(v6) => {
                    1u8.write(output)?;
                    output.sequence(16)?;
                    output.extend(&v6.ip().octets())?;
                    v6.port().write(output)?;
                    v6.flowinfo().write(output)?;
                    v6.scope_id().write(output)?;
                }
            }
            self.max_datagram_bytes.write(output)
        })
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        input.record(|input| {
            let address = match u8::read(input)? {
                0 => {
                    let octets = read_octets::<4, _>(input)?;
                    let port = u16::read(input)?;
                    std::net::SocketAddr::V4(std::net::SocketAddrV4::new(
                        std::net::Ipv4Addr::from(octets),
                        port,
                    ))
                }
                1 => {
                    let octets = read_octets::<16, _>(input)?;
                    let port = u16::read(input)?;
                    let flowinfo = u32::read(input)?;
                    let scope_id = u32::read(input)?;
                    std::net::SocketAddr::V6(std::net::SocketAddrV6::new(
                        std::net::Ipv6Addr::from(octets),
                        port,
                        flowinfo,
                        scope_id,
                    ))
                }
                _ => return Err(input.error("unknown SocketAddr variant")),
            };
            let max_datagram_bytes = u16::read(input)?;
            Self::new(address, max_datagram_bytes)
                .map_err(|_| input.error("invalid BuildNetworkPeer"))
        })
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
    pub logical_path: String,
    pub image_sha256: [u8; 32], // SHA-256 of the executable image pinned when the grant was created.
    pub readable: Vec<Vec<u8>>, // Canonical relative input paths granted read-only.
    pub writable: Vec<Vec<u8>>, // Canonical relative output paths granted for staging.
    pub timeout_ms: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct RestrictedBuildRequest {
    /// The checked path is evidence for the current proposal. Persistent
    /// approval compares the operation, resources, bounds and profiles.
    call_path: Option<String>,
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
            operation: RestrictedBuildOperation::ProgramLaunch(Box::new(program)),
            read_grants: Vec::new(),
            write_grants: Vec::new(),
            bounds,
            build_execution_profile: profile,
            selected_target_profile: None,
        }
    }

    pub fn for_udp(
        access: DatagramAccess,
        peer: BuildNetworkPeer,
        call_path: String,
        bounds: RestrictedBuildBounds,
        profile: Option<target::TargetProfile>,
    ) -> Self {
        let operation = match access {
            DatagramAccess::Send => RestrictedBuildOperation::SendDatagram { peer },
            DatagramAccess::ReceiveReply => RestrictedBuildOperation::ReceiveDatagram { peer },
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
    fn network_scope_requires_a_recoverable_destination_and_a_portable_udp_limit() {
        let peer = |address: &str, limit| BuildNetworkPeer::new(address.parse().unwrap(), limit);
        assert!(peer("127.0.0.1:8080", 0).is_ok());
        assert!(peer("[::1]:8080", 65_507).is_ok());
        assert!(peer("127.0.0.1:8080", 65_508).is_err());
        assert!(peer("127.0.0.1:0", 8).is_err());
        assert!(peer("0.0.0.0:8080", 8).is_err());
        assert!(peer("[::]:8080", 8).is_err());
        assert!(peer("[::ffff:0.0.0.0]:8080", 8).is_err());
        let routed = std::net::SocketAddrV6::new(std::net::Ipv6Addr::LOCALHOST, 8080, 1, 0);
        assert!(BuildNetworkPeer::new(routed.into(), 8).is_err());
    }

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
    fn network_peer_record_round_trips_exact_wire_bytes_and_rejects_forged_records() {
        use record_storage::{Record, RecordLimits, RecordReader, RecordWriter};
        use semantic_vocabulary::TerminalAuthorityClass::{
            HostNetworkStack, OffMachineNetworkTransmit,
        };

        let v4 = BuildNetworkPeer::new("127.0.0.1:8080".parse().unwrap(), 512).unwrap();
        assert_eq!(v4.physical_authority(), &[HostNetworkStack]);
        let mapped_lo =
            BuildNetworkPeer::new("[::ffff:127.0.0.1]:8080".parse().unwrap(), 128).unwrap();
        assert_eq!(mapped_lo.physical_authority(), &[HostNetworkStack]);
        let remote = BuildNetworkPeer::new("192.0.2.1:443".parse().unwrap(), 1200).unwrap();
        assert_eq!(
            remote.physical_authority(),
            &[HostNetworkStack, OffMachineNetworkTransmit]
        );

        let mut writer = RecordWriter::new(RecordLimits::default());
        v4.write(&mut writer).unwrap();
        let mut bytes = writer.finish();
        assert_eq!(bytes, [0, 4, 127, 0, 0, 1, 0x90, 0x1f, 0x00, 0x02]);
        let mut reader = RecordReader::<()>::new(&bytes, RecordLimits::default()).unwrap();
        assert_eq!(BuildNetworkPeer::read(&mut reader).unwrap(), v4);
        reader.finish().unwrap();

        // Reject forged unspecified IPv4 over the wire.
        bytes[2] = 0;
        bytes[5] = 0;
        let mut forged = RecordReader::<()>::new(&bytes, RecordLimits::default()).unwrap();
        assert!(BuildNetworkPeer::read(&mut forged).is_err());

        // IPv6 wire round-trip (30 bytes: tag + 1-byte varint len 16 + 16 octets + port + flowinfo + scope_id + max_datagram) and truncation rejection.
        let v6_addr = std::net::SocketAddrV6::new(std::net::Ipv6Addr::LOCALHOST, 9000, 0, 7);
        let v6 =
            BuildNetworkPeer::new(v6_addr.into(), BuildNetworkPeer::MAX_DATAGRAM_BYTES).unwrap();
        let mut writer = RecordWriter::new(RecordLimits::default());
        v6.write(&mut writer).unwrap();
        let v6_bytes = writer.finish();
        assert_eq!(v6_bytes.len(), 30);
        let mut reader = RecordReader::<()>::new(&v6_bytes, RecordLimits::default()).unwrap();
        assert_eq!(BuildNetworkPeer::read(&mut reader).unwrap(), v6);
        reader.finish().unwrap();
        let mut trunc =
            RecordReader::<()>::new(&v6_bytes[..v6_bytes.len() - 1], RecordLimits::default())
                .unwrap();
        assert!(BuildNetworkPeer::read(&mut trunc).is_err());
    }
}
