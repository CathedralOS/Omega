// Defines role-tagged `TerminalMechanismIdentity` variants for physical
// operations and their canonical byte and digest encodings.

use native_intrinsics::{
    CompilerIntrinsicExecutionIdentity, compiler_intrinsic_execution_identity_bytes,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NormalizedForeignArgumentContract {
    AdmittedPlan,
    Checked(CheckedSyscallArgumentContractIdentity),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NormalizedForeignTerminalMechanismIdentity {
    target: target::TargetProfile,
    locator_identity: target::ForeignLocatorIdentityDigest,
    implementation_contract: build_providers::plans::BoundaryCallingPlanCommitment,
    argument_contract: NormalizedForeignArgumentContract, // `Checked` when a syscall/POSIX argument proof narrows the foreign call.
}

impl NormalizedForeignTerminalMechanismIdentity {
    pub fn from_normalized_locator(
        locator: &target::NormalizedForeignLocator,
        implementation_contract: build_providers::plans::BoundaryCallingPlanCommitment,
    ) -> Self {
        Self {
            target: locator.target(),
            locator_identity: locator.identity_digest(),
            implementation_contract,
            argument_contract: NormalizedForeignArgumentContract::AdmittedPlan,
        }
    }

    pub const fn with_checked_argument_contract(
        self,
        contract: CheckedSyscallArgumentContractIdentity,
    ) -> Self {
        Self {
            argument_contract: NormalizedForeignArgumentContract::Checked(contract),
            ..self
        }
    }

    pub const fn argument_contract(self) -> NormalizedForeignArgumentContract {
        self.argument_contract
    }

    pub const fn target(self) -> target::TargetProfile {
        self.target
    }

    pub const fn locator_identity(self) -> target::ForeignLocatorIdentityDigest {
        self.locator_identity
    }

    pub const fn implementation_contract(
        self,
    ) -> build_providers::plans::BoundaryCallingPlanCommitment {
        self.implementation_contract
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CheckedSyscallArgumentContractIdentity([u8; 32]);

impl CheckedSyscallArgumentContractIdentity {
    pub const fn from_digest(digest: [u8; 32]) -> Self {
        Self(digest)
    }

    pub const fn as_bytes(self) -> [u8; 32] {
        self.0
    }

    pub fn is_zero(self) -> bool {
        self.0 == [0; 32]
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SyscallTerminalMechanismIdentity {
    target: target::TargetProfile,
    number: u32,
    checked_argument_contract: CheckedSyscallArgumentContractIdentity,
}

impl SyscallTerminalMechanismIdentity {
    pub const fn new(
        target: target::TargetProfile,
        number: u32,
        checked_argument_contract: CheckedSyscallArgumentContractIdentity,
    ) -> Self {
        Self {
            target,
            number,
            checked_argument_contract,
        }
    }

    pub const fn target(self) -> target::TargetProfile {
        self.target
    }

    pub const fn number(self) -> u32 {
        self.number
    }

    pub const fn checked_argument_contract(self) -> CheckedSyscallArgumentContractIdentity {
        self.checked_argument_contract
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CheckedPhysicalOperationIdentity {
    PortWrite { port: u16 },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CheckedPhysicalTerminalMechanismIdentity {
    target: target::TargetProfile,
    operation: CheckedPhysicalOperationIdentity,
}

impl CheckedPhysicalTerminalMechanismIdentity {
    pub const fn port_write(target: target::TargetProfile, port: u16) -> Self {
        Self {
            target,
            operation: CheckedPhysicalOperationIdentity::PortWrite { port },
        }
    }

    pub const fn target(self) -> target::TargetProfile {
        self.target
    }

    pub const fn operation(self) -> CheckedPhysicalOperationIdentity {
        self.operation
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TableBindingAuthority {
    Provider(build_providers::plans::ProviderPlanDigest),
    Build([u8; 32]),
}

impl TableBindingAuthority {
    pub fn commitment(&self) -> &[u8; 32] {
        match self {
            Self::Provider(plan) => plan.as_bytes(),
            Self::Build(receipt) => receipt,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TerminalMechanismIdentity {
    CompilerIntrinsic(CompilerIntrinsicExecutionIdentity),
    NormalizedForeign(NormalizedForeignTerminalMechanismIdentity),
    CheckedPhysical(CheckedPhysicalTerminalMechanismIdentity),
    Syscall(SyscallTerminalMechanismIdentity),
    Table {
        target: target::TargetProfile,
        authority: TableBindingAuthority,
        calling: build_providers::plans::BoundaryCallingPlanCommitment,
        byte_offset: u32,
        table_operand: u32,
        dispatch_only: bool,
    },
}

impl From<CompilerIntrinsicExecutionIdentity> for TerminalMechanismIdentity {
    fn from(identity: CompilerIntrinsicExecutionIdentity) -> Self {
        Self::CompilerIntrinsic(identity)
    }
}

impl From<NormalizedForeignTerminalMechanismIdentity> for TerminalMechanismIdentity {
    fn from(identity: NormalizedForeignTerminalMechanismIdentity) -> Self {
        Self::NormalizedForeign(identity)
    }
}

impl From<CheckedPhysicalTerminalMechanismIdentity> for TerminalMechanismIdentity {
    fn from(identity: CheckedPhysicalTerminalMechanismIdentity) -> Self {
        Self::CheckedPhysical(identity)
    }
}

impl From<SyscallTerminalMechanismIdentity> for TerminalMechanismIdentity {
    fn from(identity: SyscallTerminalMechanismIdentity) -> Self {
        Self::Syscall(identity)
    }
}

// Stack buffer of 160 bytes fits every normal mechanism encoding without a heap
// allocation; only unusually long target-profile names spill to `Heap`.
enum EncodedMechanismBytes {
    Inline { buf: [u8; 160], len: usize },
    Heap(Vec<u8>),
}

impl EncodedMechanismBytes {
    fn as_slice(&self) -> &[u8] {
        match self {
            Self::Inline {
                buf: inline_bytes,
                len,
            } => &inline_bytes[..*len],
            Self::Heap(bytes) => bytes,
        }
    }

    fn into_vec(self) -> Vec<u8> {
        match self {
            Self::Inline {
                buf: inline_bytes,
                len,
            } => inline_bytes[..len].to_vec(),
            Self::Heap(bytes) => bytes,
        }
    }
}

struct InlineEncoder {
    buffer: [u8; 160],
    len: usize,
}

impl InlineEncoder {
    const fn new() -> Self {
        Self {
            buffer: [0; 160],
            len: 0,
        }
    }

    fn push(&mut self, byte: u8) {
        self.buffer[self.len] = byte;
        self.len += 1;
    }

    fn extend(&mut self, slice: &[u8]) {
        let end = self.len + slice.len();
        self.buffer[self.len..end].copy_from_slice(slice);
        self.len = end;
    }

    const fn finish(self) -> EncodedMechanismBytes {
        EncodedMechanismBytes::Inline {
            buf: self.buffer,
            len: self.len,
        }
    }
}

fn encode_terminal_mechanism_identity(
    identity: TerminalMechanismIdentity,
) -> EncodedMechanismBytes {
    match identity {
        TerminalMechanismIdentity::Table {
            target,
            authority,
            calling,
            byte_offset,
            table_operand,
            dispatch_only,
        } => {
            let target = target.identity().as_str().as_bytes();
            let total = 1 + 4 + target.len() + 1 + 32 + 32 + 4 + 4 + 1;
            let auth_tag = match authority {
                TableBindingAuthority::Provider(_) => 0,
                TableBindingAuthority::Build(_) => 1,
            };
            if total <= 160 {
                let mut enc = InlineEncoder::new();
                enc.push(4);
                enc.extend(&(target.len() as u32).to_be_bytes());
                enc.extend(target);
                enc.push(auth_tag);
                enc.extend(authority.commitment());
                enc.extend(&calling.as_bytes());
                enc.extend(&byte_offset.to_be_bytes());
                enc.extend(&table_operand.to_be_bytes());
                enc.push(u8::from(dispatch_only));
                enc.finish()
            } else {
                let mut bytes = Vec::with_capacity(total);
                bytes.push(4);
                bytes.extend_from_slice(&(target.len() as u32).to_be_bytes());
                bytes.extend_from_slice(target);
                bytes.push(auth_tag);
                bytes.extend_from_slice(authority.commitment());
                bytes.extend_from_slice(&calling.as_bytes());
                bytes.extend_from_slice(&byte_offset.to_be_bytes());
                bytes.extend_from_slice(&table_operand.to_be_bytes());
                bytes.push(u8::from(dispatch_only));
                EncodedMechanismBytes::Heap(bytes)
            }
        }
        TerminalMechanismIdentity::CompilerIntrinsic(intrinsic) => {
            let inner = compiler_intrinsic_execution_identity_bytes(intrinsic);
            if inner.len() < 160 {
                let mut enc = InlineEncoder::new();
                enc.push(0);
                enc.extend(&inner);
                enc.finish()
            } else {
                let mut bytes = Vec::with_capacity(1 + inner.len());
                bytes.push(0);
                bytes.extend_from_slice(&inner);
                EncodedMechanismBytes::Heap(bytes)
            }
        }
        TerminalMechanismIdentity::NormalizedForeign(foreign) => {
            let target = foreign.target().identity().as_str().as_bytes();
            let extra = match foreign.argument_contract() {
                NormalizedForeignArgumentContract::AdmittedPlan => 0,
                NormalizedForeignArgumentContract::Checked(_) => 33,
            };
            let total = 1 + 4 + target.len() + 32 + 32 + extra;
            let target_len = u32::try_from(target.len())
                .expect("target-profile identity length fits u32")
                .to_be_bytes();
            if total <= 160 {
                let mut enc = InlineEncoder::new();
                enc.push(1);
                enc.extend(&target_len);
                enc.extend(target);
                enc.extend(&foreign.locator_identity().as_bytes());
                enc.extend(&foreign.implementation_contract().as_bytes());
                if let NormalizedForeignArgumentContract::Checked(contract) =
                    foreign.argument_contract()
                {
                    enc.push(1);
                    enc.extend(&contract.as_bytes());
                }
                enc.finish()
            } else {
                let mut bytes = Vec::with_capacity(total);
                bytes.push(1);
                bytes.extend_from_slice(&target_len);
                bytes.extend_from_slice(target);
                bytes.extend_from_slice(&foreign.locator_identity().as_bytes());
                bytes.extend_from_slice(&foreign.implementation_contract().as_bytes());
                if let NormalizedForeignArgumentContract::Checked(contract) =
                    foreign.argument_contract()
                {
                    bytes.push(1);
                    bytes.extend_from_slice(&contract.as_bytes());
                }
                EncodedMechanismBytes::Heap(bytes)
            }
        }
        TerminalMechanismIdentity::CheckedPhysical(physical) => {
            let target = physical.target().identity().as_str().as_bytes();
            let total = 1 + 4 + target.len() + 3;
            let target_len = u32::try_from(target.len())
                .expect("target-profile identity length fits u32")
                .to_be_bytes();
            if total <= 160 {
                let mut enc = InlineEncoder::new();
                enc.push(2);
                enc.extend(&target_len);
                enc.extend(target);
                match physical.operation() {
                    CheckedPhysicalOperationIdentity::PortWrite { port } => {
                        enc.push(0);
                        enc.extend(&port.to_be_bytes());
                    }
                }
                enc.finish()
            } else {
                let mut bytes = Vec::with_capacity(total);
                bytes.push(2);
                bytes.extend_from_slice(&target_len);
                bytes.extend_from_slice(target);
                match physical.operation() {
                    CheckedPhysicalOperationIdentity::PortWrite { port } => {
                        bytes.push(0);
                        bytes.extend_from_slice(&port.to_be_bytes());
                    }
                }
                EncodedMechanismBytes::Heap(bytes)
            }
        }
        TerminalMechanismIdentity::Syscall(syscall) => {
            let target = syscall.target().identity().as_str().as_bytes();
            let total = 1 + 4 + target.len() + 4 + 32;
            let target_len = u32::try_from(target.len())
                .expect("target-profile identity length fits u32")
                .to_be_bytes();
            if total <= 160 {
                let mut enc = InlineEncoder::new();
                enc.push(3);
                enc.extend(&target_len);
                enc.extend(target);
                enc.extend(&syscall.number().to_be_bytes());
                enc.extend(&syscall.checked_argument_contract().as_bytes());
                enc.finish()
            } else {
                let mut bytes = Vec::with_capacity(total);
                bytes.push(3);
                bytes.extend_from_slice(&target_len);
                bytes.extend_from_slice(target);
                bytes.extend_from_slice(&syscall.number().to_be_bytes());
                bytes.extend_from_slice(&syscall.checked_argument_contract().as_bytes());
                EncodedMechanismBytes::Heap(bytes)
            }
        }
    }
}

pub fn terminal_mechanism_identity_bytes(identity: TerminalMechanismIdentity) -> Vec<u8> {
    encode_terminal_mechanism_identity(identity).into_vec()
}

pub(crate) fn compare_terminal_mechanism_identity_bytes(
    left: TerminalMechanismIdentity,
    right: TerminalMechanismIdentity,
) -> std::cmp::Ordering {
    encode_terminal_mechanism_identity(left)
        .as_slice()
        .cmp(encode_terminal_mechanism_identity(right).as_slice())
}

pub(crate) fn encode_terminal_mechanism_identity_to_digest(
    digest: &mut wire::digest_encoder::DomainDigestEncoder,
    identity: TerminalMechanismIdentity,
) {
    let encoded = encode_terminal_mechanism_identity(identity);
    let bytes = encoded.as_slice();
    digest.raw(&(bytes.len() as u64).to_be_bytes());
    digest.raw(bytes);
}
