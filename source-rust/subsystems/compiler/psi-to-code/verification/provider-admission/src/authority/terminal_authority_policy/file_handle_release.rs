// Proves bounded occurrence-specific file-handle release across all five hosted
// targets (`close`, `_close`, `CloseHandle`) and emits an empty-authority row
// bound to a checked-contract digest when acquisition, preservation, and single
// release are verified on every path.

use std::collections::VecDeque;

use calling_conventions::{
    BoundaryEntryPlan, CallSignature, CallingPolicy, terminal_layout::scalar_shape,
};
use semantic_vocabulary::{
    BlockId, BoundaryMachineId, IntegerSign, IntegerValue, InvocationSite, MachineId, OperationId,
    ScalarType, TerminalAuthorityDisposition, ValueId,
};
use target::{LinuxFilesystemOperation as LinuxOp, TargetProfile};
use target_vocabulary::BoundarySettlementRealization;
use terminal_authority_receipts::{
    CheckedSyscallArgumentContractIdentity, NormalizedForeignArgumentContract,
    NormalizedForeignTerminalMechanismIdentity, SyscallTerminalMechanismIdentity,
    TerminalMechanismIdentity, terminal_mechanism_identity_bytes,
};
use terminal_psi::{
    BoundaryMachineDeclaration, BoundaryParameterKind, Operation, OperationKind, TerminalMachine,
    TerminalModule, Terminator,
};
use terminal_semantics::MachineScalarIndex;

use super::{TerminalAuthorityPolicy, TerminalAuthorityPolicyRow};
use crate::{
    AdmittedBoundarySettlement, AdmittedTerminalMechanism, digest_encoder::DomainDigestEncoder,
};

const FILE_FLAG_DELETE_ON_CLOSE: u64 = 0x0400_0000;
const MAX_WRAPPER_DEPTH: usize = 4;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ReleaseKind {
    LinuxSyscallClose {
        target: TargetProfile,
        raw: SyscallTerminalMechanismIdentity,
    },
    DarwinLibSystemClose {
        target: TargetProfile,
        raw: NormalizedForeignTerminalMechanismIdentity,
    },
    WindowsCloseHandle {
        target: TargetProfile,
        raw: NormalizedForeignTerminalMechanismIdentity,
    },
}

impl ReleaseKind {
    fn target(self) -> TargetProfile {
        match self {
            Self::LinuxSyscallClose { target, .. } => target,
            Self::DarwinLibSystemClose { target, .. } => target,
            Self::WindowsCloseHandle { target, .. } => target,
        }
    }

    fn raw_mechanism(self) -> TerminalMechanismIdentity {
        match self {
            Self::LinuxSyscallClose { raw, .. } => raw.into(),
            Self::DarwinLibSystemClose { raw, .. } => raw.into(),
            Self::WindowsCloseHandle { raw, .. } => raw.into(),
        }
    }

    fn domain(self) -> &'static [u8] {
        match self {
            Self::LinuxSyscallClose { .. } => {
                b"omega.linux.syscall.close.bounded-file-handle-release.v1\0"
            }
            Self::DarwinLibSystemClose { .. } => {
                b"omega.macos.close.bounded-file-handle-release.v1\0"
            }
            Self::WindowsCloseHandle { .. } => {
                b"omega.windows.close-handle.bounded-file-handle-release.v1\0"
            }
        }
    }

    fn with_proof(
        self,
        contract: CheckedSyscallArgumentContractIdentity,
    ) -> TerminalMechanismIdentity {
        match self {
            Self::LinuxSyscallClose { raw, .. } => {
                SyscallTerminalMechanismIdentity::new(raw.target(), raw.number(), contract).into()
            }
            Self::DarwinLibSystemClose { raw, .. } | Self::WindowsCloseHandle { raw, .. } => {
                raw.with_checked_argument_contract(contract).into()
            }
        }
    }

    fn admits_declaration(
        self,
        declaration: &BoundaryMachineDeclaration,
        settlement: &AdmittedBoundarySettlement<'_>,
    ) -> bool {
        let [handle_ty] = declaration.scalar_parameters.as_slice() else {
            return false;
        };
        if declaration.parameter_order != [BoundaryParameterKind::Scalar]
            || !declaration.structural_parameters.is_empty()
            || declaration.completion != terminal_psi::BoundaryCompletion::NormalReturn
        {
            return false;
        }
        let posix_sig = || {
            is_integer(handle_ty, Some(IntegerSign::Signed), &[32])
                && (declaration.result.is_unit()
                    || declaration
                        .result
                        .scalar()
                        .is_some_and(|r| is_integer(&r, Some(IntegerSign::Signed), &[32])))
        };
        match self {
            Self::LinuxSyscallClose { .. } => posix_sig(),
            Self::DarwinLibSystemClose { target, raw } => {
                posix_sig()
                    && darwin_abi(target)
                        .is_some_and(|abi| admits_foreign_plan(declaration, raw, settlement, abi))
            }
            Self::WindowsCloseHandle { target, raw } => {
                is_integer(handle_ty, None, &[64])
                    && (declaration.result.is_unit()
                        || declaration
                            .result
                            .scalar()
                            .is_some_and(|result| is_integer(&result, None, &[32])))
                    && windows_abi(target)
                        .is_some_and(|abi| admits_foreign_plan(declaration, raw, settlement, abi))
            }
        }
    }
}

fn is_integer(value_type: &ScalarType, sign: Option<IntegerSign>, widths: &[u16]) -> bool {
    matches!(
        value_type,
        ScalarType::Integer(integer)
            if !integer.is_address()
                && sign.is_none_or(|expected| integer.sign() == expected)
                && integer.bits().is_some_and(|width| widths.contains(&width))
    )
}

const fn darwin_abi(target: TargetProfile) -> Option<CallingPolicy> {
    match target {
        TargetProfile::MacosArm64 | TargetProfile::IosArm64 | TargetProfile::IosArm64Simulator => {
            Some(CallingPolicy::DarwinAapcs64)
        }
        TargetProfile::MacosX64 => Some(CallingPolicy::SystemVAMD64),
        TargetProfile::LinuxArm64
        | TargetProfile::LinuxX64
        | TargetProfile::WindowsX64
        | TargetProfile::WindowsArm64
        | TargetProfile::UefiX64
        | TargetProfile::CrossPlatformCli
        | TargetProfile::LocalUnchecked
        | TargetProfile::AlphaBootstrap
        | TargetProfile::Wasm32Wasi
        | TargetProfile::Wasm32Freestanding
        | TargetProfile::Wasm32WasiP2
        | TargetProfile::Wasm64Wasi
        | TargetProfile::Wasm64Freestanding
        | TargetProfile::LinuxRiscv64 => None,
    }
}

const fn windows_abi(target: TargetProfile) -> Option<CallingPolicy> {
    match target {
        TargetProfile::WindowsX64 => Some(CallingPolicy::MicrosoftX64),
        TargetProfile::WindowsArm64 => Some(CallingPolicy::Aapcs64),
        TargetProfile::LinuxArm64
        | TargetProfile::LinuxX64
        | TargetProfile::MacosArm64
        | TargetProfile::MacosX64
        | TargetProfile::IosArm64
        | TargetProfile::IosArm64Simulator
        | TargetProfile::UefiX64
        | TargetProfile::CrossPlatformCli
        | TargetProfile::LocalUnchecked
        | TargetProfile::AlphaBootstrap
        | TargetProfile::Wasm32Wasi
        | TargetProfile::Wasm32Freestanding
        | TargetProfile::Wasm32WasiP2
        | TargetProfile::Wasm64Wasi
        | TargetProfile::Wasm64Freestanding
        | TargetProfile::LinuxRiscv64 => None,
    }
}

fn admits_foreign_plan(
    declaration: &BoundaryMachineDeclaration,
    raw: NormalizedForeignTerminalMechanismIdentity,
    settlement: &AdmittedBoundarySettlement<'_>,
    abi: CallingPolicy,
) -> bool {
    let BoundarySettlementRealization::NormalizedForeignCall(binding) = &settlement.realization
    else {
        return false;
    };
    let Some(locator) = binding.foreign_import_locator() else {
        return false;
    };
    if locator.identity_digest() != raw.locator_identity()
        || binding.boundary_entry_plan.contract_commitment_digest()
            != raw.implementation_contract().as_bytes()
    {
        return false;
    }
    admits_call_plan(declaration, &binding.boundary_entry_plan, abi)
}

fn admits_call_plan(
    declaration: &BoundaryMachineDeclaration,
    entry: &BoundaryEntryPlan,
    abi: CallingPolicy,
) -> bool {
    let Ok(parameters) = declaration
        .scalar_parameters
        .iter()
        .copied()
        .map(scalar_shape)
        .collect::<Result<Vec<_>, _>>()
    else {
        return false;
    };
    let Ok(result) = declaration.result.scalar().map(scalar_shape).transpose() else {
        return false;
    };
    calling_conventions::evaluate_call_plan(abi, &CallSignature { parameters, result })
        .is_ok_and(|expected| expected == entry.call)
}

use host_provider_inputs::capabilities::{FileHandleEffect, HostImport};

#[cfg(test)]
fn pe_locator(
    target: TargetProfile,
    library: &[u8],
    export: &[u8],
) -> Option<target::ForeignLocatorIdentityDigest> {
    let locator = target::normalize_foreign_locator(
        target::ForeignLocatorCandidate::PeByName {
            library: library.to_vec(),
            export: export.to_vec(),
        },
        target,
    )
    .ok()?;
    Some(locator.identity_digest())
}

fn release_kind(mechanism: TerminalMechanismIdentity) -> Option<ReleaseKind> {
    match mechanism {
        TerminalMechanismIdentity::Syscall(raw) => {
            let target = raw.target();
            if !matches!(target, TargetProfile::LinuxX64 | TargetProfile::LinuxArm64)
                || raw.checked_argument_contract().is_zero()
            {
                return None;
            }
            (LinuxOp::from_syscall(target, i64::from(raw.number())) == Some(LinuxOp::Close))
                .then_some(ReleaseKind::LinuxSyscallClose { target, raw })
        }
        TerminalMechanismIdentity::NormalizedForeign(raw) => {
            if raw.argument_contract() != NormalizedForeignArgumentContract::AdmittedPlan
                || raw.implementation_contract().is_zero()
            {
                return None;
            }
            let target = raw.target();
            let is_release = HostImport::new(target, raw.locator_identity()).file_handle_effect()
                == Some(FileHandleEffect::Release);
            match target {
                TargetProfile::MacosArm64
                | TargetProfile::MacosX64
                | TargetProfile::IosArm64
                | TargetProfile::IosArm64Simulator => {
                    is_release.then_some(ReleaseKind::DarwinLibSystemClose { target, raw })
                }
                TargetProfile::WindowsX64 | TargetProfile::WindowsArm64 => {
                    is_release.then_some(ReleaseKind::WindowsCloseHandle { target, raw })
                }
                TargetProfile::LinuxArm64
                | TargetProfile::LinuxX64
                | TargetProfile::UefiX64
                | TargetProfile::CrossPlatformCli
                | TargetProfile::LocalUnchecked
                | TargetProfile::AlphaBootstrap
                | TargetProfile::Wasm32Wasi
                | TargetProfile::Wasm32Freestanding
                | TargetProfile::Wasm32WasiP2
                | TargetProfile::Wasm64Wasi
                | TargetProfile::Wasm64Freestanding
                | TargetProfile::LinuxRiscv64 => None,
            }
        }
        TerminalMechanismIdentity::CompilerIntrinsic(_)
        | TerminalMechanismIdentity::CheckedPhysical(_)
        | TerminalMechanismIdentity::Table { .. } => None,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum HandleKind {
    Posix,
    WindowsRaw,
}

#[derive(Debug, Clone)]
struct AcquireBoundaryInfo {
    kind: HandleKind,
    flags_scalar_index: Option<usize>,
    mechanism_bytes: Vec<u8>,
}

fn sort_dedup_by_key<K: Ord, V>(entries: &mut Vec<(K, V)>) {
    // Stable sort + dedup preserves first-entry lookup semantics for duplicate keys.
    if entries.len() > 1 {
        if !entries.is_sorted_by(|left, right| left.0 <= right.0) {
            entries.sort_by(|left, right| left.0.cmp(&right.0));
        }
        entries.dedup_by(|right, left| left.0 == right.0);
    }
}

fn lookup_sorted_boundary<V>(
    entries: &[(BoundaryMachineId, V)],
    boundary: BoundaryMachineId,
) -> Option<&V> {
    if entries.len() <= 8 {
        entries
            .iter()
            .find_map(|(id, value)| (*id == boundary).then_some(value))
    } else {
        entries
            .binary_search_by_key(&boundary, |(id, _)| *id)
            .ok()
            .map(|index| &entries[index].1)
    }
}

struct TargetMechanisms {
    acquisitions: Vec<(BoundaryMachineId, AcquireBoundaryInfo)>, // Sorted and deduplicated by `BoundaryMachineId` (first-entry wins).
    preservings: Vec<(BoundaryMachineId, Vec<u8>)>, // Sorted and deduplicated by `BoundaryMachineId` (first-entry wins).
}

impl TargetMechanisms {
    fn from_unsorted(
        mut acquisitions: Vec<(BoundaryMachineId, AcquireBoundaryInfo)>,
        mut preservings: Vec<(BoundaryMachineId, Vec<u8>)>,
    ) -> Self {
        sort_dedup_by_key(&mut acquisitions);
        sort_dedup_by_key(&mut preservings);
        Self {
            acquisitions,
            preservings,
        }
    }

    fn acquisition(&self, boundary: BoundaryMachineId) -> Option<&AcquireBoundaryInfo> {
        lookup_sorted_boundary(&self.acquisitions, boundary)
    }

    fn preserving(&self, boundary: BoundaryMachineId) -> Option<&[u8]> {
        lookup_sorted_boundary(&self.preservings, boundary).map(Vec::as_slice)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
struct ValueSet(Vec<ValueId>); // Kept strictly sorted and deduplicated for O(log n) lookup and linear merge join/union.

impl ValueSet {
    fn singleton(value: ValueId) -> Self {
        Self(vec![value])
    }

    fn contains(&self, value: ValueId) -> bool {
        self.0.binary_search(&value).is_ok()
    }

    fn insert(&mut self, value: ValueId) -> bool {
        insert_sorted_set(&mut self.0, value)
    }

    fn intersect(&self, other: &Self) -> Self {
        if self.0.is_empty() || other.0.is_empty() {
            return Self(Vec::new());
        }
        if self.0 == other.0 {
            return self.clone();
        }
        let mut out = Vec::with_capacity(self.0.len().min(other.0.len()));
        let (mut left_index, mut right_index) = (0usize, 0usize);
        while left_index < self.0.len() && right_index < other.0.len() {
            match self.0[left_index].cmp(&other.0[right_index]) {
                std::cmp::Ordering::Equal => {
                    out.push(self.0[left_index]);
                    left_index += 1;
                    right_index += 1;
                }
                std::cmp::Ordering::Less => left_index += 1,
                std::cmp::Ordering::Greater => right_index += 1,
            }
        }
        Self(out)
    }

    fn union(&self, other: &Self) -> Self {
        if self.0.is_empty() {
            return other.clone();
        }
        if other.0.is_empty() || self.0 == other.0 {
            return self.clone();
        }
        let mut out = Vec::with_capacity(self.0.len() + other.0.len());
        let (mut left_index, mut right_index) = (0usize, 0usize);
        while left_index < self.0.len() && right_index < other.0.len() {
            match self.0[left_index].cmp(&other.0[right_index]) {
                std::cmp::Ordering::Equal => {
                    out.push(self.0[left_index]);
                    left_index += 1;
                    right_index += 1;
                }
                std::cmp::Ordering::Less => {
                    out.push(self.0[left_index]);
                    left_index += 1;
                }
                std::cmp::Ordering::Greater => {
                    out.push(other.0[right_index]);
                    right_index += 1;
                }
            }
        }
        out.extend_from_slice(&self.0[left_index..]);
        out.extend_from_slice(&other.0[right_index..]);
        Self(out)
    }
}

fn dense_slot(id: u64) -> Option<usize> {
    usize::try_from(id).ok()
}

fn dense_get<T>(table: &[Option<T>], id: u64) -> Option<&T> {
    dense_slot(id)
        .and_then(|slot_index| table.get(slot_index))
        .and_then(Option::as_ref)
}

fn dense_set<T>(table: &mut Vec<Option<T>>, id: u64, value: T) {
    if let Some(slot_index) = dense_slot(id) {
        if table.len() <= slot_index {
            table.resize_with(slot_index + 1, || None);
        }
        table[slot_index] = Some(value);
    }
}

fn is_linux_preserving_syscall(target: TargetProfile, number: u32) -> bool {
    let num = i64::from(number);
    if runtime_abi::descriptor_system_call(target, num).is_some() {
        return true;
    }
    matches!(
        LinuxOp::from_syscall(target, num),
        Some(
            LinuxOp::Fstat
                | LinuxOp::Lseek
                | LinuxOp::Fsync
                | LinuxOp::Fdatasync
                | LinuxOp::Flock
                | LinuxOp::Fchmod
                | LinuxOp::Fchown
                | LinuxOp::Ftruncate
                | LinuxOp::Getdents64
                | LinuxOp::Pread64
                | LinuxOp::Pwrite64
        )
    )
}

fn collect_target_mechanisms(
    target: TargetProfile,
    module: &TerminalModule,
    mechanisms: &[AdmittedTerminalMechanism],
) -> TargetMechanisms {
    let mut acquisitions = Vec::new();
    let mut preservings = Vec::new();
    let mut push_acq = |boundary, kind, flags_scalar_index, mechanism| {
        acquisitions.push((
            boundary,
            AcquireBoundaryInfo {
                kind,
                flags_scalar_index,
                mechanism_bytes: terminal_mechanism_identity_bytes(mechanism),
            },
        ));
    };
    let mut push_pres = |boundary, mechanism| {
        preservings.push((boundary, terminal_mechanism_identity_bytes(mechanism)));
    };
    let result_is_int = |decl: &BoundaryMachineDeclaration, sign, width| {
        decl.result
            .scalar()
            .is_some_and(|result| is_integer(&result, sign, &[width]))
    };
    for leaf in mechanisms {
        let Some(decl) = module.boundary_machine(leaf.boundary) else {
            continue;
        };
        match (target, leaf.mechanism) {
            (
                TargetProfile::LinuxX64 | TargetProfile::LinuxArm64,
                TerminalMechanismIdentity::Syscall(call),
            ) if call.target() == target && !call.checked_argument_contract().is_zero() => {
                if LinuxOp::from_syscall(target, i64::from(call.number())) == Some(LinuxOp::Openat)
                    && result_is_int(decl, Some(IntegerSign::Signed), 32)
                {
                    push_acq(leaf.boundary, HandleKind::Posix, None, leaf.mechanism);
                } else if is_linux_preserving_syscall(target, call.number()) {
                    push_pres(leaf.boundary, leaf.mechanism);
                }
            }
            (
                TargetProfile::MacosArm64 | TargetProfile::MacosX64,
                TerminalMechanismIdentity::NormalizedForeign(foreign),
            ) if foreign.target() == target && !foreign.implementation_contract().is_zero() => {
                let effect =
                    HostImport::new(target, foreign.locator_identity()).file_handle_effect();
                if effect == Some(FileHandleEffect::Acquire)
                    && result_is_int(decl, Some(IntegerSign::Signed), 32)
                {
                    push_acq(leaf.boundary, HandleKind::Posix, None, leaf.mechanism);
                } else if effect == Some(FileHandleEffect::Preserve) {
                    push_pres(leaf.boundary, leaf.mechanism);
                }
            }
            (
                TargetProfile::WindowsX64 | TargetProfile::WindowsArm64,
                TerminalMechanismIdentity::NormalizedForeign(foreign),
            ) if foreign.target() == target && !foreign.implementation_contract().is_zero() => {
                let effect =
                    HostImport::new(target, foreign.locator_identity()).file_handle_effect();
                if effect == Some(FileHandleEffect::Acquire)
                    && result_is_int(decl, None, 64)
                    && decl.parameter_order.len() == 7
                    && decl.parameter_order[5] == BoundaryParameterKind::Scalar
                {
                    let flags_scalar_index = decl.parameter_order[..5]
                        .iter()
                        .filter(|kind| **kind == BoundaryParameterKind::Scalar)
                        .count();
                    if decl
                        .scalar_parameters
                        .get(flags_scalar_index)
                        .is_some_and(|ty| is_integer(ty, None, &[32]))
                    {
                        push_acq(
                            leaf.boundary,
                            HandleKind::WindowsRaw,
                            Some(flags_scalar_index),
                            leaf.mechanism,
                        );
                    }
                } else if effect == Some(FileHandleEffect::Preserve) {
                    push_pres(leaf.boundary, leaf.mechanism);
                }
            }
            (
                _,
                TerminalMechanismIdentity::CompilerIntrinsic(_)
                | TerminalMechanismIdentity::CheckedPhysical(_)
                | TerminalMechanismIdentity::Table { .. }
                | TerminalMechanismIdentity::NormalizedForeign(_)
                | TerminalMechanismIdentity::Syscall(_),
            ) => {}
        }
    }

    TargetMechanisms::from_unsorted(acquisitions, preservings)
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct ProofEvidenceRecord {
    machine: MachineId,
    block: BlockId,
    site: Vec<u8>,
    tag: u8,
    mechanism_bytes: Vec<u8>,
}

const EVIDENCE_ACQUIRE: u8 = 1;
const EVIDENCE_PRESERVE: u8 = 2;
const EVIDENCE_RELEASE: u8 = 3;

fn encode_site(site: InvocationSite) -> Vec<u8> {
    let mut bytes = Vec::with_capacity(9);
    site.encode_identity(&mut bytes);
    bytes
}

fn evidence_record(
    machine: MachineId,
    block: BlockId,
    operation: OperationId,
    tag: u8,
    mechanism_bytes: Vec<u8>,
) -> ProofEvidenceRecord {
    ProofEvidenceRecord {
        machine,
        block,
        site: encode_site(InvocationSite::Operation(operation)),
        tag,
        mechanism_bytes,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct AcqSite {
    block: BlockId,
    operation: OperationId,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum HandleState {
    Unacquired,
    PendingCheck {
        aliases: ValueSet,
        not_zero: bool,
        not_minus_one: bool,
    },
    Live {
        aliases: ValueSet,
    },
    Failed {
        aliases: ValueSet,
    },
    Released {
        aliases: ValueSet,
    },
    Done {
        aliases: ValueSet,
    },
    Invalid,
}

impl HandleState {
    fn aliases(&self) -> Option<&ValueSet> {
        match self {
            Self::PendingCheck { aliases, .. }
            | Self::Live { aliases }
            | Self::Failed { aliases }
            | Self::Released { aliases }
            | Self::Done { aliases } => Some(aliases),
            Self::Unacquired | Self::Invalid => None,
        }
    }

    fn contains(&self, value: ValueId) -> bool {
        self.aliases().is_some_and(|set| set.contains(value))
    }

    fn is_released_or_done(&self) -> bool {
        matches!(self, Self::Released { .. } | Self::Done { .. })
    }

    // Live/PendingCheck aliases intersect at control-flow joins so only
    // values guaranteed to hold the handle on all incoming paths stay live;
    // Released/Failed/Done aliases union so use-after-release on any branch is caught.
    fn join(&self, other: &Self) -> Self {
        if self == other {
            return self.clone();
        }
        match (self, other) {
            (Self::Invalid, _) | (_, Self::Invalid) => Self::Invalid,
            (
                Self::PendingCheck {
                    aliases: left_aliases,
                    not_zero: left_not_zero,
                    not_minus_one: left_not_minus_one,
                },
                Self::PendingCheck {
                    aliases: right_aliases,
                    not_zero: right_not_zero,
                    not_minus_one: right_not_minus_one,
                },
            ) => Self::PendingCheck {
                aliases: left_aliases.intersect(right_aliases),
                not_zero: *left_not_zero && *right_not_zero,
                not_minus_one: *left_not_minus_one && *right_not_minus_one,
            },
            (Self::Live { aliases: left }, Self::Live { aliases: right }) => Self::Live {
                aliases: left.intersect(right),
            },
            (Self::Failed { aliases: left }, Self::Failed { aliases: right }) => Self::Failed {
                aliases: left.union(right),
            },
            (Self::Released { aliases: left }, Self::Released { aliases: right }) => {
                Self::Released {
                    aliases: left.union(right),
                }
            }
            (
                Self::Released { aliases: left }
                | Self::Failed { aliases: left }
                | Self::Done { aliases: left },
                Self::Released { aliases: right }
                | Self::Failed { aliases: right }
                | Self::Done { aliases: right },
            ) => Self::Done {
                aliases: left.union(right),
            },
            (Self::Unacquired, Self::Failed { aliases })
            | (Self::Failed { aliases }, Self::Unacquired) => Self::Failed {
                aliases: aliases.clone(),
            },
            (Self::Unacquired, Self::Released { aliases } | Self::Done { aliases })
            | (Self::Released { aliases } | Self::Done { aliases }, Self::Unacquired) => {
                Self::Done {
                    aliases: aliases.clone(),
                }
            }
            // Merging Live/PendingCheck with Released, Failed, Done, or Unacquired
            // leaves handle liveness ambiguous and must reject.
            _ => Self::Invalid,
        }
    }
}

fn insert_sorted_set<T: Ord>(set: &mut Vec<T>, value: T) -> bool {
    if let Some(last) = set.last() {
        if *last < value {
            set.push(value);
            return true;
        }
        if *last == value {
            return false;
        }
    } else {
        set.push(value);
        return true;
    }
    match set.binary_search(&value) {
        Ok(_) => false,
        Err(insert_position) => {
            set.insert(insert_position, value);
            true
        }
    }
}

fn sorted_map_get<'a, K: Ord, V>(map: &'a [(K, V)], key: &K) -> Option<&'a V> {
    map.binary_search_by(|(existing, _)| existing.cmp(key))
        .ok()
        .map(|entry_index| &map[entry_index].1)
}

fn sorted_map_get_mut<'a, K: Ord, V>(map: &'a mut [(K, V)], key: &K) -> Option<&'a mut V> {
    map.binary_search_by(|(existing, _)| existing.cmp(key))
        .ok()
        .map(|entry_index| &mut map[entry_index].1)
}

fn sorted_map_upsert<K: Ord, V>(
    map: &mut Vec<(K, V)>,
    key: K,
    value: V,
    merge: impl FnOnce(&mut V, V),
) {
    if let Some(last) = map.last_mut() {
        if last.0 < key {
            map.push((key, value));
            return;
        }
        if last.0 == key {
            merge(&mut last.1, value);
            return;
        }
    } else {
        map.push((key, value));
        return;
    }
    match map.binary_search_by(|(existing, _)| existing.cmp(&key)) {
        Ok(entry_index) => merge(&mut map[entry_index].1, value),
        Err(insert_position) => map.insert(insert_position, (key, value)),
    }
}

fn sorted_map_set<K: Ord, V>(map: &mut Vec<(K, V)>, key: K, value: V) {
    sorted_map_upsert(map, key, value, |existing, new_value| *existing = new_value);
}

fn sorted_map_entry_vec<K: Ord, T>(map: &mut Vec<(K, Vec<T>)>, key: K) -> &mut Vec<T> {
    if map.last().is_none_or(|(last, _)| *last < key) {
        map.push((key, Vec::new()));
        return &mut map.last_mut().expect("pushed").1;
    }
    if map.last().is_some_and(|(last, _)| *last == key) {
        return &mut map.last_mut().expect("non-empty").1;
    }
    let entry_index = match map.binary_search_by(|(existing, _)| existing.cmp(&key)) {
        Ok(entry_index) => entry_index,
        Err(insert_position) => {
            map.insert(insert_position, (key, Vec::new()));
            insert_position
        }
    };
    &mut map[entry_index].1
}

fn sorted_map_remove<K: Ord, V>(map: &mut Vec<(K, V)>, key: &K) -> Option<V> {
    map.binary_search_by(|(existing, _)| existing.cmp(key))
        .ok()
        .map(|entry_index| map.remove(entry_index).1)
}

fn merge_sorted_intersection<K: Ord + Copy, V: Copy>(
    left: &[(K, V)],
    right: &[(K, V)],
    combine: impl Fn(V, V) -> Option<V>,
) -> Vec<(K, V)> {
    let mut out = Vec::new();
    let (mut left_index, mut right_index) = (0usize, 0usize);
    while left_index < left.len() && right_index < right.len() {
        match left[left_index].0.cmp(&right[right_index].0) {
            std::cmp::Ordering::Equal => {
                if let Some(merged) = combine(left[left_index].1, right[right_index].1) {
                    out.push((left[left_index].0, merged));
                }
                left_index += 1;
                right_index += 1;
            }
            std::cmp::Ordering::Less => left_index += 1,
            std::cmp::Ordering::Greater => right_index += 1,
        }
    }
    out
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
struct BlockState {
    handles: Vec<(AcqSite, HandleState)>, // Sorted by `AcqSite`.
    bits_clear: Vec<(ValueId, u64)>, // Sorted by `ValueId`; bitmask of bits proved 0 (e.g. `FILE_FLAG_DELETE_ON_CLOSE`).
    known_bools: Vec<(ValueId, bool)>, // Sorted by `ValueId`; path-sensitive boolean facts for short-circuit joins.
}

impl BlockState {
    fn handle(&self, site: AcqSite) -> Option<&HandleState> {
        sorted_map_get(&self.handles, &site)
    }

    fn handle_mut(&mut self, site: AcqSite) -> Option<&mut HandleState> {
        sorted_map_get_mut(&mut self.handles, &site)
    }

    fn set_handle(&mut self, site: AcqSite, state: HandleState) {
        sorted_map_set(&mut self.handles, site, state);
    }

    fn bit_clear_mask(&self, value: ValueId) -> u64 {
        sorted_map_get(&self.bits_clear, &value)
            .copied()
            .unwrap_or(0)
    }

    fn record_bits_clear(&mut self, value: ValueId, mask: u64) {
        sorted_map_upsert(&mut self.bits_clear, value, mask, |existing, added| {
            *existing |= added
        });
    }

    fn known_bool(&self, value: ValueId) -> Option<bool> {
        sorted_map_get(&self.known_bools, &value).copied()
    }

    fn set_known_bool(&mut self, value: ValueId, truth: bool) {
        sorted_map_set(&mut self.known_bools, value, truth);
    }

    // Live/PendingCheck aliases intersect at control-flow joins so only
    // values guaranteed to hold the handle on all incoming paths stay live;
    // Released/Failed/Done aliases union so use-after-release on any branch is caught.
    fn join(&self, other: &Self) -> Self {
        let mut handles = Vec::with_capacity(self.handles.len().max(other.handles.len()));
        let (mut li, mut ri) = (0usize, 0usize);
        while li < self.handles.len() || ri < other.handles.len() {
            match (self.handles.get(li), other.handles.get(ri)) {
                (Some((lk, l_state)), Some((rk, r_state))) => match lk.cmp(rk) {
                    std::cmp::Ordering::Equal => {
                        handles.push((*lk, l_state.join(r_state)));
                        li += 1;
                        ri += 1;
                    }
                    std::cmp::Ordering::Less => {
                        handles.push((*lk, l_state.join(&HandleState::Unacquired)));
                        li += 1;
                    }
                    std::cmp::Ordering::Greater => {
                        handles.push((*rk, HandleState::Unacquired.join(r_state)));
                        ri += 1;
                    }
                },
                (Some((lk, l_state)), None) => {
                    handles.push((*lk, l_state.join(&HandleState::Unacquired)));
                    li += 1;
                }
                (None, Some((rk, r_state))) => {
                    handles.push((*rk, HandleState::Unacquired.join(r_state)));
                    ri += 1;
                }
                (None, None) => break,
            }
        }
        Self {
            handles,
            bits_clear: merge_sorted_intersection(&self.bits_clear, &other.bits_clear, |l, r| {
                let both = l & r;
                (both != 0).then_some(both)
            }),
            known_bools: merge_sorted_intersection(
                &self.known_bools,
                &other.known_bools,
                |l, r| (l == r).then_some(l),
            ),
        }
    }
}

fn scalar_bit_width(value_type: ScalarType) -> Option<u16> {
    match value_type {
        ScalarType::Integer(integer_type) => (!integer_type.is_address())
            .then(|| integer_type.bits())
            .flatten(),
        ScalarType::BooleanBits(_) | ScalarType::IeeeFloat(_) | ScalarType::Callable(_) => None,
    }
}

fn integer_value_u64(value: IntegerValue) -> Option<u64> {
    match value {
        IntegerValue::Unsigned(unsigned_value) => u64::try_from(unsigned_value).ok(),
        IntegerValue::Signed(signed_value) => {
            if signed_value >= 0 {
                u64::try_from(signed_value).ok()
            } else {
                i64::try_from(signed_value)
                    .ok()
                    .map(|narrowed| narrowed as u64)
            }
        }
    }
}

fn is_zero_constant(value: IntegerValue) -> bool {
    matches!(value, IntegerValue::Signed(0) | IntegerValue::Unsigned(0))
}

fn is_minus_one_constant(value_type: ScalarType, value: IntegerValue) -> bool {
    match (value_type, value) {
        (_, IntegerValue::Signed(-1)) => true,
        (ScalarType::Integer(integer_type), IntegerValue::Unsigned(unsigned_value)) => {
            match integer_type.bits() {
                Some(64) => unsigned_value == u128::from(u64::MAX),
                Some(32) => unsigned_value == u128::from(u32::MAX),
                _ => false,
            }
        }
        _ => false,
    }
}

macro_rules! non_handle_analysis_operation_pattern {
    () => {
        OperationKind::CpuSupports { .. }
            | OperationKind::ActivateTaskRegister { .. }
            | OperationKind::PackedIntegerUnary { .. }
            | OperationKind::PackedIntegerBinary { .. }
            | OperationKind::PackedIntegerTernary { .. }
            | OperationKind::PackedFloatUnary { .. }
            | OperationKind::PackedFloatBinary { .. }
            | OperationKind::PackedFloatTernary { .. }
            | OperationKind::ReadTaskRegister { .. }
            | OperationKind::ReloadSegmentDescriptors { .. }
            | OperationKind::ReadSegmentSelector { .. }
            | OperationKind::ReadScalarApplication { .. }
            | OperationKind::EstablishNativeCodeLayout { .. }
            | OperationKind::MachineAddress { .. }
            | OperationKind::BorrowAt { .. }
            | OperationKind::UpgradeMutability { .. }
            | OperationKind::StorageAddress { .. }
            | OperationKind::StorageAlignment { .. }
            | OperationKind::FixedArrayLength { .. }
            | OperationKind::GlobalDescriptorTable { .. }
            | OperationKind::FxState { .. }
            | OperationKind::EstablishAccessReference { .. }
            | OperationKind::EstablishReference { .. }
            | OperationKind::ReleaseReference { .. }
            | OperationKind::EstablishScalarArray { .. }
            | OperationKind::EstablishActivationClaim { .. }
            | OperationKind::ReleaseActivationClaim { .. }
            | OperationKind::SplitActivationClaim { .. }
            | OperationKind::MergeActivationClaim { .. }
            | OperationKind::EstablishStructuralArray { .. }
            | OperationKind::EstablishZeroedStructural { .. }
            | OperationKind::EstablishStructuralLocal { .. }
            | OperationKind::EstablishPrimitiveLocal { .. }
            | OperationKind::PrimitiveScalarRead { .. }
            | OperationKind::StructuralByteSequenceFieldLength { .. }
            | OperationKind::StructuralByteSequenceFieldByteStore { .. }
            | OperationKind::WriteOnlyPrimitiveStore { .. }
            | OperationKind::ByteSequenceStore { .. }
            | OperationKind::StructuralByteSequenceFieldStore { .. }
            | OperationKind::StructuralByteViewFieldStore { .. }
            | OperationKind::StructuralByteSequenceFieldRead { .. }
            | OperationKind::StructuralScalarFieldStore { .. }
            | OperationKind::MoveStructuralField { .. }
            | OperationKind::StoreStructuralField { .. }
            | OperationKind::EstablishScalarCase { .. }
            | OperationKind::EstablishStructuralCase { .. }
            | OperationKind::StructuralCaseMembership { .. }
            | OperationKind::MoveStructuralValue { .. }
            | OperationKind::DecomposeStructuralValue { .. }
            | OperationKind::TransformContent { .. }
            | OperationKind::StructuralLeafCopy { .. }
            | OperationKind::StructuralCaseLeafCopy { .. }
            | OperationKind::EstablishByteSequenceConcatenation { .. }
            | OperationKind::EstablishByteSequenceLiteral { .. }
            | OperationKind::ByteSequenceLength { .. }
            | OperationKind::ByteSequenceRead { .. }
            | OperationKind::ByteSequenceWrite { .. }
            | OperationKind::ByteSequenceSubslice { .. }
            | OperationKind::ByteSequencePredicate { .. }
            | OperationKind::ByteSequenceEqual { .. }
            | OperationKind::EstablishElementView { .. }
            | OperationKind::EstablishMutableElementView { .. }
            | OperationKind::ElementViewLength { .. }
            | OperationKind::ElementViewRead { .. }
            | OperationKind::ElementViewSubslice { .. }
            | OperationKind::ElementViewFixedArray { .. }
            | OperationKind::ElementViewWrite { .. }
            | OperationKind::EstablishTrivialAffineLocal { .. }
            | OperationKind::EstablishRecord { .. }
            | OperationKind::SelectMachine { .. }
            | OperationKind::CallMachine { .. }
            | OperationKind::CallStructural { .. }
            | OperationKind::BoundaryCall { .. }
            | OperationKind::PortWrite { .. }
            | OperationKind::RegisterAccess { .. }
            | OperationKind::IntegerConstant { .. }
            | OperationKind::BooleanConstant { .. }
            | OperationKind::IeeeFloatConstant { .. }
            | OperationKind::FloatResultPolicy { .. }
            | OperationKind::IeeeFloatCompare { .. }
            | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
            | OperationKind::BooleanStructuralField { .. }
            | OperationKind::ScalarStructuralField { .. }
            | OperationKind::IntegerBitwiseNot { .. }
            | OperationKind::IntegerBitOp { .. }
            | OperationKind::IntegerWiden { .. }
            | OperationKind::IntegerExactCast { .. }
            | OperationKind::IntegerBitwiseXor { .. }
            | OperationKind::WrappingIntegerShiftLeft { .. }
            | OperationKind::WrappingIntegerShiftRight { .. }
            | OperationKind::ExactIntegerShiftLeft { .. }
            | OperationKind::ExactIntegerShiftRight { .. }
            | OperationKind::ExactIntegerAdd { .. }
            | OperationKind::ExactIntegerSubtract { .. }
            | OperationKind::ExactIntegerMultiply { .. }
            | OperationKind::ExactIntegerDivide { .. }
            | OperationKind::ExactIntegerRemainder { .. }
            | OperationKind::WrappingIntegerDivide { .. }
            | OperationKind::WrappingIntegerRemainder { .. }
            | OperationKind::SaturatingIntegerDivide { .. }
            | OperationKind::SaturatingIntegerRemainder { .. }
            | OperationKind::WrappingIntegerAdd { .. }
            | OperationKind::SaturatingIntegerAdd { .. }
            | OperationKind::WrappingIntegerSubtract { .. }
            | OperationKind::SaturatingIntegerSubtract { .. }
            | OperationKind::WrappingIntegerMultiply { .. }
            | OperationKind::SaturatingIntegerMultiply { .. }
            | OperationKind::TrappingInteger { .. }
            | OperationKind::AtomicAccess { .. }
            | OperationKind::AtomicFence { .. }
    };
}

struct MachineIndex<'m> {
    defs: Vec<Option<&'m Operation>>,
    types: Vec<Option<ScalarType>>,
    scalars: MachineScalarIndex<'m>,
}

impl<'m> MachineIndex<'m> {
    fn new(machine: &'m TerminalMachine) -> Self {
        let mut defs = Vec::new();
        let mut types = Vec::new();
        for parameter in machine.scalar_values() {
            dense_set(&mut types, parameter.id.get(), parameter.scalar_type);
        }
        for block in &machine.blocks {
            for operation in &block.operations {
                if let Some(result) = operation.result.scalar_ref() {
                    dense_set(&mut defs, result.id.get(), operation);
                }
            }
        }
        Self {
            defs,
            types,
            scalars: MachineScalarIndex::new(machine),
        }
    }

    fn def(&self, id: ValueId) -> Option<&'m Operation> {
        dense_get(&self.defs, id.get()).copied()
    }

    fn scalar_type(&self, id: ValueId) -> Option<ScalarType> {
        dense_get(&self.types, id.get()).copied()
    }

    fn const_val(&self, id: ValueId) -> Option<(ScalarType, IntegerValue)> {
        self.scalars.constant_value(id)
    }

    fn proves_bit_clear(&self, value: ValueId, bit: u64, state: &BlockState, depth: usize) -> bool {
        if depth > 8 {
            return false;
        }
        if (state.bit_clear_mask(value) & bit) == bit {
            return true;
        }
        if let Some((_, constant_value)) = self.const_val(value)
            && let Some(bits) = integer_value_u64(constant_value)
        {
            return (bits & bit) == 0;
        }
        let Some(operation) = self.def(value) else {
            return false;
        };
        match &operation.kind {
            OperationKind::IntegerBitwiseAnd { left, right } => {
                self.proves_bit_clear(*left, bit, state, depth + 1)
                    || self.proves_bit_clear(*right, bit, state, depth + 1)
            }
            OperationKind::IntegerBitwiseOr { left, right } => {
                self.proves_bit_clear(*left, bit, state, depth + 1)
                    && self.proves_bit_clear(*right, bit, state, depth + 1)
            }
            OperationKind::ScalarRepresentationView { operand, .. } => {
                self.proves_bit_clear(*operand, bit, state, depth + 1)
            }
            OperationKind::BooleanNot { .. }
            | OperationKind::BooleanEqual { .. }
            | OperationKind::IntegerEqual { .. }
            | OperationKind::IntegerLessThan { .. }
            | OperationKind::IntegerLessOrEqual { .. }
            | OperationKind::Call { .. }
            | OperationKind::CallUnit { .. }
            | OperationKind::CallStructuralScalar { .. }
            | OperationKind::CallStructuralWithScalarArguments { .. }
            | non_handle_analysis_operation_pattern!() => false,
        }
    }

    fn refine_condition(
        &self,
        condition: ValueId,
        truth: bool,
        state: &mut BlockState,
        acq_kinds: &[(AcqSite, HandleKind)],
        depth: usize,
    ) {
        if depth > 8 {
            return;
        }
        let Some(operation) = self.def(condition) else {
            return;
        };
        match &operation.kind {
            OperationKind::BooleanNot { operand } => {
                self.refine_condition(*operand, !truth, state, acq_kinds, depth + 1);
            }
            OperationKind::BooleanEqual { left, right } => {
                if let Some(boolean_value) = self.const_bool(*left) {
                    self.refine_condition(
                        *right,
                        truth == boolean_value,
                        state,
                        acq_kinds,
                        depth + 1,
                    );
                } else if let Some(boolean_value) = self.const_bool(*right) {
                    self.refine_condition(
                        *left,
                        truth == boolean_value,
                        state,
                        acq_kinds,
                        depth + 1,
                    );
                }
            }
            OperationKind::IntegerEqual { left, right } => {
                // Check `(flags & MASK) == 0` when truth is true.
                if truth {
                    if let Some((_, constant_value)) = self.const_val(*right)
                        && is_zero_constant(constant_value)
                    {
                        self.record_and_zero_fact(*left, state);
                    } else if let Some((_, constant_value)) = self.const_val(*left)
                        && is_zero_constant(constant_value)
                    {
                        self.record_and_zero_fact(*right, state);
                    }
                }
                self.refine_handle_equality(*left, *right, truth, state, acq_kinds);
                self.refine_handle_equality(*right, *left, truth, state, acq_kinds);
            }
            OperationKind::IntegerLessThan { left, right } => {
                self.refine_handle_lt(*left, *right, truth, state, acq_kinds);
            }
            OperationKind::IntegerLessOrEqual { left, right } => {
                self.refine_handle_le(*left, *right, truth, state, acq_kinds);
            }
            OperationKind::IntegerBitwiseAnd { .. }
            | OperationKind::IntegerBitwiseOr { .. }
            | OperationKind::ScalarRepresentationView { .. }
            | OperationKind::Call { .. }
            | OperationKind::CallUnit { .. }
            | OperationKind::CallStructuralScalar { .. }
            | OperationKind::CallStructuralWithScalarArguments { .. }
            | non_handle_analysis_operation_pattern!() => {}
        }
    }

    fn const_bool(&self, id: ValueId) -> Option<bool> {
        self.def(id).and_then(|operation| {
            if let OperationKind::BooleanConstant { value } = operation.kind {
                Some(value)
            } else {
                None
            }
        })
    }

    fn record_and_zero_fact(&self, value: ValueId, state: &mut BlockState) {
        let Some(operation) = self.def(value) else {
            return;
        };
        if let OperationKind::IntegerBitwiseAnd { left, right } = operation.kind {
            if let Some((_, constant_value)) = self.const_val(right)
                && let Some(mask) = integer_value_u64(constant_value)
            {
                state.record_bits_clear(left, mask);
            } else if let Some((_, constant_value)) = self.const_val(left)
                && let Some(mask) = integer_value_u64(constant_value)
            {
                state.record_bits_clear(right, mask);
            }
        }
    }

    fn for_pending_alias(
        state: &mut BlockState,
        acq_kinds: &[(AcqSite, HandleKind)],
        value: ValueId,
        mut update: impl FnMut(HandleKind, &ValueSet, &mut bool, &mut bool) -> Option<HandleState>,
    ) {
        for (site, handle_state) in &mut state.handles {
            let Some(&kind) = sorted_map_get(acq_kinds, site) else {
                continue;
            };
            let HandleState::PendingCheck {
                aliases,
                not_zero,
                not_minus_one,
            } = handle_state
            else {
                continue;
            };
            if aliases.contains(value)
                && let Some(next) = update(kind, aliases, not_zero, not_minus_one)
            {
                *handle_state = next;
            }
        }
    }

    fn handle_outcome(aliases: &ValueSet, live: bool) -> HandleState {
        let aliases = aliases.clone();
        if live {
            HandleState::Live { aliases }
        } else {
            HandleState::Failed { aliases }
        }
    }

    fn refine_handle_equality(
        &self,
        candidate: ValueId,
        other: ValueId,
        is_equal: bool,
        state: &mut BlockState,
        acq_kinds: &[(AcqSite, HandleKind)],
    ) {
        let Some((ty, constant_value)) = self.const_val(other) else {
            return;
        };
        let is_zero = is_zero_constant(constant_value);
        let is_neg_one = is_minus_one_constant(ty, constant_value);
        if !is_zero && !is_neg_one {
            return;
        }
        Self::for_pending_alias(
            state,
            acq_kinds,
            candidate,
            |kind, aliases, not_zero, not_minus_one| {
                if is_zero {
                    match kind {
                        HandleKind::WindowsRaw if is_equal => {
                            Some(Self::handle_outcome(aliases, false))
                        }
                        HandleKind::WindowsRaw => {
                            *not_zero = true;
                            (*not_zero && *not_minus_one)
                                .then(|| Self::handle_outcome(aliases, true))
                        }
                        HandleKind::Posix => is_equal.then(|| Self::handle_outcome(aliases, true)),
                    }
                } else if kind == HandleKind::WindowsRaw {
                    if is_equal {
                        Some(Self::handle_outcome(aliases, false))
                    } else {
                        *not_minus_one = true;
                        (*not_zero && *not_minus_one).then(|| Self::handle_outcome(aliases, true))
                    }
                } else {
                    None
                }
            },
        );
    }

    fn refine_handle_lt(
        &self,
        left: ValueId,
        right: ValueId,
        is_lt: bool,
        state: &mut BlockState,
        acq_kinds: &[(AcqSite, HandleKind)],
    ) {
        // Case 1: `handle < 0`
        if let Some((_, IntegerValue::Signed(0))) = self.const_val(right) {
            Self::for_pending_alias(state, acq_kinds, left, |kind, aliases, _, _| {
                (kind == HandleKind::Posix).then(|| Self::handle_outcome(aliases, !is_lt))
            });
        }
        // Case 2: `-1 < handle` (i.e. `handle >= 0` for POSIX) or `0 < handle` (valid for POSIX & Windows)
        if let Some((_, IntegerValue::Signed(constant_value))) = self.const_val(left) {
            Self::for_pending_alias(state, acq_kinds, right, |kind, aliases, _, _| {
                if constant_value == -1 && kind == HandleKind::Posix {
                    Some(Self::handle_outcome(aliases, is_lt))
                } else if constant_value == 0 && is_lt {
                    // `handle > 0` implies `>= 0` on POSIX and `!= 0 && != -1` on Windows.
                    Some(Self::handle_outcome(aliases, true))
                } else {
                    None
                }
            });
        }
    }

    fn refine_handle_le(
        &self,
        left: ValueId,
        right: ValueId,
        is_le: bool,
        state: &mut BlockState,
        acq_kinds: &[(AcqSite, HandleKind)],
    ) {
        // Case 1: `0 <= handle` (i.e. `handle >= 0` for POSIX)
        if let Some((_, IntegerValue::Signed(0))) = self.const_val(left) {
            Self::for_pending_alias(state, acq_kinds, right, |kind, aliases, _, _| {
                (kind == HandleKind::Posix).then(|| Self::handle_outcome(aliases, is_le))
            });
        }
        // Case 2: `handle <= -1` (i.e. `handle < 0` for POSIX)
        if let Some((_, IntegerValue::Signed(-1))) = self.const_val(right) {
            Self::for_pending_alias(state, acq_kinds, left, |kind, aliases, _, _| {
                (kind == HandleKind::Posix).then(|| Self::handle_outcome(aliases, !is_le))
            });
        }
    }
}

fn operation_scalar_uses(operation: &Operation) -> Vec<ValueId> {
    let mut uses = Vec::new();
    operation.kind.clone().map_scalar_uses(&mut |value| {
        uses.push(value);
        value
    });
    uses
}

fn direct_call_parts(kind: &OperationKind) -> Option<(MachineId, &[ValueId])> {
    match kind {
        OperationKind::Call {
            callee, arguments, ..
        }
        | OperationKind::CallUnit {
            callee, arguments, ..
        }
        | OperationKind::CallStructuralScalar {
            callee, arguments, ..
        }
        | OperationKind::CallStructuralWithScalarArguments {
            callee, arguments, ..
        } => Some((*callee, arguments.as_slice())),
        OperationKind::IntegerBitwiseAnd { .. }
        | OperationKind::IntegerBitwiseOr { .. }
        | OperationKind::ScalarRepresentationView { .. }
        | OperationKind::BooleanNot { .. }
        | OperationKind::BooleanEqual { .. }
        | OperationKind::IntegerEqual { .. }
        | OperationKind::IntegerLessThan { .. }
        | OperationKind::IntegerLessOrEqual { .. }
        | non_handle_analysis_operation_pattern!() => None,
    }
}

/// Checks if a local machine `callee` is a checked thin acquisition wrapper that
/// calls a reviewed open boundary and returns either the acquired handle or a
/// failure sentinel without escaping, storing, duplicating, or closing it.
fn classify_thin_acquire_wrapper(
    module: &TerminalModule,
    callee_id: MachineId,
    target_mechs: &TargetMechanisms,
) -> Option<AcquireBoundaryInfo> {
    let machine = module.machine(callee_id)?;
    let index = MachineIndex::new(machine);
    let mut found_acq: Option<(ValueId, AcquireBoundaryInfo)> = None;
    for block in &machine.blocks {
        for operation in &block.operations {
            if let OperationKind::BoundaryCall {
                boundary,
                arguments,
                ..
            } = &operation.kind
                && let Some(info) = target_mechs.acquisition(*boundary)
            {
                if found_acq.is_some() {
                    return None;
                }
                if let Some(flags_idx) = info.flags_scalar_index {
                    let &flags_val = arguments.get(flags_idx)?;
                    if !index.proves_bit_clear(
                        flags_val,
                        FILE_FLAG_DELETE_ON_CLOSE,
                        &BlockState::default(),
                        0,
                    ) {
                        return None;
                    }
                }
                let result_id = operation.result.scalar_ref()?.id;
                found_acq = Some((result_id, info.clone()));
            }
        }
    }
    let (acq_val, info) = found_acq?;
    // Track aliases of `acq_val` across simple straight-line/block-arg returns
    // in a single pass + sorted worklist BFS (zero per-block Vec allocations).
    let mut alias_edges: Vec<(ValueId, ValueId)> = Vec::new();
    for block in &machine.blocks {
        for operation in &block.operations {
            if let OperationKind::ScalarRepresentationView { operand, .. } = operation.kind
                && let Some(result) = operation.result.scalar_ref()
                && index.scalar_type(operand).and_then(scalar_bit_width)
                    == scalar_bit_width(result.scalar_type)
            {
                alias_edges.push((operand, result.id));
            }
        }
        let mut push_edge_bindings = |target: BlockId, arguments: &[ValueId]| {
            if let Some(target_block) = machine.block(&target) {
                for (&arg, param) in arguments.iter().zip(&target_block.parameters) {
                    alias_edges.push((arg, param.id));
                }
            }
        };
        match &block.terminator {
            Terminator::Jump {
                target, arguments, ..
            } => push_edge_bindings(*target, arguments),
            Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => {
                push_edge_bindings(when_true.target, &when_true.arguments);
                push_edge_bindings(when_false.target, &when_false.arguments);
            }
            Terminator::EliminateEmpty { .. }
            | Terminator::InvokeNoNormal { .. }
            | Terminator::ExternalCompletion { .. }
            | Terminator::StructuralCase { .. }
            | Terminator::Return { .. }
            | Terminator::ReturnUnit { .. }
            | Terminator::ReturnStructural { .. }
            | Terminator::Crash { .. }
            | Terminator::PrivilegeExit { .. } => {}
        }
    }
    let aliases = collect_handle_aliases_worklist(acq_val, &mut alias_edges);
    // Verify the handle never escapes or passes to any non-comparison op, and
    // every Return returns either an alias or a failure sentinel.
    for block in &machine.blocks {
        for operation in &block.operations {
            let uses = operation_scalar_uses(operation);
            if !uses.iter().any(|used| aliases.contains(*used)) {
                continue;
            }
            match &operation.kind {
                OperationKind::ScalarRepresentationView { .. }
                | OperationKind::IntegerEqual { .. }
                | OperationKind::IntegerLessThan { .. }
                | OperationKind::IntegerLessOrEqual { .. } => {}
                OperationKind::IntegerBitwiseAnd { .. }
                | OperationKind::IntegerBitwiseOr { .. }
                | OperationKind::BooleanNot { .. }
                | OperationKind::BooleanEqual { .. }
                | OperationKind::Call { .. }
                | OperationKind::CallUnit { .. }
                | OperationKind::CallStructuralScalar { .. }
                | OperationKind::CallStructuralWithScalarArguments { .. }
                | non_handle_analysis_operation_pattern!() => return None,
            }
        }
        match &block.terminator {
            Terminator::Return { value, .. } => {
                if aliases.contains(*value) {
                    continue;
                }
                let (value_type, constant_value) = index.const_val(*value)?;
                let valid_sentinel = match info.kind {
                    HandleKind::Posix => {
                        matches!(constant_value, IntegerValue::Signed(signed_value) if signed_value < 0)
                    }
                    HandleKind::WindowsRaw => {
                        is_zero_constant(constant_value)
                            || is_minus_one_constant(value_type, constant_value)
                    }
                };
                if !valid_sentinel {
                    return None;
                }
            }
            Terminator::ReturnUnit { .. } | Terminator::ReturnStructural { .. } => return None,
            Terminator::InvokeNoNormal { arguments, .. }
            | Terminator::ExternalCompletion { arguments, .. } => {
                if arguments.iter().any(|argument| aliases.contains(*argument)) {
                    return None;
                }
            }
            Terminator::EliminateEmpty { .. }
            | Terminator::Jump { .. }
            | Terminator::Conditional { .. }
            | Terminator::StructuralCase { .. }
            | Terminator::Crash { .. }
            | Terminator::PrivilegeExit { .. } => {}
        }
    }
    Some(info)
}

/// Checks if `machine` is a thin release wrapper for one of its scalar parameters:
/// takes `param_idx`, allows reviewed preserving calls before release, never
/// escapes/stores/duplicates it, releases it once via `release_boundary`, and
/// never uses it afterward.
fn match_thin_release_wrapper(
    machine: &TerminalMachine,
    release_boundary: BoundaryMachineId,
    target_sites: &[(BlockId, OperationId)],
    target_mechs: &TargetMechanisms,
    evidence: &mut Vec<ProofEvidenceRecord>,
) -> Option<usize> {
    if machine.parameters.is_empty() || target_sites.is_empty() {
        return None;
    }
    let index = MachineIndex::new(machine);
    for (parameter_index, parameter) in machine.parameters.iter().enumerate() {
        let synthetic_site = AcqSite {
            block: machine.entry,
            operation: OperationId::new(1).expect("nonzero op id"),
        };
        let mut entry_state = BlockState::default();
        entry_state.set_handle(
            synthetic_site,
            HandleState::Live {
                aliases: ValueSet::singleton(parameter.id),
            },
        );
        let acq_kinds = [(synthetic_site, HandleKind::Posix)];
        let mut entry_states: Vec<Option<BlockState>> = Vec::new();
        dense_set(&mut entry_states, machine.entry.get(), entry_state);
        let mut worklist = VecDeque::from([machine.entry]);
        let mut verified = Vec::new();
        let mut local_evidence = Vec::new();
        let mut steps = 0;
        let max_steps = machine.blocks.len() * 16 + 64;
        let mut ok = true;

        while let Some(block_id) = worklist.pop_front() {
            steps += 1;
            if steps > max_steps {
                ok = false;
                break;
            }
            let Some(block) = machine.block(&block_id) else {
                ok = false;
                break;
            };
            let Some(mut state) = dense_get(&entry_states, block_id.get()).cloned() else {
                ok = false;
                break;
            };
            for operation in &block.operations {
                if let OperationKind::BoundaryCall {
                    boundary,
                    arguments,
                    structural_arguments,
                    ..
                } = &operation.kind
                    && *boundary == release_boundary
                {
                    if !structural_arguments.is_empty() || arguments.len() != 1 {
                        ok = false;
                        break;
                    }
                    let arg = arguments[0];
                    match state.handle(synthetic_site) {
                        Some(HandleState::Live { aliases }) if aliases.contains(arg) => {
                            let aliases = aliases.clone();
                            state.set_handle(synthetic_site, HandleState::Released { aliases });
                            insert_sorted_set(&mut verified, (block_id, operation.id));
                        }
                        _ => {
                            ok = false;
                            break;
                        }
                    }
                    continue;
                }
                if let OperationKind::BoundaryCall {
                    boundary,
                    arguments,
                    ..
                } = &operation.kind
                    && let Some(pres_bytes) = target_mechs.preserving(*boundary)
                    && let Some(handle_state) = state.handle(synthetic_site)
                    && arguments
                        .iter()
                        .any(|argument| handle_state.contains(*argument))
                {
                    if matches!(handle_state, HandleState::Live { .. }) {
                        insert_sorted_set(
                            &mut local_evidence,
                            evidence_record(
                                machine.id,
                                block_id,
                                operation.id,
                                EVIDENCE_PRESERVE,
                                pres_bytes.to_vec(),
                            ),
                        );
                        continue;
                    }
                    ok = false;
                    break;
                }
                if let OperationKind::ScalarRepresentationView { operand, .. } = operation.kind {
                    if let Some(handle_state) = state.handle_mut(synthetic_site)
                        && handle_state.contains(operand)
                    {
                        if handle_state.is_released_or_done() {
                            ok = false;
                            break;
                        }
                        let Some(result) = operation.result.scalar_ref() else {
                            ok = false;
                            break;
                        };
                        if index.scalar_type(operand).and_then(scalar_bit_width)
                            != scalar_bit_width(result.scalar_type)
                        {
                            ok = false;
                            break;
                        }
                        if let HandleState::Live { aliases } = handle_state {
                            aliases.insert(result.id);
                        }
                    }
                    continue;
                }
                let uses = operation_scalar_uses(operation);
                if uses.iter().any(|used| {
                    state
                        .handle(synthetic_site)
                        .is_some_and(|handle_state| handle_state.contains(*used))
                }) {
                    ok = false;
                    break;
                }
            }
            if !ok {
                break;
            }
            match &block.terminator {
                Terminator::Return { value, .. } => {
                    if state.handle(synthetic_site).is_some_and(|handle_state| {
                        handle_state.contains(*value) || !handle_state.is_released_or_done()
                    }) {
                        ok = false;
                        break;
                    }
                }
                Terminator::ReturnUnit { .. } | Terminator::ReturnStructural { .. } => {
                    if state
                        .handle(synthetic_site)
                        .is_some_and(|handle_state| !handle_state.is_released_or_done())
                    {
                        ok = false;
                        break;
                    }
                }
                Terminator::Crash { .. }
                | Terminator::PrivilegeExit { .. }
                | Terminator::EliminateEmpty { .. } => {}
                Terminator::InvokeNoNormal { arguments, .. }
                | Terminator::ExternalCompletion { arguments, .. } => {
                    if arguments.iter().any(|argument| {
                        state
                            .handle(synthetic_site)
                            .is_some_and(|handle_state| handle_state.contains(*argument))
                    }) {
                        ok = false;
                        break;
                    }
                }
                Terminator::Jump { .. }
                | Terminator::Conditional { .. }
                | Terminator::StructuralCase { .. } => {
                    propagate_successors(
                        machine,
                        block,
                        &index,
                        &state,
                        &acq_kinds,
                        &mut entry_states,
                        &mut worklist,
                    );
                }
            }
        }
        if ok && verified.as_slice() == target_sites {
            for record in local_evidence {
                insert_sorted_set(evidence, record);
            }
            return Some(parameter_index);
        }
    }
    None
}

fn push_edge_state(
    machine: &TerminalMachine,
    index: &MachineIndex<'_>,
    acq_kinds: &[(AcqSite, HandleKind)],
    entry_states: &mut Vec<Option<BlockState>>,
    worklist: &mut VecDeque<BlockId>,
    target_id: BlockId,
    arguments: &[ValueId],
    mut edge_state: BlockState,
    depth: usize,
) {
    let Some(target_block) = machine.block(&target_id) else {
        return;
    };
    // Short-circuit boolean join blocks (`a && b` / `a || b`) have no operations
    // and immediately branch on their boolean block parameter. Forward each
    // incoming edge through the branch so short-circuited false/true paths keep
    // their exact handle-check facts without colliding at the join.
    if depth < 4
        && target_block.operations.is_empty()
        && let Terminator::Conditional {
            condition,
            when_true,
            when_false,
        } = &target_block.terminator
        && let Some(param_pos) = target_block
            .parameters
            .iter()
            .position(|param| param.id == *condition)
        && let Some(&cond_arg) = arguments.get(param_pos)
    {
        let remap = |branch_args: &[ValueId]| -> Vec<ValueId> {
            branch_args
                .iter()
                .map(|argument| {
                    target_block
                        .parameters
                        .iter()
                        .position(|parameter| parameter.id == *argument)
                        .and_then(|parameter_position| arguments.get(parameter_position).copied())
                        .unwrap_or(*argument)
                })
                .collect()
        };
        if let Some(constant) = edge_state
            .known_bool(cond_arg)
            .or_else(|| index.const_bool(cond_arg))
        {
            let branch = if constant { when_true } else { when_false };
            let mapped = remap(&branch.arguments);
            push_edge_state(
                machine,
                index,
                acq_kinds,
                entry_states,
                worklist,
                branch.target,
                &mapped,
                edge_state,
                depth + 1,
            );
            return;
        }
        for (truth, branch) in [(true, when_true), (false, when_false)] {
            let mut branch_state = edge_state.clone();
            branch_state.set_known_bool(cond_arg, truth);
            index.refine_condition(cond_arg, truth, &mut branch_state, acq_kinds, 0);
            let mapped = remap(&branch.arguments);
            push_edge_state(
                machine,
                index,
                acq_kinds,
                entry_states,
                worklist,
                branch.target,
                &mapped,
                branch_state,
                depth + 1,
            );
        }
        return;
    }

    for (arg, param) in arguments.iter().zip(&target_block.parameters) {
        for (_, handle_state) in &mut edge_state.handles {
            if handle_state.contains(*arg) {
                match handle_state {
                    HandleState::PendingCheck { aliases, .. }
                    | HandleState::Live { aliases }
                    | HandleState::Failed { aliases }
                    | HandleState::Released { aliases }
                    | HandleState::Done { aliases } => {
                        aliases.insert(param.id);
                    }
                    HandleState::Unacquired | HandleState::Invalid => {}
                }
            }
        }
        let mask = edge_state.bit_clear_mask(*arg);
        if mask != 0 {
            edge_state.record_bits_clear(param.id, mask);
        }
    }
    let changed = match dense_get(entry_states, target_id.get()) {
        None => {
            dense_set(entry_states, target_id.get(), edge_state);
            true
        }
        Some(existing) => {
            let joined = existing.join(&edge_state);
            if joined != *existing {
                dense_set(entry_states, target_id.get(), joined);
                true
            } else {
                false
            }
        }
    };
    if changed {
        worklist.push_back(target_id);
    }
}

fn propagate_successors(
    machine: &TerminalMachine,
    block: &terminal_psi::Block,
    index: &MachineIndex<'_>,
    state: &BlockState,
    acq_kinds: &[(AcqSite, HandleKind)],
    entry_states: &mut Vec<Option<BlockState>>,
    worklist: &mut VecDeque<BlockId>,
) {
    match &block.terminator {
        Terminator::Jump {
            target, arguments, ..
        } => {
            push_edge_state(
                machine,
                index,
                acq_kinds,
                entry_states,
                worklist,
                *target,
                arguments,
                state.clone(),
                0,
            );
        }
        Terminator::Conditional {
            condition,
            when_true,
            when_false,
        } => {
            for (truth, branch) in [(true, when_true), (false, when_false)] {
                let mut branch_state = state.clone();
                branch_state.set_known_bool(*condition, truth);
                index.refine_condition(*condition, truth, &mut branch_state, acq_kinds, 0);
                push_edge_state(
                    machine,
                    index,
                    acq_kinds,
                    entry_states,
                    worklist,
                    branch.target,
                    &branch.arguments,
                    branch_state,
                    0,
                );
            }
        }
        Terminator::StructuralCase { cases, .. } => {
            for edge in cases {
                push_edge_state(
                    machine,
                    index,
                    acq_kinds,
                    entry_states,
                    worklist,
                    edge.target,
                    &[],
                    state.clone(),
                    0,
                );
            }
        }
        Terminator::EliminateEmpty { .. }
        | Terminator::InvokeNoNormal { .. }
        | Terminator::ExternalCompletion { .. }
        | Terminator::Return { .. }
        | Terminator::ReturnUnit { .. }
        | Terminator::ReturnStructural { .. }
        | Terminator::Crash { .. }
        | Terminator::PrivilegeExit { .. } => {}
    }
}

#[derive(Debug, Clone, Copy)]
enum TargetReleaseCall {
    Boundary(BoundaryMachineId),
    Wrapper { callee: MachineId, param_idx: usize },
}

fn verify_machine_bounded_releases(
    module: &TerminalModule,
    machine: &TerminalMachine,
    target_call: TargetReleaseCall,
    target_sites: &[(BlockId, OperationId)],
    target_mechs: &TargetMechanisms,
    raw_release_bytes: &[u8],
    evidence: &mut Vec<ProofEvidenceRecord>,
) -> bool {
    if target_sites.is_empty() {
        return true;
    }
    let index = MachineIndex::new(machine);
    let mut acq_kinds: Vec<(AcqSite, HandleKind)> = Vec::new();
    let mut acq_mech_bytes: Vec<(AcqSite, Vec<u8>)> = Vec::new();
    let mut entry_states: Vec<Option<BlockState>> = Vec::new();
    dense_set(
        &mut entry_states,
        machine.entry.get(),
        BlockState::default(),
    );
    let mut worklist = VecDeque::from([machine.entry]);
    let mut verified_releases: Vec<(BlockId, OperationId)> = Vec::new();
    let mut released_acqs: Vec<AcqSite> = Vec::new();
    let mut preserving_records: Vec<(AcqSite, Vec<ProofEvidenceRecord>)> = Vec::new();

    let mut steps = 0;
    let max_steps = machine.blocks.len() * 16 + 64;

    while let Some(block_id) = worklist.pop_front() {
        steps += 1;
        if steps > max_steps {
            return false;
        }
        let Some(block) = machine.block(&block_id) else {
            return false;
        };
        let Some(mut state) = dense_get(&entry_states, block_id.get()).cloned() else {
            return false;
        };

        for operation in &block.operations {
            // 1. Check if this op is a target release site.
            let is_target_release = match (target_call, &operation.kind) {
                (
                    TargetReleaseCall::Boundary(rel_boundary),
                    OperationKind::BoundaryCall {
                        boundary,
                        arguments,
                        structural_arguments,
                        ..
                    },
                ) if *boundary == rel_boundary => {
                    if !structural_arguments.is_empty() || arguments.len() != 1 {
                        return false;
                    }
                    Some(arguments[0])
                }
                (TargetReleaseCall::Wrapper { callee, param_idx }, kind) => direct_call_parts(kind)
                    .and_then(|(candidate_callee, args)| {
                        (candidate_callee == callee)
                            .then(|| args.get(param_idx).copied())
                            .flatten()
                    }),
                _ => None,
            };

            if let Some(handle_arg) = is_target_release {
                let matching: Vec<_> = state
                    .handles
                    .iter()
                    .filter(|(_, handle_state)| handle_state.contains(handle_arg))
                    .map(|&(site, ref handle_state)| (site, handle_state.clone()))
                    .collect();
                let [(acq_site, HandleState::Live { aliases })] = matching.as_slice() else {
                    return false;
                };
                let acq_site = *acq_site;
                state.set_handle(
                    acq_site,
                    HandleState::Released {
                        aliases: aliases.clone(),
                    },
                );
                insert_sorted_set(&mut verified_releases, (block_id, operation.id));
                insert_sorted_set(&mut released_acqs, acq_site);
                insert_sorted_set(
                    evidence,
                    evidence_record(
                        machine.id,
                        block_id,
                        operation.id,
                        EVIDENCE_RELEASE,
                        raw_release_bytes.to_vec(),
                    ),
                );
                continue;
            }

            // 2. Check if this op is a reviewed acquisition site (direct or thin wrapper).
            let acquired_info = if let OperationKind::BoundaryCall {
                boundary,
                arguments,
                ..
            } = &operation.kind
            {
                target_mechs.acquisition(*boundary).and_then(|info| {
                    if let Some(flags_idx) = info.flags_scalar_index {
                        let &flags_val = arguments.get(flags_idx)?;
                        if !index.proves_bit_clear(flags_val, FILE_FLAG_DELETE_ON_CLOSE, &state, 0)
                        {
                            return None;
                        }
                    }
                    Some(info.clone())
                })
            } else {
                direct_call_parts(&operation.kind).and_then(|(callee, _)| {
                    classify_thin_acquire_wrapper(module, callee, target_mechs)
                })
            };

            if let Some(info) = acquired_info
                && let Some(result) = operation.result.scalar_ref()
            {
                let acq_site = AcqSite {
                    block: block_id,
                    operation: operation.id,
                };
                // Re-acquiring on a loop back-edge while previous instance is still Live/PendingCheck fails.
                if matches!(
                    state.handle(acq_site),
                    Some(HandleState::Live { .. } | HandleState::PendingCheck { .. })
                ) {
                    state.set_handle(acq_site, HandleState::Invalid);
                } else {
                    sorted_map_set(&mut acq_kinds, acq_site, info.kind);
                    sorted_map_set(&mut acq_mech_bytes, acq_site, info.mechanism_bytes);
                    state.set_handle(
                        acq_site,
                        HandleState::PendingCheck {
                            aliases: ValueSet::singleton(result.id),
                            not_zero: false,
                            not_minus_one: false,
                        },
                    );
                }
                continue;
            }

            // 3. Identity-preserving bit-cast (`ScalarRepresentationView` of equal bit width).
            if let OperationKind::ScalarRepresentationView { operand, .. } = operation.kind {
                let mut touched = false;
                for (_, handle_state) in &mut state.handles {
                    if !handle_state.contains(operand) {
                        continue;
                    }
                    touched = true;
                    if handle_state.is_released_or_done() {
                        return false;
                    }
                    let Some(result) = operation.result.scalar_ref() else {
                        *handle_state = HandleState::Invalid;
                        continue;
                    };
                    if index.scalar_type(operand).and_then(scalar_bit_width)
                        != scalar_bit_width(result.scalar_type)
                    {
                        *handle_state = HandleState::Invalid;
                        continue;
                    }
                    match handle_state {
                        HandleState::PendingCheck { aliases, .. }
                        | HandleState::Live { aliases }
                        | HandleState::Failed { aliases } => {
                            aliases.insert(result.id);
                        }
                        HandleState::Unacquired
                        | HandleState::Released { .. }
                        | HandleState::Done { .. }
                        | HandleState::Invalid => *handle_state = HandleState::Invalid,
                    }
                }
                if touched {
                    continue;
                }
            }

            // 4. Comparisons do not escape or mutate a handle, unless used after release.
            if matches!(
                operation.kind,
                OperationKind::IntegerEqual { .. }
                    | OperationKind::IntegerLessThan { .. }
                    | OperationKind::IntegerLessOrEqual { .. }
            ) {
                let uses = operation_scalar_uses(operation);
                for (_, handle_state) in &state.handles {
                    if handle_state.is_released_or_done()
                        && uses.iter().any(|used| handle_state.contains(*used))
                    {
                        return false;
                    }
                }
                continue;
            }

            // 5. Reviewed preserving boundary calls.
            if let OperationKind::BoundaryCall {
                boundary,
                arguments,
                ..
            } = &operation.kind
                && let Some(pres_bytes) = target_mechs.preserving(*boundary)
            {
                let mut any_handle = false;
                for (acq_site, handle_state) in &mut state.handles {
                    if !arguments
                        .iter()
                        .any(|argument| handle_state.contains(*argument))
                    {
                        continue;
                    }
                    any_handle = true;
                    match handle_state {
                        HandleState::Live { .. } => {
                            sorted_map_entry_vec(&mut preserving_records, *acq_site).push(
                                evidence_record(
                                    machine.id,
                                    block_id,
                                    operation.id,
                                    EVIDENCE_PRESERVE,
                                    pres_bytes.to_vec(),
                                ),
                            );
                        }
                        HandleState::Released { .. } | HandleState::Done { .. } => return false,
                        // Querying before proving successful acquisition violates Obligation 1/3.
                        HandleState::Unacquired
                        | HandleState::PendingCheck { .. }
                        | HandleState::Failed { .. }
                        | HandleState::Invalid => *handle_state = HandleState::Invalid,
                    }
                }
                if any_handle {
                    continue;
                }
            }

            // 6. Any other operation touching a tracked handle escapes/mutates/uses it.
            let uses = operation_scalar_uses(operation);
            for (_, handle_state) in &mut state.handles {
                if !uses.iter().any(|used| handle_state.contains(*used)) {
                    continue;
                }
                if handle_state.is_released_or_done() {
                    return false;
                }
                *handle_state = HandleState::Invalid;
            }
        }

        // Terminator checks.
        match &block.terminator {
            Terminator::Return { value, .. } => {
                for (_, handle_state) in &state.handles {
                    if handle_state.contains(*value) {
                        return false;
                    }
                    if matches!(
                        handle_state,
                        HandleState::Live { .. } | HandleState::PendingCheck { .. }
                    ) {
                        return false;
                    }
                }
            }
            Terminator::ReturnUnit { .. } | Terminator::ReturnStructural { .. } => {
                for (_, handle_state) in &state.handles {
                    if matches!(
                        handle_state,
                        HandleState::Live { .. } | HandleState::PendingCheck { .. }
                    ) {
                        return false;
                    }
                }
            }
            Terminator::InvokeNoNormal { arguments, .. }
            | Terminator::ExternalCompletion { arguments, .. } => {
                for (_, handle_state) in &state.handles {
                    if arguments
                        .iter()
                        .any(|argument| handle_state.contains(*argument))
                    {
                        return false;
                    }
                }
            }
            Terminator::Crash { .. }
            | Terminator::PrivilegeExit { .. }
            | Terminator::EliminateEmpty { .. } => {}
            Terminator::Jump { .. }
            | Terminator::Conditional { .. }
            | Terminator::StructuralCase { .. } => {
                propagate_successors(
                    machine,
                    block,
                    &index,
                    &state,
                    &acq_kinds,
                    &mut entry_states,
                    &mut worklist,
                );
            }
        }
    }

    if verified_releases.as_slice() != target_sites {
        return false;
    }

    for acq_site in released_acqs {
        if let Some(mech_bytes) = sorted_map_get(&acq_mech_bytes, &acq_site) {
            insert_sorted_set(
                evidence,
                evidence_record(
                    machine.id,
                    acq_site.block,
                    acq_site.operation,
                    EVIDENCE_ACQUIRE,
                    mech_bytes.clone(),
                ),
            );
        }
        if let Some(records) = sorted_map_remove(&mut preserving_records, &acq_site) {
            for record in records {
                insert_sorted_set(evidence, record);
            }
        }
    }

    true
}

fn selected_boundary_call(
    operation: &abstract_operations::AbstractOperation,
    required: BoundaryMachineId,
) -> Option<InvocationSite> {
    let (boundary, site, _) = crate::abstract_boundary_invocation(operation)?;
    (boundary == required).then_some(site)
}

fn collect_selected_machines(module: &TerminalModule) -> Vec<MachineId> {
    let mut selected = Vec::new();
    for machine in &module.machines {
        for operation in machine.operations() {
            if let OperationKind::SelectMachine { descriptor } = operation.kind
                && let Some(desc) = module.execution.callables.descriptor(descriptor)
            {
                selected.push(desc.machine);
            }
        }
    }
    if !selected.is_sorted() {
        selected.sort_unstable();
    }
    selected.dedup();
    selected
}

fn verify_wrapper_callers(
    module: &TerminalModule,
    plan: &abstract_operations::AbstractOperationPlan,
    wrapper_id: MachineId,
    param_idx: usize,
    target_mechs: &TargetMechanisms,
    raw_release_bytes: &[u8],
    selected_machines: &mut Option<Vec<MachineId>>,
    evidence: &mut Vec<ProofEvidenceRecord>,
    depth: usize,
) -> bool {
    if depth >= MAX_WRAPPER_DEPTH || wrapper_id == plan.entry {
        return false;
    }
    let taken_as_value = selected_machines
        .get_or_insert_with(|| collect_selected_machines(module))
        .binary_search(&wrapper_id)
        .is_ok();
    if taken_as_value {
        return false;
    }
    let mut found_caller = false;
    for function in &plan.functions {
        let Some(caller_machine) = module.machine(function.machine) else {
            return false;
        };
        let mut call_sites = Vec::new();
        for block in &caller_machine.blocks {
            for operation in &block.operations {
                if let Some((callee, _)) = direct_call_parts(&operation.kind)
                    && callee == wrapper_id
                {
                    insert_sorted_set(&mut call_sites, (block.id, operation.id));
                }
            }
            if let Terminator::InvokeNoNormal { callee, .. } = block.terminator
                && callee == wrapper_id
            {
                return false;
            }
        }
        if call_sites.is_empty() {
            continue;
        }
        found_caller = true;
        if !verify_machine_bounded_releases(
            module,
            caller_machine,
            TargetReleaseCall::Wrapper {
                callee: wrapper_id,
                param_idx,
            },
            &call_sites,
            target_mechs,
            raw_release_bytes,
            evidence,
        ) {
            return false;
        }
    }
    found_caller
}

fn verify_release_boundary(
    kind: ReleaseKind,
    artifact: &terminal_codec::CanonicalTerminalArtifact,
    plan: &abstract_operations::AbstractOperationPlan,
    boundary: BoundaryMachineId,
    settlement: &AdmittedBoundarySettlement<'_>,
    target_mechs: &TargetMechanisms,
    selected_machines: &mut Option<Vec<MachineId>>,
) -> Option<TerminalMechanismIdentity> {
    let module = artifact.semantic_module();
    let declaration = module.boundary_machine(boundary)?;
    if plan.psi != artifact.closed_module().identity()
        || plan.boundary_machine(boundary) != Some(declaration)
        || !kind.admits_declaration(declaration, settlement)
    {
        return None;
    }

    let raw_bytes = terminal_mechanism_identity_bytes(kind.raw_mechanism());
    let mut evidence = Vec::new();
    let mut found_any = false;

    for function in &plan.functions {
        let machine = module.machine(function.machine)?;
        let mut machine_sites = Vec::new();
        for block in &function.blocks {
            let mut original = machine
                .block(&block.block)
                .into_iter()
                .flat_map(|orig_block| orig_block.boundary_invocations())
                .filter(|call| call.boundary == boundary);
            let selected = block
                .operations
                .iter()
                .filter_map(|operation| selected_boundary_call(operation, boundary));
            for site in selected {
                let call = original.next()?;
                if site != call.site || !call.structural_arguments.is_empty() {
                    return None;
                }
                let InvocationSite::Operation(op_id) = site else {
                    return None;
                };
                insert_sorted_set(&mut machine_sites, (block.block, op_id));
            }
            if original.next().is_some() {
                return None;
            }
        }
        if machine_sites.is_empty() {
            continue;
        }
        found_any = true;
        if verify_machine_bounded_releases(
            module,
            machine,
            TargetReleaseCall::Boundary(boundary),
            &machine_sites,
            target_mechs,
            &raw_bytes,
            &mut evidence,
        ) {
            continue;
        }
        let parameter_index = match_thin_release_wrapper(
            machine,
            boundary,
            &machine_sites,
            target_mechs,
            &mut evidence,
        )?;
        for &(block_id, op_id) in &machine_sites {
            insert_sorted_set(
                &mut evidence,
                evidence_record(
                    machine.id,
                    block_id,
                    op_id,
                    EVIDENCE_RELEASE,
                    raw_bytes.clone(),
                ),
            );
        }
        if !verify_wrapper_callers(
            module,
            plan,
            machine.id,
            parameter_index,
            target_mechs,
            &raw_bytes,
            selected_machines,
            &mut evidence,
            0,
        ) {
            return None;
        }
    }

    if !found_any || evidence.is_empty() {
        return None;
    }

    let mut proof = DomainDigestEncoder::new(kind.domain());
    proof.raw(artifact.manifest().identity().as_bytes());
    proof.u64(plan.entry.get());
    proof.u64(boundary.get());
    proof.bytes(&raw_bytes);
    for record in &evidence {
        proof.byte(record.tag);
        proof.u64(record.machine.get());
        proof.u64(record.block.get());
        proof.bytes(&record.site);
        proof.bytes(&record.mechanism_bytes);
    }
    Some(
        kind.with_proof(CheckedSyscallArgumentContractIdentity::from_digest(
            proof.finish(),
        )),
    )
}

pub(crate) fn classify_bounded_releases(
    artifact: &terminal_codec::CanonicalTerminalArtifact,
    plan: &abstract_operations::AbstractOperationPlan,
    settlements: &[AdmittedBoundarySettlement<'_>],
    mechanisms: &mut [AdmittedTerminalMechanism],
    supplied: &TerminalAuthorityPolicy,
    rows: &mut Vec<TerminalAuthorityPolicyRow>,
) {
    let module = artifact.semantic_module();
    let mut updates = Vec::new();
    let mut target_mechanisms: Vec<(TargetProfile, TargetMechanisms)> = Vec::new();
    let mut settlements_by_boundary: Option<Vec<(BoundaryMachineId, usize)>> = None;
    let mut selected_machines: Option<Vec<MachineId>> = None;
    for (mechanism_index, leaf) in mechanisms.iter().enumerate() {
        let Some(kind) = release_kind(leaf.mechanism) else {
            continue;
        };
        if supplied.classify(leaf.mechanism).is_ok() {
            continue;
        }
        let settlement = if settlements.len() <= 8 {
            settlements
                .iter()
                .find(|settlement| settlement.boundary == leaf.boundary)
        } else {
            let index = settlements_by_boundary.get_or_insert_with(|| {
                let mut entries: Vec<(BoundaryMachineId, usize)> = settlements
                    .iter()
                    .enumerate()
                    .map(|(settlement_index, settlement)| (settlement.boundary, settlement_index))
                    .collect();
                sort_dedup_by_key(&mut entries);
                entries
            });
            index
                .binary_search_by_key(&leaf.boundary, |(id, _)| *id)
                .ok()
                .map(|entry_position| &settlements[index[entry_position].1])
        };
        let Some(settlement) = settlement else {
            continue;
        };
        let target = kind.target();
        let target_pos = match target_mechanisms
            .iter()
            .position(|(known, _)| *known == target)
        {
            Some(target_position) => target_position,
            None => {
                let collected = collect_target_mechanisms(target, module, mechanisms);
                target_mechanisms.push((target, collected));
                target_mechanisms.len() - 1
            }
        };
        if let Some(checked) = verify_release_boundary(
            kind,
            artifact,
            plan,
            leaf.boundary,
            settlement,
            &target_mechanisms[target_pos].1,
            &mut selected_machines,
        ) {
            updates.push((mechanism_index, checked));
        }
    }
    for (mechanism_index, checked) in updates {
        mechanisms[mechanism_index].mechanism = checked;
        rows.push(TerminalAuthorityPolicyRow::new(
            checked,
            TerminalAuthorityDisposition::from_classes([]),
        ));
    }
}

fn collect_handle_aliases_worklist(
    seed: ValueId,
    alias_edges: &mut [(ValueId, ValueId)],
) -> ValueSet {
    let mut aliases = ValueSet::singleton(seed);
    if alias_edges.is_empty() {
        return aliases;
    }
    if !alias_edges.is_sorted_by_key(|&(source, _)| source) {
        alias_edges.sort_unstable_by_key(|&(source, _)| source);
    }
    let mut worklist = vec![seed];
    let mut head_index = 0usize;
    while head_index < worklist.len() {
        let source = worklist[head_index];
        head_index += 1;
        let start_index = alias_edges.partition_point(|&(edge_source, _)| edge_source < source);
        for &(edge_source, target) in &alias_edges[start_index..] {
            if edge_source != source {
                break;
            }
            if aliases.insert(target) {
                worklist.push(target);
            }
        }
    }
    aliases
}

#[cfg(test)]
mod tests {
    use super::*;
    use build_providers::plans::BoundaryCallingPlanCommitment;

    #[test]
    fn recognizes_release_mechanisms_on_all_five_hosted_targets_and_rejects_substitutions() {
        let checked = CheckedSyscallArgumentContractIdentity::from_digest([9; 32]);
        assert!(matches!(
            release_kind(
                SyscallTerminalMechanismIdentity::new(TargetProfile::LinuxX64, 3, checked).into()
            ),
            Some(ReleaseKind::LinuxSyscallClose {
                target: TargetProfile::LinuxX64,
                ..
            })
        ));
        assert!(matches!(
            release_kind(
                SyscallTerminalMechanismIdentity::new(TargetProfile::LinuxArm64, 57, checked)
                    .into()
            ),
            Some(ReleaseKind::LinuxSyscallClose {
                target: TargetProfile::LinuxArm64,
                ..
            })
        ));
        // Wrong syscall number for target stays None.
        assert!(
            release_kind(
                SyscallTerminalMechanismIdentity::new(TargetProfile::LinuxX64, 57, checked).into()
            )
            .is_none()
        );
        assert!(
            release_kind(
                SyscallTerminalMechanismIdentity::new(TargetProfile::LinuxArm64, 3, checked).into()
            )
            .is_none()
        );

        for target in [TargetProfile::MacosArm64, TargetProfile::MacosX64] {
            let darwin_close = target::normalize_foreign_locator(
                target::ForeignLocatorCandidate::MachODylibSymbol {
                    install_name: b"/usr/lib/libSystem.B.dylib".to_vec(),
                    symbol: b"_close".to_vec(),
                },
                target,
            )
            .unwrap();
            let darwin_raw = NormalizedForeignTerminalMechanismIdentity::from_normalized_locator(
                &darwin_close,
                BoundaryCallingPlanCommitment::from_digest([4; 32]),
            );
            assert!(matches!(
                release_kind(darwin_raw.into()),
                Some(ReleaseKind::DarwinLibSystemClose { target: t, .. }) if t == target
            ));
            // Already-checked foreign contract is distinct and not re-matched as unconstrained.
            assert!(
                release_kind(darwin_raw.with_checked_argument_contract(checked).into()).is_none()
            );
        }

        for target in [TargetProfile::WindowsX64, TargetProfile::WindowsArm64] {
            let pe_raw = |library: &[u8]| {
                let locator = target::normalize_foreign_locator(
                    target::ForeignLocatorCandidate::PeByName {
                        library: library.to_vec(),
                        export: b"CloseHandle".to_vec(),
                    },
                    target,
                )
                .unwrap();
                NormalizedForeignTerminalMechanismIdentity::from_normalized_locator(
                    &locator,
                    BoundaryCallingPlanCommitment::from_digest([5; 32]),
                )
            };
            assert!(matches!(
                release_kind(pe_raw(b"kernel32.dll").into()),
                Some(ReleaseKind::WindowsCloseHandle { target: t, .. }) if t == target
            ));
            assert!(release_kind(pe_raw(b"other.dll").into()).is_none());
        }
    }

    #[test]
    fn preservation_allowlist_excludes_duplication_and_disposition_mutation() {
        // Linux dup (32 on x64, 23 on arm64) has empty authority but is NOT preserving.
        assert!(!is_linux_preserving_syscall(TargetProfile::LinuxX64, 32));
        assert!(!is_linux_preserving_syscall(TargetProfile::LinuxArm64, 23));
        assert!(is_linux_preserving_syscall(TargetProfile::LinuxX64, 5)); // fstat
        assert!(is_linux_preserving_syscall(TargetProfile::LinuxArm64, 80)); // fstat

        // macOS _dup is NOT preserving, _fstat / _fstat$INODE64 ARE preserving.
        for target in [TargetProfile::MacosArm64, TargetProfile::MacosX64] {
            let darwin_dup =
                super::super::host_cohorts::darwin_libsystem_locator(target, b"_dup").unwrap();
            let darwin_fstat =
                super::super::host_cohorts::darwin_libsystem_locator(target, b"_fstat").unwrap();
            let darwin_fstat_inode64 =
                super::super::host_cohorts::darwin_libsystem_locator(target, b"_fstat$INODE64")
                    .unwrap();
            let preserves = |locator: &target::ForeignLocatorIdentityDigest| {
                HostImport::new(target, *locator).file_handle_effect()
                    == Some(FileHandleEffect::Preserve)
            };
            assert!(!preserves(&darwin_dup));
            assert!(preserves(&darwin_fstat));
            assert!(preserves(&darwin_fstat_inode64));
        }

        // Windows DuplicateHandle and SetFileInformationByHandle are NOT preserving.
        for target in [TargetProfile::WindowsX64, TargetProfile::WindowsArm64] {
            let preserves = |locator: &target::ForeignLocatorIdentityDigest| {
                HostImport::new(target, *locator).file_handle_effect()
                    == Some(FileHandleEffect::Preserve)
            };
            assert!(!preserves(
                &pe_locator(target, b"kernel32.dll", b"DuplicateHandle").unwrap()
            ));
            assert!(!preserves(
                &pe_locator(target, b"kernel32.dll", b"SetFileInformationByHandle").unwrap()
            ));
            assert!(preserves(
                &pe_locator(target, b"kernel32.dll", b"GetFinalPathNameByHandleW").unwrap()
            ));
            assert!(preserves(
                &pe_locator(target, b"ntdll.dll", b"NtQueryInformationFile").unwrap()
            ));
        }
    }

    #[test]
    fn handle_state_lattice_intersects_live_aliases_unions_released_and_rejects_mismatches() {
        let v1 = ValueId::FIRST;
        let value_2 = ValueId::new(2).unwrap();
        let mut s12 = ValueSet::singleton(v1);
        s12.insert(value_2);
        let live_12 = HandleState::Live {
            aliases: s12.clone(),
        };
        let live_1 = HandleState::Live {
            aliases: ValueSet::singleton(v1),
        };
        assert_eq!(live_12.join(&live_1), live_1);

        let rel_1 = HandleState::Released {
            aliases: ValueSet::singleton(v1),
        };
        let rel_2 = HandleState::Released {
            aliases: ValueSet::singleton(value_2),
        };
        assert_eq!(rel_1.join(&rel_2), HandleState::Released { aliases: s12 });

        let failed_1 = HandleState::Failed {
            aliases: ValueSet::singleton(v1),
        };
        assert_eq!(
            rel_1.join(&failed_1),
            HandleState::Done {
                aliases: ValueSet::singleton(v1),
            }
        );
        assert_eq!(live_1.join(&rel_1), HandleState::Invalid);
        assert_eq!(live_1.join(&failed_1), HandleState::Invalid);
        assert_eq!(live_1.join(&HandleState::Unacquired), HandleState::Invalid);
    }

    #[test]
    fn target_mechanisms_sorted_lookup_preserves_first_entry_on_duplicates() {
        let mut acquisitions = Vec::new();
        let mut preservings = Vec::new();
        for raw in (1u64..=12).rev() {
            let boundary = BoundaryMachineId::new(raw).unwrap();
            acquisitions.push((
                boundary,
                AcquireBoundaryInfo {
                    kind: HandleKind::Posix,
                    flags_scalar_index: Some(raw as usize),
                    mechanism_bytes: vec![raw as u8],
                },
            ));
            preservings.push((boundary, vec![raw as u8]));
        }
        // Append duplicate for boundary 5; first-entry semantics must retain flags_scalar_index = Some(5).
        let dup = BoundaryMachineId::new(5).unwrap();
        acquisitions.push((
            dup,
            AcquireBoundaryInfo {
                kind: HandleKind::WindowsRaw,
                flags_scalar_index: Some(99),
                mechanism_bytes: vec![99],
            },
        ));
        preservings.push((dup, vec![99]));

        let table = TargetMechanisms::from_unsorted(acquisitions, preservings);
        let found_acq = table.acquisition(dup).unwrap();
        assert_eq!(found_acq.kind, HandleKind::Posix);
        assert_eq!(found_acq.flags_scalar_index, Some(5));
        assert_eq!(table.preserving(dup), Some(&[5u8][..]));
        assert!(
            table
                .acquisition(BoundaryMachineId::new(99).unwrap())
                .is_none()
        );
        assert!(
            table
                .preserving(BoundaryMachineId::new(99).unwrap())
                .is_none()
        );
    }

    #[test]
    fn alias_worklist_propagates_chains_fanout_and_cycles_without_unrelated_values() {
        let value_1 = ValueId::new(1).unwrap();
        let value_2 = ValueId::new(2).unwrap();
        let value_3 = ValueId::new(3).unwrap();
        let value_4 = ValueId::new(4).unwrap();
        let value_5 = ValueId::new(5).unwrap();
        let value_6 = ValueId::new(6).unwrap();
        let mut edges = vec![
            (value_3, value_4),
            (value_1, value_2),
            (value_4, value_1),
            (value_2, value_3),
            (value_5, value_6),
            (value_1, value_4),
        ];
        let aliases = collect_handle_aliases_worklist(value_1, &mut edges);
        assert!(aliases.contains(value_1));
        assert!(aliases.contains(value_2));
        assert!(aliases.contains(value_3));
        assert!(aliases.contains(value_4));
        assert!(!aliases.contains(value_5));
        assert!(!aliases.contains(value_6));
    }
}
