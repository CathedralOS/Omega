// Receiving-realization terminal-authority policy construction and
// classification.
//
// `TerminalAuthorityPolicy` maps a physical `TerminalMechanismIdentity` to the
// `TerminalAuthorityDisposition` classes it can exercise. Classification splits
// into two halves:
// - Compiler intrinsics are classified by the closed inventory in
//   `classification` plus three parameterized families in
//   `classify_parameterized_intrinsic` (placed caller-RAM scalar accesses and
//   width-indexed integer comparisons and float conversions).
// - External mechanisms (normalized foreign imports, function tables, Linux
//   syscalls, and checked physical operations such as `PortWrite`) are looked up
//   in `explicit_rows`, which is kept sorted by canonical mechanism identity
//   bytes and hashed into `identity` alongside the closed wire bytes.
//
// When a program adds reviewed host operations through
// `with_reviewed_operations`, the receiver's own `explicit_rows` always take
// precedence over reviewed defaults, and first-seen order wins among newly
// added rows.

// Scope boundary: this module classifies what a physical mechanism can do on
// the target. It does not decide whether a package or service method is
// permitted to exercise those classes — permission adjudication belongs to
// `terminal_authority_permission_policy` and `terminal_authority_review`.
// Compiler-intrinsic rows are reserved and cannot be overridden in
// `explicit_rows`, duplicate physical identities reject, and zero
// implementation or checked-argument contracts are never valid policy keys.

mod classification;
mod external_mechanisms;
pub(crate) mod file_handle_release;
mod host_cohorts;
#[path = "posix_imports/posix_imports.rs"]
pub(crate) mod posix_imports;
mod posix_operations;
pub(crate) use posix_operations::private_linux_syscall_classes;
mod windows_imports;

use std::sync::OnceLock;

use crate::digest_encoder::DomainDigestEncoder;
use classification::{
    CLOSED_POLICY_ROW_COUNT, classify_committed_intrinsic, classify_compiler_intrinsic,
    committed_policy_mechanisms,
};
use native_intrinsics::{CompilerAccessorScalarOperation, CompilerIntrinsicExecutionIdentity};
use semantic_vocabulary::{TerminalAuthorityClass, TerminalAuthorityDisposition};
use terminal_authority_receipts::{
    CheckedPhysicalOperationIdentity, NormalizedForeignArgumentContract,
    TerminalAuthorityPolicyIdentity, TerminalMechanismIdentity, terminal_mechanism_identity_bytes,
};

pub(crate) use external_mechanisms::{
    conservative_syscall_terminal_mechanism, normalized_foreign_terminal_mechanism,
};
pub(crate) use host_cohorts::darwin_clock_mechanism_row;
pub use host_cohorts::{filesystem_host_permission_rows, time_host_permission_rows};

// @Volatile: bump TERMINAL_AUTHORITY_POLICY_VERSION whenever the closed
// intrinsic inventory, parameterized family encodings, or wire layout change so
// cached review receipts cannot conflate two different policy meanings.
pub(crate) const TERMINAL_AUTHORITY_POLICY_VERSION: u32 = 17;
const POLICY_COMMITMENT_DOMAIN: &[u8] = b"omega.terminal-authority.policy.v3\0";
const PARAMETERIZED_POLICY_FAMILY_COUNT: u32 = 3;
const ACCESS_CALLER_RAM_POLICY_V2: &[u8] = b"omega.compiler-policy.placed-caller-ram.v2\0";
const INTEGER_COMPARISON_POLICY_V1: &[u8] = b"omega.compiler-policy.integer-width-comparison.v1\0";
const FLOAT_CONVERSION_POLICY_V1: &[u8] =
    b"omega.compiler-policy.integer-width-float-conversion.v1\0";

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalAuthorityPolicyRow {
    pub(crate) mechanism: TerminalMechanismIdentity, // Must be non-intrinsic with non-zero contracts; validated on policy build.
    pub(crate) disposition: TerminalAuthorityDisposition, // Canonical set of authority classes exercised by `mechanism`.
}

impl TerminalAuthorityPolicyRow {
    pub fn new(
        mechanism: TerminalMechanismIdentity,
        disposition: TerminalAuthorityDisposition,
    ) -> Self {
        Self {
            mechanism,
            disposition,
        }
    }

    pub const fn mechanism(&self) -> TerminalMechanismIdentity {
        self.mechanism
    }

    pub const fn disposition(&self) -> &TerminalAuthorityDisposition {
        &self.disposition
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalAuthorityPolicy {
    identity: TerminalAuthorityPolicyIdentity, // Version + domain-separated digest over closed rows, parameterized families, and `explicit_rows`.
    explicit_rows: Vec<TerminalAuthorityPolicyRow>, // Strictly sorted by `terminal_mechanism_identity_bytes(mechanism)` with no duplicates.
}

impl TerminalAuthorityPolicy {
    pub(crate) const fn new(
        identity: TerminalAuthorityPolicyIdentity,
        explicit_rows: Vec<TerminalAuthorityPolicyRow>,
    ) -> Self {
        Self {
            identity,
            explicit_rows,
        }
    }

    pub const fn identity(&self) -> TerminalAuthorityPolicyIdentity {
        self.identity
    }

    /// The receiver's own rows take precedence. Both provider selections and
    /// direct Build bindings contribute the mechanisms reached by this program.
    pub(crate) fn with_reviewed_operations(
        &self,
        selected: Vec<TerminalAuthorityPolicyRow>,
        reached: impl IntoIterator<Item = TerminalMechanismIdentity>,
    ) -> Result<Option<Self>, TerminalAuthorityPolicyBuildError> {
        let mut incoming: Vec<TerminalAuthorityPolicyRow> = selected;
        incoming.extend(reached.into_iter().filter_map(reviewed_host_operation));
        if incoming.is_empty() {
            return Ok(None);
        }
        // For small combined rosters (<= 8 rows) we scan linearly and avoid
        // materializing canonical mechanism byte keys for every base row;
        // past that threshold we merge the sorted base and added key streams.
        if self.explicit_rows.len() + incoming.len() <= 8 {
            let mut effective: Option<Vec<TerminalAuthorityPolicyRow>> = None;
            for row in incoming {
                let rows = effective.as_deref().unwrap_or(&self.explicit_rows);
                if !rows
                    .iter()
                    .any(|existing| existing.mechanism() == row.mechanism())
                {
                    effective
                        .get_or_insert_with(|| self.explicit_rows.clone())
                        .push(row);
                }
            }
            return effective
                .map(terminal_authority_policy_with_rows)
                .transpose();
        }
        let base_keys: Vec<Vec<u8>> = self
            .explicit_rows
            .iter()
            .map(|row| terminal_mechanism_identity_bytes(row.mechanism))
            .collect();
        let mut added: Vec<(Vec<u8>, usize, TerminalAuthorityPolicyRow)> = Vec::new();
        for (order, row) in incoming.into_iter().enumerate() {
            let key = terminal_mechanism_identity_bytes(row.mechanism);
            if base_keys
                .binary_search_by(|existing| existing.as_slice().cmp(key.as_slice()))
                .is_ok()
            {
                continue;
            }
            added.push((key, order, row));
        }
        if added.is_empty() {
            return Ok(None);
        }
        if added.len() > 1 {
            added.sort_unstable_by(|left, right| left.0.cmp(&right.0).then(left.1.cmp(&right.1)));
            added.dedup_by(|right, left| left.0 == right.0);
        }
        for (_, _, row) in &added {
            validate_explicit_row(row)?;
        }
        let mut keyed: Vec<(Vec<u8>, TerminalAuthorityPolicyRow)> =
            Vec::with_capacity(self.explicit_rows.len() + added.len());
        let mut base_iter = base_keys
            .into_iter()
            .zip(self.explicit_rows.iter().cloned())
            .peekable();
        let mut added_iter = added.into_iter().map(|(key, _, row)| (key, row)).peekable();
        loop {
            match (base_iter.peek(), added_iter.peek()) {
                (Some((base_key, _)), Some((added_key, _))) => {
                    if base_key <= added_key {
                        keyed.push(base_iter.next().expect("peeked base row"));
                    } else {
                        keyed.push(added_iter.next().expect("peeked added row"));
                    }
                }
                (Some(_), None) => {
                    keyed.extend(base_iter);
                    break;
                }
                (None, Some(_)) => {
                    keyed.extend(added_iter);
                    break;
                }
                (None, None) => break,
            }
        }
        let identity = TerminalAuthorityPolicyIdentity::from_parts(
            TERMINAL_AUTHORITY_POLICY_VERSION,
            complete_policy_commitment_with_keys(&keyed),
        );
        let explicit_rows = keyed.into_iter().map(|(_, row)| row).collect();
        Ok(Some(TerminalAuthorityPolicy::new(identity, explicit_rows)))
    }

    pub fn classify(
        &self,
        mechanism: impl Into<TerminalMechanismIdentity>,
    ) -> Result<TerminalAuthorityDisposition, UnclassifiedTerminalMechanism> {
        let mechanism = mechanism.into();
        match mechanism {
            TerminalMechanismIdentity::CompilerIntrinsic(intrinsic) => {
                if let Some(disposition) = classify_parameterized_intrinsic(intrinsic) {
                    Ok(disposition)
                } else {
                    classify_committed_intrinsic(intrinsic)
                }
            }
            TerminalMechanismIdentity::NormalizedForeign(_)
            | TerminalMechanismIdentity::Table { .. }
            | TerminalMechanismIdentity::Syscall(_)
            | TerminalMechanismIdentity::CheckedPhysical(_) => self
                .explicit_rows
                .iter()
                .find(|row| row.mechanism == mechanism)
                .map(|row| row.disposition.clone())
                .ok_or(UnclassifiedTerminalMechanism { mechanism }),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct UnclassifiedTerminalMechanism {
    pub(crate) mechanism: TerminalMechanismIdentity,
}

impl UnclassifiedTerminalMechanism {
    pub const fn mechanism(self) -> TerminalMechanismIdentity {
        self.mechanism
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TerminalAuthorityPolicyBuildError {
    CompilerIntrinsicRowIsReserved(CompilerIntrinsicExecutionIdentity),
    EmptyImplementationContract(TerminalMechanismIdentity),
    UnsupportedSyscallTarget(TerminalMechanismIdentity),
    EmptyCheckedSyscallArgumentContract(TerminalMechanismIdentity),
    EmptyCheckedForeignArgumentContract(TerminalMechanismIdentity),
    CheckedPortWriteRequiresPortIo(TerminalMechanismIdentity),
    DuplicateMechanism(TerminalMechanismIdentity),
}

fn validate_explicit_row(
    row: &TerminalAuthorityPolicyRow,
) -> Result<(), TerminalAuthorityPolicyBuildError> {
    match row.mechanism {
        TerminalMechanismIdentity::CompilerIntrinsic(intrinsic) => {
            Err(TerminalAuthorityPolicyBuildError::CompilerIntrinsicRowIsReserved(intrinsic))
        }
        TerminalMechanismIdentity::NormalizedForeign(foreign)
            if foreign.implementation_contract().is_zero() =>
        {
            Err(TerminalAuthorityPolicyBuildError::EmptyImplementationContract(row.mechanism))
        }
        TerminalMechanismIdentity::NormalizedForeign(foreign)
            if matches!(
                foreign.argument_contract(),
                NormalizedForeignArgumentContract::Checked(contract) if contract.is_zero()
            ) =>
        {
            Err(
                TerminalAuthorityPolicyBuildError::EmptyCheckedForeignArgumentContract(
                    row.mechanism,
                ),
            )
        }
        TerminalMechanismIdentity::NormalizedForeign(_) => Ok(()),
        TerminalMechanismIdentity::Table {
            calling, authority, ..
        } => {
            if calling.is_zero() || authority.commitment() == &[0; 32] {
                Err(TerminalAuthorityPolicyBuildError::EmptyImplementationContract(row.mechanism))
            } else {
                Ok(())
            }
        }
        TerminalMechanismIdentity::Syscall(syscall)
            if syscall.target().platform_family() != target::TargetPlatformFamily::Linux =>
        {
            Err(TerminalAuthorityPolicyBuildError::UnsupportedSyscallTarget(
                row.mechanism,
            ))
        }
        TerminalMechanismIdentity::Syscall(syscall)
            if syscall.checked_argument_contract().is_zero() =>
        {
            Err(
                TerminalAuthorityPolicyBuildError::EmptyCheckedSyscallArgumentContract(
                    row.mechanism,
                ),
            )
        }
        TerminalMechanismIdentity::Syscall(_) => Ok(()),
        TerminalMechanismIdentity::CheckedPhysical(physical) => match physical.operation() {
            CheckedPhysicalOperationIdentity::PortWrite { .. }
                if !row
                    .disposition
                    .classes()
                    .contains(&TerminalAuthorityClass::PortIo) =>
            {
                Err(
                    TerminalAuthorityPolicyBuildError::CheckedPortWriteRequiresPortIo(
                        row.mechanism,
                    ),
                )
            }
            CheckedPhysicalOperationIdentity::PortWrite { .. } => Ok(()),
        },
    }
}

pub fn terminal_authority_policy_with_rows(
    explicit_rows: Vec<TerminalAuthorityPolicyRow>,
) -> Result<TerminalAuthorityPolicy, TerminalAuthorityPolicyBuildError> {
    for row in &explicit_rows {
        validate_explicit_row(row)?;
    }
    if explicit_rows.is_empty() {
        return Ok(current_terminal_authority_policy());
    }
    if explicit_rows.len() == 1 {
        let bytes = terminal_mechanism_identity_bytes(explicit_rows[0].mechanism);
        let identity = TerminalAuthorityPolicyIdentity::from_parts(
            TERMINAL_AUTHORITY_POLICY_VERSION,
            complete_policy_commitment_single(&bytes, &explicit_rows[0]),
        );
        return Ok(TerminalAuthorityPolicy::new(identity, explicit_rows));
    }
    let mut keyed: Vec<(Vec<u8>, TerminalAuthorityPolicyRow)> = explicit_rows
        .into_iter()
        .map(|row| (terminal_mechanism_identity_bytes(row.mechanism), row))
        .collect();
    if !keyed.is_sorted_by(|left, right| left.0 <= right.0) {
        keyed.sort_unstable_by(|left, right| left.0.cmp(&right.0));
    }
    if let Some(duplicate) = keyed
        .windows(2)
        .find(|rows| rows[0].1.mechanism == rows[1].1.mechanism)
        .map(|rows| rows[0].1.mechanism)
    {
        return Err(TerminalAuthorityPolicyBuildError::DuplicateMechanism(
            duplicate,
        ));
    }
    let identity = TerminalAuthorityPolicyIdentity::from_parts(
        TERMINAL_AUTHORITY_POLICY_VERSION,
        complete_policy_commitment_with_keys(&keyed),
    );
    let explicit_rows = keyed.into_iter().map(|(_, row)| row).collect();
    Ok(TerminalAuthorityPolicy::new(identity, explicit_rows))
}

pub(crate) fn reviewed_host_operation(
    mechanism: TerminalMechanismIdentity,
) -> Option<TerminalAuthorityPolicyRow> {
    match mechanism {
        TerminalMechanismIdentity::NormalizedForeign(import) => {
            if import.target().imports_through_pe() {
                windows_imports::mechanism_row(import)
            } else if posix_imports::Contract::for_import(import).is_some() {
                // These imports require a checked contract at every selected occurrence.
                None
            } else {
                posix_operations::mechanism_row(mechanism)
            }
        }
        TerminalMechanismIdentity::Syscall(_)
        | TerminalMechanismIdentity::CompilerIntrinsic(_)
        | TerminalMechanismIdentity::CheckedPhysical(_)
        | TerminalMechanismIdentity::Table { .. } => posix_operations::mechanism_row(mechanism),
    }
}

pub fn current_terminal_authority_policy() -> TerminalAuthorityPolicy {
    static IDENTITY: OnceLock<TerminalAuthorityPolicyIdentity> = OnceLock::new();
    TerminalAuthorityPolicy::new(
        *IDENTITY.get_or_init(|| {
            TerminalAuthorityPolicyIdentity::from_parts(
                TERMINAL_AUTHORITY_POLICY_VERSION,
                complete_policy_commitment_with_keys(&[]),
            )
        }),
        Vec::new(),
    )
}

fn classify_parameterized_intrinsic(
    mechanism: CompilerIntrinsicExecutionIdentity,
) -> Option<TerminalAuthorityDisposition> {
    use numerics::intrinsics::NumericIntrinsic;
    match mechanism {
        CompilerIntrinsicExecutionIdentity::PrimitiveIntegerComparison {
            operation,
            integer_type,
        } => (NumericIntrinsic::IntegerComparison {
            operation,
            integer_type,
        })
        .signature()
        .map(|_| TerminalAuthorityDisposition::from_classes([])),
        CompilerIntrinsicExecutionIdentity::NamedFloatConversion {
            source,
            target,
            domain,
        } => (NumericIntrinsic::Conversion {
            source,
            target,
            domain,
        })
        .signature()
        .map(|_| TerminalAuthorityDisposition::from_classes([])),
        CompilerIntrinsicExecutionIdentity::AccessorScalarAccess {
            contract,
            placement_commitment,
            operation:
                CompilerAccessorScalarOperation::Read
                | CompilerAccessorScalarOperation::Take
                | CompilerAccessorScalarOperation::Write
                | CompilerAccessorScalarOperation::Swap,
            ..
        } => (contract != [0; 32] && placement_commitment != [0; 32])
            .then(|| TerminalAuthorityDisposition::from_classes([])),
        CompilerIntrinsicExecutionIdentity::FixedActivation(_)
        | CompilerIntrinsicExecutionIdentity::StaticInterrupt(_)
        | CompilerIntrinsicExecutionIdentity::HostedExitProcessI32
        | CompilerIntrinsicExecutionIdentity::TaskRegisterActivate
        | CompilerIntrinsicExecutionIdentity::TaskRegisterRead
        | CompilerIntrinsicExecutionIdentity::SegmentReload(_)
        | CompilerIntrinsicExecutionIdentity::SegmentRead(_)
        | CompilerIntrinsicExecutionIdentity::HostedWriteByteI32
        | CompilerIntrinsicExecutionIdentity::ProgramImageRetainedSuffixStart
        | CompilerIntrinsicExecutionIdentity::WasmMemoryGrow
        | CompilerIntrinsicExecutionIdentity::WasmAtomicWait32
        | CompilerIntrinsicExecutionIdentity::WasmAtomicWait64
        | CompilerIntrinsicExecutionIdentity::WasmAtomicNotify
        | CompilerIntrinsicExecutionIdentity::AlphaConsoleReadByte
        | CompilerIntrinsicExecutionIdentity::AlphaConsoleWriteByte
        | CompilerIntrinsicExecutionIdentity::ProgramStorageEntry
        | CompilerIntrinsicExecutionIdentity::AccessLifecycle(_)
        | CompilerIntrinsicExecutionIdentity::EmptyRunRelease
        | CompilerIntrinsicExecutionIdentity::RunPartition(_)
        | CompilerIntrinsicExecutionIdentity::RunSlice(_)
        | CompilerIntrinsicExecutionIdentity::ByteRun(_)
        | CompilerIntrinsicExecutionIdentity::ZeroedRun
        | CompilerIntrinsicExecutionIdentity::CoreResident(_)
        | CompilerIntrinsicExecutionIdentity::CoreResidentPinnedFieldMut
        | CompilerIntrinsicExecutionIdentity::CoreEach(_)
        | CompilerIntrinsicExecutionIdentity::BuiltinFunction(_)
        | CompilerIntrinsicExecutionIdentity::PrimitiveFloatBinary { .. }
        | CompilerIntrinsicExecutionIdentity::NamedFloatNegation(_) => None,
    }
}

fn append_parameterized_commitment(out: &mut Vec<u8>) {
    out.extend_from_slice(&(ACCESS_CALLER_RAM_POLICY_V2.len() as u32).to_be_bytes());
    out.extend_from_slice(ACCESS_CALLER_RAM_POLICY_V2);
    out.extend_from_slice(&[32, 32, 4, 4, 0, 1, 2, 3]);
    out.extend_from_slice(&0_u32.to_be_bytes());
    // Numeric families classify exact checked signatures; arbitrary widths do not
    // imply that a target can execute them or supply any object authority.
    for family in [INTEGER_COMPARISON_POLICY_V1, FLOAT_CONVERSION_POLICY_V1] {
        out.extend_from_slice(&(family.len() as u32).to_be_bytes());
        out.extend_from_slice(family);
        out.extend_from_slice(
            &(numerics::intrinsics::NumericType::ENCODED_SIZE as u32).to_be_bytes(),
        );
        out.extend_from_slice(&0_u32.to_be_bytes());
    }
}

fn closed_policy_wire_bytes() -> &'static [u8] {
    static WIRE_BYTES: OnceLock<Vec<u8>> = OnceLock::new();
    WIRE_BYTES.get_or_init(|| {
        let mut out = Vec::new();
        for &mechanism in committed_policy_mechanisms() {
            let bytes = terminal_mechanism_identity_bytes(mechanism.into());
            out.extend_from_slice(
                &u32::try_from(bytes.len())
                    .expect("terminal-mechanism identity length fits u32")
                    .to_be_bytes(),
            );
            out.extend_from_slice(&bytes);
            let disposition = classify_compiler_intrinsic(mechanism);
            out.extend_from_slice(
                &u32::try_from(disposition.classes().len())
                    .expect("terminal-authority class count fits u32")
                    .to_be_bytes(),
            );
            for class in disposition.classes() {
                out.push(class.canonical_tag());
            }
        }
        append_parameterized_commitment(&mut out);
        out
    })
}

fn complete_policy_commitment_single(bytes: &[u8], row: &TerminalAuthorityPolicyRow) -> [u8; 32] {
    let mut hasher = DomainDigestEncoder::new(POLICY_COMMITMENT_DOMAIN);
    hasher.raw(&TERMINAL_AUTHORITY_POLICY_VERSION.to_be_bytes());
    hasher.raw(&(CLOSED_POLICY_ROW_COUNT + PARAMETERIZED_POLICY_FAMILY_COUNT + 1).to_be_bytes());
    hasher.raw(closed_policy_wire_bytes());
    encode_mechanism_bytes(&mut hasher, bytes);
    encode_disposition(&mut hasher, &row.disposition);
    hasher.finish()
}

fn complete_policy_commitment_with_keys(
    explicit_rows: &[(Vec<u8>, TerminalAuthorityPolicyRow)],
) -> [u8; 32] {
    let mut hasher = DomainDigestEncoder::new(POLICY_COMMITMENT_DOMAIN);
    hasher.raw(&TERMINAL_AUTHORITY_POLICY_VERSION.to_be_bytes());
    hasher.raw(
        &(CLOSED_POLICY_ROW_COUNT
            + PARAMETERIZED_POLICY_FAMILY_COUNT
            + u32::try_from(explicit_rows.len()).expect("policy row count fits u32"))
        .to_be_bytes(),
    );
    hasher.raw(closed_policy_wire_bytes());
    for (bytes, row) in explicit_rows {
        encode_mechanism_bytes(&mut hasher, bytes);
        encode_disposition(&mut hasher, &row.disposition);
    }
    hasher.finish()
}

fn encode_disposition(
    hasher: &mut DomainDigestEncoder,
    disposition: &TerminalAuthorityDisposition,
) {
    hasher.raw(
        &u32::try_from(disposition.classes().len())
            .expect("terminal-authority class count fits u32")
            .to_be_bytes(),
    );
    for class in disposition.classes() {
        hasher.byte(class.canonical_tag());
    }
}

fn encode_mechanism_bytes(hasher: &mut DomainDigestEncoder, bytes: &[u8]) {
    hasher.raw(
        &u32::try_from(bytes.len())
            .expect("terminal-mechanism identity length fits u32")
            .to_be_bytes(),
    );
    hasher.raw(bytes);
}

#[test]
fn worker_operations_have_no_host_authority_of_their_own() {
    use language_core::sealed_intrinsics::ActivationOperation::{
        LeaseGet, LeaseGetMutable, OpenLease, Park, ParkMutable, ParkShared, Prepare, Resume,
        ResumeLease, StepFixed, StepFixedProgress, StepSplit, StepSplitProgress,
    };

    let policy = current_terminal_authority_policy();
    for operation in [
        Prepare,
        StepFixed,
        StepFixedProgress,
        StepSplit,
        StepSplitProgress,
        Park,
        Resume,
        ParkShared,
        ParkMutable,
        OpenLease,
        LeaseGet,
        LeaseGetMutable,
        ResumeLease,
    ] {
        let mechanism = CompilerIntrinsicExecutionIdentity::FixedActivation(operation);
        assert!(policy.classify(mechanism).unwrap().classes().is_empty());
    }
    assert_eq!(
        policy
            .classify(CompilerIntrinsicExecutionIdentity::HostedExitProcessI32)
            .unwrap()
            .classes(),
        &[TerminalAuthorityClass::ProcessTermination],
    );
    for &mechanism in committed_policy_mechanisms() {
        assert!(classification::is_committed_policy_mechanism(mechanism));
    }
    assert!(!classification::is_committed_policy_mechanism(
        CompilerIntrinsicExecutionIdentity::BuiltinFunction(
            language_core::BuiltinFunction::CodeLayout
        )
    ));
}

#[test]
fn with_reviewed_operations_preserves_receiver_and_first_seen_precedence_past_threshold() {
    use terminal_authority_receipts::{
        CheckedSyscallArgumentContractIdentity, SyscallTerminalMechanismIdentity,
    };

    let syscall_row = |number: u32, classes: &[TerminalAuthorityClass]| {
        TerminalAuthorityPolicyRow::new(
            TerminalMechanismIdentity::Syscall(SyscallTerminalMechanismIdentity::new(
                target::TargetProfile::LinuxX64,
                number,
                CheckedSyscallArgumentContractIdentity::from_digest([7; 32]),
            )),
            TerminalAuthorityDisposition::from_classes(classes.iter().copied()),
        )
    };

    // Single-row fast path matches policy classification.
    let single = terminal_authority_policy_with_rows(vec![syscall_row(
        1,
        &[TerminalAuthorityClass::ProcessOutput],
    )])
    .expect("single explicit row succeeds");
    assert_eq!(
        single
            .classify(syscall_row(1, &[]).mechanism())
            .unwrap()
            .classes(),
        &[TerminalAuthorityClass::ProcessOutput],
    );

    // 10 base rows + 10 reviewed rows (2 shadowed base, 1 duplicate new, 7 distinct new -> 17 total).
    let base_rows: Vec<_> = (1..=10)
        .map(|num| syscall_row(num, &[TerminalAuthorityClass::ProcessOutput]))
        .collect();
    let base = terminal_authority_policy_with_rows(base_rows.clone()).expect("base policy");

    let mut reviewed = vec![
        // Shadow existing base row 1 and 10 with ProcessInput (base ProcessOutput must win).
        syscall_row(1, &[TerminalAuthorityClass::ProcessInput]),
        syscall_row(10, &[TerminalAuthorityClass::ProcessInput]),
        // Duplicate new row 20: first-seen ProcessInput must win over later ProcessTermination.
        syscall_row(20, &[TerminalAuthorityClass::ProcessInput]),
        syscall_row(20, &[TerminalAuthorityClass::ProcessTermination]),
    ];
    for num in (11..=16).rev() {
        reviewed.push(syscall_row(
            num,
            &[TerminalAuthorityClass::FilesystemMetadataQuery],
        ));
    }

    let merged = base
        .with_reviewed_operations(reviewed, std::iter::empty())
        .expect("merged policy")
        .expect("new rows added");
    assert_eq!(
        merged
            .classify(syscall_row(1, &[]).mechanism())
            .unwrap()
            .classes(),
        &[TerminalAuthorityClass::ProcessOutput],
    );
    assert_eq!(
        merged
            .classify(syscall_row(20, &[]).mechanism())
            .unwrap()
            .classes(),
        &[TerminalAuthorityClass::ProcessInput],
    );
    assert_eq!(
        merged
            .classify(syscall_row(11, &[]).mechanism())
            .unwrap()
            .classes(),
        &[TerminalAuthorityClass::FilesystemMetadataQuery],
    );

    // Identity matches direct construction of the expected merged roster bit-for-bit.
    let mut expected_rows = base_rows;
    expected_rows.push(syscall_row(20, &[TerminalAuthorityClass::ProcessInput]));
    for num in 11..=16 {
        expected_rows.push(syscall_row(
            num,
            &[TerminalAuthorityClass::FilesystemMetadataQuery],
        ));
    }
    let expected =
        terminal_authority_policy_with_rows(expected_rows).expect("expected merged policy");
    assert_eq!(merged.identity(), expected.identity());

    // All-shadowed reviewed rows return Ok(None).
    let shadowed_only: Vec<_> = (1..=10)
        .map(|num| syscall_row(num, &[TerminalAuthorityClass::ProcessInput]))
        .collect();
    assert!(
        base.with_reviewed_operations(shadowed_only, std::iter::empty())
            .expect("shadowed merge succeeds")
            .is_none()
    );
}

#[cfg(test)]
mod integer_width_tests;

#[cfg(test)]
mod interrupt_control_tests;
