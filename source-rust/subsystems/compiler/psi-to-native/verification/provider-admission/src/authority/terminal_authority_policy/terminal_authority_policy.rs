/*
Receiving-realization terminal-authority policy construction and classification.

`TerminalAuthorityPolicy` classifies role-tagged terminal mechanisms across the
closed compiler intrinsic inventory, committed width-indexed numeric families, and the caller-RAM
scalar access family (`Read`/`Write` with nonzero contract and placement
commitments), and explicit normalized-foreign, table, syscall, or
checked-physical rows.

Compiler-intrinsic rows are reserved and cannot be overridden in `explicit_rows`,
duplicate physical identities reject, and empty implementation or checked
argument contracts are never valid policy keys.
*/

// A checked service names the operations its package may request. Native
// mechanism rows describe what the target will do for a particular binding.

mod classification;
mod external_mechanisms;
pub(crate) mod file_handle_release;
mod host_cohorts;
#[path = "posix_imports/posix_imports.rs"]
pub(crate) mod posix_imports;
mod posix_operations;
pub(crate) use posix_operations::private_linux_syscall_authority;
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

pub(crate) const TERMINAL_AUTHORITY_POLICY_VERSION: u32 = 16;
const POLICY_COMMITMENT_DOMAIN: &[u8] = b"omega.terminal-authority.policy.v3\0";
const PARAMETERIZED_POLICY_FAMILY_COUNT: u32 = 3;
const ACCESS_CALLER_RAM_POLICY_V2: &[u8] = b"omega.compiler-policy.placed-caller-ram.v2\0";
const INTEGER_COMPARISON_POLICY_V1: &[u8] = b"omega.compiler-policy.integer-width-comparison.v1\0";
const FLOAT_CONVERSION_POLICY_V1: &[u8] =
    b"omega.compiler-policy.integer-width-float-conversion.v1\0";

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalAuthorityPolicyRow {
    pub(crate) mechanism: TerminalMechanismIdentity,
    pub(crate) disposition: TerminalAuthorityDisposition,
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
    identity: TerminalAuthorityPolicyIdentity,
    explicit_rows: Vec<TerminalAuthorityPolicyRow>,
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
        let reviewed = selected
            .into_iter()
            .chain(reached.into_iter().filter_map(reviewed_host_operation));
        let mut effective: Option<Vec<TerminalAuthorityPolicyRow>> = None;
        for row in reviewed {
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
        effective
            .map(terminal_authority_policy_with_rows)
            .transpose()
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

pub fn terminal_authority_policy_with_rows(
    explicit_rows: Vec<TerminalAuthorityPolicyRow>,
) -> Result<TerminalAuthorityPolicy, TerminalAuthorityPolicyBuildError> {
    for row in &explicit_rows {
        match row.mechanism {
            TerminalMechanismIdentity::CompilerIntrinsic(intrinsic) => {
                return Err(
                    TerminalAuthorityPolicyBuildError::CompilerIntrinsicRowIsReserved(intrinsic),
                );
            }
            TerminalMechanismIdentity::NormalizedForeign(foreign)
                if foreign.implementation_contract().is_zero() =>
            {
                return Err(
                    TerminalAuthorityPolicyBuildError::EmptyImplementationContract(row.mechanism),
                );
            }
            TerminalMechanismIdentity::NormalizedForeign(foreign)
                if matches!(
                    foreign.argument_contract(),
                    NormalizedForeignArgumentContract::Checked(contract) if contract.is_zero()
                ) =>
            {
                return Err(
                    TerminalAuthorityPolicyBuildError::EmptyCheckedForeignArgumentContract(
                        row.mechanism,
                    ),
                );
            }
            TerminalMechanismIdentity::NormalizedForeign(_) => {}
            TerminalMechanismIdentity::Table {
                calling, authority, ..
            } => {
                if calling.is_zero() || authority.commitment() == &[0; 32] {
                    return Err(
                        TerminalAuthorityPolicyBuildError::EmptyImplementationContract(
                            row.mechanism,
                        ),
                    );
                }
            }
            TerminalMechanismIdentity::Syscall(syscall)
                if !matches!(
                    syscall.target(),
                    target::TargetProfile::LinuxX64 | target::TargetProfile::LinuxArm64
                ) =>
            {
                return Err(TerminalAuthorityPolicyBuildError::UnsupportedSyscallTarget(
                    row.mechanism,
                ));
            }
            TerminalMechanismIdentity::Syscall(syscall)
                if syscall.checked_argument_contract().is_zero() =>
            {
                return Err(
                    TerminalAuthorityPolicyBuildError::EmptyCheckedSyscallArgumentContract(
                        row.mechanism,
                    ),
                );
            }
            TerminalMechanismIdentity::Syscall(_) => {}
            TerminalMechanismIdentity::CheckedPhysical(physical) => match physical.operation() {
                CheckedPhysicalOperationIdentity::PortWrite { .. }
                    if !row
                        .disposition
                        .classes()
                        .contains(&TerminalAuthorityClass::PortIo) =>
                {
                    return Err(
                        TerminalAuthorityPolicyBuildError::CheckedPortWriteRequiresPortIo(
                            row.mechanism,
                        ),
                    );
                }
                CheckedPhysicalOperationIdentity::PortWrite { .. } => {}
            },
        }
    }
    if explicit_rows.is_empty() {
        return Ok(current_terminal_authority_policy());
    }
    let mut keyed: Vec<(Vec<u8>, TerminalAuthorityPolicyRow)> = explicit_rows
        .into_iter()
        .map(|row| (terminal_mechanism_identity_bytes(row.mechanism), row))
        .collect();
    if keyed.len() > 1 {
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
        TerminalMechanismIdentity::NormalizedForeign(import)
            if import.target().imports_through_pe() =>
        {
            windows_imports::mechanism_row(import)
        }
        // These imports require a checked contract at every selected occurrence.
        TerminalMechanismIdentity::NormalizedForeign(import)
            if posix_imports::Contract::for_import(import).is_some() =>
        {
            None
        }
        _ => posix_operations::mechanism_row(mechanism),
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
        } if (NumericIntrinsic::IntegerComparison {
            operation,
            integer_type,
        })
        .signature()
        .is_some() =>
        {
            Some(TerminalAuthorityDisposition::from_classes([]))
        }
        CompilerIntrinsicExecutionIdentity::NamedFloatConversion {
            source,
            target,
            domain,
        } if (NumericIntrinsic::Conversion {
            source,
            target,
            domain,
        })
        .signature()
        .is_some() =>
        {
            Some(TerminalAuthorityDisposition::from_classes([]))
        }
        CompilerIntrinsicExecutionIdentity::AccessorScalarAccess {
            contract,
            placement_commitment,
            operation:
                CompilerAccessorScalarOperation::Read
                | CompilerAccessorScalarOperation::Take
                | CompilerAccessorScalarOperation::Write
                | CompilerAccessorScalarOperation::Swap,
            ..
        } if contract != [0; 32] && placement_commitment != [0; 32] => {
            Some(TerminalAuthorityDisposition::from_classes([]))
        }
        _ => None,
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

#[cfg(test)]
mod integer_width_tests;

#[cfg(test)]
mod interrupt_control_tests;
