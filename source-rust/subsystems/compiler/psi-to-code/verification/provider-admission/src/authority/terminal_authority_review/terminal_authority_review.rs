// Installed selected-provider closure review for compiler-intrinsic,
// normalized-foreign, direct-syscall, and bounded checked-physical roles.
//
// `review_terminal_authority_closure` builds a `ReviewContext` over the target
// profile, admitted mechanisms, settlements, and installed adapters, then runs
// `Reviewer` across every direct checked operation and reachable boundary from
// `root_edges`. Each leaf is classified against `physical_policy` and, when
// `permission_policy` is `Some`, adjudicated against one exact supplied row
// whose policy identity is bound into the returned
// `TerminalAuthorityClosureReviewReceipt`. When `permission_policy` is `None`,
// we still retain exact mechanisms and any available classifications without
// making a receiver-admission claim.

// Scope boundary: `physical_authority_use` exhaustively matches
// `AbstractOperation` so adding a new abstract operation forces an explicit
// physical-authority decision instead of silently treating a new call or
// hardware role as pure. Synchronous call-graph construction itself belongs to
// `terminal_semantics` and Terminal installation, not this matcher.

mod context;
pub(crate) mod reachability;
mod reviewer;

use abstract_operations::AbstractOperation;
use build_providers::selections::SelectedProviderPlanFacts;
use terminal_authority_receipts::TerminalAuthorityClosureReviewReceipt;

use crate::AdmittedTerminalMechanism;
use crate::{TerminalAuthorityPermissionPolicy, TerminalAuthorityPolicy};
use context::ReviewContext;
use reviewer::Reviewer;

pub(crate) fn review_terminal_authority_closure<Workers: crate::AdmissionWorkers>(
    terminal_artifact_identity: [u8; 32],
    target_profile: target::TargetProfile,
    engine: crate::ExecutionEngine,
    input: &crate::AdmissionSource<'_>,
    graph: reachability::AuthorityGraph<'_>,
    root_edges: reachability::ReachableAuthorityEdges,
    selected: &SelectedProviderPlanFacts,
    physical_policy: &TerminalAuthorityPolicy,
    permission_policy: Option<&TerminalAuthorityPermissionPolicy>,
    mechanisms: &[AdmittedTerminalMechanism],
    settlements: &[crate::AdmittedBoundarySettlement<'_>],
    installed_candidates: &[terminal_psi::ProviderCandidateConformance],
    components: &[crate::NativeProviderSettlement<'_>],
    installed_interrupts: &crate::AdmittedInstalledInterruptCohort,
) -> Result<TerminalAuthorityClosureReviewReceipt, String> {
    let context = ReviewContext::new(
        target_profile,
        engine,
        input,
        graph,
        selected,
        physical_policy,
        permission_policy,
        mechanisms,
        settlements,
        installed_candidates,
        components,
        installed_interrupts,
    )?;
    let mut reviewer = Reviewer::new(context);
    reviewer.admit_program_roots::<Workers>(&root_edges.checked_operations)?;
    reviewer.expand_boundaries::<Workers>(&root_edges.boundaries)?;
    let (leaves, leaf_identities, physical_identity) = reviewer.into_leaves();
    TerminalAuthorityClosureReviewReceipt::from_reviewed_leaves(
        terminal_artifact_identity,
        target_profile.native_target(),
        selected.identity_digest(),
        physical_identity,
        permission_policy.map(|policy| policy.identity()),
        leaves,
        &leaf_identities,
    )
    .map_err(|error| format!("terminal-authority review receipt rejected: {error:?}"))
}

pub(crate) enum PhysicalAuthorityUse {
    None,
    CheckedPortWrite {
        service: semantic_vocabulary::ServiceId,
        port: u16,
        operation: semantic_vocabulary::OperationId,
    },
    CheckedRegister {
        service: Option<semantic_vocabulary::ServiceId>,
        register_operation: terminal_psi::RegisterOperation,
        port_value: Option<semantic_vocabulary::ValueId>,
        operation: semantic_vocabulary::OperationId,
    },
    CheckedPrivilegeExit {
        machine_control: semantic_vocabulary::ServiceId,
        interrupt_control: semantic_vocabulary::ServiceId,
        kind: terminal_psi::PrivilegeExitKind,
        edge: semantic_vocabulary::EdgeId,
    },
}

pub(crate) fn physical_authority_use(operation: &AbstractOperation) -> PhysicalAuthorityUse {
    match operation {
        AbstractOperation::EstablishNativeCodeLayout { .. }
        | AbstractOperation::MachineAddress { .. }
        | AbstractOperation::EstablishActivationClaim { .. }
        | AbstractOperation::SplitActivationClaim { .. }
        | AbstractOperation::MergeActivationClaim { .. }
        | AbstractOperation::ReleaseActivationClaim { .. } => PhysicalAuthorityUse::None,
        AbstractOperation::CallStructural { .. }
        | AbstractOperation::InvokeNoNormal { .. }
        | AbstractOperation::BoundaryCall { .. }
        | AbstractOperation::ExternalCompletion { .. } => PhysicalAuthorityUse::None,
        AbstractOperation::PortWrite {
            service,
            port,
            psi_operation,
            ..
        } => PhysicalAuthorityUse::CheckedPortWrite {
            service: *service,
            port: *port,
            operation: *psi_operation,
        },
        AbstractOperation::ActivateTaskRegister {
            service,
            psi_operation,
            ..
        } => PhysicalAuthorityUse::CheckedRegister {
            service: Some(*service),
            register_operation: terminal_psi::RegisterOperation::TaskRegisterActivate,
            port_value: None,
            operation: *psi_operation,
        },
        AbstractOperation::ReadTaskRegister {
            service,
            psi_operation,
            ..
        } => PhysicalAuthorityUse::CheckedRegister {
            service: Some(*service),
            register_operation: terminal_psi::RegisterOperation::TaskRegisterRead,
            port_value: None,
            operation: *psi_operation,
        },
        AbstractOperation::ReloadSegmentDescriptors {
            service,
            psi_operation,
            kind,
            ..
        } => PhysicalAuthorityUse::CheckedRegister {
            service: Some(*service),
            register_operation: terminal_psi::RegisterOperation::SegmentReload(*kind),
            port_value: None,
            operation: *psi_operation,
        },
        AbstractOperation::ReadSegmentSelector {
            service,
            psi_operation,
            register,
            ..
        } => PhysicalAuthorityUse::CheckedRegister {
            service: Some(*service),
            register_operation: terminal_psi::RegisterOperation::SegmentRead(*register),
            port_value: None,
            operation: *psi_operation,
        },
        AbstractOperation::GlobalDescriptorTable {
            service,
            operation,
            psi_operation,
            ..
        } => PhysicalAuthorityUse::CheckedRegister {
            service: Some(*service),
            register_operation: terminal_psi::RegisterOperation::GlobalDescriptorTable(*operation),
            port_value: None,
            operation: *psi_operation,
        },
        AbstractOperation::FxState {
            operation,
            psi_operation,
            ..
        } => PhysicalAuthorityUse::CheckedRegister {
            service: None,
            register_operation: terminal_psi::RegisterOperation::FxState(*operation),
            port_value: None,
            operation: *psi_operation,
        },
        AbstractOperation::PrivilegeExit {
            psi_edge,
            machine_control,
            interrupt_control,
            kind,
            ..
        } => PhysicalAuthorityUse::CheckedPrivilegeExit {
            machine_control: *machine_control,
            interrupt_control: *interrupt_control,
            kind: *kind,
            edge: *psi_edge,
        },
        AbstractOperation::RegisterAccess {
            service,
            event,
            psi_operation,
            ..
        } => PhysicalAuthorityUse::CheckedRegister {
            service: *service,
            register_operation: event.operation(),
            port_value: match event {
                terminal_psi::RegisterAccessEvent::PortWrite { port, .. }
                | terminal_psi::RegisterAccessEvent::PortWrite16 { port, .. }
                | terminal_psi::RegisterAccessEvent::PortWrite32 { port, .. } => Some(*port),
                terminal_psi::RegisterAccessEvent::CpuPause
                | terminal_psi::RegisterAccessEvent::CpuNop
                | terminal_psi::RegisterAccessEvent::Aarch64ReadDit
                | terminal_psi::RegisterAccessEvent::Aarch64EnableDit
                | terminal_psi::RegisterAccessEvent::Aarch64RestoreDit { .. }
                | terminal_psi::RegisterAccessEvent::Aarch64SpeculationBarrier
                | terminal_psi::RegisterAccessEvent::PrefetchRead { .. }
                | terminal_psi::RegisterAccessEvent::ProcessorHalt
                | terminal_psi::RegisterAccessEvent::SwapGsBase
                | terminal_psi::RegisterAccessEvent::SoftwareInterrupt { .. }
                | terminal_psi::RegisterAccessEvent::MemoryFence { .. }
                | terminal_psi::RegisterAccessEvent::InterruptControl { .. }
                | terminal_psi::RegisterAccessEvent::Read { .. }
                | terminal_psi::RegisterAccessEvent::Write { .. }
                | terminal_psi::RegisterAccessEvent::PortRead { .. }
                | terminal_psi::RegisterAccessEvent::PortRead16 { .. }
                | terminal_psi::RegisterAccessEvent::PortRead32 { .. }
                | terminal_psi::RegisterAccessEvent::ModelSpecificRead { .. }
                | terminal_psi::RegisterAccessEvent::ModelSpecificWrite { .. }
                | terminal_psi::RegisterAccessEvent::ModelSpecificEntryWrite { .. }
                | terminal_psi::RegisterAccessEvent::CpuFeatureProbe(_)
                | terminal_psi::RegisterAccessEvent::TimeStampCounterRead => None,
            },
            operation: *psi_operation,
        },
        AbstractOperation::AtomicEvent { .. }
        | AbstractOperation::SelectMachine { .. }
        | AbstractOperation::WriteOnlyPrimitiveStore { .. }
        | abstract_operations::byte_sequence_write_pair_pattern!(..)
        | abstract_operations::byte_sequence_store_pair_pattern!(..)
        | AbstractOperation::StructuralByteViewFieldStore { .. }
        | AbstractOperation::EstablishPrimitiveLocal { .. }
        | AbstractOperation::PrimitiveLocalStore { .. }
        | abstract_operations::primitive_storage_observation_pattern!(..)
        | AbstractOperation::StructuralScalarFieldStore { .. }
        | AbstractOperation::EstablishScalarArray { .. }
        | abstract_operations::structural_array_or_case_pattern!(..)
        | abstract_operations::establish_byte_literal_triple_pattern!(..)
        | abstract_operations::structural_establish_triple_pattern!(..)
        | AbstractOperation::BorrowAt { .. }
        | AbstractOperation::UpgradeMutability { .. }
        | AbstractOperation::EstablishReference { .. }
        | AbstractOperation::ElementViewFixedArray { .. }
        | AbstractOperation::EstablishAccessReference { .. }
        | AbstractOperation::ReleaseReference { .. }
        | abstract_operations::move_or_store_structural_field_pattern!()
        | AbstractOperation::StructuralLeafCopy { .. }
        | AbstractOperation::PackedIntegerUnary { .. }
        | AbstractOperation::PackedIntegerBinary { .. }
        | AbstractOperation::PackedIntegerTernary { .. }
        | AbstractOperation::PackedFloatUnary { .. }
        | AbstractOperation::PackedFloatBinary { .. }
        | AbstractOperation::PackedFloatTernary { .. }
        | AbstractOperation::MoveStructuralValue { .. }
        | AbstractOperation::DecomposeStructuralValue { .. }
        | AbstractOperation::TransformContent { .. }
        | AbstractOperation::IntegerConstant { .. }
        | AbstractOperation::WideIntegerConstant { .. }
        | AbstractOperation::IeeeFloatConstant { .. }
        | AbstractOperation::IeeeFloatCompare { .. }
        | AbstractOperation::NearestIeeeFloatFusedMultiplyAdd { .. }
        | AbstractOperation::BooleanConstant { .. }
        | abstract_operations::byte_read_predicate_equal_pattern!(..)
        | abstract_operations::element_view_or_byte_subslice_pattern!(..)
        | abstract_operations::byte_view_length_triple_pattern!(..)
        | abstract_operations::element_view_read_write_pair_pattern!(..)
        | abstract_operations::byte_len_or_field_read_pattern!(..)
        | AbstractOperation::StructuralScalarFieldRead { .. }
        | abstract_operations::boolean_not_or_equal_pair_pattern!(..)
        | abstract_operations::integer_equal_less_pair_pattern!(..)
        | abstract_operations::bitwise_not_or_less_pair_pattern!(..)
        | abstract_operations::integer_widen_or_exact_cast_pattern!(..)
        | abstract_operations::bitwise_and_or_view_pair_pattern!(..)
        | abstract_operations::bitwise_or_xor_pair_pattern!(..)
        | AbstractOperation::IntegerShift { .. }
        | AbstractOperation::IntegerBitOp { .. }
        | AbstractOperation::IntegerArithmetic { .. }
        | AbstractOperation::TrappingInteger { .. }
        | AbstractOperation::FloatResultPolicy { .. }
        | AbstractOperation::Jump { .. }
        | AbstractOperation::Conditional { .. }
        | AbstractOperation::StructuralCase { .. }
        | abstract_operations::return_or_return_unit_pattern!(..)
        | AbstractOperation::ReturnStructural { .. }
        | AbstractOperation::EliminateEmpty { .. }
        | AbstractOperation::ScalarSelect { .. }
        | AbstractOperation::ScalarClassify { .. }
        | AbstractOperation::ScalarDeclassify { .. }
        | AbstractOperation::Crash { .. } => PhysicalAuthorityUse::None,
    }
}
