// Target boundary realizations and normalized foreign, component, table, and system-call bindings.

use crate::{TargetStructuralArgument, TargetUnitScalarCallArgument};
use calling_conventions::BoundaryEntryPlan;
use semantic_vocabulary::{OperationId, ServiceId};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MetadataOnlyPortRealization {
    pub effect_operation: OperationId,
    pub service: ServiceId,
    pub port: u16,
    pub value: u8,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DirectPortReadU8Realization {
    pub service: ServiceId,
    pub port: u16,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct HostedExitProcessI32Realization;

impl HostedExitProcessI32Realization {
    pub fn supports_target(target: target::NativeTarget) -> bool {
        target::HostedIntrinsicBundle::from_native_target(target).is_some()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct HostedWriteByteI32Realization;

impl HostedWriteByteI32Realization {
    pub fn supports_target(target: target::NativeTarget) -> bool {
        target::HostedIntrinsicBundle::from_native_target(target).is_some()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NearestIeeeFloatArithmeticRealization {
    pub operation: crate::IeeeFloatArithmeticOperation,
    pub format: semantic_vocabulary::IeeeFloatFormat,
    pub x86_scalar_fma: Option<target::AdmittedX86ScalarFmaProvider>, // Build-admitted AVX+FMA3 deployment custody on x86_64.
}

impl NearestIeeeFloatArithmeticRealization {
    pub fn supports_target(&self, target: target::NativeTarget) -> bool {
        use crate::IeeeFloatArithmeticOperation::{
            DirectedBinary, DirectedFusedMultiplyAdd, DirectedSquareRoot, FusedMultiplyAdd,
        };
        match (target.architecture, self.x86_scalar_fma) {
            (
                target::Architecture::Alpha
                | target::Architecture::Aarch64
                | target::Architecture::Riscv64,
                None,
            ) => true,
            (target::Architecture::X86_64, None) => !matches!(
                self.operation,
                FusedMultiplyAdd | DirectedFusedMultiplyAdd { .. }
            ),
            (target::Architecture::Wasm32 | target::Architecture::Wasm64, None) => !matches!(
                self.operation,
                FusedMultiplyAdd
                    | DirectedFusedMultiplyAdd { .. }
                    | DirectedBinary { .. }
                    | DirectedSquareRoot { .. }
            ),
            (target::Architecture::X86_64, Some(provider)) => {
                self.operation == FusedMultiplyAdd && provider.profile().native_target() == target
            }
            (
                target::Architecture::Alpha
                | target::Architecture::Aarch64
                | target::Architecture::Riscv64
                | target::Architecture::Wasm32
                | target::Architecture::Wasm64,
                Some(_),
            ) => false,
        }
    }

    pub fn signature_matches(
        &self,
        parameters: &[semantic_vocabulary::ScalarType],
        result: semantic_vocabulary::ScalarType,
    ) -> bool {
        self.operation
            .signature_matches(self.format, parameters, result)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct LinuxWriteLineRealization;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct ClaimCompletionOnlyRealization;

/// Fixed OS imports implementing sealed compiler primitives (Build imports
/// carry separate receipts). Each Windows target imports `kernel32!ExitProcess`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CompilerImport {
    WindowsProcessExit,
    WindowsArm64ProcessExit,
}

impl CompilerImport {
    pub const fn tag(self) -> u8 {
        match self {
            Self::WindowsProcessExit => 0,
            Self::WindowsArm64ProcessExit => 1,
        }
    }

    pub const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            0 => Some(Self::WindowsProcessExit),
            1 => Some(Self::WindowsArm64ProcessExit),
            _ => None,
        }
    }

    /// Returns the hosted process-exit import for `profile`, if any.
    pub const fn process_exit(profile: target::TargetProfile) -> Option<Self> {
        match profile {
            target::TargetProfile::WindowsX64 => Some(Self::WindowsProcessExit),
            target::TargetProfile::WindowsArm64 => Some(Self::WindowsArm64ProcessExit),
            target::TargetProfile::LinuxArm64
            | target::TargetProfile::LinuxX64
            | target::TargetProfile::MacosArm64
            | target::TargetProfile::MacosX64
            | target::TargetProfile::UefiX64
            | target::TargetProfile::CrossPlatformCli
            | target::TargetProfile::LocalUnchecked
            | target::TargetProfile::AlphaBootstrap
            | target::TargetProfile::Wasm32Wasi
            | target::TargetProfile::Wasm32Freestanding
            | target::TargetProfile::Wasm32WasiP2
            | target::TargetProfile::Wasm64Wasi
            | target::TargetProfile::Wasm64Freestanding
            | target::TargetProfile::LinuxRiscv64
            | target::TargetProfile::IosArm64
            | target::TargetProfile::IosArm64Simulator => None,
        }
    }

    pub fn process_exit_for_target(target: target::NativeTarget) -> Option<Self> {
        [Self::WindowsProcessExit, Self::WindowsArm64ProcessExit]
            .into_iter()
            .find(|import| import.target().native_target() == target)
    }

    pub const fn target(self) -> target::TargetProfile {
        match self {
            Self::WindowsProcessExit => target::TargetProfile::WindowsX64,
            Self::WindowsArm64ProcessExit => target::TargetProfile::WindowsArm64,
        }
    }

    pub fn locator(self) -> &'static target::NormalizedForeignLocator {
        use std::sync::OnceLock;
        static EXIT: [OnceLock<target::NormalizedForeignLocator>; 2] =
            [OnceLock::new(), OnceLock::new()];
        EXIT[usize::from(self.tag())].get_or_init(|| {
            target::normalize_foreign_locator(
                target::ForeignLocatorCandidate::PeByName {
                    library: b"kernel32.dll".to_vec(),
                    export: b"ExitProcess".to_vec(),
                },
                self.target(),
            )
            .expect("kernel32 ExitProcess is a Windows import")
        })
    }

    pub fn entry_plan(self) -> &'static BoundaryEntryPlan {
        use calling_conventions::{CallSignature, CallingPolicy, ValueShape};
        use std::sync::OnceLock;
        static PLAN: [OnceLock<BoundaryEntryPlan>; 2] = [OnceLock::new(), OnceLock::new()];
        PLAN[usize::from(self.tag())].get_or_init(|| {
            calling_conventions::evaluate_ordinary_boundary_entry_plan(
                CallingPolicy::native_for_target(self.target().native_target()),
                &CallSignature {
                    parameters: vec![ValueShape::integer(4, 4)],
                    result: None,
                },
            )
            .expect("ExitProcess takes one Windows DWORD and never returns")
            .plan()
            .clone()
        })
    }

    pub fn binding(
        self,
        requirement_identity: impl Into<std::sync::Arc<str>>,
        selected_plan: [u8; 32],
    ) -> NormalizedForeignCallBinding {
        NormalizedForeignCallBinding {
            boundary_entry_plan: self.entry_plan().clone(),
            mechanism: NormalizedForeignCallMechanism::CompilerImport {
                import: self,
                requirement_identity: requirement_identity.into(),
                selected_plan,
            },
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NormalizedForeignCallBinding {
    pub boundary_entry_plan: BoundaryEntryPlan,
    pub mechanism: NormalizedForeignCallMechanism,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NormalizedForeignCallMechanism {
    FixedActivation(crate::FixedActivationCall),
    CompilerImport {
        import: CompilerImport,
        requirement_identity: std::sync::Arc<str>,
        selected_plan: [u8; 32],
    },
    /// Imported via an approved Build binding and its requirement contract.
    BuildImport {
        stack: NativeBindingStack,
        locator: target::NormalizedForeignLocator,
        receipt: [u8; 32],
        requirement_identity: std::sync::Arc<str>,
    },
    Import {
        locator: target::NormalizedForeignLocator,
        same_stack_contribution: provider_stack_contribution::AdmittedSameStackContribution,
    },
    Component {
        locator: target::NormalizedComponentLocator,
        provider: terminal_psi::TerminalPsiIdentity,
        candidate: semantic_vocabulary::MachineId,
        application_commitment: [u8; 32],
        same_stack_contribution: provider_stack_contribution::AdmittedSameStackContribution,
    },
    SystemCall(NormalizedSystemCallBinding),
    Table {
        target: target::TargetProfile,
        byte_offset: u32,
        /// Index of the table argument among all operands, including private callbacks.
        table_operand: u32,
        dispatch_only: bool,
        source: TableBindingSource,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TableBindingSource {
    Provider(provider_stack_contribution::AdmittedSameStackContribution),
    BuildBinding {
        stack: NativeBindingStack,
        receipt: [u8; 32],
        requirement_identity: std::sync::Arc<str>,
    },
}

/// Caller-stack policy for a native Build binding; bounded stack limits apply
/// only to the exact execution, contract, and calling policy they cover.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NativeBindingStack {
    Hosted,
    Bounded {
        execution: super::NativeBindingExecution,
        bytes: std::num::NonZeroU64,
    },
}

impl NativeBindingStack {
    pub fn for_requirement(
        target: target::TargetProfile,
        execution: super::NativeBindingExecution,
        bytes: u64,
    ) -> Result<Self, String> {
        if let Some(bytes) = std::num::NonZeroU64::new(bytes) {
            return Ok(Self::Bounded { execution, bytes });
        }
        if target.program_entry_slot().schema == target::ProgramEntrySchema::HostedApplication {
            return Ok(Self::Hosted);
        }
        Err("native Build binding needs admitted same-stack demand on a fixed or freestanding stack".into())
    }

    fn permits(self, profile: target::TargetProfile, receipt: &[u8; 32]) -> bool {
        match self {
            Self::Hosted => {
                profile.program_entry_slot().schema == target::ProgramEntrySchema::HostedApplication
            }
            Self::Bounded { execution, .. } => &execution.receipt() == receipt,
        }
    }

    pub fn commitment(self) -> [u8; 32] {
        let mut digest = wire::digest_encoder::DomainDigestEncoder::new(
            b"omega.native-binding-caller-stack.v1\0",
        );
        match self {
            Self::Hosted => digest.byte(0),
            Self::Bounded { execution, bytes } => {
                digest.byte(1);
                digest.raw(&execution.receipt());
                digest.raw(&execution.contract());
                digest.raw(&execution.calling());
                digest.u64(bytes.get());
            }
        }
        digest.finish()
    }
}

impl TableBindingSource {
    pub fn commitment(&self) -> [u8; 32] {
        let mut digest =
            wire::digest_encoder::DomainDigestEncoder::new(b"omega.table-call-source.v1\0");
        match self {
            Self::Provider(contribution) => {
                digest.byte(0);
                digest.raw(&contribution.commitment().as_bytes());
            }
            Self::BuildBinding {
                stack,
                receipt,
                requirement_identity,
            } => {
                digest.byte(1);
                digest.raw(&stack.commitment());
                digest.raw(receipt);
                digest.bytes(requirement_identity.as_bytes());
            }
        }
        digest.finish()
    }
}

impl NormalizedForeignCallMechanism {
    fn same_stack_contribution(
        &self,
    ) -> Option<&provider_stack_contribution::AdmittedSameStackContribution> {
        match self {
            Self::Import {
                same_stack_contribution,
                ..
            }
            | Self::Component {
                same_stack_contribution,
                ..
            }
            | Self::Table {
                source: TableBindingSource::Provider(same_stack_contribution),
                ..
            } => Some(same_stack_contribution),
            Self::Table {
                source: TableBindingSource::BuildBinding { .. },
                ..
            } => None,
            Self::FixedActivation(_)
            | Self::SystemCall(_)
            | Self::BuildImport { .. }
            | Self::CompilerImport { .. } => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NormalizedSystemCallBinding {
    pub target: target::TargetProfile,
    pub number: i64,
    pub requirement_identity: std::sync::Arc<str>,
    pub execution: NormalizedForeignExecution,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NormalizedForeignExecution {
    ProviderPlan { report: u64, commitment: [u8; 32] },
    NativeBinding([u8; 32]),
}

impl NormalizedForeignExecution {
    pub fn is_complete(self) -> bool {
        match self {
            Self::ProviderPlan { report, commitment } => report != 0 && commitment != [0; 32],
            Self::NativeBinding(receipt) => receipt != [0; 32],
        }
    }
    pub const fn provider_report(self) -> Option<u64> {
        match self {
            Self::ProviderPlan { report, .. } => Some(report),
            Self::NativeBinding(_) => None,
        }
    }
}

impl NormalizedForeignCallBinding {
    /// Returns the Build receipt for a native binding; callers verify the full
    /// receipt, calling plan, and contract separately.
    pub fn native_binding_receipt(&self) -> Option<[u8; 32]> {
        match &self.mechanism {
            NormalizedForeignCallMechanism::BuildImport { receipt, .. }
            | NormalizedForeignCallMechanism::Table {
                source: TableBindingSource::BuildBinding { receipt, .. },
                ..
            } => Some(*receipt),
            NormalizedForeignCallMechanism::SystemCall(binding) => match binding.execution {
                NormalizedForeignExecution::NativeBinding(receipt) => Some(receipt),
                _ => None,
            },
            NormalizedForeignCallMechanism::FixedActivation(_)
            | NormalizedForeignCallMechanism::CompilerImport { .. }
            | NormalizedForeignCallMechanism::Import { .. }
            | NormalizedForeignCallMechanism::Component { .. }
            | NormalizedForeignCallMechanism::Table { .. } => None,
        }
    }

    pub fn external_execution(
        &self,
        execution: super::BoundaryExecutionBinding,
    ) -> Option<super::ExternalExecutionBinding> {
        if let (
            super::BoundaryExecutionBinding::CompilerBuiltin(
                super::CompilerBuiltinExecution::HostedExitProcessI32,
            ),
            NormalizedForeignCallMechanism::CompilerImport { import, .. },
        ) = (execution, &self.mechanism)
        {
            return Some(super::ExternalExecutionBinding::CompilerImport(*import));
        }
        execution.external()
    }

    pub fn matches_execution(&self, execution: super::ExternalExecutionBinding) -> bool {
        match execution {
            super::ExternalExecutionBinding::FixedActivation(expected) =>
                matches!(&self.mechanism, NormalizedForeignCallMechanism::FixedActivation(call) if call.binding() == expected) && self.has_valid_entry_mechanism(),
            super::ExternalExecutionBinding::CompilerImport(expected) => matches!(self.mechanism,
                NormalizedForeignCallMechanism::CompilerImport { import, .. } if import == expected) && self.has_valid_entry_mechanism(),
            super::ExternalExecutionBinding::Provider(provider) => match self.mechanism.same_stack_contribution() {
                Some(contribution) => contribution.provider_plan_report_identity() == provider.provider_plan_report_identity().get(),
                None => self.system_call().is_some_and(|binding| matches!(binding.execution,
                    NormalizedForeignExecution::ProviderPlan { report, .. } if report == provider.provider_plan_report_identity().get())),
            },
            super::ExternalExecutionBinding::NativeBinding(native) => self.native_binding_receipt() == Some(native.receipt()),
        }
    }

    // Dispatch-only table pointers are not passed to the callee, so we synthesize a scratch
    // register (or Wasm stack slot) at `table_operand` rather than polluting `boundary_entry_plan`.
    pub fn operand_placements(&self) -> ForeignCallOperands<'_> {
        use calling_conventions::{MachineRegister, ValueLocation, ValuePlacement, ValueShape};
        let dispatch = match &self.mechanism {
            NormalizedForeignCallMechanism::Table {
                target,
                table_operand,
                dispatch_only: true,
                ..
            } => match target.native_target().architecture {
                target::Architecture::Riscv64 | target::Architecture::Alpha => None,
                target::Architecture::X86_64 => Some((
                    *table_operand as usize,
                    ValuePlacement {
                        shape: ValueShape::integer(8, 8),
                        locations: vec![ValueLocation::Register {
                            register: MachineRegister::X86R11,
                            byte_size: 8,
                            value_byte_offset: 0,
                        }],
                    },
                )),
                target::Architecture::Aarch64 => Some((
                    *table_operand as usize,
                    ValuePlacement {
                        shape: ValueShape::integer(8, 8),
                        locations: vec![ValueLocation::Register {
                            register: MachineRegister::Aarch64X(16),
                            byte_size: 8,
                            value_byte_offset: 0,
                        }],
                    },
                )),
                target::Architecture::Wasm32 | target::Architecture::Wasm64 => {
                    let pointer_bytes = target.native_target().pointer_size as u32;
                    Some((
                        *table_operand as usize,
                        ValuePlacement {
                            shape: ValueShape::integer(pointer_bytes, pointer_bytes as u16),
                            locations: vec![ValueLocation::stack(
                                0,
                                0,
                                pointer_bytes,
                                pointer_bytes as u16,
                            )],
                        },
                    ))
                }
            },
            NormalizedForeignCallMechanism::FixedActivation(_)
            | NormalizedForeignCallMechanism::CompilerImport { .. }
            | NormalizedForeignCallMechanism::BuildImport { .. }
            | NormalizedForeignCallMechanism::Import { .. }
            | NormalizedForeignCallMechanism::Component { .. }
            | NormalizedForeignCallMechanism::SystemCall(_)
            | NormalizedForeignCallMechanism::Table { .. } => None,
        };
        ForeignCallOperands {
            dispatch,
            parameters: &self.boundary_entry_plan.call.parameters,
        }
    }

    pub fn table_operand_index(&self) -> Option<usize> {
        match self.mechanism {
            NormalizedForeignCallMechanism::Table { table_operand, .. } => {
                Some(table_operand as usize)
            }
            NormalizedForeignCallMechanism::FixedActivation(_)
            | NormalizedForeignCallMechanism::CompilerImport { .. }
            | NormalizedForeignCallMechanism::BuildImport { .. }
            | NormalizedForeignCallMechanism::Import { .. }
            | NormalizedForeignCallMechanism::Component { .. }
            | NormalizedForeignCallMechanism::SystemCall(_) => None,
        }
    }

    fn dispatch_only_operand(&self) -> Option<usize> {
        match self.mechanism {
            NormalizedForeignCallMechanism::Table {
                table_operand,
                dispatch_only: true,
                ..
            } => Some(table_operand as usize),
            NormalizedForeignCallMechanism::FixedActivation(_)
            | NormalizedForeignCallMechanism::CompilerImport { .. }
            | NormalizedForeignCallMechanism::BuildImport { .. }
            | NormalizedForeignCallMechanism::Import { .. }
            | NormalizedForeignCallMechanism::Component { .. }
            | NormalizedForeignCallMechanism::SystemCall(_)
            | NormalizedForeignCallMechanism::Table { .. } => None,
        }
    }

    pub fn operand_for_native_ordinal(&self, ordinal: usize) -> usize {
        ordinal.saturating_add(usize::from(
            self.dispatch_only_operand()
                .is_some_and(|table| table <= ordinal),
        ))
    }

    pub fn passed_operands<T>(
        &self,
        operands: impl IntoIterator<Item = T>,
    ) -> impl Iterator<Item = T> {
        let dispatch = self.dispatch_only_operand();
        operands
            .into_iter()
            .enumerate()
            .filter_map(move |(index, operand)| (Some(index) != dispatch).then_some(operand))
    }

    pub fn native_target(&self) -> Option<target::NativeTarget> {
        match &self.mechanism {
            NormalizedForeignCallMechanism::FixedActivation(call) => {
                Some(call.target.native_target())
            }
            NormalizedForeignCallMechanism::Import { locator, .. }
            | NormalizedForeignCallMechanism::BuildImport { locator, .. } => {
                Some(locator.target().native_target())
            }
            NormalizedForeignCallMechanism::CompilerImport { import, .. } => {
                Some(import.locator().target().native_target())
            }
            NormalizedForeignCallMechanism::Component { locator, .. } => {
                Some(locator.target().native_target())
            }
            NormalizedForeignCallMechanism::Table { target, .. } => Some(target.native_target()),
            NormalizedForeignCallMechanism::SystemCall(binding) => match binding.target {
                target::TargetProfile::LinuxX64
                | target::TargetProfile::LinuxArm64
                | target::TargetProfile::LinuxRiscv64 => Some(binding.target.native_target()),
                target::TargetProfile::MacosArm64
                | target::TargetProfile::MacosX64
                | target::TargetProfile::IosArm64
                | target::TargetProfile::IosArm64Simulator
                | target::TargetProfile::WindowsX64
                | target::TargetProfile::WindowsArm64
                | target::TargetProfile::UefiX64
                | target::TargetProfile::CrossPlatformCli
                | target::TargetProfile::LocalUnchecked
                | target::TargetProfile::AlphaBootstrap
                | target::TargetProfile::Wasm32Wasi
                | target::TargetProfile::Wasm32Freestanding
                | target::TargetProfile::Wasm32WasiP2
                | target::TargetProfile::Wasm64Wasi
                | target::TargetProfile::Wasm64Freestanding => None,
            },
        }
    }

    pub fn requirement_identity<'identities>(
        &'identities self,
        identities: &'identities terminal_psi::TerminalIdentityTable,
    ) -> Option<&'identities str> {
        if let NormalizedForeignCallMechanism::BuildImport {
            requirement_identity,
            ..
        }
        | NormalizedForeignCallMechanism::CompilerImport {
            requirement_identity,
            ..
        }
        | NormalizedForeignCallMechanism::Table {
            source:
                TableBindingSource::BuildBinding {
                    requirement_identity,
                    ..
                },
            ..
        } = &self.mechanism
        {
            return Some(requirement_identity);
        }
        match self.mechanism.same_stack_contribution() {
            Some(contribution) => identities.text(contribution.requirement_identity()),
            None => self
                .system_call()
                .map(|binding| binding.requirement_identity.as_ref()),
        }
    }

    pub fn provider_plan_report_identity(&self) -> u64 {
        match self.mechanism.same_stack_contribution() {
            Some(contribution) => contribution.provider_plan_report_identity(),
            None => self.system_call().map_or(0, |binding| {
                binding.execution.provider_report().unwrap_or(0)
            }),
        }
    }

    pub fn has_valid_entry_mechanism(&self) -> bool {
        use calling_conventions::{CallSignature, CallingPolicy, EntryControl};
        let Some(target) = self.native_target() else {
            return false;
        };
        let call = &self.boundary_entry_plan.call;
        match &self.mechanism {
            NormalizedForeignCallMechanism::FixedActivation(_) => {
                call.policy == CallingPolicy::native_for_target(target)
                    && call.entry_control == EntryControl::CallReturn
            }
            NormalizedForeignCallMechanism::CompilerImport {
                import,
                requirement_identity,
                selected_plan,
            } => {
                *selected_plan != [0; 32]
                    && !requirement_identity.is_empty()
                    && self.boundary_entry_plan == *import.entry_plan()
            }
            NormalizedForeignCallMechanism::Component {
                locator,
                provider,
                application_commitment,
                ..
            } => {
                call.policy == CallingPolicy::native_for_target(target)
                    && call.entry_control == EntryControl::CallReturn
                    && *application_commitment != [0; 32]
                    && *locator.slot_commitment()
                        == target::component_export_slot(
                            provider.vocabulary_marker.get(),
                            provider.program_fingerprint.as_bytes(),
                            application_commitment,
                        )
            }
            NormalizedForeignCallMechanism::BuildImport {
                stack,
                locator,
                receipt,
                requirement_identity,
            } => {
                *receipt != [0; 32]
                    && !requirement_identity.is_empty()
                    && stack.permits(locator.target(), receipt)
                    && call.policy == CallingPolicy::native_for_target(target)
                    && call.entry_control == EntryControl::CallReturn
            }
            NormalizedForeignCallMechanism::Table {
                target,
                source:
                    TableBindingSource::BuildBinding {
                        stack,
                        receipt,
                        requirement_identity,
                    },
                ..
            } if !stack.permits(*target, receipt)
                || *receipt == [0; 32]
                || requirement_identity.is_empty() =>
            {
                false
            }
            NormalizedForeignCallMechanism::Import { .. }
            | NormalizedForeignCallMechanism::Table { .. } => {
                call.policy == CallingPolicy::native_for_target(target)
                    && call.entry_control == EntryControl::CallReturn
                    && self
                        .table_operand_index()
                        .is_none_or(|index| index < self.operand_count())
            }
            NormalizedForeignCallMechanism::SystemCall(binding) => {
                let Some(policy) = CallingPolicy::native_syscall_for_target(target) else {
                    return false;
                };
                if binding.number < 0
                    || binding.requirement_identity.is_empty()
                    || !binding.execution.is_complete()
                    || call.policy != policy
                {
                    return false;
                }
                let signature = CallSignature {
                    parameters: call
                        .parameters
                        .iter()
                        .map(|parameter| parameter.shape)
                        .collect(),
                    result: call.result.as_ref().map(|result| result.shape),
                };
                calling_conventions::evaluate_call_plan(policy, &signature).as_ref() == Ok(call)
            }
        }
    }

    pub fn operand_count(&self) -> usize {
        self.boundary_entry_plan.call.parameters.len()
            + usize::from(self.dispatch_only_operand().is_some())
    }

    pub fn fixed_activation(&self) -> Option<&crate::FixedActivationCall> {
        match &self.mechanism {
            NormalizedForeignCallMechanism::FixedActivation(call) => Some(call),
            NormalizedForeignCallMechanism::CompilerImport { .. }
            | NormalizedForeignCallMechanism::BuildImport { .. }
            | NormalizedForeignCallMechanism::Import { .. }
            | NormalizedForeignCallMechanism::Component { .. }
            | NormalizedForeignCallMechanism::SystemCall(_)
            | NormalizedForeignCallMechanism::Table { .. } => None,
        }
    }

    pub fn system_call(&self) -> Option<&NormalizedSystemCallBinding> {
        match &self.mechanism {
            NormalizedForeignCallMechanism::FixedActivation(_) => None,
            NormalizedForeignCallMechanism::SystemCall(binding) => Some(binding),
            NormalizedForeignCallMechanism::Import { .. }
            | NormalizedForeignCallMechanism::BuildImport { .. }
            | NormalizedForeignCallMechanism::CompilerImport { .. }
            | NormalizedForeignCallMechanism::Component { .. }
            | NormalizedForeignCallMechanism::Table { .. } => None,
        }
    }

    pub fn import(
        &self,
    ) -> Option<(
        &target::NormalizedForeignLocator,
        &provider_stack_contribution::AdmittedSameStackContribution,
    )> {
        match &self.mechanism {
            NormalizedForeignCallMechanism::Import {
                locator,
                same_stack_contribution,
            } => Some((locator, same_stack_contribution)),
            NormalizedForeignCallMechanism::FixedActivation(_)
            | NormalizedForeignCallMechanism::SystemCall(_)
            | NormalizedForeignCallMechanism::BuildImport { .. }
            | NormalizedForeignCallMechanism::CompilerImport { .. }
            | NormalizedForeignCallMechanism::Component { .. }
            | NormalizedForeignCallMechanism::Table { .. } => None,
        }
    }

    pub fn import_locator(&self) -> Option<target::NormalizedImportLocatorRef<'_>> {
        match &self.mechanism {
            NormalizedForeignCallMechanism::Import { locator, .. }
            | NormalizedForeignCallMechanism::BuildImport { locator, .. } => {
                Some(target::NormalizedImportLocatorRef::Foreign(locator))
            }
            NormalizedForeignCallMechanism::CompilerImport { import, .. } => Some(
                target::NormalizedImportLocatorRef::Foreign(import.locator()),
            ),
            NormalizedForeignCallMechanism::Component { locator, .. } => {
                Some(target::NormalizedImportLocatorRef::Component(locator))
            }
            NormalizedForeignCallMechanism::FixedActivation(_)
            | NormalizedForeignCallMechanism::SystemCall(_)
            | NormalizedForeignCallMechanism::Table { .. } => None,
        }
    }

    pub fn foreign_import_locator(&self) -> Option<&target::NormalizedForeignLocator> {
        match self.import_locator()? {
            target::NormalizedImportLocatorRef::Foreign(locator) => Some(locator),
            target::NormalizedImportLocatorRef::Component(_) => None,
        }
    }

    pub fn same_stack_contribution(
        &self,
    ) -> Option<&provider_stack_contribution::AdmittedSameStackContribution> {
        self.mechanism.same_stack_contribution()
    }

    /// True if returning calls must wrap the outbound boundary in an FP control
    /// save/restore envelope. Direct syscalls and canonical OS C-runtime
    /// pure-memory imports (proven not to alter `FPCR`/`MXCSR`) skip the
    /// envelope.
    pub fn requires_floating_control_preservation(&self) -> bool {
        match &self.mechanism {
            NormalizedForeignCallMechanism::SystemCall(_) => false,
            NormalizedForeignCallMechanism::Import { locator, .. }
            | NormalizedForeignCallMechanism::BuildImport { locator, .. } => {
                !locator.preserves_floating_control()
            }
            NormalizedForeignCallMechanism::CompilerImport { import, .. } => {
                !import.locator().preserves_floating_control()
            }
            NormalizedForeignCallMechanism::FixedActivation(_)
            | NormalizedForeignCallMechanism::Component { .. }
            | NormalizedForeignCallMechanism::Table { .. } => true,
        }
    }

    pub fn table_dispatch(&self) -> Option<(u32, bool)> {
        match self.mechanism {
            NormalizedForeignCallMechanism::Table {
                byte_offset,
                dispatch_only,
                ..
            } => Some((byte_offset, dispatch_only)),
            NormalizedForeignCallMechanism::FixedActivation(_)
            | NormalizedForeignCallMechanism::CompilerImport { .. }
            | NormalizedForeignCallMechanism::BuildImport { .. }
            | NormalizedForeignCallMechanism::Import { .. }
            | NormalizedForeignCallMechanism::Component { .. }
            | NormalizedForeignCallMechanism::SystemCall(_) => None,
        }
    }
}

pub struct ForeignCallOperands<'plan> {
    dispatch: Option<(usize, calling_conventions::ValuePlacement)>,
    parameters: &'plan [calling_conventions::ValuePlacement],
}

impl ForeignCallOperands<'_> {
    pub fn len(&self) -> usize {
        self.parameters.len() + usize::from(self.dispatch.is_some())
    }

    pub fn is_empty(&self) -> bool {
        self.dispatch.is_none() && self.parameters.is_empty()
    }

    pub fn get(&self, operand_index: usize) -> Option<&calling_conventions::ValuePlacement> {
        match &self.dispatch {
            Some((index, dispatch)) if operand_index == *index => Some(dispatch),
            Some((index, _)) if operand_index > *index => self.parameters.get(operand_index - 1),
            _ => self.parameters.get(operand_index),
        }
    }

    /// Maps semantic parameters to full operand indices, skipping sorted
    /// `private` callback slots (which already account for any dispatch slot).
    pub fn semantic_positions(&self, private: &[usize]) -> Option<Vec<usize>> {
        let total = self.len();
        if private.windows(2).any(|pair| pair[0] >= pair[1])
            || private
                .iter()
                .any(|&index| index >= total || self.native_ordinal(index).is_none())
        {
            return None;
        }
        let mut positions = Vec::with_capacity(total.saturating_sub(private.len()));
        let mut cursor = 0usize;
        for &skip in private {
            positions.extend(cursor..skip);
            cursor = skip + 1;
        }
        positions.extend(cursor..total);
        Some(positions)
    }

    pub fn native_ordinal(&self, operand_index: usize) -> Option<usize> {
        match self.dispatch.as_ref().map(|(index, _)| *index) {
            Some(index) if index == operand_index => None,
            Some(index) if index < operand_index => Some(operand_index - 1),
            _ => Some(operand_index),
        }
    }

    pub fn iter(&self) -> impl Iterator<Item = &calling_conventions::ValuePlacement> {
        (0..self.len()).filter_map(|index| self.get(index))
    }
}

#[cfg(test)]
mod operand_tests;

pub type NormalizedForeignScalarArgument = TargetUnitScalarCallArgument;

pub type NormalizedForeignStructuralArgument = TargetStructuralArgument;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundarySettlementRealization {
    Builtin(BoundaryRealization),
    NormalizedForeignCall(NormalizedForeignCallBinding),
}

impl From<BoundaryRealization> for BoundarySettlementRealization {
    fn from(realization: BoundaryRealization) -> Self {
        Self::Builtin(realization)
    }
}

macro_rules! boundary_realization_conversion {
    ($variant:ident, $realization:ty) => {
        impl From<$realization> for BoundaryRealization {
            fn from(realization: $realization) -> Self {
                Self::$variant(realization)
            }
        }

        impl From<$realization> for BoundarySettlementRealization {
            fn from(realization: $realization) -> Self {
                Self::Builtin(realization.into())
            }
        }
    };
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BoundaryRealization {
    CoreResident(language_core::sealed_intrinsics::CoreResidentOperation),
    CoreResidentPinnedFieldMut {
        owner: semantic_vocabulary::StructuralTypeId,
        field: semantic_vocabulary::StructuralFieldId,
    },
    CoreEach(language_core::sealed_intrinsics::CoreEachOperation),
    StaticInterrupt {
        boundary: semantic_vocabulary::BoundaryMachineId,
        operation: language_core::static_interrupts::StaticInterruptOperation,
    },
    AccessLifecycle {
        boundary: semantic_vocabulary::BoundaryMachineId,
    },
    ProgramImageRetainedSuffixStart,
    WasmIntrinsic,
    AlphaConsoleReadByte,
    AlphaConsoleWriteByte,
    AlphaHeapAllocate,
    AccessorScalarAccess(AccessorScalarAccessRealization),
    MetadataOnlyPort(MetadataOnlyPortRealization),
    DirectPortReadU8(DirectPortReadU8Realization),
    LinuxWriteLine(LinuxWriteLineRealization),
    HostedExitProcessI32(HostedExitProcessI32Realization),
    HostedWriteByteI32(HostedWriteByteI32Realization),
    ClaimCompletionOnly(ClaimCompletionOnlyRealization),
    NearestIeeeFloatArithmetic(NearestIeeeFloatArithmeticRealization),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AccessorScalarAccessRealization {
    pub contract: [u8; 32],
    pub demand: terminal_psi::AccessorScalarBoundaryDemand,
}

boundary_realization_conversion!(
    NearestIeeeFloatArithmetic,
    NearestIeeeFloatArithmeticRealization
);
boundary_realization_conversion!(MetadataOnlyPort, MetadataOnlyPortRealization);
boundary_realization_conversion!(DirectPortReadU8, DirectPortReadU8Realization);
boundary_realization_conversion!(HostedExitProcessI32, HostedExitProcessI32Realization);
boundary_realization_conversion!(HostedWriteByteI32, HostedWriteByteI32Realization);
boundary_realization_conversion!(LinuxWriteLine, LinuxWriteLineRealization);
boundary_realization_conversion!(ClaimCompletionOnly, ClaimCompletionOnlyRealization);
boundary_realization_conversion!(AccessorScalarAccess, AccessorScalarAccessRealization);
