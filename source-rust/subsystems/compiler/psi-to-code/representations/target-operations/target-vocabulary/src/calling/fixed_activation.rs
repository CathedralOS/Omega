// Native field assignments, receipt encoding, and wrapper stack-frame layouts for authenticated
// core fixed-activation calls.
use language_core::sealed_intrinsics::ActivationOperation;
use semantic_vocabulary::{BoundaryMachineId, MachineId};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FixedField {
    pub offset: u32,
    pub bytes: u32,
}

/// The native tag value and field positions selected for one semantic case.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FixedCase<const N: usize> {
    pub tag: u64,
    pub fields: [FixedField; N],
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FixedActivationCall {
    pub boundary: BoundaryMachineId,
    pub target: target::TargetProfile,
    pub action: FixedActivationAction,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FixedActivationAction {
    Prepare {
        storage: terminal_psi::TerminalActivationStorage,
        worker: MachineId,
        tag: FixedField,
        /// Owner.
        ready: FixedCase<1>,
        /// Original arguments and backing loan.
        rejected: FixedCase<2>,
    },
    Step {
        worker: MachineId,
        progress: bool,
        tag: FixedField,
        /// Returned value and complete original backing loan.
        returned: FixedCase<2>,
        /// Suspended owner.
        parked: FixedCase<1>,
    },
    StepSplit {
        worker: MachineId,
        progress: bool,
        tag: FixedField,
        /// Returned value and complete original retained backing loan.
        returned: FixedCase<2>,
        /// Suspended owner.
        parked: FixedCase<1>,
        /// Unchanged ready owner when borrowed execution backing is too small.
        rejected: FixedCase<1>,
    },
    Park {
        anchor: FixedField,
        reply_type: terminal_psi::TerminalIdentityIndex,
        reply_bytes: u32,
    },
    Resume {
        worker: MachineId,
        anchor: FixedField,
        reply_type: terminal_psi::TerminalIdentityIndex,
        reply_bytes: u32,
        tag: FixedField,
        /// Ready owner.
        ready: FixedCase<1>,
        /// The unaffected parked owner, permit and proposed value.
        mismatch: FixedCase<3>,
    },
    ParkLease {
        mode: u8,
        anchor: FixedField,
        payload_type: terminal_psi::TerminalIdentityIndex,
        reply_type: terminal_psi::TerminalIdentityIndex,
        reply_bytes: u32,
    },
    OpenLease {
        worker: MachineId,
        mode: u8,
        anchor: FixedField,
        payload_type: terminal_psi::TerminalIdentityIndex,
        reply_type: terminal_psi::TerminalIdentityIndex,
        tag: FixedField,
        leased: FixedCase<1>,
        mismatch: FixedCase<2>,
    },
    LeaseGet {
        worker: MachineId,
        mutable_access: bool,
    },
    ResumeLease {
        worker: MachineId,
        mode: u8,
        payload_type: terminal_psi::TerminalIdentityIndex,
        reply_type: terminal_psi::TerminalIdentityIndex,
        reply_bytes: u32,
    },
}

impl FixedActivationAction {
    pub const fn operation(self) -> ActivationOperation {
        match self {
            Self::Prepare { .. } => ActivationOperation::Prepare,
            Self::Step {
                progress: false, ..
            } => ActivationOperation::StepFixed,
            Self::Step { progress: true, .. } => ActivationOperation::StepFixedProgress,
            Self::StepSplit {
                progress: false, ..
            } => ActivationOperation::StepSplit,
            Self::StepSplit { progress: true, .. } => ActivationOperation::StepSplitProgress,
            Self::Park { .. } => ActivationOperation::Park,
            Self::Resume { .. } => ActivationOperation::Resume,
            Self::ParkLease { mode: 1, .. } => ActivationOperation::ParkShared,
            Self::ParkLease { .. } => ActivationOperation::ParkMutable,
            Self::OpenLease { .. } => ActivationOperation::OpenLease,
            Self::LeaseGet {
                mutable_access: false,
                ..
            } => ActivationOperation::LeaseGet,
            Self::LeaseGet {
                mutable_access: true,
                ..
            } => ActivationOperation::LeaseGetMutable,
            Self::ResumeLease { .. } => ActivationOperation::ResumeLease,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FixedActivationBinding {
    pub boundary: BoundaryMachineId,
    pub operation: ActivationOperation,
}

impl FixedActivationBinding {
    // @Volatile: operation tags are hashed into activation receipts; keep append-only.
    pub fn encode(self, bytes: &mut Vec<u8>) {
        bytes.extend_from_slice(&self.boundary.get().to_le_bytes());
        bytes.push(match self.operation {
            ActivationOperation::Prepare => 0,
            ActivationOperation::StepFixed => 1,
            ActivationOperation::Park => 2,
            ActivationOperation::Resume => 3,
            ActivationOperation::ParkShared => 4,
            ActivationOperation::ParkMutable => 5,
            ActivationOperation::OpenLease => 6,
            ActivationOperation::LeaseGet => 7,
            ActivationOperation::LeaseGetMutable => 8,
            ActivationOperation::ResumeLease => 9,
            ActivationOperation::StepFixedProgress => 10,
            ActivationOperation::StepSplit => 11,
            ActivationOperation::StepSplitProgress => 12,
        });
    }
}

impl FixedActivationCall {
    pub const fn binding(self) -> FixedActivationBinding {
        FixedActivationBinding {
            boundary: self.boundary,
            operation: self.action.operation(),
        }
    }

    // @Volatile: target-profile and action tags are hashed into fixed-activation receipts;
    // keep tag assignments append-only (note `StepSplit` uses tag 8 after tags 0..=7).
    pub fn encode(&self, bytes: &mut Vec<u8>) {
        use FixedActivationAction as Action;
        fn field(bytes: &mut Vec<u8>, field: FixedField) {
            bytes.extend_from_slice(&field.offset.to_le_bytes());
            bytes.extend_from_slice(&field.bytes.to_le_bytes());
        }
        fn case<const N: usize>(bytes: &mut Vec<u8>, case: FixedCase<N>) {
            // Existing receipts use a u32 ordinal. No admitted case roster
            // can reach u32::MAX; reserve that word for a full-width tag.
            if case.tag < u64::from(u32::MAX) {
                bytes.extend_from_slice(&(case.tag as u32).to_le_bytes());
            } else {
                bytes.extend_from_slice(&u32::MAX.to_le_bytes());
                bytes.extend_from_slice(&case.tag.to_le_bytes());
            }
            for member in case.fields {
                field(bytes, member);
            }
        }
        bytes.extend_from_slice(&self.boundary.get().to_le_bytes());
        bytes.push(match self.target {
            target::TargetProfile::LinuxX64 => 0,
            target::TargetProfile::LinuxArm64 => 1,
            target::TargetProfile::MacosArm64 => 2,
            target::TargetProfile::MacosX64 => 3,
            target::TargetProfile::WindowsX64 => 4,
            target::TargetProfile::WindowsArm64 => 5,
            target::TargetProfile::UefiX64 => 6,
            target::TargetProfile::CrossPlatformCli => 7,
            target::TargetProfile::LocalUnchecked => 8,
            target::TargetProfile::AlphaBootstrap => 9,
            target::TargetProfile::Wasm32Wasi => 10,
            target::TargetProfile::Wasm32Freestanding => 11,
            target::TargetProfile::Wasm32WasiP2 => 12,
            target::TargetProfile::Wasm64Wasi => 13,
            target::TargetProfile::Wasm64Freestanding => 14,
            target::TargetProfile::LinuxRiscv64 => 15,
            target::TargetProfile::IosArm64 => 16,
            target::TargetProfile::IosArm64Simulator => 17,
        });
        match self.action {
            Action::Prepare {
                storage,
                worker,
                tag,
                ready,
                rejected,
            } => {
                bytes.push(0);
                bytes.push(match storage {
                    terminal_psi::TerminalActivationStorage::Fixed => 0,
                    terminal_psi::TerminalActivationStorage::Split => 1,
                });
                bytes.extend_from_slice(&worker.get().to_le_bytes());
                field(bytes, tag);
                case(bytes, ready);
                case(bytes, rejected);
            }
            Action::Step {
                worker,
                progress,
                tag,
                returned,
                parked,
            } => {
                bytes.push(1);
                bytes.push(u8::from(progress));
                bytes.extend_from_slice(&worker.get().to_le_bytes());
                field(bytes, tag);
                case(bytes, returned);
                case(bytes, parked);
            }
            Action::StepSplit {
                worker,
                progress,
                tag,
                returned,
                parked,
                rejected,
            } => {
                bytes.push(8);
                bytes.push(u8::from(progress));
                bytes.extend_from_slice(&worker.get().to_le_bytes());
                field(bytes, tag);
                case(bytes, returned);
                case(bytes, parked);
                case(bytes, rejected);
            }
            Action::Park {
                anchor,
                reply_type,
                reply_bytes,
            } => {
                bytes.push(2);
                field(bytes, anchor);
                bytes.extend_from_slice(&reply_type.0.to_le_bytes());
                bytes.extend_from_slice(&reply_bytes.to_le_bytes());
            }
            Action::Resume {
                worker,
                anchor,
                reply_type,
                reply_bytes,
                tag,
                ready,
                mismatch,
            } => {
                bytes.push(3);
                bytes.extend_from_slice(&worker.get().to_le_bytes());
                field(bytes, anchor);
                bytes.extend_from_slice(&reply_type.0.to_le_bytes());
                bytes.extend_from_slice(&reply_bytes.to_le_bytes());
                field(bytes, tag);
                case(bytes, ready);
                case(bytes, mismatch);
            }
            Action::ParkLease {
                mode,
                anchor,
                payload_type,
                reply_type,
                reply_bytes,
            } => {
                bytes.push(4);
                bytes.push(mode);
                field(bytes, anchor);
                bytes.extend_from_slice(&payload_type.0.to_le_bytes());
                bytes.extend_from_slice(&reply_type.0.to_le_bytes());
                bytes.extend_from_slice(&reply_bytes.to_le_bytes());
            }
            Action::OpenLease {
                worker,
                mode,
                anchor,
                payload_type,
                reply_type,
                tag,
                leased,
                mismatch,
            } => {
                bytes.push(5);
                bytes.extend_from_slice(&worker.get().to_le_bytes());
                bytes.push(mode);
                field(bytes, anchor);
                bytes.extend_from_slice(&payload_type.0.to_le_bytes());
                bytes.extend_from_slice(&reply_type.0.to_le_bytes());
                field(bytes, tag);
                case(bytes, leased);
                case(bytes, mismatch);
            }
            Action::LeaseGet {
                worker,
                mutable_access,
            } => {
                bytes.push(6);
                bytes.extend_from_slice(&worker.get().to_le_bytes());
                bytes.push(u8::from(mutable_access));
            }
            Action::ResumeLease {
                worker,
                mode,
                payload_type,
                reply_type,
                reply_bytes,
            } => {
                bytes.push(7);
                bytes.extend_from_slice(&worker.get().to_le_bytes());
                bytes.push(mode);
                bytes.extend_from_slice(&payload_type.0.to_le_bytes());
                bytes.extend_from_slice(&reply_type.0.to_le_bytes());
                bytes.extend_from_slice(&reply_bytes.to_le_bytes());
            }
        }
    }
}

/// Scratch homes for the public activation wrapper. Every source operand is
/// saved before any private helper or parallel result transfer reuses its
/// register.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FixedCallFrame {
    pub lr_slot: Option<u32>,
    pub output_pointer: u32,
    pub input_pointer: u32,
    pub backing: u32,
    pub inputs: Vec<(u32, u32)>,
    pub result: (u32, u32),
    pub frame_bytes: u32,
    pub stack_bias: u32,
    pub caller_stack_bytes: u64,
}
impl FixedCallFrame {
    pub fn for_binding(binding: &crate::NormalizedForeignCallBinding) -> Option<Self> {
        let (target, call) = validated_fixed_call(binding)?;
        let (lr_slot, output_pointer, input_pointer, backing, mut cursor) =
            fixed_frame_header(target.architecture, call.shadow_bytes);
        let mut inputs = Vec::with_capacity(call.parameters.len());
        for parameter in &call.parameters {
            inputs.push(place_fixed_home(&mut cursor, parameter.shape)?);
        }
        let result = match &call.result {
            Some(result_slot) => place_fixed_home(&mut cursor, result_slot.shape)?,
            None => (cursor, 0),
        };
        let (frame_bytes, stack_bias, caller_stack_bytes) =
            finalize_fixed_frame(target.architecture, cursor)?;
        Some(Self {
            lr_slot,
            output_pointer,
            input_pointer,
            backing,
            inputs,
            result,
            frame_bytes,
            stack_bias,
            caller_stack_bytes,
        })
    }

    pub const fn caller_stack_bytes(&self) -> u64 {
        self.caller_stack_bytes
    }
}

fn validated_fixed_call(
    binding: &crate::NormalizedForeignCallBinding,
) -> Option<(target::NativeTarget, &calling_conventions::CallPlan)> {
    let fixed = binding.fixed_activation()?;
    let target = fixed.target.native_target();
    let call = &binding.boundary_entry_plan.call;
    let expected_policy = calling_conventions::CallingPolicy::native_for_target(target);
    let expected_shadow = match expected_policy {
        calling_conventions::CallingPolicy::MicrosoftX64 => 32,
        calling_conventions::CallingPolicy::SystemVAMD64
        | calling_conventions::CallingPolicy::Aapcs64
        | calling_conventions::CallingPolicy::LinuxSyscallX86_64
        | calling_conventions::CallingPolicy::LinuxSyscallAarch64
        | calling_conventions::CallingPolicy::DarwinAapcs64
        | calling_conventions::CallingPolicy::Wasm32Core
        | calling_conventions::CallingPolicy::Wasm64Core
        | calling_conventions::CallingPolicy::WasmCanonicalAbi
        | calling_conventions::CallingPolicy::Alpha
        | calling_conventions::CallingPolicy::RiscvLp64d
        | calling_conventions::CallingPolicy::LinuxSyscallRiscv64 => 0,
    };
    if matches!(
        expected_policy,
        calling_conventions::CallingPolicy::Alpha | calling_conventions::CallingPolicy::RiscvLp64d
    ) || call.policy != expected_policy
        || call.stack_alignment != 16
        || call.shadow_bytes != expected_shadow
        || call.entry_control != calling_conventions::EntryControl::CallReturn
        || !call.callback_materializations.is_empty()
    {
        return None;
    }
    Some((target, call))
}

const fn fixed_frame_header(
    architecture: target::Architecture,
    shadow_bytes: u16,
) -> (Option<u32>, u32, u32, u32, u32) {
    match architecture {
        target::Architecture::X86_64 => {
            let base = shadow_bytes as u32;
            (None, base, base + 8, base + 16, base + 32)
        }
        target::Architecture::Aarch64 => (Some(0), 16, 24, 32, 48),
        target::Architecture::Riscv64
        | target::Architecture::Alpha
        | target::Architecture::Wasm32
        | target::Architecture::Wasm64 => (None, 0, 8, 16, 32),
    }
}

const fn place_fixed_home(
    cursor: &mut u32,
    shape: calling_conventions::ValueShape,
) -> Option<(u32, u32)> {
    let width = match shape.class {
        calling_conventions::ValueClass::BorrowedReference
        | calling_conventions::ValueClass::BorrowedScalarReference => 8,
        calling_conventions::ValueClass::Integer
        | calling_conventions::ValueClass::IntegerAggregate
        | calling_conventions::ValueClass::Float
        | calling_conventions::ValueClass::Vector128
        | calling_conventions::ValueClass::HomogeneousFloatAggregate { .. }
        | calling_conventions::ValueClass::SystemVAggregate { .. } => shape.byte_size,
    };
    let Some(start) = cursor.checked_next_multiple_of(16) else {
        return None;
    };
    let Some(next) = start.checked_add(width) else {
        return None;
    };
    *cursor = next;
    Some((start, width))
}

const fn finalize_fixed_frame(
    architecture: target::Architecture,
    cursor: u32,
) -> Option<(u32, u32, u64)> {
    let Some(aligned) = cursor.checked_next_multiple_of(16) else {
        return None;
    };
    let (frame_bytes, stack_bias, caller_stack_bytes) = match architecture {
        target::Architecture::X86_64 => {
            let Some(frame_bytes) = aligned.checked_add(8) else {
                return None;
            };
            // The ordinary call-site measurement already includes entry linkage.
            // The helper call adds one return address below the wrapper frame.
            let Some(stack_bias) = frame_bytes.checked_add(8) else {
                return None;
            };
            (frame_bytes, stack_bias, frame_bytes as u64 + 8)
        }
        target::Architecture::Aarch64
        | target::Architecture::Riscv64
        | target::Architecture::Alpha
        | target::Architecture::Wasm32
        | target::Architecture::Wasm64 => (aligned, aligned, aligned as u64),
    };
    // Keep frame offsets within signed 32-bit immediate displacements with 16-byte headroom.
    if frame_bytes <= i32::MAX as u32 - 16 {
        Some((frame_bytes, stack_bias, caller_stack_bytes))
    } else {
        None
    }
}

impl crate::NormalizedForeignCallBinding {
    pub fn fixed_activation_stack_bytes(&self) -> Option<u64> {
        let (target, call) = validated_fixed_call(self)?;
        let (_, _, _, _, mut cursor) = fixed_frame_header(target.architecture, call.shadow_bytes);
        for parameter in &call.parameters {
            place_fixed_home(&mut cursor, parameter.shape)?;
        }
        if let Some(result) = &call.result {
            place_fixed_home(&mut cursor, result.shape)?;
        }
        let (_, _, caller_stack_bytes) = finalize_fixed_frame(target.architecture, cursor)?;
        Some(caller_stack_bytes)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn riscv64_frame_header_and_finalization_are_const_evaluable() {
        const HEADER: (Option<u32>, u32, u32, u32, u32) =
            fixed_frame_header(target::Architecture::Riscv64, 0);
        const FINAL: Option<(u32, u32, u64)> =
            finalize_fixed_frame(target::Architecture::Riscv64, 48);
        assert_eq!(HEADER, (None, 0, 8, 16, 32));
        assert_eq!(FINAL, Some((48, 48, 48)));
    }
}
