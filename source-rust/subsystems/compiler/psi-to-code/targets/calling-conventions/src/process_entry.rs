// We define the target-authored process-entry calling conventions, physical arrival plans, and entry-stack guarantees for each hosted and freestanding target package.

use crate::{
    BoundaryEntryPlan, CallPlan, CallSignature, CallingPolicy, EntryControl, EntryStack,
    MachineRegime, MachineRegister, MachineState, MachineStateSet, Preemption, StatePlan,
    ValidatedBoundaryEntryPlan, ValueLocation, ValuePlacement, ValueShape,
    evaluate_ordinary_boundary_entry_plan, validate_boundary_entry_plan,
};
use target::{
    ProgramEntryCallingConvention as Convention, ProgramEntryPhysicalContractPackage as Package,
    TargetEntryStackGuarantee, TargetProfile,
};

const INTEGER32: ValueShape = ValueShape::integer(4, 4);
const INTEGER64: ValueShape = ValueShape::integer(8, 8);
const ADDRESS: ValueShape = ValueShape::integer(8, 8);

fn process_entry_state_plan(initial_regime: MachineRegime) -> StatePlan {
    StatePlan {
        initial_regime,
        interrupted_state: MachineStateSet::default(),
        saved_state: MachineStateSet::default(),
        restored_state: MachineStateSet::default(),
        permitted_transitive_use: if initial_regime == MachineRegime::Riscv64 {
            MachineStateSet::new([
                MachineState::GeneralRegisters,
                MachineState::InstructionPointer,
                MachineState::StackPointer,
            ])
        } else {
            MachineStateSet::new([
                MachineState::GeneralRegisters,
                MachineState::VectorRegisters,
                MachineState::Flags,
                MachineState::InstructionPointer,
                MachineState::StackPointer,
                // A returning import's floating-control envelope restores the
                // callee-preserved MXCSR/FPCR controls.
                MachineState::ControlState,
            ])
        },
        stack: EntryStack::ProviderSelected,
        preemption: Preemption::NotApplicable,
    }
}

pub fn exact_hosted_physical_boundary_entry_plan(
    package: target::ProgramEntryPhysicalContractPackage,
) -> Option<ValidatedBoundaryEntryPlan> {
    physical_arrival(package).replay()
}

/// Physical arrival requirements of one installed target entry package.
pub struct PhysicalArrival {
    calling_convention: Convention,
    policy: CallingPolicy,
    parameter_shapes: &'static [ValueShape],
    result_shape: Option<ValueShape>,
    replay: Option<fn(CallingPolicy, &CallSignature) -> ValidatedBoundaryEntryPlan>, // `None` for targets whose entry plan is not replayed here (e.g. UEFI).
    entry_stack_closure:
        Option<fn(TargetProfile) -> Result<TargetEntryStackGuarantee, std::sync::Arc<str>>>, // Only populated for targets with an explicit firmware stack guarantee.
}

impl PhysicalArrival {
    pub const fn calling_convention(&self) -> Convention {
        self.calling_convention
    }

    pub const fn policy(&self) -> CallingPolicy {
        self.policy
    }

    pub fn parameter_count(&self) -> usize {
        self.parameter_shapes.len()
    }

    pub const fn expects_result(&self) -> bool {
        self.result_shape.is_some()
    }

    fn replay(&self) -> Option<ValidatedBoundaryEntryPlan> {
        let signature = CallSignature {
            parameters: self.parameter_shapes.to_vec(),
            result: self.result_shape,
        };
        Some((self.replay?)(self.policy, &signature))
    }

    pub fn guaranteed_entry_stack(
        &self,
        owner: TargetProfile,
    ) -> Result<Option<TargetEntryStackGuarantee>, String> {
        let Some(close) = self.entry_stack_closure else {
            return Ok(None);
        };
        close(owner).map(Some).map_err(|error| error.to_string())
    }
}

const fn row(
    calling_convention: Convention,
    policy: CallingPolicy,
    parameter_shapes: &'static [ValueShape],
    result_shape: Option<ValueShape>,
    replay: Option<fn(CallingPolicy, &CallSignature) -> ValidatedBoundaryEntryPlan>,
    entry_stack_closure: Option<
        fn(TargetProfile) -> Result<TargetEntryStackGuarantee, std::sync::Arc<str>>,
    >,
) -> PhysicalArrival {
    PhysicalArrival {
        calling_convention,
        policy,
        parameter_shapes,
        result_shape,
        replay,
        entry_stack_closure,
    }
}

const ARRIVALS: [PhysicalArrival; 14] = [
    row(
        Convention::MicrosoftX64,
        CallingPolicy::MicrosoftX64,
        &[],
        Some(INTEGER32),
        Some(ordinary_arrival),
        None,
    ),
    row(
        Convention::Aapcs64,
        CallingPolicy::Aapcs64,
        &[],
        Some(INTEGER32),
        Some(ordinary_arrival),
        None,
    ),
    row(
        Convention::SystemVAMD64,
        CallingPolicy::SystemVAMD64,
        &[INTEGER32, ADDRESS, ADDRESS, ADDRESS],
        Some(INTEGER32),
        Some(ordinary_arrival),
        None,
    ),
    row(
        Convention::Aapcs64,
        CallingPolicy::DarwinAapcs64,
        &[INTEGER32, ADDRESS, ADDRESS, ADDRESS],
        Some(INTEGER32),
        Some(ordinary_arrival),
        None,
    ),
    row(
        Convention::SystemVAMD64,
        CallingPolicy::SystemVAMD64,
        &[ADDRESS],
        Some(INTEGER32),
        Some(linux_x86_64_arrival),
        None,
    ),
    row(
        Convention::Aapcs64,
        CallingPolicy::Aapcs64,
        &[ADDRESS],
        Some(INTEGER32),
        Some(linux_stack_arrival),
        None,
    ),
    row(
        Convention::MicrosoftX64,
        CallingPolicy::MicrosoftX64,
        &[ADDRESS, ADDRESS],
        Some(INTEGER64),
        None,
        Some(close_uefi_entry_stack),
    ),
    row(
        Convention::WasmCore,
        CallingPolicy::Wasm32Core,
        &[],
        None,
        Some(ordinary_arrival),
        None,
    ),
    row(
        Convention::WasmCore,
        CallingPolicy::Wasm32Core,
        &[],
        None,
        Some(ordinary_arrival),
        None,
    ),
    row(
        Convention::WasmCanonicalAbi,
        CallingPolicy::WasmCanonicalAbi,
        &[],
        Some(INTEGER32),
        Some(ordinary_arrival),
        None,
    ),
    row(
        Convention::WasmCore,
        CallingPolicy::Wasm64Core,
        &[],
        None,
        Some(ordinary_arrival),
        None,
    ),
    row(
        Convention::WasmCore,
        CallingPolicy::Wasm64Core,
        &[],
        None,
        Some(ordinary_arrival),
        None,
    ),
    row(
        Convention::Alpha,
        CallingPolicy::Alpha,
        &[],
        None,
        Some(alpha_arrival),
        None,
    ),
    row(
        Convention::RiscvLp64d,
        CallingPolicy::RiscvLp64d,
        &[ADDRESS],
        Some(INTEGER32),
        Some(linux_stack_arrival),
        None,
    ),
];

pub const fn physical_arrival(package: Package) -> &'static PhysicalArrival {
    let index = match package {
        Package::WindowsX64 => 0,
        Package::WindowsArm64 => 1,
        Package::MacosX64 => 2,
        Package::MacosArm64 | Package::IosArm64 | Package::IosArm64Simulator => 3,
        Package::LinuxX86_64 => 4,
        Package::LinuxArm64 => 5,
        Package::UefiX64 => 6,
        Package::Wasm32Wasi => 7,
        Package::Wasm32Freestanding => 8,
        Package::Wasm32WasiP2 => 9,
        Package::Wasm64Wasi => 10,
        Package::Wasm64Freestanding => 11,
        Package::AlphaBootstrap => 12,
        Package::LinuxRiscv64 => 13,
    };
    &ARRIVALS[index]
}

fn ordinary_arrival(
    policy: CallingPolicy,
    signature: &CallSignature,
) -> ValidatedBoundaryEntryPlan {
    evaluate_ordinary_boundary_entry_plan(policy, signature)
        .expect("the closed target-authored physical entry plan must remain valid")
}

fn alpha_arrival(policy: CallingPolicy, signature: &CallSignature) -> ValidatedBoundaryEntryPlan {
    // The initial tape entry has no caller whose registers could be clobbered.
    let mut entry = ordinary_arrival(policy, signature).plan().clone();
    entry.call.ordinary_clobbers = Default::default();
    validate_boundary_entry_plan(entry, signature)
        .expect("the target-authored Alpha entry plan must remain valid")
}

fn linux_x86_64_arrival(
    policy: CallingPolicy,
    signature: &CallSignature,
) -> ValidatedBoundaryEntryPlan {
    let plan = BoundaryEntryPlan {
        call: CallPlan {
            policy,
            parameters: vec![ValuePlacement {
                shape: ADDRESS,
                locations: vec![ValueLocation::Register {
                    register: MachineRegister::X86Rsp,
                    value_byte_offset: 0,
                    byte_size: 8,
                }],
            }],
            result: Some(ValuePlacement {
                shape: INTEGER32,
                locations: vec![ValueLocation::Register {
                    register: MachineRegister::X86Rdi,
                    value_byte_offset: 0,
                    byte_size: 4,
                }],
            }),
            callback_materializations: Vec::new(),
            ordinary_clobbers: policy.ordinary_clobbers(),
            stack_alignment: 16,
            shadow_bytes: 0,
            entry_control: EntryControl::SupervisorCall {
                number_register: MachineRegister::X86Rax,
                immediate: 231, // Linux x86-64 `SYS_exit_group`.
            },
        },
        state: process_entry_state_plan(MachineRegime::X86Long64),
    };
    validate_boundary_entry_plan(plan, signature)
        .expect("the closed target-authored Linux x86-64 physical entry plan must remain valid")
}

fn linux_stack_arrival(
    policy: CallingPolicy,
    signature: &CallSignature,
) -> ValidatedBoundaryEntryPlan {
    // The Linux loader supplies argc at sp in both ABIs. The generated
    // bridge hands the status word to exit_group in the first argument register.
    let (status, service, regime) = match policy {
        CallingPolicy::Aapcs64 => (
            MachineRegister::Aarch64X(0),
            MachineRegister::Aarch64X(8),
            MachineRegime::Aarch64A64 { exception_level: 0 },
        ),
        CallingPolicy::RiscvLp64d => (
            MachineRegister::RiscvX(10),
            MachineRegister::RiscvX(17),
            MachineRegime::Riscv64,
        ),
        CallingPolicy::MicrosoftX64
        | CallingPolicy::SystemVAMD64
        | CallingPolicy::LinuxSyscallX86_64
        | CallingPolicy::LinuxSyscallAarch64
        | CallingPolicy::DarwinAapcs64
        | CallingPolicy::Wasm32Core
        | CallingPolicy::Wasm64Core
        | CallingPolicy::WasmCanonicalAbi
        | CallingPolicy::Alpha
        | CallingPolicy::LinuxSyscallRiscv64 => {
            unreachable!("only Linux stack entry rows invoke this plan")
        }
    };
    let plan = BoundaryEntryPlan {
        call: CallPlan {
            policy,
            parameters: vec![ValuePlacement {
                shape: ADDRESS,
                locations: vec![ValueLocation::Stack {
                    stack_byte_offset: 0,
                    value_byte_offset: 0,
                    byte_size: 8,
                    alignment: 8,
                }],
            }],
            result: Some(ValuePlacement {
                shape: INTEGER32,
                locations: vec![ValueLocation::Register {
                    register: status,
                    value_byte_offset: 0,
                    byte_size: 4,
                }],
            }),
            callback_materializations: Vec::new(),
            ordinary_clobbers: policy.ordinary_clobbers(),
            stack_alignment: 16,
            shadow_bytes: 0,
            entry_control: EntryControl::SupervisorCall {
                number_register: service,
                immediate: 94, // Linux asm-generic (AArch64 and RISC-V) `SYS_exit_group`.
            },
        },
        state: process_entry_state_plan(regime),
    };
    validate_boundary_entry_plan(plan, signature)
        .expect("the closed target-authored Linux stack entry plan must remain valid")
}

fn close_uefi_entry_stack(
    owner: TargetProfile,
) -> Result<TargetEntryStackGuarantee, std::sync::Arc<str>> {
    let application = target::TargetSemantics::guaranteed_entry_stack::<target::UefiX86_64>(owner)
        .map_err(|error| std::sync::Arc::<str>::from(error.to_string()))?;
    let guarantee =
        target::TargetSemantics::close_guaranteed_entry_stack::<target::UefiX86_64>(owner)
            .map_err(|error| std::sync::Arc::<str>::from(error.to_string()))?;
    if guarantee.application() != &application {
        return Err(
            "physical UEFI entry contract target-stack application and numeric closure drifted"
                .into(),
        );
    }
    Ok(guarantee)
}
