//! Compute register and machine-state footprints from physical or independently decoded effects.
use calling_conventions::{
    MachineRegister, MachineState, MachineStateSet, Preemption, RegisterSet, StateEffectsEvidence,
};
use machine_code::SelectedFormDecodedFootprint;
use register_model::{PhysicalRegisterModel, RegisterUnitId, RegisterUnitKind, RegisterViewId};
use selected_instructions::{
    MachineEncodedControlEffect, MachineEncodedEffects, MachineEncodedStackEffect,
};
use semantic_vocabulary::MachineId;
use std::cmp::Ordering;
use terminal_psi::execution::callable_reach::{
    CallableInvocationTarget, ReachableCallableInvocations,
};

#[derive(Debug)]
pub enum Error {
    Mismatch(&'static str),
    Unsupported(&'static str),
    SelectedOperand(crate::selected::Error),
}

impl From<crate::selected::Error> for Error {
    fn from(error: crate::selected::Error) -> Self {
        Self::SelectedOperand(error)
    }
}
impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Mismatch(reason) | Self::Unsupported(reason) => f.write_str(reason),
            Self::SelectedOperand(error) => error.fmt(f),
        }
    }
}
impl std::error::Error for Error {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BodyCpuEffects {
    effects: StateEffectsEvidence,
    generated_effects: StateEffectsEvidence,
    floating_control: bool,
    opaque_control: bool,
}

impl BodyCpuEffects {
    /// Include the frame, calls, and transitive state observed in this body.
    pub fn with_generated_effects(
        mut self,
        generated: StateEffectsEvidence,
        frame_floating: bool,
        opaque: bool,
    ) -> Self {
        self.effects = self.effects.compose(&generated);
        self.generated_effects = generated;
        self.floating_control |= frame_floating;
        self.opaque_control = opaque;
        self
    }

    pub fn effects(&self) -> &StateEffectsEvidence {
        &self.effects
    }

    pub fn generated_effects(&self) -> &StateEffectsEvidence {
        &self.generated_effects
    }

    pub const fn floating_control(&self) -> bool {
        self.floating_control
    }

    pub fn require_without_floating_state(&self) -> Result<(), Error> {
        if self.floating_control {
            return Err(Error::Mismatch(
                "installed body executes floating control without a CPU-state premise",
            ));
        }
        if self.opaque_control {
            return Err(Error::Mismatch(
                "opaque callee CPU-state ceiling does not exclude floating control",
            ));
        }
        if self
            .effects
            .machine_state()
            .contains_all(MachineStateSet::new([MachineState::VectorRegisters]))
        {
            return Err(Error::Mismatch(
                "installed body executes vector state without a CPU-state premise",
            ));
        }
        Ok(())
    }

    pub fn into_effects(self) -> StateEffectsEvidence {
        self.effects
    }
}

#[derive(Default)]
pub struct Footprint {
    units: Vec<RegisterUnitId>,
    reads: Vec<RegisterUnitId>,
    states: MachineStateSet,
    clobbered: MachineStateSet,
}

impl Footprint {
    pub fn add_states(&mut self, used: MachineStateSet, clobbered: MachineStateSet) {
        self.states = self.states.union(used);
        self.clobbered = self.clobbered.union(clobbered);
    }
    pub fn clobber(&mut self, state: MachineState) {
        self.clobbered = self.clobbered.union(MachineStateSet::new([state]));
    }
    pub fn write_unit(&mut self, unit: RegisterUnitId) {
        self.units.push(unit);
    }

    pub fn state(&mut self, state: MachineState) {
        self.states = self.states.union(MachineStateSet::new([state]));
    }

    pub fn view(
        &mut self,
        model: &PhysicalRegisterModel,
        view: RegisterViewId,
    ) -> Result<(), Error> {
        self.units.extend_from_slice(
            &model
                .view(view)
                .ok_or(Error::Mismatch(
                    "interrupt effect names unknown register view",
                ))?
                .write_units,
        );
        Ok(())
    }

    pub fn read_view(
        &mut self,
        model: &PhysicalRegisterModel,
        view: RegisterViewId,
    ) -> Result<(), Error> {
        self.reads.extend_from_slice(
            &model
                .view(view)
                .ok_or(Error::Mismatch(
                    "interrupt read names unknown register view",
                ))?
                .units,
        );
        Ok(())
    }

    pub fn decoded(
        &mut self,
        model: &PhysicalRegisterModel,
        row: &SelectedFormDecodedFootprint,
    ) -> Result<(), Error> {
        for view in &row.register_reads {
            self.read_view(model, *view)?;
        }
        for view in &row.register_writes {
            self.view(model, *view)?;
        }
        self.units.extend_from_slice(&row.implicit_defs);
        self.units.extend_from_slice(&row.implicit_clobbers);
        self.effects(model, &row.encoded)
    }

    pub fn effects(
        &mut self,
        model: &PhysicalRegisterModel,
        effects: &MachineEncodedEffects,
    ) -> Result<(), Error> {
        self.reads.extend_from_slice(&effects.implicit_unit_uses);
        self.units.extend_from_slice(&effects.implicit_unit_defs);
        self.units
            .extend_from_slice(&effects.implicit_unit_clobbers);
        match effects.stack {
            MachineEncodedStackEffect::UnchangedV1 => {}
            MachineEncodedStackEffect::TemporaryBytesV1 { stack_pointer, .. }
            | MachineEncodedStackEffect::PopBytesV1 { stack_pointer, .. }
            | MachineEncodedStackEffect::CallReturnAddressLifecycleV1 { stack_pointer, .. } => {
                self.view(model, stack_pointer)?;
                self.state(MachineState::StackPointer);
                self.clobbered = self
                    .clobbered
                    .union(MachineStateSet::new([MachineState::StackPointer]));
            }
        }
        if effects.control != MachineEncodedControlEffect::FallThroughV1 {
            self.state(MachineState::InstructionPointer);
            self.clobbered = self
                .clobbered
                .union(MachineStateSet::new([MachineState::InstructionPointer]));
        }
        Ok(())
    }

    pub fn finish(mut self, model: &PhysicalRegisterModel) -> Result<BodyCpuEffects, Error> {
        self.units.sort_unstable();
        self.units.dedup();
        self.reads.sort_unstable();
        self.reads.dedup();
        let mut registers = Vec::new();
        let mut reads = Vec::new();
        let mut floating_control = false;
        let mut ui = 0;
        let mut ri = 0;
        while ui < self.units.len() || ri < self.reads.len() {
            let (unit, in_units, in_reads) = match (self.units.get(ui), self.reads.get(ri)) {
                (Some(&u), Some(&r)) => match u.cmp(&r) {
                    Ordering::Less => {
                        ui += 1;
                        (u, true, false)
                    }
                    Ordering::Greater => {
                        ri += 1;
                        (r, false, true)
                    }
                    Ordering::Equal => {
                        ui += 1;
                        ri += 1;
                        (u, true, true)
                    }
                },
                (Some(&u), None) => {
                    ui += 1;
                    (u, true, false)
                }
                (None, Some(&r)) => {
                    ri += 1;
                    (r, false, true)
                }
                (None, None) => break,
            };
            let declaration = model.unit(unit).ok_or(Error::Mismatch(
                "interrupt effect names unknown register unit",
            ))?;
            floating_control |= declaration.kind == RegisterUnitKind::FloatingControl;
            let state = match declaration.kind {
                RegisterUnitKind::IntegerLane => MachineState::GeneralRegisters,
                RegisterUnitKind::VectorLane => MachineState::VectorRegisters,
                RegisterUnitKind::Flags => MachineState::Flags,
                RegisterUnitKind::StackPointer => MachineState::StackPointer,
                RegisterUnitKind::InstructionPointer => MachineState::InstructionPointer,
                RegisterUnitKind::FloatingControl => MachineState::ControlState,
                RegisterUnitKind::Zero => continue,
            };
            self.states = self.states.union(MachineStateSet::new([state]));
            if in_units {
                self.clobbered = self.clobbered.union(MachineStateSet::new([state]));
            }
            let tracks_write = in_units
                && matches!(
                    declaration.kind,
                    RegisterUnitKind::IntegerLane
                        | RegisterUnitKind::VectorLane
                        | RegisterUnitKind::StackPointer
                );
            let register = if in_reads || tracks_write {
                register_for_unit(model, unit, declaration.kind)
            } else {
                None
            };
            if in_reads && let Some(register) = register {
                reads.push(register);
            }
            if tracks_write {
                if let Some(register) = register {
                    registers.push(register);
                } else if declaration.kind != RegisterUnitKind::StackPointer
                    && !is_evex_volatile_zmm_unit(model, unit)
                {
                    return Err(Error::Unsupported(
                        "entry register unit has no calling-plan identity",
                    ));
                }
            }
        }
        Ok(BodyCpuEffects {
            effects: StateEffectsEvidence::new(
                RegisterSet::new(reads),
                RegisterSet::new(registers),
                self.states,
                self.clobbered,
            ),
            generated_effects: StateEffectsEvidence::empty(),
            floating_control,
            opaque_control: false,
        })
    }
}

const AARCH64_X_NAMES: [&str; 31] = [
    "x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13", "x14",
    "x15", "x16", "x17", "x18", "x19", "x20", "x21", "x22", "x23", "x24", "x25", "x26", "x27",
    "x28", "x29", "x30",
];
const AARCH64_Q_NAMES: [&str; 32] = [
    "q0", "q1", "q2", "q3", "q4", "q5", "q6", "q7", "q8", "q9", "q10", "q11", "q12", "q13", "q14",
    "q15", "q16", "q17", "q18", "q19", "q20", "q21", "q22", "q23", "q24", "q25", "q26", "q27",
    "q28", "q29", "q30", "q31",
];
const AARCH64_D_NAMES: [&str; 32] = [
    "d0", "d1", "d2", "d3", "d4", "d5", "d6", "d7", "d8", "d9", "d10", "d11", "d12", "d13", "d14",
    "d15", "d16", "d17", "d18", "d19", "d20", "d21", "d22", "d23", "d24", "d25", "d26", "d27",
    "d28", "d29", "d30", "d31",
];
const X86_YMM_NAMES: [&str; 16] = [
    "ymm0", "ymm1", "ymm2", "ymm3", "ymm4", "ymm5", "ymm6", "ymm7", "ymm8", "ymm9", "ymm10",
    "ymm11", "ymm12", "ymm13", "ymm14", "ymm15",
];
const X86_XMM_NAMES: [&str; 16] = [
    "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7", "xmm8", "xmm9", "xmm10",
    "xmm11", "xmm12", "xmm13", "xmm14", "xmm15",
];
// EVEX-only zmm16..zmm31 are caller-saved on both System V and Microsoft x64
// ABIs and are never part of the 16-lane XMM calling-plan register bank; their
// architectural use/clobber is still tracked via `MachineState::VectorRegisters`.
const X86_EVEX_ZMM_NAMES: [&str; 16] = [
    "zmm16", "zmm17", "zmm18", "zmm19", "zmm20", "zmm21", "zmm22", "zmm23", "zmm24", "zmm25",
    "zmm26", "zmm27", "zmm28", "zmm29", "zmm30", "zmm31",
];

fn is_evex_volatile_zmm_unit(model: &PhysicalRegisterModel, unit: RegisterUnitId) -> bool {
    X86_EVEX_ZMM_NAMES.iter().any(|name| {
        model
            .view_named(name)
            .is_some_and(|view| view.units.contains(&unit))
    })
}

fn register_for_unit(
    model: &PhysicalRegisterModel,
    unit: RegisterUnitId,
    kind: RegisterUnitKind,
) -> Option<MachineRegister> {
    use MachineRegister::*;
    let check_general = !matches!(kind, RegisterUnitKind::VectorLane);
    let check_vector = !matches!(
        kind,
        RegisterUnitKind::IntegerLane | RegisterUnitKind::StackPointer
    );
    if model.view_named("x0").is_some() {
        if check_general {
            for (index, name) in AARCH64_X_NAMES.iter().enumerate() {
                if model
                    .view_named(name)
                    .is_some_and(|view| view.units.contains(&unit))
                {
                    return Some(Aarch64X(index as u8));
                }
            }
        }
        if check_vector {
            for index in 0..32 {
                if model
                    .view_named(AARCH64_Q_NAMES[index])
                    .or_else(|| model.view_named(AARCH64_D_NAMES[index]))
                    .is_some_and(|view| view.units.contains(&unit))
                {
                    return Some(Aarch64V(index as u8));
                }
            }
        }
        return None;
    }
    if check_general {
        const GENERAL: [(&str, MachineRegister); 16] = [
            ("rax", X86Rax),
            ("rcx", X86Rcx),
            ("rdx", X86Rdx),
            ("rbx", X86Rbx),
            ("rsp", X86Rsp),
            ("rbp", X86Rbp),
            ("rsi", X86Rsi),
            ("rdi", X86Rdi),
            ("r8", X86R8),
            ("r9", X86R9),
            ("r10", X86R10),
            ("r11", X86R11),
            ("r12", X86R12),
            ("r13", X86R13),
            ("r14", X86R14),
            ("r15", X86R15),
        ];
        for (name, register) in GENERAL {
            if model
                .view_named(name)
                .is_some_and(|view| view.units.contains(&unit))
            {
                return Some(register);
            }
        }
    }
    if check_vector {
        for index in 0..16 {
            if model
                .view_named(X86_YMM_NAMES[index])
                .is_some_and(|view| view.units.contains(&unit))
                || model
                    .view_named(X86_XMM_NAMES[index])
                    .is_some_and(|view| view.units.contains(&unit))
            {
                return Some(X86Xmm(index as u8));
            }
        }
    }
    None
}

pub fn authenticated_callable_cpu_targets<'a>(
    body: &target_vocabulary::NativeFunctionPublication,
    invocations: &'a ReachableCallableInvocations,
    machine: MachineId,
    operation: semantic_vocabulary::OperationId,
    callee: semantic_vocabulary::ValueId,
    contract: semantic_vocabulary::CallableContractId,
) -> Result<Option<&'a [MachineId]>, Error> {
    if body.call_target(operation)
        != Some(target_vocabulary::NativeCallTarget::Callable { callee, contract })
    {
        return Err(Error::Mismatch(
            "callable CPU footprint changed its evaluated source callee",
        ));
    }
    let Some(invocation) = invocations
        .operation(machine, operation)
        .map_err(Error::Mismatch)?
    else {
        if invocations
            .reached_machines
            .binary_search(&machine)
            .is_err()
        {
            return Err(Error::Unsupported(
                "callable CPU footprint lacks an admitted invocation context for its native caller",
            ));
        }
        // This authenticated source occurrence is outside every
        // feasible execution path from the observed entry.
        return Ok(None);
    };
    if invocation.invocation.target != CallableInvocationTarget::Value(callee, contract)
        || invocation.invocation.boundary.is_some()
    {
        return Err(Error::Mismatch(
            "callable CPU footprint changed its retained invocation",
        ));
    }
    if !invocation.targets_are_resolved() {
        return Err(Error::Unsupported(
            "callable CPU footprint has unresolved code and no admitted physical state ceiling",
        ));
    }
    Ok(Some(invocation.selected_machines.as_slice()))
}

pub fn callable_cpu_targets<'a>(
    source: &selected_instructions::SelectedProgramContracts,
    invocations: &'a ReachableCallableInvocations,
    machine: MachineId,
    owner: target_vocabulary::CallSiteOwner,
    target: target_vocabulary::NativeCallTarget,
) -> Result<Option<&'a [MachineId]>, Error> {
    let target_vocabulary::NativeCallTarget::Callable { callee, contract } = target else {
        return Err(Error::Mismatch(
            "callable CPU footprint has another native call target",
        ));
    };
    let target_vocabulary::CallSiteOwner::Operation(operation) = owner else {
        return Err(Error::Mismatch(
            "callable CPU footprint has another source invocation route",
        ));
    };
    let body = source
        .publication()
        .function(machine)
        .ok_or(Error::Mismatch(
            "callable CPU footprint has no current caller publication facts",
        ))?;
    authenticated_callable_cpu_targets(body, invocations, machine, operation, callee, contract)
}

pub fn check_mask_operation(
    preemption: Preemption,
    operation: terminal_psi::RegisterOperation,
) -> Result<(), Error> {
    use terminal_psi::{InterruptControlKind, RegisterOperation, SystemRegister};
    if preemption == Preemption::Masked
        && matches!(
            operation,
            RegisterOperation::InterruptControl(InterruptControlKind::Enable)
                | RegisterOperation::SystemWrite(SystemRegister::Rflags)
                | RegisterOperation::PrivilegeExit(_)
        )
    {
        return Err(Error::Unsupported(
            "masked interrupt handler can enable nested interrupts",
        ));
    }
    Ok(())
}

pub const fn is_call(control: MachineEncodedControlEffect) -> bool {
    matches!(
        control,
        MachineEncodedControlEffect::DirectRelativeCallV1
            | MachineEncodedControlEffect::DirectRelativeTailCallV1
            | MachineEncodedControlEffect::IndirectExternalCallV1
            | MachineEncodedControlEffect::IndirectTableCallOrTrapV1
            | MachineEncodedControlEffect::SupervisorCallV1
            | MachineEncodedControlEffect::HostedExitOrTrapV1
            | MachineEncodedControlEffect::HostedReadReturnOrTrapV1
            | MachineEncodedControlEffect::HostedWriteReturnOrTrapV1
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use register_model::{RegisterClassId, RegisterUnit, RegisterView, RegisterWriteSemantics};

    fn minimal_x86_model() -> PhysicalRegisterModel {
        let zmm16_unit = RegisterUnitId(0);
        let mystery_unit = RegisterUnitId(1);
        PhysicalRegisterModel {
            architecture: target::Architecture::X86_64,
            units: vec![
                RegisterUnit {
                    id: zmm16_unit,
                    name: "zmm16.bits0_511".into(),
                    bits: 512,
                    kind: RegisterUnitKind::VectorLane,
                },
                RegisterUnit {
                    id: mystery_unit,
                    name: "unknown_vec.bits0_511".into(),
                    bits: 512,
                    kind: RegisterUnitKind::VectorLane,
                },
            ],
            views: vec![
                RegisterView {
                    id: RegisterViewId(0),
                    name: "zmm16".into(),
                    class: RegisterClassId(0),
                    units: vec![zmm16_unit],
                    write_units: vec![zmm16_unit],
                    bits: 512,
                    write_semantics: RegisterWriteSemantics::ExactView,
                    allocatable: true,
                },
                RegisterView {
                    id: RegisterViewId(1),
                    name: "unknown_vec".into(),
                    class: RegisterClassId(0),
                    units: vec![mystery_unit],
                    write_units: vec![mystery_unit],
                    bits: 512,
                    write_semantics: RegisterWriteSemantics::ExactView,
                    allocatable: true,
                },
            ],
            classes: Vec::new(),
            conventions: Vec::new(),
            reservations: Vec::new(),
        }
    }

    #[test]
    fn evex_volatile_zmm_clobbers_track_vector_state_while_unknown_vector_units_reject() {
        let model = minimal_x86_model();
        let mut zmm_footprint = Footprint::default();
        zmm_footprint.units.push(RegisterUnitId(0));
        let zmm_effects = zmm_footprint
            .finish(&model)
            .expect("EVEX volatile zmm16..zmm31 clobber must not fail calling-plan identity")
            .into_effects();
        let vec_state = MachineStateSet::new([MachineState::VectorRegisters]);
        assert!(zmm_effects.machine_state().contains_all(vec_state));
        assert!(zmm_effects.clobbered_state().contains_all(vec_state));

        let mut unknown_footprint = Footprint::default();
        unknown_footprint.units.push(RegisterUnitId(1));
        let err = unknown_footprint
            .finish(&model)
            .expect_err("unrecognized VectorLane unit must still fail closed");
        assert!(err.to_string().contains("no calling-plan identity"));
    }
}
