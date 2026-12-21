// Support module for installation-admission: aggregates register-unit and
// machine-state footprints from decoded instructions and checks preemption
// and floating-state restrictions on installed handlers.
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
    effects: StateEffectsEvidence, // Combined direct + generated register/state footprint.
    generated_effects: StateEffectsEvidence, // Transitive frame and callee footprint added via `with_generated_effects`.
    floating_control: bool, // True if any instruction or frame touches floating-point control state.
    opaque_control: bool,   // True if an opaque callee ceiling cannot exclude floating control.
}

/// Stage 09 measures the entry closure once. An ordinary body may be unsuitable
/// for a masked handler or for callable transport without preventing hosted use.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EntryCpu {
    pub entry: MachineId,
    pub effects: Result<BodyCpuEffects, String>,
    pub masked_refusal: Option<&'static str>,
}

impl EntryCpu {
    pub fn require(
        &self,
        entry: MachineId,
        preemption: Preemption,
    ) -> Result<&BodyCpuEffects, String> {
        if self.entry != entry {
            return Err("CPU measurement belongs to another entry".into());
        }
        if preemption == Preemption::Masked
            && let Some(reason) = self.masked_refusal
        {
            return Err(reason.into());
        }
        self.effects.as_ref().map_err(Clone::clone)
    }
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
        self.generated_effects = self.generated_effects.compose(&generated);
        self.floating_control |= frame_floating;
        self.opaque_control |= opaque;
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

const INLINE_UNIT_WORDS: usize = 4;
const INLINE_UNIT_CAPACITY: usize = INLINE_UNIT_WORDS * 64;

#[derive(Default)]
struct UnitSet {
    words: [u64; INLINE_UNIT_WORDS], // 256-bit inline bitset for register unit IDs < INLINE_UNIT_CAPACITY.
    overflow: Vec<RegisterUnitId>, // Unsorted overflow for unit IDs >= 256; sorted/deduped once in `finish`.
}

impl UnitSet {
    #[inline]
    fn insert(&mut self, unit: RegisterUnitId) {
        let idx = unit.0 as usize;
        if idx < INLINE_UNIT_CAPACITY {
            self.words[idx >> 6] |= 1u64 << (idx & 63);
        } else {
            self.overflow.push(unit);
        }
    }

    #[inline]
    fn extend_from_slice(&mut self, units: &[RegisterUnitId]) {
        for &unit in units {
            self.insert(unit);
        }
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.words == [0; INLINE_UNIT_WORDS] && self.overflow.is_empty()
    }
}

#[derive(Default)]
pub struct Footprint {
    units: UnitSet,
    reads: UnitSet,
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
        self.units.insert(unit);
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
        let mut registers = Vec::new();
        let mut reads = Vec::new();
        let mut floating_control = false;
        let has_units = !self.units.is_empty() || !self.reads.is_empty();
        let unit_table = has_units.then(|| UnitRegisterTable::build(model));
        let states = &mut self.states;
        let clobbered = &mut self.clobbered;
        let mut record_unit =
            |unit: RegisterUnitId, in_units: bool, in_reads: bool| -> Result<(), Error> {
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
                    RegisterUnitKind::Zero => return Ok(()),
                };
                *states = states.union(MachineStateSet::new([state]));
                if in_units {
                    *clobbered = clobbered.union(MachineStateSet::new([state]));
                }
                let tracks_write = in_units
                    && matches!(
                        declaration.kind,
                        RegisterUnitKind::IntegerLane
                            | RegisterUnitKind::VectorLane
                            | RegisterUnitKind::StackPointer
                    );
                let register = if in_reads || tracks_write {
                    unit_table
                        .as_ref()
                        .and_then(|table| table.register_for_unit(unit, declaration.kind))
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
                        && !unit_table
                            .as_ref()
                            .is_some_and(|table| table.is_evex_volatile_zmm(unit))
                    {
                        return Err(Error::Unsupported(
                            "entry register unit has no calling-plan identity",
                        ));
                    }
                }
                Ok(())
            };

        // Walk inline unit bitsets word-by-word via `trailing_zeros` so common
        // targets (< 256 register units) finish without sorting or allocation.
        for word_index in 0..INLINE_UNIT_WORDS {
            let write_word = self.units.words[word_index];
            let read_word = self.reads.words[word_index];
            let mut combined = write_word | read_word;
            while combined != 0 {
                let bit = combined.trailing_zeros() as usize;
                let mask = 1u64 << bit;
                combined &= combined - 1;
                let unit = RegisterUnitId((word_index * 64 + bit) as _);
                record_unit(unit, (write_word & mask) != 0, (read_word & mask) != 0)?;
            }
        }

        if !self.units.overflow.is_empty() || !self.reads.overflow.is_empty() {
            self.units.overflow.sort_unstable();
            self.units.overflow.dedup();
            self.reads.overflow.sort_unstable();
            self.reads.overflow.dedup();
            let mut ui = 0;
            let mut ri = 0;
            while ui < self.units.overflow.len() || ri < self.reads.overflow.len() {
                let (unit, in_units, in_reads) =
                    match (self.units.overflow.get(ui), self.reads.overflow.get(ri)) {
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
                record_unit(unit, in_units, in_reads)?;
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

#[derive(Clone, Copy, Default)]
struct UnitRegisterEntry {
    general: Option<MachineRegister>,
    vector: Option<MachineRegister>,
    evex_volatile_zmm: bool,
}

struct UnitRegisterTable {
    entries: Vec<UnitRegisterEntry>,
}

fn parse_numbered_reg(name: &str, prefix: &str, limit: usize) -> Option<usize> {
    let suffix = name.strip_prefix(prefix)?;
    if suffix.is_empty() || (suffix.len() > 1 && suffix.starts_with('0')) {
        return None;
    }
    let idx = suffix.parse::<usize>().ok()?;
    (idx < limit).then_some(idx)
}

fn x86_general_index(name: &str) -> Option<usize> {
    match name {
        "rax" => Some(0),
        "rcx" => Some(1),
        "rdx" => Some(2),
        "rbx" => Some(3),
        "rsp" => Some(4),
        "rbp" => Some(5),
        "rsi" => Some(6),
        "rdi" => Some(7),
        "r8" => Some(8),
        "r9" => Some(9),
        "r10" => Some(10),
        "r11" => Some(11),
        "r12" => Some(12),
        "r13" => Some(13),
        "r14" => Some(14),
        "r15" => Some(15),
        _ => None,
    }
}

impl UnitRegisterTable {
    fn build(model: &PhysicalRegisterModel) -> Self {
        use MachineRegister::*;
        const X86_GENERAL_REGS: [MachineRegister; 16] = [
            X86Rax, X86Rcx, X86Rdx, X86Rbx, X86Rsp, X86Rbp, X86Rsi, X86Rdi, X86R8, X86R9, X86R10,
            X86R11, X86R12, X86R13, X86R14, X86R15,
        ];
        let mut aarch64_x = [None::<usize>; 31];
        let mut aarch64_q = [None::<usize>; 32];
        let mut aarch64_d = [None::<usize>; 32];
        let mut x86_gen = [None::<usize>; 16];
        let mut x86_ymm = [None::<usize>; 16];
        let mut x86_xmm = [None::<usize>; 16];
        // Only the low bank has ABI register numbers. Its top 256 bits
        // and every lane of the high bank are volatile vector state.
        let mut x86_evex_zmm = [None::<usize>; 32];
        let mut max_unit = 0usize;
        let mut any_unit = false;
        for (vidx, view) in model.views.iter().enumerate() {
            for unit in &view.units {
                max_unit = max_unit.max(unit.0 as usize);
                any_unit = true;
            }
            let name = view.name.as_str();
            if let Some(i) = parse_numbered_reg(name, "x", 31) {
                aarch64_x[i].get_or_insert(vidx);
            } else if let Some(i) = parse_numbered_reg(name, "q", 32) {
                aarch64_q[i].get_or_insert(vidx);
            } else if let Some(i) = parse_numbered_reg(name, "d", 32) {
                aarch64_d[i].get_or_insert(vidx);
            } else if let Some(i) = x86_general_index(name) {
                x86_gen[i].get_or_insert(vidx);
            } else if let Some(i) = parse_numbered_reg(name, "ymm", 16) {
                x86_ymm[i].get_or_insert(vidx);
            } else if let Some(i) = parse_numbered_reg(name, "xmm", 16) {
                x86_xmm[i].get_or_insert(vidx);
            } else if let Some(i) = parse_numbered_reg(name, "zmm", 32) {
                x86_evex_zmm[i].get_or_insert(vidx);
            }
        }
        let table_len = if any_unit { max_unit + 1 } else { 0 };
        let mut entries = vec![UnitRegisterEntry::default(); table_len];
        if aarch64_x[0].is_some() {
            for (index, slot) in aarch64_x.into_iter().enumerate() {
                if let Some(vidx) = slot {
                    for &unit in &model.views[vidx].units {
                        entries[unit.0 as usize]
                            .general
                            .get_or_insert(Aarch64X(index as u8));
                    }
                }
            }
            for index in 0..32 {
                if let Some(vidx) = aarch64_q[index].or(aarch64_d[index]) {
                    for &unit in &model.views[vidx].units {
                        entries[unit.0 as usize]
                            .vector
                            .get_or_insert(Aarch64V(index as u8));
                    }
                }
            }
        } else {
            for (index, slot) in x86_gen.into_iter().enumerate() {
                if let Some(vidx) = slot {
                    for &unit in &model.views[vidx].units {
                        entries[unit.0 as usize]
                            .general
                            .get_or_insert(X86_GENERAL_REGS[index]);
                    }
                }
            }
            for index in 0..16 {
                for vidx in [x86_ymm[index], x86_xmm[index]].into_iter().flatten() {
                    for &unit in &model.views[vidx].units {
                        entries[unit.0 as usize]
                            .vector
                            .get_or_insert(X86Xmm(index as u8));
                    }
                }
            }
        }
        for vidx in x86_evex_zmm.into_iter().flatten() {
            for &unit in &model.views[vidx].units {
                let entry = &mut entries[unit.0 as usize];
                entry.evex_volatile_zmm = entry.vector.is_none();
            }
        }
        Self { entries }
    }

    #[inline]
    fn register_for_unit(
        &self,
        unit: RegisterUnitId,
        kind: RegisterUnitKind,
    ) -> Option<MachineRegister> {
        let entry = self.entries.get(unit.0 as usize)?;
        let check_general = !matches!(kind, RegisterUnitKind::VectorLane);
        let check_vector = !matches!(
            kind,
            RegisterUnitKind::IntegerLane | RegisterUnitKind::StackPointer
        );
        if check_general && let Some(reg) = entry.general {
            return Some(reg);
        }
        if check_vector && let Some(reg) = entry.vector {
            return Some(reg);
        }
        None
    }

    #[inline]
    fn is_evex_volatile_zmm(&self, unit: RegisterUnitId) -> bool {
        self.entries
            .get(unit.0 as usize)
            .is_some_and(|entry| entry.evex_volatile_zmm)
    }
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

pub fn record_register_family_state_effects(
    footprint: &mut Footprint,
    family: selected_instructions::MachineAlternativeFamily,
    aarch64_system_registers: bool,
) {
    use selected_instructions::MachineAlternativeFamily;
    // Subset dispatch over the 600+ variant ISA `MachineAlternativeFamily` catalog for
    // control/segment/FX/system families whose architectural state extends beyond decoded
    // operand and register-unit footprints.
    #[allow(clippy::wildcard_enum_match_arm)]
    match family {
        MachineAlternativeFamily::CodeSegmentReload
        | MachineAlternativeFamily::DataSegmentReload => {
            footprint.state(MachineState::ControlState);
            footprint.state(MachineState::SegmentState);
            footprint.clobber(MachineState::SegmentState);
        }
        MachineAlternativeFamily::SwapGsBase => {
            footprint.state(MachineState::SegmentState);
            footprint.clobber(MachineState::SegmentState);
        }
        MachineAlternativeFamily::FxStateSave => {
            footprint.state(MachineState::VectorRegisters);
            footprint.state(MachineState::ExtendedState);
            footprint.state(MachineState::ControlState);
        }
        MachineAlternativeFamily::FxStateRestore => {
            footprint.state(MachineState::VectorRegisters);
            footprint.clobber(MachineState::VectorRegisters);
            footprint.state(MachineState::ExtendedState);
            footprint.clobber(MachineState::ExtendedState);
            footprint.state(MachineState::ControlState);
            footprint.clobber(MachineState::ControlState);
        }
        MachineAlternativeFamily::PrivilegeInterruptReturn
        | MachineAlternativeFamily::PrivilegeInterruptReturnFullContext
        | MachineAlternativeFamily::PrivilegeSystemReturn
        | MachineAlternativeFamily::PrivilegeSystemReturnFullContext => {
            for state in [
                MachineState::ControlState,
                MachineState::SegmentState,
                MachineState::Flags,
                MachineState::InstructionPointer,
                MachineState::StackPointer,
            ] {
                footprint.state(state);
                footprint.clobber(state);
            }
        }
        MachineAlternativeFamily::SegmentSelectorRead => {
            footprint.state(MachineState::SegmentState);
        }
        MachineAlternativeFamily::ControlRegisterRead
        | MachineAlternativeFamily::GlobalDescriptorTableLoad
        | MachineAlternativeFamily::GlobalDescriptorTableStore
        | MachineAlternativeFamily::TaskRegisterActivate
        | MachineAlternativeFamily::InstalledInterruptCpuCheck
        | MachineAlternativeFamily::InstalledInterruptTaskCommit
        | MachineAlternativeFamily::InstalledInterruptTablePublication
        | MachineAlternativeFamily::TaskRegisterRead
        | MachineAlternativeFamily::ControlRegisterWrite => {
            footprint.state(MachineState::ControlState);
            if matches!(
                family,
                MachineAlternativeFamily::GlobalDescriptorTableLoad
                    | MachineAlternativeFamily::TaskRegisterActivate
                    | MachineAlternativeFamily::InstalledInterruptTaskCommit
                    | MachineAlternativeFamily::InstalledInterruptTablePublication
                    | MachineAlternativeFamily::ControlRegisterWrite
            ) {
                footprint.clobber(MachineState::ControlState);
            }
        }
        MachineAlternativeFamily::SystemRegisterRead if aarch64_system_registers => {
            footprint.state(MachineState::ControlState);
        }
        MachineAlternativeFamily::SystemRegisterWrite if aarch64_system_registers => {
            footprint.state(MachineState::ControlState);
            footprint.clobber(MachineState::ControlState);
        }
        _ => {}
    }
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
        zmm_footprint.write_unit(RegisterUnitId(0));
        let zmm_effects = zmm_footprint
            .finish(&model)
            .expect("EVEX volatile zmm16..zmm31 clobber must not fail calling-plan identity")
            .into_effects();
        let vec_state = MachineStateSet::new([MachineState::VectorRegisters]);
        assert!(zmm_effects.machine_state().contains_all(vec_state));
        assert!(zmm_effects.clobbered_state().contains_all(vec_state));

        let mut unknown_footprint = Footprint::default();
        unknown_footprint.write_unit(RegisterUnitId(1));
        let err = unknown_footprint
            .finish(&model)
            .expect_err("unrecognized VectorLane unit must still fail closed");
        assert!(err.to_string().contains("no calling-plan identity"));
    }

    #[test]
    fn footprint_tracks_inline_and_overflow_units_identically() {
        let mut units = Vec::with_capacity(261);
        for i in 0..=260u16 {
            units.push(RegisterUnit {
                id: RegisterUnitId(i),
                name: format!("u{i}"),
                bits: 64,
                kind: RegisterUnitKind::IntegerLane,
            });
        }
        let model = PhysicalRegisterModel {
            architecture: target::Architecture::Aarch64,
            units,
            views: vec![
                RegisterView {
                    id: RegisterViewId(0),
                    name: "x0".into(),
                    class: RegisterClassId(0),
                    units: vec![RegisterUnitId(0)],
                    write_units: vec![RegisterUnitId(0)],
                    bits: 64,
                    write_semantics: RegisterWriteSemantics::ExactView,
                    allocatable: true,
                },
                RegisterView {
                    id: RegisterViewId(1),
                    name: "x1".into(),
                    class: RegisterClassId(0),
                    units: vec![RegisterUnitId(260)],
                    write_units: vec![RegisterUnitId(260)],
                    bits: 64,
                    write_semantics: RegisterWriteSemantics::ExactView,
                    allocatable: true,
                },
            ],
            classes: Vec::new(),
            conventions: Vec::new(),
            reservations: Vec::new(),
        };
        let mut fp = Footprint::default();
        fp.read_view(&model, RegisterViewId(0)).unwrap();
        fp.read_view(&model, RegisterViewId(1)).unwrap();
        fp.read_view(&model, RegisterViewId(1)).unwrap();
        fp.view(&model, RegisterViewId(1)).unwrap();
        fp.view(&model, RegisterViewId(0)).unwrap();
        fp.view(&model, RegisterViewId(0)).unwrap();
        let effects = fp.finish(&model).unwrap().into_effects();
        assert_eq!(
            effects.registers_read(),
            &RegisterSet::new([MachineRegister::Aarch64X(0), MachineRegister::Aarch64X(1)])
        );
        assert_eq!(
            effects.registers(),
            &RegisterSet::new([MachineRegister::Aarch64X(0), MachineRegister::Aarch64X(1)])
        );
    }

    #[test]
    fn unit_register_table_matches_aarch64_and_x86_precedence() {
        let aarch64 = PhysicalRegisterModel {
            architecture: target::Architecture::Aarch64,
            units: vec![
                RegisterUnit {
                    id: RegisterUnitId(0),
                    name: "x0.bits0_63".into(),
                    bits: 64,
                    kind: RegisterUnitKind::IntegerLane,
                },
                RegisterUnit {
                    id: RegisterUnitId(1),
                    name: "v0.bits0_127".into(),
                    bits: 128,
                    kind: RegisterUnitKind::VectorLane,
                },
                RegisterUnit {
                    id: RegisterUnitId(2),
                    name: "v1.bits0_63".into(),
                    bits: 64,
                    kind: RegisterUnitKind::VectorLane,
                },
            ],
            views: vec![
                RegisterView {
                    id: RegisterViewId(0),
                    name: "x0".into(),
                    class: RegisterClassId(0),
                    units: vec![RegisterUnitId(0)],
                    write_units: vec![RegisterUnitId(0)],
                    bits: 64,
                    write_semantics: RegisterWriteSemantics::ExactView,
                    allocatable: true,
                },
                RegisterView {
                    id: RegisterViewId(1),
                    name: "q0".into(),
                    class: RegisterClassId(1),
                    units: vec![RegisterUnitId(1)],
                    write_units: vec![RegisterUnitId(1)],
                    bits: 128,
                    write_semantics: RegisterWriteSemantics::ExactView,
                    allocatable: true,
                },
                RegisterView {
                    id: RegisterViewId(2),
                    name: "d1".into(),
                    class: RegisterClassId(1),
                    units: vec![RegisterUnitId(2)],
                    write_units: vec![RegisterUnitId(2)],
                    bits: 64,
                    write_semantics: RegisterWriteSemantics::ExactView,
                    allocatable: true,
                },
            ],
            classes: Vec::new(),
            conventions: Vec::new(),
            reservations: Vec::new(),
        };
        let table = UnitRegisterTable::build(&aarch64);
        assert_eq!(
            table.register_for_unit(RegisterUnitId(0), RegisterUnitKind::IntegerLane),
            Some(MachineRegister::Aarch64X(0))
        );
        assert_eq!(
            table.register_for_unit(RegisterUnitId(1), RegisterUnitKind::VectorLane),
            Some(MachineRegister::Aarch64V(0))
        );
        assert_eq!(
            table.register_for_unit(RegisterUnitId(2), RegisterUnitKind::VectorLane),
            Some(MachineRegister::Aarch64V(1))
        );
    }

    #[test]
    fn register_family_state_effects_model_swapgs_and_aarch64_system_registers() {
        use selected_instructions::MachineAlternativeFamily;
        let model = minimal_x86_model();

        let mut swapgs = Footprint::default();
        record_register_family_state_effects(
            &mut swapgs,
            MachineAlternativeFamily::SwapGsBase,
            false,
        );
        let swapgs_effects = swapgs.finish(&model).unwrap().into_effects();
        assert_eq!(
            swapgs_effects.machine_state(),
            MachineStateSet::new([MachineState::SegmentState])
        );
        assert_eq!(
            swapgs_effects.clobbered_state(),
            MachineStateSet::new([MachineState::SegmentState])
        );

        let mut arm_read = Footprint::default();
        record_register_family_state_effects(
            &mut arm_read,
            MachineAlternativeFamily::SystemRegisterRead,
            true,
        );
        let arm_read_effects = arm_read.finish(&model).unwrap().into_effects();
        assert_eq!(
            arm_read_effects.machine_state(),
            MachineStateSet::new([MachineState::ControlState])
        );
        assert_eq!(arm_read_effects.clobbered_state(), MachineStateSet::empty());

        let mut arm_write = Footprint::default();
        record_register_family_state_effects(
            &mut arm_write,
            MachineAlternativeFamily::SystemRegisterWrite,
            true,
        );
        let arm_write_effects = arm_write.finish(&model).unwrap().into_effects();
        assert_eq!(
            arm_write_effects.machine_state(),
            MachineStateSet::new([MachineState::ControlState])
        );
        assert_eq!(
            arm_write_effects.clobbered_state(),
            MachineStateSet::new([MachineState::ControlState])
        );

        let mut x86_rflags_write = Footprint::default();
        record_register_family_state_effects(
            &mut x86_rflags_write,
            MachineAlternativeFamily::SystemRegisterWrite,
            false,
        );
        let x86_effects = x86_rflags_write.finish(&model).unwrap().into_effects();
        assert_eq!(x86_effects.machine_state(), MachineStateSet::empty());
        assert_eq!(x86_effects.clobbered_state(), MachineStateSet::empty());
    }

    #[test]
    fn with_generated_effects_composes_generated_state_and_preserves_opaque_control() {
        let model = minimal_x86_model();
        let base = Footprint::default().finish(&model).unwrap();
        let first_generated = StateEffectsEvidence::new(
            RegisterSet::new([MachineRegister::X86Rax]),
            RegisterSet::new([MachineRegister::X86Rcx]),
            MachineStateSet::new([MachineState::GeneralRegisters]),
            MachineStateSet::new([MachineState::GeneralRegisters]),
        );
        let second_generated = StateEffectsEvidence::new(
            RegisterSet::new([MachineRegister::X86Rdx]),
            RegisterSet::new([MachineRegister::X86Rsi]),
            MachineStateSet::new([MachineState::Flags]),
            MachineStateSet::new([MachineState::Flags]),
        );

        let chained = base
            .with_generated_effects(first_generated.clone(), false, true)
            .with_generated_effects(second_generated.clone(), false, false);

        let expected_generated = first_generated.compose(&second_generated);
        assert_eq!(chained.generated_effects(), &expected_generated);
        assert_eq!(chained.effects(), &expected_generated);
        assert!(chained.opaque_control);
        let error = chained
            .require_without_floating_state()
            .expect_err("subsequent non-opaque generated effects must not clear opaque_control");
        assert!(error.to_string().contains("opaque callee"));
    }
}
