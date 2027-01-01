// Support module for `frame planning` that walks a framed body's closed call
// graph to measure its architectural register and machine-state footprint.
use crate::SelectedInstructionRoster;
use calling_conventions::{
    MachineState, MachineStateSet, Preemption, RegisterSet, StateEffectsEvidence,
};
use installation_admission::cpu::{
    BodyCpuEffects, Error, Footprint, callable_cpu_targets, check_mask_operation, is_call,
};
use installation_admission::selected::cpu_origins::terminal_privilege_exit;
use register_model::RegisterUnitKind;
use selected_instructions::{MachineAlternativeFamily, SelectedInstructionKind};
use semantic_vocabulary::MachineId;

// Architectural side effects of a direct `call`/`bl` instruction itself:
// x86-64 pushes the return address on `rsp` and updates `rip`; AArch64 writes
// `x30` (LR) and `pc`.
fn planned_call_effects(architecture: target::Architecture) -> StateEffectsEvidence {
    use calling_conventions::MachineRegister as R;
    use calling_conventions::MachineState as S;
    match architecture {
        target::Architecture::X86_64 => StateEffectsEvidence::new(
            RegisterSet::new([R::X86Rsp]),
            RegisterSet::new([R::X86Rsp]),
            MachineStateSet::new([S::StackPointer]),
            MachineStateSet::new([S::StackPointer, S::InstructionPointer]),
        ),
        target::Architecture::Aarch64 => StateEffectsEvidence::new(
            RegisterSet::default(),
            RegisterSet::new([R::Aarch64X(30)]),
            MachineStateSet::empty(),
            MachineStateSet::new([S::InstructionPointer]),
        ),
        target::Architecture::Alpha
        | target::Architecture::Riscv64
        | target::Architecture::Wasm32
        | target::Architecture::Wasm64 => StateEffectsEvidence::new(
            RegisterSet::default(),
            RegisterSet::default(),
            MachineStateSet::empty(),
            MachineStateSet::empty(),
        ),
    }
}

pub fn measure(
    source: &post_allocation_machine::PostAllocationMachineProgram,
    layout: &machine_code::TargetFrameLayoutPlan,
    protocols: &crate::frame_protocol::PlannedTargetFrameProtocols,
    entry: MachineId,
) -> installation_admission::cpu::EntryCpu {
    let mut masked_refusal = None;
    let effects = collect(source, layout, protocols, entry, &mut masked_refusal)
        .map_err(|error| error.to_string().into());
    installation_admission::cpu::EntryCpu {
        entry,
        effects,
        masked_refusal,
    }
}

#[derive(Clone, Default)]
struct CompactIdSet {
    words: [u64; 4],
    overflow: Vec<u16>,
}

impl CompactIdSet {
    #[inline]
    fn insert(&mut self, id: u16) {
        let index = usize::from(id);
        if index < 256 {
            self.words[index >> 6] |= 1u64 << (index & 63);
        } else if !self.overflow.contains(&id) {
            self.overflow.push(id);
        }
    }

    fn union_with(&mut self, other: &Self) {
        for (destination, source) in self.words.iter_mut().zip(&other.words) {
            *destination |= *source;
        }
        for &id in &other.overflow {
            if !self.overflow.contains(&id) {
                self.overflow.push(id);
            }
        }
    }

    fn for_each(&self, mut visit: impl FnMut(u16) -> Result<(), Error>) -> Result<(), Error> {
        for (word_index, &word) in self.words.iter().enumerate() {
            let mut bits = word;
            while bits != 0 {
                let tz = bits.trailing_zeros() as usize;
                let id = ((word_index << 6) + tz) as u16;
                visit(id)?;
                bits &= bits - 1;
            }
        }
        for &id in &self.overflow {
            visit(id)?;
        }
        Ok(())
    }

    fn is_empty(&self) -> bool {
        self.words == [0; 4] && self.overflow.is_empty()
    }
}

#[derive(Clone)]
struct LocalCpuFootprint {
    read_views: CompactIdSet,
    write_views: CompactIdSet,
    implicit_read_units: CompactIdSet,
    implicit_write_units: CompactIdSet,
    implicit_read_family: Option<MachineAlternativeFamily>,
    states: MachineStateSet,
    clobbered: MachineStateSet,
}

impl Default for LocalCpuFootprint {
    fn default() -> Self {
        Self {
            read_views: CompactIdSet::default(),
            write_views: CompactIdSet::default(),
            implicit_read_units: CompactIdSet::default(),
            implicit_write_units: CompactIdSet::default(),
            implicit_read_family: None,
            states: MachineStateSet::empty(),
            clobbered: MachineStateSet::empty(),
        }
    }
}

impl LocalCpuFootprint {
    #[inline]
    fn add_states(&mut self, used: MachineStateSet, clobbered: MachineStateSet) {
        self.states = self.states.union(used);
        self.clobbered = self.clobbered.union(clobbered);
    }

    #[inline]
    fn record_encoded_effects(
        &mut self,
        architecture: target::Architecture,
        family: MachineAlternativeFamily,
        effects: &selected_instructions::MachineEncodedEffects,
    ) -> Result<(), Error> {
        if effects.implicit_state != family.implicit_state(architecture) {
            return Err(Error::Mismatch(
                "instruction implicit state disagrees with its family",
            ));
        }
        let (used, clobbered) = effects.implicit_state.effects();
        self.add_states(used, clobbered);
        if !effects.implicit_unit_uses.is_empty() {
            self.implicit_read_family.get_or_insert(family);
            for unit in &effects.implicit_unit_uses {
                self.implicit_read_units.insert(unit.0);
            }
        }
        for unit in &effects.implicit_unit_defs {
            self.implicit_write_units.insert(unit.0);
        }
        for unit in &effects.implicit_unit_clobbers {
            self.implicit_write_units.insert(unit.0);
        }
        match effects.stack {
            selected_instructions::MachineEncodedStackEffect::UnchangedV1 => {}
            selected_instructions::MachineEncodedStackEffect::TemporaryBytesV1 {
                stack_pointer,
                ..
            }
            | selected_instructions::MachineEncodedStackEffect::PopBytesV1 {
                stack_pointer, ..
            }
            | selected_instructions::MachineEncodedStackEffect::CallReturnAddressLifecycleV1 {
                stack_pointer,
                ..
            } => {
                self.write_views.insert(stack_pointer.0);
                let sp = MachineStateSet::new([MachineState::StackPointer]);
                self.add_states(sp, sp);
            }
        }
        if effects.control != selected_instructions::MachineEncodedControlEffect::FallThroughV1 {
            let ip = MachineStateSet::new([MachineState::InstructionPointer]);
            self.add_states(ip, ip);
        }
        Ok(())
    }

    fn union_with(&mut self, other: &Self) {
        self.read_views.union_with(&other.read_views);
        self.write_views.union_with(&other.write_views);
        self.implicit_read_units
            .union_with(&other.implicit_read_units);
        self.implicit_write_units
            .union_with(&other.implicit_write_units);
        if self.implicit_read_family.is_none() {
            self.implicit_read_family = other.implicit_read_family;
        }
        self.states = self.states.union(other.states);
        self.clobbered = self.clobbered.union(other.clobbered);
    }

    fn into_footprint(
        self,
        model: &register_model::PhysicalRegisterModel,
    ) -> Result<Footprint, Error> {
        let mut footprint = Footprint::default();
        footprint.add_states(self.states, self.clobbered);
        self.read_views
            .for_each(|id| footprint.read_view(model, register_model::RegisterViewId(id)))?;
        self.write_views
            .for_each(|id| footprint.view(model, register_model::RegisterViewId(id)))?;
        self.implicit_write_units.for_each(|id| {
            footprint.write_unit(register_model::RegisterUnitId(id));
            Ok(())
        })?;
        if !self.implicit_read_units.is_empty()
            && let Some(family) = self.implicit_read_family
        {
            let mut uses = Vec::new();
            let _ = self.implicit_read_units.for_each(|id| {
                uses.push(register_model::RegisterUnitId(id));
                Ok(())
            });
            let mut synthetic = selected_instructions::MachineEncodedEffects::fallthrough_v1(
                Vec::new(),
                Vec::new(),
            );
            synthetic.implicit_state = family.implicit_state(model.architecture);
            synthetic.implicit_unit_uses = uses;
            footprint.effects(model, family, &synthetic)?;
        }
        Ok(footprint)
    }
}

#[derive(Clone)]
struct FunctionCpuSummary {
    footprint: LocalCpuFootprint,
    generated_effects: StateEffectsEvidence,
    frame_floating_control: bool,
    opaque_control: bool,
    masked_refusal: Option<&'static str>,
}

/// Compact per-function CPU footprint summary captured during Stage 06 streaming
/// so `merge_streamed_entry_cpu` can compute `EntryCpu` for the root entry or
/// any fixed-activation worker entry after `SelectedFunction` and `MachineRows` are dropped.
#[derive(Clone)]
pub struct StreamedFunctionCpuSummary {
    pub machine: MachineId,
    direct_callees: Vec<MachineId>,
    callable_sites: Vec<(
        target_vocabulary::CallSiteOwner,
        target_vocabulary::AbstractCallTarget,
    )>,
    // Order tag: `false` = direct callee at index, `true` = callable site at index; preserves exact LIFO DFS order!
    edge_order: Vec<(bool, u32)>,
    result: Result<FunctionCpuSummary, std::sync::Arc<str>>,
}

pub(crate) struct StreamedCpuAcc<'a> {
    target: target::NativeTarget,
    model: &'a register_model::PhysicalRegisterModel,
    selected: &'a selected_instructions::SelectedFunction,
    machine_function_machine: MachineId,
    direct_callees: Vec<MachineId>,
    callable_sites: Vec<(
        target_vocabulary::CallSiteOwner,
        target_vocabulary::AbstractCallTarget,
    )>,
    edge_order: Vec<(bool, u32)>,
    footprint: LocalCpuFootprint,
    has_direct_call: bool,
    opaque_control: bool,
    masked_refusal: Option<&'static str>,
    error: Option<Error>,
}

impl<'a> StreamedCpuAcc<'a> {
    pub(crate) fn begin(
        target: target::NativeTarget,
        model: &'a register_model::PhysicalRegisterModel,
        selected: &'a selected_instructions::SelectedFunction,
        machine_function_machine: MachineId,
    ) -> Self {
        Self {
            target,
            model,
            selected,
            machine_function_machine,
            direct_callees: Vec::new(),
            callable_sites: Vec::new(),
            edge_order: Vec::new(),
            footprint: LocalCpuFootprint::default(),
            has_direct_call: false,
            opaque_control: false,
            masked_refusal: None,
            error: None,
        }
    }

    #[inline]
    fn record_row_effects(
        footprint: &mut LocalCpuFootprint,
        architecture: target::Architecture,
        row: &post_allocation_machine::PostAllocationMachineInstruction<'_>,
    ) -> Result<(), Error> {
        let effects = &row.alternative.encoded;
        for ordinal in &effects.external_operand_reads {
            let operand = row
                .operand_footprint(*ordinal)
                .ok_or(Error::Mismatch("physical effect has no exact operand"))?;
            footprint.read_views.insert(operand.view.0);
        }
        for ordinal in &effects.external_operand_writes {
            let operand = row
                .operand_footprint(*ordinal)
                .ok_or(Error::Mismatch("physical effect has no exact operand"))?;
            footprint.write_views.insert(operand.view.0);
        }
        footprint.record_encoded_effects(architecture, row.alternative.key.family, effects)
    }

    #[inline]
    pub(crate) fn visit_instruction(
        &mut self,
        instruction: &selected_instructions::SelectedInstruction,
        row: &post_allocation_machine::PostAllocationMachineInstruction<'_>,
        is_terminator: bool,
    ) {
        if self.error.is_some() {
            return;
        }
        if let selected_instructions::SelectedInstructionKind::RegisterAccess { operation } =
            instruction.kind
            && !(is_terminator && terminal_privilege_exit(self.selected, instruction))
        {
            match check_mask_operation(Preemption::Masked, operation) {
                Ok(()) => (),
                Err(Error::Unsupported(reason)) => {
                    self.masked_refusal.get_or_insert(reason);
                }
                Err(error) => {
                    self.error = Some(error);
                    return;
                }
            }
        }
        if let Some(callee) = instruction
            .kind
            .call_target()
            .and_then(|target| target.machine())
        {
            let edge_index = self.direct_callees.len() as u32;
            self.direct_callees.push(callee);
            self.edge_order.push((false, edge_index));
            self.has_direct_call = true;
            return;
        }
        let effects = &row.alternative.encoded;
        if is_call(effects.control) {
            if matches!(
                instruction.kind.call_target(),
                Some(selected_instructions::SelectedCallTarget::Callable { .. })
            ) {
                let Some(call) =
                    selected_instructions::calls::dynamic::call_record(self.selected, instruction)
                else {
                    self.error = Some(Error::Mismatch(
                        "callable CPU footprint lost its selected call contract",
                    ));
                    return;
                };
                let site_index = self.callable_sites.len() as u32;
                self.callable_sites.push((call.owner, call.call.target));
                self.edge_order.push((true, site_index));
                if let Err(error) =
                    Self::record_row_effects(&mut self.footprint, self.model.architecture, row)
                {
                    self.error = Some(error);
                }
                return;
            }
            for ordinal in &effects.external_operand_reads {
                if row.operand_footprint(*ordinal).is_none() {
                    self.error = Some(Error::Mismatch("physical effect has no exact operand"));
                    return;
                }
            }
            for ordinal in &effects.external_operand_writes {
                if row.operand_footprint(*ordinal).is_none() {
                    self.error = Some(Error::Mismatch("physical effect has no exact operand"));
                    return;
                }
            }
            let Some(call) = self
                .selected
                .normalized_foreign_calls
                .iter()
                .find(|call| call.instruction == row.instruction)
            else {
                self.error = Some(Error::Unsupported(
                    "interrupt indirect call lacks admitted provider state",
                ));
                return;
            };
            if !call.call.callbacks.is_empty() {
                self.error = Some(Error::Unsupported(
                    "interrupt provider callback closure has no retained state footprint",
                ));
                return;
            }
            if call.call.binding.boundary_entry_plan.state.preemption != Preemption::Masked {
                self.masked_refusal
                    .get_or_insert("opaque interrupt callee does not promise masked execution");
            }
            let ceiling = call
                .call
                .binding
                .boundary_entry_plan
                .state
                .permitted_transitive_use;
            self.opaque_control |= !ceiling
                .intersection(MachineStateSet::new([
                    MachineState::ControlState,
                    MachineState::ExtendedState,
                ]))
                .is_empty();
            self.footprint.add_states(ceiling, ceiling);
        }
        if let Err(error) =
            Self::record_row_effects(&mut self.footprint, self.model.architecture, row)
        {
            self.error = Some(error);
            return;
        }
        if matches!(
            row.alternative.key.family,
            MachineAlternativeFamily::ModelSpecificRead
                | MachineAlternativeFamily::ModelSpecificWrite
        ) {
            if self.target.architecture != target::Architecture::X86_64 {
                self.error = Some(Error::Unsupported(
                    "MSR architectural state requires x86-64",
                ));
                return;
            }
            if is_terminator {
                self.error = Some(Error::Mismatch(
                    "MSR row has no function-local selected instruction",
                ));
                return;
            }
            let expected =
                if row.alternative.key.family == MachineAlternativeFamily::ModelSpecificRead {
                    selected_instructions::RegisterOperation::ModelSpecificRead
                } else {
                    selected_instructions::RegisterOperation::ModelSpecificWrite
                };
            if instruction.kind
                != (selected_instructions::SelectedInstructionKind::RegisterAccess {
                    operation: expected,
                })
            {
                self.error = Some(Error::Mismatch("MSR row and selected operation disagree"));
                return;
            }
            let selector = match installation_admission::selected::selected_constant_operand(
                self.selected,
                row.instruction,
                0,
            ) {
                Ok(value) => value.and_then(|number| u32::try_from(number).ok()),
                Err(error) => {
                    self.error = Some(Error::SelectedOperand(error));
                    return;
                }
            };
            let architectural =
                match target_x86_64::x86_64_model_specific_register_state(expected, selector) {
                    Ok(state) => state,
                    Err(reason) => {
                        self.error = Some(Error::Unsupported(reason));
                        return;
                    }
                };
            self.footprint.add_states(
                architectural.machine_state(),
                architectural.clobbered_state(),
            );
        }
    }

    pub(crate) fn finish(
        self,
        frame_layout: &machine_code::FunctionTargetFrameLayout,
        protocol: &physical_recipes::frame_protocol::PlannedFrameFunction,
    ) -> StreamedFunctionCpuSummary {
        let machine = self.selected.machine;
        let result = (|| -> Result<FunctionCpuSummary, Error> {
            if self.machine_function_machine != machine {
                return Err(Error::Mismatch("interrupt callee lacks final native body"));
            }
            if frame_layout.machine != machine {
                return Err(Error::Mismatch(
                    "entry callee lacks its actual frame layout",
                ));
            }
            if protocol.machine != machine {
                return Err(Error::Mismatch(
                    "entry callee lacks its planned frame effects",
                ));
            }
            let mut frame_floating_control = false;
            for restore in &frame_layout.unwind.restores {
                let view = self
                    .model
                    .view(restore.view)
                    .ok_or(Error::Mismatch("entry frame names unknown register view"))?;
                for unit in view.units.iter().chain(&view.write_units) {
                    let unit = self
                        .model
                        .unit(*unit)
                        .ok_or(Error::Mismatch("entry frame names unknown register unit"))?;
                    frame_floating_control |= unit.kind == RegisterUnitKind::FloatingControl;
                }
            }
            if let Some(error) = self.error {
                return Err(error);
            }
            let mut generated_effects = protocol.effects.clone();
            if self.has_direct_call {
                let call_effects = planned_call_effects(self.target.architecture);
                generated_effects = generated_effects.compose(&call_effects);
            }
            Ok(FunctionCpuSummary {
                footprint: self.footprint,
                generated_effects,
                frame_floating_control,
                opaque_control: self.opaque_control,
                masked_refusal: self.masked_refusal,
            })
        })();
        StreamedFunctionCpuSummary {
            machine,
            direct_callees: self.direct_callees,
            callable_sites: self.callable_sites,
            edge_order: self.edge_order,
            result: result.map_err(|error| error.to_string().into()),
        }
    }
}

pub(crate) fn measure_streamed_function(
    target: target::NativeTarget,
    model: &register_model::PhysicalRegisterModel,
    selected: &selected_instructions::SelectedFunction,
    machine_function: post_allocation_machine::PostAllocationMachineFunction<'_>,
    frame_layout: &machine_code::FunctionTargetFrameLayout,
    protocol: &physical_recipes::frame_protocol::PlannedFrameFunction,
) -> StreamedFunctionCpuSummary {
    let machine = selected.machine;
    let call_effects = planned_call_effects(target.architecture);
    let mut direct_callees = Vec::new();
    let mut callable_sites = Vec::new();
    let mut edge_order = Vec::new();
    let result = (|| -> Result<FunctionCpuSummary, Error> {
        if machine_function.machine != machine {
            return Err(Error::Mismatch("interrupt callee lacks final native body"));
        }
        if frame_layout.machine != machine {
            return Err(Error::Mismatch(
                "entry callee lacks its actual frame layout",
            ));
        }
        if protocol.machine != machine {
            return Err(Error::Mismatch(
                "entry callee lacks its planned frame effects",
            ));
        }

        let mut frame_floating_control = false;
        for restore in &frame_layout.unwind.restores {
            let view = model
                .view(restore.view)
                .ok_or(Error::Mismatch("entry frame names unknown register view"))?;
            for unit in view.units.iter().chain(&view.write_units) {
                let unit = model
                    .unit(*unit)
                    .ok_or(Error::Mismatch("entry frame names unknown register unit"))?;
                frame_floating_control |= unit.kind == RegisterUnitKind::FloatingControl;
            }
        }

        let mut generated_effects = protocol.effects.clone();
        let mut has_direct_call = false;
        let mut masked_refusal = None;
        let mut checked_inline = true;

        let mut footprint = LocalCpuFootprint::default();
        let mut opaque_control = false;
        let mut selected_cursor = selected.instructions_and_terminators();
        let mut lazy_roster: Option<SelectedInstructionRoster<'_>> = None;

        for row in machine_function.instructions() {
            let instruction = if let Some(roster) = &lazy_roster {
                roster
                    .instruction_or_terminator(row.instruction)
                    .ok_or(Error::Mismatch(
                        "physical instruction has no exact selected contract",
                    ))?
            } else {
                match selected_cursor.next() {
                    Some(inst) if inst.id == row.instruction => {
                        if let selected_instructions::SelectedInstructionKind::RegisterAccess {
                            operation,
                        } = inst.kind
                            && !terminal_privilege_exit(selected, inst)
                        {
                            match check_mask_operation(Preemption::Masked, operation) {
                                Ok(()) => (),
                                Err(Error::Unsupported(reason)) => {
                                    masked_refusal.get_or_insert(reason);
                                }
                                Err(error) => return Err(error),
                            }
                        }
                        inst
                    }
                    _ => {
                        checked_inline = false;
                        let roster = lazy_roster.get_or_insert_with(|| {
                            SelectedInstructionRoster::new(selected.blocks.iter())
                        });
                        roster
                            .instruction_or_terminator(row.instruction)
                            .ok_or(Error::Mismatch(
                                "physical instruction has no exact selected contract",
                            ))?
                    }
                }
            };
            if let Some(callee) = instruction
                .kind
                .call_target()
                .and_then(|target| target.machine())
            {
                let edge_index = direct_callees.len() as u32;
                direct_callees.push(callee);
                edge_order.push((false, edge_index));
                has_direct_call = true;
                continue;
            }
            let effects = &row.alternative.encoded;
            let record_row_effects = |footprint: &mut LocalCpuFootprint| -> Result<(), Error> {
                for ordinal in &effects.external_operand_reads {
                    let operand = row
                        .operand_footprint(*ordinal)
                        .ok_or(Error::Mismatch("physical effect has no exact operand"))?;
                    footprint.read_views.insert(operand.view.0);
                }
                for ordinal in &effects.external_operand_writes {
                    let operand = row
                        .operand_footprint(*ordinal)
                        .ok_or(Error::Mismatch("physical effect has no exact operand"))?;
                    footprint.write_views.insert(operand.view.0);
                }
                footprint.record_encoded_effects(
                    model.architecture,
                    row.alternative.key.family,
                    effects,
                )
            };
            if is_call(effects.control) {
                if matches!(
                    instruction.kind.call_target(),
                    Some(selected_instructions::SelectedCallTarget::Callable { .. })
                ) {
                    let call =
                        selected_instructions::calls::dynamic::call_record(selected, instruction)
                            .ok_or(Error::Mismatch(
                            "callable CPU footprint lost its selected call contract",
                        ))?;
                    let site_index = callable_sites.len() as u32;
                    callable_sites.push((call.owner, call.call.target));
                    edge_order.push((true, site_index));
                    record_row_effects(&mut footprint)?;
                    continue;
                }
                for ordinal in &effects.external_operand_reads {
                    if row.operand_footprint(*ordinal).is_none() {
                        return Err(Error::Mismatch("physical effect has no exact operand"));
                    }
                }
                for ordinal in &effects.external_operand_writes {
                    if row.operand_footprint(*ordinal).is_none() {
                        return Err(Error::Mismatch("physical effect has no exact operand"));
                    }
                }
                let call = selected
                    .normalized_foreign_calls
                    .iter()
                    .find(|call| call.instruction == row.instruction)
                    .ok_or(Error::Unsupported(
                        "interrupt indirect call lacks admitted provider state",
                    ))?;
                if !call.call.callbacks.is_empty() {
                    return Err(Error::Unsupported(
                        "interrupt provider callback closure has no retained state footprint",
                    ));
                }
                if call.call.binding.boundary_entry_plan.state.preemption != Preemption::Masked {
                    masked_refusal
                        .get_or_insert("opaque interrupt callee does not promise masked execution");
                }
                let ceiling = call
                    .call
                    .binding
                    .boundary_entry_plan
                    .state
                    .permitted_transitive_use;
                opaque_control |= !ceiling
                    .intersection(MachineStateSet::new([
                        MachineState::ControlState,
                        MachineState::ExtendedState,
                    ]))
                    .is_empty();
                footprint.add_states(ceiling, ceiling);
            }
            record_row_effects(&mut footprint)?;
            if matches!(
                row.alternative.key.family,
                MachineAlternativeFamily::ModelSpecificRead
                    | MachineAlternativeFamily::ModelSpecificWrite
            ) {
                if target.architecture != target::Architecture::X86_64 {
                    return Err(Error::Unsupported(
                        "MSR architectural state requires x86-64",
                    ));
                }
                let roster = lazy_roster
                    .get_or_insert_with(|| SelectedInstructionRoster::new(selected.blocks.iter()));
                let instruction =
                    roster
                        .body_instruction(row.instruction)
                        .ok_or(Error::Mismatch(
                            "MSR row has no function-local selected instruction",
                        ))?;
                let expected =
                    if row.alternative.key.family == MachineAlternativeFamily::ModelSpecificRead {
                        selected_instructions::RegisterOperation::ModelSpecificRead
                    } else {
                        selected_instructions::RegisterOperation::ModelSpecificWrite
                    };
                if instruction.kind
                    != (selected_instructions::SelectedInstructionKind::RegisterAccess {
                        operation: expected,
                    })
                {
                    return Err(Error::Mismatch("MSR row and selected operation disagree"));
                }
                let selector = installation_admission::selected::selected_constant_operand(
                    selected,
                    row.instruction,
                    0,
                )?
                .and_then(|value| u32::try_from(value).ok());
                let architectural =
                    target_x86_64::x86_64_model_specific_register_state(expected, selector)
                        .map_err(Error::Unsupported)?;
                footprint.add_states(
                    architectural.machine_state(),
                    architectural.clobbered_state(),
                );
            }
        }

        if has_direct_call {
            generated_effects = generated_effects.compose(&call_effects);
        }
        if !checked_inline || selected_cursor.next().is_some() {
            masked_refusal = None;
            direct_callees.clear();
            callable_sites.clear();
            edge_order.clear();
            for instruction in selected.instructions_and_terminators() {
                if let Some(call_target) = instruction.kind.call_target() {
                    if let Some(callee) = call_target.machine() {
                        let edge_index = direct_callees.len() as u32;
                        direct_callees.push(callee);
                        edge_order.push((false, edge_index));
                    } else if matches!(
                        call_target,
                        selected_instructions::SelectedCallTarget::Callable { .. }
                    ) && let Some(call) =
                        selected_instructions::calls::dynamic::call_record(selected, instruction)
                    {
                        let site_index = callable_sites.len() as u32;
                        callable_sites.push((call.owner, call.call.target));
                        edge_order.push((true, site_index));
                    }
                }
                if let selected_instructions::SelectedInstructionKind::RegisterAccess { operation } =
                    instruction.kind
                    && !terminal_privilege_exit(selected, instruction)
                {
                    match check_mask_operation(Preemption::Masked, operation) {
                        Ok(()) => (),
                        Err(Error::Unsupported(reason)) => {
                            masked_refusal.get_or_insert(reason);
                        }
                        Err(error) => return Err(error),
                    }
                }
            }
        }
        Ok(FunctionCpuSummary {
            footprint,
            generated_effects,
            frame_floating_control,
            opaque_control,
            masked_refusal,
        })
    })();
    StreamedFunctionCpuSummary {
        machine,
        direct_callees,
        callable_sites,
        edge_order,
        result: result.map_err(|error| error.to_string().into()),
    }
}

/// Merge streamed per-function CPU summaries for `entry` in exact deterministic DFS order.
pub fn merge_streamed_entry_cpu(
    summaries: &[StreamedFunctionCpuSummary],
    contracts: &selected_instructions::SelectedProgramContracts,
    model: &register_model::PhysicalRegisterModel,
    entry: MachineId,
) -> installation_admission::cpu::EntryCpu {
    let mut masked_refusal = None;
    let effects: Result<BodyCpuEffects, std::sync::Arc<str>> =
        (|| -> Result<BodyCpuEffects, std::sync::Arc<str>> {
            let callable_invocations = contracts
                .execution()
                .and_then(|facts| facts.callable_invocations_from(entry))
                .ok_or_else(|| {
                    std::sync::Arc::<str>::from(
                        Error::Mismatch("entry has no exact prepared callable invocation summary")
                            .to_string(),
                    )
                })?;
            if !summaries
                .windows(2)
                .all(|pair| pair[0].machine < pair[1].machine)
            {
                return Err(std::sync::Arc::<str>::from(
                    Error::Mismatch("streamed CPU summaries are not strictly sorted by machine")
                        .to_string(),
                ));
            }
            let find_index = |machine: MachineId| -> Option<usize> {
                if let Some(direct) = (machine.get() as usize).checked_sub(1)
                    && summaries
                        .get(direct)
                        .is_some_and(|row| row.machine == machine)
                {
                    return Some(direct);
                }
                summaries
                    .binary_search_by_key(&machine, |row| row.machine)
                    .ok()
            };
            let mut visited = arena::IdSet::<MachineId>::default();
            let mut pending = vec![entry];
            pending.extend(callable_invocations.roots.iter().copied());
            let mut merged_footprint = LocalCpuFootprint::default();
            let mut generated_effects = StateEffectsEvidence::new(
                RegisterSet::default(),
                RegisterSet::default(),
                MachineStateSet::empty(),
                MachineStateSet::empty(),
            );
            let mut frame_floating_control = false;
            let mut opaque_control = false;
            while let Some(machine) = pending.pop() {
                if !visited.insert(machine) {
                    continue;
                }
                let function_index = find_index(machine).ok_or_else(|| {
                    std::sync::Arc::<str>::from(
                        Error::Mismatch("interrupt callee lacks selected contract").to_string(),
                    )
                })?;
                let row = &summaries[function_index];
                let summary = row.result.as_ref().map_err(std::sync::Arc::clone)?;
                for &(is_callable, edge_index) in &row.edge_order {
                    if is_callable {
                        let (owner, ref target) = row.callable_sites[edge_index as usize];
                        if let Some(targets) = callable_cpu_targets(
                            contracts,
                            callable_invocations,
                            machine,
                            owner,
                            *target,
                        )
                        .map_err(|error| std::sync::Arc::<str>::from(error.to_string()))?
                        {
                            pending.extend(targets.iter().copied());
                        }
                    } else {
                        pending.push(row.direct_callees[edge_index as usize]);
                    }
                }
                merged_footprint.union_with(&summary.footprint);
                generated_effects = generated_effects.compose(&summary.generated_effects);
                frame_floating_control |= summary.frame_floating_control;
                opaque_control |= summary.opaque_control;
                if masked_refusal.is_none() {
                    masked_refusal = summary.masked_refusal;
                }
            }
            let footprint = merged_footprint
                .into_footprint(model)
                .map_err(|error| std::sync::Arc::<str>::from(error.to_string()))?;
            let effects = footprint
                .finish(model)
                .map_err(|error| std::sync::Arc::<str>::from(error.to_string()))?
                .with_generated_effects(generated_effects, frame_floating_control, opaque_control);
            Ok(effects)
        })();
    installation_admission::cpu::EntryCpu {
        entry,
        effects,
        masked_refusal,
    }
}

fn collect(
    source: &post_allocation_machine::PostAllocationMachineProgram,
    layout: &machine_code::TargetFrameLayoutPlan,
    protocols: &crate::frame_protocol::PlannedTargetFrameProtocols,
    entry: MachineId,
    masked_refusal: &mut Option<&'static str>,
) -> Result<BodyCpuEffects, Error> {
    let target = source.machine.target;
    let callable_invocations = source
        .contracts
        .execution()
        .and_then(|facts| facts.callable_invocations_from(entry))
        .ok_or(Error::Mismatch(
            "entry has no exact prepared callable invocation summary",
        ))?;
    let model = source.physical().model();
    let call_effects = planned_call_effects(target.architecture);

    let measure_function =
        |function_index: usize| -> (Vec<MachineId>, Result<FunctionCpuSummary, Error>) {
            let mut callees = Vec::new();
            let selected = &source.functions[function_index];
            let machine = selected.machine;
            let result = (|| -> Result<FunctionCpuSummary, Error> {
                let function = source
                    .machine
                    .functions()
                    .get(function_index)
                    .filter(|row| row.machine == machine)
                    .ok_or(Error::Mismatch("interrupt callee lacks final native body"))?;
                let frame_layout = layout
                    .functions
                    .get(function_index)
                    .filter(|frame| frame.machine == machine)
                    .ok_or(Error::Mismatch(
                        "entry callee lacks its actual frame layout",
                    ))?;
                let protocol = protocols
                    .functions()
                    .get(function_index)
                    .filter(|row| row.machine == machine)
                    .ok_or(Error::Mismatch(
                        "entry callee lacks its planned frame effects",
                    ))?;

                let mut frame_floating_control = false;
                for restore in &frame_layout.unwind.restores {
                    let view = model
                        .view(restore.view)
                        .ok_or(Error::Mismatch("entry frame names unknown register view"))?;
                    for unit in view.units.iter().chain(&view.write_units) {
                        let unit = model
                            .unit(*unit)
                            .ok_or(Error::Mismatch("entry frame names unknown register unit"))?;
                        frame_floating_control |= unit.kind == RegisterUnitKind::FloatingControl;
                    }
                }

                let mut generated_effects = protocol.effects.clone();
                let mut has_direct_call = false;
                let mut masked_refusal = None;
                let mut checked_inline = true;

                let mut footprint = LocalCpuFootprint::default();
                let mut opaque_control = false;
                let mut selected_cursor = selected.instructions_and_terminators();
                let mut lazy_roster: Option<SelectedInstructionRoster<'_>> = None;

                for row in function.instructions() {
                    let instruction = if let Some(roster) = &lazy_roster {
                        roster
                            .instruction_or_terminator(row.instruction)
                            .ok_or(Error::Mismatch(
                                "physical instruction has no exact selected contract",
                            ))?
                    } else {
                        match selected_cursor.next() {
                            Some(inst) if inst.id == row.instruction => {
                                if let SelectedInstructionKind::RegisterAccess { operation } =
                                    inst.kind
                                    && !terminal_privilege_exit(selected, inst)
                                {
                                    match check_mask_operation(Preemption::Masked, operation) {
                                        Ok(()) => (),
                                        Err(Error::Unsupported(reason)) => {
                                            masked_refusal.get_or_insert(reason);
                                        }
                                        Err(error) => return Err(error),
                                    }
                                }
                                inst
                            }
                            _ => {
                                checked_inline = false;
                                let roster = lazy_roster.get_or_insert_with(|| {
                                    SelectedInstructionRoster::new(selected.blocks.iter())
                                });
                                roster.instruction_or_terminator(row.instruction).ok_or(
                                    Error::Mismatch(
                                        "physical instruction has no exact selected contract",
                                    ),
                                )?
                            }
                        }
                    };
                    if let Some(callee) = instruction
                        .kind
                        .call_target()
                        .and_then(|target| target.machine())
                    {
                        callees.push(callee);
                        has_direct_call = true;
                        continue;
                    }
                    let effects = &row.alternative.encoded;
                    let record_row_effects =
                        |footprint: &mut LocalCpuFootprint| -> Result<(), Error> {
                            for ordinal in &effects.external_operand_reads {
                                let operand = row.operand_footprint(*ordinal).ok_or(
                                    Error::Mismatch("physical effect has no exact operand"),
                                )?;
                                footprint.read_views.insert(operand.view.0);
                            }
                            for ordinal in &effects.external_operand_writes {
                                let operand = row.operand_footprint(*ordinal).ok_or(
                                    Error::Mismatch("physical effect has no exact operand"),
                                )?;
                                footprint.write_views.insert(operand.view.0);
                            }
                            footprint.record_encoded_effects(
                                model.architecture,
                                row.alternative.key.family,
                                effects,
                            )
                        };
                    if is_call(effects.control) {
                        if matches!(
                            instruction.kind.call_target(),
                            Some(selected_instructions::SelectedCallTarget::Callable { .. })
                        ) {
                            let call = selected_instructions::calls::dynamic::call_record(
                                selected,
                                instruction,
                            )
                            .ok_or(Error::Mismatch(
                                "callable CPU footprint lost its selected call contract",
                            ))?;
                            if let Some(targets) = callable_cpu_targets(
                                &source.contracts,
                                callable_invocations,
                                machine,
                                call.owner,
                                call.call.target,
                            )? {
                                callees.extend(targets.iter().copied());
                            }
                            record_row_effects(&mut footprint)?;
                            continue;
                        }
                        for ordinal in &effects.external_operand_reads {
                            if row.operand_footprint(*ordinal).is_none() {
                                return Err(Error::Mismatch(
                                    "physical effect has no exact operand",
                                ));
                            }
                        }
                        for ordinal in &effects.external_operand_writes {
                            if row.operand_footprint(*ordinal).is_none() {
                                return Err(Error::Mismatch(
                                    "physical effect has no exact operand",
                                ));
                            }
                        }
                        let call = selected
                            .normalized_foreign_calls
                            .iter()
                            .find(|call| call.instruction == row.instruction)
                            .ok_or(Error::Unsupported(
                                "interrupt indirect call lacks admitted provider state",
                            ))?;
                        if !call.call.callbacks.is_empty() {
                            return Err(Error::Unsupported(
                                "interrupt provider callback closure has no retained state footprint",
                            ));
                        }
                        if call.call.binding.boundary_entry_plan.state.preemption
                            != Preemption::Masked
                        {
                            masked_refusal.get_or_insert(
                                "opaque interrupt callee does not promise masked execution",
                            );
                        }
                        let ceiling = call
                            .call
                            .binding
                            .boundary_entry_plan
                            .state
                            .permitted_transitive_use;
                        opaque_control |= !ceiling
                            .intersection(MachineStateSet::new([
                                MachineState::ControlState,
                                MachineState::ExtendedState,
                            ]))
                            .is_empty();
                        footprint.add_states(ceiling, ceiling);
                    }
                    record_row_effects(&mut footprint)?;
                    if matches!(
                        row.alternative.key.family,
                        MachineAlternativeFamily::ModelSpecificRead
                            | MachineAlternativeFamily::ModelSpecificWrite
                    ) {
                        if target.architecture != target::Architecture::X86_64 {
                            return Err(Error::Unsupported(
                                "MSR architectural state requires x86-64",
                            ));
                        }
                        let roster = lazy_roster.get_or_insert_with(|| {
                            SelectedInstructionRoster::new(selected.blocks.iter())
                        });
                        let instruction =
                            roster
                                .body_instruction(row.instruction)
                                .ok_or(Error::Mismatch(
                                    "MSR row has no function-local selected instruction",
                                ))?;
                        let expected = if row.alternative.key.family
                            == MachineAlternativeFamily::ModelSpecificRead
                        {
                            selected_instructions::RegisterOperation::ModelSpecificRead
                        } else {
                            selected_instructions::RegisterOperation::ModelSpecificWrite
                        };
                        if instruction.kind
                            != (selected_instructions::SelectedInstructionKind::RegisterAccess {
                                operation: expected,
                            })
                        {
                            return Err(Error::Mismatch("MSR row and selected operation disagree"));
                        }
                        let selector = installation_admission::selected::selected_constant_operand(
                            selected,
                            row.instruction,
                            0,
                        )?
                        .and_then(|value| u32::try_from(value).ok());
                        let architectural =
                            target_x86_64::x86_64_model_specific_register_state(expected, selector)
                                .map_err(Error::Unsupported)?;
                        footprint.add_states(
                            architectural.machine_state(),
                            architectural.clobbered_state(),
                        );
                    }
                }

                if has_direct_call {
                    generated_effects = generated_effects.compose(&call_effects);
                }
                if !checked_inline || selected_cursor.next().is_some() {
                    masked_refusal = None;
                    callees.clear();
                    for instruction in selected.instructions_and_terminators() {
                        if let Some(call_target) = instruction.kind.call_target() {
                            if let Some(callee) = call_target.machine() {
                                callees.push(callee);
                            } else if matches!(
                                call_target,
                                selected_instructions::SelectedCallTarget::Callable { .. }
                            ) && let Some(call) =
                                selected_instructions::calls::dynamic::call_record(
                                    selected,
                                    instruction,
                                )
                                && let Ok(Some(targets)) = callable_cpu_targets(
                                    &source.contracts,
                                    callable_invocations,
                                    machine,
                                    call.owner,
                                    call.call.target,
                                )
                            {
                                callees.extend(targets.iter().copied());
                            }
                        }
                        if let selected_instructions::SelectedInstructionKind::RegisterAccess {
                            operation,
                        } = instruction.kind
                            && !terminal_privilege_exit(selected, instruction)
                        {
                            match check_mask_operation(Preemption::Masked, operation) {
                                Ok(()) => (),
                                Err(Error::Unsupported(reason)) => {
                                    masked_refusal.get_or_insert(reason);
                                }
                                Err(error) => return Err(error),
                            }
                        }
                    }
                }
                Ok(FunctionCpuSummary {
                    footprint,
                    generated_effects,
                    frame_floating_control,
                    opaque_control,
                    masked_refusal,
                })
            })();
            // Keep exact DFS traversal order (`pending.pop()` visits pushed callees LIFO).
            (callees, result)
        };

    // Single sequential pass: measure per-function footprints AND collect direct/callable
    // call edges together instead of scanning every reachable instruction twice.
    // Errors are only observed when a function is reached during Phase 3's deterministic DFS merge.
    let function_count = source.functions.len();
    let mut measured: Vec<Option<(Vec<MachineId>, Result<FunctionCpuSummary, Error>)>> = (0
        ..function_count)
        .map(|function_index| Some(measure_function(function_index)))
        .collect();

    // Merge per-function summaries in exact deterministic DFS order.
    let mut visited = arena::IdSet::<MachineId>::default();
    let mut pending = vec![entry];
    pending.extend(callable_invocations.roots.iter().copied());
    let mut merged_footprint = LocalCpuFootprint::default();
    let mut generated_effects = StateEffectsEvidence::new(
        RegisterSet::default(),
        RegisterSet::default(),
        MachineStateSet::empty(),
        MachineStateSet::empty(),
    );
    let mut frame_floating_control = false;
    let mut opaque_control = false;
    while let Some(machine) = pending.pop() {
        if !visited.insert(machine) {
            continue;
        }
        let function_index = source
            .functions
            .function_index(machine)
            .ok_or(Error::Mismatch("interrupt callee lacks selected contract"))?;
        let (callees, summary) = measured[function_index]
            .take()
            .expect("unvisited reachable function must still hold its measured summary");
        let summary = summary?;
        pending.extend(callees);
        merged_footprint.union_with(&summary.footprint);
        generated_effects = generated_effects.compose(&summary.generated_effects);
        frame_floating_control |= summary.frame_floating_control;
        opaque_control |= summary.opaque_control;
        if masked_refusal.is_none() {
            *masked_refusal = summary.masked_refusal;
        }
    }

    let footprint = merged_footprint.into_footprint(model)?;
    let effects = footprint.finish(model)?.with_generated_effects(
        generated_effects,
        frame_floating_control,
        opaque_control,
    );
    Ok(effects)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn riscv64_and_alpha_planned_call_effects_are_empty() {
        let expected = StateEffectsEvidence::new(
            RegisterSet::default(),
            RegisterSet::default(),
            MachineStateSet::empty(),
            MachineStateSet::empty(),
        );
        for architecture in [target::Architecture::Riscv64, target::Architecture::Alpha] {
            assert_eq!(planned_call_effects(architecture), expected);
        }
    }
}
