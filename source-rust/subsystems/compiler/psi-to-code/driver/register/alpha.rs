//! Alpha uses the register pipeline and emits a raw tape after physical binding.
// Support module for `driver::register`: lowers a standalone Alpha program
// through `compile_body::stream_functions`, allocates scalar homes and
// callee-saved frames, and appends instructions to a raw `AlphaTape`.

use super::compile_body::{FunctionEmitter, checked_target, stream_functions};
use crate::driver::image::plan_callables::{NativeProgramPlanningRequest, plan_program};
use crate::driver::observations::{NativePipelineObservation, NativePipelineStage};
use crate::driver::{AdmittedRealization, Produced};
use crate::isa_alpha::{self, Instruction, SelectedFunction, Tape};
use allocation::ScalarHome;
use calling_conventions::{ALPHA_CALLEE_SAVED_REGISTERS, MachineRegister};
use diagnostics::Diagnostic;
use native_artifact::{
    AlphaTape, FinishedNativeImage, NativeImageProviders, TerminalRuntimeProvisions,
};
use published_object_verification::RetainedStageInputs;
use semantic_vocabulary::{MachineDescriptorId, MachineId};
use std::sync::Arc;
use terminal_codec::CanonicalTerminalArtifact;

pub(super) fn produce<'contract>(
    artifact: &Arc<CanonicalTerminalArtifact>,
    realization: AdmittedRealization<'contract>,
    planning: &NativeProgramPlanningRequest<'_, '_, 'contract>,
    observation: &NativePipelineObservation,
) -> Result<Produced, Vec<Diagnostic>> {
    let planned = plan_program(realization.admitted, planning, observation)?;
    let (root, placements, callbacks) = planned.bodies.into_parts();
    if placements != 0 || !callbacks.is_empty() {
        return Err(vec![Diagnostic::error(
            "Alpha cannot call native provider bodies",
        )]);
    }
    let bytes = lower(root, observation).map_err(|reason| vec![Diagnostic::error(reason)])?;
    let providers = NativeImageProviders::from_admission(
        planned.providers,
        planning.admission.providers.selected_provider_plans,
    )?;
    let tape = AlphaTape::from_emitted(Arc::clone(artifact), bytes, providers)
        .map_err(|reason| vec![Diagnostic::error(reason)])?;
    let runtime =
        realization.runtime_provisions.map(|plan| {
            TerminalRuntimeProvisions::from_plan(plan.map_adapters(|_| {
                Err("Alpha tapes cannot invoke native foreign adapters".to_owned())
            }))
        });
    let inputs = RetainedStageInputs::from_bodies(None, Vec::new()).map_err(|why| vec![why])?;
    Ok(Produced::Image(
        FinishedNativeImage::from_alpha(tape, runtime),
        inputs,
    ))
}

struct AlphaRange<'a> {
    descriptors: &'a [(MachineDescriptorId, MachineId)],
    code: Vec<Instruction>,
    scratch: isa_alpha::BindingScratch,
    uses_dispatch: bool,
    targets: Vec<MachineId>,
    defined: Vec<MachineId>,
}

impl FunctionEmitter for AlphaRange<'_> {
    type Selected = SelectedFunction;

    fn select(
        &mut self,
        source: &legalized_operations::LegalizedScalarFunction,
    ) -> Result<SelectedFunction, String> {
        let mut function = isa_alpha::select_with_descriptors(source, self.descriptors)?;
        self.defined.push(function.machine);
        self.uses_dispatch |= function.uses_indirect_dispatch;
        self.targets.append(&mut function.indirect_targets);
        Ok(function)
    }

    fn count(function: &SelectedFunction) -> u64 {
        function.instruction_count() as u64
    }

    fn optimize(function: &mut SelectedFunction) {
        function.optimize();
    }

    fn allocate(&mut self, function: SelectedFunction) -> Result<u64, String> {
        let start = self.code.len();
        allocate(function, &mut self.scratch, &mut self.code)?;
        Ok((self.code.len() - start) as u64)
    }

    fn encode(&mut self) -> Result<(), String> {
        // Tape compaction assigns shared constants after the ordered merge.
        Ok(())
    }
}

fn lower(
    target: target_lowering::TargetLoweringOutput,
    observation: &NativePipelineObservation,
) -> Result<Vec<u8>, String> {
    let (body, _retained) = checked_target(target)?;
    observation.enter(NativePipelineStage::InstructionSelection);
    let plan = body.execution_plan().plan();
    if !plan.installation_operations.is_empty() {
        return Err("Alpha cannot install interrupt handlers".into());
    }
    let _ = Tape::begin(plan)?;
    let entry_machine = plan.entry;
    let (selection, descriptors) = body.into_scalar_selection();
    let mut ranges = stream_functions(selection.plan, observation, || AlphaRange {
        descriptors: &descriptors,
        defined: Vec::new(),
        code: Vec::new(),
        scratch: Default::default(),
        uses_dispatch: false,
        targets: Vec::new(),
    })?;
    let mut indirect_targets = Vec::new();
    let mut uses_indirect_dispatch = false;
    for range in &mut ranges {
        uses_indirect_dispatch |= range.output.uses_dispatch;
        indirect_targets.append(&mut range.output.targets);
    }
    // Indirect calls dispatch through a single emitted jump table, so
    // every referenced target machine must be defined in this program.
    if !indirect_targets.is_empty() {
        if indirect_targets.len() > 1 {
            if !indirect_targets.is_sorted() {
                indirect_targets.sort_unstable();
            }
            indirect_targets.dedup();
        }
        let mut defined_machines: Vec<semantic_vocabulary::MachineId> = ranges
            .iter()
            .flat_map(|range| range.output.defined.iter().copied())
            .collect();
        if defined_machines.len() > 1 && !defined_machines.is_sorted() {
            defined_machines.sort_unstable();
        }
        for &target_machine in &indirect_targets {
            if defined_machines.binary_search(&target_machine).is_err() {
                return Err(format!(
                    "Alpha indirect callable target {target_machine:?} is not defined in this program"
                ));
            }
        }
    }
    let mut code = Vec::with_capacity(ranges.iter().map(|range| range.output.code.len()).sum());
    for range in ranges {
        if let Some(reason) = range.allocation_error.or(range.encoding_error) {
            return Err(reason);
        }
        code.extend(range.output.code);
    }

    if uses_indirect_dispatch {
        code.extend(isa_alpha::indirect_dispatch_code(&indirect_targets));
    }
    let used_helpers = isa_alpha::collect_used_helpers(&code);
    if used_helpers != 0 {
        code.extend(isa_alpha::runtime_helpers_code(used_helpers));
    }
    // Elide unconditional jumps targeting an immediately following label
    // (possibly across adjacent zero-width label markers).
    elide_fallthrough_jumps(&mut code);
    observation.enter(NativePipelineStage::SelectedFormEncoding);
    let (constant_inits, compacted) = Tape::compact_code(code);
    let mut tape = Tape::begin_entry_with_constants(entry_machine, &constant_inits)?;
    tape.append(&compacted)?;
    observation.enter(NativePipelineStage::ImageEmission);
    tape.finish()
}

fn elide_fallthrough_jumps(code: &mut Vec<Instruction>) {
    let instruction_count = code.len();
    let mut write = 0usize;
    for read in 0..instruction_count {
        let instruction = code[read];
        if let Instruction::Jump(target) = instruction {
            let mut lookahead = read + 1;
            let mut is_fallthrough = false;
            while let Some(Instruction::Label(label)) = code.get(lookahead).copied() {
                if label == target {
                    is_fallthrough = true;
                    break;
                }
                lookahead += 1;
            }
            if is_fallthrough {
                continue;
            }
        }
        code[write] = instruction;
        write += 1;
    }
    code.truncate(write);
}

fn allocate(
    function: SelectedFunction,
    scratch: &mut isa_alpha::BindingScratch,
    output: &mut Vec<Instruction>,
) -> Result<(), String> {
    let machine = function.machine;
    let locals = function.locals;
    let (code, blocks) = function.into_allocation_input();
    let homes = allocation::assign_scalar_homes(
        machine,
        &blocks,
        register_environment::validated_alpha_physical_register_model(),
    )?;
    let mut saved = Vec::new();
    let mut spills = 0;
    for &(_, home) in &homes {
        match home {
            ScalarHome::Spill(index) => spills = spills.max(index + 1),
            ScalarHome::Register(view) => {
                if let Some(MachineRegister::Alpha(number)) =
                    register_environment::alpha_register(view)
                    && ALPHA_CALLEE_SAVED_REGISTERS.contains(&number)
                {
                    saved.push(number);
                }
            }
        }
    }
    if saved.len() > 1 {
        if !saved.is_sorted() {
            saved.sort_unstable();
        }
        saved.dedup();
    }
    let frame = allocation::plan_scalar_frame(locals, spills, &saved)?;
    isa_alpha::bind_into(&code, &homes, &frame, scratch, output)
}

#[cfg(test)]
mod tests {
    use super::elide_fallthrough_jumps;
    use crate::isa_alpha::{Instruction, Label, Register};
    use semantic_vocabulary::MachineId;

    #[test]
    fn elide_fallthrough_jumps_drops_adjacent_jumps_and_keeps_non_fallthrough() {
        let machine = MachineId::new(1).unwrap();
        let l0 = Label::Local(machine, 0);
        let l1 = Label::Local(machine, 1);
        let l2 = Label::Local(machine, 2);
        let mut code = vec![
            Instruction::Jump(l1),
            Instruction::Label(l0),
            Instruction::Label(l1),
            Instruction::Jump(l0),
            Instruction::JumpZero(Register::Fixed(3), l2),
            Instruction::Label(l2),
            Instruction::Halt(Register::Fixed(0)),
        ];
        elide_fallthrough_jumps(&mut code);
        assert_eq!(
            code,
            vec![
                Instruction::Label(l0),
                Instruction::Label(l1),
                Instruction::Jump(l0),
                Instruction::JumpZero(Register::Fixed(3), l2),
                Instruction::Label(l2),
                Instruction::Halt(Register::Fixed(0)),
            ]
        );
    }
}
