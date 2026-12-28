//! Streamed flat POD `PSINWIT\0` lowering witness emitter for stage 12 (`encoding-and-layout`).
//!
//! Captures per-function `OpSpan`, `HomeEntry`, and `ObligationEntry` tables directly
//! from post-allocation machine plans, frame layouts, and finalized framed fragments
//! (one function at a time, zero extra IR copies, zero heap trees) and seals the
//! resulting flat POD buffer against the final object `.text` bytes.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

use calling_conventions::MachineRegister;
use machine_code::{
    FunctionAppliedFrameProtocol, FunctionFragment, FunctionFragmentControlProvenance,
    FunctionTargetFrameLayout, PlacedFunctionFragment,
};
use native_pcc_witness::{
    FUNCTION_FLAG_ADJACENT_TAIL_FALLTHROUGH, FUNCTION_FLAG_CHECKED_ASSEMBLY,
    FUNCTION_FLAG_CONTAINS_CALL, FunctionWitnessDescriptor, HOME_FLAG_BLOCK_PARAM,
    HOME_FLAG_ENTRY_PARAM, HOME_FLAG_OP_RESULT, HomeEntry, HomeKind,
    OBLIGATION_FLAG_DOMINATING_BRANCH, OBLIGATION_FLAG_INLINED, OP_SPAN_FLAG_BODY_OP,
    OP_SPAN_FLAG_CALL, OP_SPAN_FLAG_CONTROL, OP_SPAN_FLAG_EPILOGUE, OP_SPAN_FLAG_EXTERNAL_FIXUP,
    OP_SPAN_FLAG_PROLOGUE, OP_SPAN_FLAG_RETURN, OP_SPAN_FLAG_SPILL_OR_COPY, OP_SPAN_FLAG_TAIL_CALL,
    OP_SPAN_FLAG_TRAP, ObligationEntry, ObligationKind, OpSpan, WitnessAbi, WitnessArchitecture,
    WitnessBuilder, WitnessCodecError,
};
use post_allocation_machine::{PhysicalOperandFootprint, PostAllocationMachineFunction};
use register_model::{RegisterOperandAccess, RegisterViewId, ValidatedPhysicalRegisterModel};
use selected_instructions::{SelectedFunction, SelectedProgramContracts, VirtualRegisterOrigin};
use semantic_vocabulary::{MachineId, ObligationId, OperationId};
use std::sync::Arc;
use target::{Architecture, NativeTarget, ObjectFormat};
use terminal_psi::TerminalPsiIdentity;

pub(crate) struct StreamedFunctionWitness {
    pub(crate) machine: MachineId,
    pub(crate) code_byte_count: u32,
    pub(crate) prologue_len: u16,
    pub(crate) epilogue_count: u16,
    pub(crate) committed_frame_bytes: u32,
    pub(crate) red_zone_bytes: u16,
    pub(crate) stack_probe_touches: u16,
    pub(crate) callee_saved_gpr_mask: u32,
    pub(crate) callee_saved_vec_mask: u32,
    pub(crate) function_flags: u16,
    pub(crate) op_spans: Arc<[OpSpan]>,
    pub(crate) homes: Arc<[HomeEntry]>,
    pub(crate) obligations: Arc<[ObligationEntry]>,
}

/// One physical register operand of one emitted instruction span.
#[derive(Clone, Copy)]
struct OperandOccurrence {
    virtual_register: u32,
    home_kind: HomeKind,
    reg_or_slot: u16,
    span_offset: u32,
    span_end: u32,
    instruction: u32,
    is_def: bool,
}

/// A virtual register that names a non-inlined Psi scalar value of this machine.
#[derive(Clone, Copy)]
struct HomeOrigin {
    psi_value_id: u32,
    home_flags: u8,
    is_entry_param: bool,
    def_instruction: Option<u32>, // Defining selected instruction for operation results.
}

fn target_witness_arch_and_abi(target: NativeTarget) -> Option<(WitnessArchitecture, WitnessAbi)> {
    match (target.architecture, target.object_format) {
        (Architecture::X86_64, ObjectFormat::Coff) => {
            Some((WitnessArchitecture::X86_64, WitnessAbi::MicrosoftX64))
        }
        (Architecture::X86_64, ObjectFormat::Elf | ObjectFormat::MachO) => {
            Some((WitnessArchitecture::X86_64, WitnessAbi::SystemVAmd64))
        }
        (Architecture::Aarch64, ObjectFormat::MachO) => {
            Some((WitnessArchitecture::Aarch64, WitnessAbi::DarwinAapcs64))
        }
        (Architecture::Aarch64, ObjectFormat::Elf | ObjectFormat::Coff) => {
            Some((WitnessArchitecture::Aarch64, WitnessAbi::Aapcs64))
        }
        (
            Architecture::X86_64 | Architecture::Aarch64,
            ObjectFormat::WasmModule | ObjectFormat::WasmComponent | ObjectFormat::AlphaTape,
        )
        | (
            Architecture::Wasm32
            | Architecture::Wasm64
            | Architecture::Alpha
            | Architecture::Riscv64,
            _,
        ) => None,
    }
}

fn physical_view_to_home(
    architecture: Architecture,
    physical: &ValidatedPhysicalRegisterModel,
    view: RegisterViewId,
) -> Option<(HomeKind, u16)> {
    match architecture {
        Architecture::X86_64 => {
            if let Some(register) = target_x86_64::x86_64_machine_register(physical, view) {
                return machine_register_to_home(register);
            }
            if let Some(code) = target_x86_64::X86VectorBank::Ymm.encoding(physical, view) {
                return Some((HomeKind::Vector, u16::from(code)));
            }
            if let Some(code) = target_x86_64::X86VectorBank::Zmm.encoding(physical, view) {
                return Some((HomeKind::Vector, u16::from(code)));
            }
            None
        }
        Architecture::Aarch64 => {
            let register = target_aarch64::aarch64_machine_register(physical, view)?;
            machine_register_to_home(register)
        }
        Architecture::Alpha
        | Architecture::Riscv64
        | Architecture::Wasm32
        | Architecture::Wasm64 => None,
    }
}

fn machine_register_to_home(register: MachineRegister) -> Option<(HomeKind, u16)> {
    match register {
        MachineRegister::X86Rax => Some((HomeKind::Gpr, 0)),
        MachineRegister::X86Rcx => Some((HomeKind::Gpr, 1)),
        MachineRegister::X86Rdx => Some((HomeKind::Gpr, 2)),
        MachineRegister::X86Rbx => Some((HomeKind::Gpr, 3)),
        MachineRegister::X86Rsp => Some((HomeKind::Gpr, 4)),
        MachineRegister::X86Rbp => Some((HomeKind::Gpr, 5)),
        MachineRegister::X86Rsi => Some((HomeKind::Gpr, 6)),
        MachineRegister::X86Rdi => Some((HomeKind::Gpr, 7)),
        MachineRegister::X86R8 => Some((HomeKind::Gpr, 8)),
        MachineRegister::X86R9 => Some((HomeKind::Gpr, 9)),
        MachineRegister::X86R10 => Some((HomeKind::Gpr, 10)),
        MachineRegister::X86R11 => Some((HomeKind::Gpr, 11)),
        MachineRegister::X86R12 => Some((HomeKind::Gpr, 12)),
        MachineRegister::X86R13 => Some((HomeKind::Gpr, 13)),
        MachineRegister::X86R14 => Some((HomeKind::Gpr, 14)),
        MachineRegister::X86R15 => Some((HomeKind::Gpr, 15)),
        MachineRegister::X86Xmm(code) => Some((HomeKind::Vector, u16::from(code))),
        MachineRegister::Aarch64X(code) => Some((HomeKind::Gpr, u16::from(code))),
        MachineRegister::Aarch64V(code) => Some((HomeKind::Vector, u16::from(code))),
        MachineRegister::Alpha(_) | MachineRegister::RiscvX(_) | MachineRegister::RiscvF(_) => None,
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn capture_function_witness(
    selected: &SelectedFunction,
    contracts: &SelectedProgramContracts,
    machine_function: PostAllocationMachineFunction<'_>,
    frame_layout: Option<&FunctionTargetFrameLayout>,
    physical: &ValidatedPhysicalRegisterModel,
    fragment: &FunctionFragment,
    applied_frame: &FunctionAppliedFrameProtocol,
    is_checked_assembly: bool,
    architecture: Architecture,
    peephole_rewritten: &[bool],
) -> StreamedFunctionWitness {
    let code_byte_count = fragment.byte_count as u32;
    let prologue_len = applied_frame.prologue_byte_count as u16;
    let mut epilogue_count = 0u16;

    let mut committed_frame_bytes = 0u32;
    let mut red_zone_bytes = 0u16;
    let mut stack_probe_touches = 0u16;
    let mut callee_saved_gpr_mask = 0u32;
    let mut callee_saved_vec_mask = 0u32;
    let mut function_flags = 0u16;
    if is_checked_assembly {
        function_flags |= FUNCTION_FLAG_CHECKED_ASSEMBLY;
    }

    if let Some(layout) = frame_layout {
        committed_frame_bytes = layout.unwind.released_bytes as u32;
        red_zone_bytes = layout.red_zone_resident_bytes as u16;
        stack_probe_touches = layout.stack_probe.touches as u16;
        if layout.contains_call {
            function_flags |= FUNCTION_FLAG_CONTAINS_CALL;
        }
        for restore in &layout.unwind.restores {
            if let Some((kind, code)) = physical_view_to_home(architecture, physical, restore.view)
            {
                match kind {
                    HomeKind::Gpr if code < 32 => callee_saved_gpr_mask |= 1u32 << code,
                    HomeKind::Vector if code < 32 => callee_saved_vec_mask |= 1u32 << code,
                    HomeKind::Gpr
                    | HomeKind::Vector
                    | HomeKind::StackSlotBytes
                    | HomeKind::StackSlotScaled8
                    | HomeKind::ConstantFolded => {}
                }
            }
        }
    }

    // 1. Collect exact OpSpans covering prologue, body instructions, and epilogues.
    let mut raw_spans = Vec::with_capacity(
        fragment
            .blocks
            .iter()
            .map(|block| block.instructions.len())
            .sum::<usize>()
            + applied_frame.epilogues.len()
            + 1,
    );
    if applied_frame.prologue_byte_count > 0 {
        raw_spans.push(OpSpan {
            psi_op_id: 0,
            code_offset: applied_frame.prologue_function_offset as u32,
            code_len: u32::from(prologue_len),
            flags: OP_SPAN_FLAG_PROLOGUE,
        });
    }
    for epilogue in &applied_frame.epilogues {
        if epilogue.byte_count > 0 {
            epilogue_count = epilogue_count.saturating_add(1);
            raw_spans.push(OpSpan {
                psi_op_id: 0,
                code_offset: epilogue.function_offset as u32,
                code_len: u32::try_from(epilogue.byte_count).unwrap_or(u32::MAX),
                flags: OP_SPAN_FLAG_EPILOGUE,
            });
        }
    }

    // Build flat lookup from SelectedInstructionId -> (block_index, is_inlined, operand vregs).
    let max_insn_id = selected
        .blocks
        .iter()
        .flat_map(|block| {
            block.instructions.iter().chain(std::iter::once(
                selected_instructions::terminator_instruction(&block.terminator),
            ))
        })
        .map(|instruction| instruction.id.0 as usize)
        .max()
        .map_or(0, |max_id| max_id + 1);
    let mut insn_block_and_pos: Vec<(u32, u32)> = vec![(u32::MAX, u32::MAX); max_insn_id];
    for (block_idx, block) in selected.blocks.iter().enumerate() {
        for (pos, instruction) in block
            .instructions
            .iter()
            .chain(std::iter::once(
                selected_instructions::terminator_instruction(&block.terminator),
            ))
            .enumerate()
        {
            let slot = instruction.id.0 as usize;
            if slot < max_insn_id {
                insn_block_and_pos[slot] = (block_idx as u32, pos as u32);
            }
        }
    }

    // Build flat SelectedInstructionId -> post-allocation physical operand footprints.
    let mut insn_operands: Vec<&[PhysicalOperandFootprint]> = vec![&[]; max_insn_id];
    for block in &machine_function.blocks {
        for instruction in &block.instructions {
            let slot = instruction.instruction.0 as usize;
            if slot < max_insn_id {
                insn_operands[slot] = instruction.operands;
            }
        }
    }
    // One row per physical operand occurrence emitted in final framed coordinates.
    let mut occurrences: Vec<OperandOccurrence> = Vec::new();

    let mut obligations: Vec<ObligationEntry> = Vec::new();

    for block in &fragment.blocks {
        for span in &block.instructions {
            let span_offset = span.offset as u32;
            let span_len = u32::try_from(span.bytes.len()).unwrap_or(u32::MAX);
            let span_end = span_offset.saturating_add(span_len);

            // Record every physical register operand occurrence of this emitted span.
            // Spans rewritten by post-alloc peephole (e.g. load folding into a memory
            // operand) no longer carry their pre-peephole physical register footprints.
            let was_peephole_rewritten = peephole_rewritten
                .get(span.instruction.0 as usize)
                .copied()
                .unwrap_or(false);
            if span_len > 0
                && !was_peephole_rewritten
                && let Some(operands) = insn_operands.get(span.instruction.0 as usize)
            {
                for operand in operands.iter() {
                    let Some((home_kind, reg_or_slot)) =
                        physical_view_to_home(architecture, physical, operand.view)
                    else {
                        continue;
                    };
                    let is_def = match operand.access {
                        RegisterOperandAccess::Use => false,
                        RegisterOperandAccess::Def | RegisterOperandAccess::UseDef => true,
                    };
                    occurrences.push(OperandOccurrence {
                        virtual_register: operand.virtual_register.0,
                        home_kind,
                        reg_or_slot,
                        span_offset,
                        span_end,
                        instruction: span.instruction.0,
                        is_def,
                    });
                }
            }

            let (is_inlined, psi_op_id) = resolve_span_operation(
                selected.machine,
                contracts,
                span.provenance.operations.first().copied(),
                span.provenance.inlined_machine(),
            );

            if span.bytes.is_empty() {
                let is_elided_tail = matches!(
                    span.control,
                    FunctionFragmentControlProvenance::TailCall { .. }
                ) && span
                    .internal_machine_fixup
                    .as_deref()
                    .is_some_and(|fixup| fixup.patch_byte_width == 0);
                if is_elided_tail {
                    function_flags |= FUNCTION_FLAG_ADJACENT_TAIL_FALLTHROUGH;
                    raw_spans.push(OpSpan {
                        psi_op_id,
                        code_offset: span_offset,
                        code_len: 0,
                        flags: OP_SPAN_FLAG_TAIL_CALL,
                    });
                }
                continue;
            }

            let mut flags = 0u16;
            if psi_op_id != 0 {
                flags |= OP_SPAN_FLAG_BODY_OP;
            }
            match span.control {
                FunctionFragmentControlProvenance::Return { .. } => {
                    flags |= OP_SPAN_FLAG_RETURN;
                }
                FunctionFragmentControlProvenance::TailCall { .. } => {
                    flags |= OP_SPAN_FLAG_TAIL_CALL;
                }
                FunctionFragmentControlProvenance::InternalCall { .. }
                | FunctionFragmentControlProvenance::NormalizedForeignCall { .. } => {
                    flags |= OP_SPAN_FLAG_CALL;
                }
                FunctionFragmentControlProvenance::OperationTrap { .. }
                | FunctionFragmentControlProvenance::Crash { .. }
                | FunctionFragmentControlProvenance::EliminateEmpty { .. } => {
                    flags |= OP_SPAN_FLAG_TRAP;
                }
                FunctionFragmentControlProvenance::Jump { .. }
                | FunctionFragmentControlProvenance::ConditionalBranch { .. }
                | FunctionFragmentControlProvenance::PrivilegeExit { .. }
                | FunctionFragmentControlProvenance::HostedExitProcess { .. } => {
                    flags |= OP_SPAN_FLAG_CONTROL;
                }
                FunctionFragmentControlProvenance::None => {}
            }
            if span.normalized_foreign_call_fixup.is_some() || span.image_address_fixup.is_some() {
                flags |= OP_SPAN_FLAG_EXTERNAL_FIXUP;
            }
            if flags == 0 {
                flags = OP_SPAN_FLAG_SPILL_OR_COPY;
            }

            raw_spans.push(OpSpan {
                psi_op_id,
                code_offset: span_offset,
                code_len: span_len,
                flags,
            });

            // Record hardware traps inside this instruction span.
            let first_obl = if is_inlined {
                0
            } else {
                span.provenance
                    .obligations
                    .first()
                    .and_then(|id| u32::try_from(id.get()).ok())
                    .unwrap_or(0)
            };
            collect_span_traps(
                architecture,
                span.bytes.as_slice(),
                span_offset,
                first_obl,
                psi_op_id,
                &mut obligations,
            );

            // Record static `.psi` obligation entries for non-inlined and inlined provenance.
            for obligation in &span.provenance.obligations {
                let (owner_machine, resolved_obligation) = resolve_span_obligation(
                    selected.machine,
                    contracts,
                    &span.provenance.operations,
                    span.provenance.inlined_machine(),
                    *obligation,
                );
                if owner_machine == selected.machine {
                    if let Ok(obl_u32) = u32::try_from(resolved_obligation.get()) {
                        obligations.push(ObligationEntry {
                            obligation_id: obl_u32,
                            kind: ObligationKind::CheckedPsiStaticDischarge,
                            flags: 0,
                            owner_machine_id: 0,
                            cert_or_trap_offset: u32::MAX,
                            psi_op_id,
                        });
                    }
                } else if let (Ok(owner_u32), Ok(obl_u32)) = (
                    u32::try_from(owner_machine.get()),
                    u32::try_from(resolved_obligation.get()),
                ) {
                    obligations.push(ObligationEntry {
                        obligation_id: obl_u32,
                        kind: ObligationKind::CheckedPsiStaticDischarge,
                        flags: OBLIGATION_FLAG_INLINED,
                        owner_machine_id: owner_u32,
                        cert_or_trap_offset: u32::MAX,
                        psi_op_id: 0,
                    });
                }
            }
            for &(inlined_machine, obligation) in span.provenance.inlined_obligations() {
                let (owner_machine, resolved_obligation) = resolve_span_obligation(
                    selected.machine,
                    contracts,
                    &span.provenance.operations,
                    Some(inlined_machine),
                    obligation,
                );
                if owner_machine == selected.machine {
                    if let Ok(obl_u32) = u32::try_from(resolved_obligation.get()) {
                        obligations.push(ObligationEntry {
                            obligation_id: obl_u32,
                            kind: ObligationKind::CheckedPsiStaticDischarge,
                            flags: 0,
                            owner_machine_id: 0,
                            cert_or_trap_offset: u32::MAX,
                            psi_op_id,
                        });
                    }
                } else if let (Ok(owner_u32), Ok(obl_u32)) = (
                    u32::try_from(owner_machine.get()),
                    u32::try_from(resolved_obligation.get()),
                ) {
                    obligations.push(ObligationEntry {
                        obligation_id: obl_u32,
                        kind: ObligationKind::CheckedPsiStaticDischarge,
                        flags: OBLIGATION_FLAG_INLINED,
                        owner_machine_id: owner_u32,
                        cert_or_trap_offset: u32::MAX,
                        psi_op_id: 0,
                    });
                }
            }
        }
    }

    // Sort and ensure contiguous coverage of [0..code_byte_count].
    raw_spans.sort_unstable_by_key(|span| (span.code_offset, span.code_len));
    let mut op_spans = Vec::with_capacity(raw_spans.len());
    let mut cursor = 0u32;
    for span in raw_spans {
        if span.code_offset > cursor {
            let gap = span.code_offset - cursor;
            op_spans.push(OpSpan {
                psi_op_id: 0,
                code_offset: cursor,
                code_len: gap,
                flags: OP_SPAN_FLAG_CONTROL,
            });
            cursor = span.code_offset;
        }
        if span.code_offset == cursor {
            cursor = cursor.saturating_add(span.code_len);
            op_spans.push(span);
        }
    }
    if cursor < code_byte_count {
        op_spans.push(OpSpan {
            psi_op_id: 0,
            code_offset: cursor,
            code_len: code_byte_count - cursor,
            flags: OP_SPAN_FLAG_CONTROL,
        });
    }

    // 2. Build HomeMap rows for Psi scalar values: one row per maximal run of
    //    physical operand occurrences that keep the same register home.
    let vreg_count = selected
        .virtual_registers
        .iter()
        .map(|vreg| vreg.id.0 as usize)
        .max()
        .map_or(0, |max_id| max_id + 1);
    let mut eligible: Vec<Option<HomeOrigin>> = vec![None; vreg_count];
    for vreg in &selected.virtual_registers {
        if !vreg.has_psi_definition() {
            continue;
        }
        if let Some(def_block) = vreg.definition_block()
            && contracts
                .resolve_inlined_block(selected.machine, def_block)
                .0
                != selected.machine
        {
            continue;
        }
        let slot = vreg.id.0 as usize;
        let origin_info = match vreg.origin {
            VirtualRegisterOrigin::EntryParameter { source_value, .. } => {
                Some((source_value, HOME_FLAG_ENTRY_PARAM, true, None))
            }
            VirtualRegisterOrigin::BlockParameter {
                source_value,
                block,
                ..
            } => {
                let Some(sel_block) = selected.block(block) else {
                    continue;
                };
                if contracts
                    .resolve_inlined_block(selected.machine, sel_block.source_block())
                    .0
                    != selected.machine
                {
                    continue;
                }
                let block_inlined =
                    selected_instructions::terminator_instruction(&sel_block.terminator)
                        .provenance
                        .inlined_machine()
                        .is_some()
                        || sel_block
                            .instructions
                            .iter()
                            .any(|instruction| instruction.provenance.inlined_machine().is_some());
                if block_inlined {
                    None
                } else {
                    Some((source_value, HOME_FLAG_BLOCK_PARAM, false, None))
                }
            }
            VirtualRegisterOrigin::InstructionResult {
                instruction,
                source_value,
            } => {
                let live_non_inlined = match insn_block_and_pos.get(instruction.0 as usize) {
                    Some(&(block_idx, pos)) if block_idx != u32::MAX => {
                        match selected.blocks.get(block_idx as usize) {
                            Some(sel_block) => {
                                let sel_insn = if (pos as usize) < sel_block.instructions.len() {
                                    &sel_block.instructions[pos as usize]
                                } else {
                                    selected_instructions::terminator_instruction(
                                        &sel_block.terminator,
                                    )
                                };
                                let has_inlined_op =
                                    sel_insn.provenance.operations.iter().any(|op_id| {
                                        contracts
                                            .resolve_inlined_operation(selected.machine, *op_id)
                                            .0
                                            != selected.machine
                                    });
                                sel_insn.provenance.inlined_machine().is_none()
                                    && !sel_insn.provenance.operations.is_empty()
                                    && !has_inlined_op
                                    && sel_insn.provenance.values.contains(&source_value)
                            }
                            None => false,
                        }
                    }
                    Some(_) | None => false,
                };
                if live_non_inlined {
                    Some((
                        source_value,
                        HOME_FLAG_OP_RESULT,
                        false,
                        Some(instruction.0),
                    ))
                } else {
                    None
                }
            }
            VirtualRegisterOrigin::ActivationOwner
            | VirtualRegisterOrigin::InstructionScratch { .. }
            | VirtualRegisterOrigin::StructuralObservation { .. }
            | VirtualRegisterOrigin::ScalarAbiAddress { .. }
            | VirtualRegisterOrigin::SpillAddress { .. }
            | VirtualRegisterOrigin::StructuralParameter { .. }
            | VirtualRegisterOrigin::AbiTransport { .. } => None,
        };
        let Some((source_value, home_flags, is_entry_param, def_instruction)) = origin_info else {
            continue;
        };
        // Values created by inlining rename another machine's value; they carry no
        // Psi identity in this machine.
        if contracts
            .resolve_inlined_value(selected.machine, source_value)
            .0
            != selected.machine
        {
            continue;
        }
        let Ok(psi_value_id) = u32::try_from(source_value.get()) else {
            continue;
        };
        if slot < vreg_count {
            eligible[slot] = Some(HomeOrigin {
                psi_value_id,
                home_flags,
                is_entry_param,
                def_instruction,
            });
        }
    }
    occurrences.sort_unstable_by_key(|occurrence| {
        (
            occurrence.virtual_register,
            occurrence.span_offset,
            occurrence.span_end,
        )
    });
    let mut homes: Vec<HomeEntry> = Vec::with_capacity(occurrences.len());
    let mut run_start = 0usize;
    while run_start < occurrences.len() {
        let first = occurrences[run_start];
        let mut run_end = run_start + 1;
        while run_end < occurrences.len()
            && occurrences[run_end].virtual_register == first.virtual_register
            && occurrences[run_end].home_kind == first.home_kind
            && occurrences[run_end].reg_or_slot == first.reg_or_slot
        {
            run_end += 1;
        }
        let is_first_run_of_register =
            run_start == 0 || occurrences[run_start - 1].virtual_register != first.virtual_register;
        if let Some(Some(origin)) = eligible.get(first.virtual_register as usize) {
            let mut live_start = first.span_offset;
            let live_end = occurrences[run_start..run_end]
                .iter()
                .map(|occurrence| occurrence.span_end)
                .max()
                .unwrap_or(first.span_end);
            // Only the run opened by the defining write carries the definition flag,
            // so the verifier can check that exact span writes the home register.
            let home_flags = if !is_first_run_of_register {
                0
            } else if origin.home_flags == HOME_FLAG_OP_RESULT {
                if first.is_def && origin.def_instruction == Some(first.instruction) {
                    HOME_FLAG_OP_RESULT
                } else {
                    0
                }
            } else {
                origin.home_flags
            };
            if origin.is_entry_param && is_first_run_of_register {
                live_start = live_start.min(u32::from(prologue_len));
            }
            if live_start <= live_end && live_end <= code_byte_count {
                homes.push(HomeEntry {
                    psi_value_id: origin.psi_value_id,
                    home_kind: first.home_kind,
                    home_flags,
                    reg_or_slot: first.reg_or_slot,
                    live_start,
                    live_end,
                });
            }
        }
        run_start = run_end;
    }
    homes.sort_unstable_by_key(|entry| {
        (
            entry.psi_value_id,
            entry.live_start,
            entry.live_end,
            entry.home_kind.as_u8(),
            entry.reg_or_slot,
        )
    });
    homes.dedup();

    obligations.sort_unstable_by_key(|entry| {
        (
            entry.owner_machine_id,
            entry.obligation_id,
            entry.kind.as_u8(),
            entry.cert_or_trap_offset,
            entry.psi_op_id,
        )
    });
    obligations.dedup();

    StreamedFunctionWitness {
        machine: fragment.machine,
        code_byte_count,
        prologue_len,
        epilogue_count,
        committed_frame_bytes,
        red_zone_bytes,
        stack_probe_touches,
        callee_saved_gpr_mask,
        callee_saved_vec_mask,
        function_flags,
        op_spans: Arc::from(op_spans),
        homes: Arc::from(homes),
        obligations: Arc::from(obligations),
    }
}

// Inlining can materialize a new operation on behalf of a caller's call.
// Even a local operation must use its original ID in the sealed Psi machine.
fn resolve_span_operation(
    machine: MachineId,
    contracts: &SelectedProgramContracts,
    operation: Option<OperationId>,
    inlined_hint: Option<MachineId>,
) -> (bool, u32) {
    let origin = operation.map(|id| contracts.resolve_inlined_operation(machine, id));
    match (inlined_hint, origin) {
        (Some(_), _) => (true, 0),
        (None, Some((owner, _))) if owner != machine => (true, 0),
        (None, Some((_, id))) => (false, u32::try_from(id.get()).unwrap_or(0)),
        (None, None) => (false, 0),
    }
}

/// Resolves an obligation attached to an emitted instruction span back to its
/// true owning `(MachineId, ObligationId)` in the checked `.psi` module.
fn resolve_span_obligation(
    machine: MachineId,
    contracts: &SelectedProgramContracts,
    span_operations: &[OperationId],
    inlined_hint: Option<MachineId>,
    obligation: ObligationId,
) -> (MachineId, ObligationId) {
    if let Some(origins) = contracts.inlined_origins_for(machine) {
        let obligation_rows = origins.obligations();
        if !obligation_rows.is_empty() {
            for &op_id in span_operations {
                if let Ok(index) = obligation_rows
                    .binary_search_by_key(&(op_id, obligation), |row| {
                        (row.operation, row.obligation)
                    })
                {
                    let row = obligation_rows[index];
                    return (row.origin_machine, row.origin_obligation);
                }
            }
            // Fresh obligation IDs synthesized when remapping caller arguments into
            // an inlined callee are unique per machine; fall back to matching by
            // obligation ID when fusion or elision dropped the original op handle.
            let mut matched: Option<(MachineId, ObligationId)> = None;
            let mut ambiguous = false;
            for row in obligation_rows {
                if row.obligation == obligation {
                    let candidate = (row.origin_machine, row.origin_obligation);
                    match matched {
                        None => matched = Some(candidate),
                        Some(existing) if existing == candidate => {}
                        Some(_) => {
                            ambiguous = true;
                            break;
                        }
                    }
                }
            }
            if !ambiguous && let Some(resolved) = matched {
                return resolved;
            }
        }
    }
    // An inlined operation can carry a caller's obligation after fusion.
    // Only obligation provenance or an explicit inline hint changes its owner.
    (inlined_hint.unwrap_or(machine), obligation)
}

/// Whether the bytes immediately preceding an x86-64 `ud2` at `trap_position`
/// inside one span form a `jcc` that skips exactly that 2-byte trap.
fn x86_trap_is_branch_guarded(bytes: &[u8], trap_position: usize) -> bool {
    let short_guard = trap_position >= 2
        && (0x70..=0x7f).contains(&bytes[trap_position - 2])
        && bytes[trap_position - 1] == 0x02;
    let near_guard = trap_position >= 6
        && bytes[trap_position - 6] == 0x0f
        && (0x80..=0x8f).contains(&bytes[trap_position - 5])
        && bytes[trap_position - 4..trap_position] == 2i32.to_le_bytes();
    short_guard || near_guard
}

/// Whether the AArch64 word immediately preceding a `brk` at `word_offset`
/// inside one span is a conditional branch (`b.cond`, `cbz`/`cbnz`, `tbz`/`tbnz`).
fn aarch64_trap_is_branch_guarded(bytes: &[u8], word_offset: usize) -> bool {
    if word_offset < 4 {
        return false;
    }
    let previous = u32::from_le_bytes([
        bytes[word_offset - 4],
        bytes[word_offset - 3],
        bytes[word_offset - 2],
        bytes[word_offset - 1],
    ]);
    (previous & 0xff00_0010) == 0x5400_0000
        || (previous & 0x7e00_0000) == 0x3400_0000
        || (previous & 0x7e00_0000) == 0x3600_0000
}

fn collect_span_traps(
    architecture: Architecture,
    bytes: &[u8],
    span_offset: u32,
    obligation_id: u32,
    psi_op_id: u32,
    out: &mut Vec<ObligationEntry>,
) {
    match architecture {
        Architecture::X86_64 => {
            if bytes.len() >= 2 && bytes.ends_with(&[0x0f, 0x0b]) {
                let trap_position = bytes.len() - 2;
                out.push(ObligationEntry {
                    obligation_id,
                    kind: ObligationKind::HardwareTrap,
                    flags: if x86_trap_is_branch_guarded(bytes, trap_position) {
                        OBLIGATION_FLAG_DOMINATING_BRANCH
                    } else {
                        0
                    },
                    owner_machine_id: 0,
                    cert_or_trap_offset: span_offset + trap_position as u32,
                    psi_op_id,
                });
            } else if bytes.len() >= 4 {
                // Multi-branch trapping templates emit `jcc +2; ud2` (`0x70..=0x7f, 0x02, 0x0f, 0x0b`).
                let mut offset = 0usize;
                while offset + 4 <= bytes.len() {
                    if (0x70..=0x7f).contains(&bytes[offset])
                        && bytes[offset + 1] == 0x02
                        && bytes[offset + 2] == 0x0f
                        && bytes[offset + 3] == 0x0b
                    {
                        out.push(ObligationEntry {
                            obligation_id,
                            kind: ObligationKind::HardwareTrap,
                            flags: OBLIGATION_FLAG_DOMINATING_BRANCH,
                            owner_machine_id: 0,
                            cert_or_trap_offset: span_offset + offset as u32 + 2,
                            psi_op_id,
                        });
                        offset += 4;
                    } else {
                        offset += 1;
                    }
                }
            }
        }
        Architecture::Aarch64 => {
            let mut word_offset = 0usize;
            while word_offset + 4 <= bytes.len() {
                let word = u32::from_le_bytes([
                    bytes[word_offset],
                    bytes[word_offset + 1],
                    bytes[word_offset + 2],
                    bytes[word_offset + 3],
                ]);
                if (word & 0xffe0_001f) == 0xd420_0000 {
                    out.push(ObligationEntry {
                        obligation_id,
                        kind: ObligationKind::HardwareTrap,
                        flags: if aarch64_trap_is_branch_guarded(bytes, word_offset) {
                            OBLIGATION_FLAG_DOMINATING_BRANCH
                        } else {
                            0
                        },
                        owner_machine_id: 0,
                        cert_or_trap_offset: span_offset + word_offset as u32,
                        psi_op_id,
                    });
                }
                word_offset += 4;
            }
        }
        Architecture::Alpha
        | Architecture::Riscv64
        | Architecture::Wasm32
        | Architecture::Wasm64 => {}
    }
}

/// Seals all streamed per-function witnesses into one flat POD `PSINWIT\0` blob
/// bound to the exact final placed `.text` section bytes and `.psi` identity.
pub(crate) fn finalize_witness(
    psi: TerminalPsiIdentity,
    target: NativeTarget,
    text_bytes: &[u8],
    placed_functions: &[PlacedFunctionFragment],
    streamed: &[StreamedFunctionWitness],
) -> Result<Arc<[u8]>, WitnessCodecError> {
    let Some((arch, abi)) = target_witness_arch_and_abi(target) else {
        return Err(WitnessCodecError::UnknownArchitecture(0));
    };
    let mut builder = WitnessBuilder::new(
        arch,
        abi,
        psi.vocabulary_marker.get(),
        *psi.program_fingerprint.as_bytes(),
    )?;
    builder.reserve_functions(placed_functions.len());

    // Streamed witnesses are produced in the same order as placed_functions.
    // Match by index first in O(1), with linear fallback if reordered.
    for (index, placed) in placed_functions.iter().enumerate() {
        let witness = if streamed
            .get(index)
            .is_some_and(|candidate| candidate.machine == placed.machine)
        {
            &streamed[index]
        } else {
            streamed
                .iter()
                .find(|candidate| candidate.machine == placed.machine)
                .ok_or(WitnessCodecError::TableRangeMismatch)?
        };
        if u64::from(witness.code_byte_count) > placed.byte_count {
            return Err(WitnessCodecError::TableRangeMismatch);
        }
        let descriptor = FunctionWitnessDescriptor {
            machine_id: placed.machine.get(),
            section_offset: u32::try_from(placed.section_offset)
                .map_err(|_| WitnessCodecError::CountOverflow)?,
            code_byte_count: witness.code_byte_count,
            prologue_len: witness.prologue_len,
            epilogue_count: witness.epilogue_count,
            committed_frame_bytes: witness.committed_frame_bytes,
            red_zone_bytes: witness.red_zone_bytes,
            stack_probe_touches: witness.stack_probe_touches,
            callee_saved_gpr_mask: witness.callee_saved_gpr_mask,
            callee_saved_vec_mask: witness.callee_saved_vec_mask,
            function_flags: witness.function_flags,
        };
        builder.push_function(
            descriptor,
            &witness.op_spans,
            &witness.homes,
            &witness.obligations,
        )?;
    }

    builder.finish(text_bytes).map(Arc::from)
}

#[test]
fn inlined_operation_does_not_own_caller_obligations() {
    use operation_operands::place_facts::{
        InlinedObligationOrigin, InlinedOperationOrigin, InlinedProvenanceOrigins,
    };
    let caller = MachineId::new(1).unwrap();
    let callee = MachineId::new(2).unwrap();
    let operation = OperationId::new(71).unwrap();
    let origin_operation = OperationId::new(3).unwrap();
    let copy = OperationId::new(72).unwrap();
    let call = OperationId::new(12).unwrap();
    let local = ObligationId::new(5).unwrap();
    let renamed = ObligationId::new(100).unwrap();
    let original = ObligationId::new(7).unwrap();
    let origins = InlinedProvenanceOrigins::from_parts(
        vec![
            InlinedOperationOrigin {
                operation,
                origin_machine: callee,
                origin_operation,
            },
            InlinedOperationOrigin {
                operation: copy,
                origin_machine: caller,
                origin_operation: call,
            },
        ],
        vec![],
        vec![],
        vec![InlinedObligationOrigin {
            operation,
            obligation: renamed,
            origin_machine: callee,
            origin_operation,
            origin_obligation: original,
        }],
    );
    let contracts =
        SelectedProgramContracts::default().with_inlined_origins([(caller, origins)].into());
    let resolve_op = |id| resolve_span_operation(caller, &contracts, Some(id), None);
    assert_eq!(resolve_op(copy), (false, 12));
    assert_eq!(resolve_op(call), (false, 12));
    assert_eq!(resolve_op(operation), (true, 0));
    let resolve = |id, hint| resolve_span_obligation(caller, &contracts, &[operation], hint, id);
    assert_eq!(resolve(renamed, None), (callee, original));
    assert_eq!(resolve(original, Some(callee)), (callee, original));
    assert_eq!(resolve(local, None), (caller, local));
}
