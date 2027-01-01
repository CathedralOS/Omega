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
    FUNCTION_FLAG_CONTAINS_CALL, FUNCTION_FLAG_VERBATIM_ASSEMBLY, HOME_FLAG_BLOCK_PARAM,
    HOME_FLAG_ENTRY_PARAM, HOME_FLAG_OP_RESULT, HomeEntry, HomeKind,
    OBLIGATION_FLAG_DOMINATING_BRANCH, OBLIGATION_FLAG_INLINED, OP_SPAN_FLAG_BODY_OP,
    OP_SPAN_FLAG_CALL, OP_SPAN_FLAG_CONTROL, OP_SPAN_FLAG_EPILOGUE, OP_SPAN_FLAG_EXTERNAL_FIXUP,
    OP_SPAN_FLAG_PROLOGUE, OP_SPAN_FLAG_RETURN, OP_SPAN_FLAG_SPILL_OR_COPY, OP_SPAN_FLAG_TAIL_CALL,
    OP_SPAN_FLAG_TRAP, ObligationEntry, ObligationKind, OpSpan, WitnessAbi, WitnessArchitecture,
    WitnessCodecError,
};
use post_allocation_machine::PostAllocationMachineFunction;
use register_model::{RegisterOperandAccess, RegisterViewId, ValidatedPhysicalRegisterModel};
use selected_instructions::{SelectedFunction, SelectedProgramContracts, VirtualRegisterOrigin};
use semantic_vocabulary::{MachineId, OperationId};
use std::sync::Arc;
use target::{Architecture, NativeTarget, ObjectFormat};
use terminal_psi::TerminalPsiIdentity;

pub(crate) struct StreamedFunctionWitness {
    pub(crate) machine: MachineId,
    pub(crate) code_byte_count: u32,
    pub(crate) prologue_len: u32,
    pub(crate) epilogue_count: u16,
    pub(crate) committed_frame_bytes: u32,
    pub(crate) red_zone_bytes: u16,
    pub(crate) stack_probe_touches: u32,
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

/// Three-state eligibility slot for a virtual register so `InstructionResult`
/// eligibility resolves on demand from the live instruction instead of
/// pre-building a full `insn_block_and_pos` table for every function.
#[derive(Clone, Copy)]
enum EligibleSlot {
    Ineligible,
    PendingResult {
        instruction: u32,
        source_value: semantic_vocabulary::ValueId,
        psi_value_id: u32,
    },
    Eligible(HomeOrigin),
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

/// Session-wide O(1) lookup table from `RegisterViewId` (for ids `< 256`)
/// to PCC `(HomeKind, reg_or_slot)`, avoiding per-operand model queries.
pub(crate) struct PccViewHomeLut {
    entries: [Option<(HomeKind, u16)>; 256],
}

impl PccViewHomeLut {
    pub(crate) fn build(
        architecture: Architecture,
        physical: &ValidatedPhysicalRegisterModel,
    ) -> Self {
        let mut entries = [None; 256];
        for view in &physical.model().views {
            let slot = usize::from(view.id.0);
            if slot < entries.len() {
                entries[slot] = physical_view_to_home(architecture, physical, view.id);
            }
        }
        Self { entries }
    }

    #[inline(always)]
    fn lookup(
        &self,
        architecture: Architecture,
        physical: &ValidatedPhysicalRegisterModel,
        view: RegisterViewId,
    ) -> Option<(HomeKind, u16)> {
        if let Some(&cached) = self.entries.get(usize::from(view.0)) {
            return cached;
        }
        physical_view_to_home(architecture, physical, view)
    }
}

#[derive(Clone, Copy)]
struct ActiveHomeRun {
    active: bool,
    home_kind: HomeKind,
    reg_or_slot: u16,
    home_flags: u8,
    live_start: u32,
    live_end: u32,
}

impl ActiveHomeRun {
    const EMPTY: Self = Self {
        active: false,
        home_kind: HomeKind::Gpr,
        reg_or_slot: 0,
        home_flags: 0,
        live_start: 0,
        live_end: 0,
    };
}

/// Recycled thread-local buffers for [`capture_function_witness_with_scratch`].
#[derive(Default)]
pub(crate) struct PccWitnessScratch {
    raw_spans: Vec<OpSpan>,
    op_spans: Vec<OpSpan>,
    homes: Vec<HomeEntry>,
    obligations: Vec<ObligationEntry>,
    occurrences: Vec<OperandOccurrence>,
    eligible: Vec<EligibleSlot>,
    block_inlined: Vec<u8>,
    active_runs: Vec<ActiveHomeRun>,
    touched_vregs: Vec<u32>,
    lazy_mach_insn_map: arena::DirectProbeTable<u32, u64>,
    lazy_sel_insn_map: arena::DirectProbeTable<u32, u64>,
}
impl PccWitnessScratch {
    pub(crate) fn buffer_bytes(&self) -> usize {
        (self.raw_spans.capacity() + self.op_spans.capacity()) * size_of::<OpSpan>()
            + self.homes.capacity() * size_of::<HomeEntry>()
            + self.obligations.capacity() * size_of::<ObligationEntry>()
            + self.occurrences.capacity() * size_of::<OperandOccurrence>()
            + self.eligible.capacity() * size_of::<EligibleSlot>()
            + self.block_inlined.capacity() * size_of::<u8>()
            + self.active_runs.capacity() * size_of::<ActiveHomeRun>()
            + self.touched_vregs.capacity() * size_of::<u32>()
            + self.lazy_mach_insn_map.len() * size_of::<(u32, u64)>()
            + self.lazy_sel_insn_map.len() * size_of::<(u32, u64)>()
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

/// Folded descriptor loads share the call's span and can sort before the
/// invocation in provenance. PCC looks up the direct callee's register ABI
/// through this operation, so use the call owner before resolving inlining.
fn span_operation(
    control: &FunctionFragmentControlProvenance,
    operations: &[OperationId],
) -> Option<OperationId> {
    if let FunctionFragmentControlProvenance::InternalCall { owner, .. }
    | FunctionFragmentControlProvenance::TailCall { owner, .. } = control
        && let Some(operation) = owner.operation()
    {
        return Some(operation);
    }
    operations.first().copied()
}

/// A caller-owned copy can have a synthetic selected ID even when the owner
/// stays the same. Only the resolved Psi ID belongs in the caller's table.
/// Zero denotes a span without a local operation, never a truncated ID.
fn witness_operation_id(
    resolved: Option<(MachineId, OperationId)>,
    is_inlined: bool,
) -> Result<u32, WitnessCodecError> {
    let local_id = match (is_inlined, resolved) {
        (false, Some((_, operation))) => operation.get(),
        (false, None) | (true, _) => 0,
    };
    u32::try_from(local_id).map_err(|_| WitnessCodecError::CountOverflow)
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
) -> Result<StreamedFunctionWitness, crate::FunctionTextLayoutError> {
    let mut scratch = PccWitnessScratch::default();
    capture_function_witness_impl(
        selected,
        contracts,
        machine_function,
        frame_layout,
        physical,
        None,
        fragment,
        applied_frame,
        is_checked_assembly,
        architecture,
        peephole_rewritten,
        &mut scratch,
        None,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn capture_function_witness_with_scratch(
    selected: &SelectedFunction,
    contracts: &SelectedProgramContracts,
    machine_function: PostAllocationMachineFunction<'_>,
    frame_layout: Option<&FunctionTargetFrameLayout>,
    physical: &ValidatedPhysicalRegisterModel,
    view_lut: &PccViewHomeLut,
    fragment: &FunctionFragment,
    applied_frame: &FunctionAppliedFrameProtocol,
    is_checked_assembly: bool,
    architecture: Architecture,
    peephole_rewritten: &[bool],
    scratch: &mut PccWitnessScratch,
    placement: &mut crate::streaming::PlacementCapture<'_>,
) -> Result<StreamedFunctionWitness, crate::FunctionTextLayoutError> {
    capture_function_witness_impl(
        selected,
        contracts,
        machine_function,
        frame_layout,
        physical,
        Some(view_lut),
        fragment,
        applied_frame,
        is_checked_assembly,
        architecture,
        peephole_rewritten,
        scratch,
        Some(placement),
    )
}

#[allow(clippy::too_many_arguments)]
fn capture_function_witness_impl(
    selected: &SelectedFunction,
    contracts: &SelectedProgramContracts,
    machine_function: PostAllocationMachineFunction<'_>,
    frame_layout: Option<&FunctionTargetFrameLayout>,
    physical: &ValidatedPhysicalRegisterModel,
    view_lut: Option<&PccViewHomeLut>,
    fragment: &FunctionFragment,
    applied_frame: &FunctionAppliedFrameProtocol,
    is_checked_assembly: bool,
    architecture: Architecture,
    peephole_rewritten: &[bool],
    scratch: &mut PccWitnessScratch,
    mut placement: Option<&mut crate::streaming::PlacementCapture<'_>>,
) -> Result<StreamedFunctionWitness, crate::FunctionTextLayoutError> {
    let resolve_view = |view: RegisterViewId| match view_lut {
        Some(lut) => lut.lookup(architecture, physical, view),
        None => physical_view_to_home(architecture, physical, view),
    };
    let source_machine = contracts.original_machine(selected.machine);
    let inlined_origins = contracts.inlined_origins_for(selected.machine);
    let resolve_inlined_op = |op_id: OperationId| match inlined_origins {
        Some(origins) => origins.resolve_operation(selected.machine, op_id),
        None => (selected.machine, op_id),
    };
    let resolve_inlined_blk = |blk: semantic_vocabulary::BlockId| match inlined_origins {
        Some(origins) => origins.resolve_block(selected.machine, blk),
        None => (selected.machine, blk),
    };
    let resolve_inlined_val = |val: semantic_vocabulary::ValueId| match inlined_origins {
        Some(origins) => origins.resolve_value(selected.machine, val),
        None => (selected.machine, val),
    };

    let code_byte_count = u32::try_from(fragment.byte_count).unwrap_or(u32::MAX);
    let prologue_len = u32::try_from(applied_frame.prologue_byte_count).unwrap_or(u32::MAX);
    let mut epilogue_count = 0u16;

    let mut committed_frame_bytes = 0u32;
    let mut red_zone_bytes = 0u16;
    let mut stack_probe_touches = 0u32;
    let mut callee_saved_gpr_mask = 0u32;
    let mut callee_saved_vec_mask = 0u32;
    let mut function_flags = 0u16;
    if is_checked_assembly {
        function_flags |= FUNCTION_FLAG_CHECKED_ASSEMBLY;
    }
    if contracts
        .function_abi(selected.machine)
        .is_some_and(|abi| abi.assembly_verbatim)
    {
        function_flags |= FUNCTION_FLAG_VERBATIM_ASSEMBLY;
    }

    if let Some(layout) = frame_layout {
        committed_frame_bytes = layout.unwind.released_bytes as u32;
        red_zone_bytes = layout.red_zone_resident_bytes as u16;
        stack_probe_touches = layout.stack_probe.touches;
        if layout.contains_call {
            function_flags |= FUNCTION_FLAG_CONTAINS_CALL;
        }
        for restore in &layout.unwind.restores {
            if let Some((kind, code)) = resolve_view(restore.view) {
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

    // 1. Precompute eligible Psi scalar virtual registers BEFORE scanning emitted spans,
    //    deferring `InstructionResult` provenance validation until first operand touch so
    //    we never pre-build full `insn_block_and_pos` or `insn_operands_idx` tables.
    let vreg_count = selected
        .virtual_registers
        .iter()
        .map(|vreg| vreg.id.0 as usize)
        .max()
        .map_or(0, |max_id| max_id + 1);
    let eligible = &mut scratch.eligible;
    eligible.clear();
    eligible.resize(vreg_count, EligibleSlot::Ineligible);
    let block_inlined_memo = &mut scratch.block_inlined;
    block_inlined_memo.clear();
    for vreg in &selected.virtual_registers {
        if !vreg.has_psi_definition() {
            continue;
        }
        if let Some(def_block) = vreg.definition_block()
            && resolve_inlined_blk(def_block).0 != selected.machine
        {
            continue;
        }
        let slot = vreg.id.0 as usize;
        if slot >= vreg_count {
            continue;
        }
        match vreg.origin {
            VirtualRegisterOrigin::EntryParameter { source_value, .. } => {
                if resolve_inlined_val(source_value).0 != selected.machine {
                    continue;
                }
                let Ok(psi_value_id) = u32::try_from(source_value.get()) else {
                    continue;
                };
                eligible[slot] = EligibleSlot::Eligible(HomeOrigin {
                    psi_value_id,
                    home_flags: HOME_FLAG_ENTRY_PARAM,
                    is_entry_param: true,
                    def_instruction: None,
                });
            }
            VirtualRegisterOrigin::BlockParameter {
                source_value,
                block,
                ..
            } => {
                if resolve_inlined_val(source_value).0 != selected.machine {
                    continue;
                }
                let Ok(psi_value_id) = u32::try_from(source_value.get()) else {
                    continue;
                };
                let Some(sel_block) = selected.block(block) else {
                    continue;
                };
                if resolve_inlined_blk(sel_block.source_block()).0 != selected.machine {
                    continue;
                }
                let block_slot = block.0 as usize;
                let block_inlined = if block_slot < block_inlined_memo.len()
                    && block_inlined_memo[block_slot] != 0
                {
                    block_inlined_memo[block_slot] == 2
                } else {
                    let computed =
                        selected_instructions::terminator_instruction(&sel_block.terminator)
                            .provenance
                            .inlined_machine()
                            .is_some()
                            || sel_block.instructions.iter().any(|instruction| {
                                instruction.provenance.inlined_machine().is_some()
                            });
                    if block_slot < selected.blocks.len().saturating_mul(4).max(64) {
                        if block_slot >= block_inlined_memo.len() {
                            block_inlined_memo.resize(block_slot + 1, 0);
                        }
                        block_inlined_memo[block_slot] = if computed { 2 } else { 1 };
                    }
                    computed
                };
                if !block_inlined {
                    eligible[slot] = EligibleSlot::Eligible(HomeOrigin {
                        psi_value_id,
                        home_flags: HOME_FLAG_BLOCK_PARAM,
                        is_entry_param: false,
                        def_instruction: None,
                    });
                }
            }
            VirtualRegisterOrigin::InstructionResult {
                instruction,
                source_value,
            } => {
                if resolve_inlined_val(source_value).0 != selected.machine {
                    continue;
                }
                let Ok(psi_value_id) = u32::try_from(source_value.get()) else {
                    continue;
                };
                eligible[slot] = EligibleSlot::PendingResult {
                    instruction: instruction.0,
                    source_value,
                    psi_value_id,
                };
            }
            VirtualRegisterOrigin::ActivationOwner
            | VirtualRegisterOrigin::InstructionScratch { .. }
            | VirtualRegisterOrigin::StructuralObservation { .. }
            | VirtualRegisterOrigin::ScalarAbiAddress { .. }
            | VirtualRegisterOrigin::SpillAddress { .. }
            | VirtualRegisterOrigin::StructuralParameter { .. }
            | VirtualRegisterOrigin::AbiTransport { .. } => {}
        }
    }

    let mut lazy_mach_built = false;
    let mut lazy_sel_built = false;
    let mach_blocks_sorted = machine_function
        .blocks
        .iter()
        .is_sorted_by_key(|block| block.block);
    let find_machine_block = |block_id: selected_instructions::SelectedBlockId| -> Option<usize> {
        let direct = block_id.0 as usize;
        if direct < machine_function.blocks.len()
            && machine_function.blocks.at(direct).block == block_id
        {
            return Some(direct);
        }
        if mach_blocks_sorted {
            let mut low = 0usize;
            let mut high = machine_function.blocks.len();
            while low < high {
                let mid = low + (high - low) / 2;
                match machine_function.blocks.at(mid).block.cmp(&block_id) {
                    std::cmp::Ordering::Equal => return Some(mid),
                    std::cmp::Ordering::Less => low = mid + 1,
                    std::cmp::Ordering::Greater => high = mid,
                }
            }
            None
        } else {
            (0..machine_function.blocks.len())
                .find(|&idx| machine_function.blocks.at(idx).block == block_id)
        }
    };

    let check_selected_result_eligible = |sel_insn: &selected_instructions::SelectedInstruction,
                                          source_value: semantic_vocabulary::ValueId|
     -> bool {
        let ops = sel_insn.provenance.operations_slice();
        let has_inlined_op = inlined_origins.is_some()
            && ops
                .iter()
                .any(|op_id| resolve_inlined_op(*op_id).0 != selected.machine);
        sel_insn.provenance.inlined_machine().is_none()
            && !ops.is_empty()
            && !has_inlined_op
            && sel_insn.provenance.values_slice().contains(&source_value)
    };

    let offsets_monotonic = placement.as_ref().map_or_else(
        || {
            fragment
                .instructions()
                .is_sorted_by_key(|span| span.offset as u32)
        },
        |capture| capture.monotonic,
    );

    let raw_spans = &mut scratch.raw_spans;
    raw_spans.clear();
    if applied_frame.prologue_byte_count > 0 {
        raw_spans.push(OpSpan {
            psi_op_id: 0,
            code_offset: applied_frame.prologue_function_offset as u32,
            code_len: prologue_len,
            flags: OP_SPAN_FLAG_PROLOGUE,
        });
    }

    let occurrences = &mut scratch.occurrences;
    occurrences.clear();
    let active_runs = &mut scratch.active_runs;
    let touched_vregs = &mut scratch.touched_vregs;
    touched_vregs.clear();
    if offsets_monotonic && active_runs.len() < vreg_count {
        active_runs.resize(vreg_count, ActiveHomeRun::EMPTY);
    }

    let lazy_mach_insn_map = &mut scratch.lazy_mach_insn_map;
    let lazy_sel_insn_map = &mut scratch.lazy_sel_insn_map;

    let homes = &mut scratch.homes;
    homes.clear();
    let obligations = &mut scratch.obligations;
    obligations.clear();

    for block in &fragment.blocks {
        if let Some(capture) = placement.as_deref_mut() {
            capture
                .begin_block(block)
                .map_err(crate::FunctionTextLayoutError::Placement)?;
        }
        let block_mb_idx = find_machine_block(block.block);
        let mut mi_cursor = 0usize;
        for span in &block.instructions {
            if let Some(capture) = placement.as_deref_mut() {
                capture
                    .record(block, span)
                    .map_err(crate::FunctionTextLayoutError::Placement)?;
            }
            let span_offset = span.offset as u32;
            let span_len = u32::try_from(span.bytes.len()).unwrap_or(u32::MAX);
            let span_end = span_offset.saturating_add(span_len);

            let was_peephole_rewritten = peephole_rewritten
                .get(span.instruction.0 as usize)
                .copied()
                .unwrap_or(false);
            if span_len > 0 && !was_peephole_rewritten {
                // Resolve `(mb_idx, mi_idx)` via block-local O(1) cursor first,
                // building `lazy_mach_insn_map` only on cross-block motion or
                // large-block scheduler reordering.
                let mut located: Option<(usize, usize)> = None;
                if let Some(mb_idx) = block_mb_idx {
                    let mb = machine_function.blocks.at(mb_idx);
                    let mb_len = mb.instructions.len();
                    if mi_cursor < mb_len
                        && mb.instructions.at(mi_cursor).instruction == span.instruction
                    {
                        located = Some((mb_idx, mi_cursor));
                        mi_cursor += 1;
                    } else if mi_cursor + 1 < mb_len
                        && mb.instructions.at(mi_cursor + 1).instruction == span.instruction
                    {
                        located = Some((mb_idx, mi_cursor + 1));
                        mi_cursor += 2;
                    } else if mb_len <= 64 {
                        if let Some(offset) = (mi_cursor..mb_len)
                            .find(|&idx| mb.instructions.at(idx).instruction == span.instruction)
                        {
                            located = Some((mb_idx, offset));
                            mi_cursor = offset + 1;
                        } else if let Some(offset) = (0..mi_cursor.min(mb_len))
                            .find(|&idx| mb.instructions.at(idx).instruction == span.instruction)
                        {
                            located = Some((mb_idx, offset));
                        }
                    }
                }
                if located.is_none() {
                    if !lazy_mach_built {
                        lazy_mach_insn_map.clear();
                        for (mb_idx, mb) in machine_function.blocks.iter().enumerate() {
                            for (mi_idx, inst) in mb.instructions.iter().enumerate() {
                                let packed = ((mb_idx as u64) << 32) | (mi_idx as u64);
                                lazy_mach_insn_map.insert(inst.instruction.0, packed);
                            }
                        }
                        lazy_mach_built = true;
                    }
                    if let Some(packed) = lazy_mach_insn_map.get(span.instruction.0) {
                        located = Some(((packed >> 32) as usize, (packed as u32) as usize));
                    }
                }

                if let Some((mb_idx, mi_idx)) = located {
                    let operands = machine_function
                        .blocks
                        .at(mb_idx)
                        .instructions
                        .at(mi_idx)
                        .operands;
                    for operand in operands.iter() {
                        let vreg_id = operand.virtual_register.0;
                        let Some(&slot_state) = eligible.get(vreg_id as usize) else {
                            continue;
                        };
                        let origin = match slot_state {
                            EligibleSlot::Ineligible => continue,
                            EligibleSlot::Eligible(origin) => origin,
                            EligibleSlot::PendingResult {
                                instruction,
                                source_value,
                                psi_value_id,
                            } => {
                                let mut found_sel: Option<
                                    &selected_instructions::SelectedInstruction,
                                > = None;
                                if let Some(sel_block) = selected.blocks.get(mb_idx)
                                    && sel_block.id == block.block
                                {
                                    if instruction == span.instruction.0 {
                                        let candidate = if mi_idx < sel_block.instructions.len() {
                                            Some(&sel_block.instructions[mi_idx])
                                        } else if mi_idx == sel_block.instructions.len() {
                                            Some(selected_instructions::terminator_instruction(
                                                &sel_block.terminator,
                                            ))
                                        } else {
                                            None
                                        };
                                        if candidate.is_some_and(|inst| inst.id.0 == instruction) {
                                            found_sel = candidate;
                                        }
                                    } else if sel_block.instructions.len() <= 64 {
                                        let term = selected_instructions::terminator_instruction(
                                            &sel_block.terminator,
                                        );
                                        if term.id.0 == instruction {
                                            found_sel = Some(term);
                                        } else {
                                            found_sel = sel_block
                                                .instructions
                                                .iter()
                                                .find(|inst| inst.id.0 == instruction);
                                        }
                                    }
                                }
                                if found_sel.is_none() {
                                    if !lazy_sel_built {
                                        lazy_sel_insn_map.clear();
                                        for (sb_idx, sel_block) in
                                            selected.blocks.iter().enumerate()
                                        {
                                            for (pos, sel_inst) in sel_block
                                                .instructions
                                                .iter()
                                                .chain(std::iter::once(
                                                    selected_instructions::terminator_instruction(
                                                        &sel_block.terminator,
                                                    ),
                                                ))
                                                .enumerate()
                                            {
                                                let packed = ((sb_idx as u64) << 32) | (pos as u64);
                                                lazy_sel_insn_map.insert(sel_inst.id.0, packed);
                                            }
                                        }
                                        lazy_sel_built = true;
                                    }
                                    if let Some(packed) = lazy_sel_insn_map.get(instruction) {
                                        let sb_idx = (packed >> 32) as usize;
                                        let pos = (packed as u32) as usize;
                                        if let Some(sel_block) = selected.blocks.get(sb_idx) {
                                            found_sel =
                                                Some(if pos < sel_block.instructions.len() {
                                                    &sel_block.instructions[pos]
                                                } else {
                                                    selected_instructions::terminator_instruction(
                                                        &sel_block.terminator,
                                                    )
                                                });
                                        }
                                    }
                                }
                                if found_sel.is_some_and(|sel_insn| {
                                    check_selected_result_eligible(sel_insn, source_value)
                                }) {
                                    let resolved = HomeOrigin {
                                        psi_value_id,
                                        home_flags: HOME_FLAG_OP_RESULT,
                                        is_entry_param: false,
                                        def_instruction: Some(instruction),
                                    };
                                    eligible[vreg_id as usize] = EligibleSlot::Eligible(resolved);
                                    resolved
                                } else {
                                    eligible[vreg_id as usize] = EligibleSlot::Ineligible;
                                    continue;
                                }
                            }
                        };
                        let Some((home_kind, reg_or_slot)) = resolve_view(operand.view) else {
                            continue;
                        };
                        let is_def = match operand.access {
                            RegisterOperandAccess::Use => false,
                            RegisterOperandAccess::Def | RegisterOperandAccess::UseDef => true,
                        };
                        if offsets_monotonic {
                            let run = &mut active_runs[vreg_id as usize];
                            if !run.active {
                                touched_vregs.push(vreg_id);
                                let home_flags = if origin.home_flags == HOME_FLAG_OP_RESULT {
                                    if is_def && origin.def_instruction == Some(span.instruction.0)
                                    {
                                        HOME_FLAG_OP_RESULT
                                    } else {
                                        0
                                    }
                                } else {
                                    origin.home_flags
                                };
                                let live_start = if origin.is_entry_param {
                                    span_offset.min(prologue_len)
                                } else {
                                    span_offset
                                };
                                *run = ActiveHomeRun {
                                    active: true,
                                    home_kind,
                                    reg_or_slot,
                                    home_flags,
                                    live_start,
                                    live_end: span_end,
                                };
                            } else if run.home_kind == home_kind && run.reg_or_slot == reg_or_slot {
                                if span_end > run.live_end {
                                    run.live_end = span_end;
                                }
                            } else {
                                if run.live_start <= run.live_end && run.live_end <= code_byte_count
                                {
                                    homes.push(HomeEntry {
                                        psi_value_id: origin.psi_value_id,
                                        home_kind: run.home_kind,
                                        home_flags: run.home_flags,
                                        reg_or_slot: run.reg_or_slot,
                                        live_start: run.live_start,
                                        live_end: run.live_end,
                                    });
                                }
                                *run = ActiveHomeRun {
                                    active: true,
                                    home_kind,
                                    reg_or_slot,
                                    home_flags: 0,
                                    live_start: span_offset,
                                    live_end: span_end,
                                };
                            }
                        } else {
                            occurrences.push(OperandOccurrence {
                                virtual_register: vreg_id,
                                home_kind,
                                reg_or_slot,
                                span_offset,
                                span_end,
                                instruction: span.instruction.0,
                                is_def,
                            });
                        }
                    }
                }
            }

            let resolved_operation =
                span_operation(&span.control, span.provenance.operations_slice())
                    .map(resolve_inlined_op);
            let op_is_abstract_inlined = resolved_operation
                .is_some_and(|(owner, _)| owner != selected.machine && owner != source_machine);
            let is_inlined = span.provenance.inlined_machine().is_some() || op_is_abstract_inlined;
            let psi_op_id = witness_operation_id(resolved_operation, is_inlined)
                .map_err(crate::FunctionTextLayoutError::PccWitness)?;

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

            let first_obl = if is_inlined {
                0
            } else {
                span.provenance
                    .obligations_slice()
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
                obligations,
            )
            .map_err(|position| {
                crate::FunctionTextLayoutError::InvalidX86Instruction {
                    machine: fragment.machine,
                    offset: span.offset + position as u64,
                }
            })?;

            for obligation in span.provenance.obligations_slice() {
                if let Ok(obl_u32) = u32::try_from(obligation.get()) {
                    obligations.push(ObligationEntry {
                        obligation_id: obl_u32,
                        kind: ObligationKind::CheckedPsiStaticDischarge,
                        flags: 0,
                        owner_machine_id: 0,
                        cert_or_trap_offset: u32::MAX,
                        psi_op_id,
                    });
                }
            }
            for &(inlined_machine, obligation) in span.provenance.inlined_obligations() {
                if inlined_machine == source_machine {
                    if let Ok(obl_u32) = u32::try_from(obligation.get()) {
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
                    u32::try_from(inlined_machine.get()),
                    u32::try_from(obligation.get()),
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

    // Push epilogues AFTER body spans so single-epilogue functions remain sorted without sorting.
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

    // Sort and ensure contiguous coverage of [0..code_byte_count].
    if !raw_spans.is_sorted_by_key(|span| (span.code_offset, span.code_len)) {
        raw_spans.sort_unstable_by_key(|span| (span.code_offset, span.code_len));
    }
    let op_spans = &mut scratch.op_spans;
    op_spans.clear();
    op_spans.reserve(raw_spans.len());
    let mut cursor = 0u32;
    for &span in raw_spans.iter() {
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

    // 2. Finalize HomeMap rows.
    if offsets_monotonic {
        homes.reserve(touched_vregs.len());
        for &vreg_id in touched_vregs.iter() {
            let run = &mut active_runs[vreg_id as usize];
            if run.active {
                if let EligibleSlot::Eligible(origin) = eligible[vreg_id as usize]
                    && run.live_start <= run.live_end
                    && run.live_end <= code_byte_count
                {
                    homes.push(HomeEntry {
                        psi_value_id: origin.psi_value_id,
                        home_kind: run.home_kind,
                        home_flags: run.home_flags,
                        reg_or_slot: run.reg_or_slot,
                        live_start: run.live_start,
                        live_end: run.live_end,
                    });
                }
                run.active = false;
            }
        }
    } else {
        if !occurrences.is_sorted_by_key(|occurrence| {
            (
                occurrence.virtual_register,
                occurrence.span_offset,
                occurrence.span_end,
            )
        }) {
            occurrences.sort_unstable_by_key(|occurrence| {
                (
                    occurrence.virtual_register,
                    occurrence.span_offset,
                    occurrence.span_end,
                )
            });
        }
        homes.reserve(occurrences.len());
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
            let is_first_run_of_register = run_start == 0
                || occurrences[run_start - 1].virtual_register != first.virtual_register;
            if let Some(EligibleSlot::Eligible(origin)) =
                eligible.get(first.virtual_register as usize).copied()
            {
                let mut live_start = first.span_offset;
                let live_end = occurrences[run_start..run_end]
                    .iter()
                    .map(|occurrence| occurrence.span_end)
                    .max()
                    .unwrap_or(first.span_end);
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
                    live_start = live_start.min(prologue_len);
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
    }
    if !homes.is_sorted_by_key(|entry| {
        (
            entry.psi_value_id,
            entry.live_start,
            entry.live_end,
            entry.home_kind.as_u8(),
            entry.reg_or_slot,
        )
    }) {
        homes.sort_unstable_by_key(|entry| {
            (
                entry.psi_value_id,
                entry.live_start,
                entry.live_end,
                entry.home_kind.as_u8(),
                entry.reg_or_slot,
            )
        });
    }
    homes.dedup();

    if !obligations.is_sorted_by_key(|entry| {
        (
            entry.owner_machine_id,
            entry.obligation_id,
            entry.kind.as_u8(),
            entry.cert_or_trap_offset,
            entry.psi_op_id,
        )
    }) {
        obligations.sort_unstable_by_key(|entry| {
            (
                entry.owner_machine_id,
                entry.obligation_id,
                entry.kind.as_u8(),
                entry.cert_or_trap_offset,
                entry.psi_op_id,
            )
        });
    }
    obligations.dedup();

    Ok(StreamedFunctionWitness {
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
        op_spans: Arc::from(op_spans.as_slice()),
        homes: Arc::from(homes.as_slice()),
        obligations: Arc::from(obligations.as_slice()),
    })
}

/// A SIB byte, displacement or immediate can contain the complete encoding
/// of a trap or its guard. Walk the final instruction boundaries only in
/// spans that could contain UD2. The verifier decodes the placed text independently.
fn visit_x86_traps(bytes: &[u8], mut record: impl FnMut(usize, bool)) -> Result<(), usize> {
    if bytes.len() < 2 {
        return Ok(());
    }
    let mut has_ud2_bytes = false;
    let last_pair_start = bytes.len() - 1;
    let mut scan = 0usize;
    while scan < last_pair_start {
        if bytes[scan] == 0x0f && bytes[scan + 1] == 0x0b {
            has_ud2_bytes = true;
            break;
        }
        scan += 1;
    }
    if !has_ud2_bytes {
        return Ok(());
    }

    let mut decoder = iced_x86::Decoder::new(64, bytes, iced_x86::DecoderOptions::NONE);
    let mut previous = &bytes[..0];
    while decoder.can_decode() {
        let start = decoder.position();
        let instruction = decoder.decode();
        if instruction.is_invalid() {
            return Err(start);
        }
        if instruction.code() == iced_x86::Code::Ud2 {
            // A short or near Jcc must skip exactly the following trap.
            let guarded = instruction.len() == 2
                && matches!(previous, [0x70..=0x7f, 2] | [0x0f, 0x80..=0x8f, 2, 0, 0, 0]);
            record(start, guarded);
        }
        previous = &bytes[start..decoder.position()];
    }
    Ok(())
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
) -> Result<(), usize> {
    let mut record = |position: usize, guarded: bool| {
        out.push(ObligationEntry {
            obligation_id,
            kind: ObligationKind::HardwareTrap,
            flags: if guarded {
                OBLIGATION_FLAG_DOMINATING_BRANCH
            } else {
                0
            },
            owner_machine_id: 0,
            cert_or_trap_offset: span_offset + position as u32,
            psi_op_id,
        });
    };
    match architecture {
        Architecture::X86_64 => visit_x86_traps(bytes, record)?,
        Architecture::Aarch64 => {
            let (chunks, _) = bytes.as_chunks::<4>();
            for (word_index, chunk) in chunks.iter().enumerate() {
                let word = u32::from_le_bytes(*chunk);
                if (word & 0xffe0_001f) == 0xd420_0000 {
                    let word_offset = word_index * 4;
                    record(
                        word_offset,
                        aarch64_trap_is_branch_guarded(bytes, word_offset),
                    );
                }
            }
        }
        Architecture::Alpha
        | Architecture::Riscv64
        | Architecture::Wasm32
        | Architecture::Wasm64 => {}
    }
    Ok(())
}

struct WorkerBudgetExecutor;
impl native_pcc_witness::ParallelExecutor for WorkerBudgetExecutor {
    fn workers(&self) -> usize {
        worker_budget::current_workers()
    }

    fn for_each_indexed<Item: Send, Run: Fn(usize, &mut Item) + Sync>(
        &self,
        items: &mut [Item],
        run: Run,
    ) {
        use worker_budget::prelude::*;
        items
            .par_iter_mut()
            .enumerate()
            .for_each(|(index, item)| run(index, item));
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
    use native_pcc_witness::*;
    use worker_budget::prelude::*;
    let Some((arch, abi)) = target_witness_arch_and_abi(target) else {
        return Err(WitnessCodecError::UnknownArchitecture(0));
    };
    if !abi.matches_architecture(arch) {
        return Err(WitnessCodecError::ArchitectureAbiMismatch);
    }
    let count = |value: usize| u32::try_from(value).map_err(|_| WitnessCodecError::CountOverflow);
    let function_count = count(placed_functions.len())?;
    let mut totals = [0u32; 3];
    let mut functions = Vec::with_capacity(placed_functions.len());
    if streamed.len() != placed_functions.len() {
        return Err(WitnessCodecError::TableRangeMismatch);
    }
    for (index, (placed, witness)) in placed_functions.iter().zip(streamed).enumerate() {
        if placed.source_function_index != index as u64
            || witness.machine != placed.machine
            || u64::from(witness.code_byte_count) > placed.byte_count
        {
            return Err(WitnessCodecError::TableRangeMismatch);
        }
        let offset =
            u32::try_from(placed.section_offset).map_err(|_| WitnessCodecError::CountOverflow)?;
        let lengths = [
            count(witness.op_spans.len())?,
            count(witness.homes.len())?,
            count(witness.obligations.len())?,
        ];
        functions.push((witness, offset, totals, lengths));
        for (total, length) in totals.iter_mut().zip(lengths) {
            *total = total
                .checked_add(length)
                .ok_or(WitnessCodecError::CountOverflow)?;
        }
    }
    // The v1 tables are column groups. Assign each function its final slices
    // before dispatch so workers never relocate rows or hash partial payloads.
    let widths = [
        FUNCTION_HEADER_BYTES,
        OP_SPAN_BYTES,
        HOME_ENTRY_BYTES,
        OBLIGATION_ENTRY_BYTES,
    ];
    let counts = [function_count, totals[0], totals[1], totals[2]];
    let mut sizes = [0usize; 4];
    let mut length = HEADER_BYTES + COMMITMENT_BYTES;
    for ((size, width), rows) in sizes.iter_mut().zip(widths).zip(counts) {
        *size = width
            .checked_mul(rows as usize)
            .ok_or(WitnessCodecError::CountOverflow)?;
        length = length
            .checked_add(*size)
            .ok_or(WitnessCodecError::CountOverflow)?;
    }
    let mut output = vec![0u8; length];
    let (payload, commitment) = output.split_at_mut(length - COMMITMENT_BYTES);
    let (header, tables) = payload.split_at_mut(HEADER_BYTES);
    let digest = compute_text_digest_with(text_bytes, &WorkerBudgetExecutor);
    let mut cursor = header;
    for field in [
        WITNESS_MAGIC.as_slice(),
        &WITNESS_REVISION.to_le_bytes(),
        &[arch.as_u8(), abi.as_u8(), 0, 0],
        &psi.vocabulary_marker.get().to_le_bytes(),
        &[0, 0],
        psi.program_fingerprint.as_bytes(),
        &digest,
        &function_count.to_le_bytes(),
        &totals[0].to_le_bytes(),
        &totals[1].to_le_bytes(),
        &totals[2].to_le_bytes(),
    ] {
        let (dest, rest) = cursor.split_at_mut(field.len());
        dest.copy_from_slice(field);
        cursor = rest;
    }
    let (headers, rest) = tables.split_at_mut(sizes[0]);
    let (mut spans, rest) = rest.split_at_mut(sizes[1]);
    let (mut homes, mut obligations) = rest.split_at_mut(sizes[2]);
    let mut jobs = Vec::with_capacity(functions.len());
    for (function, header) in functions.into_iter().zip(
        headers
            .as_chunks_mut::<FUNCTION_HEADER_BYTES>()
            .0
            .iter_mut(),
    ) {
        let lengths = function.3;
        let (span_rows, rest) = spans.split_at_mut(lengths[0] as usize * OP_SPAN_BYTES);
        spans = rest;
        let (home_rows, rest) = homes.split_at_mut(lengths[1] as usize * HOME_ENTRY_BYTES);
        homes = rest;
        let (obligation_rows, rest) =
            obligations.split_at_mut(lengths[2] as usize * OBLIGATION_ENTRY_BYTES);
        obligations = rest;
        jobs.push((function, header, span_rows, home_rows, obligation_rows));
    }
    jobs.into_par_iter().try_for_each(
        |((witness, offset, starts, lengths), header, spans, homes, obligations)| {
            if witness.function_flags & !FUNCTION_FLAG_KNOWN_MASK != 0 {
                return Err(WitnessCodecError::UnknownFlagBits);
            }
            header[..8].copy_from_slice(&witness.machine.get().to_le_bytes());
            for (row, field) in header[8..36].as_chunks_mut::<4>().0.iter_mut().zip([
                offset,
                witness.code_byte_count,
                witness.prologue_len,
                witness.committed_frame_bytes,
                witness.stack_probe_touches,
                witness.callee_saved_gpr_mask,
                witness.callee_saved_vec_mask,
            ]) {
                row.copy_from_slice(&field.to_le_bytes());
            }
            header[36..38].copy_from_slice(&witness.epilogue_count.to_le_bytes());
            header[38..40].copy_from_slice(&witness.red_zone_bytes.to_le_bytes());
            header[40..42].copy_from_slice(&witness.function_flags.to_le_bytes());
            for ((row, start), len) in header[44..]
                .as_chunks_mut::<8>()
                .0
                .iter_mut()
                .zip(starts)
                .zip(lengths)
            {
                row[..4].copy_from_slice(&start.to_le_bytes());
                row[4..].copy_from_slice(&len.to_le_bytes());
            }
            for (row, span) in spans
                .as_chunks_mut::<OP_SPAN_BYTES>()
                .0
                .iter_mut()
                .zip(witness.op_spans.iter())
            {
                if span.flags & !OP_SPAN_FLAG_KNOWN_MASK != 0 {
                    return Err(WitnessCodecError::UnknownFlagBits);
                }
                row[0..4].copy_from_slice(&span.psi_op_id.to_le_bytes());
                row[4..8].copy_from_slice(&span.code_offset.to_le_bytes());
                row[8..12].copy_from_slice(&span.code_len.to_le_bytes());
                row[12..14].copy_from_slice(&span.flags.to_le_bytes());
            }
            for (row, home) in homes
                .as_chunks_mut::<HOME_ENTRY_BYTES>()
                .0
                .iter_mut()
                .zip(witness.homes.iter())
            {
                if home.home_flags & !HOME_FLAG_KNOWN_MASK != 0 {
                    return Err(WitnessCodecError::UnknownFlagBits);
                }
                row[0..4].copy_from_slice(&home.psi_value_id.to_le_bytes());
                row[4] = home.home_kind.as_u8();
                row[5] = home.home_flags;
                row[6..8].copy_from_slice(&home.reg_or_slot.to_le_bytes());
                row[8..12].copy_from_slice(&home.live_start.to_le_bytes());
                row[12..16].copy_from_slice(&home.live_end.to_le_bytes());
            }
            for (row, obligation) in obligations
                .as_chunks_mut::<OBLIGATION_ENTRY_BYTES>()
                .0
                .iter_mut()
                .zip(witness.obligations.iter())
            {
                if obligation.flags & !OBLIGATION_FLAG_KNOWN_MASK != 0 {
                    return Err(WitnessCodecError::UnknownFlagBits);
                }
                row[0..4].copy_from_slice(&obligation.obligation_id.to_le_bytes());
                row[4] = obligation.kind.as_u8();
                row[5] = obligation.flags;
                row[6..8].copy_from_slice(&0u16.to_le_bytes());
                row[8..12].copy_from_slice(&obligation.owner_machine_id.to_le_bytes());
                row[12..16].copy_from_slice(&obligation.cert_or_trap_offset.to_le_bytes());
                row[16..20].copy_from_slice(&obligation.psi_op_id.to_le_bytes());
            }
            Ok(())
        },
    )?;
    commitment.copy_from_slice(&compute_witness_commitment_with(
        payload,
        &WorkerBudgetExecutor,
    ));
    Ok(output.into())
}

#[cfg(test)]
mod tests {
    use super::*;
    use selected_instructions::SelectedCallTarget;
    use semantic_vocabulary::EdgeId;
    use target_vocabulary::CallSiteOwner;

    #[test]
    fn x86_trap_bytes_in_addressing_and_immediates_have_no_witness() {
        for bytes in [
            // MOV [rdi+rcx+11],dl: the SIB and displacement look like UD2.
            &[0x88, 0x54, 0x0f, 0x0b][..],
            // MOV eax,0x0b0f0275: the immediate looks like JNE +2 followed by UD2.
            &[0xb8, 0x75, 0x02, 0x0f, 0x0b, 0x90],
            // The same false guard and trap in a 32-bit displacement.
            &[0x8b, 0x83, 0x75, 0x02, 0x0f, 0x0b],
        ] {
            let mut obligations = Vec::new();
            collect_span_traps(Architecture::X86_64, bytes, 84, 0, 0, &mut obligations).unwrap();
            assert!(obligations.is_empty());
        }
    }

    #[test]
    fn x86_trap_witnesses_track_each_instruction_and_its_own_guard() {
        let bytes = [
            0x75, 2, 0x0f, 0x0b, // short JNE over UD2
            0x0f, 0x83, 2, 0, 0, 0, 0x0f, 0x0b, // near JAE over UD2
            0xb8, 0, 0, 0x75, 2, 0x0f, 0x0b, // MOV with a guard-like tail, then UD2
            0x74, 1, 0x0f, 0x0b, // JE does not skip the whole trap
        ];
        let mut obligations = Vec::new();
        collect_span_traps(Architecture::X86_64, &bytes, 100, 17, 31, &mut obligations).unwrap();
        assert_eq!(obligations.len(), 4);
        for (entry, (offset, guarded)) in
            obligations
                .iter()
                .zip([(102, true), (110, true), (117, false), (121, false)])
        {
            assert_eq!(entry.cert_or_trap_offset, offset);
            assert_eq!(
                entry.flags,
                if guarded {
                    OBLIGATION_FLAG_DOMINATING_BRANCH
                } else {
                    0
                }
            );
            assert_eq!(entry.kind, ObligationKind::HardwareTrap);
            assert_eq!((entry.obligation_id, entry.psi_op_id), (17, 31));
        }
    }

    #[test]
    fn x86_trap_capture_rejects_a_truncated_instruction_at_its_start() {
        let mut obligations = Vec::new();
        let bytes = [0x90, 0xb8, 0x0f, 0x0b];
        assert_eq!(
            collect_span_traps(Architecture::X86_64, &bytes, 0, 0, 0, &mut obligations),
            Err(1)
        );
        assert!(obligations.is_empty());
    }

    #[test]
    fn local_psi_operation_cannot_overflow_into_an_unattributed_span() {
        let owner = MachineId::new(3).unwrap();
        let resolved = |raw| Some((owner, OperationId::new(raw).unwrap()));
        let limit = u64::from(u32::MAX);
        assert_eq!(witness_operation_id(resolved(limit), false), Ok(u32::MAX));
        assert_eq!(
            witness_operation_id(resolved(limit + 1), false),
            Err(WitnessCodecError::CountOverflow)
        );
        assert_eq!(witness_operation_id(resolved(15), true), Ok(0));
        assert_eq!(witness_operation_id(None, false), Ok(0));
    }

    #[test]
    fn folded_slice_length_does_not_own_the_call_or_tail_jump() {
        // Machine 1327, offset 175. The private callee consumes RDI and RSI.
        // ByteSequenceLength has no callee, so labeling the jump with it
        // would cause PCC to check those inputs against the public Win64 ABI.
        let length = OperationId::new(25).unwrap();
        let call = OperationId::new(28).unwrap();
        let operations = [length, call];
        let target = SelectedCallTarget::Machine(MachineId::new(1337).unwrap());
        let owner = CallSiteOwner::Operation(call);
        for control in [
            FunctionFragmentControlProvenance::TailCall {
                target,
                owner,
                psi_return_edge: EdgeId::new(1).unwrap(),
            },
            FunctionFragmentControlProvenance::InternalCall { target, owner },
        ] {
            assert_eq!(span_operation(&control, &operations), Some(call));
        }
        assert_eq!(
            span_operation(&FunctionFragmentControlProvenance::None, &operations),
            Some(length)
        );
    }

    #[test]
    fn parallel_finalization_matches_serial_text_and_witness_hashes() {
        let psi = TerminalPsiIdentity {
            vocabulary_marker: terminal_psi::VocabularyMarker::CURRENT,
            program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([17; 32]),
        };
        let target = target::TargetProfile::LinuxX64.native_target();
        let mut placed = Vec::new();
        let mut streamed = Vec::new();
        let text = vec![0x90; 262144];
        for ordinal in 0..64u32 {
            let machine = MachineId::new(u64::from(ordinal) + 1).unwrap();
            placed.push(PlacedFunctionFragment {
                source_function_index: u64::from(ordinal),
                machine,
                section_offset: u64::from(ordinal) * 4096,
                byte_count: 4096,
                blocks: vec![],
            });
            streamed.push(StreamedFunctionWitness {
                machine,
                code_byte_count: 4096,
                prologue_len: 0,
                epilogue_count: 0,
                committed_frame_bytes: 0,
                red_zone_bytes: 0,
                stack_probe_touches: 0,
                callee_saved_gpr_mask: 0,
                callee_saved_vec_mask: 0,
                function_flags: 0,
                op_spans: (0..256)
                    .map(|index| OpSpan {
                        psi_op_id: index + 1,
                        code_offset: index * 16,
                        code_len: 16,
                        flags: OP_SPAN_FLAG_BODY_OP,
                    })
                    .collect(),
                homes: Arc::from([HomeEntry {
                    psi_value_id: ordinal + 1,
                    home_kind: HomeKind::Gpr,
                    home_flags: HOME_FLAG_OP_RESULT,
                    reg_or_slot: 5,
                    live_start: 16,
                    live_end: 48,
                }]),
                obligations: Arc::from([ObligationEntry {
                    obligation_id: ordinal + 2,
                    kind: ObligationKind::HardwareTrap,
                    flags: OBLIGATION_FLAG_DOMINATING_BRANCH,
                    owner_machine_id: ordinal + 1,
                    cert_or_trap_offset: 32,
                    psi_op_id: 3,
                }]),
            });
        }
        use native_pcc_witness::{FunctionWitnessDescriptor, WitnessBuilder};
        let (arch, abi) = target_witness_arch_and_abi(target).unwrap();
        let mut builder = WitnessBuilder::new(
            arch,
            abi,
            psi.vocabulary_marker.get(),
            *psi.program_fingerprint.as_bytes(),
        )
        .unwrap();
        for (placed, witness) in placed.iter().zip(&streamed) {
            let descriptor = FunctionWitnessDescriptor {
                machine_id: placed.machine.get(),
                section_offset: u32::try_from(placed.section_offset).unwrap(),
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
            builder
                .push_function(
                    descriptor,
                    &witness.op_spans,
                    &witness.homes,
                    &witness.obligations,
                )
                .unwrap();
        }

        streamed.swap(0, 1);
        assert!(matches!(
            finalize_witness(psi, target, &text, &placed, &streamed),
            Err(WitnessCodecError::TableRangeMismatch)
        ));
        streamed.swap(0, 1);
        assert!(matches!(
            finalize_witness(psi, target, &text, &placed[1..], &streamed),
            Err(WitnessCodecError::TableRangeMismatch)
        ));
        let serial = builder.finish(&text).unwrap();
        let digest = native_pcc_witness::compute_text_digest(&text);
        for workers in [1, 4, 16] {
            let result = worker_budget::ExecutionBudget::with_workers(workers)
                .unwrap()
                .run(|| {
                    assert_eq!(worker_budget::current_workers(), workers);
                    finalize_witness(psi, target, &text, &placed, &streamed).unwrap()
                });
            assert_eq!(
                native_pcc_witness::WitnessView::parse(&result)
                    .unwrap()
                    .header()
                    .text_digest,
                digest
            );
            assert!(
                result.as_ref() == serial,
                "witness differs with {workers} workers"
            );
        }
    }
}
