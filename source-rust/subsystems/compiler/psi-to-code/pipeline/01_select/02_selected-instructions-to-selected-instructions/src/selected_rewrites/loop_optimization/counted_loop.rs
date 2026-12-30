// Shared counted-loop discovery and vector body validation over `SelectedFunction`.
//
// Recognizes single-header counted loops (`preheader -> header -> body -> header`,
// with `header -> exit`) whose body performs uniformly sized indexed transfers
// (contiguous YMM or contiguous/strided XMM), with no
// calls, traps, work settlements, escaping body vectors, or extra loop-carried
// state.

use crate::selected_rewrites::successors::terminator_successors;
use selected_instructions::scratch::StampSet;
use selected_instructions::{
    MemoryEffect, SelectedBlock, SelectedBlockId, SelectedFunction, SelectedInstructionKind,
    SelectedSuccessor, SelectedTerminator, VirtualRegisterId, VirtualRegisterOrigin,
};
use semantic_vocabulary::{IntegerValue, PlaceId};

/// Loop trip bound normalized to `index < bound`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum LoopBound {
    Runtime(VirtualRegisterId),
    Constant(u64),
}

/// Memory topology of a discovered counted 128- or 256-bit vector loop.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum LoopAccessTopology {
    /// Every 128-bit load/store steps by exactly 16 bytes (`scale * step == 16`).
    Contiguous32,
    /// Two indexed 32-byte transfers form one contiguous ZMM transfer.
    Contiguous64,
    /// At least one 128-bit load/store steps by `scale * step > 16` bytes (2D strided rows).
    Independent16,
}

/// Discovered canonical counted 128- or 256-bit vector loop (contiguous or 2D strided).
#[derive(Clone, Debug)]
pub(crate) struct CountedVectorLoop {
    pub(crate) preheader_block: SelectedBlockId,
    pub(crate) header_block: SelectedBlockId,
    pub(super) header_setup: HeaderSetup,
    pub(crate) body_block: SelectedBlockId,
    pub(crate) induction_variable: VirtualRegisterId,
    pub(crate) step: u64,
    pub(crate) step_instruction_index: usize,
    pub(crate) bound: LoopBound,
    pub(crate) topology: LoopAccessTopology,
    pub(crate) destination_place: Option<PlaceId>,
    pub(crate) source_places: Vec<PlaceId>,
}

/// Discover all canonical single-header counted 128- or 256-bit contiguous loops in `function`.
pub(crate) fn discover_counted_vector_loops(function: &SelectedFunction) -> Vec<CountedVectorLoop> {
    counted_loops(function)
        .filter_map(|control| {
            let (topology, destination_place, source_places) = verify_vector_body(
                function,
                control.body,
                control.induction_variable,
                control.step,
                control.step_instruction_index,
            )?;
            Some(CountedVectorLoop {
                preheader_block: control.preheader_block,
                header_block: control.header_block,
                header_setup: control.header_setup,
                body_block: control.body.id,
                induction_variable: control.induction_variable,
                step: control.step,
                step_instruction_index: control.step_instruction_index,
                bound: control.bound,
                topology,
                destination_place,
                source_places,
            })
        })
        .collect()
}

pub(super) struct CountedLoop<'function> {
    pub(super) preheader_block: SelectedBlockId,
    pub(super) header_block: SelectedBlockId,
    pub(super) header_setup: HeaderSetup,
    pub(super) body: &'function SelectedBlock,
    pub(super) induction_variable: VirtualRegisterId,
    pub(super) step: u64,
    pub(super) step_instruction_index: usize,
    pub(super) bound: LoopBound,
}

/// Both emitters enter a new guard directly from the preheader and only reach the
/// old header for the tail. Discover that control flow and prove the same setup
/// and induction invariants for both.
pub(super) fn counted_loops(function: &SelectedFunction) -> impl Iterator<Item = CountedLoop<'_>> {
    let mut predecessors = vec![Vec::new(); function.blocks.len()];
    for block in &function.blocks {
        for successor in terminator_successors(&block.terminator) {
            if let Some(target_index) = block_index(function, successor.block) {
                predecessors[target_index].push(block.id);
            }
        }
    }
    let mut scratch = HeaderScratch::default();
    function
        .blocks
        .iter()
        .enumerate()
        .filter_map(move |(header_index, header)| {
            let [first, second] = predecessors[header_index].as_slice() else {
                return None;
            };
            let (induction_variable, bound, body_successor, exit_successor) =
                match_header_branch(header)?;
            let body_id = body_successor.block;
            let exit_id = exit_successor.block;
            if body_id == header.id
                || exit_id == header.id
                || body_id == exit_id
                || function.entry_block == header.id
                || function.entry_block == body_id
                || function
                    .boundary_settlements
                    .iter()
                    .any(|settlement| settlement.block == header.id || settlement.block == body_id)
            {
                return None;
            }
            let body_index = block_index(function, body_id)?;
            if predecessors[body_index].len() != 1 {
                return None;
            }
            let body = &function.blocks[body_index];
            let SelectedTerminator::Jump {
                successor: latch, ..
            } = &body.terminator
            else {
                return None;
            };
            let preheader_block = if *first == body_id { *second } else { *first };
            let preheader = &function.blocks[block_index(function, preheader_block)?];
            let SelectedTerminator::Jump {
                successor: entry, ..
            } = &preheader.terminator
            else {
                return None;
            };
            if latch.block != header.id
                || entry.block != header.id
                || [body_successor, exit_successor, latch, entry]
                    .iter()
                    .any(|edge| {
                        !edge.bindings.is_empty()
                            || !edge.structural_bindings.is_empty()
                            || edge.structural_case.is_some()
                            || !edge.work.is_empty()
                    })
            {
                return None;
            }

            let (step_instruction_index, next_induction_variable, step) =
                find_induction_step(body, induction_variable)?;
            if step == 0
                || step.checked_mul(2).is_none()
                || next_induction_variable != induction_variable
            {
                return None;
            }
            let header_setup = scratch.plan(header, body, induction_variable, bound)?;
            if !header_setup.0.is_empty()
                && function
                    .boundary_settlements
                    .iter()
                    .any(|settlement| settlement.block == preheader_block)
            {
                return None;
            }
            Some(CountedLoop {
                preheader_block,
                header_block: header.id,
                header_setup,
                body,
                induction_variable,
                step,
                step_instruction_index,
                bound,
            })
        })
}

/// Header rows needed by the new guard or body, in original program order.
#[derive(Debug, Clone)]
pub(super) struct HeaderSetup(Box<[usize]>);

impl HeaderSetup {
    /// Move the original setup rows with their IDs once emission commits.
    /// All compares stay in the tail, which still runs at the exact final index.
    pub(super) fn emit(&self, function: &mut SelectedFunction, preheader: usize, header: usize) {
        if self.0.is_empty() {
            return;
        }
        let mut positions = self.0.iter().copied().peekable();
        let instructions = std::mem::take(&mut function.blocks[header].instructions);
        for (position, instruction) in instructions.into_iter().enumerate() {
            let target = if positions.next_if_eq(&position).is_some() {
                preheader
            } else {
                header
            };
            function.blocks[target].instructions.push(instruction);
        }
    }
}

#[derive(Default)]
struct HeaderScratch {
    body_definitions: StampSet,
    seen: StampSet,
    needed: StampSet,
}

impl HeaderScratch {
    fn plan(
        &mut self,
        header: &SelectedBlock,
        body: &SelectedBlock,
        induction_variable: VirtualRegisterId,
        bound: LoopBound,
    ) -> Option<HeaderSetup> {
        self.body_definitions.clear();
        self.seen.clear();
        self.needed.clear();
        if let LoopBound::Runtime(register) = bound {
            self.needed.insert(register.0);
        }
        for instruction in &body.instructions {
            for register in instruction.vreg_defs() {
                self.body_definitions.insert(register.0);
            }
            for register in instruction.vreg_uses() {
                self.needed.insert(register.0);
            }
        }

        for instruction in &header.instructions {
            let effect = instruction.kind.effect();
            let comparison = effect.pure_flag_setter
                && !matches!(
                    instruction.kind,
                    SelectedInstructionKind::ScalarFloatCompareFlags { .. }
                );
            if !(comparison || (effect.licm_hoistable && effect.pure_scalar_dce))
                || effect.may_trap
                || effect.memory != MemoryEffect::None
                || !instruction.provenance.work_slice().is_empty()
                || !instruction.provenance.edges_slice().is_empty()
                || instruction.provenance.has_any_obligations()
                || !instruction.implicit_uses.is_empty()
                || (!comparison
                    && (!instruction.implicit_defs.is_empty() || !instruction.clobbers.is_empty()))
                || instruction.operands.iter().any(|operand| {
                    operand.fixed_view.is_some()
                        || operand.tied_to.is_some()
                        || operand.early_clobber
                        || (comparison && operand.access.writes())
                })
            {
                return None;
            }
            for register in instruction.vreg_uses() {
                if register != induction_variable && self.body_definitions.contains(register.0) {
                    return None;
                }
                self.seen.insert(register.0);
            }
            // A read before definition (including UseDef) carries state around
            // the backedge. Also reject multiple writers in the same iteration.
            for register in instruction.vreg_defs() {
                if self.body_definitions.contains(register.0) || !self.seen.insert(register.0) {
                    return None;
                }
            }
        }

        // Walk the dependency chain of the guard and body backwards. Values
        // needed only on exit can depend on the index and stay in the tail.
        let mut positions = Vec::new();
        for (position, instruction) in header.instructions.iter().enumerate().rev() {
            if instruction
                .vreg_defs()
                .any(|register| self.needed.contains(register.0))
            {
                for register in instruction.vreg_uses() {
                    if register == induction_variable {
                        return None;
                    }
                    self.needed.insert(register.0);
                }
                positions.push(position);
            }
        }
        positions.reverse();
        Some(HeaderSetup(positions.into_boxed_slice()))
    }
}

pub(crate) fn block_index(function: &SelectedFunction, id: SelectedBlockId) -> Option<usize> {
    function
        .block_index(id)
        .or_else(|| function.blocks.iter().position(|block| block.id == id))
}

fn match_header_branch(
    header: &SelectedBlock,
) -> Option<(
    VirtualRegisterId,
    LoopBound,
    &SelectedSuccessor,
    &SelectedSuccessor,
)> {
    // A flag-preserving suffix may follow the compare. Never search past
    // another flag writer or consumer to find a more convenient comparison.
    let compare = header
        .instructions
        .iter()
        .rfind(|instruction| instruction.kind.effect().touches_flags)?;
    let (body_edge, exit_edge, reversed) = match &header.terminator {
        SelectedTerminator::ConditionalBranchU64LessThan {
            when_less,
            when_not_less,
            ..
        }
        | SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
            when_less,
            when_not_less,
            ..
        } => (when_less, when_not_less, false),
        SelectedTerminator::ConditionalBranchU64GreaterThan {
            when_greater,
            when_less_or_equal,
            ..
        } => (when_greater, when_less_or_equal, true),
        SelectedTerminator::EliminateEmpty { .. }
        | SelectedTerminator::InvokeNoNormal { .. }
        | SelectedTerminator::OperationInvokeNoNormal { .. }
        | SelectedTerminator::OperationTrap { .. }
        | SelectedTerminator::Crash { .. }
        | SelectedTerminator::PrivilegeExit { .. }
        | SelectedTerminator::HostedExitProcess { .. }
        | SelectedTerminator::Jump { .. }
        | SelectedTerminator::ConditionalBranch { .. }
        | SelectedTerminator::ConditionalBranchZero { .. }
        | SelectedTerminator::ConditionalBranchI64LessThan { .. }
        | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
        | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
        | SelectedTerminator::Return { .. }
        | SelectedTerminator::TailCall { .. } => return None,
    };

    let (induction_variable, bound) = match (compare.kind, compare.operands.as_slice()) {
        (SelectedInstructionKind::CompareI64, [left, right]) => {
            let (index, limit) = if reversed {
                (right.virtual_register, left.virtual_register)
            } else {
                (left.virtual_register, right.virtual_register)
            };
            if index == limit {
                return None;
            }
            (index, LoopBound::Runtime(limit))
        }
        (SelectedInstructionKind::CompareI64Immediate { immediate }, [index]) if !reversed => {
            let constant = unsigned_value(immediate.into_integer_value())?;
            (index.virtual_register, LoopBound::Constant(constant))
        }
        _ => return None,
    };

    Some((induction_variable, bound, body_edge, exit_edge))
}

fn unsigned_value(value: IntegerValue) -> Option<u64> {
    match value {
        IntegerValue::Unsigned(raw) => u64::try_from(raw).ok(),
        IntegerValue::Signed(raw) => u64::try_from(raw).ok(),
    }
}

fn find_induction_step(
    body: &SelectedBlock,
    induction_variable: VirtualRegisterId,
) -> Option<(usize, VirtualRegisterId, u64)> {
    let mut found = None;
    for (index, instruction) in body.instructions.iter().enumerate() {
        let defines_iv = instruction
            .vreg_defs()
            .any(|register| register == induction_variable);
        // Both emitters delay the update to the end of the group. A later
        // reference would observe the wrong iteration's index.
        if found.is_some()
            && (defines_iv
                || instruction
                    .vreg_uses()
                    .any(|register| register == induction_variable))
        {
            return None;
        }
        if !defines_iv {
            continue;
        }
        let SelectedInstructionKind::WrappingAddI64Immediate { offset } = instruction.kind else {
            return None;
        };
        let step_immediate = u64::try_from(offset).ok()?;
        let [source, destination] = instruction.operands.as_slice() else {
            return None;
        };
        if source.virtual_register != induction_variable {
            return None;
        }
        found = Some((index, destination.virtual_register, step_immediate));
    }
    found
}

fn verify_vector_body(
    function: &SelectedFunction,
    body: &SelectedBlock,
    induction_variable: VirtualRegisterId,
    step: u64,
    step_instruction_index: usize,
) -> Option<(LoopAccessTopology, Option<PlaceId>, Vec<PlaceId>)> {
    // Reject if the IV is incremented before any memory instruction uses it.
    let mut load_count = 0usize;
    let mut store_count = 0usize;
    let mut transfer_bytes = None;
    let mut has_strided_access = false;
    let mut destination_place: Option<PlaceId> = None;
    let mut source_places: Vec<PlaceId> = Vec::new();
    let mut body_defined_registers: Vec<VirtualRegisterId> = Vec::new();

    for (position, instruction) in body.instructions.iter().enumerate() {
        if !instruction.provenance.work_slice().is_empty() {
            return None;
        }
        if position == step_instruction_index {
            continue;
        }
        for defined in instruction.vreg_defs() {
            if defined == induction_variable {
                return None;
            }
            body_defined_registers.push(defined);
        }

        use SelectedInstructionKind as Kind;
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "The widening catalog checks all other body operations"
        )]
        let transfer = match instruction.kind {
            Kind::PackedLoad128Indexed { scale, .. } => Some((scale, 16, true)),
            Kind::PackedStore128Indexed { scale, .. } => Some((scale, 16, false)),
            Kind::PackedLoad256Indexed { scale, .. } => Some((scale, 32, true)),
            Kind::PackedStore256Indexed { scale, .. } => Some((scale, 32, false)),
            _ => None,
        };
        let Some((scale, bytes, load)) = transfer else {
            continue;
        };
        let stride = u64::from(scale).checked_mul(step)?;
        if position > step_instruction_index
            || *transfer_bytes.get_or_insert(bytes) != bytes
            || stride < bytes
            || (bytes == 32 && stride != bytes)
        {
            return None;
        }
        has_strided_access |= stride > bytes;
        let [base, index, _] = instruction.operands.as_slice() else {
            return None;
        };
        if index.virtual_register != induction_variable {
            return None;
        }
        let place = resolve_base_place(function, instruction.id, base.virtual_register)?;
        if load {
            if !source_places.contains(&place) {
                source_places.push(place);
            }
            load_count += 1;
        } else {
            if let Some(existing) = destination_place
                && existing != place
            {
                // Multiple distinct store destinations are outside single-destination scope.
                return None;
            }
            destination_place = Some(place);
            store_count += 1;
        }
    }

    if load_count == 0 || store_count != 1 {
        return None;
    }

    // Ensure no register defined in `body` (other than `induction_variable`) is used
    // in any other block (including the header or exit).
    for block in &function.blocks {
        if block.id == body.id {
            continue;
        }
        for instruction in &block.instructions {
            for used in instruction.vreg_uses() {
                if body_defined_registers.contains(&used) {
                    return None;
                }
            }
        }
        for successor in terminator_successors(&block.terminator) {
            for binding in &successor.bindings {
                match binding.transport {
                    selected_instructions::SelectedValueTransport::Registers {
                        argument,
                        parameter,
                    } => {
                        if body_defined_registers.contains(&argument)
                            || body_defined_registers.contains(&parameter)
                        {
                            return None;
                        }
                    }
                    selected_instructions::SelectedValueTransport::Unused => {}
                }
            }
        }
    }

    let topology = if transfer_bytes == Some(32) {
        LoopAccessTopology::Contiguous64
    } else if has_strided_access {
        LoopAccessTopology::Independent16
    } else {
        LoopAccessTopology::Contiguous32
    };
    Some((topology, destination_place, source_places))
}

fn resolve_base_place(
    function: &SelectedFunction,
    instruction_id: selected_instructions::SelectedInstructionId,
    base_register: VirtualRegisterId,
) -> Option<PlaceId> {
    if let Some(access) = function
        .memory_accesses
        .iter()
        .find(|access| access.instruction == instruction_id)
    {
        return Some(access.place);
    }
    let virtual_register = function.virtual_register(base_register)?;
    match virtual_register.origin {
        VirtualRegisterOrigin::StructuralParameter { place, .. }
        | VirtualRegisterOrigin::StructuralObservation { place, .. }
        | VirtualRegisterOrigin::AbiTransport { place, .. } => Some(place),
        VirtualRegisterOrigin::ActivationOwner
        | VirtualRegisterOrigin::InstructionScratch { .. }
        | VirtualRegisterOrigin::ScalarAbiAddress { .. }
        | VirtualRegisterOrigin::SpillAddress { .. }
        | VirtualRegisterOrigin::EntryParameter { .. }
        | VirtualRegisterOrigin::BlockParameter { .. }
        | VirtualRegisterOrigin::InstructionResult { .. } => None,
    }
}
