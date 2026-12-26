//! Forward fixed-view register copies (`CopyI64`, `CopyFloat64`, `PackedCopy128Reg`)
//! from entry parameters and fixed-view instruction definitions (such as call
//! results) directly into matching fixed-view call or return operands.
//!
//! Entry parameters and call results are immediately copied into unpinned
//! virtual registers so values live across later calls can sit in callee-saved
//! registers. When the saved copy is also passed unchanged to the next call or
//! return in the same ABI register before any intervening clobber of that
//! register (`x0 -> x19; x19 -> x0; bl`), rewriting the argument copy to read
//! the fixed-view source lets Stage 07 assign identical views to both operands so
//! Stage 12 elides the reload copy to zero bytes on both AArch64 and x86-64.

use register_model::{
    RegisterOperandAccess, RegisterUnitId, RegisterViewId, ValidatedPhysicalRegisterModel,
};
use selected_instructions::{
    SelectedAddressBase, SelectedBlockId, SelectedCaseDispatchSource, SelectedCasePayloadTransport,
    SelectedFunction, SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
    SelectedStructuralTransport, SelectedValueTransport, VirtualRegisterId, VirtualRegisterOrigin,
    terminator_instruction,
};

// Bounds how far we extend a fixed ABI register's live range so forwarding does
// not increase register pressure across long straight-line blocks.
const MAX_FORWARD_WINDOW: usize = 16;

fn views_overlap(
    physical: &ValidatedPhysicalRegisterModel,
    first_view: RegisterViewId,
    second_view: RegisterViewId,
) -> bool {
    if first_view == second_view {
        return true;
    }
    let model = physical.model();
    let (Some(va), Some(vb)) = (model.view(first_view), model.view(second_view)) else {
        return true;
    };
    va.footprints_overlap(vb)
}

fn view_overlaps_units(
    physical: &ValidatedPhysicalRegisterModel,
    view: RegisterViewId,
    units: &[RegisterUnitId],
) -> bool {
    if units.is_empty() {
        return false;
    }
    let Some(view_info) = physical.model().view(view) else {
        return true;
    };
    view_info
        .units
        .iter()
        .chain(&view_info.write_units)
        .any(|unit| units.contains(unit))
}

fn is_call(inst: &SelectedInstruction) -> bool {
    inst.kind.call_target().is_some()
        || matches!(
            inst.kind,
            SelectedInstructionKind::NormalizedForeignCall { .. }
        )
}

fn inst_clobbers_view(
    physical: &ValidatedPhysicalRegisterModel,
    inst: &SelectedInstruction,
    view: RegisterViewId,
) -> bool {
    if is_call(inst) {
        return true;
    }
    view_overlaps_units(physical, view, &inst.clobbers)
        || view_overlaps_units(physical, view, &inst.implicit_defs)
}

const NONE_INDEX: u32 = u32::MAX;

const FLAG_USED_IN_MULTIPLE_BLOCKS: u8 = 1 << 0;
const FLAG_USED_IN_TERM: u8 = 1 << 1;
const FLAG_USE_AMBIGUOUS: u8 = 1 << 2;
const FLAG_HAS_EXTRA_FIXED_VIEWS: u8 = 1 << 3;

#[derive(Clone, Copy)]
struct SingleFixedUse {
    block: u32,           // Block index of the sole fixed-view use (`NONE_INDEX` if none).
    inst: u32,            // Instruction index within `block`.
    view: RegisterViewId, // Required fixed physical register view at that use.
}

impl SingleFixedUse {
    const NONE: Self = Self {
        block: NONE_INDEX,
        inst: NONE_INDEX,
        view: RegisterViewId(0),
    };

    fn is_some(self) -> bool {
        self.block != NONE_INDEX
    }

    fn get(self) -> Option<(u32, u32, RegisterViewId)> {
        (self.block != NONE_INDEX).then_some((self.block, self.inst, self.view))
    }
}

#[derive(Clone, Copy)]
struct VregForwardInfo {
    total_defs: u32,
    total_uses: u32,
    use_block: u32,
    max_non_term_use_idx: u32,
    single_fixed_use: SingleFixedUse,
    fixed_view_first: Option<RegisterViewId>,
    flags: u8,
}

impl VregForwardInfo {
    const EMPTY: Self = Self {
        total_defs: 0,
        total_uses: 0,
        use_block: NONE_INDEX,
        max_non_term_use_idx: NONE_INDEX,
        single_fixed_use: SingleFixedUse::NONE,
        fixed_view_first: None,
        flags: 0,
    };
}

#[derive(Default)]
pub(crate) struct ForwardFixedViewsScratch {
    vregs: Vec<VregForwardInfo>,
    fixed_views_extra: Vec<(u32, RegisterViewId)>,
}

fn record_fixed_view(
    vregs: &mut [VregForwardInfo],
    fixed_views_extra: &mut Vec<(u32, RegisterViewId)>,
    reg: VirtualRegisterId,
    view: RegisterViewId,
) {
    let Some(entry) = vregs.get_mut(reg.0 as usize) else {
        return;
    };
    match entry.fixed_view_first {
        None => entry.fixed_view_first = Some(view),
        Some(existing) if existing == view => {}
        Some(_) => {
            entry.flags |= FLAG_HAS_EXTRA_FIXED_VIEWS;
            fixed_views_extra.push((reg.0, view));
        }
    }
}

fn finish_fixed_views(fixed_views_extra: &mut Vec<(u32, RegisterViewId)>) {
    if !fixed_views_extra.is_empty() {
        fixed_views_extra.sort_unstable_by_key(|&(reg_id, view_id)| (reg_id, view_id.0));
        fixed_views_extra.dedup();
    }
}

fn vreg_fixed_views_overlap(
    physical: &ValidatedPhysicalRegisterModel,
    vregs: &[VregForwardInfo],
    fixed_views_extra: &[(u32, RegisterViewId)],
    reg: VirtualRegisterId,
    view: RegisterViewId,
) -> bool {
    let Some(entry) = vregs.get(reg.0 as usize) else {
        return false;
    };
    let Some(first) = entry.fixed_view_first else {
        return false;
    };
    if views_overlap(physical, first, view) {
        return true;
    }
    if entry.flags & FLAG_HAS_EXTRA_FIXED_VIEWS == 0 {
        return false;
    }
    let start = fixed_views_extra.partition_point(|&(reg_id, _)| reg_id < reg.0);
    for &(reg_id, extra_view) in &fixed_views_extra[start..] {
        if reg_id != reg.0 {
            break;
        }
        if views_overlap(physical, extra_view, view) {
            return true;
        }
    }
    false
}

fn for_each_vreg_fixed_view(
    vregs: &[VregForwardInfo],
    fixed_views_extra: &[(u32, RegisterViewId)],
    reg: VirtualRegisterId,
    mut visitor: impl FnMut(RegisterViewId),
) {
    let Some(entry) = vregs.get(reg.0 as usize) else {
        return;
    };
    let Some(first) = entry.fixed_view_first else {
        return;
    };
    visitor(first);
    if entry.flags & FLAG_HAS_EXTRA_FIXED_VIEWS == 0 {
        return;
    }
    let start = fixed_views_extra.partition_point(|&(reg_id, _)| reg_id < reg.0);
    for &(reg_id, extra_view) in &fixed_views_extra[start..] {
        if reg_id != reg.0 {
            break;
        }
        visitor(extra_view);
    }
}

#[cfg(test)]
pub(crate) fn forward_fixed_views(
    function: &mut SelectedFunction,
    physical: &ValidatedPhysicalRegisterModel,
) {
    let mut scratch = ForwardFixedViewsScratch::default();
    forward_fixed_views_inner(function, physical, None, &mut scratch);
}

#[allow(dead_code)]
pub(crate) fn forward_fixed_views_with_register_flags(
    function: &mut SelectedFunction,
    physical: &ValidatedPhysicalRegisterModel,
    register_flags: &mut Vec<bool>,
) {
    let mut scratch = ForwardFixedViewsScratch::default();
    forward_fixed_views_inner(function, physical, Some(register_flags), &mut scratch);
}

pub(crate) fn forward_fixed_views_with_scratch(
    function: &mut SelectedFunction,
    physical: &ValidatedPhysicalRegisterModel,
    register_flags: &mut Vec<bool>,
    scratch: &mut ForwardFixedViewsScratch,
) {
    forward_fixed_views_inner(function, physical, Some(register_flags), scratch);
}

fn forward_fixed_views_inner(
    function: &mut SelectedFunction,
    physical: &ValidatedPhysicalRegisterModel,
    register_flags: Option<&mut Vec<bool>>,
    scratch: &mut ForwardFixedViewsScratch,
) {
    let vreg_count = function.virtual_registers.len();
    if function.blocks.is_empty() || vreg_count == 0 {
        return;
    }

    // Fast exit before allocating per-vreg analysis tables when no block with
    // at least 2 instructions contains any copy eligible for forwarding.
    let has_copy_candidate = function.blocks.iter().any(|block| {
        block.instructions.len() >= 2
            && block.instructions.iter().any(|inst| {
                matches!(
                    inst.kind,
                    SelectedInstructionKind::CopyI64
                        | SelectedInstructionKind::CopyFloat64
                        | SelectedInstructionKind::PackedCopy128Reg
                        | SelectedInstructionKind::PackedCopy256Reg
                        | SelectedInstructionKind::PackedCopy512Reg
                )
            })
    });
    if !has_copy_candidate {
        return;
    }

    if function.blocks.len() >= NONE_INDEX as usize
        || function
            .blocks
            .iter()
            .any(|block| block.instructions.len() >= NONE_INDEX as usize)
    {
        return;
    }

    scratch.vregs.clear();
    scratch.vregs.resize(vreg_count, VregForwardInfo::EMPTY);
    scratch.fixed_views_extra.clear();
    let vregs = &mut scratch.vregs;
    let fixed_views_extra = &mut scratch.fixed_views_extra;

    let mut has_entry_fixed_view = false;
    for vreg in &function.virtual_registers {
        if let Some(view) = vreg.entry_fixed_view {
            has_entry_fixed_view = true;
            record_fixed_view(vregs, fixed_views_extra, vreg.id, view);
        }
        if let VirtualRegisterOrigin::SpillAddress { register, .. } = vreg.origin {
            for target in [register, vreg.id] {
                if let Some(entry) = vregs.get_mut(target.0 as usize) {
                    entry.total_uses = entry.total_uses.saturating_add(2);
                    entry.flags |= FLAG_USED_IN_MULTIPLE_BLOCKS | FLAG_USE_AMBIGUOUS;
                }
            }
        }
    }

    let (entry_idx, entry_has_no_preds) = if has_entry_fixed_view {
        let block_index = function
            .blocks
            .iter()
            .position(|block| block.id == function.entry_block);
        let no_preds = block_index.is_some()
            && !function.blocks.iter().any(|block| {
                crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(
                    &block.terminator,
                )
                .iter()
                .any(|succ| succ.block == function.entry_block)
            });
        (block_index, no_preds)
    } else {
        (None, false)
    };
    let mut has_any_fixed_source = has_entry_fixed_view && entry_has_no_preds;

    for (b_idx, block) in function.blocks.iter().enumerate() {
        let b_idx_u32 = b_idx as u32;
        let term_idx = block.instructions.len();
        for (inst_idx, inst) in block
            .instructions
            .iter()
            .enumerate()
            .chain(std::iter::once((
                term_idx,
                terminator_instruction(&block.terminator),
            )))
        {
            let inst_idx_u32 = inst_idx as u32;
            for operand in &inst.operands {
                let reg_index = operand.virtual_register.0 as usize;
                if reg_index >= vreg_count {
                    continue;
                }
                if let Some(view) = operand.fixed_view {
                    record_fixed_view(vregs, fixed_views_extra, operand.virtual_register, view);
                    if operand.access == RegisterOperandAccess::Def
                        && operand.tied_to.is_none()
                        && !operand.early_clobber
                        && inst_idx < term_idx
                    {
                        has_any_fixed_source = true;
                    }
                }
                let entry = &mut vregs[reg_index];
                if matches!(
                    operand.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) {
                    entry.total_defs = entry.total_defs.saturating_add(1);
                }
                if !matches!(
                    operand.access,
                    RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                ) {
                    continue;
                }
                entry.total_uses = entry.total_uses.saturating_add(1);
                if entry.use_block == NONE_INDEX {
                    entry.use_block = b_idx_u32;
                } else if entry.use_block != b_idx_u32 {
                    entry.flags |= FLAG_USED_IN_MULTIPLE_BLOCKS;
                }
                if inst_idx == term_idx {
                    entry.flags |= FLAG_USED_IN_TERM;
                } else {
                    entry.max_non_term_use_idx = if entry.max_non_term_use_idx == NONE_INDEX {
                        inst_idx_u32
                    } else {
                        entry.max_non_term_use_idx.max(inst_idx_u32)
                    };
                }
                if operand.access == RegisterOperandAccess::Use
                    && operand.tied_to.is_none()
                    && !operand.early_clobber
                    && let Some(view) = operand.fixed_view
                {
                    if entry.single_fixed_use.is_some() {
                        entry.flags |= FLAG_USE_AMBIGUOUS;
                    } else {
                        entry.single_fixed_use = SingleFixedUse {
                            block: b_idx_u32,
                            inst: inst_idx_u32,
                            view,
                        };
                    }
                } else {
                    entry.flags |= FLAG_USE_AMBIGUOUS;
                }
            }
        }
        for succ in crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&block.terminator) {
            fn mark_edge_use(vregs: &mut [VregForwardInfo], reg: VirtualRegisterId) {
                if let Some(entry) = vregs.get_mut(reg.0 as usize) {
                    entry.total_uses = entry.total_uses.saturating_add(2);
                    entry.flags |= FLAG_USED_IN_MULTIPLE_BLOCKS | FLAG_USE_AMBIGUOUS;
                }
            }
            fn mark_edge_def(vregs: &mut [VregForwardInfo], reg: VirtualRegisterId) {
                if let Some(entry) = vregs.get_mut(reg.0 as usize) {
                    entry.total_defs = entry.total_defs.saturating_add(1);
                }
            }
            for binding in &succ.bindings {
                if let SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } = binding.transport
                {
                    mark_edge_use(vregs, argument);
                    mark_edge_def(vregs, parameter);
                }
            }
            for binding in &succ.structural_bindings {
                match binding.transport {
                    SelectedStructuralTransport::Address {
                        base: SelectedAddressBase::Register(reg),
                        ..
                    }
                    | SelectedStructuralTransport::ScalarReference {
                        base: SelectedAddressBase::Register(reg),
                        ..
                    }
                    | SelectedStructuralTransport::WholeValue { argument: reg, .. } => {
                        mark_edge_use(vregs, reg);
                    }
                    SelectedStructuralTransport::Address {
                        base: SelectedAddressBase::Local(_),
                        ..
                    }
                    | SelectedStructuralTransport::ScalarReference {
                        base: SelectedAddressBase::Local(_),
                        ..
                    }
                    | SelectedStructuralTransport::Unused => {}
                }
            }
            if let Some(case) = &succ.structural_case {
                if let SelectedCaseDispatchSource::Borrowed { pointer, .. } = case.source {
                    mark_edge_use(vregs, pointer);
                }
                for payload in &case.payloads {
                    match payload.transport {
                        SelectedCasePayloadTransport::Registers {
                            argument,
                            parameter,
                        } => {
                            mark_edge_use(vregs, argument);
                            mark_edge_def(vregs, parameter);
                        }
                        SelectedCasePayloadTransport::Unmaterialized { parameter } => {
                            mark_edge_def(vregs, parameter);
                        }
                        _ => {}
                    }
                }
            }
        }
    }

    if !has_any_fixed_source {
        return;
    }
    finish_fixed_views(fixed_views_extra);

    #[derive(Clone, Copy)]
    struct FixedSource {
        reg: VirtualRegisterId,     // Live vreg pinned to `fixed_view`.
        fixed_view: RegisterViewId, // Physical ABI register view holding `reg`.
    }

    #[derive(Clone, Copy)]
    struct FixedAlias {
        copy_reg: VirtualRegisterId, // Unpinned copy produced from `source_reg`.
        source_reg: VirtualRegisterId, // Original fixed-view vreg still live in `fixed_view`.
        fixed_view: RegisterViewId,  // Physical view that must remain unclobbered until forwarding.
        copy_inst_idx: u32, // Instruction index of `copy_reg = Copy(source_reg)` (candidate dead copy).
    }

    struct Rewrite {
        block_idx: u32,             // Block containing the argument/return copy to rewrite.
        inst_idx: u32,              // Instruction index of the rewritten copy.
        old_src: VirtualRegisterId, // Previous unpinned alias operand.
        new_src: VirtualRegisterId, // Forwarded fixed-view source operand.
        copy_inst_idx: u32, // Defining copy of `old_src`, eligible for removal if uses drop to 0.
    }

    let mut rewrites: Vec<Rewrite> = Vec::new();
    let mut fixed_sources: Vec<FixedSource> = Vec::new();
    let mut aliases: Vec<FixedAlias> = Vec::new();

    for (b_idx, block) in function.blocks.iter().enumerate() {
        let block_len = block.instructions.len();
        if block_len < 2 {
            continue;
        }
        let b_idx_u32 = b_idx as u32;
        fixed_sources.clear();
        aliases.clear();

        if entry_has_no_preds && entry_idx == Some(b_idx) {
            for vreg in &function.virtual_registers {
                let entry = vregs[vreg.id.0 as usize];
                if let Some(view) = vreg.entry_fixed_view
                    && entry.total_defs == 0
                    && entry.flags & (FLAG_USED_IN_MULTIPLE_BLOCKS | FLAG_USED_IN_TERM) == 0
                    && entry.use_block == b_idx_u32
                    && !fixed_sources.iter().any(|source_entry| {
                        source_entry.reg == vreg.id
                            || views_overlap(physical, source_entry.fixed_view, view)
                    })
                {
                    fixed_sources.push(FixedSource {
                        reg: vreg.id,
                        fixed_view: view,
                    });
                }
            }
        }

        for inst_index in 0..block_len {
            let idx_u32 = inst_index as u32;
            let inst = &block.instructions[inst_index];
            let is_pure_copy = matches!(
                inst.kind,
                SelectedInstructionKind::CopyI64
                    | SelectedInstructionKind::CopyFloat64
                    | SelectedInstructionKind::PackedCopy128Reg
                    | SelectedInstructionKind::PackedCopy256Reg
                    | SelectedInstructionKind::PackedCopy512Reg
            ) && inst.operands.len() == 2
                && inst.operands[0].access == RegisterOperandAccess::Use
                && inst.operands[1].access == RegisterOperandAccess::Def
                && inst.operands[0].fixed_view.is_none()
                && inst.operands[1].fixed_view.is_none()
                && inst.operands[0].tied_to.is_none()
                && inst.operands[1].tied_to.is_none()
                && !inst.operands[0].early_clobber
                && !inst.operands[1].early_clobber
                && inst.clobbers.is_empty()
                && inst.implicit_defs.is_empty()
                && inst.implicit_uses.is_empty();

            let mut forwarded_view: Option<RegisterViewId> = None;
            let mut recorded_copy_reg: Option<VirtualRegisterId> = None;

            if is_pure_copy {
                let source_reg = inst.operands[0].virtual_register;
                let destination_reg = inst.operands[1].virtual_register;
                let src_idx = source_reg.0 as usize;
                let dst_idx = destination_reg.0 as usize;
                if src_idx < vreg_count && dst_idx < vreg_count {
                    let src_vreg = &function.virtual_registers[src_idx];
                    let dst_vreg = &function.virtual_registers[dst_idx];
                    let src_info = vregs[src_idx];
                    let dst_info = vregs[dst_idx];

                    if let Some(source) = fixed_sources
                        .iter()
                        .copied()
                        .find(|source_entry| source_entry.reg == source_reg)
                    {
                        let already_targeting_same_view = dst_info.flags & FLAG_USE_AMBIGUOUS == 0
                            && dst_info.single_fixed_use.get().is_some_and(|(ub, _, uv)| {
                                ub == b_idx_u32 && uv == source.fixed_view
                            });
                        if !already_targeting_same_view
                            && dst_vreg.entry_fixed_view.is_none()
                            && src_vreg.class == dst_vreg.class
                            && src_vreg.scalar_type == dst_vreg.scalar_type
                            && src_info.flags & (FLAG_USED_IN_MULTIPLE_BLOCKS | FLAG_USED_IN_TERM)
                                == 0
                            && src_info.use_block == b_idx_u32
                            && !aliases.iter().any(|alias| {
                                alias.source_reg == source_reg
                                    || views_overlap(physical, alias.fixed_view, source.fixed_view)
                            })
                        {
                            aliases.push(FixedAlias {
                                copy_reg: destination_reg,
                                source_reg,
                                fixed_view: source.fixed_view,
                                copy_inst_idx: idx_u32,
                            });
                            recorded_copy_reg = Some(destination_reg);
                        }
                    } else if let Some(alias_pos) = aliases
                        .iter()
                        .position(|alias| alias.copy_reg == source_reg)
                    {
                        let alias = aliases[alias_pos];
                        let source_idx = alias.source_reg.0 as usize;
                        let source_vreg = &function.virtual_registers[source_idx];
                        let source_info = vregs[source_idx];
                        if dst_info.total_uses == 1
                            && dst_info.flags & (FLAG_USED_IN_MULTIPLE_BLOCKS | FLAG_USE_AMBIGUOUS)
                                == 0
                            && let Some((use_block_idx, use_idx, use_view)) =
                                dst_info.single_fixed_use.get()
                            && use_block_idx == b_idx_u32
                            && use_idx > idx_u32
                            && use_view == alias.fixed_view
                            && idx_u32.saturating_sub(alias.copy_inst_idx) as usize
                                <= MAX_FORWARD_WINDOW
                            && source_vreg.class == dst_vreg.class
                            && source_vreg.scalar_type == dst_vreg.scalar_type
                            && source_info.flags
                                & (FLAG_USED_IN_MULTIPLE_BLOCKS | FLAG_USED_IN_TERM)
                                == 0
                            && source_info.use_block == b_idx_u32
                            && (source_info.max_non_term_use_idx == NONE_INDEX
                                || source_info.max_non_term_use_idx < idx_u32)
                        {
                            let path_clear = ((inst_index + 1)..(use_idx as usize).min(block_len))
                                .all(|mid| {
                                    let mid_inst = &block.instructions[mid];
                                    !inst_clobbers_view(physical, mid_inst, alias.fixed_view)
                                        && mid_inst.operands.iter().all(|operand| {
                                            let op_view_clear =
                                                operand.fixed_view.is_none_or(|fixed_view| {
                                                    !views_overlap(
                                                        physical,
                                                        fixed_view,
                                                        alias.fixed_view,
                                                    )
                                                });
                                            let def_vreg_clear = !matches!(
                                                operand.access,
                                                RegisterOperandAccess::Def
                                                    | RegisterOperandAccess::UseDef
                                            ) || !vreg_fixed_views_overlap(
                                                physical,
                                                vregs,
                                                fixed_views_extra,
                                                operand.virtual_register,
                                                alias.fixed_view,
                                            );
                                            op_view_clear && def_vreg_clear
                                        })
                                });
                            if path_clear {
                                rewrites.push(Rewrite {
                                    block_idx: b_idx_u32,
                                    inst_idx: idx_u32,
                                    old_src: source_reg,
                                    new_src: alias.source_reg,
                                    copy_inst_idx: alias.copy_inst_idx,
                                });
                                vregs[src_idx].total_uses =
                                    vregs[src_idx].total_uses.saturating_sub(1);
                                vregs[source_idx].total_uses =
                                    vregs[source_idx].total_uses.saturating_add(1);
                                vregs[source_idx].max_non_term_use_idx = idx_u32;
                                aliases.remove(alias_pos);
                                fixed_sources.retain(|source_entry| {
                                    !views_overlap(
                                        physical,
                                        source_entry.fixed_view,
                                        alias.fixed_view,
                                    )
                                });
                                forwarded_view = Some(alias.fixed_view);
                            }
                        }
                    }
                }
            }

            // Invalidate aliases and fixed sources touched or clobbered by `inst`.
            if !aliases.is_empty() || !fixed_sources.is_empty() {
                if is_call(inst) {
                    aliases.clear();
                    fixed_sources.clear();
                } else {
                    if !inst.clobbers.is_empty() || !inst.implicit_defs.is_empty() {
                        if !aliases.is_empty() {
                            aliases.retain(|alias| {
                                !inst_clobbers_view(physical, inst, alias.fixed_view)
                            });
                        }
                        if !fixed_sources.is_empty() {
                            fixed_sources.retain(|source_entry| {
                                !inst_clobbers_view(physical, inst, source_entry.fixed_view)
                            });
                        }
                    }
                    for operand in &inst.operands {
                        if aliases.is_empty() && fixed_sources.is_empty() {
                            break;
                        }
                        if let Some(view) = operand.fixed_view {
                            if !aliases.is_empty() {
                                aliases.retain(|alias| {
                                    !views_overlap(physical, alias.fixed_view, view)
                                });
                            }
                            if !fixed_sources.is_empty() {
                                fixed_sources.retain(|source_entry| {
                                    !views_overlap(physical, source_entry.fixed_view, view)
                                });
                            }
                        }
                        if matches!(
                            operand.access,
                            RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                        ) {
                            let def_reg = operand.virtual_register;
                            if recorded_copy_reg != Some(def_reg) {
                                if !aliases.is_empty() {
                                    aliases.retain(|alias| {
                                        alias.copy_reg != def_reg && alias.source_reg != def_reg
                                    });
                                }
                                if !fixed_sources.is_empty() {
                                    fixed_sources
                                        .retain(|source_entry| source_entry.reg != def_reg);
                                }
                            }
                            if !aliases.is_empty() || !fixed_sources.is_empty() {
                                for_each_vreg_fixed_view(vregs, fixed_views_extra, def_reg, |fv| {
                                    if forwarded_view != Some(fv) {
                                        if !aliases.is_empty() {
                                            aliases.retain(|alias| {
                                                !views_overlap(physical, alias.fixed_view, fv)
                                            });
                                        }
                                        if !fixed_sources.is_empty() {
                                            fixed_sources.retain(|source_entry| {
                                                !views_overlap(
                                                    physical,
                                                    source_entry.fixed_view,
                                                    fv,
                                                )
                                            });
                                        }
                                    }
                                });
                            }
                        }
                    }
                }
            }

            // Record fixed-view `Def` results produced by `inst` (for example,
            // internal call return values in ABI registers) as fresh sources for
            // the rest of this block. Skip `NormalizedForeignCall` because its
            // immediately following result-normalization copy is contractually
            // required by `foreign_call_plans::results`.
            if matches!(
                inst.kind,
                SelectedInstructionKind::NormalizedForeignCall { .. }
            ) {
                continue;
            }
            for operand in &inst.operands {
                if operand.access == RegisterOperandAccess::Def
                    && operand.tied_to.is_none()
                    && !operand.early_clobber
                    && let Some(view) = operand.fixed_view
                {
                    let def_reg = operand.virtual_register;
                    let def_idx = def_reg.0 as usize;
                    if def_idx < vreg_count {
                        let def_info = vregs[def_idx];
                        if def_info.total_defs == 1
                            && !function.virtual_registers[def_idx]
                                .origin
                                .is_entry_defined()
                            && function.virtual_registers[def_idx]
                                .entry_fixed_view
                                .is_none()
                            && def_info.flags & (FLAG_USED_IN_MULTIPLE_BLOCKS | FLAG_USED_IN_TERM)
                                == 0
                            && def_info.use_block == b_idx_u32
                            && !fixed_sources.iter().any(|source_entry| {
                                source_entry.reg == def_reg
                                    || views_overlap(physical, source_entry.fixed_view, view)
                            })
                        {
                            fixed_sources.push(FixedSource {
                                reg: def_reg,
                                fixed_view: view,
                            });
                        }
                    }
                }
            }
        }
    }

    if rewrites.is_empty() {
        return;
    }

    let mut candidate_dead_copies: Vec<(u32, u32)> = Vec::new();
    for rewrite in rewrites {
        function.blocks[rewrite.block_idx as usize].instructions[rewrite.inst_idx as usize]
            .operands[0]
            .virtual_register = rewrite.new_src;
        let old_idx = rewrite.old_src.0 as usize;
        if vregs[old_idx].total_uses == 0
            && vregs[old_idx].total_defs == 1
            && !function.virtual_registers[old_idx]
                .origin
                .is_entry_defined()
        {
            candidate_dead_copies.push((rewrite.block_idx, rewrite.copy_inst_idx));
        }
    }

    if candidate_dead_copies.is_empty() {
        return;
    }

    let mem_inst_ids: Vec<SelectedInstructionId> = if function.memory_accesses.is_empty() {
        Vec::new()
    } else {
        let mut ids: Vec<SelectedInstructionId> = function
            .memory_accesses
            .iter()
            .map(|access| access.instruction)
            .collect();
        if !ids.is_sorted() {
            ids.sort_unstable();
        }
        ids
    };

    if !candidate_dead_copies.is_sorted() {
        candidate_dead_copies.sort_unstable();
    }
    candidate_dead_copies.dedup();

    let protected_foreign_ops: Vec<semantic_vocabulary::OperationId> = if function
        .normalized_foreign_calls
        .is_empty()
    {
        Vec::new()
    } else {
        let mut ops = crate::instruction_selection::selection::view_descriptor_loads::collect_foreign_call_operations(function);
        if ops.len() > 1 {
            if !ops.is_sorted() {
                ops.sort_unstable();
            }
            ops.dedup();
        }
        ops
    };

    let has_settlements = !function.boundary_settlements.is_empty();
    let origin_index =
        selected_instructions::compaction::OriginInstructionIndex::from_function(function);
    let mut settlement_remaps: Vec<(SelectedBlockId, Vec<u32>)> = Vec::new();
    let mut any_removed = false;

    let mut position = 0usize;
    let mut remove_indices: Vec<bool> = Vec::new();
    while position < candidate_dead_copies.len() {
        let b_idx_u32 = candidate_dead_copies[position].0;
        let b_idx = b_idx_u32 as usize;
        let block_id = function.blocks[b_idx].id;
        let block_len = function.blocks[b_idx].instructions.len();
        remove_indices.clear();
        remove_indices.resize(block_len, false);
        let mut block_removed = false;
        while position < candidate_dead_copies.len()
            && candidate_dead_copies[position].0 == b_idx_u32
        {
            let copy_idx = candidate_dead_copies[position].1 as usize;
            position += 1;
            let inst = &function.blocks[b_idx].instructions[copy_idx];
            let anchored_by_settlement = has_settlements
                && function.boundary_settlements.iter().any(|source_entry| {
                    source_entry.block == block_id
                        && source_entry.instruction_index as usize == copy_idx
                });
            let origin_blocked = match inst
                .operands
                .iter()
                .find(|operand| operand.access == RegisterOperandAccess::Def)
            {
                Some(def_op) => origin_index.has_other(inst.id, def_op.virtual_register),
                None => origin_index.has_any(inst.id),
            };
            let foreign_op_protected = !protected_foreign_ops.is_empty()
                && inst
                    .provenance
                    .operations
                    .iter()
                    .any(|operation| protected_foreign_ops.binary_search(operation).is_ok());
            if inst.provenance.work.is_empty()
                && !inst.provenance.has_any_obligations()
                && inst.provenance.edges.is_empty()
                && inst.implicit_uses.is_empty()
                && inst.implicit_defs.is_empty()
                && inst.clobbers.is_empty()
                && !anchored_by_settlement
                && !origin_blocked
                && !foreign_op_protected
                && mem_inst_ids.binary_search(&inst.id).is_err()
            {
                remove_indices[copy_idx] = true;
                block_removed = true;
            }
        }
        if !block_removed {
            continue;
        }
        any_removed = true;
        if has_settlements
            && function
                .boundary_settlements
                .iter()
                .any(|source_entry| source_entry.block == block_id)
        {
            let mut prefix = Vec::with_capacity(block_len + 1);
            let mut kept = 0u32;
            for &gone in &remove_indices {
                prefix.push(kept);
                if !gone {
                    kept += 1;
                }
            }
            prefix.push(kept);
            settlement_remaps.push((block_id, prefix));
        }
        let mut cursor = 0usize;
        function.blocks[b_idx].instructions.retain(|_| {
            let keep = !remove_indices[cursor];
            cursor += 1;
            keep
        });
    }

    if !any_removed {
        return;
    }

    if !settlement_remaps.is_empty() {
        if !settlement_remaps.is_sorted_by_key(|(block_id, _)| *block_id) {
            settlement_remaps.sort_unstable_by_key(|(block_id, _)| *block_id);
        }
        let contracts = std::sync::Arc::make_mut(&mut function.contracts);
        for settlement in &mut contracts.boundary_settlements {
            if let Ok(position) =
                settlement_remaps.binary_search_by_key(&settlement.block, |(block_id, _)| *block_id)
                && let Some(&mapped) = settlement_remaps[position]
                    .1
                    .get(settlement.instruction_index as usize)
            {
                settlement.instruction_index = mapped;
            }
        }
    }
    if let Some(flags) = register_flags {
        selected_instructions::compaction::prune_dead_metadata_with_register_flags(function, flags);
    } else {
        selected_instructions::compaction::prune_dead_metadata(function);
    }
    selected_instructions::compaction::renumber_function(function);
}
