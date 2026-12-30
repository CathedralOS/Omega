// AArch64 sibling indexed-access common-base factoring.
// Mirrors Omega `addressing/address-mode-fold/common_base.omg`.

use super::*;

#[derive(Default)]
pub(super) struct CommonBaseScratch {
    settled_blocks: StampSet,
    use_counts: StampMap<usize>,
    offsets: StampMap<(VirtualRegisterId, u32)>,
    folded_uses: StampMap<usize>,
    candidates: ScratchArena<CommonBaseAccess>,
    insertions: ScratchArena<(usize, SelectedInstruction)>,
    original: ScratchArena<SelectedInstruction>,
}

struct CommonBaseAccess {
    address: (VirtualRegisterId, VirtualRegisterId, u8),
    instruction: usize,
    old_index: VirtualRegisterId,
    kind: SelectedInstructionKind,
    constraint: RegisterConstraintKey,
}

fn aarch64_index_offset(kind: SelectedInstructionKind) -> Option<u32> {
    #[allow(clippy::wildcard_enum_match_arm)] // Only immediate additions seed index factoring.
    match kind {
        SelectedInstructionKind::AddressOffset { byte_offset } => Some(byte_offset),
        SelectedInstructionKind::WrappingAddI64Immediate { offset } => u32::try_from(offset).ok(),
        SelectedInstructionKind::ExactAddI64Immediate { immediate, .. } => {
            match immediate.into_integer_value() {
                IntegerValue::Unsigned(offset) => u32::try_from(offset).ok(),
                IntegerValue::Signed(offset) => u32::try_from(offset).ok(),
            }
        }
        _ => None,
    }
}

fn aarch64_immediate_access(
    kind: SelectedInstructionKind,
    index_offset: u32,
    keys: &SelectedConstraintKeys,
) -> Option<(u8, SelectedInstructionKind, RegisterConstraintKey)> {
    use SelectedInstructionKind as Kind;
    #[allow(clippy::wildcard_enum_match_arm)]
    // Only scalar register-offset forms have counterparts here.
    let (width, scale, store) = match kind {
        Kind::Load8Indexed => (1, 1, false),
        Kind::Load16Indexed => (2, 2, false),
        Kind::Load32Indexed => (4, 4, false),
        Kind::Load64Indexed => (8, 8, false),
        Kind::LoadIndexed {
            byte_size,
            scale,
            byte_offset: 0,
            signed: false,
        } => (byte_size, scale, false),
        Kind::StoreIndexed {
            byte_size,
            scale,
            byte_offset: 0,
        } => (byte_size, scale, true),
        _ => return None,
    };
    if !matches!(width, 1 | 2 | 4 | 8) || (scale != 1 && scale != width) {
        return None;
    }
    let byte_offset = index_offset.checked_mul(u32::from(scale))?;
    let width_bytes = u32::from(width);
    if !byte_offset.is_multiple_of(width_bytes) || byte_offset / width_bytes > 4095 {
        return None;
    }
    let (kind, key) = match (store, width) {
        (true, _) => (
            Kind::Store {
                byte_offset,
                byte_size: width,
            },
            keys.store,
        ),
        (false, 1) => (Kind::Load8 { byte_offset }, keys.load8),
        (false, 2) => (Kind::Load16 { byte_offset }, keys.load16),
        (false, 4) => (Kind::Load32 { byte_offset }, keys.load32),
        (false, 8) => (Kind::Load64 { byte_offset }, keys.load64),
        _ => unreachable!(),
    };
    Some((scale, kind, key?))
}

/// Share `base + (index << shift)` across scalar accesses to `index + k`.
/// Keep each memory instruction at its original position. The caller's DCE
/// removes index additions whose results have no remaining uses.
pub(super) fn fold_aarch64_common_base(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    is_multi_def: &impl Fn(VirtualRegisterId) -> bool,
    can_fold: impl Fn(&SelectedInstruction) -> bool,
    mut alloc_scratch: impl FnMut(SelectedInstructionId, u16) -> VirtualRegisterId,
    scratch: &mut CommonBaseScratch,
) -> bool {
    let Some(add_row) = environment.constraint(keys.add_i64) else {
        return false;
    };
    if add_row.operands.len() != 3
        || add_row
            .operands
            .iter()
            .any(|operand| operand.fixed_view.is_some() || operand.tied_to.is_some())
        || !add_row.implicit_uses.is_empty()
        || !add_row.implicit_defs.is_empty()
        || !add_row.clobbers.is_empty()
    {
        return false;
    }

    let has_any_indexed_pair_candidate = function.blocks.iter().any(|block| {
        let mut count = 0usize;
        for inst in &block.instructions {
            if matches!(
                inst.kind,
                SelectedInstructionKind::Load8Indexed
                    | SelectedInstructionKind::Load16Indexed
                    | SelectedInstructionKind::Load32Indexed
                    | SelectedInstructionKind::Load64Indexed
                    | SelectedInstructionKind::LoadIndexed {
                        byte_offset: 0,
                        signed: false,
                        ..
                    }
                    | SelectedInstructionKind::StoreIndexed { byte_offset: 0, .. }
            ) {
                count += 1;
                if count >= 2 {
                    return true;
                }
            }
        }
        false
    });
    if !has_any_indexed_pair_candidate {
        return false;
    }

    let settled_blocks = &mut scratch.settled_blocks;
    let has_settlements = cleanup::collect_settled_blocks_into(function, settled_blocks);
    let use_counts = &mut scratch.use_counts;
    cleanup::collect_vreg_use_counts_into(function, use_counts);
    let mut next_instruction = function
        .blocks
        .iter()
        .flat_map(block_instructions)
        .map(|inst| inst.id.0)
        .max()
        .unwrap_or(0)
        + 1;
    let offsets = &mut scratch.offsets;
    let candidates = scratch.candidates.reset();
    let folded_uses = &mut scratch.folded_uses;
    let insertions = scratch.insertions.reset();
    let mut changed = false;

    for block in &mut function.blocks {
        // Settlement positions are indexed within the original block.
        if has_settlements && settled_blocks.contains(block.id.0) {
            continue;
        }
        offsets.clear();
        candidates.clear();
        for (instruction, inst) in block.instructions.iter().enumerate() {
            if !can_fold(inst) {
                continue;
            }
            if let [source, destination] = inst.operands.as_slice()
                && let Some(offset) = aarch64_index_offset(inst.kind)
                && !is_multi_def(source.virtual_register)
                && !is_multi_def(destination.virtual_register)
                && source.virtual_register != destination.virtual_register
            {
                offsets.insert(
                    destination.virtual_register.0,
                    (source.virtual_register, offset),
                );
            }
            let [base, index_operand, _] = inst.operands.as_slice() else {
                continue;
            };
            let base = base.virtual_register;
            let old_index = index_operand.virtual_register;
            if is_multi_def(base) || is_multi_def(old_index) {
                continue;
            }
            let (index, offset) = offsets.get(old_index.0).copied().unwrap_or((old_index, 0));
            if let Some((scale, kind, constraint)) =
                aarch64_immediate_access(inst.kind, offset, keys)
                && let Some(row) = environment.constraint(constraint)
                && row.operands.len() == 2
                && row.implicit_uses == inst.implicit_uses
                && row.implicit_defs == inst.implicit_defs
                && row.clobbers == inst.clobbers
            {
                candidates.push(CommonBaseAccess {
                    address: (base, index, scale),
                    instruction,
                    old_index,
                    kind,
                    constraint,
                });
            }
        }

        if !candidates.is_sorted_by_key(|access| (access.address, access.instruction)) {
            candidates.sort_unstable_by_key(|access| (access.address, access.instruction));
        }
        for group in candidates.chunk_by(|left, right| left.address == right.address) {
            if group.len() < 2 {
                continue;
            }
            let (base, index, scale) = group[0].address;
            // Pay for the shared ADD with at least one dead index ADD. A result
            // used outside this group remains live, including on outgoing edges.
            folded_uses.clear();
            for access in group.iter().filter(|access| access.old_index != index) {
                *folded_uses.get_or_insert_with(access.old_index.0, || 0) += 1;
            }
            if !group.iter().any(|access| {
                let id = access.old_index.0;
                folded_uses.contains_key(id) && folded_uses.get(id) == use_counts.get(id)
            }) {
                continue;
            }

            // At the first access both inputs are available, and because they
            // are single-def values the sum still holds at every later access.
            let id = SelectedInstructionId(next_instruction);
            next_instruction += 1;
            let shared = alloc_scratch(id, 2);
            let kind = if scale == 1 {
                SelectedInstructionKind::WrappingAddI64
            } else {
                SelectedInstructionKind::AddShiftedLeftI64 {
                    shift: scale.trailing_zeros() as u8,
                }
            };
            insertions.push((
                group[0].instruction,
                SelectedInstruction {
                    id,
                    kind,
                    constraint: keys.add_i64,
                    operands: make_operands(add_row, &[base, index, shared]).into(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                },
            ));
            for access in group {
                let inst = &mut block.instructions[access.instruction];
                let val_or_dst = inst.operands[2].virtual_register;
                let row = environment
                    .constraint(access.constraint)
                    .expect("admitted immediate access");
                inst.kind = access.kind;
                inst.constraint = access.constraint;
                inst.operands = make_operands(row, &[shared, val_or_dst]).into();
            }
        }

        if !insertions.is_empty() {
            changed = true;
            if !insertions.is_sorted_by_key(|(position, _)| *position) {
                insertions.sort_unstable_by_key(|(position, _)| *position);
            }
            block.instructions.reserve(insertions.len());
            let original = scratch.original.reset();
            original.append(&mut block.instructions);
            let mut original = original.drain(..);
            let mut copied = 0;
            for (position, add) in insertions.drain(..) {
                block
                    .instructions
                    .extend(original.by_ref().take(position - copied));
                block.instructions.push(add);
                copied = position;
            }
            block.instructions.extend(original);
        }
    }
    changed
}
