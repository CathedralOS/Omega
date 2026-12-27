//! Full-width memory operands within a single control-flow region.

use super::{
    EncodedInsn16, FunctionFragmentInstructionSpan, MemAccess, MemLoc, decode_x86_64,
    gpr_dead_after_or_scan, next_non_empty,
};

/// EVEX.66.0F packed operations with full memory tuples for either W bit.
/// The common VEX/EVEX fold decides which operands may commute.
pub(super) fn evex_packed_integer(opcode: u8) -> bool {
    matches!(
        opcode,
        0xd5 // mullw
        | 0xd8..=0xe0 // saturated subtract, min/max, logic, saturated add, average
        | 0xe3..=0xe5 // avgw, mulhuw, mulhw
        | 0xe8..=0xef // signed saturation, min/max, logic
        | 0xf5 // maddwd
        | 0xf8 | 0xf9 | 0xfc | 0xfd // sub/add bytes and words
    )
}

/// Keep the arithmetic width, immediate bits and sign extension unchanged.
/// Both MOVs preserve flags, so even a following carry reader is safe.
pub(super) fn fold_stack_update(
    region: &mut [FunctionFragmentInstructionSpan],
    index: usize,
    load: super::GprMemLoad,
    live_gpr_at_end: u16,
    live_after: &[u32],
) -> bool {
    let Some((4, offset)) = load.addr.base_and_offset() else {
        return false;
    };
    let Some(arithmetic) = next_non_empty(region, index + 1) else {
        return false;
    };
    let Some(store) = next_non_empty(region, arithmetic + 1) else {
        return false;
    };
    let bytes = region[arithmetic].bytes.as_slice();
    let (rex, body) = match bytes {
        [prefix @ 0x40..=0x4f, rest @ ..] => (*prefix, rest),
        _ => (0, bytes),
    };
    if load.dst == 4 || (rex & 8 != 0) != load.is_64 {
        return false;
    }
    let (opcode, extension, immediate) = match body {
        [opcode @ (0x81 | 0x83), modrm, immediate @ ..]
            if modrm >> 6 == 3
                && (modrm & 7) | ((rex & 1) << 3) == load.dst
                && matches!((modrm >> 3) & 7, 0 | 5)
                && immediate.len() == if *opcode == 0x81 { 4 } else { 1 } =>
        {
            (*opcode, (modrm >> 3) & 7, immediate)
        }
        [opcode @ (0x05 | 0x2d), immediate @ ..] if load.dst == 0 && immediate.len() == 4 => {
            (0x81, if *opcode == 0x05 { 0 } else { 5 }, immediate)
        }
        _ => return false,
    };
    let slot = MemLoc::BaseOffset {
        base: 4,
        offset,
        size: if load.is_64 { 8 } else { 4 },
    };
    let write = decode_x86_64(&region[store].bytes);
    if write.mem != MemAccess::Store(slot)
        || write.reads != (1 << 4) | (1 << load.dst)
        || !gpr_dead_after_or_scan(region, store, load.dst, live_gpr_at_end, live_after)
    {
        return false;
    }
    let mut result = EncodedInsn16::empty();
    if load.is_64 {
        result.push(0x48);
    }
    result.push(opcode);
    load.addr.emit(extension, &mut result);
    result.extend_from_slice(immediate);
    region[index].bytes.clear();
    region[arithmetic].bytes.clear();
    result.write_into(&mut region[store].bytes);
    true
}
