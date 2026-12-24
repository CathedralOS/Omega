//! Specialize canonical 176-byte AArch64 `VectorCopyBytes` rows in place when
//! the incoming count register holds a known constant within the basic block.

use crate::post_alloc_opt::aarch64::decode::decode_aarch64;
use machine_code::{FunctionFragment, FunctionFragmentControlProvenance as Control};
use selected_instructions::MachineAlternativeFamily;

/// Walk every basic block tracking 64-bit integer constants (`movz`, `movk`,
/// and `mov xD, xS` copies) and delegate each `VectorCopyBytes` row to
/// `isa_aarch64::specialize_aarch64_vector_byte_loop`.
pub(in crate::post_alloc_opt) fn fold(fragment: &mut FunctionFragment) -> bool {
    let mut changed = false;
    for block in &mut fragment.blocks {
        let mut constants: [Option<u64>; 31] = [None; 31];
        for row in &mut block.instructions {
            if row.bytes.is_empty() {
                continue;
            }
            if row.branch.is_some()
                || !matches!(row.control, Control::None)
                || row.internal_machine_fixup.is_some()
                || row.normalized_foreign_call_fixup.is_some()
            {
                constants = [None; 31];
                continue;
            }
            // Canonical `ZeroBytes` preserves `dst` and `count`, clobbering only
            // its `cur` scratch register and `nzcv`. Retain `count` so a
            // following `VectorCopyBytes` of the same size specializes too.
            if row.alternative.family == MachineAlternativeFamily::ZeroBytes
                && row.bytes.len() >= 16
                && row.bytes.len() % 4 == 0
            {
                let w0 = u32::from_le_bytes(row.bytes[0..4].try_into().unwrap());
                let w1 = u32::from_le_bytes(row.bytes[4..8].try_into().unwrap());
                if (w0 & 0xffe0_ffe0) == 0xd280_0400 && (w1 & 0xffe0_fc1f) == 0xeb00_001f {
                    let cur = (w0 & 0x1f) as usize;
                    let count = ((w1 >> 16) & 0x1f) as usize;
                    if cur < 31 && count < 31 && cur != count {
                        let count_val = constants[count];
                        constants = [None; 31];
                        constants[count] = count_val;
                        continue;
                    }
                }
                constants = [None; 31];
                continue;
            }
            if row.alternative.family == MachineAlternativeFamily::VectorCopyBytes
                && row.bytes.len() == 176
            {
                let mut loop_bytes = row.bytes.to_vec();
                let preserved = isa_aarch64::specialize_aarch64_vector_byte_loop(
                    row.alternative,
                    &mut loop_bytes,
                    &constants,
                );
                if let Some(count_reg) = preserved {
                    let count_val = constants[count_reg];
                    row.bytes = loop_bytes.into();
                    constants = [None; 31];
                    constants[count_reg] = count_val;
                    changed = true;
                } else {
                    constants = [None; 31];
                }
                continue;
            }
            if row.bytes.len() % 4 != 0 {
                constants = [None; 31];
                continue;
            }
            for chunk in row.bytes.as_chunks::<4>().0 {
                let word = u32::from_le_bytes(*chunk);
                let rd = (word & 0x1f) as usize;
                // 64-bit `movz xD, #imm16, lsl #hw*16`: 0xd280_0000
                if word & 0xff80_0000 == 0xd280_0000 {
                    if rd < 31 {
                        let hw = ((word >> 21) & 3) * 16;
                        let imm16 = u64::from((word >> 5) & 0xffff);
                        constants[rd] = Some(imm16 << hw);
                    }
                    continue;
                }
                // 64-bit `movk xD, #imm16, lsl #hw*16`: 0xf280_0000
                if word & 0xff80_0000 == 0xf280_0000 {
                    if rd < 31 {
                        let hw = ((word >> 21) & 3) * 16;
                        let imm16 = u64::from((word >> 5) & 0xffff);
                        constants[rd] =
                            constants[rd].map(|prev| (prev & !(0xffff_u64 << hw)) | (imm16 << hw));
                    }
                    continue;
                }
                // 64-bit `mov xD, xM` (`orr xD, xzr, xM`): 0xaa00_03e0
                if word & 0xffe0_ffe0 == 0xaa00_03e0 {
                    let rm = ((word >> 16) & 0x1f) as usize;
                    if rd < 31 {
                        constants[rd] = if rm < 31 { constants[rm] } else { Some(0) };
                    }
                    continue;
                }
                let decoded = decode_aarch64(word);
                if decoded.is_barrier {
                    constants = [None; 31];
                    break;
                }
                let mut gpr_writes = (decoded.writes as u32) & 0x7fff_ffff;
                while gpr_writes != 0 {
                    let bit = gpr_writes.trailing_zeros() as usize;
                    constants[bit] = None;
                    gpr_writes &= gpr_writes - 1;
                }
            }
        }
    }
    changed
}
