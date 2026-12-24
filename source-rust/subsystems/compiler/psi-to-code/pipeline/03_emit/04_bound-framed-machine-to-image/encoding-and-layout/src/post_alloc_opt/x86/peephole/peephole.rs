// Local x86-64 post-allocation peephole pass over straight-line regions before
// latency scheduling and `frame_application::patch_branches`.
//
// Every rewrite preserves exact GPR and `RFLAGS` semantics:
// 1. Elide redundant `cmp`/`test` across flag-preserving instructions and
//    `test r64, r64` after 64-bit `and`/`or`/`xor` into the same register.
// 2. Rewrite `mov r32, 0` (or `movq $0, r64`) to `xor r32, r32` when `RFLAGS`
//    is dead, and fold `mov + alu` into 3-address `lea`.
// 3. Collapse double-negation `sete; movzbl; test; sete; movzbl` into
//    `setne; movzbl` when `RFLAGS` is dead.
// 4. Fold `lea addr, %tmp; mem_op (%tmp)` -> `mem_op addr`, VEX vector loads
//    into VEX ALU, and scalar `mov mem, %tmp` into ALU/`cmp`/`imul`.
// 5. Fuse multi-limb carry sequences (`setb; movzbl; lea/sub`) into `adc`/`sbb`
//    and forward consecutive XMM stack-lane stores into YMM reloads.
// 6. Reuse unchanged stack values and fold self-extensions into their producers.

use crate::post_alloc_opt::aarch64::decode::{MemAccess, MemLoc, REG_FLAGS};
use crate::post_alloc_opt::x86::decode::decode_x86_64;
use machine_code::FunctionFragmentInstructionSpan;
use selected_instructions::MachineAlternativeFamily;

mod carry;
mod codec;
mod memory_folding;
mod memory_folds;
mod vex_simd;

#[cfg(test)]
mod vector_tests;

pub(in crate::post_alloc_opt) use carry::fuse_carry;
pub(in crate::post_alloc_opt) use codec::is_partial_gpr_write;
pub(in crate::post_alloc_opt) use memory_folding::fold_masked_shifts;
pub(in crate::post_alloc_opt) use vex_simd::{
    VexMemEffect, classify_vex_simd_mem, decode_vex_simd_gpr_reads, forward_stack_lanes,
};

use codec::*;
use memory_folding::*;
use vex_simd::*;

#[cfg(test)]
pub(in crate::post_alloc_opt) fn optimize_x86_64_region(
    region: &mut [FunctionFragmentInstructionSpan],
    flags_dead_at_end: bool,
    live_gpr_at_end: u16,
) -> bool {
    optimize_with_branch(region, flags_dead_at_end, live_gpr_at_end, None)
}

/// The optional branch is the only remaining reader at the region exit.
/// Keep flags live for every rewrite that does not inspect its condition.
pub(in crate::post_alloc_opt) fn optimize_with_branch(
    region: &mut [FunctionFragmentInstructionSpan],
    flags_dead_at_end: bool,
    live_gpr_at_end: u16,
    final_branch: Option<&[u8]>,
) -> bool {
    let mut changed = false;
    let len = region.len();
    let mut flags_cursor = FlagsLivenessCursor::default();

    // Pass 1a: Collapse `sete; movzbl; test; sete; movzbl` -> `setne; movzbl`,
    // elide redundant `cmp`/`test` across flag-preserving instructions (including
    // `test r64, r64` after `and`/`or`/`xor` into `r64`).
    let mut known_flags: Option<KnownFlagOp> = None;
    let mut i = 0;
    while i < len {
        if region[i].bytes.is_empty() {
            i += 1;
            continue;
        }
        #[cfg(feature = "elide-self-cmov")]
        if is_conditional_self_move64(&region[i].bytes) {
            region[i].bytes.clear();
            changed = true;
            flags_cursor.valid = false;
            i += 1;
            continue;
        }
        if region[i].bytes.len() >= 10 && specialize_bit_scan(region, i) {
            changed = true;
            flags_cursor.valid = false;
            known_flags = None;
            i += 1;
            continue;
        }
        // Double-negation collapse: 5 consecutive instructions.
        if i + 4 < len
            && let Some(r) = match_sete_r8(&region[i].bytes)
            && match_movzbl_same_reg(&region[i + 1].bytes, r)
            && match_test_r64_self(&region[i + 2].bytes) == Some(r)
            && match_sete_r8(&region[i + 3].bytes) == Some(r)
            && match_movzbl_same_reg(&region[i + 4].bytes, r)
            && flags_cursor.is_dead_from(region, i + 5, flags_dead_at_end)
        {
            flip_sete_to_setne(&mut region[i].bytes);
            region[i + 2].bytes.clear();
            region[i + 3].bytes.clear();
            region[i + 4].bytes.clear();
            changed = true;
            flags_cursor.valid = false;
            known_flags = None;
            i += 5;
            continue;
        }
        // Redundant `test r64, r64` after BMI1 `blsr r64, r64` (sets ZF = dst==0, SF = sign, OF = 0; PF/AF undefined).
        if let Some(tested_reg) = match_test_r64_self(&region[i].bytes)
            && i > 0
            && let Some(blsr_dst) = {
                let mut prev = i;
                let mut found = None;
                while prev > 0 {
                    prev -= 1;
                    if region[prev].bytes.is_empty() {
                        continue;
                    }
                    found = match_bmi1_blsr_dst(&region[prev].bytes);
                    break;
                }
                found
            }
            && blsr_dst == tested_reg
            && blsr_zf_suffices(&region[i + 1..], flags_dead_at_end, final_branch)
        {
            region[i].bytes.clear();
            changed = true;
            flags_cursor.valid = false;
            i += 1;
            continue;
        }
        // Redundant `cmp`/`test` elision across flag-preserving instructions.
        if let Some(dep_gprs) = match_pure_reg_cmp_or_test(&region[i].bytes) {
            let is_redundant = match known_flags {
                Some(KnownFlagOp::ExactRegCmpOrTest {
                    len: klen,
                    ref bytes,
                    ..
                }) => region[i].bytes.as_slice() == &bytes[..usize::from(klen)],
                Some(KnownFlagOp::Result {
                    register,
                    wide,
                    logical,
                }) => {
                    let (test_wide, instruction) = scalar_operands(&region[i].bytes);
                    let self_test = matches!(instruction, [0x85, _]);
                    dep_gprs == 1 << register
                        && wide == test_wide
                        && (self_test
                            || matches!(
                                instruction,
                                [0x83, 0xf8..=0xff, 0] | [0x81, 0xf8..=0xff, 0, 0, 0, 0]
                            ))
                        && ((logical && self_test)
                            || result_flags_suffice(
                                &region[i + 1..],
                                flags_dead_at_end,
                                final_branch,
                                logical,
                            ))
                }
                None => false,
            };
            if is_redundant {
                region[i].bytes.clear();
                changed = true;
                flags_cursor.valid = false;
                i += 1;
                continue;
            }
            if region[i].bytes.len() <= 15 {
                let mut buf = [0u8; 15];
                buf[..region[i].bytes.len()].copy_from_slice(&region[i].bytes);
                known_flags = Some(KnownFlagOp::ExactRegCmpOrTest {
                    len: region[i].bytes.len() as u8,
                    bytes: buf,
                    dep_gprs,
                });
            } else {
                known_flags = None;
            }
            i += 1;
            continue;
        }
        // Update `known_flags` for non-cmp/test instructions.
        if let Some(result) = scalar_result_flags(&region[i].bytes) {
            known_flags = Some(result);
        } else if let Some(kf) = known_flags {
            let preserves_flags = region[i].bytes.as_slice() == [0xc5, 0xf8, 0x77]
                || decode_vex_simd_gpr_reads(&region[i].bytes).is_some();
            if !preserves_flags {
                let d = crate::post_alloc_opt::x86::decode::decode_liveness(&region[i].bytes);
                if d.is_barrier
                    || (d.writes & REG_FLAGS) != 0
                    || ((d.writes as u16) & kf.dep_gprs()) != 0
                {
                    known_flags = None;
                }
            }
        }
        i += 1;
    }

    // Pass 1b: Collapse `mov %rA, %rB; and $imm/%rC, %rB` -> `test $imm/%rC, %rA`
    // (and dead-dst `and $imm8, %rB` -> `testb $imm8, %rB`) when `%rB` is dead afterward.
    let mut i = 0;
    while i < len {
        if region[i].bytes.is_empty() {
            i += 1;
            continue;
        }
        if let Some(j) = next_non_empty(region, i + 1)
            && let Some((src, dst)) = match_mov_r64_r64(&region[i].bytes)
            && dst != 4
        {
            if let Some((and_dst, imm)) = match_and64_imm(&region[j].bytes)
                && and_dst == dst
                && is_gpr_dead_from(region, j + 1, dst, live_gpr_at_end)
            {
                region[i].bytes.clear();
                encode_test64_imm(src, imm, &mut region[j].bytes);
                changed = true;
                i = j + 1;
                continue;
            }
            if let Some((and_dst, and_src)) = match_and64_reg_reg(&region[j].bytes)
                && and_dst == dst
                && is_gpr_dead_from(region, j + 1, dst, live_gpr_at_end)
            {
                let rhs = if and_src == dst { src } else { and_src };
                region[i].bytes.clear();
                encode_test64_reg(rhs, src, &mut region[j].bytes);
                changed = true;
                i = j + 1;
                continue;
            }
        }
        if let Some((and_dst, imm)) = match_and64_imm(&region[i].bytes)
            && (0..=0x7f).contains(&imm)
            && is_gpr_dead_from(region, i + 1, and_dst, live_gpr_at_end)
        {
            encode_test64_imm(and_dst, imm, &mut region[i].bytes);
            changed = true;
        }
        i += 1;
    }

    // Pass 1b2: Forward `mov %rA, %rB` copy-folding when `%rB` is dead afterward
    // (`mov %rB, %rC`, `mov %rB, mem`, or `cmp`/`test`/`add`/`sub`/`and`/`or`/`xor`
    // reading `%rB` as a non-modified operand).
    let mut i = 0;
    while i < len {
        if region[i].bytes.is_empty() {
            i += 1;
            continue;
        }
        if let Some(j) = next_non_empty(region, i + 1)
            && let Some((src, dst)) = match_mov_r64_r64(&region[i].bytes)
            && src != dst
            && dst != 4
        {
            // Copying back cannot change the source, even when both
            // registers remain live. Keep the first definition in that case.
            if match_mov_r64_r64(&region[j].bytes) == Some((dst, src)) {
                region[j].bytes.clear();
                changed = true;
                continue;
            }
            if let Some((rewritten, overwrites_dst)) =
                try_fold_mov_r64_into_next(&region[j].bytes, src, dst)
                && (overwrites_dst || is_gpr_dead_from(region, j + 1, dst, live_gpr_at_end))
            {
                region[i].bytes.clear();
                rewritten.write_into(&mut region[j].bytes);
                changed = true;
                i = j;
                continue;
            }
        }
        i += 1;
    }

    // Pass 1b3: Elide redundant `mov $imm, %r` (when `%r` already holds the exact
    // 64-bit constant) and dead pure non-flag-writing GPR writes (`mov $imm`,
    // `mov %rA, %rB`, `lea`, reg-reg `movzx`/`movsx`/`movslq`).
    let mut known_imm: [Option<u64>; 16] = [None; 16];
    for i in 0..len {
        if region[i].bytes.is_empty() {
            continue;
        }
        // The loop remains a scheduling barrier. Only carry its verified
        // count forward for consecutive copies or fills of the same size.
        let alternative = region[i].alternative;
        if matches!(
            alternative.family,
            MachineAlternativeFamily::VectorCopyBytes
                | MachineAlternativeFamily::VectorZeroBytes
                | MachineAlternativeFamily::ZeroBytes
        ) {
            let mut loop_bytes = region[i].bytes.to_vec();
            if let Some(res) = isa_x86_64::specialize_x86_64_vector_byte_loop(
                alternative,
                &mut loop_bytes,
                &known_imm,
            ) {
                if res.changed {
                    region[i].bytes = loop_bytes.into();
                    changed = true;
                }
                let mut clobbered = res.clobbered_gpr_mask;
                while clobbered != 0 {
                    let bit = clobbered.trailing_zeros() as usize;
                    known_imm[bit] = None;
                    clobbered &= clobbered - 1;
                }
            } else {
                known_imm = [None; 16];
            }
            continue;
        }
        if let Some((dst, val)) = match_mov_imm_to_gpr(&region[i].bytes) {
            if known_imm[usize::from(dst)] == Some(val) {
                region[i].bytes.clear();
                changed = true;
                continue;
            }
            if dst != 4 && is_gpr_dead_from(region, i + 1, dst, live_gpr_at_end) {
                region[i].bytes.clear();
                changed = true;
                continue;
            }
            known_imm[usize::from(dst)] = Some(val);
            continue;
        }
        if let Some((src, dst)) = match_mov_r64_r64(&region[i].bytes) {
            if src == dst || (dst != 4 && is_gpr_dead_from(region, i + 1, dst, live_gpr_at_end)) {
                region[i].bytes.clear();
                changed = true;
                continue;
            }
            known_imm[usize::from(dst)] = known_imm[usize::from(src)];
            continue;
        }
        if let Some(dst) = match_xor_r32_self(&region[i].bytes) {
            known_imm[usize::from(dst)] = Some(0);
            continue;
        }
        // Dead stack-frame GPR load `mov off(%rsp), %r` (cannot fault, does not
        // modify RFLAGS): delete when `%r` is overwritten before any read.
        if let Some(load) = match_mov_mem_to_gpr(&region[i].bytes)
            && load.dst != 4
            && load.addr.gpr_reads() == (1u16 << 4)
            && is_gpr_dead_from(region, i + 1, load.dst, live_gpr_at_end)
        {
            region[i].bytes.clear();
            changed = true;
            continue;
        }
        // Dead stack-frame VEX vector load `vmovups/vmovdqu off(%rsp), %vec`.
        if let Some(vload) = match_vex_vec_load(&region[i].bytes)
            && vload.addr.gpr_reads() == (1u16 << 4)
            && is_vec_dead_from(region, i + 1, vload.dst)
        {
            region[i].bytes.clear();
            changed = true;
            continue;
        }
        if region[i].bytes.as_slice() == [0xc5, 0xf8, 0x77]
            || decode_vex_simd_gpr_reads(&region[i].bytes).is_some()
        {
            continue;
        }
        let d = decode_x86_64(&region[i].bytes);
        if d.is_barrier {
            known_imm = [None; 16];
            continue;
        }
        if d.mem == MemAccess::None
            && (d.writes & !0xffff_u128) == 0
            && (d.writes & (1u128 << 4)) == 0
            && d.writes.count_ones() == 1
            && !is_partial_gpr_write(&region[i].bytes)
        {
            let dst = d.writes.trailing_zeros() as u8;
            if is_gpr_dead_from(region, i + 1, dst, live_gpr_at_end) {
                region[i].bytes.clear();
                changed = true;
                continue;
            }
        }
        let mut w = d.writes as u16;
        while w != 0 {
            let r = w.trailing_zeros() as usize;
            known_imm[r] = None;
            w &= w - 1;
        }
    }

    // Pass 1c: `mov r32, 0` (or `movq $0, r64`) -> `xor r32, r32` when `RFLAGS` is dead.
    flags_cursor.valid = false;
    for i in 0..len {
        if region[i].bytes.is_empty() {
            continue;
        }
        if let Some((dst, 0)) = match_mov_imm_to_gpr(&region[i].bytes)
            && flags_cursor.is_dead_from(region, i + 1, flags_dead_at_end)
        {
            encode_xor_r32_self(dst, &mut region[i].bytes);
            changed = true;
            flags_cursor.valid = false;
        }
    }

    // Pass 1d: 3-address `lea` folding when `RFLAGS` is dead after the ALU op:
    //   `mov %rA, %rB; shl $1/$2/$3, %rB` -> `lea (%rA,%rA,1)` / `lea 0(,%rA,4|8), %rB`
    //   `mov %rA, %rB; add/sub $imm32, %rB` -> `lea ±imm32(%rA), %rB`
    //   `mov %rA, %rB; add %rC, %rB` -> `lea (%rA,%rC,1), %rB`
    // Runs right before Pass 2 so any resulting `lea` feeding `mem_op (%rB)` also folds.
    flags_cursor.valid = false;
    let mut i = 0;
    while i < len {
        if region[i].bytes.is_empty() {
            i += 1;
            continue;
        }
        // Scalar selection can put both instructions in a single span. Match
        // the entire suffix and keep the original instruction identity.
        let bytes = &region[i].bytes;
        if bytes.len() >= 6
            && let Some((source, destination)) = match_mov_r64_r64(&bytes[..3])
            && source != destination
            && destination != 4
            && let Some(lea) = try_fold_mov_and_alu_to_lea(&bytes[3..], source, destination)
            && lea.len() < bytes.len()
            && flags_cursor.is_dead_from(region, i + 1, flags_dead_at_end)
        {
            lea.write_into(&mut region[i].bytes);
            changed = true;
            flags_cursor.valid = false;
            i += 1;
            continue;
        }
        if let Some(j) = next_non_empty(region, i + 1)
            && let Some((src, dst)) = match_mov_r64_r64(&region[i].bytes)
            && src != dst
            && dst != 4
            && let Some(lea_bytes) = try_fold_mov_and_alu_to_lea(&region[j].bytes, src, dst)
            && flags_cursor.is_dead_from(region, j + 1, flags_dead_at_end)
        {
            region[i].bytes.clear();
            lea_bytes.write_into(&mut region[j].bytes);
            changed = true;
            flags_cursor.valid = false;
            i = j + 1;
            continue;
        }
        i += 1;
    }

    // Pass 2: expose frame operands before forwarding and folding extensions.
    changed |= fold_scalar_operands(region, live_gpr_at_end);

    // Pass 3 (Rule B): `vmovups/vmovdqu mem, %vec_tmp; VEX_ALU` -> `VEX_ALU mem, ...`.
    let mut i = 0;
    while i < len {
        if region[i].bytes.is_empty() {
            i += 1;
            continue;
        }
        if let Some(j) = next_non_empty(region, i + 1)
            && let Some(load) = match_vex_vec_load(&region[i].bytes)
            && let Some(rewritten) = try_fold_vex_load_into_alu(region, j, load)
        {
            region[i].bytes.clear();
            rewritten.write_into(&mut region[j].bytes);
            changed = true;
            i = j + 1;
            continue;
        }
        i += 1;
    }

    // Rule C: regions stop at block entries. Skip only deleted instructions.
    for index in 0..len {
        if let Some(load) = match_mov_mem_to_gpr(&region[index].bytes)
            && load.dst != 4
            && let Some(consumer) = next_non_empty(region, index + 1)
            && let Some(rewritten) =
                try_fold_mov_into_alu_or_cmp(region, consumer, load, live_gpr_at_end)
        {
            region[index].bytes.clear();
            rewritten.write_into(&mut region[consumer].bytes);
            changed = true;
        }
    }

    // Post-fold dead-LEA cleanup: Pass 1d (`mov + alu -> lea`) or address/operand
    // folding can leave a pure `lea` whose destination is overwritten before any read.
    for index in (0..len).rev() {
        if let Some((destination, _)) = match_lea64(&region[index].bytes)
            && destination != 4
            && is_gpr_dead_from(region, index + 1, destination, live_gpr_at_end)
        {
            region[index].bytes.clear();
            changed = true;
        }
    }

    changed
}
