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

use crate::post_alloc_opt::BitScanFacts;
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
pub(in crate::post_alloc_opt::x86) use codec::{MemAddr, VexPrefix};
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
#[cfg(test)]
pub(in crate::post_alloc_opt) fn optimize_with_branch(
    region: &mut [FunctionFragmentInstructionSpan],
    flags_dead_at_end: bool,
    live_gpr_at_end: u16,
    final_branch: Option<&[u8]>,
) -> bool {
    let mut live_after = Vec::new();
    optimize_with_branch_with_scratch(
        region,
        flags_dead_at_end,
        live_gpr_at_end,
        final_branch,
        &mut live_after,
        None,
    )
}

/// Same as `optimize_with_branch`, reusing `live_after` across regions and
/// computing GPR/`RFLAGS` liveness in O(L) backward passes with lazy refresh.
pub(in crate::post_alloc_opt) fn optimize_with_branch_with_scratch(
    region: &mut [FunctionFragmentInstructionSpan],
    flags_dead_at_end: bool,
    live_gpr_at_end: u16,
    final_branch: Option<&[u8]>,
    live_after: &mut Vec<u32>,
    bit_scan_facts: Option<BitScanFacts<'_>>,
) -> bool {
    const OP_VEX: u32 = 1 << 1;
    const OP_MOVSLQ: u32 = 1 << 2;
    const OP_MOV_REG: u32 = 1 << 3;
    const OP_AND: u32 = 1 << 4;
    const OP_ZERO_IMM: u32 = 1 << 5;
    const OP_MEM_LOAD: u32 = 1 << 6;
    const OP_LEA: u32 = 1 << 7;
    const OP_EXT: u32 = 1 << 8;

    let record_op_bits = |ops: &mut u32, bytes: &[u8]| {
        if bytes.is_empty() {
            return;
        }
        let first = bytes[0];
        let second = bytes.get(1).copied().unwrap_or(0);
        if first == 0xc5 || first == 0xc4 || first == 0x62 {
            *ops |= OP_VEX;
            return;
        }
        if bytes.len() == 3 && second == 0x63 {
            *ops |= OP_MOVSLQ;
        }
        if matches!(first, 0x89 | 0x8b) || matches!(second, 0x89 | 0x8b) {
            *ops |= OP_MOV_REG;
        }
        if first == 0x8b || second == 0x8b {
            *ops |= OP_MEM_LOAD;
        }
        if first == 0x8d || second == 0x8d {
            *ops |= OP_LEA;
        }
        if first == 0x0f || second == 0x0f {
            *ops |= OP_EXT;
        }
        if matches!(first, 0x21 | 0x23 | 0x81 | 0x83) || matches!(second, 0x21 | 0x23 | 0x81 | 0x83)
        {
            *ops |= OP_AND;
        }
        if matches!(first, 0xb8..=0xbf | 0xc7) || matches!(second, 0xb8..=0xbf | 0xc7) {
            *ops |= OP_ZERO_IMM;
        }
    };

    let mut changed = false;
    let len = region.len();
    let mut liveness_valid = false;
    let mut region_ops: u32 = 0;

    // Pass 1a: Collapse `sete; movzbl; test; sete; movzbl` -> `setne; movzbl`,
    // elide redundant `cmp`/`test` across flag-preserving instructions (including
    // `test r64, r64` after `and`/`or`/`xor` into `r64`), and summarize cheap opcode tags.
    let mut known_flags: Option<KnownFlagOp> = None;
    let mut pass_changed = false;
    let mut index = 0;
    while index < len {
        if region[index].bytes.is_empty() {
            index += 1;
            continue;
        }
        if let Some(facts) = bit_scan_facts
            && region[index].bytes.len() >= 10
            && specialize_bit_scan(region, index, facts)
        {
            changed = true;
            pass_changed = true;
            known_flags = None;
            record_op_bits(&mut region_ops, &region[index].bytes);
            index += 1;
            continue;
        }
        // Double-negation collapse: 5 consecutive instructions.
        if index + 4 < len
            && let Some(register) = match_sete_r8(&region[index].bytes)
            && match_movzbl_same_reg(&region[index + 1].bytes, register)
            && match_test_r64_self(&region[index + 2].bytes) == Some(register)
            && match_sete_r8(&region[index + 3].bytes) == Some(register)
            && match_movzbl_same_reg(&region[index + 4].bytes, register)
            && query_flags_dead_after(
                region,
                index + 4,
                flags_dead_at_end,
                live_gpr_at_end,
                live_after,
                &mut liveness_valid,
            )
        {
            flip_sete_to_setne(&mut region[index].bytes);
            region[index + 2].bytes.clear();
            region[index + 3].bytes.clear();
            region[index + 4].bytes.clear();
            changed = true;
            pass_changed = true;
            known_flags = None;
            index += 5;
            continue;
        }
        // Redundant `test r64, r64` after BMI1 `blsr r64, r64` (sets ZF = dst==0, SF = sign, OF = 0; PF/AF undefined).
        if let Some(tested_reg) = match_test_r64_self(&region[index].bytes)
            && index > 0
            && let Some(blsr_dst) = {
                let mut prev = index;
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
            && blsr_zf_suffices(&region[index + 1..], flags_dead_at_end, final_branch)
        {
            region[index].bytes.clear();
            changed = true;
            pass_changed = true;
            index += 1;
            continue;
        }
        // Redundant `cmp`/`test` elision across flag-preserving instructions.
        if let Some(dep_gprs) = match_pure_reg_cmp_or_test(&region[index].bytes) {
            let is_redundant = match known_flags {
                Some(KnownFlagOp::ExactRegCmpOrTest {
                    len: known_len,
                    ref bytes,
                    ..
                }) => region[index].bytes.as_slice() == &bytes[..usize::from(known_len)],
                Some(KnownFlagOp::Result {
                    register,
                    wide,
                    logical,
                }) => {
                    let (test_wide, instruction) = scalar_operands(&region[index].bytes);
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
                                &region[index + 1..],
                                flags_dead_at_end,
                                final_branch,
                                logical,
                            ))
                }
                None => false,
            };
            if is_redundant {
                region[index].bytes.clear();
                changed = true;
                pass_changed = true;
                index += 1;
                continue;
            }
            if region[index].bytes.len() <= 15 {
                let mut buffer = [0u8; 15];
                buffer[..region[index].bytes.len()].copy_from_slice(&region[index].bytes);
                known_flags = Some(KnownFlagOp::ExactRegCmpOrTest {
                    len: region[index].bytes.len() as u8,
                    bytes: buffer,
                    dep_gprs,
                });
            } else {
                known_flags = None;
            }
            index += 1;
            continue;
        }
        // Update `known_flags` for non-cmp/test instructions.
        if let Some(result) = scalar_result_flags(&region[index].bytes) {
            known_flags = Some(result);
        } else if let Some(known_flag_op) = known_flags {
            let preserves_flags = region[index].bytes.as_slice() == [0xc5, 0xf8, 0x77]
                || decode_vex_simd_gpr_reads(&region[index].bytes).is_some();
            if !preserves_flags {
                let decoded =
                    crate::post_alloc_opt::x86::decode::decode_liveness(&region[index].bytes);
                if decoded.is_barrier
                    || (decoded.writes & REG_FLAGS) != 0
                    || ((decoded.writes as u16) & known_flag_op.dep_gprs()) != 0
                {
                    known_flags = None;
                }
            }
        }
        record_op_bits(&mut region_ops, &region[index].bytes);
        index += 1;
    }
    if pass_changed {
        liveness_valid = false;
    }

    // Pass 1b: Collapse `mov %rA, %rB; and $imm/%rC, %rB` -> `test $imm/%rC, %rA`
    // (and dead-dst `and $imm8, %rB` -> `testb $imm8, %rB`) when `%rB` is dead afterward.
    if (region_ops & OP_AND) != 0 {
        let mut pass_changed = false;
        let mut index = 0;
        while index < len {
            if region[index].bytes.is_empty() {
                index += 1;
                continue;
            }
            if let Some(next_index) = next_non_empty(region, index + 1)
                && let Some((source, destination)) = match_mov_r64_r64(&region[index].bytes)
                && destination != 4
            {
                if let Some((and_dst, imm)) = match_and64_imm(&region[next_index].bytes)
                    && and_dst == destination
                    && query_gpr_dead_after(
                        region,
                        next_index,
                        destination,
                        flags_dead_at_end,
                        live_gpr_at_end,
                        live_after,
                        &mut liveness_valid,
                    )
                {
                    region[index].bytes.clear();
                    encode_test64_imm(source, imm, &mut region[next_index].bytes);
                    changed = true;
                    pass_changed = true;
                    index = next_index + 1;
                    continue;
                }
                if let Some((and_dst, and_src)) = match_and64_reg_reg(&region[next_index].bytes)
                    && and_dst == destination
                    && query_gpr_dead_after(
                        region,
                        next_index,
                        destination,
                        flags_dead_at_end,
                        live_gpr_at_end,
                        live_after,
                        &mut liveness_valid,
                    )
                {
                    let right_operand = if and_src == destination {
                        source
                    } else {
                        and_src
                    };
                    region[index].bytes.clear();
                    encode_test64_reg(right_operand, source, &mut region[next_index].bytes);
                    changed = true;
                    pass_changed = true;
                    index = next_index + 1;
                    continue;
                }
            }
            if let Some((and_dst, imm)) = match_and64_imm(&region[index].bytes)
                && (0..=0x7f).contains(&imm)
                && query_gpr_dead_after(
                    region,
                    index,
                    and_dst,
                    flags_dead_at_end,
                    live_gpr_at_end,
                    live_after,
                    &mut liveness_valid,
                )
            {
                encode_test64_imm(and_dst, imm, &mut region[index].bytes);
                changed = true;
                pass_changed = true;
            }
            index += 1;
        }
        if pass_changed {
            liveness_valid = false;
        }
    }

    // Pass 1b2: Forward `mov %rA, %rB` copy-folding when `%rB` is dead afterward
    // (`mov %rB, %rC`, `mov %rB, mem`, or `cmp`/`test`/`add`/`sub`/`and`/`or`/`xor`
    // reading `%rB` as a non-modified operand).
    if len >= 2 && (region_ops & OP_MOV_REG) != 0 {
        let mut pass_changed = false;
        let mut index = 0;
        while index < len {
            if region[index].bytes.is_empty() {
                index += 1;
                continue;
            }
            if let Some(next_index) = next_non_empty(region, index + 1)
                && let Some((source, destination)) = match_mov_r64_r64(&region[index].bytes)
                && source != destination
                && destination != 4
            {
                // Copying back cannot change the source, even when both
                // registers remain live. Keep the first definition in that case.
                if match_mov_r64_r64(&region[next_index].bytes) == Some((destination, source)) {
                    region[next_index].bytes.clear();
                    changed = true;
                    liveness_valid = false;
                    continue;
                }
                if let Some((rewritten, overwrites_dst)) =
                    try_fold_mov_r64_into_next(&region[next_index].bytes, source, destination)
                {
                    let dead_after = if overwrites_dst {
                        true
                    } else {
                        query_gpr_dead_after(
                            region,
                            next_index,
                            destination,
                            flags_dead_at_end,
                            live_gpr_at_end,
                            live_after,
                            &mut liveness_valid,
                        )
                    };
                    if dead_after {
                        region[index].bytes.clear();
                        rewritten.write_into(&mut region[next_index].bytes);
                        changed = true;
                        pass_changed = true;
                        index = next_index;
                        continue;
                    }
                }
            }
            index += 1;
        }
        if pass_changed {
            liveness_valid = false;
        }
    }

    // Pass 1b3: Elide redundant `mov $imm, %r` (when `%r` already holds the exact
    // 64-bit constant) and dead pure non-flag-writing GPR writes (`mov $imm`,
    // `mov %rA, %rB`, `lea`, reg-reg `movzx`/`movsx`/`movslq`).
    let mut known_imm: [Option<u64>; 16] = [None; 16];
    let mut pass_changed = false;
    for index in 0..len {
        if region[index].bytes.is_empty() {
            continue;
        }
        // The loop remains a scheduling barrier. Only carry its verified
        // count forward for consecutive copies or fills of the same size.
        let alternative = region[index].alternative;
        if matches!(
            alternative.family,
            MachineAlternativeFamily::VectorCopyBytes
                | MachineAlternativeFamily::VectorZeroBytes
                | MachineAlternativeFamily::ZeroBytes
        ) {
            let mut loop_bytes = region[index].bytes.to_vec();
            if let Some(specialized) = isa_x86_64::specialize_x86_64_vector_byte_loop(
                alternative,
                &mut loop_bytes,
                &known_imm,
            ) {
                if specialized.changed {
                    region[index].bytes = loop_bytes.into();
                    changed = true;
                    pass_changed = true;
                    liveness_valid = false;
                    if let Some(elim_reg) = specialized.count_gpr_eliminated
                        && elim_reg != 4
                        && query_gpr_dead_after(
                            region,
                            index,
                            elim_reg,
                            flags_dead_at_end,
                            live_gpr_at_end,
                            live_after,
                            &mut liveness_valid,
                        )
                    {
                        for prior_index in (0..index).rev() {
                            if region[prior_index].bytes.is_empty() {
                                continue;
                            }
                            if let Some((prior_dst, _)) =
                                match_mov_imm_to_gpr(&region[prior_index].bytes)
                            {
                                if prior_dst == elim_reg {
                                    region[prior_index].bytes.clear();
                                    known_imm[usize::from(elim_reg)] = None;
                                    liveness_valid = false;
                                    break;
                                }
                                continue;
                            }
                            let decoded = decode_x86_64(&region[prior_index].bytes);
                            let elim_bit = 1u128 << elim_reg;
                            if decoded.is_barrier
                                || (decoded.reads & elim_bit) != 0
                                || (decoded.writes & elim_bit) != 0
                            {
                                break;
                            }
                        }
                    }
                }
                let mut clobbered = specialized.clobbered_gpr_mask;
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
        let first_byte = region[index].bytes[0];
        let byte_len = region[index].bytes.len();
        if matches!(first_byte, 0xb8..=0xbf | 0x41 | 0x48 | 0x49)
            && matches!(byte_len, 5 | 6 | 7 | 10)
            && let Some((destination, value)) = match_mov_imm_to_gpr(&region[index].bytes)
        {
            if known_imm[usize::from(destination)] == Some(value) {
                region[index].bytes.clear();
                changed = true;
                pass_changed = true;
                continue;
            }
            if destination != 4
                && query_gpr_dead_after(
                    region,
                    index,
                    destination,
                    flags_dead_at_end,
                    live_gpr_at_end,
                    live_after,
                    &mut liveness_valid,
                )
            {
                region[index].bytes.clear();
                changed = true;
                pass_changed = true;
                continue;
            }
            known_imm[usize::from(destination)] = Some(value);
            continue;
        }
        if byte_len == 3
            && (first_byte & 0xfa) == 0x48
            && let Some((source, destination)) = match_mov_r64_r64(&region[index].bytes)
        {
            let dead = if source == destination {
                true
            } else if destination != 4 {
                query_gpr_dead_after(
                    region,
                    index,
                    destination,
                    flags_dead_at_end,
                    live_gpr_at_end,
                    live_after,
                    &mut liveness_valid,
                )
            } else {
                false
            };
            if dead {
                region[index].bytes.clear();
                changed = true;
                pass_changed = true;
                continue;
            }
            known_imm[usize::from(destination)] = known_imm[usize::from(source)];
            continue;
        }
        if matches!(first_byte, 0x31 | 0x33 | 0x45)
            && let Some(destination) = match_xor_r32_self(&region[index].bytes)
        {
            known_imm[usize::from(destination)] = Some(0);
            continue;
        }
        // Dead stack-frame GPR load `mov off(%rsp), %r` (cannot fault, does not
        // modify RFLAGS): delete when `%r` is overwritten before any read.
        if (first_byte == 0x8b || region[index].bytes.get(1) == Some(&0x8b))
            && let Some(load) = match_mov_mem_to_gpr(&region[index].bytes)
            && load.dst != 4
            && load.addr.gpr_reads() == (1u16 << 4)
            && query_gpr_dead_after(
                region,
                index,
                load.dst,
                flags_dead_at_end,
                live_gpr_at_end,
                live_after,
                &mut liveness_valid,
            )
        {
            region[index].bytes.clear();
            changed = true;
            pass_changed = true;
            continue;
        }
        if matches!(first_byte, 0xc4 | 0xc5 | 0x62) {
            // Dead stack-frame VEX vector load `vmovups/vmovdqu off(%rsp), %vec`.
            if let Some(vload) = match_vex_vec_load(&region[index].bytes)
                && vload.addr.gpr_reads() == (1u16 << 4)
                && is_vec_dead_from(region, index + 1, vload.dst)
            {
                region[index].bytes.clear();
                changed = true;
                pass_changed = true;
                continue;
            }
            if region[index].bytes.as_slice() == [0xc5, 0xf8, 0x77]
                || decode_vex_simd_gpr_reads(&region[index].bytes).is_some()
            {
                continue;
            }
        }
        let decoded = decode_x86_64(&region[index].bytes);
        if decoded.is_barrier {
            known_imm = [None; 16];
            continue;
        }
        if decoded.mem == MemAccess::None
            && (decoded.writes & !0xffff_u128) == 0
            && (decoded.writes & (1u128 << 4)) == 0
            && decoded.writes.count_ones() == 1
            && !is_partial_gpr_write(&region[index].bytes)
        {
            let destination = decoded.writes.trailing_zeros() as u8;
            if query_gpr_dead_after(
                region,
                index,
                destination,
                flags_dead_at_end,
                live_gpr_at_end,
                live_after,
                &mut liveness_valid,
            ) {
                region[index].bytes.clear();
                changed = true;
                pass_changed = true;
                continue;
            }
        }
        let mut written_mask = decoded.writes as u16;
        while written_mask != 0 {
            let register_index = written_mask.trailing_zeros() as usize;
            known_imm[register_index] = None;
            written_mask &= written_mask - 1;
        }
    }
    if pass_changed {
        liveness_valid = false;
    }

    // Pass 1c: `mov r32, 0` (or `movq $0, r64`) -> `xor r32, r32` when `RFLAGS` is dead.
    if (region_ops & OP_ZERO_IMM) != 0 {
        let mut pass_changed = false;
        for index in 0..len {
            if region[index].bytes.is_empty() {
                continue;
            }
            if let Some((destination, 0)) = match_mov_imm_to_gpr(&region[index].bytes)
                && query_flags_dead_after(
                    region,
                    index,
                    flags_dead_at_end,
                    live_gpr_at_end,
                    live_after,
                    &mut liveness_valid,
                )
            {
                encode_xor_r32_self(destination, &mut region[index].bytes);
                changed = true;
                pass_changed = true;
            }
        }
        if pass_changed {
            liveness_valid = false;
        }
    }

    // Pass 1d: 3-address `lea` folding when `RFLAGS` is dead after the ALU op:
    //   `mov %rA, %rB; shl $1/$2/$3, %rB` -> `lea (%rA,%rA,1)` / `lea 0(,%rA,4|8), %rB`
    //   `mov %rA, %rB; add/sub $imm32, %rB` -> `lea ±imm32(%rA), %rB`
    //   `mov %rA, %rB; add %rC, %rB` -> `lea (%rA,%rC,1), %rB`
    // Runs right before Pass 2 so any resulting `lea` feeding `mem_op (%rB)` also folds.
    if (region_ops & OP_MOV_REG) != 0 {
        let mut pass_changed = false;
        let mut index = 0;
        while index < len {
            if region[index].bytes.is_empty() {
                index += 1;
                continue;
            }
            // Scalar selection can put both instructions in a single span. Match
            // the entire suffix and keep the original instruction identity.
            let bytes = &region[index].bytes;
            if bytes.len() >= 6
                && let Some((source, destination)) = match_mov_r64_r64(&bytes[..3])
                && source != destination
                && destination != 4
                && let Some(lea) = try_fold_mov_and_alu_to_lea(&bytes[3..], source, destination)
                && lea.len() < bytes.len()
                && query_flags_dead_after(
                    region,
                    index,
                    flags_dead_at_end,
                    live_gpr_at_end,
                    live_after,
                    &mut liveness_valid,
                )
            {
                lea.write_into(&mut region[index].bytes);
                region_ops |= OP_LEA;
                changed = true;
                pass_changed = true;
                index += 1;
                continue;
            }
            if let Some(next_index) = next_non_empty(region, index + 1)
                && let Some((source, destination)) = match_mov_r64_r64(&region[index].bytes)
                && source != destination
                && destination != 4
                && let Some(lea_bytes) =
                    try_fold_mov_and_alu_to_lea(&region[next_index].bytes, source, destination)
                && query_flags_dead_after(
                    region,
                    next_index,
                    flags_dead_at_end,
                    live_gpr_at_end,
                    live_after,
                    &mut liveness_valid,
                )
            {
                region[index].bytes.clear();
                lea_bytes.write_into(&mut region[next_index].bytes);
                region_ops |= OP_LEA;
                changed = true;
                pass_changed = true;
                index = next_index + 1;
                continue;
            }
            index += 1;
        }
        if pass_changed {
            liveness_valid = false;
        }
    }

    // Pass 2: expose frame operands before forwarding and folding extensions.
    if (region_ops & (OP_LEA | OP_MEM_LOAD | OP_MOV_REG | OP_MOVSLQ | OP_EXT)) != 0
        && fold_scalar_operands(
            region,
            flags_dead_at_end,
            live_gpr_at_end,
            live_after,
            &mut liveness_valid,
        )
    {
        region_ops |= OP_VEX | OP_MEM_LOAD;
        changed = true;
        liveness_valid = false;
    }

    // Pass 3 (Rule B): `vmovups/vmovdqu mem, %vec_tmp; VEX_ALU` -> `VEX_ALU mem, ...`.
    if len >= 2 && (region_ops & OP_VEX) != 0 {
        let mut pass_changed = false;
        let mut index = 0;
        while index < len {
            if region[index].bytes.is_empty() {
                index += 1;
                continue;
            }
            if let Some(next_index) = next_non_empty(region, index + 1)
                && let Some(load) = match_vex_vec_load(&region[index].bytes)
                && let Some(rewritten) = try_fold_vex_load_into_alu(region, next_index, load)
            {
                region[index].bytes.clear();
                rewritten.write_into(&mut region[next_index].bytes);
                changed = true;
                pass_changed = true;
                index = next_index + 1;
                continue;
            }
            index += 1;
        }
        if pass_changed {
            liveness_valid = false;
        }
    }

    if len >= 2 && (region_ops & OP_MOVSLQ) != 0 {
        changed |= fold_movslq_pair_cmp(
            region,
            flags_dead_at_end,
            live_gpr_at_end,
            final_branch,
            live_after,
            &mut liveness_valid,
        );
    }

    // Rule C: regions stop at block entries. Skip only deleted instructions.
    if len >= 2 && (region_ops & OP_MEM_LOAD) != 0 {
        let rule_c_live_after = if len >= LIVENESS_TABLE_MIN_LEN {
            ensure_region_liveness(
                region,
                flags_dead_at_end,
                live_gpr_at_end,
                live_after,
                &mut liveness_valid,
            );
            live_after.as_slice()
        } else {
            &[]
        };
        for index in 0..len {
            if let Some(load) = match_mov_mem_to_gpr(&region[index].bytes)
                && load.dst != 4
                && let Some(consumer) = next_non_empty(region, index + 1)
                && let Some(rewritten) = try_fold_mov_into_alu_or_cmp(
                    region,
                    consumer,
                    load,
                    live_gpr_at_end,
                    rule_c_live_after,
                )
            {
                region[index].bytes.clear();
                rewritten.write_into(&mut region[consumer].bytes);
                changed = true;
            }
        }
    }

    // Post-fold dead pure GPR instruction cleanup: address/operand folding,
    // spill-store elimination, or dead shifts/copies (for example `mov` + `shr`
    // overwritten before any read) can leave pure non-memory GPR definitions
    // whose written registers and (when modified) `RFLAGS` are completely dead.
    {
        let mut live_gpr = live_gpr_at_end | (1u16 << 4);
        let mut live_flags = !flags_dead_at_end;
        for index in (0..len).rev() {
            let bytes = region[index].bytes.as_slice();
            if bytes.is_empty() {
                continue;
            }
            let decoded = crate::post_alloc_opt::x86::decode::decode_liveness(bytes);
            if !decoded.is_barrier {
                let writes_other = (decoded.writes & !(0xffef_u128 | REG_FLAGS)) != 0;
                let written_gprs = (decoded.writes as u16) & 0xffef;
                let writes_flags = (decoded.writes & REG_FLAGS) != 0;
                if decoded.mem == MemAccess::None
                    && !writes_other
                    && written_gprs != 0
                    && (live_gpr & written_gprs) == 0
                    && (!writes_flags || !live_flags)
                {
                    region[index].bytes.clear();
                    changed = true;
                    continue;
                }
                if !is_partial_gpr_write(bytes) {
                    live_gpr &= !written_gprs;
                }
                live_gpr |= decoded.reads as u16;
                if writes_flags {
                    live_flags = false;
                }
                if (decoded.reads & REG_FLAGS) != 0 {
                    live_flags = true;
                }
            } else if let Some(gpr_reads) = decode_vex_simd_gpr_reads(bytes) {
                live_gpr |= gpr_reads;
                live_flags = true;
            } else {
                live_gpr = 0xffff;
                live_flags = true;
            }
            live_gpr |= 1u16 << 4;
        }
    }

    changed
}

fn match_inplace_movslq(bytes: &[u8]) -> Option<u8> {
    if bytes.len() != 3 || (bytes[0] & 0xf8) != 0x48 || bytes[1] != 0x63 || bytes[2] < 0xc0 {
        return None;
    }
    let dst = ((bytes[0] >> 2) & 1) << 3 | ((bytes[2] >> 3) & 7);
    let src = (bytes[0] & 1) << 3 | (bytes[2] & 7);
    (src == dst && dst != 4).then_some(dst)
}

fn match_cmp_r64_r64(bytes: &[u8]) -> Option<(u8, u8, u8, u8, u8)> {
    if bytes.len() != 3
        || (bytes[0] & 0xf8) != 0x48
        || (bytes[1] != 0x39 && bytes[1] != 0x3b)
        || bytes[2] < 0xc0
    {
        return None;
    }
    let reg = ((bytes[0] >> 2) & 1) << 3 | ((bytes[2] >> 3) & 7);
    let rm = (bytes[0] & 1) << 3 | (bytes[2] & 7);
    Some((bytes[0], bytes[1], bytes[2], reg, rm))
}

fn is_signed_or_eq_flag_consumer(bytes: &[u8]) -> bool {
    matches!(
        bytes,
        [0x74 | 0x75 | 0x7c | 0x7d | 0x7e | 0x7f, _]
            | [0x74 | 0x75 | 0x7c | 0x7d | 0x7e | 0x7f, _, 0xeb, _]
            | [0x74 | 0x75 | 0x7c | 0x7d | 0x7e | 0x7f, _, 0xe9, _, _, _, _]
            | [0x0f, 0x84 | 0x85 | 0x8c | 0x8d | 0x8e | 0x8f, _, _, _, _]
            | [
                0x0f,
                0x84 | 0x85 | 0x8c | 0x8d | 0x8e | 0x8f,
                _,
                _,
                _,
                _,
                0xeb,
                _
            ]
            | [
                0x0f,
                0x84 | 0x85 | 0x8c | 0x8d | 0x8e | 0x8f,
                _,
                _,
                _,
                _,
                0xe9,
                _,
                _,
                _,
                _
            ]
            | [0x0f, 0x94 | 0x95 | 0x9c | 0x9d | 0x9e | 0x9f, ..]
            | [0x0f, 0x44 | 0x45 | 0x4c | 0x4d | 0x4e | 0x4f, ..]
            | [
                0x40..=0x4f,
                0x0f,
                0x94 | 0x95 | 0x9c | 0x9d | 0x9e | 0x9f,
                ..
            ]
            | [
                0x40..=0x4f,
                0x0f,
                0x44 | 0x45 | 0x4c | 0x4d | 0x4e | 0x4f,
                ..
            ]
    )
}

fn cmp_flags_only_signed_or_eq(
    following: &[FunctionFragmentInstructionSpan],
    flags_dead_at_end: bool,
    final_branch: Option<&[u8]>,
) -> bool {
    let mut saw_consumer = false;
    for row in following {
        if row.bytes.is_empty() {
            continue;
        }
        let decoded = decode_x86_64(&row.bytes);
        if decoded.is_barrier {
            return false;
        }
        if decoded.reads & REG_FLAGS != 0 {
            if !is_signed_or_eq_flag_consumer(&row.bytes) {
                return false;
            }
            saw_consumer = true;
        }
        if decoded.writes & REG_FLAGS != 0 {
            return saw_consumer;
        }
    }
    if flags_dead_at_end {
        return saw_consumer;
    }
    final_branch.is_some_and(is_signed_or_eq_flag_consumer)
}

fn fold_movslq_pair_cmp(
    region: &mut [FunctionFragmentInstructionSpan],
    flags_dead_at_end: bool,
    live_gpr_at_end: u16,
    final_branch: Option<&[u8]>,
    live_after: &mut Vec<u32>,
    liveness_valid: &mut bool,
) -> bool {
    let mut changed = false;
    let len = region.len();
    for cmp_index in 0..len {
        let Some((rex, opcode, modrm, reg_a, reg_b)) = match_cmp_r64_r64(&region[cmp_index].bytes)
        else {
            continue;
        };
        if reg_a == reg_b || reg_a == 4 || reg_b == 4 {
            continue;
        }
        if !cmp_flags_only_signed_or_eq(&region[cmp_index + 1..], flags_dead_at_end, final_branch) {
            continue;
        }
        let mut found_a: Option<usize> = None;
        let mut found_b: Option<usize> = None;
        for probe in (0..cmp_index).rev() {
            let bytes = region[probe].bytes.as_slice();
            if bytes.is_empty() {
                continue;
            }
            if let Some(reg) = match_inplace_movslq(bytes) {
                if reg == reg_a && found_a.is_none() {
                    found_a = Some(probe);
                    if found_b.is_some() {
                        break;
                    }
                    continue;
                }
                if reg == reg_b && found_b.is_none() {
                    found_b = Some(probe);
                    if found_a.is_some() {
                        break;
                    }
                    continue;
                }
            }
            let decoded = crate::post_alloc_opt::x86::decode::decode_liveness(bytes);
            if decoded.is_barrier {
                break;
            }
            let touched = decoded.reads | decoded.writes;
            if found_a.is_none() && (touched & (1u128 << reg_a)) != 0 {
                break;
            }
            if found_b.is_none() && (touched & (1u128 << reg_b)) != 0 {
                break;
            }
        }
        let (Some(index_a), Some(index_b)) = (found_a, found_b) else {
            continue;
        };
        if !query_gpr_dead_after(
            region,
            cmp_index,
            reg_a,
            flags_dead_at_end,
            live_gpr_at_end,
            live_after,
            liveness_valid,
        ) || !query_gpr_dead_after(
            region,
            cmp_index,
            reg_b,
            flags_dead_at_end,
            live_gpr_at_end,
            live_after,
            liveness_valid,
        ) {
            continue;
        }
        region[index_a].bytes.clear();
        region[index_b].bytes.clear();
        let new_rex = rex & !0x08;
        region[cmp_index].bytes.clear();
        if new_rex != 0x40 {
            region[cmp_index].bytes.push(new_rex);
        }
        region[cmp_index].bytes.push(opcode);
        region[cmp_index].bytes.push(modrm);
        changed = true;
        *liveness_valid = false;
    }
    changed
}
