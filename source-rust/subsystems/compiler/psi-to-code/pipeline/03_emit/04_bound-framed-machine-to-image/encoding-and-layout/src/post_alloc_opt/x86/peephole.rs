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
use crate::post_alloc_opt::aarch64::ldpstp::may_alias_loc;
use crate::post_alloc_opt::x86::decode::{bmi2_register_shift, decode_liveness, decode_x86_64};
use machine_code::FunctionFragmentInstructionSpan;
use selected_instructions::MachineAlternativeFamily;

#[path = "memory_folds.rs"]
mod memory_folds;

/// Fixed-capacity stack buffer for rewritten x86-64 instructions (at most 15 bytes,
/// including two-instruction split lane reloads). Reuses the target span's existing
/// `Vec<u8>` buffer via [`Self::write_into`] so peephole rewrites perform zero
/// temporary heap allocations.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct EncodedInsn16 {
    bytes: [u8; 16],
    len: u8,
}

impl EncodedInsn16 {
    const fn empty() -> Self {
        Self {
            bytes: [0; 16],
            len: 0,
        }
    }

    fn from_slice(src: &[u8]) -> Self {
        debug_assert!(src.len() <= 16);
        let mut out = Self::empty();
        out.bytes[..src.len()].copy_from_slice(src);
        out.len = src.len() as u8;
        out
    }

    fn push(&mut self, byte: u8) {
        let idx = usize::from(self.len);
        debug_assert!(idx < 16);
        self.bytes[idx] = byte;
        self.len += 1;
    }

    fn extend_from_slice(&mut self, src: &[u8]) {
        let start = usize::from(self.len);
        let end = start + src.len();
        debug_assert!(end <= 16);
        self.bytes[start..end].copy_from_slice(src);
        self.len = end as u8;
    }

    fn len(&self) -> usize {
        usize::from(self.len)
    }

    fn as_slice(&self) -> &[u8] {
        &self.bytes[..usize::from(self.len)]
    }

    fn write_into(&self, dst: &mut machine_code::InstructionBytes) {
        dst.clear();
        dst.extend_from_slice(self.as_slice());
    }
}

/// CMOVcc preserves flags. A full-width register self move also preserves
/// the destination for either condition. A 32-bit destination zero-extends
/// and a memory source can fault even when the condition is false.
#[cfg(feature = "elide-self-cmov")]
fn is_conditional_self_move64(bytes: &[u8]) -> bool {
    // Canonical REX.W with R and B both clear or both set, no index prefix.
    let [0x48 | 0x4d, 0x0f, 0x40..=0x4f, modrm] = bytes else {
        return false;
    };
    modrm >> 6 == 3 && (modrm >> 3) & 7 == modrm & 7
}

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

// Recognize the adjacent high limb before and after scheduling. The decoder
// tracks the implicit carry input so the scheduler respects its producer.
pub(in crate::post_alloc_opt) fn fuse_carry(
    rows: &mut [FunctionFragmentInstructionSpan],
    flags_dead: bool,
    live: u16,
) -> bool {
    let mut changed = false;
    for i in 0..rows.len() {
        let bytes = &rows[i].bytes;
        let n = if bytes.first() == Some(&0x0f) { 3 } else { 4 };
        let Some(tmp) = bytes.get(..n).and_then(|b| match_setcc_r8(b, 0x92)) else {
            continue;
        };
        let z = if bytes.len() == n {
            let Some(z) = next_non_empty(rows, i + 1) else {
                continue;
            };
            if !match_movzbl_same_reg(&rows[z].bytes, tmp) {
                continue;
            }
            z
        } else if match_movzbl_same_reg(&bytes[n..], tmp) {
            i
        } else {
            continue;
        };
        let Some(first) = next_non_empty(rows, z + 1) else {
            continue;
        };
        let Some(j) = carry_consumer(rows, first, tmp) else {
            continue;
        };
        // A zero high operand leaves just a carry increment or decrement.
        let single = if let Some((dst, l, r)) = sum(&rows[j].bytes)
            && (l == tmp || r == tmp)
        {
            Some((dst, if l == tmp { r } else { l }, 0xd0))
        } else if let Some((t, h)) = sub_regs(&rows[j].bytes)
            && t == tmp
        {
            Some((h, h, 0xd8))
        } else {
            None
        };
        if let Some((dst, src, opcode)) = single
            && (src == dst || first == j)
            && src != tmp
            && ![src, dst, tmp].contains(&4)
            && (dst == tmp || is_gpr_dead_from(rows, j + 1, tmp, live))
            && FlagsLivenessCursor::default().is_dead_from(rows, j + 1, flags_dead)
        {
            rows[i].bytes.clear();
            if src == dst {
                rows[z].bytes.clear();
            } else {
                encode_mov_r64_r64(src, dst).write_into(&mut rows[z].bytes);
            }
            EncodedInsn16::from_slice(&[0x48 | (dst >> 3), 0x83, opcode | (dst & 7), 0])
                .write_into(&mut rows[j].bytes);
            changed = true;
            continue;
        }
        let Some(k) = carry_consumer(rows, j + 1, tmp) else {
            continue;
        };
        let a = &rows[j].bytes;
        let b = &rows[k].bytes;
        let (op, h, x, dst) = if let (Some((h, l, r)), Some((dst, u, v))) = (sum(a), sum(b)) {
            if !((u == h && v == tmp) || (u == tmp && v == h)) {
                continue;
            }
            // A three-address LEA may place the partial sum in a fresh
            // register. Adjacent sums can accumulate directly into dst.
            // Neither the partial sum nor the carry byte may escape.
            if h != l
                && h != r
                && ![tmp, h, l, r, dst].contains(&4)
                && ![h, l, r].contains(&tmp)
                && next_non_empty(rows, j + 1) == Some(k)
                && (dst == tmp || is_gpr_dead_from(rows, k + 1, tmp, live))
                && (dst == h || is_gpr_dead_from(rows, k + 1, h, live))
                && FlagsLivenessCursor::default().is_dead_from(rows, k + 1, flags_dead)
            {
                let (base, addend) = if dst == r { (r, l) } else { (l, r) };
                let mut adc = encode_mov_r64_r64(addend, dst);
                adc.bytes[1] = 0x11;
                rows[i].bytes.clear();
                rows[z].bytes.clear();
                if base == dst {
                    rows[j].bytes.clear();
                } else {
                    encode_mov_r64_r64(base, dst).write_into(&mut rows[j].bytes);
                }
                adc.write_into(&mut rows[k].bytes);
                changed = true;
                continue;
            }
            let x = if l == h {
                r
            } else if r == h {
                l
            } else {
                continue;
            };
            (0x11, h, x, dst)
        } else if let (Some((x, h)), Some((t, d))) = (sub_regs(a), sub_regs(b)) {
            if d != h || t != tmp {
                continue;
            }
            (0x19, h, x, h)
        } else {
            continue;
        };
        // The high result changes at j. No intervening instruction
        // may read or overwrite the intermediate value.
        if rows[j + 1..k]
            .iter()
            .filter(|r| !r.bytes.is_empty())
            .any(|r| {
                let d = crate::post_alloc_opt::x86::decode::decode_liveness(&r.bytes);
                (d.reads | d.writes) & (1u128 << h) != 0
            })
        {
            continue;
        }
        if [tmp, h, x, dst].contains(&4)
            || tmp == h
            || tmp == x
            || (dst != tmp && !is_gpr_dead_from(rows, k + 1, tmp, live))
            || (dst != h && !is_gpr_dead_from(rows, k + 1, h, live))
            || !FlagsLivenessCursor::default().is_dead_from(rows, k + 1, flags_dead)
        {
            continue;
        }
        let mut fused = encode_mov_r64_r64(x, h);
        fused.bytes[1] = op;
        rows[i].bytes.clear();
        rows[z].bytes.clear();
        fused.write_into(&mut rows[j].bytes);
        if dst == h {
            rows[k].bytes.clear();
        } else {
            encode_mov_r64_r64(h, dst).write_into(&mut rows[k].bytes);
        }
        changed = true;
    }
    changed
}
/// Follow the carry through unrelated reloads and stores. Never cross
/// an unknown encoding, flag access, or use/definition of the carry byte.
/// Bound the search even in heavily spilled arithmetic blocks.
fn carry_consumer(
    rows: &[FunctionFragmentInstructionSpan],
    start: usize,
    tmp: u8,
) -> Option<usize> {
    let protected = REG_FLAGS | (1u128 << tmp);
    for (offset, row) in rows[start..].iter().take(12).enumerate() {
        if row.bytes.is_empty() {
            continue;
        }
        if sum(&row.bytes).is_some() || sub_regs(&row.bytes).is_some() {
            return Some(start + offset);
        }
        let d = crate::post_alloc_opt::x86::decode::decode_liveness(&row.bytes);
        if d.is_barrier || (d.reads | d.writes) & protected != 0 {
            return None;
        }
    }
    None
}
fn sum(bytes: &[u8]) -> Option<(u8, u8, u8)> {
    let (dst, a) = match_lea64(bytes)?;
    let sib = a.sib?;
    let index = ((sib >> 3) & 7) | (a.rex_x << 3);
    if sib >> 6 != 0 || index == 4 || a.disp != [0; 4] || (a.mod_bits == 0 && sib & 7 == 5) {
        return None;
    }
    Some((dst, (sib & 7) | (a.rex_b << 3), index))
}
fn sub_regs(bytes: &[u8]) -> Option<(u8, u8)> {
    let &[rex, op, m] = bytes else { return None };
    match_mov_r64_r64(&[
        rex,
        match op {
            0x29 => 0x89,
            0x2b => 0x8b,
            _ => return None,
        },
        m,
    ])
}

fn next_non_empty(region: &[FunctionFragmentInstructionSpan], start: usize) -> Option<usize> {
    region[start..]
        .iter()
        .position(|row| !row.bytes.is_empty())
        .map(|off| start + off)
}

/// Forward-scanning cursor tracking the next instruction in `region` that
/// either reads, writes, or acts as a barrier for `RFLAGS`. Keeps `RFLAGS`
/// liveness checks linear across the whole region with zero allocations.
#[derive(Default)]
struct FlagsLivenessCursor {
    valid: bool,       // Must be cleared whenever any instruction in `region` is mutated.
    scan_start: usize, // Start index of the cached scan; queries inside `scan_start..=next_event` hit the cache.
    next_event: usize, // Index of the first flag read/write/barrier at or after `scan_start` (or `region.len()`).
    dead_before_event: bool, // True iff `next_event` overwrites `RFLAGS` before any read (or `flags_dead_at_end` at end).
}

impl FlagsLivenessCursor {
    /// Returns `true` if `RFLAGS` is unconditionally overwritten by some later
    /// instruction in `region[start..]` before any instruction that reads
    /// `RFLAGS` or is a scheduling barrier.
    fn is_dead_from(
        &mut self,
        region: &[FunctionFragmentInstructionSpan],
        start: usize,
        flags_dead_at_end: bool,
    ) -> bool {
        if self.valid && start >= self.scan_start && start <= self.next_event {
            return self.dead_before_event;
        }
        self.valid = true;
        self.scan_start = start;
        for (offset, row) in region[start..].iter().enumerate() {
            if row.bytes.is_empty() {
                continue;
            }
            let d = crate::post_alloc_opt::x86::decode::decode_liveness(&row.bytes);
            if d.is_barrier {
                if row.bytes.as_slice() == [0xc5, 0xf8, 0x77]
                    || decode_vex_simd_gpr_reads(&row.bytes).is_some()
                {
                    continue;
                }
                self.next_event = start + offset;
                self.dead_before_event = false;
                return false;
            }
            if (d.reads & REG_FLAGS) != 0 {
                self.next_event = start + offset;
                self.dead_before_event = false;
                return false;
            }
            if (d.writes & REG_FLAGS) != 0 {
                self.next_event = start + offset;
                self.dead_before_event = true;
                return true;
            }
        }
        self.next_event = region.len();
        self.dead_before_event = flags_dead_at_end;
        flags_dead_at_end
    }
}

#[derive(Debug, Clone, Copy)]
enum KnownFlagOp {
    /// Exact pure register-only `cmp`/`test` instruction and its GPR dependencies.
    ExactRegCmpOrTest {
        len: u8,
        bytes: [u8; 15],
        dep_gprs: u16,
    },
    Result {
        register: u8,
        wide: bool,
        logical: bool,
    },
}

impl KnownFlagOp {
    fn dep_gprs(&self) -> u16 {
        match *self {
            Self::ExactRegCmpOrTest { dep_gprs, .. } => dep_gprs,
            Self::Result { register, .. } => 1u16 << register,
        }
    }
}

/// Match a pure register-only `cmp` or `test` instruction (`mod == 3`, no memory
/// operands) and return the bitmask of GPRs it depends on.
fn match_pure_reg_cmp_or_test(bytes: &[u8]) -> Option<u16> {
    if bytes.len() < 2 || bytes[0] == 0x66 {
        return None;
    }
    let mut idx = 0;
    let mut rex = 0u8;
    if (bytes[idx] & 0xf0) == 0x40 {
        rex = bytes[idx];
        idx += 1;
        if idx >= bytes.len() {
            return None;
        }
    }
    let rex_r = ((rex >> 2) & 1) << 3;
    let rex_x = (rex >> 1) & 1;
    let rex_b = (rex & 1) << 3;
    if rex_x != 0 {
        return None;
    }
    let op = bytes[idx];
    idx += 1;
    let modrm = *bytes.get(idx)?;
    idx += 1;
    if (modrm >> 6) != 3 {
        return None;
    }
    let reg_low = (modrm >> 3) & 7;
    let rm = (modrm & 7) | rex_b;
    match op {
        // `cmp r, r` (`0x39`, `0x3b`) and `test r, r` (`0x85`)
        0x39 | 0x3b | 0x85 if idx == bytes.len() => {
            let reg = reg_low | rex_r;
            Some((1u16 << reg) | (1u16 << rm))
        }
        // `cmp r, imm8` (`0x83 /7`)
        0x83 if reg_low == 7 && rex_r == 0 && idx + 1 == bytes.len() => Some(1u16 << rm),
        // `cmp r, imm32` (`0x81 /7`)
        0x81 if reg_low == 7 && rex_r == 0 && idx + 4 == bytes.len() => Some(1u16 << rm),
        // `test r8, imm8` (`0xf6 /0`)
        0xf6 if reg_low == 0 && rex_r == 0 && idx + 1 == bytes.len() && (rex != 0 || rm < 4) => {
            Some(1u16 << rm)
        }
        // `test r32/r64, imm32` (`0xf7 /0`)
        0xf7 if reg_low == 0 && rex_r == 0 && idx + 4 == bytes.len() => Some(1u16 << rm),
        _ => None,
    }
}

/// Match 64-bit `mov %src, %dst` (`REX.W 0x89|0x8b modrm(mod=3)`), returning `(src, dst)`.
fn match_mov_r64_r64(bytes: &[u8]) -> Option<(u8, u8)> {
    if bytes.len() != 3 {
        return None;
    }
    let rex = bytes[0];
    if (rex & 0xfa) != 0x48 {
        return None;
    }
    let op = bytes[1];
    let modrm = bytes[2];
    if (modrm >> 6) != 3 {
        return None;
    }
    let reg = ((modrm >> 3) & 7) | (((rex >> 2) & 1) << 3);
    let rm = (modrm & 7) | ((rex & 1) << 3);
    match op {
        0x89 => Some((reg, rm)),
        0x8b => Some((rm, reg)),
        _ => None,
    }
}

/// Match 64-bit `and $imm, %dst` (`REX.W 0x83 /4 imm8` or `REX.W 0x81 /4 imm32`),
/// returning `(dst, sign_extended_imm32)`.
fn match_and64_imm(bytes: &[u8]) -> Option<(u8, i32)> {
    if bytes.len() < 4 {
        return None;
    }
    let rex = bytes[0];
    if (rex & 0xfe) != 0x48 {
        return None;
    }
    let op = bytes[1];
    let modrm = bytes[2];
    if (modrm >> 6) != 3 || ((modrm >> 3) & 7) != 4 {
        return None;
    }
    let dst = (modrm & 7) | ((rex & 1) << 3);
    match op {
        0x83 if bytes.len() == 4 => Some((dst, i32::from(bytes[3] as i8))),
        0x81 if bytes.len() == 7 => {
            let imm = i32::from_le_bytes([bytes[3], bytes[4], bytes[5], bytes[6]]);
            Some((dst, imm))
        }
        _ => None,
    }
}

/// Match 64-bit `and %src, %dst` (`REX.W 0x21|0x23 modrm(mod=3)`), returning `(dst, src)`.
fn match_and64_reg_reg(bytes: &[u8]) -> Option<(u8, u8)> {
    if bytes.len() != 3 {
        return None;
    }
    let rex = bytes[0];
    if (rex & 0xfa) != 0x48 {
        return None;
    }
    let op = bytes[1];
    let modrm = bytes[2];
    if (modrm >> 6) != 3 {
        return None;
    }
    let reg = ((modrm >> 3) & 7) | (((rex >> 2) & 1) << 3);
    let rm = (modrm & 7) | ((rex & 1) << 3);
    match op {
        0x21 => Some((rm, reg)),
        0x23 => Some((reg, rm)),
        _ => None,
    }
}

/// Encode `test $imm, %reg` with bit-identical SF/ZF/PF/CF/OF to 64-bit `and $imm, %reg`.
/// Uses 3–4 byte `testb $imm8, %r8` for `0..=0x7f` (bit 7 == 0 so SF == 0 in both 8-bit
/// and 64-bit widths) and 7-byte `testq $imm32, %r64` otherwise.
fn encode_test64_imm(reg: u8, imm: i32, out: &mut machine_code::InstructionBytes) {
    out.clear();
    let low = reg & 7;
    if (0..=0x7f).contains(&imm) {
        if reg >= 8 {
            out.push(0x41);
        } else if reg >= 4 {
            out.push(0x40);
        }
        out.extend_from_slice(&[0xf6, 0xc0 | low, imm as u8]);
    } else {
        let rex = 0x48 | ((reg >> 3) & 1);
        out.extend_from_slice(&[rex, 0xf7, 0xc0 | low]);
        out.extend_from_slice(&imm.to_le_bytes());
    }
}

/// Encode `testq %a, %b` (`REX.W 0x85 /r`).
fn encode_test64_reg(a: u8, b: u8, out: &mut machine_code::InstructionBytes) {
    let rex = 0x48 | (((a >> 3) & 1) << 2) | ((b >> 3) & 1);
    let modrm = 0xc0 | ((a & 7) << 3) | (b & 7);
    out.clear();
    out.extend_from_slice(&[rex, 0x85, modrm]);
}

/// Use the exact decoder for operand direction, memory addressing and REX.
fn scalar_result_flags(bytes: &[u8]) -> Option<KnownFlagOp> {
    let (wide, instruction) = scalar_operands(bytes);
    let logical = match instruction {
        [0x09 | 0x0b | 0x21 | 0x23 | 0x25 | 0x31 | 0x33, ..] => true,
        [0x01 | 0x03 | 0x29 | 0x2b, ..] => false,
        [0x81 | 0x83, operands, ..] => match (operands >> 3) & 7 {
            1 | 4 | 6 => true,
            0 | 5 => false,
            _ => return None,
        },
        _ => return None,
    };
    let decoded = decode_x86_64(bytes);
    let written = decoded.writes as u16;
    if decoded.is_barrier || !written.is_power_of_two() || decoded.writes & REG_FLAGS == 0 {
        return None;
    }
    Some(KnownFlagOp::Result {
        register: written.trailing_zeros() as u8,
        wide,
        logical,
    })
}

/// Match BMI1 `blsr dst, src` (`VEX.NDD.LZ.0F38.W1 F3 /1`) and return `dst`.
fn match_bmi1_blsr_dst(bytes: &[u8]) -> Option<u8> {
    let &[0xc4, map, control, 0xf3, operands] = bytes else {
        return None;
    };
    if (map & 0x1f) == 2
        && (control & 0x87) == 0x80
        && (operands >> 6) == 3
        && ((operands >> 3) & 7) == 1
    {
        Some((!control >> 3) & 15)
    } else {
        None
    }
}

/// True iff all subsequent readers of `RFLAGS` read only `ZF` (`E`/`NE`),
/// which BMI1 `blsr` sets identically to `test dst, dst` (leaving `PF` undefined).
fn blsr_zf_suffices(
    following: &[FunctionFragmentInstructionSpan],
    flags_dead_at_end: bool,
    final_branch: Option<&[u8]>,
) -> bool {
    let is_zf_only = |opcode: u8| matches!(opcode & 15, 4 | 5);
    for row in following {
        if row.bytes.is_empty() {
            continue;
        }
        let decoded = decode_x86_64(&row.bytes);
        if decoded.is_barrier {
            return false;
        }
        if decoded.reads & REG_FLAGS != 0 {
            let (_, instruction) = scalar_operands(&row.bytes);
            if !matches!(instruction, [0x0f, condition @ (0x40..=0x4f | 0x90..=0x9f), _] if is_zf_only(*condition))
            {
                return false;
            }
        }
        if decoded.writes & REG_FLAGS != 0 {
            return true;
        }
    }
    if flags_dead_at_end {
        return true;
    }
    let Some(branch) = final_branch else {
        return false;
    };
    match branch {
        [condition @ 0x70..=0x7f, ..] => is_zf_only(*condition),
        [0x0f, condition @ 0x80..=0x8f, ..] => is_zf_only(*condition),
        _ => false,
    }
}

/// Match `test r64, r64` (`REX.W 0x85 /r` with `mod == 3 && reg == rm`).
fn match_test_r64_self(bytes: &[u8]) -> Option<u8> {
    if bytes.len() != 3 {
        return None;
    }
    let rex = bytes[0];
    if (rex & 0xf8) != 0x48 || bytes[1] != 0x85 {
        return None;
    }
    let rex_r = ((rex >> 2) & 1) << 3;
    let rex_x = (rex >> 1) & 1;
    let rex_b = (rex & 1) << 3;
    if rex_x != 0 {
        return None;
    }
    let modrm = bytes[2];
    if (modrm >> 6) != 3 {
        return None;
    }
    let reg = ((modrm >> 3) & 7) | rex_r;
    let rm = (modrm & 7) | rex_b;
    if reg == rm { Some(reg) } else { None }
}

fn dword_copy(bytes: &[u8]) -> Option<(u8, u8)> {
    let (prefix, instruction) = match bytes {
        [prefix @ (0x40 | 0x41 | 0x44 | 0x45), instruction @ ..] => (*prefix, instruction),
        _ => (0, bytes),
    };
    let [opcode @ (0x89 | 0x8b), operands @ 0xc0..=0xff] = instruction else {
        return None;
    };
    let register = ((operands >> 3) & 7) | ((prefix & 4) << 1);
    let other = (operands & 7) | ((prefix & 1) << 3);
    Some(if *opcode == 0x89 {
        (register, other)
    } else {
        (other, register)
    })
}

fn match_mov_r32_self(bytes: &[u8]) -> Option<u8> {
    let (source, destination) = dword_copy(bytes)?;
    (source == destination).then_some(destination)
}

/// Returns `true` if `bytes` writes a 32-bit (zero-extended to 64-bit) result into `dst`
/// (`0..15`), making an immediately following `mov %r32, %r32` a dead NOP.
fn writes_zero_extended_u32_to(bytes: &[u8], dst: u8) -> bool {
    if bytes.is_empty() || bytes[0] == 0x66 || decode_x86_64(bytes).is_barrier {
        return false;
    }
    let mut idx = 0;
    let mut rex = 0u8;
    if (bytes[idx] & 0xf0) == 0x40 {
        rex = bytes[idx];
        idx += 1;
        if idx >= bytes.len() {
            return false;
        }
    }
    let rex_w = (rex >> 3) & 1;
    let rex_r = ((rex >> 2) & 1) << 3;
    let rex_x = (rex >> 1) & 1;
    let rex_b = (rex & 1) << 3;
    let op = bytes[idx];
    idx += 1;

    // `movzbl` (`0x0f 0xb6`) / `movzwl` (`0x0f 0xb7`) always zero-extend to 64 bits
    // regardless of `REX.W`.
    if op == 0x0f {
        let Some(&op2) = bytes.get(idx) else {
            return false;
        };
        idx += 1;
        if matches!(op2, 0xb6 | 0xb7) {
            let Some(&modrm) = bytes.get(idx) else {
                return false;
            };
            let reg = ((modrm >> 3) & 7) | rex_r;
            return reg == dst;
        }
        // IMUL and MOVSX into r32 both clear bits 63:32.
        if matches!(op2, 0xaf | 0xbe | 0xbf) && rex_w == 0 {
            let Some(&modrm) = bytes.get(idx) else {
                return false;
            };
            let reg = ((modrm >> 3) & 7) | rex_r;
            return reg == dst;
        }
        return false;
    }

    // All remaining forms require 32-bit operand size (`REX.W == 0`).
    if rex_w != 0 {
        return false;
    }

    // `mov r32, imm32` (`0xb8..=0xbf`)
    if (0xb8..=0xbf).contains(&op) {
        return rex_x == 0 && bytes.len() == idx + 4 && ((op - 0xb8) | rex_b) == dst;
    }

    let Some(&modrm) = bytes.get(idx) else {
        return false;
    };
    let mode = modrm >> 6;
    let reg = ((modrm >> 3) & 7) | rex_r;
    let rm = (modrm & 7) | rex_b;

    match op {
        0x25 => dst == 0,
        0xd1 => mode == 3 && rm == dst,
        // MOV, LEA, ALU and IMUL with the destination in ModRM.reg.
        0x8b | 0x8d | 0x03 | 0x0b | 0x23 | 0x2b | 0x33 | 0x69 | 0x6b => reg == dst,
        // `mov r/m32, r32`, 32-bit ALU `r/m32, r32` (register destination only)
        0x89 | 0x01 | 0x09 | 0x21 | 0x29 | 0x31 => mode == 3 && rm == dst,
        // 32-bit immediate ALU (`0x81`/`0x83`, subop != 7 [cmp]) and shifts (`0xc1`, subop in 4|5|7)
        0x81 | 0x83 => mode == 3 && ((modrm >> 3) & 7) != 7 && rm == dst,
        0xc1 => {
            mode == 3
                && matches!((modrm >> 3) & 7, 4 | 5 | 7)
                && rm == dst
                && bytes.get(idx + 1).is_some_and(|&count| (count & 31) != 0)
        }
        _ => false,
    }
}

/// Match `mov $imm, %r` (`mov r32, imm32`, `movq $imm32, r64`, or `movabs $imm64, r64`),
/// returning `(dst, exact_64bit_value)`. None of these modify `RFLAGS`.
fn match_mov_imm_to_gpr(bytes: &[u8]) -> Option<(u8, u64)> {
    match bytes {
        [op @ 0xb8..=0xbf, b0, b1, b2, b3] => Some((
            op - 0xb8,
            u64::from(u32::from_le_bytes([*b0, *b1, *b2, *b3])),
        )),
        [0x41, op @ 0xb8..=0xbf, b0, b1, b2, b3] => Some((
            8 + (op - 0xb8),
            u64::from(u32::from_le_bytes([*b0, *b1, *b2, *b3])),
        )),
        [rex @ (0x48 | 0x49), 0xc7, modrm, b0, b1, b2, b3]
            if (*modrm >> 6) == 3 && ((*modrm >> 3) & 7) == 0 =>
        {
            let dst = (modrm & 7) | ((rex & 1) << 3);
            let imm = i64::from(i32::from_le_bytes([*b0, *b1, *b2, *b3])) as u64;
            Some((dst, imm))
        }
        [
            rex @ (0x48 | 0x49),
            op @ 0xb8..=0xbf,
            b0,
            b1,
            b2,
            b3,
            b4,
            b5,
            b6,
            b7,
        ] => {
            let dst = (op - 0xb8) | ((rex & 1) << 3);
            let imm = u64::from_le_bytes([*b0, *b1, *b2, *b3, *b4, *b5, *b6, *b7]);
            Some((dst, imm))
        }
        _ => None,
    }
}

/// Match `xor %r32, %r32` (`[0x45]? 0x31|0x33 modrm(mod=3, reg==rm)`).
fn match_xor_r32_self(bytes: &[u8]) -> Option<u8> {
    let (rex_r, rex_b, modrm) = match bytes {
        [0x31 | 0x33, m] => (0u8, 0u8, *m),
        [0x45, 0x31 | 0x33, m] => (8u8, 8u8, *m),
        _ => return None,
    };
    if (modrm >> 6) != 3 {
        return None;
    }
    let reg = ((modrm >> 3) & 7) | rex_r;
    let rm = (modrm & 7) | rex_b;
    if reg == rm { Some(reg) } else { None }
}

fn encode_mov_r64_r64(src: u8, dst: u8) -> EncodedInsn16 {
    encode_gpr_copy(src, dst, true)
}

fn encode_gpr_copy(src: u8, dst: u8, wide: bool) -> EncodedInsn16 {
    let rex = 0x40 | (u8::from(wide) << 3) | (((src >> 3) & 1) << 2) | ((dst >> 3) & 1);
    let modrm = 0xc0 | ((src & 7) << 3) | (dst & 7);
    EncodedInsn16::from_slice(&[rex, 0x89, modrm][usize::from(rex == 0x40)..])
}

fn encode_lea_base_disp(dst: u8, base: u8, disp: i32) -> EncodedInsn16 {
    let rex = 0x48 | (((dst >> 3) & 1) << 2) | ((base >> 3) & 1);
    let base_low = base & 7;
    let needs_sib = base_low == 4;
    let mut out = EncodedInsn16::empty();
    out.push(rex);
    out.push(0x8d);
    if disp == 0 && base_low != 5 {
        out.push(((dst & 7) << 3) | base_low);
        if needs_sib {
            out.push(0x24);
        }
    } else if let Ok(d8) = i8::try_from(disp) {
        out.push(0x40 | ((dst & 7) << 3) | base_low);
        if needs_sib {
            out.push(0x24);
        }
        out.push(d8 as u8);
    } else {
        out.push(0x80 | ((dst & 7) << 3) | base_low);
        if needs_sib {
            out.push(0x24);
        }
        out.extend_from_slice(&disp.to_le_bytes());
    }
    out
}

fn encode_lea_base_index1(dst: u8, base: u8, index: u8) -> EncodedInsn16 {
    debug_assert_ne!(index, 4, "rsp cannot be a SIB index register");
    let rex = 0x48 | (((dst >> 3) & 1) << 2) | (((index >> 3) & 1) << 1) | ((base >> 3) & 1);
    let sib = ((index & 7) << 3) | (base & 7);
    if (base & 7) == 5 {
        EncodedInsn16::from_slice(&[rex, 0x8d, 0x40 | ((dst & 7) << 3) | 4, sib, 0x00])
    } else {
        EncodedInsn16::from_slice(&[rex, 0x8d, ((dst & 7) << 3) | 4, sib])
    }
}

fn encode_lea_scaled_index(dst: u8, index: u8, shift: u8) -> EncodedInsn16 {
    debug_assert_ne!(index, 4, "rsp cannot be a SIB index register");
    debug_assert!(matches!(shift, 2 | 3));
    let rex = 0x48 | (((dst >> 3) & 1) << 2) | (((index >> 3) & 1) << 1);
    let modrm = ((dst & 7) << 3) | 4;
    let sib = (shift << 6) | ((index & 7) << 3) | 5;
    EncodedInsn16::from_slice(&[rex, 0x8d, modrm, sib, 0, 0, 0, 0])
}

/// Try to fold `mov %src, %dst; <alu on %dst>` into a single 3-address `lea`
/// writing `%dst` (caller verifies `src != dst`, `dst != 4`, and `RFLAGS` is dead after).
fn try_fold_mov_and_alu_to_lea(bytes: &[u8], src: u8, dst: u8) -> Option<EncodedInsn16> {
    // `add $imm32, %rax` (`48 05 id`) / `sub $imm32, %rax` (`48 2d id`).
    if dst == 0
        && let [0x48, op @ (0x05 | 0x2d), b0, b1, b2, b3] = *bytes
    {
        let imm = i32::from_le_bytes([b0, b1, b2, b3]);
        let disp = if op == 0x05 { imm } else { imm.checked_neg()? };
        return Some(encode_lea_base_disp(dst, src, disp));
    }

    if bytes.len() < 3 {
        return None;
    }
    let rex = bytes[0];
    if (rex & 0xf8) != 0x48 || ((rex >> 1) & 1) != 0 {
        return None;
    }
    let rex_r = (rex >> 2) & 1;
    let rex_b = rex & 1;
    let op = bytes[1];
    let modrm = bytes[2];
    if (modrm >> 6) != 3 {
        return None;
    }
    let reg_field = (modrm >> 3) & 7;
    let reg = reg_field | (rex_r << 3);
    let rm = (modrm & 7) | (rex_b << 3);

    match op {
        // `shl $1, %dst` (`REX.W 0xd1 /4`)
        0xd1 if bytes.len() == 3 && rex_r == 0 && reg_field == 4 && rm == dst => {
            if src == 4 {
                return None;
            }
            Some(encode_lea_base_index1(dst, src, src))
        }
        // `shl $1/$2/$3, %dst` (`REX.W 0xc1 /4 ib`)
        0xc1 if bytes.len() == 4 && rex_r == 0 && reg_field == 4 && rm == dst => {
            if src == 4 {
                return None;
            }
            match bytes[3] {
                1 => Some(encode_lea_base_index1(dst, src, src)),
                s @ (2 | 3) => Some(encode_lea_scaled_index(dst, src, s)),
                _ => None,
            }
        }
        // `add $imm8, %dst` (`0x83 /0`) / `sub $imm8, %dst` (`0x83 /5`)
        0x83 if bytes.len() == 4 && rex_r == 0 && rm == dst && matches!(reg_field, 0 | 5) => {
            let imm = i32::from(bytes[3] as i8);
            let disp = if reg_field == 0 { imm } else { -imm };
            Some(encode_lea_base_disp(dst, src, disp))
        }
        // `add $imm32, %dst` (`0x81 /0`) / `sub $imm32, %dst` (`0x81 /5`)
        0x81 if bytes.len() == 7 && rex_r == 0 && rm == dst && matches!(reg_field, 0 | 5) => {
            let imm = i32::from_le_bytes([bytes[3], bytes[4], bytes[5], bytes[6]]);
            let disp = if reg_field == 0 {
                imm
            } else {
                imm.checked_neg()?
            };
            Some(encode_lea_base_disp(dst, src, disp))
        }
        // `add %rC, %dst` (`0x01 /r` writes `rm`, `0x03 /r` writes `reg`)
        0x01 | 0x03 if bytes.len() == 3 => {
            let other = if op == 0x01 && rm == dst {
                reg
            } else if op == 0x03 && reg == dst {
                rm
            } else {
                return None;
            };
            let other = if other == dst { src } else { other };
            if src == 4 && other == 4 {
                return None;
            }
            let (base, index) = if other == 4 {
                (other, src)
            } else {
                (src, other)
            };
            Some(encode_lea_base_index1(dst, base, index))
        }
        _ => None,
    }
}

/// Match the entire baseline BSF/BSR span from append_baseline_bit_scan.
/// The scan sets ZF for zero and leaves its destination undefined in that
/// case. Preserve the final XOR for leading zeros, including its flags.
fn specialize_bit_scan(region: &mut [FunctionFragmentInstructionSpan], index: usize) -> bool {
    let bytes = &region[index].bytes;
    let (prefix, instruction) = match bytes.as_slice() {
        [prefix @ 0x40..=0x4f, instruction @ ..] => (*prefix, instruction),
        _ => (0, bytes.as_slice()),
    };
    let [
        0x0f,
        opcode @ (0xbc | 0xbd),
        operands @ 0xc0..=0xff,
        0x75,
        skip @ (5 | 6),
        tail @ ..,
    ] = instruction
    else {
        return false;
    };
    let source = (operands & 7) | ((prefix & 1) << 3);
    let destination = ((operands >> 3) & 7) | ((prefix & 4) << 1);
    let wide = prefix & 8 != 0;
    let width = if wide { 64 } else { 32 };
    let leading = *opcode == 0xbd;
    let sentinel = if leading { 2 * width - 1 } else { width };
    let Some((fallback, suffix)) = tail.split_at_checked(usize::from(*skip)) else {
        return false;
    };
    let expected_xor = [0x41, 0x83, 0xf0 | (destination & 7), width - 1];
    if destination == 4
        || match_mov_imm_to_gpr(fallback) != Some((destination, u64::from(sentinel)))
        || if leading {
            suffix != &expected_xor[usize::from(destination < 8)..]
        } else {
            !suffix.is_empty()
        }
    {
        return false;
    }
    let scan_end = bytes.len() - tail.len() - 2;
    let suffix_start = bytes.len() - suffix.len();
    if scan_source_nonzero(&region[..index], source, wide) {
        region[index].bytes.drain(scan_end..suffix_start);
        return true;
    }
    // Only borrow a register that this straight-line region already
    // overwrites before reading. A dead live-out alone would not authorize
    // clobbering an otherwise untouched nonvolatile register.
    let Some(scratch) = scan_scratch(&region[index + 1..], destination) else {
        return false;
    };
    let output = &mut region[index].bytes;
    output.truncate(scan_end);
    if scratch >= 8 {
        output.push(0x41);
    }
    output.extend([0xb8 | (scratch & 7), sentinel, 0, 0, 0]);
    let rex = 0x40 | ((destination >> 3) << 2) | (scratch >> 3);
    if rex != 0x40 {
        output.push(rex);
    }
    // CMOVZ r32 clears the high half. A nonzero scan index fits in six bits.
    output.extend([0x0f, 0x44, 0xc0 | ((destination & 7) << 3) | (scratch & 7)]);
    if leading {
        output.extend_from_slice(&expected_xor[usize::from(destination < 8)..]);
    }
    true
}

fn scan_source_nonzero(
    preceding: &[FunctionFragmentInstructionSpan],
    mut source: u8,
    wide: bool,
) -> bool {
    for row in preceding.iter().rev().take(16) {
        let bytes = row.bytes.as_slice();
        if bytes.is_empty() {
            continue;
        }
        if let Some((register, value)) = match_mov_imm_to_gpr(bytes)
            && register == source
        {
            return if wide { value != 0 } else { value as u32 != 0 };
        }
        if let Some((original, copy)) = match_mov_r64_r64(bytes)
            && copy == source
        {
            source = original;
            continue;
        }
        // A selected OR can include the initializing copy. A nonzero
        // imm8/imm32 always sets at least one bit in the low 32 bits.
        let operation = if bytes.len() > 3 && match_mov_r64_r64(&bytes[..3]).is_some() {
            &bytes[3..]
        } else {
            bytes
        };
        let (extension, operation) = match operation {
            [prefix @ (0x40 | 0x41 | 0x48 | 0x49), rest @ ..] => ((prefix & 1) << 3, rest),
            _ => (0, operation),
        };
        if let [opcode, operand @ 0xc8..=0xcf, immediate @ ..] = operation
            && matches!((*opcode, immediate.len()), (0x83, 1) | (0x81, 4))
            && (operand & 7) | extension == source
            && immediate.iter().any(|&byte| byte != 0)
        {
            return true;
        }
        let effects = crate::post_alloc_opt::x86::decode::decode_liveness(bytes);
        if effects.is_barrier || effects.writes & (1 << source) != 0 {
            return false;
        }
    }
    false
}

fn scan_scratch(following: &[FunctionFragmentInstructionSpan], destination: u8) -> Option<u8> {
    let mut available: u16 = !(1 << 4) & !(1 << destination);
    for row in following.iter().take(8) {
        if row.bytes.is_empty() {
            continue;
        }
        let effects = crate::post_alloc_opt::x86::decode::decode_liveness(&row.bytes);
        if effects.is_barrier {
            break;
        }
        available &= !(effects.reads as u16);
        let overwritten = effects.writes as u16 & available;
        if overwritten != 0 && !is_partial_gpr_write(&row.bytes) {
            return Some(overwritten.trailing_zeros() as u8);
        }
    }
    None
}

/// On BMI2, RORX can extract the same low field as a copied right shift.
/// The consumer must overwrite the rotated value and discard every wrapped
/// bit. AND replaces the shift flags, while MOVZX leaves them live.
pub(in crate::post_alloc_opt) fn fold_masked_shifts(
    region: &mut [FunctionFragmentInstructionSpan],
    flags_dead_at_end: bool,
) -> bool {
    let mut changed = false;
    let mut flags = FlagsLivenessCursor::default();
    for index in 0..region.len() {
        let bytes = &region[index].bytes;
        let Some((source, destination)) = bytes.get(..3).and_then(match_mov_r64_r64) else {
            continue;
        };
        if source == destination || destination == 4 {
            continue;
        }
        // Immediate shifts can include their input copy in the same span.
        let (shift_index, shift) = if bytes.len() == 3 {
            let Some(next) = next_non_empty(region, index + 1) else {
                continue;
            };
            (next, region[next].bytes.as_slice())
        } else {
            (index, &bytes[3..])
        };
        let prefix = 0x48 | (destination >> 3);
        let operand = 0xe8 | (destination & 7);
        let count = match *shift {
            [rex, 0xc1, register, count @ 1..=63] if rex == prefix && register == operand => count,
            [rex, 0xd1, register] if rex == prefix && register == operand => 1,
            _ => continue,
        };
        let Some(consumer) = next_non_empty(region, shift_index + 1) else {
            continue;
        };
        let mask = &region[consumer].bytes;
        if let Some((register, retained)) = immediate_mask(mask) {
            if register != destination || retained > (u64::MAX >> count) {
                continue;
            }
        } else if !((count <= 56 && match_movzbl_same_reg(mask, destination))
            || (count <= 48 && match_movzwl_same_reg(mask, destination))
            || (count <= 32 && match_mov_r32_self(mask) == Some(destination)))
            || !flags.is_dead_from(region, consumer + 1, flags_dead_at_end)
        {
            continue;
        }
        // VEX.LZ.F2.0F3A.W1 F0 /r ib. RORX has no implicit count register.
        let map = 0xe3 ^ ((destination & 8) << 4) ^ ((source & 8) << 2);
        let operands = 0xc0 | ((destination & 7) << 3) | (source & 7);
        region[index].bytes.clear();
        let output = &mut region[shift_index].bytes;
        output.clear();
        output.extend([0xc4, map, 0xfb, 0xf0, operands, count]);
        changed = true;
        flags.valid = false;
    }
    changed
}

fn immediate_mask(bytes: &[u8]) -> Option<(u8, u64)> {
    if let Some((register, mask)) = match_and64_imm(bytes) {
        return Some((register, mask as i64 as u64));
    }
    let (extension, instruction) = match bytes {
        [0x41, instruction @ ..] => (8, instruction),
        _ => (0, bytes),
    };
    let (operand, mask) = match *instruction {
        [0x25, low, second, third, high] if extension == 0 => {
            return Some((0, u64::from(u32::from_le_bytes([low, second, third, high]))));
        }
        [0x83, operand, immediate] => (operand, i32::from(immediate as i8) as u32),
        [0x81, operand, low, second, third, high] => {
            (operand, u32::from_le_bytes([low, second, third, high]))
        }
        _ => return None,
    };
    (operand & 0xf8 == 0xe0).then_some((extension | (operand & 7), u64::from(mask)))
}

/// Forward-fold `mov %src, %dst` into the immediately following instruction `bytes`
/// (caller has verified `src != dst` and `dst != 4`).
/// Returns `Some((new_bytes, overwrites_dst))`, where `overwrites_dst == true` means
/// `new_bytes` overwrites `%dst` itself so the caller does not need `%dst` to be dead
/// after `new_bytes`.
fn try_fold_mov_r64_into_next(bytes: &[u8], src: u8, dst: u8) -> Option<(EncodedInsn16, bool)> {
    if let Some(shift) = bmi2_register_shift(bytes) {
        if shift.value != dst && shift.count != dst {
            return None;
        }
        // Both inputs are read before the destination is written. Replace
        // both when they alias, preserving W, the direction and VEX.R.
        let mut rewritten = EncodedInsn16::from_slice(bytes);
        if shift.value == dst {
            rewritten.bytes[1] = (bytes[1] & !0x20) | ((!src & 8) << 2);
            rewritten.bytes[4] = (bytes[4] & !7) | (src & 7);
        }
        if shift.count == dst {
            rewritten.bytes[2] = (bytes[2] & !0x78) | ((!src & 15) << 3);
        }
        return Some((rewritten, shift.destination == dst));
    }
    // 1. `mov %src, %dst; mov %dst, %c` -> `mov %src, %c` (or empty if `src == c`).
    if let Some((next_src, next_dst)) = match_mov_r64_r64(bytes)
        && next_src == dst
    {
        return Some((
            if src == next_dst {
                EncodedInsn16::empty()
            } else {
                encode_mov_r64_r64(src, next_dst)
            },
            false,
        ));
    }

    // 1b. VEX/EVEX SIMD memory op reading `%dst` in its base/index addressing mode:
    //     `mov %src, %dst; vmov*/vpmadd*/vpadd* ...(%dst)...` -> substitute `%dst -> %src`.
    if matches!(bytes.first(), Some(0xc4 | 0xc5 | 0x62))
        && let Some(mut vex) = VexPrefix::parse(bytes)
        && let Some(expected_imm) = vex.immediate_len()
        && let Some((reg_low, cur_addr, end)) = MemAddr::parse(bytes, vex.modrm_idx, vex.x, vex.b)
        && end + usize::from(expected_imm) == bytes.len()
        && let Some(new_addr) = cur_addr.replace_gpr(dst, src)
    {
        vex.x = new_addr.rex_x;
        vex.b = new_addr.rex_b;
        let mut out = EncodedInsn16::empty();
        vex.emit(&mut out);
        new_addr.emit(reg_low, &mut out);
        if expected_imm > 0 {
            out.extend_from_slice(&bytes[end..]);
        }
        return Some((out, false));
    }

    // 2. Scalar memory ops using `%dst` in their addressing mode (or as the stored
    //    value of `mov %dst, mem`).
    if let Some(res) = try_fold_mov_r64_into_scalar_mem_op(bytes, src, dst) {
        return Some(res);
    }

    if bytes.len() < 3 {
        return None;
    }
    let rex = bytes[0];
    if (rex & 0xf8) != 0x48 {
        return None;
    }
    let rex_r = (rex >> 2) & 1;
    let rex_x = (rex >> 1) & 1;
    let rex_b = rex & 1;
    let op = bytes[1];
    let modrm = bytes[2];

    // Two-operand IMUL reads its destination. Only replace the other input.
    if let [_, 0x0f, 0xaf, operands] = *bytes
        && rex_x == 0
        && operands >> 6 == 3
        && (operands & 7) | (rex_b << 3) == dst
        && ((operands >> 3) & 7) | (rex_r << 3) != dst
    {
        let prefix = (rex & !1) | (src >> 3);
        let source = (operands & 0xf8) | (src & 7);
        return Some((
            EncodedInsn16::from_slice(&[prefix, 0x0f, 0xaf, source]),
            false,
        ));
    }

    if (modrm >> 6) != 3 || rex_x != 0 {
        return None;
    }
    let reg = ((modrm >> 3) & 7) | (rex_r << 3);
    let rm = (modrm & 7) | (rex_b << 3);

    // 3. `cmp`/`test` reg-reg (`0x39`/`0x3b`/`0x85`): substitute `dst -> src` in either/both operands.
    if matches!(op, 0x39 | 0x3b | 0x85) && bytes.len() == 3 && (reg == dst || rm == dst) {
        let new_reg = if reg == dst { src } else { reg };
        let new_rm = if rm == dst { src } else { rm };
        let new_rex = 0x48 | (((new_reg >> 3) & 1) << 2) | ((new_rm >> 3) & 1);
        let new_modrm = 0xc0 | ((new_reg & 7) << 3) | (new_rm & 7);
        return Some((EncodedInsn16::from_slice(&[new_rex, op, new_modrm]), false));
    }

    // 4. `cmp $imm, %dst` (`0x83 /7`, `0x81 /7`) or `test $imm32, %dst` (`0xf7 /0`).
    if ((op == 0x83 && bytes.len() == 4 && ((modrm >> 3) & 7) == 7 && rex_r == 0)
        || (op == 0x81 && bytes.len() == 7 && ((modrm >> 3) & 7) == 7 && rex_r == 0)
        || (op == 0xf7 && bytes.len() == 7 && ((modrm >> 3) & 7) == 0 && rex_r == 0))
        && rm == dst
    {
        let mut out = EncodedInsn16::from_slice(bytes);
        out.bytes[0] = 0x48 | ((src >> 3) & 1);
        out.bytes[2] = (modrm & 0xf8) | (src & 7);
        return Some((out, false));
    }

    // 5. 64-bit reg-reg ALU (`add`/`or`/`and`/`sub`/`xor`): substitute non-destination source `dst -> src`.
    if bytes.len() == 3 {
        match op {
            // `op r/m64, r64`: writes `rm`, reads `reg` and `rm`.
            0x01 | 0x09 | 0x21 | 0x29 | 0x31 if reg == dst && rm != dst => {
                let new_rex = 0x48 | (((src >> 3) & 1) << 2) | ((rm >> 3) & 1);
                let new_modrm = 0xc0 | ((src & 7) << 3) | (rm & 7);
                return Some((EncodedInsn16::from_slice(&[new_rex, op, new_modrm]), false));
            }
            // `op r64, r/m64`: writes `reg`, reads `reg` and `rm`.
            0x03 | 0x0b | 0x23 | 0x2b | 0x33 if rm == dst && reg != dst => {
                let new_rex = 0x48 | (((reg >> 3) & 1) << 2) | ((src >> 3) & 1);
                let new_modrm = 0xc0 | ((reg & 7) << 3) | (src & 7);
                return Some((EncodedInsn16::from_slice(&[new_rex, op, new_modrm]), false));
            }
            _ => {}
        }
    }

    None
}

/// Forward-fold `mov %src, %dst` into a scalar memory op (load, store, `lea`,
/// `movzx`/`movsx`/`movslq`, or mem-reg ALU/`cmp`).
/// Substitutes `%dst -> %src` in the memory addressing mode and (for `mov %dst, mem`)
/// in the stored value register.
fn try_fold_mov_r64_into_scalar_mem_op(
    bytes: &[u8],
    src: u8,
    dst: u8,
) -> Option<(EncodedInsn16, bool)> {
    let mut idx = 0usize;
    let has_66 = bytes.first().copied() == Some(0x66);
    if has_66 {
        idx += 1;
    }
    let (had_rex, rex_w, rex_r, rex_x, rex_b) = if let Some(&b) = bytes.get(idx)
        && (b & 0xf0) == 0x40
    {
        idx += 1;
        (true, (b >> 3) & 1, (b >> 2) & 1, (b >> 1) & 1, b & 1)
    } else {
        (false, 0, 0, 0, 0)
    };
    let op_start = idx;
    let op1 = *bytes.get(idx)?;
    let (op_len, is_load_or_lea, is_mov64_store, is_8bit_reg) = match op1 {
        // `mov r/m, r` (load), `lea r/m, r`, `movslq r/m32, r64`
        0x8b | 0x8d | 0x63 => (1, true, false, false),
        // `mov r, r/m` (store)
        0x89 => (1, false, !has_66 && rex_w == 1, false),
        // `mov r8, r/m8` (store) / `mov r/m8, r8` (load — partial write, doesn't overwrite full 64b)
        0x88 | 0x8a => (1, false, false, true),
        // `add`/`or`/`and`/`sub`/`xor`/`cmp` with memory operand
        0x01 | 0x03 | 0x09 | 0x0b | 0x21 | 0x23 | 0x29 | 0x2b | 0x31 | 0x33 | 0x39 | 0x3b => {
            (1, false, false, false)
        }
        // `movzbl`/`movzwl`/`movsbl`/`movswl` (`0x0f 0xb6/0xb7/0xbe/0xbf`)
        0x0f => {
            let op2 = *bytes.get(idx + 1)?;
            if matches!(op2, 0xb6 | 0xb7 | 0xbe | 0xbf) {
                (2, true, false, false)
            } else {
                return None;
            }
        }
        _ => return None,
    };
    let modrm_idx = idx + op_len;
    let (reg_low, cur_addr, end) = MemAddr::parse(bytes, modrm_idx, rex_x, rex_b)?;
    if end != bytes.len() {
        return None;
    }
    let reg_full = reg_low | (rex_r << 3);

    // For 8-bit ops without REX, `reg_low >= 4` refers to `ah`/`ch`/`dh`/`bh` which
    // would change meaning if we added a REX prefix.
    if is_8bit_reg && !had_rex && reg_low >= 4 {
        return None;
    }

    let addr_replaced = cur_addr.replace_gpr(dst, src);
    let store_val_replaced = is_mov64_store && reg_full == dst;
    if addr_replaced.is_none() && !store_val_replaced {
        return None;
    }
    // If `reg_full == dst` is read (or partially written, preserving upper bits of `dst`)
    // and we did not also replace it with `src`, we cannot delete `mov %src, %dst`.
    if reg_full == dst && !store_val_replaced && (!is_load_or_lea || has_66) {
        return None;
    }
    let new_addr = addr_replaced.unwrap_or(cur_addr);
    let new_reg = if store_val_replaced { src } else { reg_full };

    // A full 32-bit or 64-bit load/lea whose destination register IS `dst` overwrites
    // all 64 bits of `dst`, so `dst` does not need to be dead afterward.
    let overwrites_dst = is_load_or_lea && !has_66 && new_reg == dst;

    let new_rex_r = (new_reg >> 3) & 1;
    let new_rex = 0x40 | (rex_w << 3) | (new_rex_r << 2) | (new_addr.rex_x << 1) | new_addr.rex_b;
    let mut out = EncodedInsn16::empty();
    if has_66 {
        out.push(0x66);
    }
    if new_rex != 0x40 || (is_8bit_reg && had_rex) {
        out.push(new_rex);
    }
    out.extend_from_slice(&bytes[op_start..modrm_idx]);
    new_addr.emit(new_reg & 7, &mut out);
    Some((out, overwrites_dst))
}

fn encode_xor_r32_self(reg: u8, out: &mut machine_code::InstructionBytes) {
    let low = reg & 7;
    let modrm = 0xc0 | (low << 3) | low;
    out.clear();
    if reg >= 8 {
        out.extend_from_slice(&[0x45, 0x31, modrm]);
    } else {
        out.extend_from_slice(&[0x31, modrm]);
    }
}

/// Match `sete r8` (`[0x40|0x41]? 0x0f 0x94 /0` with `mod == 3`).
fn match_sete_r8(bytes: &[u8]) -> Option<u8> {
    match_setcc_r8(bytes, 0x94)
}
fn match_setcc_r8(bytes: &[u8], opcode: u8) -> Option<u8> {
    let (rex_b, rest) = match bytes {
        [0x0f, op, modrm] if *op == opcode => (0u8, *modrm),
        [rex @ (0x40 | 0x41), 0x0f, op, modrm] if *op == opcode => ((rex & 1) << 3, *modrm),
        _ => return None,
    };
    if (rest >> 6) != 3 || ((rest >> 3) & 7) != 0 {
        return None;
    }
    let reg = (rest & 7) | rex_b;
    // Without REX, rm 4..7 refers to ah/ch/dh/bh; only match spl/bpl/sil/dil with REX.
    if bytes.len() == 3 && reg >= 4 {
        return None;
    }
    Some(reg)
}

fn flip_sete_to_setne(bytes: &mut [u8]) {
    if bytes.len() == 3 {
        bytes[1] = 0x95;
    } else if bytes.len() == 4 {
        bytes[2] = 0x95;
    }
}

/// Match `movzbl r8, r32` where source and destination are the same register `target`.
fn match_movzbl_same_reg(bytes: &[u8], target: u8) -> bool {
    match_movzx_same_reg(bytes, target, 0xb6)
}

fn match_movzwl_same_reg(bytes: &[u8], target: u8) -> bool {
    match_movzx_same_reg(bytes, target, 0xb7)
}

fn match_movzx_same_reg(bytes: &[u8], target: u8, opcode: u8) -> bool {
    let operands = 0xc0 | ((target & 7) << 3) | (target & 7);
    let prefix = if target < 8 { 0x40 } else { 0x45 };
    bytes == [prefix, 0x0f, opcode, operands]
        || (target < 8 && (opcode != 0xb6 || target < 4) && bytes == [0x0f, opcode, operands])
}

/// Parsed x86-64 non-RIP-relative memory operand (`ModRM` + optional `SIB` + optional `disp`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct MemAddr {
    rex_x: u8,       // 0 or 1
    rex_b: u8,       // 0 or 1
    mod_bits: u8,    // 0, 1, or 2 (never 3)
    rm_low: u8,      // 0..=7 (never mod==0 && rm_low==5)
    sib: Option<u8>, // Some(sib) iff rm_low == 4
    disp_len: u8,    // 0, 1, or 4
    disp: [u8; 4],   // little-endian displacement bytes
}

impl MemAddr {
    /// Parse a non-RIP-relative memory operand starting at `bytes[modrm_idx]`.
    /// Returns `(reg_low, addr, end_idx)`.
    fn parse(bytes: &[u8], modrm_idx: usize, rex_x: u8, rex_b: u8) -> Option<(u8, Self, usize)> {
        let modrm = *bytes.get(modrm_idx)?;
        let mod_bits = modrm >> 6;
        if mod_bits == 3 {
            return None;
        }
        let reg_low = (modrm >> 3) & 7;
        let rm_low = modrm & 7;
        // Reject RIP-relative (`mod == 0 && rm == 5`).
        if mod_bits == 0 && rm_low == 5 {
            return None;
        }
        let mut idx = modrm_idx + 1;
        let (sib, disp_len) = if rm_low == 4 {
            let sib_byte = *bytes.get(idx)?;
            idx += 1;
            let base_low = sib_byte & 7;
            let dl = match mod_bits {
                0 if base_low == 5 => 4,
                0 => 0,
                1 => 1,
                2 => 4,
                _ => return None,
            };
            (Some(sib_byte), dl)
        } else {
            let dl = match mod_bits {
                0 => 0,
                1 => 1,
                2 => 4,
                _ => return None,
            };
            (None, dl)
        };
        let mut disp = [0u8; 4];
        if disp_len > 0 {
            let slice = bytes.get(idx..idx + usize::from(disp_len))?;
            disp[..usize::from(disp_len)].copy_from_slice(slice);
            idx += usize::from(disp_len);
        }
        Some((
            reg_low,
            Self {
                rex_x: rex_x & 1,
                rex_b: rex_b & 1,
                mod_bits,
                rm_low,
                sib,
                disp_len,
                disp,
            },
            idx,
        ))
    }

    /// Returns `Some(base_reg)` iff this addressing mode is an exact zero-displacement,
    /// index-free `(%base_reg)` access.
    fn zero_disp_base_only(&self) -> Option<u8> {
        match (self.mod_bits, self.rm_low, self.sib) {
            // Direct `(%base)` where base_low != 4, 5.
            (0, rm, None) if rm != 4 && rm != 5 && self.rex_x == 0 && self.disp_len == 0 => {
                Some(rm | (self.rex_b << 3))
            }
            // `(%rsp)` or `(%r12)` via SIB `0x24` (scale=0, index=4=none, base=4).
            (0, 4, Some(0x24)) if self.rex_x == 0 && self.disp_len == 0 => {
                Some(4 | (self.rex_b << 3))
            }
            // `0(%rbp)` or `0(%r13)` via mod=1, disp8=0.
            (1, 5, None) if self.rex_x == 0 && self.disp_len == 1 && self.disp[0] == 0 => {
                Some(5 | (self.rex_b << 3))
            }
            _ => None,
        }
    }

    /// Bitmask of GPRs (`0..15`) read by this memory operand.
    fn gpr_reads(&self) -> u16 {
        if let Some(sib) = self.sib {
            let base_low = sib & 7;
            let index_low = (sib >> 3) & 7;
            let mut mask = 0u16;
            if !(self.mod_bits == 0 && base_low == 5) {
                let base = base_low | (self.rex_b << 3);
                mask |= 1u16 << base;
            }
            let index = index_low | (self.rex_x << 3);
            if index != 4 {
                mask |= 1u16 << index;
            }
            mask
        } else {
            let base = self.rm_low | (self.rex_b << 3);
            1u16 << base
        }
    }

    /// Replace every occurrence of GPR `from` (`0..15`) in this addressing mode's
    /// base and/or index register with `to`. Returns `None` if `from` does not appear
    /// or if substituting `to` into a SIB index would require `%rsp` (`to == 4`).
    fn replace_gpr(&self, from: u8, to: u8) -> Option<Self> {
        if let Some(sib) = self.sib {
            let scale = sib & 0xc0;
            let base_low = sib & 7;
            let index_low = (sib >> 3) & 7;
            let has_base = !(self.mod_bits == 0 && base_low == 5);
            let old_base = base_low | (self.rex_b << 3);
            let old_index = index_low | (self.rex_x << 3);
            let has_index = old_index != 4;

            let replace_base = has_base && old_base == from;
            let replace_index = has_index && old_index == from;
            if !replace_base && !replace_index {
                return None;
            }
            if replace_index && to == 4 {
                return None;
            }
            let new_base = if replace_base { to } else { old_base };
            let new_index = if replace_index { to } else { old_index };
            let new_rex_b = if has_base {
                (new_base >> 3) & 1
            } else {
                self.rex_b
            };
            let new_rex_x = if has_index { (new_index >> 3) & 1 } else { 0 };
            let new_base_low = if has_base { new_base & 7 } else { 5 };
            let new_index_low = if has_index { new_index & 7 } else { 4 };
            let new_sib = scale | (new_index_low << 3) | new_base_low;
            let (mod_bits, disp_len, disp) = if has_base && new_base_low == 5 && self.mod_bits == 0
            {
                (1u8, 1u8, [0u8; 4])
            } else {
                (self.mod_bits, self.disp_len, self.disp)
            };
            Some(Self {
                rex_x: new_rex_x,
                rex_b: new_rex_b,
                mod_bits,
                rm_low: 4,
                sib: Some(new_sib),
                disp_len,
                disp,
            })
        } else {
            let old_base = self.rm_low | (self.rex_b << 3);
            if old_base != from {
                return None;
            }
            let new_base_low = to & 7;
            let new_rex_b = (to >> 3) & 1;
            let sib = if new_base_low == 4 { Some(0x24) } else { None };
            let (mod_bits, disp_len, disp) = if new_base_low == 5 && self.mod_bits == 0 {
                (1u8, 1u8, [0u8; 4])
            } else {
                (self.mod_bits, self.disp_len, self.disp)
            };
            Some(Self {
                rex_x: 0,
                rex_b: new_rex_b,
                mod_bits,
                rm_low: new_base_low,
                sib,
                disp_len,
                disp,
            })
        }
    }

    fn emit(&self, reg_low: u8, out: &mut EncodedInsn16) {
        out.push((self.mod_bits << 6) | ((reg_low & 7) << 3) | (self.rm_low & 7));
        if let Some(sib) = self.sib {
            out.push(sib);
        }
        if self.disp_len > 0 {
            out.extend_from_slice(&self.disp[..usize::from(self.disp_len)]);
        }
    }
}

/// Canonical VEX or unmasked, full-tuple EVEX prefix.
#[derive(Debug, Clone, Copy)]
struct VexPrefix {
    evex: bool,
    /// Logical register extension R + 2*R' (EVEX bits 7 and 4).
    r: u8,
    /// Logical REX.X bit (`0` or `1`, non-inverted).
    x: u8,
    /// Logical REX.B bit (`0` or `1`, non-inverted).
    b: u8,
    /// Opcode map (`1` = `0F`, `2` = `0F38`, `3` = `0F3A`).
    map: u8,
    /// VEX.W bit (`0` or `1`).
    w: u8,
    /// Logical source register encoded in `vvvv` (`0..=31`, non-inverted).
    vvvv: u8,
    /// Vector length (`0` = 128-bit, `1` = 256-bit, `2` = 512-bit).
    l: u8,
    /// Implied legacy prefix (`0` = none, `1` = `66`, `2` = `F3`, `3` = `F2`).
    pp: u8,
    /// Opcode byte immediately following the VEX prefix.
    opcode: u8,
    /// Index of the `ModRM` byte in the instruction slice.
    modrm_idx: usize,
}

impl VexPrefix {
    fn rm_register(self, modrm: u8) -> u8 {
        debug_assert_eq!(modrm >> 6, 3);
        (modrm & 7) | (self.b << 3) | if self.evex { self.x << 4 } else { 0 }
    }

    fn vector_bytes(self) -> u8 {
        16 << self.l
    }

    // Keep the EVEX whitelist separate: identical VEX opcode bytes can
    // designate mask destinations, scalar tuples or GPR operands in EVEX.
    fn supported_evex(self) -> bool {
        match (self.map, self.opcode, self.pp) {
            (1, 0x10 | 0x11 | 0x28 | 0x29, 0 | 1) => self.w == self.pp && self.vvvv == 0,
            (1, 0x6f | 0x7f, 1..=3) => self.vvvv == 0,
            (1, 0x58 | 0x59 | 0x5c..=0x5f, 0 | 1) => self.w == self.pp,
            (1, opcode, 1) if memory_folds::evex_packed_integer(opcode) => true,
            (1, 0xfe | 0xfa, 1) => self.w == 0,
            (1, 0xd4 | 0xfb, 1) => self.w == 1,
            _ => self.packed_fma(),
        }
    }

    fn packed_fma(self) -> bool {
        self.map == 2
            && self.pp == 1
            // 132, 213 and 231 opcodes share the same packed forms.
            && matches!(self.opcode >> 4, 9..=11)
            && matches!(self.opcode & 0xf, 6..=8 | 10 | 12 | 14)
    }

    // Outer None means unknown effects. Inner None means register-only SIMD.
    fn simd_operand(self, bytes: &[u8]) -> Option<Option<MemAddr>> {
        let immediate = usize::from(self.immediate_len()?);
        if bytes[self.modrm_idx] >> 6 == 3 {
            // GPR transfers and memory-only encodings.
            if self.map == 1 && matches!(self.opcode, 0x13 | 0x17 | 0x6e | 0x7e | 0xe7) {
                return None;
            }
            return (self.modrm_idx + 1 + immediate == bytes.len()).then_some(None);
        }
        let (_, address, end) = MemAddr::parse(bytes, self.modrm_idx, self.x, self.b)?;
        (end + immediate == bytes.len()).then_some(Some(address))
    }

    fn immediate_len(self) -> Option<u8> {
        if self.evex || self.packed_fma() {
            Some(0)
        } else {
            vex_simd_mem_op_imm_len(self.map, self.pp, self.opcode)
        }
    }

    fn parse(bytes: &[u8]) -> Option<Self> {
        match *bytes.first()? {
            0x62 => {
                let &[_, p0, p1, p2, opcode, _, ..] = bytes else {
                    return None;
                };
                let mask = p2 & 7;
                let zeroing = p2 & 0x80 != 0;
                let broadcast_or_rounding = p2 & 0x10 != 0;
                let length = (p2 >> 5) & 3;
                if p0 & 0x0c != 0
                    || p1 & 4 == 0
                    || mask != 0
                    || zeroing
                    || broadcast_or_rounding
                    || length == 3
                {
                    return None;
                }
                let prefix = Self {
                    evex: true,
                    r: (!p0 >> 7) | ((!p0 >> 3) & 2),
                    x: (!p0 >> 6) & 1,
                    b: (!p0 >> 5) & 1,
                    map: p0 & 3,
                    w: p1 >> 7,
                    vvvv: ((!p1 >> 3) & 15) | ((!p2 & 8) << 1),
                    l: length,
                    pp: p1 & 3,
                    opcode,
                    modrm_idx: 5,
                };
                prefix.supported_evex().then_some(prefix)
            }
            0xc5 => {
                if bytes.len() < 4 {
                    return None;
                }
                let b1 = bytes[1];
                Some(Self {
                    evex: false,
                    r: ((b1 >> 7) & 1) ^ 1,
                    x: 0,
                    b: 0,
                    map: 1,
                    w: 0,
                    vvvv: ((b1 >> 3) & 0x0f) ^ 0x0f,
                    l: (b1 >> 2) & 1,
                    pp: b1 & 3,
                    opcode: bytes[2],
                    modrm_idx: 3,
                })
            }
            0xc4 => {
                if bytes.len() < 5 {
                    return None;
                }
                let b1 = bytes[1];
                let b2 = bytes[2];
                let map = b1 & 0x1f;
                if !matches!(map, 1..=3) {
                    return None;
                }
                Some(Self {
                    evex: false,
                    r: ((b1 >> 7) & 1) ^ 1,
                    x: ((b1 >> 6) & 1) ^ 1,
                    b: ((b1 >> 5) & 1) ^ 1,
                    map,
                    w: (b2 >> 7) & 1,
                    vvvv: ((b2 >> 3) & 0x0f) ^ 0x0f,
                    l: (b2 >> 2) & 1,
                    pp: b2 & 3,
                    opcode: bytes[3],
                    modrm_idx: 4,
                })
            }
            _ => None,
        }
    }

    /// Preserve EVEX encoding or emit the shortest valid VEX prefix (2-byte `0xC5` when `map == 1 && w == 0 && x == 0 && b == 0`,
    /// otherwise 3-byte `0xC4`) followed by the opcode byte.
    fn emit(&self, out: &mut EncodedInsn16) {
        let inv_r = (self.r & 1) ^ 1;
        let inv_vvvv = (self.vvvv & 0x0f) ^ 0x0f;
        if self.evex {
            out.push(0x62);
            out.push(
                (inv_r << 7)
                    | ((self.x ^ 1) << 6)
                    | ((self.b ^ 1) << 5)
                    | ((!self.r & 2) << 3)
                    | self.map,
            );
            out.push((self.w << 7) | (inv_vvvv << 3) | 4 | self.pp);
            out.push((self.l << 5) | ((!self.vvvv & 16) >> 1));
        } else if self.map == 1 && self.w == 0 && self.x == 0 && self.b == 0 {
            out.push(0xc5);
            out.push((inv_r << 7) | (inv_vvvv << 3) | ((self.l & 1) << 2) | (self.pp & 3));
        } else {
            let inv_x = (self.x & 1) ^ 1;
            let inv_b = (self.b & 1) ^ 1;
            out.push(0xc4);
            out.push((inv_r << 7) | (inv_x << 6) | (inv_b << 5) | (self.map & 0x1f));
            out.push(((self.w & 1) << 7) | (inv_vvvv << 3) | ((self.l & 1) << 2) | (self.pp & 3));
        }
        out.push(self.opcode);
    }
}

/// Match 64-bit `lea addr, r64` (non-RIP-relative).
fn match_lea64(bytes: &[u8]) -> Option<(u8, MemAddr)> {
    if bytes.len() < 3 {
        return None;
    }
    let rex = bytes[0];
    if (rex & 0xf8) != 0x48 || bytes[1] != 0x8d {
        return None;
    }
    let rex_r = (rex >> 2) & 1;
    let rex_x = (rex >> 1) & 1;
    let rex_b = rex & 1;
    let (reg_low, addr, end) = MemAddr::parse(bytes, 2, rex_x, rex_b)?;
    if end != bytes.len() {
        return None;
    }
    Some((reg_low | (rex_r << 3), addr))
}

// Bound work even for a very large straight-line block. The CFG pass runs
// before copy and address folding, when some stack operands are still hidden.
const SCALAR_WINDOW: usize = 32;

fn scalar_operands(bytes: &[u8]) -> (bool, &[u8]) {
    match bytes {
        [prefix @ 0x40..=0x4f, instruction @ ..] => (prefix & 8 != 0, instruction),
        _ => (false, bytes),
    }
}

// TEST and CMP against zero agree on SF/ZF/PF and clear CF/OF.
// CMP additionally defines AF, so require known readers for that case.
fn result_flags_suffice(
    following: &[FunctionFragmentInstructionSpan],
    flags_dead_at_end: bool,
    final_branch: Option<&[u8]>,
    logical: bool,
) -> bool {
    // Only E/NE, S/NS and P/NP are independent of both carry and overflow.
    let accepts = |opcode: u8| logical || matches!(opcode & 15, 4 | 5 | 8..=11);
    for row in following {
        if row.bytes.is_empty() {
            continue;
        }
        let decoded = decode_x86_64(&row.bytes);
        if decoded.is_barrier {
            return false;
        }
        if decoded.reads & REG_FLAGS != 0 {
            let (_, instruction) = scalar_operands(&row.bytes);
            if !matches!(instruction, [0x0f, condition @ (0x40..=0x4f | 0x90..=0x9f), _] if accepts(*condition))
            {
                return false;
            }
        }
        // The decoder excludes zero-count shifts from flag definitions.
        if decoded.writes & REG_FLAGS != 0 {
            return true;
        }
    }
    flags_dead_at_end
        || matches!(final_branch,
        Some([condition @ 0x70..=0x7f, _] | [0x0f, condition @ 0x80..=0x8f, _, _, _, _])
        if accepts(*condition))
}

/// Expose frame operands before forwarding and folding extensions.
fn fold_scalar_operands(
    region: &mut [FunctionFragmentInstructionSpan],
    live_gpr_at_end: u16,
) -> bool {
    let mut changed = false;
    for index in 0..region.len() {
        if region[index].bytes.is_empty() {
            continue;
        }
        if let Some((temporary, address)) = match_lea64(&region[index].bytes)
            && temporary != 4
        {
            if is_gpr_dead_from(region, index + 1, temporary, live_gpr_at_end) {
                region[index].bytes.clear();
                changed = true;
                continue;
            }
            if let Some((consumer, rewritten)) =
                fold_address(region, index, temporary, address, live_gpr_at_end)
            {
                region[index].bytes.clear();
                rewritten.write_into(&mut region[consumer].bytes);
                changed = true;
                continue;
            }
        }
        let load = match_mov_mem_to_gpr(&region[index].bytes);
        if let Some(load) = load
            && memory_folds::fold_stack_update(region, index, load, live_gpr_at_end)
        {
            changed = true;
            continue;
        }
        let (before, current) = region.split_at_mut(index);
        let bytes = &mut current[0].bytes;
        if let Some(load) = load
            && load.dst != 4
            && let Some((4, offset)) = load.addr.base_and_offset()
            && let Some(source) = stack_source(before, offset, load.is_64)
        {
            // Even a self-copy must clear the high half after a dword store.
            if load.is_64 && source == load.dst {
                bytes.clear();
            } else {
                encode_gpr_copy(source, load.dst, load.is_64).write_into(bytes);
            }
            changed = true;
        }
        if fold_self_extension(before, bytes) {
            bytes.clear();
            changed = true;
        }
    }
    changed
}

/// Find an unchanged MOV source for these exact bytes. A wider source
/// also supplies its low dword on x86. Stop at the first possible alias,
/// including stores through a register holding an escaped frame address.
fn stack_source(before: &[FunctionFragmentInstructionSpan], offset: i64, wide: bool) -> Option<u8> {
    let size = if wide { 8 } else { 4 };
    let stack_range = |offset, size| MemLoc::BaseOffset {
        base: 4,
        offset,
        size,
    };
    let slot = stack_range(offset, size);
    let mut clobbered = 1u16 << 4;
    for row in before.iter().rev().take(SCALAR_WINDOW) {
        if row.bytes.is_empty() {
            continue;
        }
        let decoded = decode_liveness(&row.bytes);
        if decoded.writes & (1 << 4) != 0 {
            return None;
        }
        if decoded.is_barrier {
            match classify_vex_simd_mem(&row.bytes) {
                Some(VexMemEffect::NoneOrLoad) => continue,
                Some(VexMemEffect::StoreSp { offset, size }) => {
                    if may_alias_loc(slot, stack_range(offset, size)) {
                        return None;
                    }
                    continue;
                }
                Some(VexMemEffect::StoreOther) | None => return None,
            }
        }
        if let MemAccess::Load(location) | MemAccess::Store(location) = decoded.mem {
            if let MemLoc::BaseOffset {
                base: 4,
                offset: start,
                size: width,
            } = location
                && start == offset
                && width >= size
            {
                let (rex, body) = match row.bytes.as_slice() {
                    [prefix @ 0x40..=0x4f, rest @ ..] => (*prefix, rest),
                    bytes => (0, bytes),
                };
                if let [0x89 | 0x8b, operands, ..] = body {
                    let source = ((operands >> 3) & 7) | ((rex & 4) << 1);
                    if clobbered & (1 << source) == 0 {
                        return Some(source);
                    }
                }
            }
            if matches!(decoded.mem, MemAccess::Store(_)) && may_alias_loc(slot, location) {
                return None;
            }
        }
        clobbered |= decoded.writes as u16;
    }
    None
}

/// Keep the memory access at its original position. A dword MOV followed
/// by self-MOVSXD needs a signed load, even if the MOV cleared bits 63:32.
/// LEA can truncate its result without changing the address size or flags.
fn fold_self_extension(before: &mut [FunctionFragmentInstructionSpan], bytes: &[u8]) -> bool {
    // A self MOVZX is an identity only if the entire register already fits
    // in the source width. Match the actual low byte (never AH..BH).
    let narrow = match bytes {
        [0x0f, 0xb6 | 0xb7, operands] => Some(operands & 7),
        [prefix @ 0x40..=0x47, 0x0f, 0xb6 | 0xb7, operands] => {
            Some((operands & 7) | ((prefix & 1) << 3))
        }
        _ => None,
    };
    let (register, signed, limit) = match bytes {
        _ if let Some(register) = narrow => {
            let limit = if match_movzbl_same_reg(bytes, register) {
                0xff
            } else if match_movzwl_same_reg(bytes, register) {
                0xffff
            } else {
                return false;
            };
            (register, false, Some(limit))
        }
        [rex @ (0x48 | 0x4d), 0x63, operands]
            if operands >> 6 == 3 && (operands >> 3) & 7 == operands & 7 =>
        {
            ((operands & 7) | ((rex & 1) << 3), true, None)
        }
        _ => {
            let Some((source, destination)) = dword_copy(bytes) else {
                return false;
            };
            // A reverse copy restores the same low bits, but still clears
            // the high half. Apply the same producer proof as a self-copy.
            if source != destination
                && before.last().and_then(|row| dword_copy(&row.bytes))
                    != Some((destination, source))
            {
                return false;
            }
            (destination, false, None)
        }
    };
    if register == 4 {
        return false;
    }
    let mask = 1 << register;
    let mut observed = false;
    for row in before.iter_mut().rev().take(SCALAR_WINDOW) {
        if row.bytes.is_empty() {
            continue;
        }
        let decoded = decode_liveness(&row.bytes);
        if decoded.is_barrier || decoded.writes & (1 << 4) != 0 {
            return false;
        }
        if decoded.writes & mask == 0 {
            observed |= decoded.reads & mask != 0;
            continue;
        }
        if let Some(limit) = limit {
            if let Some((destination, mask)) = immediate_mask(&row.bytes) {
                return destination == register && mask <= limit;
            }
            // Require one exact instruction. A compound span may have
            // another writer, even if its combined footprint looks right.
            let producer = row.bytes.as_slice();
            let prefix = usize::from(matches!(producer.first(), Some(0x40..=0x4f)));
            return !decode_x86_64(producer).is_barrier
                && match &producer[prefix..] {
                    [0x0f, 0xb6, ..] => true,
                    [0x0f, 0xb7, ..] => limit == 0xffff,
                    _ => false,
                };
        }
        if !signed && writes_zero_extended_u32_to(&row.bytes, register) {
            return true;
        }
        if observed {
            return false;
        }
        if signed {
            let Some(load) = match_mov_mem_to_gpr(&row.bytes) else {
                return false;
            };
            if load.dst != register
                || load.is_64
                || !matches!(load.addr.base_and_offset(), Some((4, _)))
            {
                return false;
            }
            let mut result = EncodedInsn16::from_slice(&[0x48 | ((register >> 3) << 2), 0x63]);
            load.addr.emit(register & 7, &mut result);
            result.write_into(&mut row.bytes);
            return true;
        }
        if matches!(match_lea64(&row.bytes), Some((destination, _)) if destination == register) {
            row.bytes[0] &= !8;
            if row.bytes[0] == 0x40 {
                row.bytes.remove(0);
            }
            return true;
        }
        return false;
    }
    false
}

/// Fold a `lea` address into a later memory operand within `SCALAR_WINDOW` as
/// long as no intervening instruction is a barrier, clobbers any base/index
/// register read by `address`, or reads/writes `temporary`.
fn fold_address(
    region: &[FunctionFragmentInstructionSpan],
    index: usize,
    temporary: u8,
    address: MemAddr,
    live_gpr_at_end: u16,
) -> Option<(usize, EncodedInsn16)> {
    let first = next_non_empty(region, index + 1)?;
    let address_reads = u128::from(address.gpr_reads());
    let temporary_mask = 1u128 << temporary;
    for (consumer, row) in region.iter().enumerate().skip(first).take(SCALAR_WINDOW) {
        if row.bytes.is_empty() {
            continue;
        }
        if let Some(rewritten) =
            try_fold_lea_into_mem_op(region, consumer, temporary, address, live_gpr_at_end)
        {
            return Some((consumer, rewritten));
        }
        let decoded = decode_liveness(&row.bytes);
        if decoded.is_barrier
            || decoded.writes & address_reads != 0
            || (decoded.reads | decoded.writes) & temporary_mask != 0
        {
            return None;
        }
    }
    None
}

/// Rule A: Rewrite `mem_op (%tmp)` at `region[j]` to `mem_op addr` when `%tmp` is dead
/// after `region[j]` (or overwritten by a scalar load into `%tmp` itself).
fn try_fold_lea_into_mem_op(
    region: &[FunctionFragmentInstructionSpan],
    j: usize,
    tmp: u8,
    addr: MemAddr,
    live_gpr_at_end: u16,
) -> Option<EncodedInsn16> {
    let bytes = &region[j].bytes;
    if bytes.is_empty() {
        return None;
    }
    if matches!(bytes[0], 0xc4 | 0xc5 | 0x62) {
        return try_fold_lea_into_vex_mem_op(region, j, tmp, addr, live_gpr_at_end);
    }
    try_fold_lea_into_scalar_mem_op(region, j, tmp, addr, live_gpr_at_end)
}

fn try_fold_lea_into_vex_mem_op(
    region: &[FunctionFragmentInstructionSpan],
    j: usize,
    tmp: u8,
    addr: MemAddr,
    live_gpr_at_end: u16,
) -> Option<EncodedInsn16> {
    let bytes = &region[j].bytes;
    let mut vex = VexPrefix::parse(bytes)?;
    let expected_imm = vex.immediate_len()?;
    let (reg_low, cur_addr, end) = MemAddr::parse(bytes, vex.modrm_idx, vex.x, vex.b)?;
    if end + usize::from(expected_imm) != bytes.len() {
        return None;
    }
    if cur_addr.zero_disp_base_only() != Some(tmp) {
        return None;
    }
    // VEX/EVEX SIMD memory ops never overwrite GPR `tmp`; require `tmp` dead afterward.
    if !is_gpr_dead_from(region, j + 1, tmp, live_gpr_at_end) {
        return None;
    }
    // LEA disp8 is in bytes. EVEX disp8 counts full vectors. Leave
    // non-multiples alone and never reinterpret an existing consumer offset.
    let mut addr = addr;
    if vex.evex && addr.disp_len == 1 {
        let displacement = addr.disp[0] as i8;
        let scale = vex.vector_bytes() as i8;
        if displacement % scale != 0 {
            return None;
        }
        addr.disp[0] = (displacement / scale) as u8;
    }
    vex.x = addr.rex_x;
    vex.b = addr.rex_b;
    let mut out = EncodedInsn16::empty();
    vex.emit(&mut out);
    addr.emit(reg_low, &mut out);
    if expected_imm > 0 {
        out.extend_from_slice(&bytes[end..]);
    }
    Some(out)
}

/// Whitelist of VEX SIMD memory-operand opcodes whose `reg` and `vvvv` fields are
/// XMM/YMM registers (never GPRs). Returns the required trailing immediate length.
fn vex_simd_mem_op_imm_len(map: u8, pp: u8, opcode: u8) -> Option<u8> {
    match map {
        1 => match opcode {
            // Moves: vmovups/upd/ss/sd, vmovaps/apd, vmovlps/lpd/hps/hpd, vmovd/q, vmovdqa/dqu
            0x10 | 0x11 | 0x12 | 0x13 | 0x16 | 0x17 | 0x28 | 0x29 | 0x6e | 0x6f | 0x7e | 0x7f
            | 0xd6 => Some(0),
            // FP arithmetic: vadd/vmul/vsub/vmin/vdiv/vmax ps/pd/ss/sd
            0x58..=0x5f => Some(0),
            // Packed integer unpack/pack/compare/arithmetic/bitwise
            0x60..=0x6d
            | 0x74..=0x76
            | 0xd4
            | 0xd5
            | 0xd8..=0xe0
            | 0xe3..=0xeb
            | 0xec..=0xef
            | 0xf4..=0xf6
            | 0xf8..=0xfe
                if pp == 1 =>
            {
                Some(0)
            }
            0xc6 => Some(1),
            _ => None,
        },
        2 if pp == 1 => match opcode {
            // vpshufb, vpmaddubsw, vpmulhrsw, vpermps, vbroadcast*, vpabs*, vpmovzx*, vpmovsx*, vpackusdw, vpermd, vpmin*, vpmax*, vpmulld, vpbroadcast*
            0x00
            | 0x04
            | 0x0b
            | 0x16
            | 0x18..=0x1a
            | 0x1c..=0x1e
            | 0x20..=0x25
            | 0x29
            | 0x2b
            | 0x30..=0x35
            | 0x36
            | 0x37..=0x40
            | 0x58..=0x5a
            | 0x78
            | 0x79 => Some(0),
            _ => None,
        },
        3 if pp == 1 => match opcode {
            // vpermq, vpermpd, vpblendd, vpblendw, vpalignr, vinsert/extract f128/i128, vperm2i128
            0x00 | 0x01 | 0x02 | 0x0e | 0x0f | 0x18 | 0x19 | 0x38 | 0x39 | 0x46 => Some(1),
            _ => None,
        },
        _ => None,
    }
}

fn try_fold_lea_into_scalar_mem_op(
    region: &[FunctionFragmentInstructionSpan],
    j: usize,
    tmp: u8,
    addr: MemAddr,
    live_gpr_at_end: u16,
) -> Option<EncodedInsn16> {
    let bytes = &region[j].bytes;
    let mut idx = 0;
    let mut has_66 = false;
    if *bytes.get(idx)? == 0x66 {
        has_66 = true;
        idx += 1;
    }
    let mut rex = 0u8;
    if idx < bytes.len() && (bytes[idx] & 0xf0) == 0x40 {
        rex = bytes[idx];
        idx += 1;
    }
    let rex_w = (rex >> 3) & 1;
    let rex_r = (rex >> 2) & 1;
    let rex_x = (rex >> 1) & 1;
    let rex_b = rex & 1;

    let op1 = *bytes.get(idx)?;
    idx += 1;

    // Classify opcode: (is_two_byte_0f, op2_or_0, overwrites_reg_full_64, reads_reg_gpr, is_byte_reg_op, expected_imm_len)
    let (op2, overwrites_full_reg, reads_reg, is_byte_reg, expected_imm) = if op1 == 0x0f {
        let op2 = *bytes.get(idx)?;
        idx += 1;
        match op2 {
            // movzx / movsx (always zero/sign-extends full 32->64 or 64-bit register when !has_66)
            0xb6 | 0xb7 | 0xbe | 0xbf => (Some(op2), !has_66, false, false, 0u8),
            // imul r, r/m (reads & writes reg)
            0xaf => (Some(op2), false, true, false, 0u8),
            _ => return None,
        }
    } else {
        match op1 {
            // mov r, r/m
            0x8b => (None, !has_66, false, false, 0u8),
            // mov r8, r/m8 (partial 8-bit write; never kills full 64-bit reg)
            0x8a if !has_66 => (None, false, false, true, 0u8),
            // movslq r64, r/m32
            0x63 if !has_66 && rex_w == 1 => (None, true, false, false, 0u8),
            // mov r/m, r
            0x89 => (None, false, true, false, 0u8),
            // mov r/m8, r8
            0x88 if !has_66 => (None, false, true, true, 0u8),
            // ALU r, r/m (reads & writes reg; cmp reads reg)
            0x03 | 0x0b | 0x23 | 0x2b | 0x33 | 0x3b if !has_66 => (None, false, true, false, 0u8),
            // movb imm8, r/m8 (`0xc6 /0`)
            0xc6 if !has_66 => (None, false, false, false, 1u8),
            // movl/movq imm32, r/m (`0xc7 /0`)
            0xc7 if !has_66 => (None, false, false, false, 4u8),
            _ => return None,
        }
    };

    let (reg_low, cur_addr, end) = MemAddr::parse(bytes, idx, rex_x, rex_b)?;
    if end + usize::from(expected_imm) != bytes.len() {
        return None;
    }
    // For `0xc6`/`0xc7`, only `/0` (MOV) is valid.
    if matches!(op1, 0xc6 | 0xc7) && (reg_low != 0 || rex_r != 0) {
        return None;
    }
    let mut addr = addr;
    if cur_addr.zero_disp_base_only() != Some(tmp) {
        let (4, start) = addr.base_and_offset()? else {
            return None;
        };
        let (base, displacement) = cur_addr.base_and_offset()?;
        if base != tmp {
            return None;
        }
        let offset = i32::try_from(start + displacement).ok()?;
        (addr.mod_bits, addr.disp_len) = if offset == 0 {
            (0, 0)
        } else if i8::try_from(offset).is_ok() {
            (1, 1)
        } else {
            (2, 4)
        };
        addr.disp = offset.to_le_bytes();
    }
    let reg = reg_low | (rex_r << 3);
    // Avoid changing high-byte AH/CH/DH/BH semantics if a REX prefix is newly added.
    if is_byte_reg && rex == 0 && reg >= 4 {
        return None;
    }
    // If `mem_op` also reads `reg` (e.g. store `mov %tmp, (%tmp)` or `add (%tmp), %tmp`),
    // `lea` was needed for `reg` as well and cannot be folded away.
    if reads_reg && reg == tmp {
        return None;
    }
    let tmp_killed_by_self = overwrites_full_reg && reg == tmp;
    if !tmp_killed_by_self && !is_gpr_dead_from(region, j + 1, tmp, live_gpr_at_end) {
        return None;
    }

    let new_rex = 0x40 | (rex_w << 3) | (rex_r << 2) | (addr.rex_x << 1) | addr.rex_b;
    let need_rex = new_rex != 0x40 || (is_byte_reg && rex != 0);
    let mut out = EncodedInsn16::empty();
    if has_66 {
        out.push(0x66);
    }
    if need_rex {
        out.push(new_rex);
    }
    out.push(op1);
    if let Some(op2) = op2 {
        out.push(op2);
    }
    addr.emit(reg_low, &mut out);
    if expected_imm > 0 {
        out.extend_from_slice(&bytes[end..]);
    }
    Some(out)
}

#[derive(Debug, Clone, Copy)]
struct VexVecLoad {
    evex: bool,
    dst: u8,
    l: u8,
    addr: MemAddr,
}

/// Match VEX/EVEX full-width vector load from non-RIP-relative memory into `xmm`/`ymm`/`zmm`:
/// `vmovups`/`vmovupd`/`vmovdqu`/`vmovaps`/`vmovapd`/`vmovdqa`.
fn match_vex_vec_load(bytes: &[u8]) -> Option<VexVecLoad> {
    let vex = VexPrefix::parse(bytes)?;
    if vex.map != 1 || vex.vvvv != 0 {
        return None;
    }
    let is_load = (vex.evex && vex.pp == 3 && vex.opcode == 0x6f)
        || matches!(
            (vex.pp, vex.opcode),
            (0 | 1, 0x10) | (0 | 1, 0x28) | (1 | 2, 0x6f)
        );
    if !is_load {
        return None;
    }
    let (reg_low, addr, end) = MemAddr::parse(bytes, vex.modrm_idx, vex.x, vex.b)?;
    if end != bytes.len() {
        return None;
    }
    Some(VexVecLoad {
        evex: vex.evex,
        dst: reg_low | (vex.r << 3),
        l: vex.l,
        addr,
    })
}

/// Rule B: Fold `vmovups/vmovdqu mem, %tmp; VEX_ALU %tmp, %src, %dst` into
/// `VEX_ALU mem, %src, %dst` when widths match and `%tmp` is dead after `VEX_ALU`.
fn try_fold_vex_load_into_alu(
    region: &[FunctionFragmentInstructionSpan],
    j: usize,
    load: VexVecLoad,
) -> Option<EncodedInsn16> {
    let bytes = &region[j].bytes;
    let mut vex = VexPrefix::parse(bytes)?;
    // Same encoding and full tuple width preserve compressed displacements.
    if vex.l != load.l
        || vex.evex != load.evex
        || (vex.pp != 1 && !matches!((vex.map, vex.pp, vex.opcode), (1, 0, 0x58 | 0x59)))
    {
        return None;
    }
    let is_commutative = match (vex.map, vex.opcode) {
        // Preserve FP operand order (including NaN payload selection).
        (1, 0x58 | 0x59) => false,
        _ if vex.packed_fma() => false,
        (
            1,
            0x74..=0x76
            | 0xd4
            | 0xd5
            | 0xda..=0xde
            | 0xe0
            | 0xe3..=0xe5
            | 0xea..=0xed
            | 0xee
            | 0xef
            | 0xf5
            | 0xfc..=0xfe,
        ) => true,
        (2, 0x0b | 0x29 | 0x38..=0x40) => true,
        (1, 0x60..=0x6d | 0xd8 | 0xd9 | 0xdf | 0xe8 | 0xe9 | 0xf8..=0xfb) => false,
        (2, 0x04 | 0x2b | 0x37) => false,
        _ => return None,
    };
    if bytes.len() != vex.modrm_idx + 1 {
        return None;
    }
    let modrm = bytes[vex.modrm_idx];
    if (modrm >> 6) != 3 {
        return None;
    }
    let reg_low = (modrm >> 3) & 7;
    let dst = reg_low | (vex.r << 3);
    // FMA reads the old destination in addition to both explicit sources.
    if vex.packed_fma() && dst == load.dst {
        return None;
    }
    let rm_reg = vex.rm_register(modrm);
    let vvvv_reg = vex.vvvv;

    // Cannot fold if both source operands are `load.dst`.
    if rm_reg == load.dst && vvvv_reg == load.dst {
        return None;
    }
    let new_vvvv = if rm_reg == load.dst {
        vvvv_reg
    } else if is_commutative && vvvv_reg == load.dst {
        rm_reg
    } else {
        return None;
    };

    if dst != load.dst && !is_vec_dead_from(region, j + 1, load.dst) {
        return None;
    }

    vex.vvvv = new_vvvv;
    vex.x = load.addr.rex_x;
    vex.b = load.addr.rex_b;
    let mut out = EncodedInsn16::empty();
    vex.emit(&mut out);
    load.addr.emit(reg_low, &mut out);
    Some(out)
}

#[derive(Debug, Clone, Copy)]
struct GprMemLoad {
    dst: u8,
    is_64: bool,
    addr: MemAddr,
}

/// Match 64-bit or 32-bit `mov mem, r64/r32` (`[REX] 0x8b ModRM ...`).
fn match_mov_mem_to_gpr(bytes: &[u8]) -> Option<GprMemLoad> {
    if bytes.len() < 2 {
        return None;
    }
    let mut idx = 0;
    let mut rex = 0u8;
    if (bytes[idx] & 0xf0) == 0x40 {
        rex = bytes[idx];
        idx += 1;
    }
    if *bytes.get(idx)? != 0x8b {
        return None;
    }
    idx += 1;
    let is_64 = (rex & 0x08) != 0;
    let rex_r = (rex >> 2) & 1;
    let rex_x = (rex >> 1) & 1;
    let rex_b = rex & 1;
    let (reg_low, addr, end) = MemAddr::parse(bytes, idx, rex_x, rex_b)?;
    if end != bytes.len() {
        return None;
    }
    Some(GprMemLoad {
        dst: reg_low | (rex_r << 3),
        is_64,
        addr,
    })
}

/// Fold an adjacent reload at the same width. MemAddr rejects RIP-relative
/// operands because the folded instruction can end at a different address.
fn try_fold_mov_into_alu_or_cmp(
    region: &[FunctionFragmentInstructionSpan],
    j: usize,
    load: GprMemLoad,
    live_gpr_at_end: u16,
) -> Option<EncodedInsn16> {
    // A selected two-address operation can include its input copy in
    // the same span. Only consume an exact copy + register ALU pair.
    let mut bytes = region[j].bytes.as_slice();
    let copy = if load.is_64
        && bytes.len() >= 6
        && let Some((source, destination)) = match_mov_r64_r64(&bytes[..3])
    {
        if destination == 4
            || destination == load.dst
            || load.addr.gpr_reads() & (1 << destination) != 0
        {
            return None;
        }
        bytes = &bytes[3..];
        Some((source, destination))
    } else {
        None
    };
    let mut idx = 0;
    let mut rex = 0u8;
    if idx < bytes.len() && (bytes[idx] & 0xf0) == 0x40 {
        rex = bytes[idx];
        idx += 1;
    }
    let is_64 = (rex & 0x08) != 0;
    if is_64 != load.is_64 {
        return None;
    }
    let op = *bytes.get(idx)?;
    idx += 1;
    // Accumulator CMP/TEST omit ModRM. Convert them to the corresponding
    // group opcode and supply the implicit register for the same checks.
    let (op, accumulator) = match op {
        0x3d => (0x81, Some(0xf8)),
        0xa9 => (0xf7, Some(0xc0)),
        _ => (op, None),
    };
    // Keep the original immediate bytes, including sign-extended imm8 forms.
    let immediate_len = match op {
        0x0f if *bytes.get(idx)? == 0xaf => {
            idx += 1;
            0
        }
        0x0f => return None,
        0x6b | 0x83 => 1,
        0x69 | 0x81 | 0xf7 => 4,
        _ => 0,
    };
    let immediate_start = idx + usize::from(accumulator.is_none());
    if immediate_start + immediate_len != bytes.len() {
        return None;
    }
    let modrm = accumulator.unwrap_or(bytes[idx]);
    if (modrm >> 6) != 3 {
        return None;
    }
    let rex_r = (rex >> 2) & 1;
    let rex_b = rex & 1;
    let reg = ((modrm >> 3) & 7) | (rex_r << 3);
    let rm = if accumulator.is_some() {
        0
    } else {
        (modrm & 7) | (rex_b << 3)
    };

    if copy.is_some()
        && !matches!(
            op,
            0x01 | 0x03 | 0x09 | 0x0b | 0x21 | 0x23 | 0x29 | 0x2b | 0x31 | 0x33 | 0x0f
        )
    {
        return None;
    }

    // CMP /7 and TEST /0 read the loaded value and write only flags. Their
    // ModRM.reg is an opcode extension, never a destination register.
    let comparison = match op {
        0x81 | 0x83 if (reg & 7) == 7 => Some((op, 7, &bytes[immediate_start..])),
        0xf7 if (reg & 7) == 0 => Some((op, 0, &bytes[immediate_start..])),
        _ => None,
    };
    if let Some((opcode, extension, immediate)) = comparison {
        if rm != load.dst || !is_gpr_dead_from(region, j + 1, load.dst, live_gpr_at_end) {
            return None;
        }
        let new_rex_w = u8::from(load.is_64);
        let new_rex = 0x40 | (new_rex_w << 3) | (load.addr.rex_x << 1) | load.addr.rex_b;
        let mut out = EncodedInsn16::empty();
        if new_rex != 0x40 {
            out.push(new_rex);
        }
        out.push(opcode);
        load.addr.emit(extension, &mut out);
        out.extend_from_slice(immediate);
        return Some(out);
    }

    // Determine (lhs/dst, rhs/src) in `lhs OP rhs`.
    let (lhs, mut rhs) = match op {
        0x01 | 0x09 | 0x21 | 0x29 | 0x31 | 0x39 | 0x85 | 0x89 => (rm, reg),
        0x03 | 0x0b | 0x23 | 0x2b | 0x33 | 0x3b | 0x0f | 0x69 | 0x6b | 0x8b => (reg, rm),
        _ => return None,
    };

    let mut out = EncodedInsn16::empty();
    if let Some((source, destination)) = copy {
        if destination != lhs || rhs == destination {
            return None;
        }
        // mov dst, tmp; op dst, other -> mov dst, other; op dst, [mem].
        // The destination and all flags stay the same. SUB cannot commute.
        let mut input = source;
        if input == load.dst && !matches!(op, 0x29 | 0x2b) {
            std::mem::swap(&mut input, &mut rhs);
        }
        if input == load.dst {
            return None;
        }
        if input != destination {
            out = encode_mov_r64_r64(input, destination);
        }
    }

    let (new_op, new_reg) = match op {
        0x89 | 0x8b if rhs == load.dst && lhs != 4 => (0x8b, lhs),
        // TEST has only r/m, reg. Either order computes the same flags.
        0x85 if rhs == load.dst && lhs != rhs => (op, lhs),
        0x85 if lhs == load.dst && lhs != rhs => (op, rhs),
        // CMP computes lhs - rhs and writes only RFLAGS.
        0x39 | 0x3b => {
            if lhs == rhs {
                return None;
            }
            if rhs == load.dst {
                // `lhs - mem` -> `CMP r, r/m` (`0x3b`)
                (0x3b, lhs)
            } else if lhs == load.dst {
                // `mem - rhs` -> `CMP r/m, r` (`0x39`)
                (0x39, rhs)
            } else {
                return None;
            }
        }
        // Two-operand IMUL reads its destination. Immediate IMUL overwrites it,
        // so the load can also feed its own register in that case.
        0x0f if rhs == load.dst && lhs != load.dst => (op, lhs),
        0x69 | 0x6b if rhs == load.dst => (op, lhs),
        // `add`/`or`/`and`/`sub`/`xor`: writes `lhs = lhs OP rhs`.
        // Only fold when `rhs == load.dst && lhs != load.dst` so `lhs` remains the destination.
        0x01 | 0x03 if rhs == load.dst && lhs != load.dst => (0x03, lhs),
        0x09 | 0x0b if rhs == load.dst && lhs != load.dst => (0x0b, lhs),
        0x21 | 0x23 if rhs == load.dst && lhs != load.dst => (0x23, lhs),
        0x29 | 0x2b if rhs == load.dst && lhs != load.dst => (0x2b, lhs),
        0x31 | 0x33 if rhs == load.dst && lhs != load.dst => (0x33, lhs),
        _ => return None,
    };

    let replaces_load = (immediate_len != 0 || new_op == 0x8b) && new_reg == load.dst;
    if !replaces_load && !is_gpr_dead_from(region, j + 1, load.dst, live_gpr_at_end) {
        return None;
    }

    let new_rex_w = u8::from(load.is_64);
    let new_rex_r = (new_reg >> 3) & 1;
    let new_rex =
        0x40 | (new_rex_w << 3) | (new_rex_r << 2) | (load.addr.rex_x << 1) | load.addr.rex_b;
    if new_rex != 0x40 {
        out.push(new_rex);
    }
    out.push(new_op);
    if new_op == 0x0f {
        out.push(0xaf);
    }
    load.addr.emit(new_reg & 7, &mut out);
    out.extend_from_slice(&bytes[idx + 1..]);
    Some(out)
}

/// Returns `true` if `bytes` performs a partial (8-bit or 16-bit) GPR write that does
/// not overwrite all 64 bits of the destination register.
pub(in crate::post_alloc_opt) fn is_partial_gpr_write(bytes: &[u8]) -> bool {
    if bytes.is_empty() {
        return false;
    }
    if bytes[0] == 0x66 {
        return true;
    }
    let op_idx = usize::from((bytes[0] & 0xf0) == 0x40);
    match bytes.get(op_idx) {
        Some(0x88 | 0x8a) => true,
        Some(0x0f) => matches!(bytes.get(op_idx + 1), Some(0x90..=0x9f)),
        _ => false,
    }
}

/// Returns `true` if GPR `reg` (`0..15`, excluding `%rsp`) is provably dead from
/// `region[start..]` onward, taking `live_gpr_at_end` into account at region exit.
fn is_gpr_dead_from(
    region: &[FunctionFragmentInstructionSpan],
    start: usize,
    reg: u8,
    live_gpr_at_end: u16,
) -> bool {
    if reg == 4 {
        return false;
    }
    let reg_bit = 1u128 << (reg & 15);
    let reg_bit16 = 1u16 << (reg & 15);
    for row in &region[start..] {
        if row.bytes.is_empty() {
            continue;
        }
        let d = crate::post_alloc_opt::x86::decode::decode_liveness(&row.bytes);
        if !d.is_barrier {
            if (d.reads & reg_bit) != 0 {
                return false;
            }
            if (d.writes & reg_bit) != 0 && !is_partial_gpr_write(&row.bytes) {
                return true;
            }
            continue;
        }
        // See through recognized VEX/EVEX SIMD instructions (which never write GPRs and
        // only read GPRs through their ModRM/SIB memory operands).
        if let Some(gpr_reads) = decode_vex_simd_gpr_reads(&row.bytes) {
            if (gpr_reads & reg_bit16) != 0 {
                return false;
            }
            continue;
        }
        return false;
    }
    (live_gpr_at_end & reg_bit16) == 0
}

/// Memory-write classification for recognized VEX/EVEX SIMD instructions (which never
/// write GPRs). Used by `spill_reload` to avoid flushing cached spill slots across
/// VEX/EVEX SIMD loads, ALU ops, and non-escaping stores.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::post_alloc_opt) enum VexMemEffect {
    NoneOrLoad,
    StoreSp { offset: i64, size: u8 },
    StoreOther,
}

/// Classify a recognized VEX/EVEX SIMD instruction's memory effect (returns `None` for
/// unrecognized instructions or reg-reg `vmovd`/`vmovq` that touch GPRs).
pub(in crate::post_alloc_opt) fn classify_vex_simd_mem(bytes: &[u8]) -> Option<VexMemEffect> {
    let vex = VexPrefix::parse(bytes)?;
    let Some(addr) = vex.simd_operand(bytes)? else {
        return Some(VexMemEffect::NoneOrLoad);
    };
    let is_store = match (vex.map, vex.opcode) {
        (1, 0x11 | 0x13 | 0x17 | 0x29 | 0x7f | 0xd6) => true,
        (1, 0x7e | 0xe7) if vex.pp == 1 => true,
        (3, 0x19 | 0x39) => true,
        _ => false,
    };
    if !is_store {
        return Some(VexMemEffect::NoneOrLoad);
    }
    // Check if storing directly to `[rsp + disp]` (no index).
    if addr.rm_low == 4
        && let Some(sib) = addr.sib
        && (sib & 7) == 4
        && ((sib >> 3) & 7) == 4
        && addr.rex_b == 0
        && addr.rex_x == 0
    {
        let disp: i64 = match addr.disp_len {
            0 => 0,
            1 => i64::from(addr.disp[0] as i8),
            4 => i64::from(i32::from_le_bytes(addr.disp)),
            _ => return Some(VexMemEffect::StoreOther),
        };
        let size = vex.vector_bytes();
        let disp = if vex.evex && addr.disp_len == 1 {
            disp * i64::from(size)
        } else {
            disp
        };
        return Some(VexMemEffect::StoreSp { offset: disp, size });
    }
    Some(VexMemEffect::StoreOther)
}

/// Conservatively decode GPR reads for recognized VEX/EVEX SIMD instructions (which never
/// write GPRs). Returns `None` for any unrecognized or GPR-writing VEX instruction.
pub(in crate::post_alloc_opt) fn decode_vex_simd_gpr_reads(bytes: &[u8]) -> Option<u16> {
    let vex = VexPrefix::parse(bytes)?;
    Some(
        vex.simd_operand(bytes)?
            .map_or(0, |address| address.gpr_reads()),
    )
}

/// Returns `true` if XMM/YMM/ZMM register `vec_reg` (`0..31`) is provably overwritten
/// in full by a later VEX instruction in `region[start..]` before any read or barrier.
fn is_vec_dead_from(region: &[FunctionFragmentInstructionSpan], start: usize, vec_reg: u8) -> bool {
    let bit = 1u32 << vec_reg;
    for row in &region[start..] {
        if row.bytes.is_empty() {
            continue;
        }
        let d = decode_x86_64(&row.bytes);
        if !d.is_barrier {
            // Pure GPR instruction does not read or write XMM/YMM/ZMM registers.
            continue;
        }
        if let Some((reads, writes)) = decode_vex_vec_use_def(&row.bytes) {
            if (reads & bit) != 0 {
                return false;
            }
            if (writes & bit) != 0 {
                return true;
            }
            continue;
        }
        return false;
    }
    false
}

/// Conservatively decode `(vec_reads_mask, vec_writes_mask)` for common VEX/EVEX SIMD
/// loads, stores, and 3-operand ALU ops. Returns `None` for unrecognized instructions.
fn decode_vex_vec_use_def(bytes: &[u8]) -> Option<(u32, u32)> {
    let vex = VexPrefix::parse(bytes)?;
    let modrm = *bytes.get(vex.modrm_idx)?;
    let is_reg = (modrm >> 6) == 3;
    let reg = ((modrm >> 3) & 7) | (vex.r << 3);
    let rm_reg = if is_reg { vex.rm_register(modrm) } else { 0 };
    // `vpshufd`/`vpshuflw`/`vpshufhw` (`map 1`, `0x70`, imm8): reads `rm`, writes `reg`.
    if vex.map == 1 && vex.opcode == 0x70 && vex.vvvv == 0 {
        if is_reg {
            if vex.modrm_idx + 2 == bytes.len() {
                return Some((1u32 << rm_reg, 1u32 << reg));
            }
        } else if let Some((_, _, end)) = MemAddr::parse(bytes, vex.modrm_idx, vex.x, vex.b)
            && end + 1 == bytes.len()
        {
            return Some((0, 1u32 << reg));
        }
        return None;
    }
    // `vpsllw/d/q`, `vpsrlw/d/q`, `vpsraw/d`, `vpslldq/rldq` (`map 1`, `pp=1`, `0x71..=0x73`, `mod=3`, imm8):
    // reads `rm_reg`, writes `vvvv`.
    if vex.map == 1
        && vex.pp == 1
        && matches!(vex.opcode, 0x71..=0x73)
        && is_reg
        && vex.modrm_idx + 2 == bytes.len()
    {
        return Some((1u32 << rm_reg, 1u32 << vex.vvvv));
    }
    let expected_imm = vex.immediate_len()?;
    if is_reg {
        if vex.modrm_idx + 1 + usize::from(expected_imm) != bytes.len() {
            return None;
        }
    } else {
        let (_, _, end) = MemAddr::parse(bytes, vex.modrm_idx, vex.x, vex.b)?;
        if end + usize::from(expected_imm) != bytes.len() {
            return None;
        }
    }
    match (vex.map, vex.opcode) {
        _ if vex.packed_fma() => {
            let reads = (1u32 << reg) | (1u32 << vex.vvvv);
            Some((
                if is_reg {
                    reads | (1u32 << rm_reg)
                } else {
                    reads
                },
                1u32 << reg,
            ))
        }
        // Pure stores to memory: read `reg`, write nothing.
        (1, 0x11 | 0x13 | 0x17 | 0x29 | 0x7f | 0xd6) if !is_reg => Some((1u32 << reg, 0)),
        (1, 0xe7) if !is_reg && vex.pp == 1 => Some((1u32 << reg, 0)),
        // `vmovd`/`vmovq` store (`map 1, pp=1, 0x7e`) or `vextracti128`/`vextractf128` (`map 3, 0x19|0x39`):
        (1, 0x7e) if vex.pp == 1 => Some((1u32 << reg, 0)),
        (3, 0x19 | 0x39) => {
            if is_reg {
                Some((1u32 << reg, 1u32 << rm_reg))
            } else {
                Some((1u32 << reg, 0))
            }
        }
        // `vmovd`/`vmovq` load (`map 1, pp=1, 0x6e`, `map 1, pp=2, 0x7e`): writes `reg`, reads no vec (or `rm_reg` if reg-reg `vmovq`).
        (1, 0x6e) if vex.pp == 1 && vex.vvvv == 0 => Some((0, 1u32 << reg)),
        (1, 0x7e) if vex.pp == 2 && vex.vvvv == 0 => {
            Some((if is_reg { 1u32 << rm_reg } else { 0 }, 1u32 << reg))
        }
        // Pure loads from memory (full XMM/YMM overwrite, zero-extending upper lane if 128-bit):
        (1, 0x10 | 0x28 | 0x6f) if !is_reg && vex.vvvv == 0 => Some((0, 1u32 << reg)),
        // Reg-reg scalar merge moves (`vmovss`/`vmovsd`, `pp = 2 | 3`): read both `vvvv` and source.
        (1, 0x10) if is_reg && matches!(vex.pp, 2 | 3) => {
            Some(((1u32 << vex.vvvv) | (1u32 << rm_reg), 1u32 << reg))
        }
        (1, 0x11) if is_reg && matches!(vex.pp, 2 | 3) => {
            Some(((1u32 << vex.vvvv) | (1u32 << reg), 1u32 << rm_reg))
        }
        // Reg-reg full vector moves (`vmovups`/`vmovupd`/`vmovaps`/`vmovapd`/`vmovdqa`/`vmovdqu`):
        (1, 0x10 | 0x28) if is_reg && matches!(vex.pp, 0 | 1) && vex.vvvv == 0 => {
            Some((1u32 << rm_reg, 1u32 << reg))
        }
        (1, 0x6f) if is_reg && matches!(vex.pp, 1 | 2) && vex.vvvv == 0 => {
            Some((1u32 << rm_reg, 1u32 << reg))
        }
        (1, 0x11 | 0x29) if is_reg && matches!(vex.pp, 0 | 1) && vex.vvvv == 0 => {
            Some((1u32 << reg, 1u32 << rm_reg))
        }
        (1, 0x7f) if is_reg && matches!(vex.pp, 1 | 2) && vex.vvvv == 0 => {
            Some((1u32 << reg, 1u32 << rm_reg))
        }
        // `vpxor reg, reg, reg` zero-idiom: reads nothing, writes `reg`.
        (1, 0xef) if is_reg && vex.pp == 1 && vex.vvvv == rm_reg => Some((0, 1u32 << reg)),
        // 2-operand unary VEX ops (`vpabsb/w/d`, `vpmovsxbw/wd/dq`, `vpmovzxbw/wd/dq`, `vpbroadcastb/w/d/q`, `vpermq`):
        (2, 0x1c..=0x1e | 0x20..=0x25 | 0x30..=0x35 | 0x58 | 0x59 | 0x78 | 0x79)
        | (3, 0x00 | 0x01)
            if vex.vvvv == 0 =>
        {
            Some((if is_reg { 1u32 << rm_reg } else { 0 }, 1u32 << reg))
        }
        // 3-operand VEX ALU / pack / unpack / blend / align / permute / insert128:
        // reads `vvvv` and `rm_reg` (if reg), writes `reg`.
        (
            1,
            0x58..=0x5f
            | 0x60..=0x6d
            | 0x74..=0x76
            | 0xc6
            | 0xd4
            | 0xd5
            | 0xd8..=0xe0
            | 0xe3..=0xe6
            | 0xe8..=0xef
            | 0xf4..=0xf6
            | 0xf8..=0xfe,
        )
        | (2, 0x00 | 0x04 | 0x0b | 0x16 | 0x29 | 0x2b | 0x36 | 0x37..=0x40)
        | (3, 0x0e | 0x0f | 0x18 | 0x38 | 0x46) => {
            let mut reads = 1u32 << vex.vvvv;
            if is_reg {
                reads |= 1u32 << rm_reg;
            }
            Some((reads, 1u32 << reg))
        }
        _ => None,
    }
}

impl MemAddr {
    fn base_and_offset(&self) -> Option<(u8, i64)> {
        if self.rex_x != 0 || !matches!(self.sib, None | Some(0x24)) {
            return None;
        }
        let offset = match self.disp_len {
            0 => 0,
            1 => i64::from(i8::from_le_bytes([self.disp[0]])),
            4 => i64::from(i32::from_le_bytes(self.disp)),
            _ => return None,
        };
        Some((self.rm_low | self.rex_b << 3, offset))
    }
}

fn insert_high_lane(dst: u8, low: u8, high: u8) -> EncodedInsn16 {
    // VINSERTF128 ymm_dst, ymm_low, xmm_high, 1 (AVX, like the reload).
    let mut bytes = EncodedInsn16::empty();
    VexPrefix {
        evex: false,
        r: dst >> 3,
        x: 0,
        b: high >> 3,
        map: 3,
        w: 0,
        vvvv: low,
        l: 1,
        pp: 1,
        opcode: 0x18,
        modrm_idx: 4,
    }
    .emit(&mut bytes);
    bytes.extend_from_slice(&[0xc0 | (dst & 7) << 3 | (high & 7), 1]);
    bytes
}

enum VectorMove {
    StoreLane(u8, i64, u8),
    StoreWide(u8, i64),
    LoadWide(u8, i64, u8),
}

fn vector_move(bytes: &[u8]) -> Option<VectorMove> {
    let vex = VexPrefix::parse(bytes)?;
    // Lane reconstruction emits VEX only and uses byte displacements.
    if vex.evex || vex.map != 1 || vex.pp != 0 || vex.vvvv != 0 {
        return None;
    }
    let (reg, addr, end) = MemAddr::parse(bytes, vex.modrm_idx, vex.x, vex.b)?;
    let (base, offset) = addr.base_and_offset()?;
    if end != bytes.len() {
        return None;
    }
    let reg = reg | vex.r << 3;
    match (vex.opcode, vex.l) {
        (0x11, 0) => Some(VectorMove::StoreLane(base, offset, reg)),
        (0x11, 1) => Some(VectorMove::StoreWide(base, offset)),
        (0x10, 1) => Some(VectorMove::LoadWide(base, offset, reg)),
        _ => None,
    }
}

/// Avoid a wide reload spanning multiple stores. Keep the stores observable.
/// Only walk consecutive, ascending XMM stack stores followed by unaligned
/// YMM loads through the stack address just materialized by LEA. A copy
/// may interleave stores through a second, provably disjoint stack address.
/// An unknown destination requires rereading memory instead of reusing lanes.
pub(in crate::post_alloc_opt) fn forward_stack_lanes(
    rows: &mut [FunctionFragmentInstructionSpan],
) -> bool {
    let mut changed = false;
    // Visit later addresses first. Splitting a reload creates a compound
    // span that must remain a barrier to the SIMD decoder.
    for i in (0..rows.len()).rev() {
        let Some((ptr, addr)) = match_lea64(&rows[i].bytes) else {
            continue;
        };
        let Some((4, start)) = addr.base_and_offset() else {
            continue;
        };
        if ptr == 4 || start < 0 {
            continue;
        }
        let mut output = None;
        let mut lanes = [0u8; 16];
        let mut count = 0usize;
        let mut overwritten = 0u32;
        let mut may_alias = false;
        for (distance, row) in rows[i + 1..].iter_mut().enumerate() {
            match vector_move(&row.bytes) {
                Some(VectorMove::StoreLane(4, offset, src))
                    if overwritten == 0
                        && count < lanes.len()
                        && offset == start + 16 * count as i64 =>
                {
                    lanes[count] = src;
                    count += 1;
                }
                Some(VectorMove::StoreWide(base, offset)) if overwritten != 0 => {
                    let Some((_, dest)) = output.filter(|(reg, _)| *reg == base) else {
                        may_alias = true;
                        continue;
                    };
                    let write = dest + offset;
                    if write < start + 16 * count as i64 && write + 32 > start {
                        break;
                    }
                }
                Some(VectorMove::LoadWide(base, offset, dst))
                    if base == ptr && offset >= 0 && offset % 16 == 0 =>
                {
                    let lane = (offset / 16) as usize;
                    if lane + 1 >= count {
                        break;
                    }
                    if may_alias {
                        if let Some(bytes) = split_lane_reload(&row.bytes) {
                            bytes.write_into(&mut row.bytes);
                            changed = true;
                        }
                        break;
                    }
                    let (low, high) = (lanes[lane], lanes[lane + 1]);
                    if overwritten & ((1 << low) | (1 << high)) != 0 {
                        break;
                    }
                    insert_high_lane(dst, low, high).write_into(&mut row.bytes);
                    overwritten |= 1 << dst;
                    changed = true;
                }
                // Before the first store only the stack pointer and the
                // materialized addresses matter. SIMD operations may change
                // lanes or memory: all forwarded bytes must still be written
                // by the subsequent uninterrupted sequence of stores.
                _ if count == 0 && distance < 12 => {
                    if let Some((reg, address)) = match_lea64(&row.bytes)
                        && let Some((4, offset)) = address.base_and_offset()
                        && reg != 4
                        && reg != ptr
                    {
                        output = Some((reg, offset));
                    } else if decode_vex_simd_gpr_reads(&row.bytes).is_none() {
                        break;
                    }
                }
                _ => break,
            }
        }
    }
    changed
}

// After a potentially aliasing store, reload both halves from memory.
// Matching the width of the original stores allows hardware forwarding.
fn split_lane_reload(bytes: &[u8]) -> Option<EncodedInsn16> {
    let mut vex = VexPrefix::parse(bytes)?;
    let (reg, mut addr, _) = MemAddr::parse(bytes, vex.modrm_idx, vex.x, vex.b)?;
    if addr.disp_len != 1 {
        return None;
    }
    let upper = i8::from_le_bytes([addr.disp[0]]).checked_add(16)?;
    let mut out = EncodedInsn16::empty();
    vex.l = 0;
    vex.emit(&mut out);
    addr.emit(reg, &mut out);
    vex.map = 3;
    vex.opcode = 0x18;
    vex.pp = 1;
    vex.w = 0;
    vex.l = 1;
    vex.vvvv = reg | vex.r << 3;
    vex.emit(&mut out);
    addr.disp[0] = upper as u8;
    addr.emit(reg, &mut out);
    out.push(1);
    Some(out)
}

#[cfg(test)]
mod vector_tests {
    use super::*;
    use crate::post_alloc_opt::tests::make_row;
    use machine_code::FunctionFragmentControlProvenance;

    fn optimize(instructions: &[&[u8]]) -> Vec<Vec<u8>> {
        let mut rows: Vec<_> = instructions
            .iter()
            .enumerate()
            .map(|(index, bytes)| {
                make_row(
                    index as u32,
                    0,
                    bytes.to_vec(),
                    FunctionFragmentControlProvenance::None,
                )
            })
            .collect();
        optimize_x86_64_region(&mut rows, true, 0);
        rows.into_iter().map(|row| row.bytes.to_vec()).collect()
    }

    #[test]
    fn evex_register_extensions_and_lengths() {
        // Rotate through every register in each of the three operand fields.
        for length in 0..=2 {
            for destination in 0u8..32 {
                let first = (destination + 1) % 32;
                let second = 31 - destination;
                let mut bytes = [0x62, 0xf1, 0x7c, 8 | length << 5, 0x58, 0xc0];
                if destination & 8 != 0 {
                    bytes[1] ^= 0x80;
                }
                if destination & 16 != 0 {
                    bytes[1] ^= 0x10;
                }
                if second & 8 != 0 {
                    bytes[1] ^= 0x20;
                }
                if second & 16 != 0 {
                    bytes[1] ^= 0x40;
                }
                bytes[2] ^= (first & 15) << 3;
                if first >= 16 {
                    bytes[3] ^= 8;
                }
                bytes[5] |= (destination & 7) << 3 | (second & 7);
                let prefix = VexPrefix::parse(&bytes).unwrap();
                assert_eq!(prefix.l, length);
                assert_eq!(prefix.vvvv, first);
                assert_eq!(prefix.rm_register(bytes[5]), second);
                assert_eq!(
                    decode_vex_vec_use_def(&bytes),
                    Some(((1 << first) | (1 << second), 1 << destination))
                );
                let mut encoded = EncodedInsn16::empty();
                prefix.emit(&mut encoded);
                assert_eq!(encoded.bytes[..5], bytes[..5]);
            }
        }
    }

    #[test]
    fn evex_dead_stack_load_requires_same_register_overwrite() {
        for control in [8, 0x28, 0x48] {
            let high = [0x62, 0xe1, 0x7c, control, 0x10, 4, 0x24];
            let low = [0x62, 0xf1, 0x7c, control, 0x10, 4, 0x24];
            assert_eq!(optimize(&[&high, &low])[0], high);
            assert_eq!(optimize(&[&low, &high])[0], low);
            assert!(optimize(&[&high, &high])[0].is_empty());
            let read_high = [0x62, 0xf1, 0x7c, control & !8, 0x58, 0xc1];
            assert_eq!(optimize(&[&high, &read_high, &high])[0], high);
        }
    }

    #[test]
    fn evex_address_folding_and_stack_effects() {
        // lea rax,[r9+r10*4-64]; vaddps zmm16,zmm17,[rax]
        let address = [0x4b, 0x8d, 0x44, 0x91, 0xc0];
        let add = [0x62, 0xe1, 0x74, 0x40, 0x58, 0];
        let folded = [0x62, 0x81, 0x74, 0x40, 0x58, 0x44, 0x91, 0xff];
        let rows = optimize(&[&address, &add]);
        assert!(rows[0].is_empty());
        assert_eq!(rows[1], folded);
        assert_eq!(
            decode_vex_simd_gpr_reads(&folded),
            Some((1 << 9) | (1 << 10))
        );
        assert_eq!(
            classify_vex_simd_mem(&folded),
            Some(VexMemEffect::NoneOrLoad)
        );
        let inexact = [0x4b, 0x8d, 0x44, 0x91, 1];
        assert_eq!(optimize(&[&inexact, &add])[0], inexact);
        let compressed = [0x62, 0xe1, 0x74, 0x40, 0x58, 0x40, 1];
        assert_eq!(optimize(&[&address, &compressed])[1], compressed);
        let wide = [0x48, 0x8d, 0x87, 1, 1, 0, 0];
        assert_eq!(
            optimize(&[&wide, &add])[1],
            [0x62, 0xe1, 0x74, 0x40, 0x58, 0x87, 1, 1, 0, 0]
        );
        let store = [0x62, 0xe1, 0x7c, 0x48, 0x11, 0x44, 0x24, 0xfe];
        assert_eq!(
            classify_vex_simd_mem(&store),
            Some(VexMemEffect::StoreSp {
                offset: -128,
                size: 64
            })
        );
    }

    #[test]
    fn evex_unsupported_forms_are_barriers() {
        let address = [0x4b, 0x8d, 0x44, 0x91, 0xc0];
        for bytes in [
            [0x62, 0xe1, 0x74, 0x41, 0x58, 0],
            [0x62, 0xe1, 0x74, 0xc1, 0x58, 0],
            [0x62, 0xe1, 0x74, 0x50, 0x58, 0],
            [0x62, 0xe1, 0x74, 0x60, 0x58, 0],
            [0x62, 0xe1, 0x70, 0x40, 0x58, 0],
            [0x62, 0xe9, 0x74, 0x40, 0x58, 0],
            [0x62, 0xe1, 0xf4, 0x40, 0x58, 0],
            [0x62, 0xe1, 0x75, 0x40, 0x76, 0],
        ] {
            assert_eq!(decode_vex_vec_use_def(&bytes), None);
            assert_eq!(decode_vex_simd_gpr_reads(&bytes), None);
            assert_eq!(classify_vex_simd_mem(&bytes), None);
            assert_eq!(
                optimize(&[&address, &bytes]),
                [address.to_vec(), bytes.to_vec()]
            );
        }
    }

    #[test]
    fn evex_load_fold_preserves_compression_and_high_sources() {
        let load = [0x62, 1, 0x7c, 0x48, 0x10, 0x7c, 0x91, 0xff];
        let add = [0x62, 0x81, 0x74, 0x40, 0x58, 0xc7];
        let rows = optimize(&[&load, &add, &load]);
        assert!(rows[0].is_empty());
        assert_eq!(rows[1], [0x62, 0x81, 0x74, 0x40, 0x58, 0x44, 0x91, 0xff]);
        assert_eq!(optimize(&[&load, &add])[0], load);

        // vfmadd231pd zmm16,zmm17,zmm31 reads all three registers.
        let fma = [0x62, 0x82, 0xf5, 0x40, 0xb8, 0xc7];
        assert_eq!(
            decode_vex_vec_use_def(&fma),
            Some(((1 << 16) | (1 << 17) | (1 << 31), 1 << 16))
        );
        let rows = optimize(&[&load, &fma, &load]);
        assert!(rows[0].is_empty());
        assert_eq!(rows[1], [0x62, 0x82, 0xf5, 0x40, 0xb8, 0x44, 0x91, 0xff]);
    }

    #[test]
    fn evex_load_fold_rejects_different_tuple_widths_and_encodings() {
        let load = [0x62, 0xf1, 0x7c, 0x28, 0x10, 0x57, 1];
        for consumer in [
            &[0xc5, 0xf4, 0x58, 0xc2][..],
            &[0x62, 0xf1, 0x74, 0x48, 0x58, 0xc2],
            &[0x62, 0xf1, 0x74, 0x29, 0x58, 0xc2],
            &[0x62, 0xf1, 0x74, 0x38, 0x58, 0xc2],
        ] {
            let rows = optimize(&[&load, consumer, &load]);
            assert_eq!(rows[0], load);
            assert_eq!(rows[1], consumer);
        }
    }

    #[test]
    fn packed_float_load_folds_keep_operand_order_and_fma_accumulator() {
        let load = [0xc5, 0xfc, 0x10, 0x17];
        let overwrite = [0xc5, 0xfc, 0x10, 0x16];
        for opcode in [0x58, 0x59] {
            let rows = optimize(&[&load, &[0xc5, 0xf4, opcode, 0xc2], &overwrite]);
            assert!(rows[0].is_empty());
            assert_eq!(rows[1], [0xc5, 0xf4, opcode, 7]);
            assert_eq!(
                optimize(&[&load, &[0xc5, 0xec, opcode, 0xc1], &overwrite])[0],
                load
            );
        }
        let fma = [0xc4, 0xe2, 0x75, 0xb8, 0xc2];
        assert_eq!(decode_vex_vec_use_def(&fma), Some((7, 1)));
        let rows = optimize(&[&load, &fma, &overwrite]);
        assert!(rows[0].is_empty());
        assert_eq!(rows[1], [0xc4, 0xe2, 0x75, 0xb8, 7]);
        assert_eq!(
            classify_vex_simd_mem(&rows[1]),
            Some(VexMemEffect::NoneOrLoad)
        );
        for operands in [
            [0xc4, 0xe2, 0x75, 0xb8, 0xd2],
            [0xc4, 0xe2, 0x75, 0xb9, 0xc2],
        ] {
            assert_eq!(optimize(&[&load, &operands, &overwrite])[0], load);
        }
    }
}
