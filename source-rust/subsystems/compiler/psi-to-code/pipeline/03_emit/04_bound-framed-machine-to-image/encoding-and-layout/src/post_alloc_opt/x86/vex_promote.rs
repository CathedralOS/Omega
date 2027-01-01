// Post-allocation x86-64 VEX-128 and AVX2 broadcast promotion over framed
// `FunctionFragment`s.
//
// Mixing legacy non-VEX SSE/SSE2 instructions (`movq`, `punpcklwd`, `pshufd`,
// `movdqu`, `movups`, `movdqa`, `pxor`, etc.) with 256-bit VEX YMM instructions
// causes severe AVX-SSE transition stalls on x86-64 microarchitectures.
//
// Soundness invariant: we only rewrite a basic block when AVX (or AVX2 for
// `vpbroadcast*`) is guaranteed to be supported on every execution reaching
// that block — either because `contracts.x86_deployment_features()` guarantees
// it, or because the block itself executes a VEX vector instruction, or because
// every path from entry to the block (dominance) or from the block to any
// function exit (post-dominance, excluding non-terminating loops) executes a
// VEX vector instruction. Non-AVX fallback branches in runtime-dispatched
// functions are never rewritten.

use crate::post_alloc_opt::spill_reload::SuccessorGraph;
use machine_code::FunctionFragment;
use selected_instructions::SelectedProgramContracts;

/// Promotes legacy non-VEX SSE/SSE2 instructions inside AVX/AVX2-guaranteed
/// blocks to their VEX-128 equivalents, and promotes multi-instruction legacy
/// `PackedBroadcastGpr` splats to 2-instruction AVX2 `vmovd`/`vmovq` +
/// `vpbroadcast{b,w,d,q}` when AVX2 is guaranteed.
///
/// Returns `true` if any instruction bytes were modified.
pub(in crate::post_alloc_opt) fn promote_legacy_sse_to_vex(
    fragment: &mut FunctionFragment,
    successors: &SuccessorGraph,
    contracts: Option<&SelectedProgramContracts>,
    entry_avx_proven: bool,
) -> bool {
    let block_count = fragment.blocks.len();
    if block_count == 0 {
        return false;
    }

    let disabled_features = contracts
        .map(|program| program.x86_disabled_features())
        .unwrap_or(target::X86FeatureSet::EMPTY);
    // Fail closed: if AVX is explicitly disabled by build policy, never emit
    // VEX instructions regardless of any local/entry heuristic.
    if disabled_features.contains(target::X86TargetFeature::Avx) {
        return false;
    }
    let avx2_disabled = disabled_features.contains(target::X86TargetFeature::Avx2);

    let deployment_features = contracts
        .map(|program| program.x86_deployment_features().with_implied())
        .unwrap_or(target::X86FeatureSet::EMPTY);
    let deployment_has_avx =
        entry_avx_proven || deployment_features.contains(target::X86TargetFeature::Avx);
    let deployment_has_avx2 =
        !avx2_disabled && deployment_features.contains(target::X86TargetFeature::Avx2);

    let (block_has_avx, block_has_avx2) = if deployment_has_avx2 {
        (vec![true; block_count], vec![true; block_count])
    } else {
        if !deployment_has_avx {
            let has_any_vex = fragment.blocks.iter().any(|block| {
                block.instructions.iter().any(|row| {
                    matches!(row.bytes.first(), Some(0x62 | 0xc4 | 0xc5))
                        && classify_vex_vector_prefix(&row.bytes).0
                })
            });
            if !has_any_vex {
                return false;
            }
        }
        let mut local_avx = vec![false; block_count];
        let mut local_avx2 = vec![false; block_count];
        let mut any_local_avx = false;
        let mut any_local_avx2 = false;
        for (block_index, block) in fragment.blocks.iter().enumerate() {
            for row in &block.instructions {
                if !matches!(row.bytes.first(), Some(0x62 | 0xc4 | 0xc5)) {
                    continue;
                }
                let (is_avx, is_avx2) = classify_vex_vector_prefix(&row.bytes);
                if is_avx {
                    local_avx[block_index] = true;
                    any_local_avx = true;
                }
                if is_avx2 && !avx2_disabled {
                    local_avx2[block_index] = true;
                    any_local_avx2 = true;
                }
            }
        }
        if !deployment_has_avx && !any_local_avx {
            return false;
        }
        let has_avx = if deployment_has_avx {
            vec![true; block_count]
        } else {
            propagate_guaranteed_feature(block_count, successors, &local_avx)
        };
        let has_avx2 = if !avx2_disabled && any_local_avx2 {
            propagate_guaranteed_feature(block_count, successors, &local_avx2)
        } else {
            vec![false; block_count]
        };
        (has_avx, has_avx2)
    };

    let mut changed = false;
    let mut scratch = Vec::with_capacity(16);
    for (block_index, block) in fragment.blocks.iter_mut().enumerate() {
        if !block_has_avx[block_index] {
            continue;
        }
        let allow_avx2 = block_has_avx2[block_index];
        for row in &mut block.instructions {
            if row.bytes.is_empty()
                || row.branch.is_some()
                || row.internal_machine_fixup.is_some()
                || row.normalized_foreign_call_fixup.is_some()
                || row.image_address_fixup.is_some()
            {
                continue;
            }
            scratch.clear();
            if try_promote_legacy_broadcast_gpr(&row.bytes, allow_avx2, &mut scratch)
                || try_promote_copied_shift(&row.bytes, &mut scratch)
                || try_promote_streaming_store_128(&row.bytes, &mut scratch)
                || try_promote_single_legacy_sse(&row.bytes, &mut scratch)
            {
                row.bytes.clear();
                row.bytes.extend_from_slice(&scratch);
                changed = true;
            }
        }
    }
    changed
}

/// Classifies whether an encoded instruction span begins with a VEX or EVEX vector
/// instruction requiring `(AVX, AVX2)`. Explicitly excludes BMI1/BMI2 scalar
/// VEX instructions (`L=0`, `map in {2, 3}`, opcodes `0xf0/0xf2/0xf3/0xf5/0xf6/0xf7`)
/// and uses positive AVX2 opcode whitelists so AVX1 256-bit and FMA3 instructions
/// are never misclassified as AVX2.
fn classify_vex_vector_prefix(bytes: &[u8]) -> (bool, bool) {
    match bytes {
        // A recognized, complete EVEX vector instruction proves AVX locally.
        // Do not infer AVX2 from the prefix or accept other 0x62 encodings.
        [0x62, ..] => (
            crate::post_alloc_opt::x86::peephole::decode_vex_simd_gpr_reads(bytes).is_some(),
            false,
        ),
        // 2-byte VEX (`0xc5 byte1 opcode ...`): map is always 0F (map 1), W=0.
        // No BMI1/BMI2 instruction uses 2-byte VEX.
        [0xc5, byte1, opcode, ..] => {
            let vector_256 = (byte1 & 0x04) != 0;
            let prefix_pp = byte1 & 0x03;
            (true, is_map1_avx2_opcode(vector_256, prefix_pp, *opcode))
        }
        // 3-byte VEX (`0xc4 byte1 byte2 opcode ...`)
        [0xc4, byte1, byte2, opcode, ..] => {
            let map_select = byte1 & 0x1f;
            let vector_256 = (byte2 & 0x04) != 0;
            let prefix_pp = byte2 & 0x03;
            if map_select == 1 {
                return (true, is_map1_avx2_opcode(vector_256, prefix_pp, *opcode));
            }
            if map_select == 2 {
                // Exclude BMI1/BMI2 scalar VEX map-2 opcodes when L=0.
                if !vector_256 && matches!(*opcode, 0xf2 | 0xf3 | 0xf5 | 0xf6 | 0xf7) {
                    return (false, false);
                }
                let modrm = bytes.get(4).copied();
                let is_avx2 = is_map2_avx2_opcode(vector_256, prefix_pp, *opcode, modrm);
                return (true, is_avx2);
            }
            if map_select == 3 {
                // Exclude BMI2 `rorx` (`0xf0`) when L=0.
                if !vector_256 && *opcode == 0xf0 {
                    return (false, false);
                }
                let is_avx2 = is_map3_avx2_opcode(vector_256, prefix_pp, *opcode);
                return (true, is_avx2);
            }
            (false, false)
        }
        _ => (false, false),
    }
}

/// Positive whitelist of map-1 (`0F`) opcodes that strictly require AVX2.
/// Leaves AVX1 256-bit forms (`vmovdqa`, `vmovdqu`, `vmovntdq`, `vcvttpd2dq`,
/// packed float arithmetic, etc.) classified as AVX1-only.
fn is_map1_avx2_opcode(vector_256: bool, prefix_pp: u8, opcode: u8) -> bool {
    if !vector_256 {
        return false;
    }
    match prefix_pp {
        1 => matches!(
            opcode,
            0x60..=0x6d
                | 0x70..=0x76
                | 0xd1..=0xd5
                | 0xd7..=0xe5
                | 0xe8..=0xef
                | 0xf1..=0xf6
                | 0xf8..=0xfe
        ),
        // `vpshufhw ymm` (`F3 0F 70`) and `vpshuflw ymm` (`F2 0F 70`)
        2 | 3 => opcode == 0x70,
        _ => false,
    }
}

/// Positive whitelist of map-2 (`0F 38`) opcodes that strictly require AVX2.
/// Excludes AVX1 forms (`vbroadcastf128`, memory-source `vbroadcastss`/`vbroadcastsd`,
/// `vpermilps`/`pd`, `vtestps`/`pd`, `vptest`, `vmaskmovps`/`pd`) and FMA3 (`0x96..=0xbf`).
fn is_map2_avx2_opcode(vector_256: bool, prefix_pp: u8, opcode: u8, modrm: Option<u8>) -> bool {
    if prefix_pp != 1 {
        return false;
    }
    if matches!(
        opcode,
        0x16 | 0x36
            | 0x45..=0x47
            | 0x58..=0x5a
            | 0x78
            | 0x79
            | 0x8c
            | 0x8e
            | 0x90..=0x93
    ) {
        return true;
    }
    // `vbroadcastss` (`0x18`) and `vbroadcastsd` (`0x19`) with register source
    // (`mod == 3`) require AVX2; memory-source forms are AVX1.
    if matches!(opcode, 0x18 | 0x19) {
        return modrm.is_some_and(|byte| (byte >> 6) == 3);
    }
    vector_256
        && matches!(
            opcode,
            0x00..=0x0b
                | 0x1c..=0x1e
                | 0x20..=0x25
                | 0x28..=0x2b
                | 0x30..=0x35
                | 0x37..=0x40
        )
}

/// Positive whitelist of map-3 (`0F 3A`) opcodes that strictly require AVX2.
fn is_map3_avx2_opcode(vector_256: bool, prefix_pp: u8, opcode: u8) -> bool {
    if prefix_pp != 1 {
        return false;
    }
    matches!(opcode, 0x00..=0x02 | 0x38 | 0x39 | 0x46)
        || (vector_256 && matches!(opcode, 0x0e | 0x0f | 0x42))
}

/// Computes the set of blocks guaranteed to execute only on CPUs supporting the
/// feature indicated by `local`: a block is guaranteed if `local[b]` holds, or
/// every path from entry `0` to `b` passes through a `local` block, or every
/// finite or infinite path starting from `b` is guaranteed to reach a `local`
/// block in finitely many steps.
fn propagate_guaranteed_feature(
    block_count: usize,
    successors: &SuccessorGraph,
    local: &[bool],
) -> Vec<bool> {
    if block_count == 0 {
        return Vec::new();
    }
    let mut predecessors: Vec<Vec<usize>> = vec![Vec::new(); block_count];
    for source_block in 0..block_count {
        for &target_block in successors.of(source_block) {
            let target = target_block as usize;
            if target < block_count {
                predecessors[target].push(source_block);
            }
        }
    }

    // 1. Reachability from entry block 0.
    let mut reachable = vec![false; block_count];
    let mut worklist = Vec::with_capacity(block_count);
    reachable[0] = true;
    worklist.push(0);
    while let Some(block_index) = worklist.pop() {
        for &successor in successors.of(block_index) {
            let target = successor as usize;
            if target < block_count && !reachable[target] {
                reachable[target] = true;
                worklist.push(target);
            }
        }
    }

    // 2. Forward dominance: `avail_in[b]` holds iff every path from 0 to `b`
    //    passes through at least one `local` block.
    let mut avail_in = vec![false; block_count];
    let mut avail_out = vec![false; block_count];
    for block_index in 0..block_count {
        if block_index > 0 && reachable[block_index] {
            avail_in[block_index] = true;
        }
        avail_out[block_index] = avail_in[block_index] || local[block_index];
    }
    loop {
        let mut changed = false;
        for block_index in 1..block_count {
            if !reachable[block_index] {
                continue;
            }
            let mut has_reachable_pred = false;
            let mut all_preds_avail = true;
            for &pred in &predecessors[block_index] {
                if reachable[pred] {
                    has_reachable_pred = true;
                    if !avail_out[pred] {
                        all_preds_avail = false;
                        break;
                    }
                }
            }
            let next_in = has_reachable_pred && all_preds_avail;
            let next_out = next_in || local[block_index];
            if next_in != avail_in[block_index] || next_out != avail_out[block_index] {
                avail_in[block_index] = next_in;
                avail_out[block_index] = next_out;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    // 3. Backward post-dominance (least fixed point): `must_hit[b]` holds iff
    //    every execution path starting at `b` must reach a `local` block in
    //    finitely many steps. Exit blocks (no successors) and non-terminating
    //    loops without a `local` block remain `false`.
    let mut must_hit = local.to_vec();
    loop {
        let mut changed = false;
        for block_index in 0..block_count {
            if must_hit[block_index] {
                continue;
            }
            let block_successors = successors.of(block_index);
            if !block_successors.is_empty()
                && block_successors.iter().all(|&successor| {
                    let target = successor as usize;
                    target < block_count && must_hit[target]
                })
            {
                must_hit[block_index] = true;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    let mut guaranteed = vec![false; block_count];
    for block_index in 0..block_count {
        guaranteed[block_index] =
            local[block_index] || avail_out[block_index] || must_hit[block_index];
    }
    guaranteed
}

/// Emits a 2-byte (`0xc5`) or 3-byte (`0xc4`) VEX prefix into `out`.
fn push_vex_prefix(
    output_bytes: &mut Vec<u8>,
    map_select: u8,
    prefix_pp: u8,
    vector_256: bool,
    rex_w: bool,
    register_high_bit: u8,
    index_high_bit: u8,
    rm_high_bit: u8,
    vvvv: u8,
) {
    let inverted_r = (!register_high_bit & 1) << 7;
    let inverted_vvvv = (!vvvv & 0x0f) << 3;
    let length_bit = u8::from(vector_256) << 2;
    let pp_bits = prefix_pp & 0x03;
    if map_select == 1 && !rex_w && index_high_bit == 0 && rm_high_bit == 0 {
        output_bytes.push(0xc5);
        output_bytes.push(inverted_r | inverted_vvvv | length_bit | pp_bits);
    } else {
        let inverted_x = (!index_high_bit & 1) << 6;
        let inverted_b = (!rm_high_bit & 1) << 5;
        let w_bit = u8::from(rex_w) << 7;
        output_bytes.push(0xc4);
        output_bytes.push(inverted_r | inverted_x | inverted_b | (map_select & 0x1f));
        output_bytes.push(w_bit | inverted_vvvv | length_bit | pp_bits);
    }
}

/// Parses a single legacy `66 [REX] 0f <opcode> <modrm>` register-register
/// instruction starting at `bytes[cursor]`, returning `(opcode, rex, reg, rm, next_cursor)`.
fn parse_legacy_66_0f_rr(bytes: &[u8], cursor: usize) -> Option<(u8, u8, u8, u8, usize)> {
    let mut index = cursor;
    if *bytes.get(index)? != 0x66 {
        return None;
    }
    index += 1;
    let mut rex = 0u8;
    if let Some(&candidate) = bytes.get(index)
        && (candidate & 0xf0) == 0x40
    {
        rex = candidate;
        index += 1;
    }
    if *bytes.get(index)? != 0x0f {
        return None;
    }
    index += 1;
    let opcode = *bytes.get(index)?;
    index += 1;
    let modrm = *bytes.get(index)?;
    index += 1;
    if (modrm >> 6) != 3 {
        return None;
    }
    let register = ((modrm >> 3) & 7) | (((rex >> 2) & 1) << 3);
    let rm = (modrm & 7) | ((rex & 1) << 3);
    Some((opcode, rex, register, rm, index))
}

// The destructive shift and its optional input copy are one selected form.
// Match the whole record so neither a live copy nor trailing bytes can disappear.
fn try_promote_copied_shift(bytes: &[u8], output_bytes: &mut Vec<u8>) -> bool {
    let Some((0x6f, copy_rex, destination, source, next)) = parse_legacy_66_0f_rr(bytes, 0) else {
        return false;
    };
    let Some((opcode, shift_rex, register, operand, end)) = parse_legacy_66_0f_rr(bytes, next)
    else {
        return false;
    };
    if (copy_rex | shift_rex) & 0x0a != 0 {
        return false;
    }
    match (opcode, register, &bytes[end..]) {
        (0x71 | 0x72, 2 | 4 | 6, [count]) | (0x73, 2 | 3 | 6 | 7, [count])
            if operand == destination =>
        {
            push_vex_prefix(
                output_bytes,
                1,
                1,
                false,
                false,
                0,
                0,
                source >> 3,
                destination,
            );
            output_bytes.extend([opcode, 0xc0 | (register << 3) | (source & 7), *count]);
        }
        (0xd1..=0xd3 | 0xe1 | 0xe2 | 0xf1..=0xf3, _, []) if register == destination => {
            // If the count aliases the copy output it also reads the copied value.
            let count = if operand == destination {
                source
            } else {
                operand
            };
            push_vex_prefix(
                output_bytes,
                1,
                1,
                false,
                false,
                destination >> 3,
                0,
                count >> 3,
                source,
            );
            output_bytes.extend([opcode, 0xc0 | ((destination & 7) << 3) | (count & 7)]);
        }
        _ => return false,
    }
    true
}

/// Matches the multi-instruction legacy SSE2 `PackedBroadcastGpr` sequence:
/// `movq xmm, gpr` + optional `punpcklbw` + optional `punpcklwd` +
/// (`pshufd xmm, xmm, 0` | `punpcklqdq xmm, xmm`), and emits either AVX2
/// `vmovd`/`vmovq` + `vpbroadcast{b,w,d,q}` or AVX1 VEX-128 equivalents.
fn try_promote_legacy_broadcast_gpr(
    bytes: &[u8],
    allow_avx2: bool,
    output_bytes: &mut Vec<u8>,
) -> bool {
    let Some((opcode0, rex0, destination_xmm, source_gpr, mut cursor)) =
        parse_legacy_66_0f_rr(bytes, 0)
    else {
        return false;
    };
    // Must start with `movq xmm, gpr64` (`66 REX.W 0f 6e /r`).
    if opcode0 != 0x6e || (rex0 & 0x08) == 0 || cursor >= bytes.len() {
        return false;
    }

    let mut saw_unpack_bytes = false;
    let mut saw_unpack_words = false;
    if let Some((opcode, rex, reg, rm, next)) = parse_legacy_66_0f_rr(bytes, cursor)
        && opcode == 0x60
        && (rex & 0x08) == 0
        && reg == destination_xmm
        && rm == destination_xmm
    {
        saw_unpack_bytes = true;
        cursor = next;
    }
    if let Some((opcode, rex, reg, rm, next)) = parse_legacy_66_0f_rr(bytes, cursor)
        && opcode == 0x61
        && (rex & 0x08) == 0
        && reg == destination_xmm
        && rm == destination_xmm
    {
        saw_unpack_words = true;
        cursor = next;
    }

    let Some((last_opcode, last_rex, last_reg, last_rm, last_next)) =
        parse_legacy_66_0f_rr(bytes, cursor)
    else {
        return false;
    };
    if (last_rex & 0x08) != 0 || last_reg != destination_xmm || last_rm != destination_xmm {
        return false;
    }

    let lane_bytes = match last_opcode {
        0x70 => {
            // `pshufd xmm, xmm, 0`
            if bytes.get(last_next) != Some(&0) || last_next + 1 != bytes.len() {
                return false;
            }
            if saw_unpack_bytes && saw_unpack_words {
                1u8
            } else if !saw_unpack_bytes && saw_unpack_words {
                2u8
            } else if !saw_unpack_bytes && !saw_unpack_words {
                4u8
            } else {
                return false;
            }
        }
        0x6c => {
            // `punpcklqdq xmm, xmm`
            if last_next != bytes.len() || saw_unpack_bytes || saw_unpack_words {
                return false;
            }
            8u8
        }
        _ => return false,
    };

    let destination_high = (destination_xmm >> 3) & 1;
    let source_high = (source_gpr >> 3) & 1;
    let destination_low = destination_xmm & 7;
    let source_low = source_gpr & 7;
    let self_modrm = 0xc0 | (destination_low << 3) | destination_low;

    if allow_avx2 {
        // `vmovd xmm, r32` for 1/2/4-byte lanes; `vmovq xmm, r64` for 8-byte lanes.
        push_vex_prefix(
            output_bytes,
            1,
            1,
            false,
            lane_bytes == 8,
            destination_high,
            0,
            source_high,
            0,
        );
        output_bytes.push(0x6e);
        output_bytes.push(0xc0 | (destination_low << 3) | source_low);

        // `vpbroadcast{b,w,d,q} xmm, xmm` (VEX.128.66.0F38.W0 {78,79,58,59} /r).
        let broadcast_opcode = match lane_bytes {
            1 => 0x78,
            2 => 0x79,
            4 => 0x58,
            _ => 0x59,
        };
        push_vex_prefix(
            output_bytes,
            2,
            1,
            false,
            false,
            destination_high,
            0,
            destination_high,
            0,
        );
        output_bytes.push(broadcast_opcode);
        output_bytes.push(self_modrm);
    } else {
        // AVX1 VEX-128 equivalent: `vmovq` + optional `vpunpcklbw`/`vpunpcklwd` +
        // `vpshufd` / `vpunpcklqdq`.
        push_vex_prefix(
            output_bytes,
            1,
            1,
            false,
            true,
            destination_high,
            0,
            source_high,
            0,
        );
        output_bytes.push(0x6e);
        output_bytes.push(0xc0 | (destination_low << 3) | source_low);

        if lane_bytes == 1 {
            push_vex_prefix(
                output_bytes,
                1,
                1,
                false,
                false,
                destination_high,
                0,
                destination_high,
                destination_xmm,
            );
            output_bytes.push(0x60);
            output_bytes.push(self_modrm);
        }
        if lane_bytes <= 2 {
            push_vex_prefix(
                output_bytes,
                1,
                1,
                false,
                false,
                destination_high,
                0,
                destination_high,
                destination_xmm,
            );
            output_bytes.push(0x61);
            output_bytes.push(self_modrm);
        }
        if lane_bytes == 8 {
            push_vex_prefix(
                output_bytes,
                1,
                1,
                false,
                false,
                destination_high,
                0,
                destination_high,
                destination_xmm,
            );
            output_bytes.push(0x6c);
            output_bytes.push(self_modrm);
        } else {
            push_vex_prefix(
                output_bytes,
                1,
                1,
                false,
                false,
                destination_high,
                0,
                destination_high,
                0,
            );
            output_bytes.push(0x70);
            output_bytes.push(self_modrm);
            output_bytes.push(0x00);
        }
    }
    true
}

/// Promotes the multi-instruction x86-64 `PackedStore128Streaming` span:
/// `testb $0xf, base_lo; jnz +rel8; movntdq [base+disp], xmm; jmp +rel8; movdqu [base+disp], xmm`
/// to use VEX-128 `vmovntdq` and `vmovdqu` so AVX/AVX2 loops never incur an
/// AVX-SSE transition stall.
fn try_promote_streaming_store_128(bytes: &[u8], output_bytes: &mut Vec<u8>) -> bool {
    if bytes.len() < 16 || bytes.len() > 28 {
        return false;
    }
    let &[rex_test, 0xf6, modrm_test, 0x0f, 0x75, jnz_rel, ..] = bytes else {
        return false;
    };
    if !matches!(rex_test, 0x40 | 0x41) || !(0xc0..=0xc7).contains(&modrm_test) || jnz_rel < 6 {
        return false;
    }
    let nt_len = usize::from(jnz_rel) - 2;
    let nt_start = 6;
    let nt_end = nt_start + nt_len;
    if nt_end + 2 > bytes.len() || bytes[nt_end] != 0xeb {
        return false;
    }
    let unaligned_len = usize::from(bytes[nt_end + 1]);
    let unaligned_start = nt_end + 2;
    if unaligned_len < 4 || unaligned_start + unaligned_len != bytes.len() {
        return false;
    }
    fn parse_legacy_store(
        slice: &[u8],
        expected_prefix: u8,
        expected_opcode: u8,
    ) -> Option<(u8, u8, u8, &[u8])> {
        if *slice.first()? != expected_prefix {
            return None;
        }
        let mut cursor = 1usize;
        let mut rex = 0u8;
        if let Some(&candidate) = slice.get(cursor)
            && (candidate & 0xf0) == 0x40
        {
            if (candidate & 0x08) != 0 {
                return None;
            }
            rex = candidate;
            cursor += 1;
        }
        if slice.get(cursor..cursor + 2) != Some(&[0x0f, expected_opcode]) {
            return None;
        }
        cursor += 2;
        let operand_len = modrm_operand_len(slice, cursor)?;
        if cursor + operand_len != slice.len() {
            return None;
        }
        let modrm = slice[cursor];
        // Must be a memory store and not RIP-relative.
        if (modrm >> 6) == 3 || ((modrm >> 6) == 0 && (modrm & 7) == 5) {
            return None;
        }
        Some(((rex >> 2) & 1, (rex >> 1) & 1, rex & 1, &slice[cursor..]))
    }
    let Some((nt_r, nt_x, nt_b, nt_tail)) =
        parse_legacy_store(&bytes[nt_start..nt_end], 0x66, 0xe7)
    else {
        return false;
    };
    let Some((un_r, un_x, un_b, un_tail)) =
        parse_legacy_store(&bytes[unaligned_start..], 0xf3, 0x7f)
    else {
        return false;
    };

    let mut vex_nt = Vec::with_capacity(10);
    push_vex_prefix(&mut vex_nt, 1, 1, false, false, nt_r, nt_x, nt_b, 0);
    vex_nt.push(0xe7);
    vex_nt.extend_from_slice(nt_tail);

    let mut vex_unaligned = Vec::with_capacity(10);
    push_vex_prefix(&mut vex_unaligned, 1, 2, false, false, un_r, un_x, un_b, 0);
    vex_unaligned.push(0x7f);
    vex_unaligned.extend_from_slice(un_tail);

    output_bytes.extend_from_slice(&bytes[..4]);
    output_bytes.extend_from_slice(&[0x75, (vex_nt.len() + 2) as u8]);
    output_bytes.extend_from_slice(&vex_nt);
    output_bytes.extend_from_slice(&[0xeb, vex_unaligned.len() as u8]);
    output_bytes.extend_from_slice(&vex_unaligned);
    true
}

/// Computes the byte length of the x86-64 ModRM + optional SIB + displacement
/// operand starting at `bytes[modrm_index]`.
fn modrm_operand_len(bytes: &[u8], modrm_index: usize) -> Option<usize> {
    let modrm = *bytes.get(modrm_index)?;
    let mode = modrm >> 6;
    let rm_low = modrm & 7;
    if mode == 3 {
        return Some(1);
    }
    let has_sib = rm_low == 4;
    let base_low = if has_sib {
        *bytes.get(modrm_index + 1)? & 7
    } else {
        rm_low
    };
    let disp_len = match mode {
        0 => {
            if base_low == 5 {
                4
            } else {
                0
            }
        }
        1 => 1,
        2 => 4,
        _ => return None,
    };
    let total = 1 + usize::from(has_sib) + disp_len;
    if modrm_index + total <= bytes.len() {
        Some(total)
    } else {
        None
    }
}

/// Promotes a single legacy non-VEX SSE/SSE2/SSSE3/SSE4.1 instruction to its
/// exact VEX-128 equivalent. Fails closed on any unrecognized form.
fn try_promote_single_legacy_sse(bytes: &[u8], output_bytes: &mut Vec<u8>) -> bool {
    let mut cursor = 0usize;
    let first = match bytes.first() {
        Some(&byte) => byte,
        None => return false,
    };
    // Already VEX or EVEX or non-SSE.
    if matches!(first, 0xc4 | 0xc5 | 0x62) {
        return false;
    }

    let prefix_pp = match first {
        0x66 => {
            cursor += 1;
            1u8
        }
        0xf3 => {
            cursor += 1;
            2u8
        }
        0xf2 => {
            cursor += 1;
            3u8
        }
        _ => 0u8,
    };

    let mut rex = 0u8;
    if let Some(&candidate) = bytes.get(cursor)
        && (candidate & 0xf0) == 0x40
    {
        rex = candidate;
        cursor += 1;
    }

    if bytes.get(cursor) != Some(&0x0f) {
        return false;
    }
    cursor += 1;

    let mut map_select = 1u8;
    let opcode = match bytes.get(cursor) {
        Some(&0x38) => {
            map_select = 2;
            cursor += 1;
            match bytes.get(cursor) {
                Some(&op) => {
                    cursor += 1;
                    op
                }
                None => return false,
            }
        }
        Some(&op) => {
            cursor += 1;
            op
        }
        None => return false,
    };

    let modrm_index = cursor;
    let Some(operand_len) = modrm_operand_len(bytes, modrm_index) else {
        return false;
    };
    let modrm = bytes[modrm_index];
    let mode = modrm >> 6;
    let register_low = (modrm >> 3) & 7;
    let rm_low = modrm & 7;
    // Do not change the encoding length of RIP-relative memory operands
    // (`mod == 0 && rm_low == 5`); shifting the next instruction's RIP would
    // silently break the encoded 32-bit displacement.
    if mode == 0 && rm_low == 5 {
        return false;
    }
    let register_high = (rex >> 2) & 1;
    let index_high = (rex >> 1) & 1;
    let rm_high = rex & 1;
    let rex_w = (rex & 0x08) != 0;
    let full_register = register_low | (register_high << 3);
    let full_rm = rm_low | (rm_high << 3);
    let trailing_start = modrm_index + operand_len;
    let trailing_len = bytes.len().saturating_sub(trailing_start);

    // Determine exact VEX `vvvv`, `W`, and expected immediate length.
    let (vvvv, vex_w, expected_imm_len) = match (map_select, prefix_pp, opcode) {
        // Register scalar arithmetic preserves the upper lanes of the original destination.
        (1, 2 | 3, 0x51 | 0x58..=0x5a | 0x5c..=0x5f) if !rex_w && mode == 3 => {
            (full_register, false, 0)
        }
        // MOVAPS and UCOMIS{S,D} reserve the VEX source field.
        (1, 0, 0x28) | (1, 0 | 1, 0x2e) if !rex_w && mode == 3 => (0, false, 0),
        // `movups` load/store/reg-reg (`0f 10/11`, pp=0)
        (1, 0, 0x10 | 0x11) if !rex_w => (0u8, false, 0usize),
        // `movss` / `movsd` memory load/store (`f3/f2 0f 10/11`, mod != 3)
        (1, 2 | 3, 0x10 | 0x11) if !rex_w && mode != 3 => (0u8, false, 0usize),
        // `movss` / `movsd` reg-reg load (`f3/f2 0f 10`, mod == 3): preserve upper bits via vvvv=dst
        (1, 2 | 3, 0x10) if !rex_w && mode == 3 => (full_register, false, 0usize),
        // `movdqu` (`f3 0f 6f/7f`) and `movdqa` (`66 0f 6f/7f`)
        (1, 1 | 2, 0x6f | 0x7f) if !rex_w => (0u8, false, 0usize),
        // `movq xmm, xmm/m64` (`f3 0f 7e`) and `movq xmm/m64, xmm` (`66 0f d6`)
        (1, 2, 0x7e) | (1, 1, 0xd6) if !rex_w => (0u8, false, 0usize),
        // `movd`/`movq` GPR <-> XMM (`66 [REX.W] 0f 6e/7e`)
        (1, 1, 0x6e | 0x7e) => (0u8, rex_w, 0usize),
        // `pshufd` / `pshuflw` / `pshufhw` (`66/f2/f3 0f 70 /r imm8`)
        (1, 1..=3, 0x70) if !rex_w => (0u8, false, 1usize),
        // Immediate shifts (`66 0f 71/72/73 /ext rm imm8`, mod == 3): dst is encoded in vvvv.
        // ModRM.reg holds the opcode extension, so REX.R (`reg_high`) must be 0.
        (1, 1, 0x71)
            if !rex_w && register_high == 0 && mode == 3 && matches!(register_low, 2 | 4 | 6) =>
        {
            (full_rm, false, 1usize)
        }
        (1, 1, 0x72)
            if !rex_w && register_high == 0 && mode == 3 && matches!(register_low, 2 | 4 | 6) =>
        {
            (full_rm, false, 1usize)
        }
        (1, 1, 0x73)
            if !rex_w
                && register_high == 0
                && mode == 3
                && matches!(register_low, 2 | 3 | 6 | 7) =>
        {
            (full_rm, false, 1usize)
        }
        // Register or memory count. The original destination is the data input.
        (1, 1, 0xd1..=0xd3 | 0xe1 | 0xe2 | 0xf1..=0xf3) if !rex_w => (full_register, false, 0usize),
        // Destructive 2-operand packed float ops (`0f 54..5c`, pp=0)
        (1, 0, 0x54 | 0x55 | 0x56 | 0x57 | 0x58 | 0x59 | 0x5c) if !rex_w => {
            (full_register, false, 0usize)
        }
        // Destructive 2-operand packed integer SSE2 ops (`66 0f ...`)
        (
            1,
            1,
            0x60 | 0x61 | 0x62 | 0x6c | 0x6d | 0xd4 | 0xd5 | 0xda | 0xdb | 0xde | 0xdf | 0xea
            | 0xeb | 0xee | 0xef | 0xf6 | 0xf8 | 0xf9 | 0xfa | 0xfb | 0xfc | 0xfd | 0xfe,
        ) if !rex_w => (full_register, false, 0usize),
        // Unary SSSE3/SSE4.1 `0f 38` ops (`pabsw`, `pabsd`, `pmovzxbw`, `pmovzxbd`, `pmovsxwd`)
        (2, 1, 0x1d | 0x1e | 0x23 | 0x30 | 0x31) if !rex_w => (0u8, false, 0usize),
        // Binary SSE4.1 `0f 38` ops (`pminsd`, `pminuw`, `pminud`, `pmaxsd`, `pmaxuw`, `pmaxud`, `pmulld`)
        (2, 1, 0x39 | 0x3a | 0x3b | 0x3d | 0x3e | 0x3f | 0x40) if !rex_w => {
            (full_register, false, 0usize)
        }
        _ => return false,
    };

    if trailing_len != expected_imm_len {
        return false;
    }

    push_vex_prefix(
        output_bytes,
        map_select,
        prefix_pp,
        false,
        vex_w,
        register_high,
        index_high,
        rm_high,
        vvvv,
    );
    output_bytes.push(opcode);
    output_bytes.extend_from_slice(&bytes[modrm_index..]);
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::post_alloc_opt::tests::make_row;
    use machine_code::{
        FunctionFragment, FunctionFragmentBlockSpan, FunctionFragmentControlProvenance,
    };
    use selected_instructions::SelectedBlockId;
    use semantic_vocabulary::MachineId;

    fn make_fragment(blocks: Vec<Vec<Vec<u8>>>) -> FunctionFragment {
        let mut out_blocks = Vec::with_capacity(blocks.len());
        let mut flat_bytes = Vec::new();
        let mut next_instruction = 0u32;
        for (block_index, instructions) in blocks.into_iter().enumerate() {
            let block_start = flat_bytes.len() as u64;
            let mut rows = Vec::with_capacity(instructions.len());
            for bytes in instructions {
                let offset = flat_bytes.len() as u64;
                flat_bytes.extend_from_slice(&bytes);
                rows.push(make_row(
                    next_instruction,
                    offset,
                    bytes,
                    FunctionFragmentControlProvenance::None,
                ));
                next_instruction += 1;
            }
            let block_byte_count = flat_bytes.len() as u64 - block_start;
            out_blocks.push(FunctionFragmentBlockSpan {
                block: SelectedBlockId(block_index as u32),
                offset: block_start,
                byte_count: block_byte_count,
                instructions: rows,
            });
        }
        let byte_count = flat_bytes.len() as u64;
        FunctionFragment {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            byte_count,
            bytes: flat_bytes,
            blocks: out_blocks,
        }
    }

    #[test]
    fn scalar_float_promotion_requires_avx() {
        let mut fragment = make_fragment(vec![vec![
            vec![0xf2, 0x45, 0x0f, 0x59, 0xd1], // mulsd xmm10, xmm9
            vec![0x66, 0x41, 0x0f, 0x2e, 0xc0], // ucomisd xmm0, xmm8
            vec![0x0f, 0x28, 0xc1],             // movaps xmm0, xmm1
        ]]);
        let successors = SuccessorGraph::from_edges(&[&[]]);
        assert!(!promote_legacy_sse_to_vex(
            &mut fragment,
            &successors,
            None,
            false
        ));
        assert!(promote_legacy_sse_to_vex(
            &mut fragment,
            &successors,
            None,
            true
        ));
        let rows = &fragment.blocks[0].instructions;
        assert_eq!(rows[0].bytes, [0xc4, 0x41, 0x2b, 0x59, 0xd1]);
        assert_eq!(rows[1].bytes, [0xc4, 0xc1, 0x79, 0x2e, 0xc0]);
        assert_eq!(rows[2].bytes, [0xc5, 0xf8, 0x28, 0xc1]);
    }

    #[test]
    fn avx2_eliminates_copies_and_legacy_packed_shifts() {
        let mut rows = vec![vec![0xc5, 0xfd, 0xfd, 0xc1]];
        let mut expected = rows.clone();
        for (opcode, extensions) in [
            (0x71, &[2, 4, 6][..]),
            (0x72, &[2, 4, 6]),
            (0x73, &[2, 3, 6, 7]),
        ] {
            for extension in extensions {
                // movdqa xmm13,xmm9 followed by an in-place shift of xmm13.
                rows.push(vec![
                    0x66,
                    0x45,
                    0x0f,
                    0x6f,
                    0xe9,
                    0x66,
                    0x41,
                    0x0f,
                    opcode,
                    0xc5 | (extension << 3),
                    7,
                ]);
                expected.push(vec![0xc4, 0xc1, 0x11, opcode, 0xc1 | (extension << 3), 7]);
            }
        }
        for opcode in [0xd1, 0xd2, 0xd3, 0xe1, 0xe2, 0xf1, 0xf2, 0xf3] {
            rows.push(vec![0x66, 0x0f, opcode, 0xd1]);
            expected.push(vec![0xc5, 0xe9, opcode, 0xd1]);
            rows.push(vec![0x66, 0x0f, 0x6f, 0xd3, 0x66, 0x0f, opcode, 0xd1]);
            expected.push(vec![0xc5, 0xe1, opcode, 0xd1]);
        }
        let mut fragment = make_fragment(vec![rows]);
        let successors = SuccessorGraph::from_edges(&[&[]]);
        assert!(promote_legacy_sse_to_vex(
            &mut fragment,
            &successors,
            None,
            false
        ));
        for (row, bytes) in fragment.blocks[0].instructions.iter().zip(expected) {
            assert_eq!(row.bytes, bytes);
        }
    }

    #[test]
    fn copied_shift_requires_avx_and_matching_registers() {
        let bytes = vec![0x66, 0x0f, 0x6f, 0xd1, 0x66, 0x0f, 0x72, 0xf2, 7];
        let mut fragment = make_fragment(vec![vec![bytes.clone()]]);
        let successors = SuccessorGraph::from_edges(&[&[]]);
        assert!(!promote_legacy_sse_to_vex(
            &mut fragment,
            &successors,
            None,
            false
        ));
        assert_eq!(fragment.blocks[0].instructions[0].bytes, bytes);
        let mut mismatched = bytes;
        mismatched[7] = 0xf3;
        assert!(!try_promote_copied_shift(&mismatched, &mut Vec::new()));
        assert!(promote_legacy_sse_to_vex(
            &mut fragment,
            &successors,
            None,
            true
        ));
        assert_eq!(
            fragment.blocks[0].instructions[0].bytes,
            [0xc5, 0xe9, 0x72, 0xf1, 7]
        );
    }

    #[test]
    fn promotes_legacy_broadcast_gpr_to_avx2_vpbroadcast_all_widths() {
        // 1-byte: movq xmm0, rax; punpcklbw xmm0, xmm0; punpcklwd xmm0, xmm0; pshufd xmm0, xmm0, 0
        let splat_u8 = vec![
            0x66, 0x48, 0x0f, 0x6e, 0xc0, // movq xmm0, rax
            0x66, 0x0f, 0x60, 0xc0, // punpcklbw xmm0, xmm0
            0x66, 0x0f, 0x61, 0xc0, // punpcklwd xmm0, xmm0
            0x66, 0x0f, 0x70, 0xc0, 0x00, // pshufd xmm0, xmm0, 0
        ];
        // 2-byte high regs: movq xmm15, r12; punpcklwd xmm15, xmm15; pshufd xmm15, xmm15, 0
        let splat_i16_hi = vec![
            0x66, 0x4d, 0x0f, 0x6e, 0xfc, // movq xmm15, r12
            0x66, 0x45, 0x0f, 0x61, 0xff, // punpcklwd xmm15, xmm15
            0x66, 0x45, 0x0f, 0x70, 0xff, 0x00, // pshufd xmm15, xmm15, 0
        ];
        // 4-byte: movq xmm2, rcx; pshufd xmm2, xmm2, 0
        let splat_i32 = vec![
            0x66, 0x48, 0x0f, 0x6e, 0xd1, // movq xmm2, rcx
            0x66, 0x0f, 0x70, 0xd2, 0x00, // pshufd xmm2, xmm2, 0
        ];
        // 8-byte: movq xmm3, rdx; punpcklqdq xmm3, xmm3
        let splat_i64 = vec![
            0x66, 0x48, 0x0f, 0x6e, 0xda, // movq xmm3, rdx
            0x66, 0x0f, 0x6c, 0xdb, // punpcklqdq xmm3, xmm3
        ];
        // AVX2 anchor: vpaddw ymm0, ymm0, ymm1 (c5 fd fd c1)
        let avx2_anchor = vec![0xc5, 0xfd, 0xfd, 0xc1];

        let mut fragment = make_fragment(vec![vec![
            avx2_anchor,
            splat_u8,
            splat_i16_hi,
            splat_i32,
            splat_i64,
        ]]);
        let successors = SuccessorGraph::from_edges(&[&[]]);
        assert!(promote_legacy_sse_to_vex(
            &mut fragment,
            &successors,
            None,
            false
        ));

        // 1-byte: vmovd xmm0, eax (c5 f9 6e c0) + vpbroadcastb xmm0, xmm0 (c4 e2 79 78 c0)
        assert_eq!(
            fragment.blocks[0].instructions[1].bytes,
            vec![0xc5, 0xf9, 0x6e, 0xc0, 0xc4, 0xe2, 0x79, 0x78, 0xc0]
        );
        // 2-byte hi: vmovd xmm15, r12d (c4 41 79 6e fc) + vpbroadcastw xmm15, xmm15 (c4 42 79 79 ff)
        assert_eq!(
            fragment.blocks[0].instructions[2].bytes,
            vec![0xc4, 0x41, 0x79, 0x6e, 0xfc, 0xc4, 0x42, 0x79, 0x79, 0xff]
        );
        // 4-byte: vmovd xmm2, ecx (c5 f9 6e d1) + vpbroadcastd xmm2, xmm2 (c4 e2 79 58 d2)
        assert_eq!(
            fragment.blocks[0].instructions[3].bytes,
            vec![0xc5, 0xf9, 0x6e, 0xd1, 0xc4, 0xe2, 0x79, 0x58, 0xd2]
        );
        // 8-byte: vmovq xmm3, rdx (c4 e1 f9 6e da) + vpbroadcastq xmm3, xmm3 (c4 e2 79 59 db)
        assert_eq!(
            fragment.blocks[0].instructions[4].bytes,
            vec![0xc4, 0xe1, 0xf9, 0x6e, 0xda, 0xc4, 0xe2, 0x79, 0x59, 0xdb]
        );
    }

    #[test]
    fn evex_only_block_establishes_avx_for_legacy_promotion() {
        let anchor = vec![0x62, 0x81, 0x74, 0x40, 0x58, 0xc7];
        assert_eq!(classify_vex_vector_prefix(&anchor), (true, false));
        for invalid in [
            &anchor[..5],
            &[0x62, 0x81, 0x74, 0x41, 0x58, 0xc7],
            &[0x62, 0x81, 0x74, 0x50, 0x58, 0xc7],
            &[0x62, 0x81, 0x74, 0x40, 0xff, 0xc7],
        ] {
            assert_eq!(classify_vex_vector_prefix(invalid), (false, false));
        }
        let mut fragment = make_fragment(vec![vec![anchor.clone(), vec![0xf3, 0x0f, 0x6f, 0x1f]]]);
        assert!(promote_legacy_sse_to_vex(
            &mut fragment,
            &SuccessorGraph::from_edges(&[&[]]),
            None,
            false
        ));
        assert_eq!(fragment.blocks[0].instructions[0].bytes, anchor);
        assert_eq!(
            fragment.blocks[0].instructions[1].bytes,
            [0xc5, 0xfa, 0x6f, 0x1f]
        );
    }

    #[test]
    fn promotes_legacy_sse_transfers_and_ops_in_avx_block() {
        // AVX1 anchor: vaddps ymm0, ymm0, ymm1 (c5 fc 58 c1)
        let avx1_anchor = vec![0xc5, 0xfc, 0x58, 0xc1];
        let movdqu_load = vec![0xf3, 0x0f, 0x6f, 0x1f]; // movdqu xmm3, [rdi]
        let movdqu_load_hi = vec![0xf3, 0x45, 0x0f, 0x6f, 0x45, 0x00]; // movdqu xmm8, [r13+0]
        let movups_spill = vec![0x0f, 0x11, 0x74, 0x24, 0x10]; // movups [rsp+16], xmm6
        let movdqa_copy = vec![0x66, 0x0f, 0x6f, 0xc8]; // movdqa xmm1, xmm0
        let pxor_zero = vec![0x66, 0x0f, 0xef, 0xc0]; // pxor xmm0, xmm0
        let pshufd_splat = vec![0x66, 0x0f, 0x70, 0xdb, 0x00]; // pshufd xmm3, xmm3, 0

        let mut fragment = make_fragment(vec![vec![
            avx1_anchor,
            movdqu_load,
            movdqu_load_hi,
            movups_spill,
            movdqa_copy,
            pxor_zero,
            pshufd_splat,
        ]]);
        let successors = SuccessorGraph::from_edges(&[&[]]);
        assert!(promote_legacy_sse_to_vex(
            &mut fragment,
            &successors,
            None,
            false
        ));

        assert_eq!(
            fragment.blocks[0].instructions[1].bytes,
            vec![0xc5, 0xfa, 0x6f, 0x1f] // vmovdqu xmm3, [rdi]
        );
        assert_eq!(
            fragment.blocks[0].instructions[2].bytes,
            vec![0xc4, 0x41, 0x7a, 0x6f, 0x45, 0x00] // vmovdqu xmm8, [r13+0]
        );
        assert_eq!(
            fragment.blocks[0].instructions[3].bytes,
            vec![0xc5, 0xf8, 0x11, 0x74, 0x24, 0x10] // vmovups [rsp+16], xmm6
        );
        assert_eq!(
            fragment.blocks[0].instructions[4].bytes,
            vec![0xc5, 0xf9, 0x6f, 0xc8] // vmovdqa xmm1, xmm0
        );
        assert_eq!(
            fragment.blocks[0].instructions[5].bytes,
            vec![0xc5, 0xf9, 0xef, 0xc0] // vpxor xmm0, xmm0, xmm0
        );
        assert_eq!(
            fragment.blocks[0].instructions[6].bytes,
            vec![0xc5, 0xf9, 0x70, 0xdb, 0x00] // vpshufd xmm3, xmm3, 0
        );
    }

    #[test]
    fn runtime_dispatch_diamond_leaves_sse_branch_and_merge_untouched() {
        // Block 0 (entry) -> Block 1 (AVX2), Block 2 (SSE2) -> Block 3 (merge/return)
        let movdqu = vec![0xf3, 0x0f, 0x6f, 0x1f];
        let avx2_op = vec![0xc5, 0xfd, 0xfd, 0xc1];
        let nop = vec![0x90];
        let mut fragment = make_fragment(vec![
            vec![nop.clone()],
            vec![avx2_op, movdqu.clone()],
            vec![movdqu.clone()],
            vec![movdqu.clone()],
        ]);
        let successors = SuccessorGraph::from_edges(&[&[1, 2], &[3], &[3], &[]]);
        assert!(promote_legacy_sse_to_vex(
            &mut fragment,
            &successors,
            None,
            false
        ));

        // Block 1 (AVX2) promoted to vmovdqu.
        assert_eq!(
            fragment.blocks[1].instructions[1].bytes,
            vec![0xc5, 0xfa, 0x6f, 0x1f]
        );
        // Block 2 (SSE2 fallback) and Block 3 (merge) MUST remain legacy movdqu.
        assert_eq!(fragment.blocks[2].instructions[0].bytes, movdqu);
        assert_eq!(fragment.blocks[3].instructions[0].bytes, movdqu);
    }

    #[test]
    fn bmi2_alone_does_not_trigger_avx_promotion() {
        // shlx rax, rcx, rdx: c4 e2 e9 f7 c1 (map=2, L=0, op=0xf7)
        let shlx = vec![0xc4, 0xe2, 0xe9, 0xf7, 0xc1];
        let movdqu = vec![0xf3, 0x0f, 0x6f, 0x1f];
        let mut fragment = make_fragment(vec![vec![shlx, movdqu.clone()]]);
        let successors = SuccessorGraph::from_edges(&[&[]]);
        assert!(!promote_legacy_sse_to_vex(
            &mut fragment,
            &successors,
            None,
            false
        ));
        assert_eq!(fragment.blocks[0].instructions[1].bytes, movdqu);
    }

    #[test]
    fn avx1_256bit_and_fma3_anchors_do_not_trigger_avx2_vpbroadcast() {
        let splat_i32 = vec![
            0x66, 0x48, 0x0f, 0x6e, 0xd1, // movq xmm2, rcx
            0x66, 0x0f, 0x70, 0xd2, 0x00, // pshufd xmm2, xmm2, 0
        ];
        // Expected AVX1 VEX-128 promotion: vmovq xmm2, rcx + vpshufd xmm2, xmm2, 0
        let expected_avx1_splat = vec![
            0xc4, 0xe1, 0xf9, 0x6e, 0xd1, // vmovq xmm2, rcx
            0xc5, 0xf9, 0x70, 0xd2, 0x00, // vpshufd xmm2, xmm2, 0
        ];

        let avx1_only_anchors: &[(&str, Vec<u8>)] = &[
            (
                "vmovdqa ymm0, ymm1 (2-byte VEX)",
                vec![0xc5, 0xfd, 0x6f, 0xc1],
            ),
            (
                "vmovdqa ymm0, [r8] (3-byte VEX)",
                vec![0xc4, 0xc1, 0x7d, 0x6f, 0x00],
            ),
            ("vmovntdq [rdi], ymm0", vec![0xc5, 0xfd, 0xe7, 0x07]),
            ("vcvttpd2dq xmm0, ymm1", vec![0xc5, 0xfd, 0xe6, 0xc1]),
            ("vptest ymm0, ymm1", vec![0xc4, 0xe2, 0x7d, 0x17, 0xc1]),
            (
                "vbroadcastf128 ymm0, [rdi]",
                vec![0xc4, 0xe2, 0x7d, 0x1a, 0x07],
            ),
            (
                "vbroadcastss ymm0, [rdi] (mem)",
                vec![0xc4, 0xe2, 0x7d, 0x18, 0x07],
            ),
            (
                "vbroadcastsd ymm0, [rdi] (mem)",
                vec![0xc4, 0xe2, 0x7d, 0x19, 0x07],
            ),
            (
                "vfmadd213pd ymm0, ymm1, ymm2",
                vec![0xc4, 0xe2, 0xf5, 0xa8, 0xc2],
            ),
        ];

        for (label, anchor) in avx1_only_anchors {
            assert_eq!(
                classify_vex_vector_prefix(anchor),
                (true, false),
                "anchor `{label}` must classify as AVX1-only"
            );
            let mut fragment = make_fragment(vec![vec![anchor.clone(), splat_i32.clone()]]);
            let successors = SuccessorGraph::from_edges(&[&[]]);
            assert!(
                promote_legacy_sse_to_vex(&mut fragment, &successors, None, false),
                "anchor `{label}` should still promote to AVX1 VEX-128"
            );
            assert_eq!(
                fragment.blocks[0].instructions[1].bytes, expected_avx1_splat,
                "anchor `{label}` must NOT emit AVX2 vpbroadcastd"
            );
        }

        // Positive check: register-source `vbroadcastss ymm0, xmm1` (`mod == 3`) IS AVX2.
        let register_vbroadcastss = vec![0xc4, 0xe2, 0x7d, 0x18, 0xc1];
        assert_eq!(
            classify_vex_vector_prefix(&register_vbroadcastss),
            (true, true)
        );
        let mut fragment = make_fragment(vec![vec![register_vbroadcastss, splat_i32]]);
        let successors = SuccessorGraph::from_edges(&[&[]]);
        assert!(promote_legacy_sse_to_vex(
            &mut fragment,
            &successors,
            None,
            false
        ));
        assert_eq!(
            fragment.blocks[0].instructions[1].bytes,
            vec![0xc5, 0xf9, 0x6e, 0xd1, 0xc4, 0xe2, 0x79, 0x58, 0xd2]
        );
    }

    #[test]
    fn non_terminating_non_vex_loop_blocks_post_dominance_promotion() {
        // Block 0 (entry) -> {Block 1 (VEX -> exit), Block 2 (non-VEX self-loop 2 -> 2)}.
        // Execution along 0 -> 2 -> 2 -> ... never reaches Block 1, so neither Block 0
        // nor Block 2 is guaranteed to run on an AVX CPU.
        let movdqu = vec![0xf3, 0x0f, 0x6f, 0x1f];
        let avx2_op = vec![0xc5, 0xfd, 0xfd, 0xc1];
        let mut fragment = make_fragment(vec![
            vec![movdqu.clone()],
            vec![avx2_op, movdqu.clone()],
            vec![movdqu.clone()],
        ]);
        let successors = SuccessorGraph::from_edges(&[&[1, 2], &[], &[2]]);
        assert!(promote_legacy_sse_to_vex(
            &mut fragment,
            &successors,
            None,
            false
        ));

        assert_eq!(fragment.blocks[0].instructions[0].bytes, movdqu);
        assert_eq!(
            fragment.blocks[1].instructions[1].bytes,
            vec![0xc5, 0xfa, 0x6f, 0x1f]
        );
        assert_eq!(fragment.blocks[2].instructions[0].bytes, movdqu);
    }

    #[test]
    fn true_post_dominating_vex_block_still_promotes_predecessors() {
        // Block 0 (entry) -> {Block 1 (VEX -> exit), Block 2 (2 -> 1)}.
        // Every path from 0 and 2 reaches Block 1 in at most 2 steps.
        let movdqu = vec![0xf3, 0x0f, 0x6f, 0x1f];
        let avx2_op = vec![0xc5, 0xfd, 0xfd, 0xc1];
        let mut fragment = make_fragment(vec![
            vec![movdqu.clone()],
            vec![avx2_op],
            vec![movdqu.clone()],
        ]);
        let successors = SuccessorGraph::from_edges(&[&[1, 2], &[], &[1]]);
        assert!(promote_legacy_sse_to_vex(
            &mut fragment,
            &successors,
            None,
            false
        ));

        let expected_vmovdqu = vec![0xc5, 0xfa, 0x6f, 0x1f];
        assert_eq!(fragment.blocks[0].instructions[0].bytes, expected_vmovdqu);
        assert_eq!(fragment.blocks[2].instructions[0].bytes, expected_vmovdqu);
    }

    #[test]
    fn rip_relative_sse_load_and_rex_r_immediate_shift_are_not_promoted() {
        let avx1_anchor = vec![0xc5, 0xfc, 0x58, 0xc1];
        // `movups xmm0, [rip + 0x10]` (`0f 10 05 10 00 00 00`, mod=0, rm=5)
        let rip_rel_movups = vec![0x0f, 0x10, 0x05, 0x10, 0x00, 0x00, 0x00];
        // `66 44 0f 72 f0 04`: malformed REX.R=1 on immediate shift (`pslld xmm0, 4`)
        let rex_r_shift = vec![0x66, 0x44, 0x0f, 0x72, 0xf0, 0x04];
        let mut fragment = make_fragment(vec![vec![
            avx1_anchor,
            rip_rel_movups.clone(),
            rex_r_shift.clone(),
        ]]);
        let successors = SuccessorGraph::from_edges(&[&[]]);
        assert!(!promote_legacy_sse_to_vex(
            &mut fragment,
            &successors,
            None,
            false
        ));
        assert_eq!(fragment.blocks[0].instructions[1].bytes, rip_rel_movups);
        assert_eq!(fragment.blocks[0].instructions[2].bytes, rex_r_shift);
    }

    #[test]
    fn streaming_store_128_promotes_both_arms_to_vex_with_updated_branch_offsets() {
        let avx1_anchor = vec![0xc5, 0xfc, 0x58, 0xc1];
        // Low regs (`rax`, `xmm0`, disp=0): 16B -> 16B (2-byte VEX for both arms)
        let low_legacy = vec![
            0x40, 0xf6, 0xc0, 0x0f, 0x75, 0x06, 0x66, 0x0f, 0xe7, 0x00, 0xeb, 0x04, 0xf3, 0x0f,
            0x7f, 0x00,
        ];
        // High regs (`r12`, `xmm15`, disp=256): 28B -> 28B (3-byte VEX for both arms)
        let high_legacy = vec![
            0x41, 0xf6, 0xc4, 0x0f, 0x75, 0x0c, 0x66, 0x45, 0x0f, 0xe7, 0xbc, 0x24, 0x00, 0x01,
            0x00, 0x00, 0xeb, 0x0a, 0xf3, 0x45, 0x0f, 0x7f, 0xbc, 0x24, 0x00, 0x01, 0x00, 0x00,
        ];
        // High XMM + low GPR (`rax`, `xmm8`, disp=0): legacy 18B -> VEX 16B (rel8 shrinks 7->6 and 5->4)
        let mixed_legacy = vec![
            0x40, 0xf6, 0xc0, 0x0f, 0x75, 0x07, 0x66, 0x44, 0x0f, 0xe7, 0x00, 0xeb, 0x05, 0xf3,
            0x44, 0x0f, 0x7f, 0x00,
        ];
        let mut fragment = make_fragment(vec![vec![
            avx1_anchor,
            low_legacy,
            high_legacy,
            mixed_legacy,
        ]]);
        let successors = SuccessorGraph::from_edges(&[&[]]);
        assert!(promote_legacy_sse_to_vex(
            &mut fragment,
            &successors,
            None,
            false
        ));
        assert_eq!(
            fragment.blocks[0].instructions[1].bytes,
            vec![
                0x40, 0xf6, 0xc0, 0x0f, 0x75, 0x06, 0xc5, 0xf9, 0xe7, 0x00, 0xeb, 0x04, 0xc5, 0xfa,
                0x7f, 0x00,
            ]
        );
        assert_eq!(
            fragment.blocks[0].instructions[2].bytes,
            vec![
                0x41, 0xf6, 0xc4, 0x0f, 0x75, 0x0c, 0xc4, 0x41, 0x79, 0xe7, 0xbc, 0x24, 0x00, 0x01,
                0x00, 0x00, 0xeb, 0x0a, 0xc4, 0x41, 0x7a, 0x7f, 0xbc, 0x24, 0x00, 0x01, 0x00, 0x00,
            ]
        );
        assert_eq!(
            fragment.blocks[0].instructions[3].bytes,
            vec![
                0x40, 0xf6, 0xc0, 0x0f, 0x75, 0x06, 0xc5, 0x79, 0xe7, 0x00, 0xeb, 0x04, 0xc5, 0x7a,
                0x7f, 0x00,
            ]
        );
    }

    #[test]
    fn disabled_avx_and_avx2_block_vex_promotion() {
        use std::sync::Arc;
        use target::{X86FeatureSet, X86TargetFeature as Feature};

        let base_contracts = || {
            SelectedProgramContracts::new(
                Default::default(),
                Some(target::TargetProfile::LinuxX64),
                Arc::from([]),
                target_vocabulary::publication::NativePublicationFacts::seal(
                    Vec::new(),
                    Default::default(),
                )
                .unwrap(),
                None,
            )
            .unwrap()
        };

        // 1. With Avx explicitly disabled, even entry_avx_proven=true and a VEX byte
        //    must fail closed and leave legacy SSE2 bytes untouched.
        let movdqu = vec![0xf3, 0x0f, 0x6f, 0x1f];
        let avx_anchor = vec![0xc5, 0xfc, 0x58, 0xc1];
        let mut fragment = make_fragment(vec![vec![avx_anchor, movdqu.clone()]]);
        let successors = SuccessorGraph::from_edges(&[&[]]);
        let avx_disabled =
            base_contracts().with_x86_disabled_features(X86FeatureSet::from_feature(Feature::Avx));
        assert!(
            !promote_legacy_sse_to_vex(&mut fragment, &successors, Some(&avx_disabled), true),
            "disabled AVX must suppress all VEX promotion"
        );
        assert_eq!(fragment.blocks[0].instructions[1].bytes, movdqu);

        // 2. With Avx guaranteed and Avx2 explicitly disabled, legacy splat promotes
        //    only to AVX1 VEX-128 (`vmovq` + `vpshufd`), never AVX2 `vpbroadcastd`.
        let splat_i32 = vec![
            0x66, 0x48, 0x0f, 0x6e, 0xd1, // movq xmm2, rcx
            0x66, 0x0f, 0x70, 0xd2, 0x00, // pshufd xmm2, xmm2, 0
        ];
        let mut avx2_disabled_fragment = make_fragment(vec![vec![splat_i32]]);
        let avx2_disabled = base_contracts()
            .with_x86_deployment_features(X86FeatureSet::from_feature(Feature::Avx))
            .with_x86_disabled_features(X86FeatureSet::from_feature(Feature::Avx2));
        assert!(promote_legacy_sse_to_vex(
            &mut avx2_disabled_fragment,
            &successors,
            Some(&avx2_disabled),
            false,
        ));
        assert_eq!(
            avx2_disabled_fragment.blocks[0].instructions[0].bytes,
            vec![0xc4, 0xe1, 0xf9, 0x6e, 0xd1, 0xc5, 0xf9, 0x70, 0xd2, 0x00],
            "disabled AVX2 must not emit AVX2 vpbroadcastd"
        );
    }
}
