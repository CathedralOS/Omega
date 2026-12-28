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

#[test]
fn folds_movslq_pair_cmp_for_signed_eq_and_preserves_unsigned_or_live_outputs() {
    let movslq_ecx_rcx = [0x48u8, 0x63, 0xc9];
    let movslq_edx_rdx = [0x48u8, 0x63, 0xd2];
    let cmp_rcx_rdx = [0x48u8, 0x39, 0xca];
    let cmp_ecx_edx = [0x39u8, 0xca];
    let sete_al = [0x0fu8, 0x94, 0xc0];
    let jge_short = [0x7du8, 0x10];
    let jae_short = [0x73u8, 0x10];
    let js_short = [0x78u8, 0x10];

    let run = |insns: &[&[u8]],
               flags_dead_at_end: bool,
               live_gpr_at_end: u16,
               branch: Option<&[u8]>|
     -> Vec<Vec<u8>> {
        let mut rows: Vec<_> = insns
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
        optimize_with_branch(&mut rows, flags_dead_at_end, live_gpr_at_end, branch);
        rows.into_iter().map(|row| row.bytes.to_vec()).collect()
    };

    // Positive 1: signed jge final_branch with flags_dead_at_end=false and both rcx/rdx dead.
    let positive = run(
        &[&movslq_ecx_rcx, &movslq_edx_rdx, &cmp_rcx_rdx],
        false,
        0,
        Some(&jge_short),
    );
    assert!(positive[0].is_empty());
    assert!(positive[1].is_empty());
    assert_eq!(positive[2], cmp_ecx_edx);

    // Positive 2: in-region sete followed by flags_dead_at_end=true.
    let in_region = run(
        &[&movslq_ecx_rcx, &movslq_edx_rdx, &cmp_rcx_rdx, &sete_al],
        true,
        0,
        None,
    );
    assert!(in_region[0].is_empty());
    assert!(in_region[1].is_empty());
    assert_eq!(in_region[2], cmp_ecx_edx);

    // Negative 1: unsigned jae branch must not fold.
    let unsigned = run(
        &[&movslq_ecx_rcx, &movslq_edx_rdx, &cmp_rcx_rdx],
        false,
        0,
        Some(&jae_short),
    );
    assert_eq!(unsigned[0], movslq_ecx_rcx);
    assert_eq!(unsigned[1], movslq_edx_rdx);
    assert_eq!(unsigned[2], cmp_rcx_rdx);

    // Negative 2: live 64-bit output (rcx live at end) must not fold.
    let live_output = run(
        &[&movslq_ecx_rcx, &movslq_edx_rdx, &cmp_rcx_rdx],
        false,
        1 << 1,
        Some(&jge_short),
    );
    assert_eq!(live_output[0], movslq_ecx_rcx);
    assert_eq!(live_output[1], movslq_edx_rdx);
    assert_eq!(live_output[2], cmp_rcx_rdx);

    // Negative 3: flags live out with no final_branch must not fold.
    let flags_escape = run(
        &[&movslq_ecx_rcx, &movslq_edx_rdx, &cmp_rcx_rdx, &sete_al],
        false,
        0,
        None,
    );
    assert_eq!(flags_escape[0], movslq_ecx_rcx);
    assert_eq!(flags_escape[1], movslq_edx_rdx);
    assert_eq!(flags_escape[2], cmp_rcx_rdx);

    // Negative 4: in-region sete followed by SF-sensitive final branch js must not fold.
    let later_sf = run(
        &[&movslq_ecx_rcx, &movslq_edx_rdx, &cmp_rcx_rdx, &sete_al],
        false,
        0,
        Some(&js_short),
    );
    assert_eq!(later_sf[0], movslq_ecx_rcx);
    assert_eq!(later_sf[1], movslq_edx_rdx);
    assert_eq!(later_sf[2], cmp_rcx_rdx);

    // Positive 3: interleaved independent load between the two movslq instructions
    // (mirrors bubble_sort pre-scheduler sequence) with signed jl; jmp final_branch.
    let mov_ecx_mem = [0x8bu8, 0x4b, 0x30];
    let mov_edx_mem = [0x8bu8, 0x53, 0x34];
    let jl_jmp_branch = [0x7cu8, 0x05, 0xe9, 0x1c, 0x00, 0x00, 0x00];
    let interleaved = run(
        &[
            &mov_ecx_mem,
            &movslq_ecx_rcx,
            &mov_edx_mem,
            &movslq_edx_rdx,
            &cmp_rcx_rdx,
        ],
        false,
        0,
        Some(&jl_jmp_branch),
    );
    assert!(interleaved[1].is_empty());
    assert!(interleaved[3].is_empty());
    assert!(
        interleaved[4] == cmp_ecx_edx
            || (interleaved[2].is_empty() && interleaved[4] == [0x39u8, 0x4b, 0x34])
            || (interleaved[2].is_empty() && interleaved[4] == [0x3bu8, 0x4b, 0x34]),
        "unexpected interleaved cmp rewrite: {interleaved:?}"
    );

    // Negative 5: intervening read of rcx between movslq and cmp must not fold.
    let add_rcx_rax = [0x48u8, 0x01, 0xc8];
    let intervening_read = run(
        &[
            &mov_ecx_mem,
            &movslq_ecx_rcx,
            &add_rcx_rax,
            &mov_edx_mem,
            &movslq_edx_rdx,
            &cmp_rcx_rdx,
        ],
        false,
        0,
        Some(&jl_jmp_branch),
    );
    assert_eq!(intervening_read[1], movslq_ecx_rcx);
    assert_eq!(intervening_read[4], movslq_edx_rdx);
    assert_eq!(intervening_read[5], cmp_rcx_rdx);
}
