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
