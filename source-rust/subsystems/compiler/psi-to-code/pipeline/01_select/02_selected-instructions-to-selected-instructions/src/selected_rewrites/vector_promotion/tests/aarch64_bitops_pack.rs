// Unit tests for packed bitwise blend (`bsl`) and bit-clear (`bic`) peephole
// folding in `vectors/aarch64_bitops_pack.rs`, plus bit-level identity checks.

use super::*;
use SelectedInstructionKind as K;

fn fuse(ops: &[(K, [u32; 3])], multi_def: Option<u32>) -> SelectedInstruction {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::linux_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let packed = PackedRegKeys::from_keys(&keys, &env).unwrap();
    let mut instructions: Vec<_> = ops
        .iter()
        .enumerate()
        .map(|(i, (kind, regs))| {
            #[allow(clippy::wildcard_enum_match_arm)]
            // The fixture constructs only these three forms.
            let key = match kind {
                K::PackedBitXorU32x4Reg => packed.bit_xor_u32x4_reg.unwrap(),
                K::PackedBitAndU32x4Reg => packed.bit_and_u32x4_reg.unwrap(),
                K::PackedCmpEqU32x4Reg => packed.cmpeq_u32x4_reg.unwrap(),
                _ => unreachable!("unsupported test instruction"),
            };
            let row = env.constraint(key).unwrap();
            SelectedInstruction {
                id: SelectedInstructionId(i as u32),
                kind: *kind,
                constraint: key,
                operands: cleanup::make_operands(row, &regs.map(VirtualRegisterId)).into(),
                implicit_uses: row.implicit_uses.as_slice().into(),
                implicit_defs: row.implicit_defs.as_slice().into(),
                clobbers: row.clobbers.as_slice().into(),
                provenance: Default::default(),
            }
        })
        .collect();
    let store_key = keys.packed_store_128.unwrap();
    let store = env.constraint(store_key).unwrap();
    instructions.push(SelectedInstruction {
        id: SelectedInstructionId(3),
        kind: K::PackedStore128 { byte_offset: 0 },
        constraint: store_key,
        operands: cleanup::make_operands(store, &[VirtualRegisterId(6), VirtualRegisterId(5)])
            .into(),
        implicit_uses: store.implicit_uses.as_slice().into(),
        implicit_defs: store.implicit_defs.as_slice().into(),
        clobbers: store.clobbers.as_slice().into(),
        provenance: Default::default(),
    });
    let regs = (0..7)
        .map(|id| {
            let address = id == 6;
            VirtualRegister {
                id: VirtualRegisterId(id),
                class: store.operands[usize::from(!address)].class,
                scalar_type: if address {
                    i64_ty()
                } else {
                    packed_vector_scalar_type()
                },
                origin: if id < 3 || address {
                    VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(u64::from(id) + 1).unwrap(),
                        parameter_index: id.min(3) as usize,
                    }
                } else {
                    VirtualRegisterOrigin::InstructionResult {
                        source_value: ValueId::new(u64::from(id) + 1).unwrap(),
                        instruction: SelectedInstructionId(id - 3),
                    }
                },
                definition_site: None,
                entry_fixed_view: None,
            }
        })
        .collect();
    let mut function = base_function(
        vec![],
        regs,
        instructions,
        SelectedInstructionId(4),
        keys.return_unit,
    );
    let changed =
        cleanup::fuse_packed_reg_ops(&mut function, &env, &packed, |v| Some(v.0) == multi_def);
    if changed {
        cleanup::dce_and_copy_prop(
            &mut function,
            &SlotMap::new(),
            &FlatSet::new(),
            &FlatMap::new(),
            |v| Some(v.0) == multi_def,
            |_| false,
        );
        assert_eq!(
            function.blocks[0].instructions.len(),
            2,
            "one bitwise operation and one store"
        );
    }
    let instructions = &function.blocks[0].instructions;
    instructions[instructions.len() - 2].clone()
}

#[test]
fn xor_blend_preserves_operand_roles_for_every_commutation() {
    for order in 0_u8..8 {
        let pair = |bit, a, b, dst| {
            if order & (1_u8 << bit) == 0_u8 {
                [a, b, dst]
            } else {
                [b, a, dst]
            }
        };
        let ops = [
            (K::PackedBitXorU32x4Reg, pair(0, 0, 1, 3)),
            (K::PackedBitAndU32x4Reg, pair(1, 3, 2, 4)),
            (K::PackedBitXorU32x4Reg, pair(2, 1, 4, 5)),
        ];
        let selected = fuse(&ops, None);
        assert_eq!(selected.kind, K::PackedBitSelectI16x8Reg);
        assert_eq!(
            selected
                .operands
                .iter()
                .map(|v| v.virtual_register.0)
                .collect::<Vec<_>>(),
            [2, 0, 1, 5]
        );
        assert_eq!(fuse(&ops, Some(1)).kind, K::PackedBitXorU32x4Reg);
    }
}

#[test]
fn packed_clear_requires_all_one_bits() {
    let mut ops = [
        (K::PackedCmpEqU32x4Reg, [0, 0, 3]),
        (K::PackedBitXorU32x4Reg, [1, 3, 4]),
        (K::PackedBitAndU32x4Reg, [4, 2, 5]),
    ];
    let selected = fuse(&ops, None);
    assert_eq!(selected.kind, K::PackedBitAndNotI16x8Reg);
    assert_eq!(
        selected
            .operands
            .iter()
            .map(|v| v.virtual_register.0)
            .collect::<Vec<_>>(),
        [1, 2, 5]
    );
    ops[0].1[1] = 1;
    assert_eq!(fuse(&ops, None).kind, K::PackedBitAndU32x4Reg);
}

#[test]
fn packed_boolean_identities_hold_bit_by_bit() {
    // Each output bit depends only on the corresponding input bits. 0 and
    // MAX exhaust their truth table; the other vectors exercise mixed lanes.
    let mut words = vec![0, 1, u128::MAX, u128::from(u64::MAX), 1 << 63, 1 << 127];
    for shift in [0, 1, 31, 32, 63] {
        words.push((1_u128 << shift) | (1_u128 << (64 + shift)));
    }
    for &a in &words {
        for &b in &words {
            assert_eq!(a & (b ^ u128::MAX), a & !b);
            for &mask in &words {
                assert_eq!(b ^ ((a ^ b) & mask), (a & mask) | (b & !mask));
            }
        }
    }
}

#[test]
fn complementary_shifts_permute_every_input_bit_at_both_widths() {
    // Test each basis bit: both sides are bit permutations, so this covers
    // every word by OR-composition. Zero rotation uses wrapping shift counts.
    for x in (0..64)
        .map(|i| 1_u64 << i)
        .chain([0, 1, u64::MAX, i64::MIN as u64])
    {
        for k in 0..64 {
            assert_eq!(
                x.wrapping_shr(k) | x.wrapping_shl(64 - k),
                x.rotate_right(k)
            );
            assert_eq!(x.wrapping_shl(k) | x.wrapping_shr(64 - k), x.rotate_left(k));
        }
        let w = x as u32;
        for k in 0..32 {
            assert_eq!(
                w.wrapping_shr(k) | w.wrapping_shl(32 - k),
                w.rotate_right(k)
            );
            assert_eq!(w.wrapping_shl(k) | w.wrapping_shr(32 - k), w.rotate_left(k));
        }
    }
}
