// Unit tests verifying `peephole::compact_body` and `DenseSwitch` code-size reductions while preserving traps and Wasm validation.

use super::cfg::*;
use super::codec::ValType;
use super::codec::{
    BlockType, DefinedFunction, FuncType,
    Instruction::{self, *},
    ValType::I32,
    WasmModule,
};
use super::peephole::{compact_body, optimize_function_locals};
use super::validate::{ValidationContract, validate_wasm_binary};

fn encoded_size(body: &[Instruction], locals: usize) -> usize {
    let mut module = WasmModule::default();
    let type_idx = module.intern_type(FuncType {
        params: vec![I32],
        results: vec![],
    });
    module.functions.push(DefinedFunction {
        type_idx,
        name: None,
        locals: vec![I32; locals],
        body: body.to_vec(),
    });
    let bytes = module.encode();
    validate_wasm_binary(
        &bytes,
        &ValidationContract {
            expect_memory64: false,
            expected_imports: Vec::new(),
        },
    )
    .expect("compact function must validate");
    bytes.len()
}

#[test]
fn folds_multibyte_locals_and_discarded_values() {
    let mut body = vec![
        LocalGet(0),
        LocalSet(128),
        LocalGet(128),
        LocalSet(1),
        LocalGet(1),
        Drop,
        LocalGet(0),
        I64Const(7),
        Drop,
        Drop,
        I32Const(5),
        LocalTee(0),
        Drop,
    ];
    let before = encoded_size(&body, 128);
    compact_body(&mut body, 129);
    assert_eq!(
        body,
        [
            LocalGet(0),
            LocalTee(128),
            LocalSet(1),
            I32Const(5),
            LocalSet(0)
        ]
    );
    assert_eq!(before - encoded_size(&body, 128), 13);
}

#[test]
fn preserves_traps_calls_control_boundaries_and_invalid_reads() {
    let mut body = vec![
        I32Const(1),
        I32Const(0),
        I32DivS,
        Drop,
        Call(0),
        Drop,
        LocalGet(0),
        LocalSet(1),
        LocalGet(0),
        LocalSet(1),
        Block(BlockType::Empty),
        LocalGet(1),
        LocalSet(0),
        End,
        LocalGet(2),
        Drop,
    ];
    let original = body.clone();
    compact_body(&mut body, 2);
    assert_eq!(body, original);
}

#[test]
fn elides_identity_local_copies_and_redundant_tees_while_preserving_invalid_locals() {
    let mut body = vec![
        LocalGet(0),
        LocalSet(0),
        LocalGet(1),
        LocalTee(1),
        Drop,
        I32Const(9),
        LocalSet(1),
        LocalGet(1),
        LocalSet(1),
        LocalGet(2),
        LocalSet(2),
    ];
    compact_body(&mut body, 2);
    assert_eq!(body, [I32Const(9), LocalSet(1), LocalGet(2), LocalSet(2)]);
    // Valid prefix encodes and validates cleanly.
    encoded_size(&body[..2], 2);
}

fn switch(keys: [i64; 3], copy: bool) -> Vec<Instruction> {
    let mut cfg = StructuredFunctionCfg::empty_stackifier();
    let scrutinee_ops = cfg.push_ops([LocalGet(0)]);
    let case_items: Vec<_> = keys
        .into_iter()
        .enumerate()
        .map(|(index, key)| {
            let (dst_locals, src_locals) = if copy {
                (cfg.push_dst_locals([(1, I32)]), cfg.push_src_locals([0]))
            } else {
                (SliceRange::EMPTY, SliceRange::EMPTY)
            };
            SwitchCase {
                key,
                dst_locals,
                src_locals,
                target: CfgLabelId(index),
            }
        })
        .collect();
    let cases = cfg.push_switch_cases(case_items);
    let mut root = StructuredNode::SwitchTable {
        scrutinee_ops,
        cases,
        default_dst: SliceRange::EMPTY,
        default_src: SliceRange::EMPTY,
        default_target: CfgLabelId(3),
    };
    for label in 0..4 {
        let body = cfg.push_nodes([root]);
        root = StructuredNode::Block {
            label: CfgLabelId(label),
            body,
        };
    }
    cfg.root = root;
    let mut body = Vec::new();
    emit_structured_cfg(
        &cfg,
        &mut |_| 2,
        &mut |operations, output| output.extend_from_slice(operations),
        &mut body,
    );
    compact_body(&mut body, 3);
    body
}

#[test]
fn dense_switch_normalizes_unsorted_keys_and_routes_holes_to_default() {
    let dense = switch([1, -2, 0], false);
    assert_eq!(
        &dense[4..8],
        &[
            LocalGet(0),
            I32Const(-2),
            I32Sub,
            BrTable {
                labels: vec![1, 3, 2, 0],
                default: 3
            }
        ]
    );
    // Same number and width of keys, same targets and locals, comparison fallback.
    let sparse = switch([12, -2, 0], false);
    assert_eq!(encoded_size(&sparse, 2) - encoded_size(&dense, 2), 22);
    for keys in [
        [1, 1, 0],
        [0, 1, 1 << 32],
        [i32::MIN as i64, 0, i32::MAX as i64],
    ] {
        let fallback = switch(keys, false);
        assert_eq!(
            fallback
                .iter()
                .filter(|instruction| **instruction == I32Eq)
                .count(),
            3
        );
        encoded_size(&fallback, 2);
    }
}

#[test]
fn dense_switch_lands_on_edge_copies_before_branching() {
    let dense = switch([2, 0, 1], true);
    assert!(dense.contains(&BrTable {
        labels: vec![1, 2, 0],
        default: 3
    }));
    assert_eq!(
        dense
            .windows(4)
            .filter(|window| *window == [End, LocalGet(0), LocalSet(1), Br(3)])
            .count(),
        3
    );
    assert!(encoded_size(&dense, 2) < encoded_size(&switch([12, 0, 1], true), 2));
}

#[test]
fn optimize_function_locals_propagates_constants_folds_casts_and_compacts_locals() {
    use Instruction::*;
    let mut locals = vec![ValType::I64, ValType::I32, ValType::I32];
    // param 0: i32; local 1: i64 const 16; local 2: dead intermediate; local 3: live accumulator
    let mut body = vec![
        I64Const(16),
        LocalSet(1),
        LocalGet(0),
        LocalGet(1),
        I32WrapI64,
        I32Shl,
        LocalSet(2),
        LocalGet(2),
        I32Const(320),
        I32LtS,
        I32Eqz,
        LocalSet(3),
        LocalGet(3),
        Return,
    ];
    optimize_function_locals(&mut body, 1, &mut locals);
    assert_eq!(
        body,
        vec![
            LocalGet(0),
            I32Const(16),
            I32Shl,
            I32Const(320),
            I32GeS,
            Return,
        ]
    );
    assert!(locals.is_empty());
}
