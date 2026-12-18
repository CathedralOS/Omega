use super::*;
use crate::wasm::codec::{DefinedFunction, FuncType, Limits, MemoryType, WasmModule};
use crate::wasm::validate::{ValidationContract, validate_wasm_binary};

struct Locals(Vec<ValType>);

impl SimdScratchAlloc for Locals {
    fn alloc_local(&mut self, ty: ValType) -> u32 {
        let local = self.0.len() as u32;
        self.0.push(ty);
        local
    }

    fn is_memory64(&self) -> bool {
        false
    }
}

fn shifted_store(limit: u32) -> CountedLoop {
    let source = Array {
        base: 1,
        offset: 0,
        count: 20,
        stride: 4,
    };
    let output = Array {
        base: 1,
        offset: 80,
        count: 20,
        stride: 2,
    };
    CountedLoop {
        index: 0,
        index_type: ValType::I64,
        bound: Uniform::Constant(limit as i32),
        output,
        expression: Expression {
            nodes: vec![
                Node::Load(source, None),
                Node::Shift(SUBOP_I32X4_SHL, 0, Uniform::Local(2, ValType::I32)),
            ],
            lane_bytes: 4,
            ..Expression::default()
        },
        root: 1,
    }
}

#[test]
fn packed_store_refuses_overlap_short_ranges_and_bounds_beyond_storage() {
    assert!(shifted_store(3).schedule().is_none());
    assert!(shifted_store(21).schedule().is_none());
    let mut candidate = shifted_store(16);
    assert!(candidate.schedule().is_some());
    candidate.output.offset -= 2;
    assert!(candidate.schedule().is_none());
}

#[test]
fn shared_multiply_add_load_is_evaluated_once_per_vector() {
    let mut candidate = shifted_store(7);
    candidate.expression.nodes.truncate(1);
    let factor = candidate
        .expression
        .push(Node::Broadcast(Uniform::Constant(3)));
    let product = candidate
        .expression
        .push(Node::Binary(SUBOP_I32X4_MUL, 0, factor));
    candidate.root = candidate
        .expression
        .push(Node::Binary(SUBOP_I32X4_ADD, product, 0));
    let schedule = candidate.schedule().unwrap();
    let mut locals = Locals(vec![ValType::I64, ValType::I32, ValType::I32]);
    let mut body = Vec::new();
    candidate.emit(schedule, &mut locals, &mut body);
    assert_eq!(
        body.iter()
            .filter(|instruction| **instruction == v128_load(0))
            .count(),
        1
    );
    assert!(body.windows(6).any(|window| matches!(window,
        [load, Instruction::LocalTee(saved), Instruction::LocalGet(_), mul, Instruction::LocalGet(reused), add]
        if *load == v128_load(0) && saved == reused && *mul == simd_op(SUBOP_I32X4_MUL) && *add == simd_op(SUBOP_I32X4_ADD)
    )));
}

#[test]
fn indexed_groups_encode_real_word_shifts_and_half_width_stores() {
    for (limit, vectors) in [(7, 1), (9, 2), (19, 4)] {
        let candidate = shifted_store(limit);
        let schedule = candidate.schedule().unwrap();
        let mut locals = Locals(vec![ValType::I64, ValType::I32, ValType::I32]);
        let mut body = Vec::new();
        candidate.emit(schedule, &mut locals, &mut body);
        assert!(body.contains(&simd_op(SUBOP_I32X4_SHL)));
        assert!(!body.contains(&simd_op(SUBOP_I16X8_SHL)));
        assert!(!body.contains(&simd_op(SUBOP_I16X8_NARROW_I32X4_S)));
        for copy in 0..vectors {
            assert!(body.contains(&v128_load(16 * copy)));
            assert!(body.contains(&v128_store64_lane(80 + 8 * copy, 0)));
        }
        assert!(!body.contains(&v128_load(16 * vectors)));
        let mut module = WasmModule::default();
        let type_idx = module.intern_type(FuncType {
            params: vec![],
            results: vec![],
        });
        module.memories.push(MemoryType {
            limits: Limits {
                min: 1,
                max: None,
                is_memory64: false,
                is_shared: false,
            },
        });
        module.functions.push(DefinedFunction {
            type_idx,
            name: None,
            locals: locals.0,
            body,
        });
        let contract = ValidationContract {
            expect_memory64: false,
            expected_imports: vec![],
        };
        validate_wasm_binary(&module.encode(), &contract).unwrap();
        let lane_store = module.functions[0]
            .body
            .iter_mut()
            .find(|instruction| **instruction == v128_store64_lane(80, 0))
            .unwrap();
        *lane_store = v128_store64_lane(80, 2);
        let refusal = validate_wasm_binary(&module.encode(), &contract).unwrap_err();
        assert!(
            refusal.message.contains("lane index 2 out of bounds"),
            "{refusal}"
        );
    }
}
