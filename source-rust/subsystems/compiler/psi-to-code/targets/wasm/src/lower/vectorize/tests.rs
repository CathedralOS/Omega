// Unit tests for Wasm counted-loop SIMD scheduling, emission, and binary validation.

use super::*;
use crate::wasm::codec::{DefinedFunction, FuncType, Limits, MemoryType, WasmModule};
use crate::wasm::validate::{ValidationContract, validate_wasm_binary};

struct Locals(Vec<ValType>);

impl SimdScratchAlloc for Locals {
    fn alloc_local(&mut self, value_type: ValType) -> u32 {
        let local = self.0.len() as u32;
        self.0.push(value_type);
        local
    }

    fn is_memory64(&self) -> bool {
        false
    }
}

fn validate_body(locals: Vec<ValType>, body: Vec<Instruction>) -> WasmModule {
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
        locals,
        body,
    });
    let contract = ValidationContract {
        expect_memory64: false,
        expected_imports: vec![],
    };
    validate_wasm_binary(&module.encode(), &contract).unwrap();
    module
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
        target: LoopTarget::Map { output },
        expression: Expression {
            nodes: vec![
                Node::Load {
                    array: source,
                    offset: None,
                    widening: Widening::None,
                },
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
    if let LoopTarget::Map { ref mut output } = candidate.target {
        output.offset -= 2;
    }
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
        let mut module = validate_body(locals.0, body);
        let contract = ValidationContract {
            expect_memory64: false,
            expected_imports: vec![],
        };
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

#[test]
fn f32_scale_add_emits_splat_separate_mul_add_and_validates() {
    let source = Array {
        base: 1,
        offset: 0,
        count: 25,
        stride: 4,
    };
    let bias = Array {
        base: 2,
        offset: 0,
        count: 25,
        stride: 4,
    };
    let output = Array {
        base: 3,
        offset: 0,
        count: 25,
        stride: 4,
    };
    let mut expression = Expression {
        lane_bytes: 4,
        is_float: true,
        ..Expression::default()
    };
    let src = expression.push(Node::Load {
        array: source,
        offset: None,
        widening: Widening::None,
    });
    let factor = expression.push(Node::Broadcast(Uniform::Local(4, ValType::F32)));
    let prod = expression.push(Node::Binary(SUBOP_F32X4_MUL, src, factor));
    let bias_v = expression.push(Node::Load {
        array: bias,
        offset: None,
        widening: Widening::None,
    });
    let sum = expression.push(Node::Binary(SUBOP_F32X4_ADD, prod, bias_v));
    let candidate = CountedLoop {
        index: 0,
        index_type: ValType::I64,
        bound: Uniform::Local(5, ValType::I64),
        target: LoopTarget::Map { output },
        expression,
        root: sum,
    };
    let schedule = candidate.schedule().unwrap();
    let mut locals = Locals(vec![
        ValType::I64,
        ValType::I32,
        ValType::I32,
        ValType::I32,
        ValType::F32,
        ValType::I64,
    ]);
    let mut body = Vec::new();
    candidate.emit(schedule, &mut locals, &mut body);
    assert!(body.contains(&simd_op(SUBOP_F32X4_SPLAT)));
    assert!(body.contains(&simd_op(SUBOP_F32X4_MUL)));
    assert!(body.contains(&simd_op(SUBOP_F32X4_ADD)));
    validate_body(locals.0, body);
}

#[test]
fn i32_dot_reduction_emits_multi_accumulator_and_horizontal_sum() {
    let left = Array {
        base: 1,
        offset: 0,
        count: 32,
        stride: 4,
    };
    let right = Array {
        base: 2,
        offset: 0,
        count: 32,
        stride: 4,
    };
    let mut expression = Expression {
        lane_bytes: 4,
        ..Expression::default()
    };
    let l = expression.push(Node::Load {
        array: left,
        offset: None,
        widening: Widening::None,
    });
    let r = expression.push(Node::Load {
        array: right,
        offset: None,
        widening: Widening::None,
    });
    let prod = expression.push(Node::Binary(SUBOP_I32X4_MUL, l, r));
    let candidate = CountedLoop {
        index: 0,
        index_type: ValType::I64,
        bound: Uniform::Constant(32),
        target: LoopTarget::Reduction { acc_local: 3 },
        expression,
        root: prod,
    };
    let schedule = candidate.schedule().unwrap();
    let mut locals = Locals(vec![ValType::I64, ValType::I32, ValType::I32, ValType::I32]);
    let mut body = Vec::new();
    candidate.emit(schedule, &mut locals, &mut body);
    assert!(body.contains(&simd_op(SUBOP_I32X4_MUL)));
    assert!(body.contains(&simd_op(SUBOP_I32X4_ADD)));
    assert!(body.contains(&simd_lane_op(SUBOP_I32X4_EXTRACT_LANE, 0)));
    assert!(body.contains(&simd_lane_op(SUBOP_I32X4_EXTRACT_LANE, 1)));
    assert!(body.contains(&v128_load(48)));
    validate_body(locals.0, body);
}

#[test]
fn u8_sad_and_i32_abs_reductions_emit_extadd_and_abs() {
    let left = Array {
        base: 1,
        offset: 0,
        count: 64,
        stride: 1,
    };
    let right = Array {
        base: 2,
        offset: 0,
        count: 64,
        stride: 1,
    };
    let mut expression = Expression {
        lane_bytes: 1,
        ..Expression::default()
    };
    let l = expression.push(Node::Load {
        array: left,
        offset: None,
        widening: Widening::None,
    });
    let r = expression.push(Node::Load {
        array: right,
        offset: None,
        widening: Widening::None,
    });
    let diff = expression.push(Node::AbsDiff(1, IntegerSign::Unsigned, l, r));
    let sum = expression.push(Node::PairwiseSum(PairwiseKind::U8ToI32, diff));
    let candidate = CountedLoop {
        index: 0,
        index_type: ValType::I64,
        bound: Uniform::Constant(64),
        target: LoopTarget::Reduction { acc_local: 3 },
        expression,
        root: sum,
    };
    let schedule = candidate.schedule().unwrap();
    let mut locals = Locals(vec![ValType::I64, ValType::I32, ValType::I32, ValType::I32]);
    let mut body = Vec::new();
    candidate.emit(schedule, &mut locals, &mut body);
    assert!(body.contains(&simd_op(SUBOP_I8X16_MAX_U)));
    assert!(body.contains(&simd_op(SUBOP_I8X16_MIN_U)));
    assert!(body.contains(&simd_op(SUBOP_I8X16_SUB)));
    assert!(body.contains(&simd_op(SUBOP_I16X8_EXTADD_PAIRWISE_I8X16_U)));
    assert!(body.contains(&simd_op(SUBOP_I32X4_EXTADD_PAIRWISE_I16X8_U)));
    validate_body(locals.0, body);

    let left32 = Array {
        base: 1,
        offset: 0,
        count: 16,
        stride: 4,
    };
    let right32 = Array {
        base: 2,
        offset: 0,
        count: 16,
        stride: 4,
    };
    let mut expr32 = Expression {
        lane_bytes: 4,
        ..Expression::default()
    };
    let l32 = expr32.push(Node::Load {
        array: left32,
        offset: None,
        widening: Widening::None,
    });
    let r32 = expr32.push(Node::Load {
        array: right32,
        offset: None,
        widening: Widening::None,
    });
    let sub32 = expr32.push(Node::Binary(SUBOP_I32X4_SUB, l32, r32));
    let abs32 = expr32.push(Node::Abs(4, sub32));
    let cand32 = CountedLoop {
        index: 0,
        index_type: ValType::I64,
        bound: Uniform::Constant(16),
        target: LoopTarget::Reduction { acc_local: 3 },
        expression: expr32,
        root: abs32,
    };
    let sched32 = cand32.schedule().unwrap();
    let mut locals32 = Locals(vec![ValType::I64, ValType::I32, ValType::I32, ValType::I32]);
    let mut body32 = Vec::new();
    cand32.emit(sched32, &mut locals32, &mut body32);
    assert!(body32.contains(&simd_op(SUBOP_I32X4_ABS)));
    validate_body(locals32.0, body32);
}

#[test]
fn widening_i16_mac_and_u8_to_i32_share_paired_loads_and_validate() {
    let output = Array {
        base: 1,
        offset: 0,
        count: 45,
        stride: 4,
    };
    let left = Array {
        base: 2,
        offset: 0,
        count: 45,
        stride: 2,
    };
    let right = Array {
        base: 3,
        offset: 0,
        count: 45,
        stride: 2,
    };
    let mut expression = Expression {
        lane_bytes: 4,
        ..Expression::default()
    };
    let l = expression.push(Node::Load {
        array: left,
        offset: None,
        widening: Widening::I16ToI32 { signed: true },
    });
    let r = expression.push(Node::Load {
        array: right,
        offset: None,
        widening: Widening::I16ToI32 { signed: true },
    });
    let prod = expression.push(Node::Binary(SUBOP_I32X4_MUL, l, r));
    let acc = expression.push(Node::Load {
        array: output,
        offset: None,
        widening: Widening::None,
    });
    let sum = expression.push(Node::Binary(SUBOP_I32X4_ADD, prod, acc));
    let candidate = CountedLoop {
        index: 0,
        index_type: ValType::I64,
        bound: Uniform::Constant(44),
        target: LoopTarget::Map { output },
        expression,
        root: sum,
    };
    let schedule = candidate.schedule().unwrap();
    let mut locals = Locals(vec![ValType::I64, ValType::I32, ValType::I32, ValType::I32]);
    let mut body = Vec::new();
    candidate.emit(schedule, &mut locals, &mut body);
    assert!(body.contains(&simd_op(SUBOP_I32X4_EXTEND_LOW_I16X8_S)));
    assert!(body.contains(&simd_op(SUBOP_I32X4_EXTEND_HIGH_I16X8_S)));
    assert!(body.contains(&v128_load16x4_s(0)));
    validate_body(locals.0, body);

    // u8 -> i32 scale-add: uses v128.load8x8_u + extend_{low,high}_i16x8_u in unrolled loop.
    let bytes = Array {
        base: 2,
        offset: 0,
        count: 45,
        stride: 1,
    };
    let mut u8_expr = Expression {
        lane_bytes: 4,
        ..Expression::default()
    };
    let b = u8_expr.push(Node::Load {
        array: bytes,
        offset: None,
        widening: Widening::I8ToI32 { signed: false },
    });
    let f = u8_expr.push(Node::Broadcast(Uniform::Constant(-3)));
    let p = u8_expr.push(Node::Binary(SUBOP_I32X4_MUL, b, f));
    let cand_u8 = CountedLoop {
        index: 0,
        index_type: ValType::I64,
        bound: Uniform::Constant(44),
        target: LoopTarget::Map { output },
        expression: u8_expr,
        root: p,
    };
    let sched_u8 = cand_u8.schedule().unwrap();
    let mut locals_u8 = Locals(vec![ValType::I64, ValType::I32, ValType::I32]);
    let mut body_u8 = Vec::new();
    cand_u8.emit(sched_u8, &mut locals_u8, &mut body_u8);
    assert!(body_u8.contains(&v128_load8x8_u(0)));
    assert!(body_u8.contains(&simd_op(SUBOP_I32X4_EXTEND_LOW_I16X8_U)));
    assert!(body_u8.contains(&simd_op(SUBOP_I32X4_EXTEND_HIGH_I16X8_U)));
    validate_body(locals_u8.0, body_u8);
}

#[test]
fn shared_broadcast_reuses_splat_local_without_extra_saved_v128() {
    let mut candidate = shifted_store(7);
    candidate.expression.nodes.truncate(1);
    let factor = candidate
        .expression
        .push(Node::Broadcast(Uniform::Constant(5)));
    let product = candidate
        .expression
        .push(Node::Binary(SUBOP_I32X4_MUL, 0, factor));
    candidate.root = candidate
        .expression
        .push(Node::Binary(SUBOP_I32X4_ADD, product, factor));

    let schedule = candidate.schedule().unwrap();
    let mut locals = Locals(vec![ValType::I64, ValType::I32, ValType::I32]);
    let mut body = Vec::new();
    candidate.emit(schedule, &mut locals, &mut body);

    // Only one splat should be emitted, and the shared broadcast must not
    // allocate an extra saved v128 local via LocalTee inside the vector body.
    assert_eq!(
        body.iter()
            .filter(|instruction| **instruction == simd_op(SUBOP_I32X4_SPLAT))
            .count(),
        1
    );
    assert!(body.windows(4).any(|window| matches!(
        window,
        [
            Instruction::LocalGet(splat_a),
            mul,
            Instruction::LocalGet(splat_b),
            add
        ] if splat_a == splat_b
            && *mul == simd_op(SUBOP_I32X4_MUL)
            && *add == simd_op(SUBOP_I32X4_ADD)
    )));
    validate_body(locals.0, body);
}
