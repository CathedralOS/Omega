// Unit tests for adjacent counted-loop and tail-chained loop fusion.

use super::*;
use abstract_operations::{
    AbstractBlock, AbstractFunctionResult, AbstractParameter, AbstractResult, IntegerArithmetic,
    IntegerOverflowPolicy,
};
use semantic_vocabulary::{EdgeId, MachineId, ObligationId, OperationId};
use terminal_psi::{StructuralAccess, StructuralMultiplicity};

fn wrap_arith(operator: IntegerArithmeticOperator) -> IntegerArithmetic {
    IntegerArithmetic::new(IntegerOverflowPolicy::Wrapping, operator, None).unwrap()
}

fn val(n: u64) -> ValueId {
    ValueId::new(n).unwrap()
}
fn blk(n: u64) -> BlockId {
    BlockId::new(n).unwrap()
}
fn op_id(n: u64) -> OperationId {
    OperationId::new(n).unwrap()
}
fn edge(n: u64) -> EdgeId {
    EdgeId::new(n).unwrap()
}
fn place(n: u64) -> PlaceId {
    PlaceId::new(n).unwrap()
}
fn obl(n: u64) -> ObligationId {
    ObligationId::new(n).unwrap()
}
fn u64_int() -> IntegerType {
    IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64).unwrap()
}
fn u8_int() -> IntegerType {
    IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8).unwrap()
}
fn u64_ty() -> ScalarType {
    ScalarType::Integer(u64_int())
}
fn u8_ty() -> ScalarType {
    ScalarType::Integer(u8_int())
}
fn whole_arg(place_id: PlaceId) -> StructuralArgument {
    StructuralArgument {
        place: place_id,
        path: Vec::new().into(),
        access: StructuralAccess::SharedBorrow,
    }
}
fn param_decl(
    place_id: PlaceId,
    pos: u32,
    access: StructuralAccess,
) -> StructuralParameterDeclaration {
    StructuralParameterDeclaration {
        position: pos,
        place: place_id,
        structural_type: semantic_vocabulary::StructuralTypeId::new(1).unwrap(),
        access,
        multiplicity: StructuralMultiplicity::Unrestricted,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
    }
}

/// Build a two-loop function:
///   L1: for i in 0..n { tmp[i] = a[i] +% b[i]; }
///   L2: for j in 0..n { dst[j] = tmp[j_read] *% 2; }
/// where `shift_l2_read` controls whether `j_read` is `j` (false) or `j + 1` (true),
/// `shift_sub` controls `j - 1` when `shift_l2_read` is true, and `different_bound`
/// uses `m` instead of `n` for L2.
fn build_two_loop_function(
    shift_l2_read: bool,
    shift_sub: bool,
    different_bound: bool,
    direct_adjacency: bool,
) -> AbstractFunction {
    // Function params: v1 = n, v2 = m
    // Structural params: p1 = a, p2 = b, p3 = tmp, p4 = dst
    let v_n = val(1);
    let v_m = val(2);
    let v_zero1 = val(3);
    let v_iv1 = val(4);
    let v_cond1 = val(5);
    let v_a = val(6);
    let v_b = val(7);
    let v_sum = val(8);
    let v_one1 = val(9);
    let v_iv1_next = val(10);
    let v_zero2 = val(11);
    let v_iv2 = val(12);
    let v_cond2 = val(13);
    let v_tmp = val(14);
    let v_two = val(15);
    let v_prod = val(16);
    let v_one2 = val(17);
    let v_iv2_next = val(18);
    let v_shifted = val(19);
    let v_shift_one = val(20);

    let p_a = place(1);
    let p_b = place(2);
    let p_tmp = place(3);
    let p_dst = place(4);

    let b_entry = blk(1);
    let b_h1 = blk(2);
    let b_b1 = blk(3);
    let b_bridge = blk(4);
    let b_h2 = blk(5);
    let b_b2 = blk(6);
    let b_exit = blk(7);

    let mut entry_ops = vec![AbstractOperation::IntegerConstant {
        psi_operation: op_id(1),
        observed: None,
        result: v_zero1,
        scalar_type: u64_ty(),
        value: IntegerValue::Unsigned(0),
    }];
    if direct_adjacency {
        entry_ops.push(AbstractOperation::IntegerConstant {
            psi_operation: op_id(2),
            observed: None,
            result: v_zero2,
            scalar_type: u64_ty(),
            value: IntegerValue::Unsigned(0),
        });
    }
    entry_ops.push(AbstractOperation::Jump {
        psi_edge: edge(1),
        target: b_h1,
        bindings: vec![ValueBinding {
            parameter: v_iv1,
            argument: v_zero1,
            scalar_type: u64_ty(),
        }],
        structural_bindings: Vec::new(),
        cleanup_actions: Vec::new(),
    });

    let h1_when_false = if direct_adjacency {
        AbstractSuccessor {
            psi_edge: edge(3),
            target: b_h2,
            bindings: vec![ValueBinding {
                parameter: v_iv2,
                argument: v_zero2,
                scalar_type: u64_ty(),
            }],
            structural_bindings: Vec::new(),
            cleanup_actions: Vec::new(),
        }
    } else {
        AbstractSuccessor {
            psi_edge: edge(3),
            target: b_bridge,
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            cleanup_actions: Vec::new(),
        }
    };

    let h1 = AbstractBlock {
        block: b_h1,
        structural_parameters: Vec::new(),
        parameters: vec![AbstractParameter {
            value: v_iv1,
            scalar_type: u64_ty(),
        }],
        operations: vec![
            AbstractOperation::IntegerLessThan {
                result_type: semantic_vocabulary::ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                ),
                psi_operation: op_id(3),
                result: v_cond1,
                left: v_iv1,
                right: v_n,
            },
            AbstractOperation::Conditional {
                condition: v_cond1,
                when_true: AbstractSuccessor {
                    psi_edge: edge(2),
                    target: b_b1,
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    cleanup_actions: Vec::new(),
                },
                when_false: h1_when_false,
            },
        ],
    };

    let b1 = AbstractBlock {
        block: b_b1,
        structural_parameters: Vec::new(),
        parameters: Vec::new(),
        operations: vec![
            AbstractOperation::ByteSequenceRead {
                psi_operation: op_id(4),
                result: AbstractResult {
                    value: v_a,
                    scalar_type: u8_ty(),
                },
                source: whole_arg(p_a),
                index: v_iv1,
                length: v_n,
                obligation: obl(1),
            },
            AbstractOperation::ByteSequenceRead {
                psi_operation: op_id(5),
                result: AbstractResult {
                    value: v_b,
                    scalar_type: u8_ty(),
                },
                source: whole_arg(p_b),
                index: v_iv1,
                length: v_n,
                obligation: obl(2),
            },
            AbstractOperation::IntegerArithmetic {
                psi_operation: op_id(6),
                result: v_sum,
                scalar_type: u8_int(),
                arithmetic: wrap_arith(IntegerArithmeticOperator::Add),
                left: v_a,
                right: v_b,
            },
            AbstractOperation::ByteSequenceWrite {
                psi_operation: op_id(7),
                destination: whole_arg(p_tmp),
                index: v_iv1,
                value: v_sum,
                length: v_n,
                obligation: obl(3),
            },
            AbstractOperation::IntegerConstant {
                psi_operation: op_id(8),
                observed: None,
                result: v_one1,
                scalar_type: u64_ty(),
                value: IntegerValue::Unsigned(1),
            },
            AbstractOperation::IntegerArithmetic {
                psi_operation: op_id(9),
                result: v_iv1_next,
                scalar_type: u64_int(),
                arithmetic: wrap_arith(IntegerArithmeticOperator::Add),
                left: v_iv1,
                right: v_one1,
            },
            AbstractOperation::Jump {
                psi_edge: edge(4),
                target: b_h1,
                bindings: vec![ValueBinding {
                    parameter: v_iv1,
                    argument: v_iv1_next,
                    scalar_type: u64_ty(),
                }],
                structural_bindings: Vec::new(),
                cleanup_actions: Vec::new(),
            },
        ],
    };

    let bridge = AbstractBlock {
        block: b_bridge,
        structural_parameters: Vec::new(),
        parameters: Vec::new(),
        operations: vec![
            AbstractOperation::IntegerConstant {
                psi_operation: op_id(10),
                observed: None,
                result: v_zero2,
                scalar_type: u64_ty(),
                value: IntegerValue::Unsigned(0),
            },
            AbstractOperation::Jump {
                psi_edge: edge(5),
                target: b_h2,
                bindings: vec![ValueBinding {
                    parameter: v_iv2,
                    argument: v_zero2,
                    scalar_type: u64_ty(),
                }],
                structural_bindings: Vec::new(),
                cleanup_actions: Vec::new(),
            },
        ],
    };

    let h2 = AbstractBlock {
        block: b_h2,
        structural_parameters: Vec::new(),
        parameters: vec![AbstractParameter {
            value: v_iv2,
            scalar_type: u64_ty(),
        }],
        operations: vec![
            AbstractOperation::IntegerLessThan {
                result_type: semantic_vocabulary::ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                ),
                psi_operation: op_id(11),
                result: v_cond2,
                left: v_iv2,
                right: if different_bound { v_m } else { v_n },
            },
            AbstractOperation::Conditional {
                condition: v_cond2,
                when_true: AbstractSuccessor {
                    psi_edge: edge(6),
                    target: b_b2,
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    cleanup_actions: Vec::new(),
                },
                when_false: AbstractSuccessor {
                    psi_edge: edge(7),
                    target: b_exit,
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    cleanup_actions: Vec::new(),
                },
            },
        ],
    };

    let mut b2_ops = Vec::new();
    let read_index = if shift_l2_read {
        b2_ops.push(AbstractOperation::IntegerConstant {
            psi_operation: op_id(20),
            observed: None,
            result: v_shift_one,
            scalar_type: u64_ty(),
            value: IntegerValue::Unsigned(1),
        });
        b2_ops.push(AbstractOperation::IntegerArithmetic {
            psi_operation: op_id(21),
            result: v_shifted,
            scalar_type: u64_int(),
            arithmetic: wrap_arith(if shift_sub {
                IntegerArithmeticOperator::Subtract
            } else {
                IntegerArithmeticOperator::Add
            }),
            left: v_iv2,
            right: v_shift_one,
        });
        v_shifted
    } else {
        v_iv2
    };

    b2_ops.extend([
        AbstractOperation::ByteSequenceRead {
            psi_operation: op_id(12),
            result: AbstractResult {
                value: v_tmp,
                scalar_type: u8_ty(),
            },
            source: whole_arg(p_tmp),
            index: read_index,
            length: v_n,
            obligation: obl(4),
        },
        AbstractOperation::IntegerConstant {
            psi_operation: op_id(13),
            observed: None,
            result: v_two,
            scalar_type: u8_ty(),
            value: IntegerValue::Unsigned(2),
        },
        AbstractOperation::IntegerArithmetic {
            psi_operation: op_id(14),
            result: v_prod,
            scalar_type: u8_int(),
            arithmetic: wrap_arith(IntegerArithmeticOperator::Multiply),
            left: v_tmp,
            right: v_two,
        },
        AbstractOperation::ByteSequenceWrite {
            psi_operation: op_id(15),
            destination: whole_arg(p_dst),
            index: v_iv2,
            value: v_prod,
            length: v_n,
            obligation: obl(5),
        },
        AbstractOperation::IntegerConstant {
            psi_operation: op_id(16),
            observed: None,
            result: v_one2,
            scalar_type: u64_ty(),
            value: IntegerValue::Unsigned(1),
        },
        AbstractOperation::IntegerArithmetic {
            psi_operation: op_id(17),
            result: v_iv2_next,
            scalar_type: u64_int(),
            arithmetic: wrap_arith(IntegerArithmeticOperator::Add),
            left: v_iv2,
            right: v_one2,
        },
        AbstractOperation::Jump {
            psi_edge: edge(8),
            target: b_h2,
            bindings: vec![ValueBinding {
                parameter: v_iv2,
                argument: v_iv2_next,
                scalar_type: u64_ty(),
            }],
            structural_bindings: Vec::new(),
            cleanup_actions: Vec::new(),
        },
    ]);

    let b2 = AbstractBlock {
        block: b_b2,
        structural_parameters: Vec::new(),
        parameters: Vec::new(),
        operations: b2_ops,
    };

    let exit = AbstractBlock {
        block: b_exit,
        structural_parameters: Vec::new(),
        parameters: Vec::new(),
        operations: vec![AbstractOperation::ReturnUnit {
            psi_edge: edge(9),
            cleanup_actions: Vec::new(),
        }],
    };

    let mut blocks = vec![
        AbstractBlock {
            block: b_entry,
            structural_parameters: Vec::new(),
            parameters: Vec::new(),
            operations: entry_ops,
        },
        h1,
        b1,
    ];
    if !direct_adjacency {
        blocks.push(bridge);
    }
    blocks.extend([h2, b2, exit]);

    AbstractFunction {
        machine: MachineId::new(1).unwrap(),
        attachment: None,
        entry: b_entry,
        parameters: std::sync::Arc::from([
            AbstractParameter {
                value: v_n,
                scalar_type: u64_ty(),
            },
            AbstractParameter {
                value: v_m,
                scalar_type: u64_ty(),
            },
        ]),
        structural_parameters: std::sync::Arc::from([
            param_decl(p_a, 0, StructuralAccess::SharedBorrow),
            param_decl(p_b, 1, StructuralAccess::SharedBorrow),
            param_decl(p_tmp, 2, StructuralAccess::MutableBorrow),
            param_decl(p_dst, 3, StructuralAccess::MutableBorrow),
        ]),
        result: AbstractFunctionResult::Unit,
        entry_claims: std::sync::Arc::from([]),
        block_entry_claims: std::sync::Arc::from([]),
        published_service_ceiling: std::sync::Arc::from([]),
        blocks,
        place_facts: Default::default(),
        inlined_origins: Default::default(),
        secret_values: Default::default(),
    }
}

fn loop_with_length() -> AbstractFunction {
    let mut f = build_two_loop_function(false, false, false, false);
    // The first loop measures its shared input for its termination test.
    let ops = &mut f.blocks[1].operations;
    let AbstractOperation::IntegerLessThan { right, .. } = &mut ops[0] else {
        unreachable!()
    };
    *right = val(90);
    ops.insert(
        0,
        AbstractOperation::ByteSequenceLength {
            psi_operation: op_id(90),
            source: whole_arg(place(1)),
            result: AbstractResult {
                value: val(90),
                scalar_type: u64_ty(),
            },
        },
    );
    f.blocks[2]
        .operations
        .retain(|op| !matches!(op, AbstractOperation::ByteSequenceWrite { .. }));
    f
}

#[test]
fn shared_length_moves_before_the_entry_jump_and_still_feeds_the_loop_test() {
    let mut f = loop_with_length();
    let mut expected = f.clone();
    let load = expected.blocks[1].operations.remove(0);
    let index = expected.blocks[0].operations.len() - 1;
    expected.blocks[0].operations.insert(index, load);
    super::super::loop_lengths::hoist(&mut f);
    assert_eq!(f, expected);
}

#[test]
fn element_view_length_leaves_a_self_loop_body_with_its_result_intact() {
    let mut f = loop_with_length();
    // A bottom-tested loop. The counter and measured length feed the
    // comparison after the increment, and the true edge goes back to B2.
    let body = f.blocks.remove(2);
    let ops = &mut f.blocks[1].operations;
    let AbstractOperation::ByteSequenceLength {
        psi_operation,
        result,
        source,
    } = ops.remove(0)
    else {
        unreachable!()
    };
    let length = AbstractOperation::ElementViewLength {
        psi_operation,
        result,
        source,
    };
    let AbstractOperation::Conditional { when_true, .. } = &mut ops[1] else {
        unreachable!()
    };
    let AbstractOperation::Jump { bindings, .. } = body.operations.last().unwrap() else {
        unreachable!()
    };
    when_true.target = blk(2);
    when_true.bindings.clone_from(bindings);
    let AbstractOperation::IntegerLessThan { left, .. } = &mut ops[0] else {
        unreachable!()
    };
    *left = val(10);
    let increment = body.operations.into_iter().filter(|op| {
        matches!(
            op,
            AbstractOperation::IntegerConstant { result, .. }
                | AbstractOperation::IntegerArithmetic { result, .. }
                if *result == val(9) || *result == val(10)
        )
    });
    ops.splice(0..0, std::iter::once(length.clone()).chain(increment));
    let mut expected = f.clone();
    expected.blocks[1].operations.remove(0);
    expected.blocks[0].operations.insert(1, length);
    super::super::loop_lengths::hoist(&mut f);
    assert_eq!(f, expected);
}

#[test]
fn mutable_or_rebound_inputs_and_loop_stores_keep_the_length_in_the_header() {
    let base = loop_with_length();
    let mut mutable = base.clone();
    let mut mutable_parameters = mutable.structural_parameters.to_vec();
    mutable_parameters[0].access = StructuralAccess::MutableBorrow;
    mutable.structural_parameters = mutable_parameters.into();
    let mut rebound = base.clone();
    let AbstractOperation::Jump {
        structural_bindings,
        ..
    } = rebound.blocks[2].operations.last_mut().unwrap()
    else {
        unreachable!()
    };
    structural_bindings.push(AbstractStructuralBinding {
        parameter: place(91),
        argument: whole_arg(place(2)),
    });
    rebound.blocks[1].structural_parameters.push(param_decl(
        place(91),
        0,
        StructuralAccess::SharedBorrow,
    ));
    let AbstractOperation::Jump {
        structural_bindings,
        ..
    } = rebound.blocks[0].operations.last_mut().unwrap()
    else {
        unreachable!()
    };
    structural_bindings.push(AbstractStructuralBinding {
        parameter: place(91),
        argument: whole_arg(place(1)),
    });
    let AbstractOperation::ByteSequenceLength { source, .. } = &mut rebound.blocks[1].operations[0]
    else {
        unreachable!()
    };
    source.place = place(91);
    let mut store = base;
    store.blocks[2].operations = build_two_loop_function(false, false, false, false).blocks[2]
        .operations
        .clone();
    for mut function in [mutable, rebound, store] {
        let expected = function.clone();
        super::super::loop_lengths::hoist(&mut function);
        assert_eq!(function, expected);
    }
}

#[test]
fn loop_length_motion_checks_field_stores_and_does_not_speculate_body_reads() {
    let mut f = loop_with_length();
    let field = semantic_vocabulary::StructuralFieldId::new(1).unwrap();
    f.blocks[1].operations[0] = AbstractOperation::StructuralByteSequenceFieldLength {
        psi_operation: op_id(90),
        result: AbstractResult {
            value: val(90),
            scalar_type: u64_ty(),
        },
        source: place(1),
        path: Vec::new(),
        field,
    };
    let mut changed = f.clone();
    super::super::loop_lengths::hoist(&mut changed);
    assert_eq!(changed.blocks[0].operations[1], f.blocks[1].operations[0]);

    let mut via_store = f.clone();
    via_store.blocks[2].operations.insert(
        0,
        AbstractOperation::StructuralByteViewFieldStore {
            psi_operation: op_id(91),
            destination: place(3),
            path: Vec::new(),
            field: Some(field),
            source: place(2),
            predicate_obligation: None,
        },
    );
    let length = f.blocks[1].operations.remove(0);
    let AbstractOperation::IntegerLessThan { right, .. } = &mut f.blocks[1].operations[0] else {
        unreachable!()
    };
    *right = val(1);
    f.blocks[2].operations.insert(0, length);
    for mut function in [via_store, f] {
        let expected = function.clone();
        super::super::loop_lengths::hoist(&mut function);
        assert_eq!(function, expected);
    }
}

#[test]
fn positive_twin_fuses_adjacent_producer_consumer_loops_and_forwards_ssa() {
    let mut func = build_two_loop_function(false, false, false, false);
    assert_eq!(func.blocks.len(), 7);

    let fused = fuse_adjacent_counted_loops(&mut func);
    assert_eq!(fused, 1);
    // Eliminated bridge (4), H2 (5), B2 (6) -> 4 blocks remain: entry, H1, B1, exit.
    assert_eq!(func.blocks.len(), 4);
    assert!(func.block(blk(4)).is_none());
    assert!(func.block(blk(5)).is_none());
    assert!(func.block(blk(6)).is_none());

    // H1 now exits directly to blk(7).
    let h1 = func.block(blk(2)).unwrap();
    let last = h1.operations.last().unwrap();
    let AbstractOperation::Conditional { when_false, .. } = last else {
        panic!("expected Conditional, got {last:?}");
    };
    assert_eq!(when_false.target, blk(7));

    // B1 keeps the store to tmp[i], eliminates the redundant ByteSequenceRead of tmp[i],
    // and forwards v_sum (val(8)) directly into the Multiply!
    let b1 = func.block(blk(3)).unwrap();
    let tmp_reads = b1
        .operations
        .iter()
        .filter(|op| {
            matches!(
                op,
                AbstractOperation::ByteSequenceRead { source, .. } if source.place == place(3)
            )
        })
        .count();
    assert_eq!(tmp_reads, 0, "redundant tmp[i] load must be eliminated");

    let tmp_writes = b1
        .operations
        .iter()
        .filter(|op| {
            matches!(
                op,
                AbstractOperation::ByteSequenceWrite { destination, .. }
                    if destination.place == place(3)
            )
        })
        .count();
    assert_eq!(tmp_writes, 1, "tmp[i] store must be preserved");

    let forwarded_mul = b1.operations.iter().any(|op| {
        matches!(
            op,
            AbstractOperation::IntegerArithmetic {
                arithmetic,
                left,
                ..
            } if arithmetic.operator() == IntegerArithmeticOperator::Multiply && *left == val(8)
        )
    });
    assert!(forwarded_mul, "L2 multiply must use L1's forwarded SSA sum");
}

#[test]
fn positive_twin_direct_adjacency_fuses_without_bridge_block() {
    let mut func = build_two_loop_function(false, false, false, true);
    assert_eq!(func.blocks.len(), 6);

    let fused = fuse_adjacent_counted_loops(&mut func);
    assert_eq!(fused, 1);
    assert_eq!(func.blocks.len(), 4);
}

#[test]
fn negative_twin_forward_shifted_stencil_refuses_fusion() {
    let mut func = build_two_loop_function(true, false, false, false);
    let original = func.clone();

    let fused = fuse_adjacent_counted_loops(&mut func);
    assert_eq!(fused, 0, "L2 reading tmp[j + 1] must NOT fuse");
    assert_eq!(func, original);
}

#[test]
fn negative_twin_backward_shifted_stencil_refuses_fusion() {
    let mut func = build_two_loop_function(true, true, false, false);
    let original = func.clone();

    let fused = fuse_adjacent_counted_loops(&mut func);
    assert_eq!(fused, 0, "L2 reading tmp[j - 1] must NOT fuse");
    assert_eq!(func, original);
}

#[test]
fn negative_twin_different_trip_count_refuses_fusion() {
    let mut func = build_two_loop_function(false, false, true, false);
    let original = func.clone();

    let fused = fuse_adjacent_counted_loops(&mut func);
    assert_eq!(fused, 0, "mismatched bounds 0..n vs 0..m must NOT fuse");
    assert_eq!(func, original);
}

#[test]
fn exit_float_policy_preserves_header_operands() {
    use semantic_vocabulary::{IeeeFloatFormat, IeeeFloatValue};
    use terminal_psi::FloatResultPolicy;

    for saturating in [false, true] {
        let mut function = build_two_loop_function(false, false, false, false);
        let raw_result = val(90);
        // Isolate the two dependencies. For saturation only the predicate
        // comes from the eliminated header, while the raw value dominates it.
        let (block, policy) = if saturating {
            let Some(AbstractOperation::Conditional { condition, .. }) =
                function.blocks[4].operations.last()
            else {
                panic!("expected consumer branch")
            };
            (
                0,
                FloatResultPolicy::Saturating {
                    raw_result,
                    eligible: *condition,
                },
            )
        } else {
            (4, FloatResultPolicy::Trapping { raw_result })
        };
        function.blocks[block].operations.insert(
            0,
            AbstractOperation::IeeeFloatConstant {
                psi_operation: op_id(90),
                result: raw_result,
                value: IeeeFloatValue::Binary32(0),
            },
        );
        function.blocks[6].operations.insert(
            0,
            AbstractOperation::FloatResultPolicy {
                psi_operation: op_id(91),
                result: val(91),
                format: IeeeFloatFormat::Binary32,
                policy,
            },
        );
        let original = function.clone();
        assert_eq!(fuse_adjacent_counted_loops(&mut function), 0, "{policy:?}");
        assert_eq!(function, original);
    }
}

#[test]
fn exit_float_policy_remaps_each_input_once_in_operand_order() {
    use terminal_psi::FloatResultPolicy;

    let replacements = [(val(1), val(2)), (val(2), val(1_000_001))]
        .into_iter()
        .collect();
    for (policy, expected) in [
        (
            FloatResultPolicy::Trapping { raw_result: val(1) },
            &[val(2)][..],
        ),
        (
            FloatResultPolicy::Saturating {
                raw_result: val(1),
                eligible: val(2),
            },
            &[val(1_000_001), val(2)],
        ),
        (
            FloatResultPolicy::Saturating {
                raw_result: val(3),
                eligible: val(1_000_001),
            },
            &[val(1_000_001), val(3)],
        ),
    ] {
        let mut operation = AbstractOperation::FloatResultPolicy {
            psi_operation: op_id(91),
            result: val(91),
            format: semantic_vocabulary::IeeeFloatFormat::Binary32,
            policy,
        };
        substitute_op(&mut operation, &replacements, &FlatMap::new());
        let mut inputs = Vec::new();
        visit_used_scalar_values(&operation, |value| inputs.push(value));
        assert_eq!(inputs, expected);
    }
}

#[test]
fn trapping_exit_arithmetic_preserves_header_operands() {
    use terminal_psi::TrappingIntegerOperation::{Divide, Remainder};

    for operation in [
        Divide {
            left: val(90),
            right: val(1),
        },
        Remainder {
            left: val(1),
            right: val(90),
        },
    ] {
        let mut function = build_two_loop_function(false, false, false, false);
        function.blocks[4].operations.insert(
            0,
            AbstractOperation::IntegerConstant {
                psi_operation: op_id(90),
                observed: None,
                result: val(90),
                scalar_type: u64_ty(),
                value: IntegerValue::Unsigned(2),
            },
        );
        function.blocks[6].operations.insert(
            0,
            AbstractOperation::TrappingInteger {
                psi_operation: op_id(91),
                result: val(91),
                scalar_type: u64_int(),
                operand_type: u64_int(),
                operation,
            },
        );
        let original = function.clone();
        assert_eq!(fuse_adjacent_counted_loops(&mut function), 0);
        assert_eq!(function, original);
    }
}

#[test]
fn trapping_exit_arithmetic_remaps_the_final_counter() {
    use terminal_psi::TrappingIntegerOperation::Divide;

    let mut function = build_two_loop_function(false, false, false, false);
    let producer = function.block(blk(2)).unwrap().parameters[0].value;
    let consumer = function.block(blk(5)).unwrap().parameters[0].value;
    function.blocks[6].operations.insert(
        0,
        AbstractOperation::TrappingInteger {
            psi_operation: op_id(91),
            result: val(91),
            scalar_type: u64_int(),
            operand_type: u64_int(),
            operation: Divide {
                left: consumer,
                right: val(1),
            },
        },
    );
    assert_eq!(fuse_adjacent_counted_loops(&mut function), 1);
    let AbstractOperation::TrappingInteger { operation, .. } =
        function.block(blk(7)).unwrap().operations[0]
    else {
        panic!("expected exit division")
    };
    assert_eq!(
        operation,
        Divide {
            left: producer,
            right: val(1)
        }
    );
}

#[test]
fn consumer_must_observe_the_producer_exit_predicate() {
    let condition = val(5);
    let negated = val(90);
    let invariant = val(91);
    for (predicate, expected_fusions) in [(condition, 0), (negated, 0), (invariant, 1)] {
        let mut function = build_two_loop_function(false, false, false, false);
        let header = &mut function.blocks[1].operations;
        header.insert(
            1,
            AbstractOperation::BooleanNot {
                result_type: semantic_vocabulary::ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                ),
                psi_operation: op_id(90),
                result: negated,
                operand: condition,
            },
        );
        header.insert(
            2,
            AbstractOperation::IntegerLessThan {
                result_type: semantic_vocabulary::ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                ),
                psi_operation: op_id(91),
                result: invariant,
                left: val(1),
                right: val(2),
            },
        );
        function.blocks[5].operations.insert(
            0,
            AbstractOperation::BooleanNot {
                result_type: semantic_vocabulary::ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                ),
                psi_operation: op_id(92),
                result: val(92),
                operand: predicate,
            },
        );
        let original = function.clone();
        assert_eq!(
            fuse_adjacent_counted_loops(&mut function),
            expected_fusions,
            "{predicate:?}"
        );
        if expected_fusions == 0 {
            assert_eq!(function, original);
        }
    }
}

#[test]
fn final_producer_counter_cannot_move_before_or_into_the_producer() {
    for block in [blk(4), blk(6)] {
        let mut function = build_two_loop_function(false, false, false, false);
        let counter = function.block(blk(2)).unwrap().parameters[0].value;
        let operations = &mut function
            .blocks
            .iter_mut()
            .find(|candidate| candidate.block == block)
            .unwrap()
            .operations;
        operations.insert(
            0,
            AbstractOperation::IntegerLessThan {
                result_type: semantic_vocabulary::ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                ),
                psi_operation: op_id(99),
                result: val(99),
                left: counter,
                right: val(1),
            },
        );
        let original = function.clone();
        assert_eq!(fuse_adjacent_counted_loops(&mut function), 0, "{block:?}");
        assert_eq!(function, original);
    }
}

#[test]
fn consumer_parameter_distinguishes_the_final_counter_from_an_invariant() {
    for (argument, expected) in [(val(4), 0), (val(1), 1)] {
        let mut function = build_two_loop_function(false, false, false, false);
        let parameter = val(98);
        let AbstractOperation::Conditional { when_true, .. } =
            function.blocks[4].operations.last_mut().unwrap()
        else {
            panic!("expected consumer header")
        };
        when_true.bindings.push(ValueBinding {
            parameter,
            argument,
            scalar_type: u64_ty(),
        });
        let consumer = &mut function.blocks[5];
        consumer.parameters.push(AbstractParameter {
            value: parameter,
            scalar_type: u64_ty(),
        });
        consumer.operations.insert(
            0,
            AbstractOperation::IntegerLessThan {
                result_type: semantic_vocabulary::ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                ),
                psi_operation: op_id(99),
                result: val(99),
                left: parameter,
                right: val(1),
            },
        );
        assert_eq!(
            fuse_adjacent_counted_loops(&mut function),
            expected,
            "{argument:?}"
        );
    }
}

#[test]
fn exit_call_keeps_argument_order_and_remaps_each_use_of_the_final_counter() {
    let mut function = build_two_loop_function(false, false, false, false);
    let producer = function.block(blk(2)).unwrap().parameters[0].value;
    let consumer = function.block(blk(5)).unwrap().parameters[0].value;
    function.blocks[6].operations.insert(
        0,
        AbstractOperation::CallStructural {
            psi_operation: op_id(99),
            suspension_crossing: None,
            callee: AbstractCallTarget::Machine(MachineId::new(2).unwrap()),
            opening: None,
            arguments: vec![consumer, val(1), consumer],
            structural_arguments: Vec::new(),
            claim_transfers: Vec::new(),
            result: AbstractStructuralCallResult::Scalar(AbstractResult {
                value: val(99),
                scalar_type: u64_ty(),
            }),
            requirement_obligations: Vec::new(),
            crash_continuations: Vec::new(),
        },
    );
    assert_eq!(fuse_adjacent_counted_loops(&mut function), 1);
    let AbstractOperation::CallStructural { arguments, .. } =
        &function.block(blk(7)).unwrap().operations[0]
    else {
        panic!("expected exit call")
    };
    assert_eq!(arguments, &[producer, val(1), producer]);
}

#[test]
fn exit_indirect_call_remaps_selector_arguments_and_indexed_place() {
    let mut argument = whole_arg(place(3));
    argument.path.push(StructuralPathSegment::RuntimeIndex {
        index: val(4),
        obligation: obl(1),
    });
    let mut call = AbstractOperation::CallStructural {
        psi_operation: op_id(99),
        suspension_crossing: None,
        callee: AbstractCallTarget::Callable {
            callee: val(1),
            contract: semantic_vocabulary::CallableContractId::new(1).unwrap(),
        },
        opening: None,
        arguments: vec![val(2), val(4)],
        structural_arguments: vec![argument],
        claim_transfers: Vec::new(),
        result: AbstractStructuralCallResult::Unit,
        requirement_obligations: Vec::new(),
        crash_continuations: Vec::new(),
    };
    let values = [(val(1), val(5)), (val(4), val(6))].into_iter().collect();
    let places = [(
        place(3),
        PlaceTarget {
            place: place(7),
            param_decl: None,
        },
    )]
    .into_iter()
    .collect();
    assert!(substitute_op(&mut call, &values, &places));
    let mut inputs = Vec::new();
    visit_used_scalar_values(&call, |value| inputs.push(value));
    assert_eq!(inputs, [val(6), val(2), val(6), val(5)]);
    assert_eq!(call.invocation_arguments()[0].place, place(7));
    assert_eq!(call.runtime_indices(), [(val(6), obl(1))]);
}

#[test]
fn negative_twin_call_inside_loop_refuses_fusion() {
    for body in [blk(3), blk(6)] {
        let mut function = build_two_loop_function(false, false, false, false);
        let body_index = function
            .blocks
            .binary_search_by_key(&body, |block| block.block)
            .unwrap();
        function.blocks[body_index].operations.insert(
            0,
            AbstractOperation::CallStructural {
                psi_operation: op_id(99),
                suspension_crossing: None,
                callee: AbstractCallTarget::Machine(MachineId::new(2).unwrap()),
                opening: None,
                arguments: Vec::new(),
                structural_arguments: Vec::new(),
                claim_transfers: Vec::new(),
                result: AbstractStructuralCallResult::Scalar(AbstractResult {
                    value: val(99),
                    scalar_type: u64_ty(),
                }),
                requirement_obligations: Vec::new(),
                crash_continuations: Vec::new(),
            },
        );
        let original = function.clone();
        assert_eq!(fuse_adjacent_counted_loops(&mut function), 0);
        assert_eq!(function, original);
    }
}

#[test]
fn negative_twin_trapping_sum_refuses_fusion() {
    let mut function = build_two_loop_function(false, false, false, false);
    let sum = function
        .blocks
        .iter_mut()
        .flat_map(|block| &mut block.operations)
        .find(|operation| operation.psi_operation() == Some(op_id(6)))
        .expect("producer sum");
    let AbstractOperation::IntegerArithmetic {
        psi_operation,
        result,
        scalar_type,
        left,
        right,
        ..
    } = *sum
    else {
        panic!("expected producer addition")
    };
    *sum = AbstractOperation::TrappingInteger {
        psi_operation,
        result,
        scalar_type,
        operand_type: scalar_type,
        operation: terminal_psi::TrappingIntegerOperation::Add { left, right },
    };
    let original = function.clone();
    assert_eq!(fuse_adjacent_counted_loops(&mut function), 0);
    assert_eq!(function, original);
}

fn build_tail_chained_machines(shift_l2_read: bool) -> Vec<AbstractFunction> {
    // Machine 1 (entry): calls Machine 2 (L1) with (n, 0) and (a, b, tmp, dst).
    // Machine 2 (L1): 0..n { tmp[i] = a[i] +% b[i]; } then tail-calls Machine 3 (L2) with (n, 0) and (tmp, dst).
    // Machine 3 (L2): 0..n { dst[j] = tmp[j or j+1] *% 2; } then ReturnUnit.
    let m_entry = MachineId::new(1).unwrap();
    let m_l1 = MachineId::new(2).unwrap();
    let m_l2 = MachineId::new(3).unwrap();

    let f_entry = AbstractFunction {
        machine: m_entry,
        attachment: None,
        entry: blk(1),
        parameters: std::sync::Arc::from([AbstractParameter {
            value: val(1),
            scalar_type: u64_ty(),
        }]),
        structural_parameters: std::sync::Arc::from([
            param_decl(place(1), 0, StructuralAccess::SharedBorrow),
            param_decl(place(2), 1, StructuralAccess::SharedBorrow),
            param_decl(place(3), 2, StructuralAccess::MutableBorrow),
            param_decl(place(4), 3, StructuralAccess::MutableBorrow),
        ]),
        result: AbstractFunctionResult::Unit,
        entry_claims: std::sync::Arc::from([]),
        block_entry_claims: std::sync::Arc::from([]),
        published_service_ceiling: std::sync::Arc::from([]),
        blocks: vec![AbstractBlock {
            block: blk(1),
            structural_parameters: Vec::new(),
            parameters: Vec::new(),
            operations: vec![
                AbstractOperation::IntegerConstant {
                    psi_operation: op_id(1),
                    observed: None,
                    result: val(2),
                    scalar_type: u64_ty(),
                    value: IntegerValue::Unsigned(0),
                },
                AbstractOperation::CallStructural {
                    psi_operation: op_id(2),
                    suspension_crossing: None,
                    callee: AbstractCallTarget::Machine(m_l1),
                    opening: None,
                    arguments: vec![val(1), val(2)],
                    structural_arguments: vec![
                        whole_arg(place(1)),
                        whole_arg(place(2)),
                        whole_arg(place(3)),
                        whole_arg(place(4)),
                    ],
                    claim_transfers: Vec::new(),
                    result: AbstractStructuralCallResult::Unit,
                    requirement_obligations: Vec::new(),
                    crash_continuations: Vec::new(),
                },
                AbstractOperation::ReturnUnit {
                    psi_edge: edge(1),
                    cleanup_actions: Vec::new(),
                },
            ],
        }],
        place_facts: Default::default(),
        inlined_origins: Default::default(),
        secret_values: Default::default(),
    };

    let f_l1 = AbstractFunction {
        machine: m_l1,
        attachment: None,
        entry: blk(1),
        parameters: std::sync::Arc::from([
            AbstractParameter {
                value: val(1),
                scalar_type: u64_ty(),
            },
            AbstractParameter {
                value: val(2),
                scalar_type: u64_ty(),
            },
        ]),
        structural_parameters: std::sync::Arc::from([
            param_decl(place(1), 0, StructuralAccess::SharedBorrow),
            param_decl(place(2), 1, StructuralAccess::SharedBorrow),
            param_decl(place(3), 2, StructuralAccess::MutableBorrow),
            param_decl(place(4), 3, StructuralAccess::MutableBorrow),
        ]),
        result: AbstractFunctionResult::Unit,
        entry_claims: std::sync::Arc::from([]),
        block_entry_claims: std::sync::Arc::from([]),
        published_service_ceiling: std::sync::Arc::from([]),
        blocks: vec![
            AbstractBlock {
                block: blk(1),
                structural_parameters: Vec::new(),
                parameters: Vec::new(),
                operations: vec![AbstractOperation::Jump {
                    psi_edge: edge(1),
                    target: blk(2),
                    bindings: vec![
                        ValueBinding {
                            parameter: val(3),
                            argument: val(1),
                            scalar_type: u64_ty(),
                        },
                        ValueBinding {
                            parameter: val(4),
                            argument: val(2),
                            scalar_type: u64_ty(),
                        },
                    ],
                    structural_bindings: Vec::new(),
                    cleanup_actions: Vec::new(),
                }],
            },
            AbstractBlock {
                block: blk(2),
                structural_parameters: Vec::new(),
                parameters: vec![
                    AbstractParameter {
                        value: val(3),
                        scalar_type: u64_ty(),
                    },
                    AbstractParameter {
                        value: val(4),
                        scalar_type: u64_ty(),
                    },
                ],
                operations: vec![
                    AbstractOperation::IntegerLessThan {
                        result_type: semantic_vocabulary::ScalarType::BooleanBits(
                            semantic_vocabulary::BooleanWidth::BYTE,
                        ),
                        psi_operation: op_id(1),
                        result: val(5),
                        left: val(4),
                        right: val(3),
                    },
                    AbstractOperation::Conditional {
                        condition: val(5),
                        when_true: AbstractSuccessor {
                            psi_edge: edge(2),
                            target: blk(3),
                            bindings: Vec::new(),
                            structural_bindings: Vec::new(),
                            cleanup_actions: Vec::new(),
                        },
                        when_false: AbstractSuccessor {
                            psi_edge: edge(3),
                            target: blk(4),
                            bindings: Vec::new(),
                            structural_bindings: Vec::new(),
                            cleanup_actions: Vec::new(),
                        },
                    },
                ],
            },
            AbstractBlock {
                block: blk(3),
                structural_parameters: Vec::new(),
                parameters: Vec::new(),
                operations: vec![
                    AbstractOperation::ByteSequenceRead {
                        psi_operation: op_id(2),
                        result: AbstractResult {
                            value: val(6),
                            scalar_type: u8_ty(),
                        },
                        source: whole_arg(place(1)),
                        index: val(4),
                        length: val(3),
                        obligation: obl(1),
                    },
                    AbstractOperation::ByteSequenceRead {
                        psi_operation: op_id(3),
                        result: AbstractResult {
                            value: val(7),
                            scalar_type: u8_ty(),
                        },
                        source: whole_arg(place(2)),
                        index: val(4),
                        length: val(3),
                        obligation: obl(2),
                    },
                    AbstractOperation::IntegerArithmetic {
                        psi_operation: op_id(4),
                        result: val(8),
                        scalar_type: u8_int(),
                        arithmetic: wrap_arith(IntegerArithmeticOperator::Add),
                        left: val(6),
                        right: val(7),
                    },
                    AbstractOperation::ByteSequenceWrite {
                        psi_operation: op_id(5),
                        destination: whole_arg(place(3)),
                        index: val(4),
                        value: val(8),
                        length: val(3),
                        obligation: obl(3),
                    },
                    AbstractOperation::IntegerConstant {
                        psi_operation: op_id(6),
                        observed: None,
                        result: val(9),
                        scalar_type: u64_ty(),
                        value: IntegerValue::Unsigned(1),
                    },
                    AbstractOperation::IntegerArithmetic {
                        psi_operation: op_id(7),
                        result: val(10),
                        scalar_type: u64_int(),
                        arithmetic: wrap_arith(IntegerArithmeticOperator::Add),
                        left: val(4),
                        right: val(9),
                    },
                    AbstractOperation::Jump {
                        psi_edge: edge(4),
                        target: blk(2),
                        bindings: vec![
                            ValueBinding {
                                parameter: val(3),
                                argument: val(3),
                                scalar_type: u64_ty(),
                            },
                            ValueBinding {
                                parameter: val(4),
                                argument: val(10),
                                scalar_type: u64_ty(),
                            },
                        ],
                        structural_bindings: Vec::new(),
                        cleanup_actions: Vec::new(),
                    },
                ],
            },
            AbstractBlock {
                block: blk(4),
                structural_parameters: Vec::new(),
                parameters: Vec::new(),
                operations: vec![
                    AbstractOperation::IntegerConstant {
                        psi_operation: op_id(8),
                        observed: None,
                        result: val(11),
                        scalar_type: u64_ty(),
                        value: IntegerValue::Unsigned(0),
                    },
                    AbstractOperation::CallStructural {
                        psi_operation: op_id(9),
                        suspension_crossing: None,
                        callee: AbstractCallTarget::Machine(m_l2),
                        opening: None,
                        arguments: vec![val(3), val(11)],
                        structural_arguments: vec![whole_arg(place(3)), whole_arg(place(4))],
                        claim_transfers: Vec::new(),
                        result: AbstractStructuralCallResult::Unit,
                        requirement_obligations: Vec::new(),
                        crash_continuations: Vec::new(),
                    },
                    AbstractOperation::ReturnUnit {
                        psi_edge: edge(5),
                        cleanup_actions: Vec::new(),
                    },
                ],
            },
        ],
        place_facts: Default::default(),
        inlined_origins: Default::default(),
        secret_values: Default::default(),
    };

    let mut l2_body_ops = Vec::new();
    let read_index = if shift_l2_read {
        l2_body_ops.push(AbstractOperation::IntegerConstant {
            psi_operation: op_id(20),
            observed: None,
            result: val(20),
            scalar_type: u64_ty(),
            value: IntegerValue::Unsigned(1),
        });
        l2_body_ops.push(AbstractOperation::IntegerArithmetic {
            psi_operation: op_id(21),
            result: val(21),
            scalar_type: u64_int(),
            arithmetic: wrap_arith(IntegerArithmeticOperator::Add),
            left: val(4),
            right: val(20),
        });
        val(21)
    } else {
        val(4)
    };
    l2_body_ops.extend([
        AbstractOperation::ByteSequenceRead {
            psi_operation: op_id(2),
            result: AbstractResult {
                value: val(6),
                scalar_type: u8_ty(),
            },
            source: whole_arg(place(1)),
            index: read_index,
            length: val(3),
            obligation: obl(1),
        },
        AbstractOperation::IntegerConstant {
            psi_operation: op_id(3),
            observed: None,
            result: val(7),
            scalar_type: u8_ty(),
            value: IntegerValue::Unsigned(2),
        },
        AbstractOperation::IntegerArithmetic {
            psi_operation: op_id(4),
            result: val(8),
            scalar_type: u8_int(),
            arithmetic: wrap_arith(IntegerArithmeticOperator::Multiply),
            left: val(6),
            right: val(7),
        },
        AbstractOperation::ByteSequenceWrite {
            psi_operation: op_id(5),
            destination: whole_arg(place(2)),
            index: val(4),
            value: val(8),
            length: val(3),
            obligation: obl(2),
        },
        AbstractOperation::IntegerConstant {
            psi_operation: op_id(6),
            observed: None,
            result: val(9),
            scalar_type: u64_ty(),
            value: IntegerValue::Unsigned(1),
        },
        AbstractOperation::IntegerArithmetic {
            psi_operation: op_id(7),
            result: val(10),
            scalar_type: u64_int(),
            arithmetic: wrap_arith(IntegerArithmeticOperator::Add),
            left: val(4),
            right: val(9),
        },
        AbstractOperation::Jump {
            psi_edge: edge(4),
            target: blk(2),
            bindings: vec![
                ValueBinding {
                    parameter: val(3),
                    argument: val(3),
                    scalar_type: u64_ty(),
                },
                ValueBinding {
                    parameter: val(4),
                    argument: val(10),
                    scalar_type: u64_ty(),
                },
            ],
            structural_bindings: Vec::new(),
            cleanup_actions: Vec::new(),
        },
    ]);

    let f_l2 = AbstractFunction {
        machine: m_l2,
        attachment: None,
        entry: blk(1),
        parameters: std::sync::Arc::from([
            AbstractParameter {
                value: val(1),
                scalar_type: u64_ty(),
            },
            AbstractParameter {
                value: val(2),
                scalar_type: u64_ty(),
            },
        ]),
        structural_parameters: std::sync::Arc::from([
            param_decl(place(1), 0, StructuralAccess::MutableBorrow),
            param_decl(place(2), 1, StructuralAccess::MutableBorrow),
        ]),
        result: AbstractFunctionResult::Unit,
        entry_claims: std::sync::Arc::from([]),
        block_entry_claims: std::sync::Arc::from([]),
        published_service_ceiling: std::sync::Arc::from([]),
        blocks: vec![
            AbstractBlock {
                block: blk(1),
                structural_parameters: Vec::new(),
                parameters: Vec::new(),
                operations: vec![AbstractOperation::Jump {
                    psi_edge: edge(1),
                    target: blk(2),
                    bindings: vec![
                        ValueBinding {
                            parameter: val(3),
                            argument: val(1),
                            scalar_type: u64_ty(),
                        },
                        ValueBinding {
                            parameter: val(4),
                            argument: val(2),
                            scalar_type: u64_ty(),
                        },
                    ],
                    structural_bindings: Vec::new(),
                    cleanup_actions: Vec::new(),
                }],
            },
            AbstractBlock {
                block: blk(2),
                structural_parameters: Vec::new(),
                parameters: vec![
                    AbstractParameter {
                        value: val(3),
                        scalar_type: u64_ty(),
                    },
                    AbstractParameter {
                        value: val(4),
                        scalar_type: u64_ty(),
                    },
                ],
                operations: vec![
                    AbstractOperation::IntegerLessThan {
                        result_type: semantic_vocabulary::ScalarType::BooleanBits(
                            semantic_vocabulary::BooleanWidth::BYTE,
                        ),
                        psi_operation: op_id(1),
                        result: val(5),
                        left: val(4),
                        right: val(3),
                    },
                    AbstractOperation::Conditional {
                        condition: val(5),
                        when_true: AbstractSuccessor {
                            psi_edge: edge(2),
                            target: blk(3),
                            bindings: Vec::new(),
                            structural_bindings: Vec::new(),
                            cleanup_actions: Vec::new(),
                        },
                        when_false: AbstractSuccessor {
                            psi_edge: edge(3),
                            target: blk(4),
                            bindings: Vec::new(),
                            structural_bindings: Vec::new(),
                            cleanup_actions: Vec::new(),
                        },
                    },
                ],
            },
            AbstractBlock {
                block: blk(3),
                structural_parameters: Vec::new(),
                parameters: Vec::new(),
                operations: l2_body_ops,
            },
            AbstractBlock {
                block: blk(4),
                structural_parameters: Vec::new(),
                parameters: Vec::new(),
                operations: vec![AbstractOperation::ReturnUnit {
                    psi_edge: edge(5),
                    cleanup_actions: Vec::new(),
                }],
            },
        ],
        place_facts: Default::default(),
        inlined_origins: Default::default(),
        secret_values: Default::default(),
    };

    vec![f_entry, f_l1, f_l2]
}

#[test]
fn positive_twin_tail_chained_loop_machines_fuse_and_forward_ssa() {
    let mut functions = build_tail_chained_machines(false);
    let entry = MachineId::new(1).unwrap();

    let fused = fuse_tail_chained_loop_machines::<optimization_core::function_ranges::SingleRange>(
        &mut functions,
        entry,
        &[],
    );
    assert_eq!(fused, 1);

    // L1's exit block no longer calls L2.
    let l1_exit = functions[1].block(blk(4)).unwrap();
    assert!(
        !l1_exit
            .operations
            .iter()
            .any(|op| matches!(op, AbstractOperation::CallStructural { .. })),
        "tail call to L2 must be removed after fusion"
    );

    // L1's body now writes both tmp[i] and dst[i], with zero reload of tmp[i].
    let l1_body = functions[1].block(blk(3)).unwrap();
    let tmp_reads = l1_body
        .operations
        .iter()
        .filter(|op| {
            matches!(
                op,
                AbstractOperation::ByteSequenceRead { source, .. } if source.place == place(3)
            )
        })
        .count();
    assert_eq!(
        tmp_reads, 0,
        "redundant tmp[i] load must be forwarded in SSA"
    );
    let destination_writes = l1_body
        .operations
        .iter()
        .filter(|op| {
            matches!(
                op,
                AbstractOperation::ByteSequenceWrite { destination, .. }
                    if destination.place == place(4)
            )
        })
        .count();
    assert_eq!(
        destination_writes, 1,
        "dst[i] store must be fused into L1 body"
    );
}

#[test]
fn dynamic_selection_exposes_every_loop_producer() {
    let mut functions = build_tail_chained_machines(false);
    let entry = functions[0].machine;
    let mut selector = functions[0].clone();
    selector.machine = MachineId::new(101).unwrap();
    selector.blocks[0].operations.insert(
        0,
        AbstractOperation::SelectMachine {
            psi_operation: op_id(3),
            result: AbstractResult {
                value: val(3),
                scalar_type: semantic_vocabulary::ScalarType::Callable(
                    semantic_vocabulary::CallableContractId::new(1).unwrap(),
                ),
            },
            descriptor: semantic_vocabulary::MachineDescriptorId::new(1).unwrap(),
        },
    );
    functions.push(selector);

    let original = functions.clone();
    assert_eq!(
        fuse_tail_chained_loop_machines::<optimization_core::function_ranges::SingleRange>(
            &mut functions,
            entry,
            &[],
        ),
        0
    );
    assert_eq!(functions, original);
}

#[test]
fn tail_chain_checks_every_caller_even_outside_the_entry_closure() {
    let mut functions = build_tail_chained_machines(false);
    let mut dormant = functions[0].clone();
    dormant.machine = MachineId::new(u64::MAX - 1).unwrap();
    let AbstractOperation::IntegerConstant { value, .. } = &mut dormant.blocks[0].operations[0]
    else {
        panic!("expected the induction argument");
    };
    *value = IntegerValue::Unsigned(1);
    functions.push(dormant);
    let original = functions.clone();
    let entry = functions[0].machine;
    assert_eq!(
        fuse_tail_chained_loop_machines::<optimization_core::function_ranges::SingleRange>(
            &mut functions,
            entry,
            &[],
        ),
        0
    );
    assert_eq!(functions, original);
}

#[test]
fn negative_twin_tail_chained_shifted_stencil_refuses_fusion() {
    let mut functions = build_tail_chained_machines(true);
    let original = functions.clone();
    let entry = MachineId::new(1).unwrap();

    let fused = fuse_tail_chained_loop_machines::<optimization_core::function_ranges::SingleRange>(
        &mut functions,
        entry,
        &[],
    );
    assert_eq!(fused, 0, "shifted stencil tmp[j + 1] must NOT fuse");
    assert_eq!(functions, original);
}

fn block_mut(function: &mut AbstractFunction, target: BlockId) -> &mut AbstractBlock {
    function
        .blocks
        .iter_mut()
        .find(|block| block.block == target)
        .expect("test block exists")
}

#[test]
fn negative_tail_chain_refuses_unmapped_f2_header_value_in_body() {
    let mut functions = build_tail_chained_machines(false);
    let entry = MachineId::new(1).unwrap();
    // Define a constant in L2's entry block and consume it in L2's body.
    // Without explicit cross-block remapping, raw ValueId(99) would leak into F1.
    let l2_entry = block_mut(&mut functions[2], blk(1));
    let entry_term = l2_entry.operations.pop().unwrap();
    l2_entry
        .operations
        .push(AbstractOperation::IntegerConstant {
            psi_operation: op_id(90),
            observed: None,
            result: val(99),
            scalar_type: u8_ty(),
            value: IntegerValue::Unsigned(7),
        });
    l2_entry.operations.push(entry_term);

    let l2_body = block_mut(&mut functions[2], blk(3));
    let mut rewrote_multiply = false;
    for operation in &mut l2_body.operations {
        if let AbstractOperation::IntegerArithmetic { right, .. } = operation
            && *right == val(7)
        {
            *right = val(99);
            rewrote_multiply = true;
        }
    }
    assert!(rewrote_multiply);
    let original = functions.clone();
    let fused = fuse_tail_chained_loop_machines::<optimization_core::function_ranges::SingleRange>(
        &mut functions,
        entry,
        &[],
    );
    assert_eq!(
        fused, 0,
        "unmapped F2 entry/header scalar value used in F2 body must refuse fusion"
    );
    assert_eq!(functions, original);
}

#[test]
fn negative_tail_chain_refuses_passing_l1_exit_counter_as_l2_invariant() {
    let mut functions = build_tail_chained_machines(false);
    let entry = MachineId::new(1).unwrap();
    // Add a third scalar parameter `extra` to L2, passed L1's exit counter `val(4)`
    // (`l1.iv_header`, which equals `n` on exit, not the loop-body IV `0..n-1`).
    let l2 = &mut functions[2];
    let mut second_loop_parameters = l2.parameters.to_vec();
    second_loop_parameters.push(AbstractParameter {
        value: val(50),
        scalar_type: u64_ty(),
    });
    l2.parameters = second_loop_parameters.into();
    if let Some(AbstractOperation::Jump { bindings, .. }) =
        block_mut(l2, blk(1)).operations.last_mut()
    {
        bindings.push(ValueBinding {
            parameter: val(51),
            argument: val(50),
            scalar_type: u64_ty(),
        });
    }
    block_mut(l2, blk(2)).parameters.push(AbstractParameter {
        value: val(51),
        scalar_type: u64_ty(),
    });
    if let Some(AbstractOperation::Jump { bindings, .. }) =
        block_mut(l2, blk(3)).operations.last_mut()
    {
        bindings.push(ValueBinding {
            parameter: val(51),
            argument: val(51),
            scalar_type: u64_ty(),
        });
    }
    // Pass `l1.iv_header` (`val(4)`) as L2's `extra` argument in L1's exit tail call.
    for operation in &mut block_mut(&mut functions[1], blk(4)).operations {
        if let AbstractOperation::CallStructural { arguments, .. } = operation {
            arguments.push(val(4));
        }
    }
    let original = functions.clone();
    let fused = fuse_tail_chained_loop_machines::<optimization_core::function_ranges::SingleRange>(
        &mut functions,
        entry,
        &[],
    );
    assert_eq!(
        fused, 0,
        "passing L1 exit counter as an L2 loop-invariant argument must refuse fusion"
    );
    assert_eq!(functions, original);
}

#[test]
fn negative_tail_chain_refuses_exposed_provider_or_callable_producer() {
    let mut functions = build_tail_chained_machines(false);
    let entry = MachineId::new(1).unwrap();
    let l1_machine = functions[1].machine;
    let original = functions.clone();
    let fused = fuse_tail_chained_loop_machines::<optimization_core::function_ranges::SingleRange>(
        &mut functions,
        entry,
        &[l1_machine],
    );
    assert_eq!(
        fused, 0,
        "externally exposed producer machine must refuse tail-chain fusion"
    );
    assert_eq!(functions, original);
}

#[test]
fn negative_tail_chain_refuses_f2_body_using_iv2_next() {
    let mut functions = build_tail_chained_machines(false);
    let entry = MachineId::new(1).unwrap();
    // Use `l2.iv_next` (`val(10)`) inside a surviving L2 body operation (e.g., as a
    // length operand) so skipping `iv2_next` would leave a dangling reference in F1.
    let l2_body = block_mut(&mut functions[2], blk(3));
    let mut rewrote_write = false;
    for operation in &mut l2_body.operations {
        if let AbstractOperation::ByteSequenceWrite { length, .. } = operation {
            *length = val(10);
            rewrote_write = true;
        }
    }
    assert!(rewrote_write);
    let original = functions.clone();
    let fused = fuse_tail_chained_loop_machines::<optimization_core::function_ranges::SingleRange>(
        &mut functions,
        entry,
        &[],
    );
    assert_eq!(
        fused, 0,
        "F2 body op consuming skipped iv2_next must refuse fusion"
    );
    assert_eq!(functions, original);
}

#[test]
fn flat_map_cross_loop_dependence_matches_exact_pairwise_semantics() {
    let kinds = [AccessKind::Read, AccessKind::Write];
    let indices = [IndexKind::Iv, IndexKind::Other];
    let mut all_access_kinds = Vec::new();
    for kind in kinds {
        for index in indices {
            all_access_kinds.push(MemoryAccess {
                root_place: place(1),
                index,
                kind,
            });
        }
    }
    // Exhaustively compare all 2^4 x 2^4 non-empty subsets of access kinds on one place.
    for mask1 in 1usize..16 {
        let mut b1 = Vec::new();
        let mut flags = FlatMap::new();
        for (bit, acc) in all_access_kinds.iter().enumerate() {
            if (mask1 & (1 << bit)) != 0 {
                b1.push(MemoryAccess {
                    root_place: acc.root_place,
                    index: acc.index,
                    kind: acc.kind,
                });
                record_loop1_access_flags(&mut flags, acc);
            }
        }
        for mask2 in 1usize..16 {
            let mut b2 = Vec::new();
            let mut fast_conflict = false;
            for (bit, acc) in all_access_kinds.iter().enumerate() {
                if (mask2 & (1 << bit)) != 0 {
                    b2.push(MemoryAccess {
                        root_place: acc.root_place,
                        index: acc.index,
                        kind: acc.kind,
                    });
                    if loop2_access_has_dependence_conflict(&flags, acc) {
                        fast_conflict = true;
                    }
                }
            }
            let mut pairwise_conflict = false;
            for a1 in &b1 {
                for a2 in &b2 {
                    if a1.root_place == a2.root_place
                        && !(a1.kind == AccessKind::Read && a2.kind == AccessKind::Read)
                        && (a1.index != IndexKind::Iv || a2.index != IndexKind::Iv)
                    {
                        pairwise_conflict = true;
                    }
                }
            }
            assert_eq!(
                fast_conflict, pairwise_conflict,
                "mismatch for mask1={mask1:#b}, mask2={mask2:#b}"
            );
        }
    }
}

#[test]
fn substitute_and_visit_cover_non_loop_surviving_block_operations() {
    let val_map = [(val(1), val(11)), (val(2), val(12)), (val(3), val(13))]
        .into_iter()
        .collect();
    let place_map = [(
        place(4),
        PlaceTarget {
            place: place(14),
            param_decl: None,
        },
    )]
    .into_iter()
    .collect();

    // NearestIeeeFloatFusedMultiplyAdd must remap all three operands.
    let mut fma = AbstractOperation::NearestIeeeFloatFusedMultiplyAdd {
        psi_operation: op_id(1),
        result: val(20),
        format: semantic_vocabulary::IeeeFloatFormat::Binary64,
        left: val(1),
        right: val(2),
        addend: val(3),
    };
    assert!(substitute_op(&mut fma, &val_map, &place_map));
    let mut used = Vec::new();
    visit_used_scalar_values(&fma, |v| used.push(v));
    assert_eq!(used, vec![val(11), val(12), val(13)]);

    // EstablishRecord must visit and remap scalar and structural field initializers.
    let mut record = AbstractOperation::EstablishRecord {
        psi_operation: op_id(2),
        result: terminal_psi::StructuralOperationResult {
            place: place(21),
            structural_type: semantic_vocabulary::StructuralTypeId::new(1).unwrap(),
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
            qualification_establishments: Vec::new().into(),
            claims: Vec::new().into(),
        },
        instantiated: abstract_operations::InstantiatedFieldTypes::default(),
        fields: vec![
            terminal_psi::RecordFieldInitializer {
                field: semantic_vocabulary::StructuralFieldId::new(1).unwrap(),
                value: RecordFieldValue::Scalar {
                    value: val(1),
                    range_obligation: None,
                },
            },
            terminal_psi::RecordFieldInitializer {
                field: semantic_vocabulary::StructuralFieldId::new(2).unwrap(),
                value: RecordFieldValue::Structural(whole_arg(place(4))),
            },
        ],
    };
    let mut record_used_before = Vec::new();
    visit_used_scalar_values(&record, |v| record_used_before.push(v));
    assert_eq!(record_used_before, vec![val(1)]);
    assert!(substitute_op(&mut record, &val_map, &place_map));
    let mut record_used_after = Vec::new();
    visit_used_scalar_values(&record, |v| record_used_after.push(v));
    assert_eq!(record_used_after, vec![val(11)]);
    let AbstractOperation::EstablishRecord { fields, .. } = &record else {
        unreachable!();
    };
    assert_eq!(
        fields[1].value,
        RecordFieldValue::Structural(whole_arg(place(14)))
    );

    // StructuralCase must remap source, successor structural bindings, and cleanup actions.
    let mut case_op = AbstractOperation::StructuralCase {
        psi_block: blk(1),
        source: place(4),
        path: Vec::new(),
        cases: vec![abstract_operations::AbstractStructuralCaseSuccessor {
            psi_edge: edge(1),
            target: blk(2),
            case: semantic_vocabulary::StructuralCaseId::new(1).unwrap(),
            payloads: Vec::new(),
            structural_bindings: vec![AbstractStructuralBinding {
                parameter: place(30),
                argument: whole_arg(place(4)),
            }],
            cleanup_actions: vec![TerminalAffineCleanupAction::DiscardRoot(place(4))],
        }],
    };
    assert!(substitute_op(&mut case_op, &val_map, &place_map));
    let AbstractOperation::StructuralCase { source, cases, .. } = &case_op else {
        unreachable!();
    };
    assert_eq!(*source, place(14));
    assert_eq!(cases[0].structural_bindings[0].argument.place, place(14));
    assert_eq!(
        cases[0].cleanup_actions[0],
        TerminalAffineCleanupAction::DiscardRoot(place(14))
    );

    // OwnedBlockParameter store destination cannot silently remap to a different block.
    let mut owned_store = AbstractOperation::WriteOnlyPrimitiveStore {
        psi_operation: op_id(3),
        destination: StructuralScalarStoreDestination::OwnedBlockParameter {
            block: blk(5),
            parameter: param_decl(place(4), 0, StructuralAccess::Owned),
        },
        path: Vec::new(),
        value: AbstractResult {
            value: val(1),
            scalar_type: u64_ty(),
        },
        range_obligation: None,
    };
    let AbstractOperation::WriteOnlyPrimitiveStore { destination, .. } = &owned_store else {
        unreachable!();
    };
    assert!(!can_substitute_store_destination(destination, &place_map));
    assert!(!substitute_op(&mut owned_store, &val_map, &place_map));
}

#[test]
fn sparse_predecessors_keep_duplicate_edges_in_source_order() {
    let mut functions = build_tail_chained_machines(false);
    let function = &mut functions[1];
    let sparse = blk(u64::MAX - 1);
    let mut sink = function.blocks.last().unwrap().clone();
    sink.block = sparse;
    sink.operations.clear();
    function.blocks.push(sink);
    let header = &mut function.blocks[1];
    let AbstractOperation::Conditional {
        when_true,
        when_false,
        ..
    } = header.operations.last_mut().unwrap()
    else {
        panic!("expected loop header")
    };
    when_true.target = sparse;
    when_false.target = sparse;
    let predecessors = build_predecessor_map(function).unwrap();
    assert_eq!(predecessors.get(&sparse).unwrap(), [blk(2), blk(2)]);
    assert_eq!(predecessors.get(&blk(2)).unwrap(), [blk(1), blk(3)]);
    assert!(predecessors.get(&blk(1)).unwrap().is_empty());
    function.blocks.pop();
    assert!(build_predecessor_map(function).is_none());
}
