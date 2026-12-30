// Support test suite for `selected_lowering::catalog`: verifies immediate
// bounds, proof-identity preservation, swapped-compare flag-reader safety,
// indexed-load memory/trap invariants, and division/remainder fault discharge.

use super::super::resolve_selected_lowering_rules;
use super::{SelectedInstructionPairRule, enabled_pair_rules_by_optimization};
use optimization_core::{
    AcceptedObligationFactIdentity, Optimization, OptimizationExecutionPhase,
    OptimizationSelections,
};
use selected_instructions::SelectedInstructionKind;
use semantic_vocabulary::{IntegerValue, ObligationId};

fn pairs_for(selection: Optimization) -> Vec<SelectedInstructionPairRule> {
    let selections = OptimizationSelections::new([selection]).unwrap();
    let phase = selections.project_phase(OptimizationExecutionPhase::SelectedLowering);
    let (_, policy) = resolve_selected_lowering_rules(&phase).unwrap();
    enabled_pair_rules_by_optimization(policy)
        .map(|(owner, pair)| {
            assert_eq!(owner, selection);
            pair
        })
        .collect()
}

#[test]
fn exact_add_preserves_both_literal_positions_and_proofs() {
    let mut pairs = pairs_for(Optimization::SelectedIncomingU12ExactAddImmediate);
    pairs.sort_by_key(|pair| pair.victim_operand());
    assert_eq!(pairs.len(), 2);
    check_exact_pair(pairs[0], 0, false);
    check_exact_pair(pairs[1], 1, false);
}

#[test]
fn exact_subtract_preserves_right_literal_and_proofs() {
    let pairs = pairs_for(Optimization::SelectedIncomingU12ExactSubtractImmediate);
    assert_eq!(pairs.len(), 1);
    check_exact_pair(pairs[0], 1, true);
}

fn check_exact_pair(pair: SelectedInstructionPairRule, literal_operand: u16, subtract: bool) {
    let mut facts = selected_instructions::SelectedPayloads::default();
    let shape = pair.operand_shape();
    assert_eq!(pair.victim_operand(), literal_operand);
    assert_eq!(shape.survivor_operand(), Some(1 - literal_operand));
    assert_eq!(shape.result_operand(pair.result()), Some(2));
    assert_eq!(pair.rewritten_row_roles(), Some((true, true)));
    for invalid in [4096, 4097, u64::MAX] {
        assert!(!pair.admits_immediate(invalid));
    }
    for value in 0..4096u64 {
        let immediate = IntegerValue::Unsigned(u128::from(value));
        assert!(
            pair.matches_producer(SelectedInstructionKind::MaterializeI64 {
                value: selected_instructions::SelectedInt64Immediate::from_integer_value(immediate)
                    .expect("selected immediate fits 64 bits")
            })
        );
        assert!(pair.admits_immediate(value));
        assert_eq!(pair.fold_immediate(value), Some(value));
        // Vary both identities independently of the consumer kind. Neither
        // may be reconstructed from the encoded immediate.
        for salt in [1u8, 173] {
            let obligation = ObligationId::new(u64::from(salt)).unwrap();
            let mut digest = [salt; 32];
            digest[8..16].copy_from_slice(&value.to_le_bytes());
            let accepted_fact = facts
                .exact_facts
                .push(AcceptedObligationFactIdentity::from_bytes(digest));
            let add = SelectedInstructionKind::ExactAddI64 {
                obligation,
                accepted_fact,
            };
            let difference = SelectedInstructionKind::ExactSubtractI64 {
                obligation,
                accepted_fact,
            };
            let (consumer, other, expected) = if subtract {
                (
                    difference,
                    add,
                    SelectedInstructionKind::ExactSubtractI64Immediate {
                        immediate:
                            selected_instructions::SelectedInt64Immediate::from_integer_value(
                                immediate,
                            )
                            .expect("selected immediate fits 64 bits"),
                        obligation,
                        accepted_fact,
                    },
                )
            } else {
                (
                    add,
                    difference,
                    SelectedInstructionKind::ExactAddI64Immediate {
                        immediate:
                            selected_instructions::SelectedInt64Immediate::from_integer_value(
                                immediate,
                            )
                            .expect("selected immediate fits 64 bits"),
                        obligation,
                        accepted_fact,
                    },
                )
            };
            assert!(pair.matches_consumer(consumer));
            assert!(!pair.matches_consumer(other));
            assert_eq!(pair.rewrite_consumer(other, value, None), None);
            assert_eq!(pair.rewrite_consumer(consumer, value, None), Some(expected));
        }
    }
}

#[test]
fn compare_preserves_operand_order_for_live_flag_readers() {
    let pairs = pairs_for(Optimization::SelectedIncomingU12CompareImmediate);
    assert_eq!(pairs.len(), 4);
    for pair in &pairs {
        for invalid in [4096, 4097, u64::MAX] {
            assert!(!pair.admits_immediate(invalid));
        }
        check_flag_readers(*pair);
    }
    for literal_operand in [0, 1] {
        for value in 0..4096u64 {
            let mut matching = pairs.iter().filter(|pair| {
                pair.victim_operand() == literal_operand && pair.admits_immediate(value)
            });
            let pair = matching.next().expect("missing comparison");
            assert!(matching.next().is_none(), "overlapping comparisons");
            let shape = pair.operand_shape();
            assert_eq!(shape.survivor_operand(), Some(1 - literal_operand));
            assert_eq!(shape.result_operand(pair.result()), None);
            assert_eq!(pair.rewritten_row_roles(), Some((true, false)));
            let immediate = IntegerValue::Unsigned(u128::from(value));
            assert!(
                pair.matches_producer(SelectedInstructionKind::MaterializeI64 {
                    value: selected_instructions::SelectedInt64Immediate::from_integer_value(
                        immediate
                    )
                    .expect("selected immediate fits 64 bits")
                })
            );
            assert!(pair.matches_consumer(SelectedInstructionKind::CompareI64));
            assert_eq!(pair.fold_immediate(value), Some(value));
            let expected = if value == 0 {
                SelectedInstructionKind::CompareI64Zero
            } else {
                SelectedInstructionKind::CompareI64Immediate {
                    immediate: selected_instructions::SelectedInt64Immediate::from_integer_value(
                        immediate,
                    )
                    .expect("selected immediate fits 64 bits"),
                }
            };
            assert_eq!(
                pair.rewrite_consumer(SelectedInstructionKind::CompareI64, value, None),
                Some(expected)
            );
        }
    }
}

fn check_flag_readers(pair: SelectedInstructionPairRule) {
    use crate::selected_rewrites::test_support::caller_and_callee;
    use register_environment::baseline_target_register_environment;
    use register_model::RegisterOperandAccess;
    use selected_instructions::SelectedInstructionKind::*;
    use target::NativeTarget;

    // Reuse the two-block fixture solely for its control flow and distinct registers.
    for target in [NativeTarget::windows_x64(), NativeTarget::linux_arm64()] {
        let environment = baseline_target_register_environment(target).unwrap();
        let mut function = caller_and_callee(&environment).caller;
        let keys = environment.selected_keys();
        let comparison = environment.constraint(keys.compare_i64).unwrap();
        let consumer = &mut function.blocks[0].instructions[0];
        consumer.kind = CompareI64;
        consumer.constraint = keys.compare_i64;
        consumer.implicit_defs = (comparison.implicit_defs).as_slice().into();
        assert!(!consumer.implicit_defs.is_empty());
        for operand in &mut consumer.operands {
            operand.access = RegisterOperandAccess::Use;
            operand.fixed_view = None;
            operand.early_clobber = false;
        }
        let mut reader = consumer.clone();
        let boolean = environment.constraint(keys.materialize_boolean).unwrap();
        reader.id = selected_instructions::SelectedInstructionId(3);
        reader.constraint = keys.materialize_boolean;
        reader.implicit_uses = (boolean.implicit_uses).as_slice().into();
        reader.implicit_defs = (boolean.implicit_defs).as_slice().into();
        reader.clobbers = (boolean.clobbers).as_slice().into();
        reader.operands.remove(0);
        reader.operands[0].operand = 0;
        reader.operands[0].access = RegisterOperandAccess::Def;
        reader.operands[0].class = boolean.operands[0].class;
        function.blocks[1].instructions.push(reader);
        for (kind, symmetric) in [
            (MaterializeBooleanEqual, true),
            (MaterializeBooleanNotEqual, true),
            (MaterializeBooleanU64LessThan, false),
            (MaterializeBooleanU64LessOrEqual, false),
        ] {
            function.blocks[1].instructions[0].kind = kind;
            let consumer = &function.blocks[0].instructions[0];
            assert_eq!(
                pair.machine_effects()
                    .admits_swapped_condition_defs(consumer, &function, 0, 0),
                symmetric || pair.victim_operand() == 1,
                "{target:?} {kind:?} {pair:?}"
            );
        }
    }
}

#[test]
fn byte_view_address_preserves_either_nonliteral_operand() {
    let mut pairs = pairs_for(Optimization::SelectedIncomingU12ByteViewAddressOffset);
    pairs.sort_by_key(|pair| pair.victim_operand());
    assert_eq!(pairs.len(), 2);
    check_offset(pairs[0], 0, SelectedInstructionKind::ByteViewAddress);
    check_offset(pairs[1], 1, SelectedInstructionKind::ByteViewAddress);
}

fn check_offset(
    pair: SelectedInstructionPairRule,
    literal_operand: u16,
    consumer: SelectedInstructionKind,
) {
    let shape = pair.operand_shape();
    assert_eq!(pair.victim_operand(), literal_operand);
    assert_eq!(shape.survivor_operand(), Some(1 - literal_operand));
    assert_eq!(shape.result_operand(pair.result()), Some(2));
    assert_eq!(pair.rewritten_row_roles(), Some((true, true)));
    assert!(pair.matches_consumer(consumer));
    for invalid in [4096, 4097, u64::MAX] {
        assert!(!pair.admits_immediate(invalid));
    }
    for byte_offset in 0..4096u32 {
        let value = u64::from(byte_offset);
        assert!(
            pair.matches_producer(SelectedInstructionKind::MaterializeI64 {
                value: selected_instructions::SelectedInt64Immediate::unsigned(value),
            })
        );
        assert!(pair.admits_immediate(value));
        assert_eq!(pair.fold_immediate(value), Some(value));
        let expected = if matches!(consumer, SelectedInstructionKind::Load8Indexed) {
            SelectedInstructionKind::Load8 { byte_offset }
        } else if matches!(consumer, SelectedInstructionKind::ByteViewAddress) {
            SelectedInstructionKind::AddressOffset { byte_offset }
        } else {
            unreachable!()
        };
        assert_eq!(pair.rewrite_consumer(consumer, value, None), Some(expected));
    }
}

#[test]
fn indexed_load_preserves_one_byte_read_and_faults() {
    use crate::selected_rewrites::analyses::prepared_machine_effect_catalog;
    use register_environment::baseline_target_register_environment;
    use selected_instructions::{
        MachineEncodedMemoryEffect::*, MachineEncodedTrapBehavior, MachineSemanticKind,
    };
    use std::sync::Arc;
    use target::NativeTarget;

    let pairs = pairs_for(Optimization::SelectedIncomingU12Load8IndexedOffset);
    assert_eq!(pairs.len(), 1);
    let pair = pairs[0];
    check_offset(pair, 1, SelectedInstructionKind::Load8Indexed);
    let effects = pair.machine_effects();
    for target in NativeTarget::hosted_targets() {
        let environment = baseline_target_register_environment(target).unwrap();
        let prepared = prepared_machine_effect_catalog(target, environment.constraints()).unwrap();
        let catalog = prepared.catalog();
        let indexed = catalog
            .declaration_by_semantic(MachineSemanticKind::Load8Indexed)
            .unwrap();
        let load = catalog
            .declaration_by_semantic(MachineSemanticKind::Load8)
            .unwrap();
        assert!(!indexed.alternatives.is_empty() && !load.alternatives.is_empty());
        assert!(effects.admits_rewritten(load));
        assert!(effects.admits_consumer(indexed, load), "{target:?}");
        for (position, alternative) in indexed.alternatives.iter().enumerate() {
            let mut changed = indexed.clone();
            let alternatives = Arc::make_mut(&mut changed.alternatives);
            Arc::make_mut(&mut alternatives[position]).encoded.memory = ReadIndexedPointerV1 {
                pointer_operand: 0,
                index_operand: 2,
                byte_count: 1,
            };
            assert!(!effects.admits_consumer(&changed, load));
            assert_eq!(
                alternative.encoded.memory,
                ReadIndexedPointerV1 {
                    pointer_operand: 0,
                    index_operand: 1,
                    byte_count: 1
                }
            );
            assert_eq!(
                alternative.encoded.trap,
                MachineEncodedTrapBehavior::MayArchitecturalFaultV1
            );
        }
        for (position, alternative) in load.alternatives.iter().enumerate() {
            assert_eq!(
                alternative.encoded.memory,
                ReadPointerV1 {
                    pointer_operand: 0,
                    byte_count: 1
                }
            );
            assert_eq!(
                alternative.encoded.trap,
                MachineEncodedTrapBehavior::MayArchitecturalFaultV1
            );
            // A single mismatched alternative must invalidate the entire fold.
            for memory in [
                ReadPointerV1 {
                    pointer_operand: 1,
                    byte_count: 1,
                },
                ReadPointerV1 {
                    pointer_operand: 0,
                    byte_count: 2,
                },
            ] {
                let mut changed = load.clone();
                Arc::make_mut(&mut Arc::make_mut(&mut changed.alternatives)[position])
                    .encoded
                    .memory = memory;
                assert!(!effects.admits_consumer(indexed, &changed));
            }
            let mut changed = load.clone();
            Arc::make_mut(&mut Arc::make_mut(&mut changed.alternatives)[position])
                .encoded
                .trap = MachineEncodedTrapBehavior::NeverV1;
            assert!(!effects.admits_consumer(indexed, &changed));
        }
    }
}

#[test]
fn division_and_remainder_require_the_correct_fault_discharge() {
    let mut facts = selected_instructions::SelectedPayloads::default();
    use crate::selected_rewrites::test_support::caller_and_callee;
    use Optimization::*;
    use register_environment::baseline_target_register_environment;
    use selected_instructions::{
        SaturatingCarrier, SelectedInstructionProvenance, SelectedInstructionProvenanceData,
    };
    use target::NativeTarget;

    let obligation = ObligationId::new(17).unwrap();
    let unrelated = ObligationId::new(18).unwrap();
    let accepted_fact = facts
        .exact_facts
        .push(AcceptedObligationFactIdentity::from_bytes([37; 32]));
    let exact = SelectedInstructionKind::ExactDivideU64 {
        obligation,
        accepted_fact,
    };
    let remainder = SelectedInstructionKind::WrappingRemainderI64 {
        obligation,
        accepted_fact,
    };
    let environment = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let mut consumer = caller_and_callee(&environment).caller.blocks[0].instructions[0].clone();

    let saturating = SaturatingCarrier::ALL.map(|carrier| {
        (
            SelectedInstructionKind::SaturatingDivide {
                carrier,
                obligation,
                accepted_fact,
            },
            carrier,
        )
    });
    let exact_kinds = [(exact, SaturatingCarrier::U64)];
    let remainder_kinds = [(remainder, SaturatingCarrier::I64)];
    for (selection, literal, kinds) in [
        (
            SelectedIncomingExactDivideIdentityCopy,
            1,
            exact_kinds.as_slice(),
        ),
        (
            SelectedIncomingExactDivideZeroDividendZeroMaterialization,
            0,
            exact_kinds.as_slice(),
        ),
        (
            SelectedIncomingWrappingRemainderOneZeroMaterialization,
            1,
            remainder_kinds.as_slice(),
        ),
        (
            SelectedIncomingWrappingRemainderMinusOneZeroMaterialization,
            u64::MAX,
            remainder_kinds.as_slice(),
        ),
        (
            SelectedIncomingWrappingRemainderZeroDividendZeroMaterialization,
            0,
            remainder_kinds.as_slice(),
        ),
        (
            SelectedIncomingSaturatingDivideOneIdentityCopy,
            1,
            saturating.as_slice(),
        ),
        (
            SelectedIncomingSaturatingDivideZeroDividendZeroMaterialization,
            0,
            saturating.as_slice(),
        ),
    ] {
        let pairs = pairs_for(selection);
        assert_eq!(pairs.len(), kinds.len());
        for &(kind, carrier) in kinds {
            let mut matching = pairs.iter().filter(|pair| pair.matches_consumer(kind));
            let pair = *matching.next().expect("missing division or remainder rule");
            assert!(matching.next().is_none());
            let divisor = literal != 0;
            let copy = divisor && kind != remainder;
            assert_eq!(pair.victim_operand(), u16::from(divisor));
            assert_eq!(
                pair.operand_shape().survivor_operand(),
                Some(u16::from(!divisor))
            );
            assert_eq!(pair.operand_shape().result_operand(pair.result()), Some(2));
            assert_eq!(pair.rewritten_row_roles(), Some((copy, true)));
            for value in [0, 1, 2, u64::MAX - 1, u64::MAX] {
                assert_eq!(pair.admits_immediate(value), value == literal);
            }
            consumer.kind = kind;
            for obligations in [vec![], vec![unrelated], vec![unrelated, obligation]] {
                let expected = divisor || obligations.contains(&obligation);
                consumer.provenance =
                    SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                        obligations,
                        ..Default::default()
                    });
                assert_eq!(
                    pair.machine_effects().admits_consumer_obligation(&consumer),
                    expected,
                    "{selection:?} {carrier:?}"
                );
            }
            let folded = pair.fold_immediate(literal).unwrap();
            let expected = if copy {
                SelectedInstructionKind::CopyI64
            } else {
                assert_eq!(folded, 0);
                assert_eq!(pair.rewrite_consumer(kind, folded, None), None);
                SelectedInstructionKind::MaterializeI64 {
                    value: selected_instructions::SelectedInt64Immediate::from_integer_value(
                        if carrier.is_signed() {
                            IntegerValue::Signed(0)
                        } else {
                            IntegerValue::Unsigned(0)
                        },
                    )
                    .expect("selected immediate fits 64 bits"),
                }
            };
            let scalar = semantic_vocabulary::ScalarType::Integer(carrier.integer_type());
            assert_eq!(
                pair.rewrite_consumer(kind, folded, Some(scalar)),
                Some(expected)
            );
        }
    }
}
