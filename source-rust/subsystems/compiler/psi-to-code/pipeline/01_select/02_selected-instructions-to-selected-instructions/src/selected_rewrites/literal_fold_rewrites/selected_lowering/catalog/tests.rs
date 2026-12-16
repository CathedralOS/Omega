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
            pair.matches_producer(SelectedInstructionKind::MaterializeI64 { value: immediate })
        );
        assert!(pair.admits_immediate(value));
        assert_eq!(pair.fold_immediate(value), Some(value));
        // Vary both identities independently of the consumer kind. Neither
        // may be reconstructed from the encoded immediate.
        for salt in [1u8, 173] {
            let obligation = ObligationId::new(u64::from(salt)).unwrap();
            let mut digest = [salt; 32];
            digest[8..16].copy_from_slice(&value.to_le_bytes());
            let accepted_fact = AcceptedObligationFactIdentity::from_bytes(digest);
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
                        immediate,
                        obligation,
                        accepted_fact,
                    },
                )
            } else {
                (
                    add,
                    difference,
                    SelectedInstructionKind::ExactAddI64Immediate {
                        immediate,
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
