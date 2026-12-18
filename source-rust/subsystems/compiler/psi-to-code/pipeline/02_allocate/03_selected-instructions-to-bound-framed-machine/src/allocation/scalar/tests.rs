// Unit tests for scalar register and spill-slot assignment across Alpha and
// RISC-V calling conventions, loops, and call-crossing live ranges.

use super::{ScalarHome, assign_scalar_homes};
use crate::{ScalarBlock, ScalarInstruction};
use register_environment::validated_alpha_physical_register_model;
use register_model::RegisterViewId;
use semantic_vocabulary::{BlockId, MachineId, ValueId};

fn value(index: u64) -> ValueId {
    ValueId::new(index).unwrap()
}

fn block(index: u64) -> ScalarBlock {
    ScalarBlock {
        source: BlockId::new(index).unwrap(),
        parameters: Vec::new(),
        instructions: Vec::new(),
        successors: Vec::new(),
    }
}

fn instruction(reads: impl IntoIterator<Item = u64>, write: Option<u64>) -> ScalarInstruction {
    ScalarInstruction {
        reads: reads.into_iter().map(value).collect(),
        write: write.map(value),
        call: false,
    }
}

fn allocate(blocks: &[ScalarBlock]) -> Vec<ScalarHome> {
    let homes = assign_scalar_homes(
        MachineId::new(1).unwrap(),
        blocks,
        validated_alpha_physical_register_model(),
    )
    .unwrap();
    assert!(homes.windows(2).all(|pair| pair[0].0 < pair[1].0));
    homes.into_iter().map(|(_, home)| home).collect()
}

fn assert_distinct(homes: &[ScalarHome]) {
    for (index, home) in homes.iter().enumerate() {
        assert!(!homes[..index].contains(home), "{homes:?}");
    }
}

#[test]
fn riscv_preserves_live_words_across_calls_and_spills_beyond_s11() {
    let mut entry = block(1);
    entry.parameters.extend((1..=13).map(value));
    entry.instructions.push(ScalarInstruction {
        call: true,
        ..instruction([], None)
    });
    entry.instructions.push(instruction(1..=13, None));
    let homes = assign_scalar_homes(
        MachineId::new(1).unwrap(),
        &[entry],
        register_environment::validated_riscv64_physical_register_model(),
    )
    .unwrap()
    .into_iter()
    .map(|(_, home)| home)
    .collect::<Vec<_>>();
    assert_distinct(&homes);
    for number in [9].into_iter().chain(18..=27) {
        assert!(homes.contains(&ScalarHome::Register(RegisterViewId(number))));
    }
    assert!(homes.contains(&ScalarHome::Spill(0)));
    assert!(homes.contains(&ScalarHome::Spill(1)));
}

#[test]
fn alpha_reuses_dying_inputs_for_a_long_chain_of_definitions() {
    let mut entry = block(1);
    entry.parameters.push(value(1));
    for index in 2..=300 {
        entry
            .instructions
            .push(instruction([index - 1], Some(index)));
    }
    let homes = allocate(&[entry]);
    assert_eq!(homes.len(), 300);
    assert!(
        homes
            .iter()
            .all(|home| matches!(home, ScalarHome::Register(RegisterViewId(16..=31))))
    );
}

#[test]
fn alpha_preserves_live_values_across_a_loop_and_parallel_entry_copies() {
    let mut entry = block(1);
    let mut header = block(2);
    let mut body = block(3);
    entry.parameters.push(value(1));
    entry.instructions.push(instruction([1, 1], None));
    entry.successors.push(header.source);
    header.parameters.extend([value(2), value(3)]);
    header.instructions.push(instruction([1], None));
    header.successors.push(body.source);
    body.instructions.push(ScalarInstruction {
        call: true,
        ..instruction([], None)
    });
    body.instructions.push(instruction([], Some(4)));
    body.instructions.push(instruction([4, 4], None));
    body.successors.push(header.source);
    let homes = allocate(&[entry, header, body]);
    assert_distinct(&homes[..3]);
    assert_ne!(homes[0], homes[3]);
    // The only read of value 1 precedes the call, but the next iteration needs it.
    assert!(matches!(
        homes[0],
        ScalarHome::Register(RegisterViewId(24..=31))
    ));
}

#[test]
fn alpha_spills_excess_live_values_and_reuses_slots_after_their_last_read() {
    let mut entry = block(1);
    entry.parameters.extend((1..=19).rev().map(value));
    entry.instructions.push(instruction(1..=19, None));
    for index in 20..=38 {
        entry.instructions.push(instruction([], Some(index)));
    }
    entry.instructions.push(instruction(20..=38, None));
    let homes = allocate(&[entry]);
    assert_eq!(homes.len(), 38);
    for group in homes.as_chunks::<19>().0 {
        assert_distinct(group);
        for slot in 0..3 {
            assert!(group.contains(&ScalarHome::Spill(slot)));
        }
        assert!(!group.contains(&ScalarHome::Spill(3)));
    }
}

#[test]
fn alpha_restricts_only_values_live_through_a_call() {
    let mut entry = block(1);
    entry.parameters.extend((1..=17).map(value));
    entry.instructions.push(ScalarInstruction {
        call: true,
        ..instruction(10..=17, Some(18))
    });
    entry
        .instructions
        .push(instruction((1..=9).chain([18]), None));
    let homes = allocate(&[entry]);
    assert_distinct(&homes[..17]);
    assert!(homes[..9].contains(&ScalarHome::Spill(0)));
    for register in 24..=31 {
        assert!(homes[..9].contains(&ScalarHome::Register(RegisterViewId(register))));
    }
    // Both the dying arguments and the call result can use volatile registers.
    assert!(
        homes[9..]
            .iter()
            .all(|home| matches!(home, ScalarHome::Register(RegisterViewId(16..=23))))
    );
}
