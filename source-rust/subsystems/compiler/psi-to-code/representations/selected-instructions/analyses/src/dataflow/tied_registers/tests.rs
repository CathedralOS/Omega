// Unit tests verifying directed tie checks and per-component early-definition counts in `TiedRegisters`.

use super::*;

#[test]
fn direct_ties_and_component_counts_are_independent() {
    let reg = VirtualRegisterId;
    let edges: Vec<_> = (1..=128)
        .rev()
        .map(|index| (reg(index), reg(index - 1)))
        .chain([(reg(0), reg(128)), (reg(u32::MAX), reg(200))])
        .collect();
    let ties = TiedRegisters::new(edges.clone(), [reg(0), reg(200)]);
    assert!(ties.is_only_early_definition(reg(1), reg(0)));
    assert!(ties.is_only_early_definition(reg(u32::MAX), reg(200)));
    assert!(!ties.is_only_early_definition(reg(128), reg(0)));
    assert!(!ties.is_only_early_definition(reg(0), reg(1)));
    assert!(ties.contains(reg(64)));
    assert!(!ties.contains(reg(199)));

    let ties = TiedRegisters::new(edges, [reg(0), reg(127), reg(200)]);
    assert!(!ties.is_only_early_definition(reg(1), reg(0)));
    assert!(!ties.is_only_early_definition(reg(128), reg(127)));
    assert!(ties.is_only_early_definition(reg(u32::MAX), reg(200)));
}
