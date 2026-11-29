//! The bundled installer and its registration operands must keep their source custody.

use crate::qualified_operator_home_tests::{bundled_core_sources, packages};

#[test]
fn only_the_bundled_installer_requires_interrupt_registration_operands() {
    let edited = "public data X86StaticInterruptScope {} public machine X86StaticInterruptScope::run() -> bool { true }";
    let call = "use {omega}/language/core/static_interrupt.omg; machine main() -> bool { |static_interrupt|::X86StaticInterruptScope::run() }";
    let ordinary = packages(
        &[(0, "static_interrupt.omg", edited), (31, "main.omg", call)],
        &[],
    )
    .expect("an edited toolchain file can declare an ordinary machine under that name");
    assert!(
        ordinary
            .expression_table
            .iter_backing_expressions()
            .any(|(_, expression)| {
                matches!(expression, crate::source_state::expression::ExpressionNode::Call(call)
                    if call.installed_interrupt_operation.is_none())
            })
    );

    let files = bundled_core_sources();
    let mut units = files
        .iter()
        .map(|(name, text)| (0, name.as_str(), text.as_str()))
        .collect::<Vec<_>>();
    units.push((31, "main.omg", call));
    let error =
        packages(&units, &[]).expect_err("the exact installer requires its registration operands");
    assert!(
        error.contains(
            "interrupt installation needs its exact registrar application and timer slot"
        ),
        "{error}"
    );
}

#[test]
fn a_requirement_keeps_its_declaration_in_a_machine_slot_and_its_contract_in_a_type() {
    use crate::source_state::types::TypeReferenceNode;

    let source = "
        boundary trait Timer { machine tick() reaches none crashes none; }
        trait Slot<machine Requirement> {}
        TimerSlot satisfies Slot<Timer::tick> {}
        machine receive(callback: Timer::tick) {}
        machine main() {}
    ";
    let trees = packages(&[(31, "main.omg", source)], &[]).unwrap();
    let slot = &trees.conformances()[0];
    let [argument] = trees
        .type_reference_table
        .type_reference_handles(slot.arguments)
    else {
        panic!("expected one machine argument");
    };
    let TypeReferenceNode::Named { symbol, .. } =
        trees.type_reference_table.type_reference(*argument)
    else {
        panic!("the slot needs a nominal machine declaration");
    };
    let (owner, requirement) = trees.trait_machine_signature(*symbol).unwrap();
    assert_eq!(owner.name.as_str(), "Timer");
    assert_eq!(requirement.name.as_str(), "tick");

    let receive = trees
        .machines()
        .iter()
        .find(|machine| machine.name.as_str() == "receive")
        .unwrap();
    let state = &trees.machine_states(receive)[0];
    let callback = &trees.state_parameters(state)[0];
    let TypeReferenceNode::Callable { contract } = trees
        .type_reference_table
        .type_reference(callback.type_reference)
    else {
        panic!("a runtime parameter needs the requirement's callable contract");
    };
    assert_eq!(
        trees.runtime_callable_contract(*contract).signature.symbol,
        *symbol
    );
}
