//! The bundled installer and its registration operands must keep their source custody.

use crate::qualified_operator_home_tests::{bundled_core_sources, packages, packages_diagnostic};
use diagnostics::{RefusalKind, TypingRefusalKind};

#[test]
fn only_the_bundled_installer_requires_interrupt_registration_operands() {
    let edited = "public machine X86StaticInterruptScope::run() -> bool { true }";
    let call = "use {omega}/language/core/hardware/static_interrupt.omg; machine main() -> bool { |static_interrupt|::X86StaticInterruptScope::run() }";
    let ordinary = packages(
        &[
            (0, "hardware/static_interrupt.omg", edited),
            (31, "main.omg", call),
        ],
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
    let error = packages_diagnostic(&units, &[])
        .expect_err("the exact installer requires its registration operands");
    assert_eq!(
        error.refusal_kind,
        Some(RefusalKind::Typing(
            TypingRefusalKind::InvalidInstalledInterrupt
        )),
        "{error:?}"
    );
}

#[test]
fn a_requirement_keeps_its_declaration_in_a_machine_slot_and_its_contract_in_a_type() {
    use crate::source_state::expression::ExpressionNode;
    use crate::source_state::types::TypeReferenceNode;

    let files = bundled_core_sources();
    let source = "
        use {omega}/language/core/types/reflect.omg as reflect;
        boundary trait Timer { machine tick() reaches none; }
        trait Slot<const Requirement: |reflect|::CallableInfo> {}
        TimerSlot satisfies Slot<|reflect|::callable(Timer::tick)> {}
        machine receive(callback: Timer::tick) {}
        machine main() {}
    ";
    let mut units = files
        .iter()
        .map(|(name, text)| (0, name.as_str(), text.as_str()))
        .collect::<Vec<_>>();
    units.push((31, "main.omg", source));
    let trees = packages(&units, &[]).unwrap();
    let slot = trees
        .conformances()
        .iter()
        .find(|conformance| {
            conformance
                .alias
                .as_ref()
                .is_some_and(|name| name.as_str() == "TimerSlot")
        })
        .unwrap();
    let [argument] = trees
        .type_reference_table
        .type_reference_handles(slot.arguments)
    else {
        panic!("expected one CallableInfo argument");
    };
    let TypeReferenceNode::ConstExpression(expression) =
        trees.type_reference_table.type_reference(*argument)
    else {
        panic!("the slot needs a `|reflect|::callable(..)` description");
    };
    let ExpressionNode::Call(call) = trees.expression_table.expression(*expression) else {
        panic!("expected callable description call");
    };
    let [operand] = trees.expression_table.expression_handles(call.arguments) else {
        panic!("expected one declaration path operand");
    };
    let selected = trees
        .declaration_operand_from_expression(*operand)
        .expect("Timer::tick operand");
    let (owner, requirement) = trees.trait_machine_signature(selected.symbol).unwrap();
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
        selected.symbol
    );
}

#[test]
fn a_record_and_a_bound_read_the_requirement_declared_by_their_trait() {
    use crate::source_state::data::TypeParameterKind;
    use crate::source_state::expression::ExpressionNode;
    use crate::source_state::types::TypeReferenceNode;

    let files = bundled_core_sources();
    let source = "
        use {omega}/language/core/types/reflect.omg as reflect;
        boundary trait Timer { machine tick() reaches none; }
        trait Slot<const Requirement: |reflect|::CallableInfo> {}
        TimerSlot satisfies Slot<|reflect|::callable(Timer::tick)> {}
        machine record<const C: Slot<|reflect|::callable(Timer::tick)>>() {}
        machine main() { record::<TimerSlot>(); }
    ";
    let mut units = files
        .iter()
        .map(|(name, text)| (0, name.as_str(), text.as_str()))
        .collect::<Vec<_>>();
    units.push((31, "main.omg", source));
    let trees = packages(&units, &[]).unwrap();
    let types = &trees.type_reference_table;
    let machine = |name| {
        trees
            .machines()
            .iter()
            .find(|m| m.name.as_str() == name)
            .unwrap()
    };
    let timer_slot = trees
        .conformances()
        .iter()
        .find(|conformance| {
            conformance
                .alias
                .as_ref()
                .is_some_and(|name| name.as_str() == "TimerSlot")
        })
        .unwrap();
    let [slot] = types.type_reference_handles(timer_slot.arguments) else {
        panic!("the conformance names one slot");
    };
    let TypeParameterKind::Const { type_reference } =
        trees.machine_type_parameters(machine("record"))[0].kind
    else {
        panic!("expected an operation record");
    };
    let TypeReferenceNode::Generic { arguments, .. } = types.type_reference(type_reference) else {
        panic!("expected an applied trait");
    };
    let [record] = types.type_reference_handles(*arguments) else {
        panic!("the record type names one slot");
    };
    for argument in [slot, record] {
        let TypeReferenceNode::ConstExpression(expression) = types.type_reference(*argument) else {
            panic!("the operand must be a callable description expression");
        };
        let ExpressionNode::Call(call) = trees.expression_table.expression(*expression) else {
            panic!("expected callable description call");
        };
        let [operand] = trees.expression_table.expression_handles(call.arguments) else {
            panic!("expected one declaration path operand");
        };
        let selected = trees
            .declaration_operand_from_expression(*operand)
            .expect("Timer::tick operand");
        let (owner, member) = trees.trait_machine_signature(selected.symbol).unwrap();
        assert_eq!(
            (owner.name.as_str(), member.name.as_str()),
            ("Timer", "tick")
        );
    }
}
