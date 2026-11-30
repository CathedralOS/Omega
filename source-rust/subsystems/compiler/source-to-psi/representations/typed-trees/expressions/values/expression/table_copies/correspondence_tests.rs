use super::*;
use crate::source_state::expression::BinaryOperator;

#[test]
fn expression_copy_correspondence_preserves_shared_occurrences_in_both_sources() {
    let mut source = ExpressionTable::default();
    let child = source.insert(ExpressionNode::Boolean(true));
    let root = source.insert(ExpressionNode::Binary(TableBinaryExpression {
        policy: numerics::arithmetic::ArithmeticDomain::Exact,
        policy_operands: None,
        negation: false,
        left: child,
        operator: BinaryOperator::And,
        right: child,
    }));
    let own = source.copy_graph(None, root);
    let mut destination = ExpressionTable::default();
    let external = destination.copy_graph(Some(&source), root);
    for (table, copy) in [(&source, own), (&destination, external)] {
        assert_eq!(copy.correspondence.len(), 2);
        let child_copy = copy
            .correspondence
            .iter()
            .find(|(original, _)| *original == child)
            .expect("child correspondence")
            .1;
        assert_eq!(
            copy.correspondence
                .iter()
                .filter(|(original, _)| *original == root)
                .count(),
            1
        );
        let ExpressionNode::Binary(binary) = table.expression(copy.root) else {
            panic!("copied binary");
        };
        assert_eq!(binary.left, child_copy);
        assert_eq!(binary.right, child_copy);
    }
    let first = source.copy_graph(None, root);
    let second = source.copy_graph(None, root);
    assert_ne!(first.root, second.root);
    assert_eq!(source.expression(child), &ExpressionNode::Boolean(true));
}

#[test]
fn copied_value_binding_names_the_same_evaluation_as_its_call_operand() {
    use crate::source_state::static_applications::{
        StaticMachineBinding, StaticMachineBindingValue,
    };
    let mut source = ExpressionTable::default();
    let value = source.insert(ExpressionNode::Boolean(true));
    let application = source.retain_static_machine_application(
        SymbolHandle::invalid(),
        Identifier::generated("invoke"),
        &[],
    );
    source.set_static_machine_application_bindings(
        application,
        &[StaticMachineBinding {
            parameter: SymbolHandle::invalid(),
            value: StaticMachineBindingValue::RuntimeValue {
                type_reference: crate::source_state::types::TypeReferenceHandle::invalid(),
                subject: SymbolHandle::invalid(),
                expression: value,
            },
        }],
    );
    let mut destination = ExpressionTable::default();
    destination.insert(ExpressionNode::Boolean(false));
    let (arguments, _, copied) =
        destination.copy_call_operands_from(&source, &[value, value], application);
    let actuals = destination.expression_handles(arguments);
    assert_eq!(actuals[0], actuals[1]);
    let StaticMachineBindingValue::RuntimeValue { expression, .. } =
        destination.static_machine_application_bindings(copied)[0].value
    else {
        panic!("copied runtime binding");
    };
    assert_eq!(expression, actuals[0]);
    assert_eq!(
        destination.expression(expression),
        &ExpressionNode::Boolean(true)
    );
    assert_eq!(
        source.static_machine_application_bindings(application)[0].value,
        StaticMachineBindingValue::RuntimeValue {
            type_reference: crate::source_state::types::TypeReferenceHandle::invalid(),
            subject: SymbolHandle::invalid(),
            expression: value,
        }
    );
}
