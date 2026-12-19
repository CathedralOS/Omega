// Unit tests verifying that division, remainder, and float const arguments retain their expressions until semantic admission.

use syntax_trees::item::{DataMember, Item};
use syntax_trees::types::TypeReferenceNode;

#[test]
fn division_and_remainder_const_arguments_retain_operations_before_semantic_admission() {
    for operand in [
        "7 % 2",
        "8 % 2",
        "7u64 % 2",
        "7 + 8 % 2",
        "7 / 2",
        "7 / 2 * 2",
        "7u64 / 2 * 2",
        "7 + 8 / 2",
        "(7 / 2) * 2",
        "(7u64 / 2) * 2",
        "7.0",
        "7.0f64",
        "0.1 + 0.9",
        "7 / 2.0 * 2",
        "7.0 / 2 * 2",
        "(7.0 / 2) * 2",
    ] {
        for domain in [false, true] {
            let field_type = if domain {
                format!("u64 in Quantity<{operand}>")
            } else {
                format!("Buffer<{operand}>")
            };
            let source = format!("data Main {{ value: {field_type}; }}");
            let syntax = crate::tests::parse_source(&source);
            let data = syntax
                .root_items()
                .find_map(|item| match item {
                    Item::Data(data) => Some(data),
                    Item::Capability(_)
                    | Item::Conformance(_)
                    | Item::Const(_)
                    | Item::Domain(_)
                    | Item::Measure(_)
                    | Item::Package(_)
                    | Item::Proposition(_)
                    | Item::Use(_)
                    | Item::Machine(_)
                    | Item::Trait(_)
                    | Item::TypeAlias(_) => None,
                })
                .expect("data");
            let DataMember::Field(field) = &syntax.items.data_members(data.members)[0] else {
                panic!("field");
            };
            let arguments = match syntax.type_references.type_reference(field.type_reference) {
                TypeReferenceNode::Generic { arguments, .. } => *arguments,
                TypeReferenceNode::Constrained { constraints, .. } => {
                    let [domain] = syntax.type_references.constraints(*constraints) else {
                        panic!("domain");
                    };
                    domain.arguments
                }
                TypeReferenceNode::Reference { .. }
                | TypeReferenceNode::FixedArray { .. }
                | TypeReferenceNode::Slice { .. }
                | TypeReferenceNode::StaticSelection(_)
                | TypeReferenceNode::ConstructorCarrier(_)
                | TypeReferenceNode::Callable { .. }
                | TypeReferenceNode::ConstExpression(_)
                | TypeReferenceNode::Named(_)
                | TypeReferenceNode::SomeOpening(_)
                | TypeReferenceNode::Unit => panic!("argument owner"),
            };
            let [argument] = syntax.type_references.type_reference_handles(arguments) else {
                panic!("one argument");
            };
            assert!(
                matches!(
                    syntax.type_references.type_reference(*argument),
                    TypeReferenceNode::ConstExpression(_)
                ),
                "{source}"
            );
        }
    }
}
