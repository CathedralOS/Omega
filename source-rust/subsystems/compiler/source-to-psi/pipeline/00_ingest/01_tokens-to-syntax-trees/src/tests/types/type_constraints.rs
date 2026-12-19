// Tests static type selections, nested domain constraints, const arguments, fixed-array lengths, and type-expression operands in proof facts.

use crate::frontend_fixture::Lexer;
use crate::parse_syntax_trees;
use syntax_trees::expression::BinaryOperator;
use syntax_trees::expression::ExpressionNode;
use syntax_trees::item::DataMember;
use syntax_trees::item::ProofFact;
use syntax_trees::types::TypeReferenceNode;

#[test]
fn selected_types_keep_applications_on_their_own_names() {
    use syntax_trees::item::Item;
    let parsed = crate::tests::parse_source(
        "data Row = Pair<L, |p|::Visitor<'a, Context>::Group<U>::visit in D, R>; use p.omg;",
    );
    let Item::TypeAlias(alias) = parsed.root_items().next().unwrap() else {
        panic!("type alias");
    };
    let types = &parsed.type_references;
    let TypeReferenceNode::Generic { arguments, .. } = types.type_reference(alias.expansion) else {
        panic!("pair");
    };
    let [left, selected, right] = types.type_reference_handles(*arguments) else {
        panic!("three arguments");
    };
    assert_eq!(
        types
            .type_reference(*left)
            .as_named()
            .unwrap()
            .as_str(&parsed),
        "L"
    );
    assert_eq!(
        types
            .type_reference(*right)
            .as_named()
            .unwrap()
            .as_str(&parsed),
        "R"
    );
    let TypeReferenceNode::Constrained { base_type, .. } = types.type_reference(*selected) else {
        panic!("domain suffix");
    };
    let TypeReferenceNode::StaticSelection(owner) = types.type_reference(*base_type) else {
        panic!("selected type");
    };
    assert_eq!(owner.path[0].as_str(&parsed), "|p|::Visitor");
    let visitor = owner.application.as_ref().unwrap();
    assert_eq!(visitor.lifetime_arguments[0].as_str(&parsed), "a");
    assert_eq!(visitor.arguments[0].path[0].as_str(&parsed), "Context");
    let group = parsed.expressions.static_member(visitor.member).unwrap();
    assert_eq!(group.path[0].as_str(&parsed), "Group");
    let application = group.application.as_ref().unwrap();
    assert_eq!(application.arguments[0].path[0].as_str(&parsed), "U");
    let terminal = parsed
        .expressions
        .static_member(application.member)
        .unwrap();
    assert_eq!(terminal.path[0].as_str(&parsed), "visit");
    assert!(terminal.application.is_none());

    let parsed = crate::tests::parse_source("data Step = Visitor::visit<Context>;");
    let Item::TypeAlias(alias) = parsed.root_items().next().unwrap() else {
        panic!("type alias");
    };
    let TypeReferenceNode::Generic { base_name, .. } =
        parsed.type_references.type_reference(alias.expansion)
    else {
        panic!("generic member");
    };
    assert_eq!(base_name.as_str(&parsed), "Visitor::visit");
    crate::tests::parse_error("data Step = Visitor<Context>::;");
}

#[test]
fn selected_types_use_type_argument_delimiters() {
    use syntax_trees::item::Item;
    let syntax = crate::tests::parse_source("data Step = Visitor<'a>::visit<Context>;");
    let Item::TypeAlias(alias) = syntax.root_items().next().unwrap() else {
        panic!("type alias");
    };
    let TypeReferenceNode::StaticSelection(owner) =
        syntax.type_references.type_reference(alias.expansion)
    else {
        panic!("selected member");
    };
    let visitor = owner.application.as_ref().unwrap();
    assert!(visitor.arguments.is_empty());
    assert_eq!(visitor.lifetime_arguments[0].as_str(&syntax), "a");
    let visit = syntax.expressions.static_member(visitor.member).unwrap();
    assert_eq!(visit.path[0].as_str(&syntax), "visit");
    let application = visit.application.as_ref().unwrap();
    assert_eq!(application.arguments[0].path[0].as_str(&syntax), "Context");
    assert!(!application.member.is_valid());
    crate::tests::parse_error("data Step = Visitor<Context>::visit::<U>;");
}

#[test]
fn nested_domains_and_generics_keep_their_own_arguments() {
    use syntax_trees::item::Item;

    let parsed =
        crate::tests::parse_source("data A = Pair<L, T in D & E<B, U in F<Slice<C>>, V> & G, R>;");
    let Item::TypeAlias(alias) = parsed.root_items().next().unwrap() else {
        panic!("type alias");
    };
    let types = &parsed.type_references;
    let named = |handle| {
        types
            .type_reference(handle)
            .as_named()
            .unwrap()
            .as_str(&parsed)
    };
    let TypeReferenceNode::Generic { arguments, .. } = types.type_reference(alias.expansion) else {
        panic!("outer generic");
    };
    let [left, outer, right] = types.type_reference_handles(*arguments) else {
        panic!("outer arguments");
    };
    assert_eq!((named(*left), named(*right)), ("L", "R"));
    let TypeReferenceNode::Constrained { constraints, .. } = types.type_reference(*outer) else {
        panic!("outer domain chain");
    };
    let [first, middle, last] = types.constraints(*constraints) else {
        panic!("outer constraints");
    };
    assert_eq!(
        [first, middle, last].map(|domain| domain.name.as_str(&parsed)),
        ["D", "E", "G"]
    );
    let [before, inner, after] = types.type_reference_handles(middle.arguments) else {
        panic!("domain arguments");
    };
    assert_eq!((named(*before), named(*after)), ("B", "V"));
    let TypeReferenceNode::Constrained { constraints, .. } = types.type_reference(*inner) else {
        panic!("inner domain");
    };
    let [domain] = types.constraints(*constraints) else {
        panic!("inner constraint");
    };
    assert_eq!(domain.name.as_str(&parsed), "F");
    let [slice] = types.type_reference_handles(domain.arguments) else {
        panic!("one slice argument");
    };
    let TypeReferenceNode::Slice { element_type } = types.type_reference(*slice) else {
        panic!("slice");
    };
    assert_eq!(named(*element_type), "C");
}

#[test]
fn unary_const_arguments_retain_their_typed_evaluation_obligation() {
    use syntax_trees::item::{DataMember, Item};

    for argument in [
        "!false", "(!false)", "!!true", "~1u8", "(~1u8)", "!0", "~false",
    ] {
        let source = format!("data Main {{ value: Flag<{argument}>; }}");
        let parsed = crate::tests::parse_source(&source);
        let Item::Data(data) = parsed.root_items().next().unwrap() else {
            panic!("data declaration");
        };
        let [DataMember::Field(field)] = parsed.items.data_members(data.members) else {
            panic!("one field");
        };
        let TypeReferenceNode::Generic { arguments, .. } =
            parsed.type_references.type_reference(field.type_reference)
        else {
            panic!("generic field");
        };
        let [argument] = parsed.type_references.type_reference_handles(*arguments) else {
            panic!("one argument");
        };
        let TypeReferenceNode::ConstExpression(expression) =
            parsed.type_references.type_reference(*argument)
        else {
            panic!("retain expression until its carrier is known");
        };
        assert!(matches!(
            parsed.expressions.expression(*expression),
            ExpressionNode::Unary(_)
        ));
    }
}

#[test]
fn fixed_array_lengths_keep_non_decimal_and_out_of_range_integers_as_expressions() {
    use syntax_trees::types::FixedArrayLength;

    let max = usize::MAX.to_string();
    let overflow = (usize::MAX as u128 + 1).to_string();
    for (text, expected) in [
        ("0", Some(0)),
        ("1_024u32", Some(1024)),
        (max.as_str(), Some(usize::MAX)),
        (overflow.as_str(), None),
        ("0x10", None),
        ("0o20", None),
        ("0b10000", None),
    ] {
        let source = format!("data Buffer {{ bytes: [u8; {text}]; }}");
        let parsed = crate::tests::parse_source(&source);
        let syntax_trees::item::Item::Data(data) = parsed.root_items().next().unwrap() else {
            panic!("data declaration");
        };
        let [DataMember::Field(field)] = parsed.items.data_members(data.members) else {
            panic!("one field");
        };
        let types = &parsed.type_references;
        let TypeReferenceNode::FixedArray { length, .. } =
            types.type_reference(field.type_reference)
        else {
            panic!("fixed array");
        };
        match (length, expected) {
            (FixedArrayLength::Literal(actual), Some(n)) => assert_eq!(*actual, n),
            (FixedArrayLength::Expression(handle), None) => {
                let TypeReferenceNode::ConstExpression(expression) = types.type_reference(*handle)
                else {
                    panic!("lost length expression for {text}");
                };
                let ExpressionNode::Integer(value) = parsed.expressions.expression(*expression)
                else {
                    panic!("lost integer literal for {text}");
                };
                assert_eq!(value.canonical_spelling().as_str(), text);
            }
            _ => panic!("wrong length form for {text}"),
        }
    }
}

#[test]
fn fixed_array_equation_operands_retain_type_structure_through_grouping_and_copy() {
    for equation in [
        "Backing == [[Element; Count]; 2]",
        "(Backing == [[Element; Count]; 2])",
        "([[Element; Count]; 2]) == Backing",
    ] {
        let source = format!(
            "data Buffer<Backing, Element, const Count: u64> requires {equation} {{ storage: Backing; }}"
        );
        let parsed = crate::tests::parse_source(&source);
        let item = parsed.root_items().next().expect("data item");
        let mut copied = syntax_trees::SyntaxTrees::default();
        let copied_item = copied.copy_item_from(&parsed, item);
        for (trees, item) in [(&parsed, item), (&copied, &copied_item)] {
            let syntax_trees::item::Item::Data(data) = item else {
                panic!("expected data");
            };
            let [ProofFact::Expression(fact)] = trees.items.proof_facts(data.requires_facts) else {
                panic!("expected one equation");
            };
            let ExpressionNode::Binary(equation) = trees.expressions.expression(*fact) else {
                panic!("expected equality");
            };
            assert_eq!(equation.operator, BinaryOperator::Equal);
            let operand = [equation.left, equation.right]
                .into_iter()
                .find_map(|operand| match trees.expressions.expression(operand) {
                    ExpressionNode::TypeExpression(type_reference) => Some(*type_reference),
                    ExpressionNode::Match(_)
                    | ExpressionNode::Block(_)
                    | ExpressionNode::SavedSubject(_)
                    | ExpressionNode::ArrayLiteral(_)
                    | ExpressionNode::Atomic(_)
                    | ExpressionNode::Binary(_)
                    | ExpressionNode::Boolean(_)
                    | ExpressionNode::Cast(_)
                    | ExpressionNode::Call(_)
                    | ExpressionNode::Float(_)
                    | ExpressionNode::UndeterminedNaN(_)
                    | ExpressionNode::Indexed(_)
                    | ExpressionNode::Integer(_)
                    | ExpressionNode::Membership(_)
                    | ExpressionNode::Member(_)
                    | ExpressionNode::Borrow(_)
                    | ExpressionNode::Name { .. }
                    | ExpressionNode::Range(_)
                    | ExpressionNode::RequirementBinding(_)
                    | ExpressionNode::StructLiteral(_)
                    | ExpressionNode::String(_)
                    | ExpressionNode::Unary(_)
                    | ExpressionNode::ZeroValue(_) => None,
                })
                .expect("one operand retains a type reference");
            let TypeReferenceNode::FixedArray {
                element_type,
                length: syntax_trees::types::FixedArrayLength::Literal(2),
            } = trees.type_references.type_reference(operand)
            else {
                panic!("expected outer fixed array");
            };
            let TypeReferenceNode::FixedArray {
                element_type,
                length: syntax_trees::types::FixedArrayLength::ConstParameter(count),
            } = trees.type_references.type_reference(*element_type)
            else {
                panic!("expected nested fixed array");
            };
            assert_eq!(count.as_str(trees), "Count");
            let TypeReferenceNode::Named(element) =
                trees.type_references.type_reference(*element_type)
            else {
                panic!("expected element binder");
            };
            assert_eq!(element.as_str(trees), "Element");
        }
    }
}

#[test]
fn proof_fact_array_values_remain_value_expressions() {
    for equation in [
        "[1, 2] == [1, 2]",
        "([[1, 2], [3, 4]] == [[1, 2], [3, 4]])",
        "[match 1 { 1 -> 2, _ -> 3 }] == [2]",
        "@[1, 2] == @[1, 2]",
    ] {
        let source = format!("data Buffer requires {equation} {{ storage: u64; }}");
        let parsed = crate::tests::parse_source(&source);
        assert!(
            parsed
                .expressions
                .iter_expressions()
                .any(|(_, expression)| { matches!(expression, ExpressionNode::ArrayLiteral(_)) })
        );
        assert!(
            !parsed
                .expressions
                .iter_expressions()
                .any(|(_, expression)| { matches!(expression, ExpressionNode::TypeExpression(_)) })
        );
    }
}

#[test]
fn reference_operands_retain_access_and_element_type_role_through_copy() {
    for (access, expected) in [
        ("", language_core::ReferenceAccess::Shared),
        ("mutable ", language_core::ReferenceAccess::Mutable),
        ("write ", language_core::ReferenceAccess::WriteOnly),
    ] {
        let source = format!(
            "data Buffer<Backing, Element, const Count: u64> requires Backing == (@{access}[@Element; Count]) {{ storage: Backing; }}"
        );
        let parsed = crate::tests::parse_source(&source);
        let item = parsed.root_items().next().unwrap();
        let mut copied = syntax_trees::SyntaxTrees::default();
        let copied_item = copied.copy_item_from(&parsed, item);
        for (trees, item) in [(&parsed, item), (&copied, &copied_item)] {
            let syntax_trees::item::Item::Data(data) = item else {
                panic!("data");
            };
            let [ProofFact::Expression(fact)] = trees.items.proof_facts(data.requires_facts) else {
                panic!("equation");
            };
            let ExpressionNode::Binary(equation) = trees.expressions.expression(*fact) else {
                panic!("equality");
            };
            let ExpressionNode::Borrow(borrow) = trees.expressions.expression(equation.right)
            else {
                panic!("borrow syntax retains access until type-role resolution");
            };
            assert_eq!(borrow.access, expected);
            let ExpressionNode::TypeExpression(reference) =
                trees.expressions.expression(borrow.target)
            else {
                panic!("array operand retains its type role");
            };
            let TypeReferenceNode::FixedArray { element_type, .. } =
                trees.type_references.type_reference(*reference)
            else {
                panic!("array");
            };
            assert!(matches!(
                trees.type_references.type_reference(*element_type),
                TypeReferenceNode::Reference {
                    access: language_core::ReferenceAccess::Shared,
                    lifetime: None,
                    ..
                }
            ));
        }
    }
}

#[test]
fn reference_value_operands_remain_borrows_and_recasts_reject_policy_suffixes() {
    for legacy in [
        "machine observe(value: &u64) {}",
        "machine observe(value: u64) { &value; }",
    ] {
        crate::tests::parse_error(legacy);
    }
    let parsed =
        crate::tests::parse_source("data Buffer requires @left == @right { storage: u64; }");
    assert!(
        !parsed
            .expressions
            .iter_expressions()
            .any(|(_, expression)| matches!(expression, ExpressionNode::TypeExpression(_)))
    );
    // Parsing never consults name lookup: `in Wrapping` after a recast is a
    // domain name here, and name resolution refuses core's policy there.
    for target in ["@u8", "@ @u8", "@mutable @write u8"] {
        let source =
            format!("machine view(value: @u64) -> @u8 {{ value as {target} in Wrapping }}");
        for source in [source.clone(), source.replace(" in Wrapping", "")] {
            crate::tests::parse_source(&source);
        }
    }
}

#[test]
fn fixed_array_equation_elements_use_existing_generic_type_grammar() {
    let source = "data Buffer<Backing, Element, const Count: u64> requires Backing == [Pair<Element, Element>; Count] { storage: Backing; }";
    let parsed = crate::tests::parse_source(source);
    let array = parsed
        .expressions
        .iter_expressions()
        .find_map(|(_, expression)| match expression {
            ExpressionNode::TypeExpression(type_reference) => Some(*type_reference),
            ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Binary(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Cast(_)
            | ExpressionNode::Call(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::Membership(_)
            | ExpressionNode::Member(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Name { .. }
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::ZeroValue(_) => None,
        })
        .expect("retained array type operand");
    let TypeReferenceNode::FixedArray { element_type, .. } =
        parsed.type_references.type_reference(array)
    else {
        panic!("expected fixed array");
    };
    let TypeReferenceNode::Generic {
        base_name,
        arguments,
        ..
    } = parsed.type_references.type_reference(*element_type)
    else {
        panic!("expected generic element");
    };
    assert_eq!(base_name.as_str(&parsed), "Pair");
    assert_eq!(
        parsed
            .type_references
            .type_reference_handles(*arguments)
            .len(),
        2
    );
}

#[test]
fn fixed_array_equation_operands_use_the_type_grammars_rejections() {
    for operand in ["[Element;]", "[; 4]"] {
        let source = format!(
            "data Buffer<Backing, Element, const Count: u64> requires Backing == {operand} {{ storage: Backing; }}"
        );
        crate::tests::parse_error(&source);
    }
    for operand in ["[Element; -1]", "[Element; Count + 1]"] {
        let equation = format!(
            "data Buffer<Backing, Element, const Count: u64> requires Backing == {operand} {{ storage: Backing; }}"
        );
        let parsed = crate::tests::parse_source(&equation);
        let operand_type = parsed
            .expressions
            .iter_expressions()
            .find_map(|(_, expression)| match expression {
                ExpressionNode::TypeExpression(type_reference) => Some(*type_reference),
                ExpressionNode::Match(_)
                | ExpressionNode::Block(_)
                | ExpressionNode::SavedSubject(_)
                | ExpressionNode::ArrayLiteral(_)
                | ExpressionNode::Atomic(_)
                | ExpressionNode::Binary(_)
                | ExpressionNode::Boolean(_)
                | ExpressionNode::Cast(_)
                | ExpressionNode::Call(_)
                | ExpressionNode::Float(_)
                | ExpressionNode::UndeterminedNaN(_)
                | ExpressionNode::Indexed(_)
                | ExpressionNode::Integer(_)
                | ExpressionNode::Membership(_)
                | ExpressionNode::Member(_)
                | ExpressionNode::Borrow(_)
                | ExpressionNode::Name { .. }
                | ExpressionNode::Range(_)
                | ExpressionNode::RequirementBinding(_)
                | ExpressionNode::StructLiteral(_)
                | ExpressionNode::String(_)
                | ExpressionNode::Unary(_)
                | ExpressionNode::ZeroValue(_) => None,
            })
            .expect("the equation operand keeps its type role");
        let field = format!("data Buffer<Element, const Count: u64> {{ storage: {operand}; }}");
        let field_parsed = crate::tests::parse_source(&field);
        let syntax_trees::item::Item::Data(data) =
            field_parsed.root_items().next().expect("data item")
        else {
            panic!("data");
        };
        let [DataMember::Field(storage)] = field_parsed.items.data_members(data.members) else {
            panic!("one field");
        };
        for (trees, array) in [
            (&parsed, operand_type),
            (&field_parsed, storage.type_reference),
        ] {
            let TypeReferenceNode::FixedArray {
                length: syntax_trees::types::FixedArrayLength::Expression(extent),
                ..
            } = trees.type_references.type_reference(array)
            else {
                panic!("computed extent retained as an expression: {operand}");
            };
            assert!(matches!(
                trees.type_references.type_reference(*extent),
                TypeReferenceNode::ConstExpression(_)
            ));
        }
    }
}

#[test]
fn fixed_array_type_operand_is_not_runtime_value_syntax() {
    let parsed = crate::tests::parse_source("machine main() -> u64 { [u8; 4] }");
    assert!(
        parsed
            .expressions
            .iter_expressions()
            .any(|(_, expression)| matches!(expression, ExpressionNode::TypeExpression(_)))
    );
    assert!(
        !parsed
            .expressions
            .iter_expressions()
            .any(|(_, expression)| matches!(expression, ExpressionNode::ArrayLiteral(_)))
    );
}

#[test]
fn comma_constraint_slots_inside_type_brackets_reject() {
    for source in [
        "data Main { value: @[u8, [non_empty]]; }",
        "data Main { value: [u8, x <= 10]; }",
        "data Main { value: [i32, 0..=10]; }",
        "machine m(x: [u8, nonzero]) { }",
    ] {
        let tokens = Lexer::new(source).tokenize().expect("tokenize");
        assert!(
            parse_syntax_trees(&tokens).is_err(),
            "inside-bracket constraint slot must reject: {source}"
        );
    }
}
