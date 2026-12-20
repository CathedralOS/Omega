// Unit tests for static argument delimiters (`>>` closers vs. right shifts), parenthesized static names, long domain chains, and nested type-argument handles.

use syntax_trees::expression::{BinaryOperator, ExpressionNode};
use syntax_trees::item::{DataMember, Item};
use syntax_trees::types::TypeReferenceNode;

/// The source that puts `operand` in a static argument of `owner`: a nested
/// type application, a nested domain application or a conformance head.
fn static_argument_source(owner: &str, operand: &str) -> String {
    match owner {
        "domain" => format!("data Packet {{ value: u64 in Quantity<Inner<{operand}>>; }}"),
        "implementation" => format!("Selected satisfies Outer<{operand}> {{}}"),
        _ => format!("data Packet {{ value: Outer<Inner<{operand}>>; }}"),
    }
}

/// Between `<` and `>` every `>` closes a list, so two that touch close two
/// lists and never shift. The same shift in parentheses is one argument; the
/// twin differs only in those parentheses and is refused.
#[test]
fn a_right_shift_in_a_static_argument_needs_parentheses() {
    // The nested owners have two lists open, so `>>` closes both and the
    // count, three bytes after the first `>`, is the stray token. The
    // conformance head has one list open, so its second `>` is.
    for (owner, stray, after_first_greater) in [
        ("type", "1u64", 3),
        ("domain", "1u64", 3),
        ("implementation", ">", 1),
    ] {
        let text = static_argument_source(owner, "(8u64 >> 1u64)");
        crate::tests::parse_source(&text);

        let text = static_argument_source(owner, "8u64 >> 1u64");
        let error = crate::tests::parse_error(&text);
        let span = error.source_span.span;
        assert_eq!(
            &text[span.start..span.end],
            stray,
            "{text}: {}",
            error.message
        );
        assert_eq!(
            span.start,
            text.find(">>").unwrap() + after_first_greater,
            "{text}"
        );
    }
}

#[test]
fn parenthesized_static_applications_keep_their_display_spelling() {
    for (written, expected) in [
        ("Selector::<Width>", "Selector::<Width>"),
        (
            "|wire|::Selector::<Width>::Value",
            "|wire|::Selector::<Width>::Value",
        ),
        (
            "Selector /* gap */ ::<Pair<Width,Height>,0x0A_u8>::Value",
            "Selector::<Pair<Width, Height>, 0xa>::Value",
        ),
        (
            "Selector::<'scope,Width>::Field::<Height>",
            "Selector::<'scope, Width>::Field::<Height>",
        ),
        ("Selector::<@u8>", "Selector::<<structural type>>"),
        (
            "Selector::<0x1_0000_0000_0000_00AA>",
            "Selector::<0x100000000000000aa>",
        ),
    ] {
        let source: std::sync::Arc<str> =
            format!("data Packet = Layout<({written})>; use wire.omg;").into();
        let tokens = crate::frontend_fixture::lex_retained(source.clone()).unwrap();
        let syntax = crate::parse_syntax_trees(&tokens).unwrap();
        let Some(Item::TypeAlias(alias)) = syntax.root_items().next() else {
            panic!("expected Packet alias");
        };
        let types = &syntax.type_references;
        let TypeReferenceNode::Generic { arguments, .. } = types.type_reference(alias.expansion)
        else {
            panic!("expected Layout application");
        };
        let [argument] = types.type_reference_handles(*arguments) else {
            panic!("expected one argument");
        };
        let name = types.type_reference(*argument).as_named().unwrap();
        let span = name.source_span().span;
        let original = &source[span.start..span.end];
        assert_eq!(original, written);
        assert_eq!(name.as_str(&syntax), expected);
        if written == expected {
            assert!(std::ptr::eq(name.as_str(&syntax), original));
        }
    }
}

#[test]
fn parenthesized_static_names_keep_paths_and_inner_spans() {
    let source: std::sync::Arc<str> = "data Packet = Layout<(Limit), ((Limits /* gap */ ::Size)), (|wire|::Width), (Limits.maximum)>; use wire.omg;".into();
    let tokens = crate::frontend_fixture::lex_retained(source.clone()).unwrap();
    let syntax = crate::parse_syntax_trees(&tokens).unwrap();
    let mut items = syntax.root_items();
    let Some(Item::TypeAlias(alias)) = items.next() else {
        panic!("expected Packet alias");
    };
    let types = &syntax.type_references;
    let TypeReferenceNode::Generic { arguments, .. } = types.type_reference(alias.expansion) else {
        panic!("expected Layout application");
    };
    let [limit, size, width, maximum] = types.type_reference_handles(*arguments) else {
        panic!("expected four arguments");
    };
    for (argument, spelling, written) in [
        (limit, "Limit", "Limit"),
        (size, "Limits::Size", "Limits /* gap */ ::Size"),
        (width, "|wire|::Width", "|wire|::Width"),
    ] {
        let name = types.type_reference(*argument).as_named().unwrap();
        let span = name.source_span().span;
        assert_eq!(name.as_str(&syntax), spelling);
        assert_eq!(&source[span.start..span.end], written);
        if spelling == written {
            assert!(std::ptr::eq(
                name.as_str(&syntax),
                &source[span.start..span.end]
            ));
        }
    }
    assert_eq!(syntax.expressions.iter_expressions().count(), 2);
    assert!(matches!(
        types.type_reference(*maximum),
        TypeReferenceNode::ConstExpression(_)
    ));
    let Some(Item::Use(import)) = items.next() else {
        panic!("expected wire import");
    };
    let [usage] = syntax.items.file_qualifiers(import.qualifiers) else {
        panic!("expected one file qualifier");
    };
    assert_eq!(usage.offset, source.find("|wire|").unwrap());
}

#[test]
fn parenthesized_static_names_require_a_list_delimiter() {
    let source = "data Packet = Layout<(Limit) Extra>;";
    let span = crate::tests::parse_error(source).source_span.span;
    assert_eq!(&source[span.start..span.end], "(");
}

#[test]
fn qualified_static_arguments_distinguish_members_from_types() {
    let source = "data Packet = Layout<|wire| /* gap */ ::Limits.maximum, |wire|::Byte, |wire|::Frame<u8>>; use wire.omg;";
    let syntax = crate::tests::parse_source(source);
    let mut items = syntax.root_items();
    let Some(Item::TypeAlias(alias)) = items.next() else {
        panic!("expected Packet alias");
    };
    let types = &syntax.type_references;
    let TypeReferenceNode::Generic { arguments, .. } = types.type_reference(alias.expansion) else {
        panic!("expected Layout application");
    };
    let [limit, byte, frame] = types.type_reference_handles(*arguments) else {
        panic!("expected three arguments");
    };
    let TypeReferenceNode::ConstExpression(expression) = types.type_reference(*limit) else {
        panic!("expected the maximum value");
    };
    assert!(matches!(
        syntax.expressions.expression(*expression),
        ExpressionNode::Member(_)
    ));
    assert_eq!(
        types
            .type_reference(*byte)
            .as_named()
            .unwrap()
            .as_str(&syntax),
        "|wire|::Byte"
    );
    let TypeReferenceNode::Generic { base_name, .. } = types.type_reference(*frame) else {
        panic!("expected Frame application");
    };
    assert_eq!(base_name.as_str(&syntax), "|wire|::Frame");
    let Some(Item::Use(import)) = items.next() else {
        panic!("expected wire import");
    };
    assert!(
        syntax
            .items
            .file_qualifiers(import.qualifiers)
            .iter()
            .map(|usage| usage.offset)
            .eq(source.match_indices("|wire|").map(|(offset, _)| offset))
    );
}

/// `Outer<Inner<u8>>` closes two lists with two touching `>`: the outer
/// application holds exactly the inner one, which holds `u8`.
#[test]
fn touching_closers_end_a_nested_type_application() {
    let text = "data Packet { value: Outer<Inner<u8>>; }";
    let syntax = crate::tests::parse_source(text);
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
        .unwrap();
    let DataMember::Field(field) = &syntax.items.data_members(data.members)[0] else {
        panic!("field");
    };
    let mut reference = field.type_reference;
    for name in ["Outer", "Inner"] {
        let TypeReferenceNode::Generic {
            base_name,
            arguments,
            ..
        } = syntax.type_references.type_reference(reference)
        else {
            panic!("`{name}` is an application");
        };
        assert_eq!(base_name.as_str(&syntax), name);
        let [argument] = syntax.type_references.type_reference_handles(*arguments) else {
            panic!("`{name}` holds one argument");
        };
        reference = *argument;
    }
    let TypeReferenceNode::Named(element) = syntax.type_references.type_reference(reference) else {
        panic!("the innermost argument is a name");
    };
    assert_eq!(element.as_str(&syntax), "u8");
    assert_eq!(syntax.expressions.iter_expressions().count(), 0);
}

#[test]
fn long_domain_chains_preserve_source_order() {
    for count in [129, 512, 513] {
        let policies = " & Policy".repeat(count - 2);
        let source = format!("data Packet {{ value: Payload in First{policies} & Last; }}");
        let syntax = crate::tests::parse_source(&source);
        let Item::Data(packet) = syntax.root_items().next().unwrap() else {
            panic!("expected packet declaration");
        };
        let [DataMember::Field(field)] = syntax.items.data_members(packet.members) else {
            panic!("expected payload field");
        };
        let references = &syntax.type_references;
        let TypeReferenceNode::Constrained { constraints, .. } =
            references.type_reference(field.type_reference)
        else {
            panic!("expected constrained payload");
        };
        let domains = references.constraints(*constraints);
        assert_eq!(domains.len(), count);
        for (index, domain) in domains.iter().enumerate() {
            let expected = match index {
                0 => "First",
                last if last + 1 == count => "Last",
                _ => "Policy",
            };
            assert_eq!(domain.name.as_str(&syntax), expected);
        }
    }
}

#[test]
fn scoped_type_keeps_boolean_values_on_their_respective_owners() {
    let syntax = crate::tests::parse_source("data Packet { value: Owner<true>::Item<false>; }");
    let Item::Data(packet) = syntax.root_items().next().unwrap() else {
        panic!("expected packet declaration");
    };
    let [DataMember::Field(field)] = syntax.items.data_members(packet.members) else {
        panic!("expected packet field");
    };
    let TypeReferenceNode::StaticSelection(owner) =
        syntax.type_references.type_reference(field.type_reference)
    else {
        panic!("expected a scoped type selection");
    };
    let outer = owner.application.as_ref().expect("owner application");
    let member = syntax
        .expressions
        .static_member(outer.member)
        .expect("selected member");
    let inner = member.application.as_ref().expect("member application");
    assert_eq!(owner.path[0].as_str(&syntax), "Owner");
    assert_eq!(member.path[0].as_str(&syntax), "Item");
    assert!(!inner.member.is_valid());
    for (application, expected) in [(outer, true), (inner, false)] {
        let [argument] = application.arguments.as_ref() else {
            panic!("expected one argument per application");
        };
        let TypeReferenceNode::ConstExpression(expression) = syntax
            .type_references
            .type_reference(argument.type_reference)
        else {
            panic!("expected a constant expression for {expected}");
        };
        assert!(matches!(
            syntax.expressions.expression(*expression),
            ExpressionNode::Boolean(value) if *value == expected
        ));
    }
}

#[test]
fn nested_type_arguments_keep_their_own_closing_handles() {
    let syntax = crate::tests::parse_source(
        "data Packet { value: Envelope<'request, Header, Slice<Buffer<'storage>>, Footer>; }",
    );
    let Item::Data(packet) = syntax.root_items().next().unwrap() else {
        panic!("expected packet declaration");
    };
    let [DataMember::Field(field)] = syntax.items.data_members(packet.members) else {
        panic!("expected packet field");
    };
    let references = &syntax.type_references;
    let TypeReferenceNode::Generic {
        lifetime_arguments,
        arguments,
        ..
    } = references.type_reference(field.type_reference)
    else {
        panic!("expected envelope application");
    };
    assert_eq!(lifetime_arguments.len(), 1);
    assert_eq!(lifetime_arguments[0].as_str(&syntax), "request");
    let [header, payload, footer] = references.type_reference_handles(*arguments) else {
        panic!("expected header, payload and footer");
    };
    for (reference, expected) in [(header, "Header"), (footer, "Footer")] {
        let TypeReferenceNode::Named(name) = references.type_reference(*reference) else {
            panic!("expected {expected}");
        };
        assert_eq!(name.as_str(&syntax), expected);
    }
    let TypeReferenceNode::Slice { element_type } = references.type_reference(*payload) else {
        panic!("expected slice");
    };
    let TypeReferenceNode::Generic {
        base_name,
        lifetime_arguments,
        arguments,
    } = references.type_reference(*element_type)
    else {
        panic!("expected buffer application");
    };
    assert_eq!(base_name.as_str(&syntax), "Buffer");
    assert_eq!(lifetime_arguments.len(), 1);
    assert_eq!(lifetime_arguments[0].as_str(&syntax), "storage");
    assert!(!arguments.start().is_valid());
    assert!(references.type_reference_handles(*arguments).is_empty());
}

#[test]
fn nested_static_values_keep_closers_shifts_and_named_argument_transactions() {
    for operand in [
        "1u64",
        "N + 1u64",
        "(8u64 >> 1u64)",
        "((N + 8u64) >> 1u64)",
        "N",
    ] {
        for owner in ["type", "domain", "implementation"] {
            let text = static_argument_source(owner, operand);
            let syntax = crate::tests::parse_source(&text);
            let argument = if owner == "implementation" {
                let implementation = syntax
                    .root_items()
                    .find_map(|item| match item {
                        Item::Conformance(implementation) => Some(implementation),
                        Item::Capability(_)
                        | Item::Const(_)
                        | Item::Data(_)
                        | Item::Domain(_)
                        | Item::Measure(_)
                        | Item::Package(_)
                        | Item::Proposition(_)
                        | Item::Use(_)
                        | Item::Machine(_)
                        | Item::Trait(_)
                        | Item::TypeAlias(_) => None,
                    })
                    .unwrap();
                let [argument] = syntax
                    .type_references
                    .type_reference_handles(implementation.trait_arguments)
                else {
                    panic!("one implementation argument");
                };
                *argument
            } else {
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
                    .unwrap();
                let DataMember::Field(field) = &syntax.items.data_members(data.members)[0] else {
                    panic!("field");
                };
                let outer_arguments =
                    match syntax.type_references.type_reference(field.type_reference) {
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
                        | TypeReferenceNode::Unit => panic!("outer application"),
                    };
                let [inner] = syntax
                    .type_references
                    .type_reference_handles(outer_arguments)
                else {
                    panic!("one inner application");
                };
                let TypeReferenceNode::Generic { arguments, .. } =
                    syntax.type_references.type_reference(*inner)
                else {
                    panic!("inner application");
                };
                let [argument] = syntax.type_references.type_reference_handles(*arguments) else {
                    panic!("one static value");
                };
                *argument
            };
            if operand == "N" {
                let TypeReferenceNode::Named(name) =
                    syntax.type_references.type_reference(argument)
                else {
                    panic!("named argument");
                };
                assert_eq!(name.as_str(&syntax), "N");
                assert_eq!(
                    syntax.expressions.iter_expressions().count(),
                    0,
                    "rejected expression alternatives must not publish detached rows"
                );
                continue;
            }
            let TypeReferenceNode::ConstExpression(expression) =
                syntax.type_references.type_reference(argument)
            else {
                panic!("retained static expression");
            };
            match syntax.expressions.expression(*expression) {
                ExpressionNode::Integer(_) => assert_eq!(operand, "1u64"),
                ExpressionNode::Binary(binary) => {
                    assert_eq!(
                        binary.operator,
                        if operand.contains(">>") {
                            BinaryOperator::ShiftRight
                        } else {
                            BinaryOperator::Add
                        }
                    );
                    assert!(matches!(
                        syntax.expressions.expression(binary.right),
                        ExpressionNode::Integer(_)
                    ));
                }
                ExpressionNode::Match(_)
                | ExpressionNode::Block(_)
                | ExpressionNode::SavedSubject(_)
                | ExpressionNode::ArrayLiteral(_)
                | ExpressionNode::Atomic(_)
                | ExpressionNode::Boolean(_)
                | ExpressionNode::Cast(_)
                | ExpressionNode::Call(_)
                | ExpressionNode::Float(_)
                | ExpressionNode::UndeterminedNaN(_)
                | ExpressionNode::Indexed(_)
                | ExpressionNode::Membership(_)
                | ExpressionNode::Member(_)
                | ExpressionNode::Borrow(_)
                | ExpressionNode::Name { .. }
                | ExpressionNode::Range(_)
                | ExpressionNode::RequirementBinding(_)
                | ExpressionNode::StructLiteral(_)
                | ExpressionNode::String(_)
                | ExpressionNode::Unary(_)
                | ExpressionNode::TypeExpression(_)
                | ExpressionNode::ZeroValue(_) => panic!("authored literal or computation"),
            }
        }
    }
}
