// Tests nested data declarations (`wiki/spec/language/data_and_literals.md`,
// "Records, sums and nested declarations"), verifying that the parser hoists
// each nested declaration to a root item named `Owner::Name` and rewrites the
// owner's own spellings of that name so later stages read ordinary declarations.

use syntax_trees::SyntaxTrees;
use syntax_trees::item::{DataDefinition, DataMember, Item};
use syntax_trees::types::{TypeReferenceHandle, TypeReferenceNode};

fn data<'p>(parsed: &'p SyntaxTrees, name: &str) -> &'p DataDefinition {
    parsed
        .root_items()
        .find_map(|item| match item {
            Item::Data(data) if data.name.as_str(parsed) == name => Some(data),
            Item::Capability(_)
            | Item::Conformance(_)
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
        .unwrap_or_else(|| panic!("no root data declaration `{name}`"))
}

fn root_data_names(parsed: &SyntaxTrees) -> Vec<&str> {
    parsed
        .root_items()
        .filter_map(|item| match item {
            Item::Data(data) => Some(data.name.as_str(parsed)),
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
        .collect()
}

/// The written type of each field, or of each payload field of each case.
fn member_types(parsed: &SyntaxTrees, data: &DataDefinition) -> Vec<(String, String)> {
    let named = |handle: TypeReferenceHandle| match parsed.type_references.type_reference(handle) {
        TypeReferenceNode::Named(name) => name.as_str(parsed).to_owned(),
        TypeReferenceNode::Generic { base_name, .. } => format!("{}<..>", base_name.as_str(parsed)),
        other @ TypeReferenceNode::Reference { .. }
        | other @ TypeReferenceNode::Constrained { .. }
        | other @ TypeReferenceNode::FixedArray { .. }
        | other @ TypeReferenceNode::Slice { .. }
        | other @ TypeReferenceNode::StaticSelection(_)
        | other @ TypeReferenceNode::ConstructorCarrier(_)
        | other @ TypeReferenceNode::Callable { .. }
        | other @ TypeReferenceNode::ConstExpression(_)
        | other @ TypeReferenceNode::SomeOpening(_)
        | other @ TypeReferenceNode::Unit => format!("{other:?}"),
    };
    let mut types = Vec::new();
    for member in parsed.items.data_members(data.members) {
        match member {
            DataMember::Field(field) => {
                types.push((
                    field.name.as_str(parsed).to_owned(),
                    named(field.type_reference),
                ));
            }
            DataMember::Variant(variant) => {
                for field in parsed.items.data_payload_fields(variant.payload) {
                    types.push((
                        format!(
                            "{}.{}",
                            variant.name.as_str(parsed),
                            field.name.as_str(parsed)
                        ),
                        named(field.type_reference),
                    ));
                }
            }
            DataMember::Retired(_) => {}
        }
    }
    types
}

fn pairs(rows: &[(&str, &str)]) -> Vec<(String, String)> {
    rows.iter()
        .map(|(name, ty)| ((*name).to_owned(), (*ty).to_owned()))
        .collect()
}

/// The spec's `Command` example: the owner's `op: Operation` names the nested
/// sum, which is a root declaration `Command::Operation` with its own cases.
#[test]
fn a_nested_declaration_is_a_root_declaration_under_its_owner_name() {
    let parsed = crate::tests::parse_source(
        "data Command {
            command_id: u64;
            op: Operation;

            data Operation {
                case GetUser(user_id: u64);
                case CountUsers;
            }
        }",
    );
    assert_eq!(root_data_names(&parsed), ["Command", "Command::Operation"]);
    let command = data(&parsed, "Command");
    assert_eq!(
        member_types(&parsed, command),
        pairs(&[("command_id", "u64"), ("op", "Command::Operation")])
    );
    let operation = data(&parsed, "Command::Operation");
    let cases: Vec<_> = parsed
        .items
        .data_members(operation.members)
        .iter()
        .map(|member| match member {
            DataMember::Variant(variant) => variant.name.as_str(&parsed),
            DataMember::Field(_) | DataMember::Retired(_) => {
                panic!("the nested sum holds only its cases")
            }
        })
        .collect();
    assert_eq!(cases, ["GetUser", "CountUsers"]);
    // The nested name keeps the span of its own spelling.
    assert_eq!(
        operation.name.source_span().span.end - operation.name.source_span().span.start,
        "Operation".len()
    );
}

/// The innermost declaration of a name wins, a sibling is named through the
/// enclosing owner, and a name an inner owner qualified is not qualified
/// again even when its first segment spells an enclosing nested name.
#[test]
fn each_name_selects_its_innermost_nested_declaration() {
    let parsed = crate::tests::parse_source(
        "data A {
            b: B;
            x: X;
            data B {
                x: X;
                sibling: C;
                data X { v: u8; }
            }
            data C { v: u8; }
            data X { w: u16; }
            data A { v: u8; }
        }
        data Outside { a: A; x: A::X; }",
    );
    assert_eq!(
        root_data_names(&parsed),
        ["A", "A::B::X", "A::B", "A::C", "A::X", "A::A", "Outside"]
    );
    assert_eq!(
        member_types(&parsed, data(&parsed, "A")),
        pairs(&[("b", "A::B"), ("x", "A::X")])
    );
    assert_eq!(
        member_types(&parsed, data(&parsed, "A::B")),
        pairs(&[("x", "A::B::X"), ("sibling", "A::C")])
    );
    // Outside the owner, nothing is rewritten.
    assert_eq!(
        member_types(&parsed, data(&parsed, "Outside")),
        pairs(&[("a", "A"), ("x", "A::X")])
    );
}

/// `name: data Type { ... }` declares `Type` under the enclosing data, also
/// in a case payload: a case is not a scope.
#[test]
fn a_field_declared_with_its_type_names_the_type_under_the_enclosing_data() {
    let parsed = crate::tests::parse_source(
        "data Holder {
            payload: data Payload {
                case Small(value: u8);
                case Node(node: data Pair { left: u8; right: u8; });
            };
            count: u8;
        }",
    );
    assert_eq!(
        root_data_names(&parsed),
        ["Holder", "Holder::Payload::Pair", "Holder::Payload"]
    );
    assert_eq!(
        member_types(&parsed, data(&parsed, "Holder")),
        pairs(&[("payload", "Holder::Payload"), ("count", "u8")])
    );
    assert_eq!(
        member_types(&parsed, data(&parsed, "Holder::Payload")),
        pairs(&[
            ("Small.value", "u8"),
            ("Node.node", "Holder::Payload::Pair")
        ])
    );
}

/// A fieldless owner, a nested declaration with its own const parameter
/// applied at the owner's field, and a nested alias.
#[test]
fn a_nested_declaration_keeps_its_own_parameters() {
    let parsed = crate::tests::parse_source(
        "data Outer {
            slot: Inner<4>;
            data Inner<const N: u64> { values: [u8; N]; }
            data Header = Inner<2>;
        }
        data Empty { data Inner { v: u8; } }",
    );
    assert_eq!(
        member_types(&parsed, data(&parsed, "Outer")),
        pairs(&[("slot", "Outer::Inner<..>")])
    );
    assert_eq!(
        parsed
            .items
            .type_parameters(data(&parsed, "Outer::Inner").type_parameters)
            .len(),
        1
    );
    let header = parsed
        .root_items()
        .find_map(|item| match item {
            Item::TypeAlias(alias) => Some(alias),
            Item::Capability(_)
            | Item::Conformance(_)
            | Item::Const(_)
            | Item::Data(_)
            | Item::Domain(_)
            | Item::Measure(_)
            | Item::Package(_)
            | Item::Proposition(_)
            | Item::Use(_)
            | Item::Machine(_)
            | Item::Trait(_) => None,
        })
        .expect("the nested alias is a root declaration");
    assert_eq!(header.name.as_str(&parsed), "Outer::Header");
    assert!(matches!(
        parsed.type_references.type_reference(header.expansion),
        TypeReferenceNode::Generic { base_name, .. } if base_name.as_str(&parsed) == "Outer::Inner"
    ));
    assert!(data(&parsed, "Empty").members.is_empty());
    assert_eq!(
        member_types(&parsed, data(&parsed, "Empty::Inner")),
        pairs(&[("v", "u8")])
    );
}

/// A nested declaration inherits its owner's visibility, recursively.
#[test]
fn a_nested_declaration_inherits_its_owners_visibility() {
    let parsed = crate::tests::parse_source("public data Command { op: Operation; data Operation { case Stop; data Detail { v: u8; } } }
        data Private { data Inner { v: u8; } }");
    for (name, public) in [
        ("Command", true),
        ("Command::Operation", true),
        ("Command::Operation::Detail", true),
        ("Private", false),
        ("Private::Inner", false),
    ] {
        assert_eq!(data(&parsed, name).is_public, public, "{name}");
    }
}

#[test]
fn nested_declarations_reject_their_own_visibility_parameters_inline_and_order() {
    for (source, expected) in [
        (
            "data Command { op: Operation; public data Operation { case Stop; } }",
            "takes no `public` of its own",
        ),
        (
            "data Command { data Operation { case Stop; } op: Operation; }",
            "declare nested data after the fields or cases",
        ),
        (
            "data Command { op: data Operation<T> { case Stop; }; }",
            "takes no parameters",
        ),
        (
            "data Command { op: data Operation = u8; }",
            "takes no parameters",
        ),
    ] {
        let error = crate::tests::parse_error(source);
        assert!(
            error.message.contains(expected),
            "{source}: {}",
            error.message
        );
    }
}

#[test]
fn a_nested_case_in_a_requirement_keeps_its_owner_and_authored_span() {
    use syntax_trees::expression::ExpressionNode;

    let source = "data Outer
        requires self.op == Operation::Stop
        requires self.op == (Operation::Value { n: 1u8 })
    {
        op: Operation;
        data Operation { case Stop; case Value(n: u8); }
    }
    data Operation { case Stop; }
    data Outside requires self.op == Operation::Stop { op: Operation; }";
    let parsed = crate::tests::parse_source(source);
    let mut heads = Vec::new();
    let mut constructors = Vec::new();
    for (_, node) in parsed.expressions.iter_expressions() {
        match node {
            ExpressionNode::Name { members, .. } => {
                let names = parsed.expressions.identifier_path_members(*members);
                if let [owner, case] = names
                    && case.as_str(&parsed) == "Stop"
                {
                    let at = owner.source_span().span;
                    assert_eq!(&source[at.start..at.end], "Operation");
                    heads.push(owner.as_str(&parsed));
                }
            }
            ExpressionNode::StructLiteral(literal) => {
                let name = &literal.constructor_name;
                let at = name.source_span().span;
                assert_eq!(&source[at.start..at.end], "Operation::Value");
                constructors.push(name.as_str(&parsed));
            }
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
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => {}
        }
    }
    assert_eq!(heads, ["Outer::Operation", "Operation"]);
    assert_eq!(constructors, ["Outer::Operation::Value"]);
}

#[test]
fn qualifying_a_nested_callee_leaves_its_single_name_receiver_unqualified() {
    use syntax_trees::expression::ExpressionNode;

    let source = "data Outer requires Operation::run() {
        op: Operation;
        data Operation { case Stop; }
    }";
    let parsed = crate::tests::parse_source(source);
    let call = parsed
        .expressions
        .iter_expressions()
        .find_map(|(_, node)| match node {
            ExpressionNode::Call(call) => Some(call),
            ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Binary(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Cast(_)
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
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => None,
        })
        .expect("nested call");
    let head = |handle| {
        let ExpressionNode::Name { members, .. } = parsed.expressions.expression(handle) else {
            panic!("expected a name");
        };
        &parsed.expressions.identifier_path_members(*members)[0]
    };
    let callee = head(call.callee);
    let receiver = head(call.receiver);
    assert_eq!(callee.as_str(&parsed), "Outer::Operation");
    assert_eq!(receiver.as_str(&parsed), "Operation");
    assert_eq!(callee.source_span(), receiver.source_span());
}

#[test]
fn nested_types_receive_only_the_parameters_their_identity_owns() {
    let parsed = crate::tests::parse_source(
        "data Packet<some S> {
            payload: Payload<S>;
            data Payload<U> { value: U; }
        }
        data Frame<n: u64> {
            n: u64;
            data Marker { tag: bool; }
        }",
    );
    let nested = data(&parsed, "Packet::Payload");
    let parameters = parsed.items.type_parameters(nested.type_parameters);
    assert_eq!(parameters.len(), 1);
    assert_eq!(parameters[0].name.as_str(&parsed), "U");
    let field = &parsed.items.data_members(data(&parsed, "Packet").members)[0];
    let DataMember::Field(field) = field else {
        panic!("the package has one field")
    };
    let TypeReferenceNode::Generic {
        base_name,
        arguments,
        ..
    } = parsed.type_references.type_reference(field.type_reference)
    else {
        panic!("the package supplies its witness at the field")
    };
    assert_eq!(base_name.as_str(&parsed), "Packet::Payload");
    let [argument] = parsed.type_references.type_reference_handles(*arguments) else {
        panic!("one supplied witness")
    };
    assert!(
        matches!(parsed.type_references.type_reference(*argument), TypeReferenceNode::Named(name) if name.as_str(&parsed) == "S")
    );
    assert!(data(&parsed, "Frame::Marker").type_parameters.is_empty());
}

#[test]
fn a_nested_declaration_retains_enclosing_static_parameters_even_when_unused() {
    let syntax = crate::tests::parse_source(
        "data Envelope<T> {
        body: data Body { tag: bool; };
        data Reader<U> { a: T; b: U; }
    }
    data Packet<'a, some S> { data Payload<U> { value: @'a U; } }",
    );
    let parameters = |name| {
        syntax
            .items
            .type_parameters(data(&syntax, name).type_parameters)
            .iter()
            .map(|p| p.name.as_str(&syntax))
            .collect::<Vec<_>>()
    };
    assert_eq!(parameters("Envelope::Body"), ["T"]);
    assert_eq!(parameters("Envelope::Reader"), ["T", "U"]);
    assert_eq!(parameters("Packet::Payload"), ["U"]);
    assert_eq!(
        data(&syntax, "Packet::Payload").lifetime_parameters[0].as_str(&syntax),
        "a"
    );
    let DataMember::Field(field) = &syntax.items.data_members(data(&syntax, "Envelope").members)[0]
    else {
        panic!("expected a field")
    };
    let TypeReferenceNode::StaticSelection(selected) =
        syntax.type_references.type_reference(field.type_reference)
    else {
        panic!("inline field selects its applied owner")
    };
    assert_eq!(
        selected.selected_name(&syntax).unwrap().as_str(&syntax),
        "Envelope::Body"
    );
    let owner = selected.application.as_ref().unwrap();
    assert_eq!(owner.arguments[0].path[0].as_str(&syntax), "T");
}

#[test]
fn large_scopes_only_hide_binders_in_the_same_namespace() {
    let syntax = crate::tests::parse_source(
        "data Scope<TT, A, B, C, D, E, F, G, H, I, J, T> {
            data Middle<'T> {
                data Pair<T> { value: T; }
            }
        }",
    );
    let pair = data(&syntax, "Scope::Middle::Pair");
    assert_eq!(pair.lifetime_parameters[0].as_str(&syntax), "T");
    let parameters = syntax.items.type_parameters(pair.type_parameters);
    assert_eq!(parameters.len(), 13);
    assert_eq!(parameters[0].name.as_str(&syntax), "TT");
    assert_eq!(parameters[11].name.as_str(&syntax), "Scope.T");
    assert_eq!(parameters[12].name.as_str(&syntax), "T");
}

#[test]
fn nested_type_names_match_whole_segments_beyond_the_first_six_declarations() {
    let syntax = crate::tests::parse_source(
        "data Owner {
            hit: Row;
            miss: Rows;
            data A {} data B {} data C {} data D {} data E {} data F {}
            data Row {}
        }",
    );
    assert_eq!(
        member_types(&syntax, data(&syntax, "Owner")),
        pairs(&[("hit", "Owner::Row"), ("miss", "Rows")])
    );
}

#[test]
fn shadowing_preserves_the_enclosing_argument_on_implicit_sibling_types() {
    let source = "data Scope<T> {
        data Sibling { value: T; }
        data Pair<T> { first: Sibling; second: T; }
    }";
    let syntax = crate::tests::parse_source(source);
    let pair = data(&syntax, "Scope::Pair");
    let [enclosing, own] = syntax.items.type_parameters(pair.type_parameters) else {
        panic!("both declarations contribute a parameter")
    };
    assert_ne!(enclosing.name.as_str(&syntax), own.name.as_str(&syntax));
    assert_eq!(own.name.as_str(&syntax), "T");
    let span = enclosing.name.source_span().span;
    assert_eq!(span.start, source.find("<T>").unwrap() + 1);

    let [DataMember::Field(first), DataMember::Field(second)] =
        syntax.items.data_members(pair.members)
    else {
        panic!("expected both fields")
    };
    let TypeReferenceNode::StaticSelection(sibling) =
        syntax.type_references.type_reference(first.type_reference)
    else {
        panic!("the sibling selects the enclosing application")
    };
    let actual = &sibling.application.as_ref().unwrap().arguments[0].path[0];
    assert_eq!(actual.as_str(&syntax), enclosing.name.as_str(&syntax));
    assert_eq!(actual.source_span(), enclosing.name.source_span());
    let local = syntax
        .type_references
        .type_reference(second.type_reference)
        .as_named()
        .unwrap();
    assert_eq!(local.as_str(&syntax), own.name.as_str(&syntax));
}
