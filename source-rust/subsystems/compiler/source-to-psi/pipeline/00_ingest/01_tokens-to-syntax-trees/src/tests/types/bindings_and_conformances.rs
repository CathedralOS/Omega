// Tests `satisfies` conformance clauses, `[erased]` binding relevance, lifetime and generic parameter ordering, stack-demand clauses, and retired syntax rejections.

use crate::frontend_fixture::Lexer;
use crate::parse_syntax_trees;
use language_core::BindingRelevance;
use language_core::ReferenceAccess;
use syntax_trees::expression::ExpressionNode;
use syntax_trees::item::Item;
use syntax_trees::item::TypeParameterKind;
use syntax_trees::types::TypeReferenceNode;

#[test]
fn exact_requirement_application_parses_lifetimes_before_type_arguments() {
    let source = r#"
        trait Reads<'scope, Item> {
            machine read(value: @'scope Item) -> @'scope Item;
        }

        machine read<'view, Item>(value: @'view Item) -> @'view Item
            satisfies Reads<'view, Item>::read
        {
            value
        }
    "#;
    let parsed = crate::tests::parse_source(source);
    let machine = parsed
        .root_items()
        .find_map(|item| match item {
            Item::Machine(machine) if machine.name.as_str(&parsed) == "read" => Some(machine),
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
        .expect("realizing machine");
    let [clause] = parsed.items.satisfies_clauses(machine.satisfies) else {
        panic!("one exact requirement application")
    };
    let [lifetime] = clause.lifetime_arguments.as_slice() else {
        panic!("expected one lifetime");
    };
    assert_eq!(lifetime.as_str(&parsed), "view");
    assert_eq!(
        parsed
            .type_references
            .type_reference_handles(clause.arguments)
            .len(),
        1
    );

    let misplaced = Lexer::new(
        "machine read<'view, Item>(value: @'view Item) satisfies Reads<Item, 'view>::read {}",
    )
    .tokenize()
    .expect("tokenize misplaced lifetime");
    let error = parse_syntax_trees(&misplaced)
        .expect_err("a target-trait lifetime after a type argument must reject");
    assert!(
        error
            .message
            .contains("lifetime arguments precede type, const, and machine arguments")
    );
}

#[test]
fn exact_requirement_application_preserves_nested_arguments_and_alias() {
    let parsed = crate::tests::parse_source(
        "machine decode() satisfies Codec<'input, 'output, Header, Pair<Key, Value>, Footer>::decode as decode_packet reaches Log {}",
    );
    let machine = crate::tests::root_machine(&parsed, "decode");
    let [binding] = parsed.items.satisfies_clauses(machine.satisfies) else {
        panic!("expected one Codec binding");
    };
    let [input, output] = binding.lifetime_arguments.as_slice() else {
        panic!("expected two lifetimes");
    };
    assert_eq!(input.as_str(&parsed), "input");
    assert_eq!(output.as_str(&parsed), "output");
    assert_eq!(
        binding.requirement.as_ref().unwrap().as_str(&parsed),
        "decode"
    );
    assert_eq!(
        binding.alias.as_ref().unwrap().as_str(&parsed),
        "decode_packet"
    );
    assert_eq!(machine.service_reaches.count(), 1);
    let references = &parsed.type_references;
    let [header, pair, footer] = references.type_reference_handles(binding.arguments) else {
        panic!("expected three trait arguments");
    };
    let TypeReferenceNode::Generic {
        base_name,
        arguments,
        ..
    } = references.type_reference(*pair)
    else {
        panic!("expected nested Pair");
    };
    assert_eq!(base_name.as_str(&parsed), "Pair");
    let [key, value] = references.type_reference_handles(*arguments) else {
        panic!("expected two Pair arguments");
    };
    for (handle, expected) in [
        (header, "Header"),
        (key, "Key"),
        (value, "Value"),
        (footer, "Footer"),
    ] {
        let TypeReferenceNode::Named(name) = references.type_reference(*handle) else {
            panic!("expected {expected}");
        };
        assert_eq!(name.as_str(&parsed), expected);
    }

    let parsed =
        crate::tests::parse_source("machine borrow() satisfies Reader<'source, 'view>::read {}");
    let machine = crate::tests::root_machine(&parsed, "borrow");
    let [binding] = parsed.items.satisfies_clauses(machine.satisfies) else {
        panic!("expected one Reader binding");
    };
    assert_eq!(binding.lifetime_arguments.len(), 2);
    assert!(!binding.arguments.start().is_valid());
}

#[test]
fn exact_requirement_application_reserves_no_binding_on_duplicate() {
    use crate::contracts::conformance::parse_satisfies_traits;
    use crate::token_input::cursor::Input;

    let tokens = Lexer::new("satisfies Codec::decode, Reader::read")
        .tokenize()
        .unwrap();
    let source_id = source_text::SourceId::default();
    let mut trees = syntax_trees::SyntaxTrees::new(source_id);
    let input = Input::new(source_id, &tokens, &mut trees);
    assert!(parse_satisfies_traits(&mut trees, input).is_err());
    let (single, _) = input
        .split_at_top_level_punctuation(
            tokens::PunctuationKind::Comma,
            "expected another requirement",
        )
        .unwrap();
    let (binding, rest) = parse_satisfies_traits(&mut trees, single).unwrap();
    assert!(rest.is_empty());
    assert_eq!(binding.count(), 1);
    assert_eq!(binding.start().arena_index(), 1);
}

#[test]
fn exact_requirement_application_rejects_invalid_suffixes_at_their_tokens() {
    for (source, token, message) in [
        (
            "machine decode() satisfies Codec<Packet, 'source>::decode {}",
            "'",
            "lifetime arguments precede type, const, and machine arguments",
        ),
        (
            "machine decode() satisfies Codec::decode as decode_packet satisfies Reader::read {}",
            "satisfies",
            "at most one requirement",
        ),
        (
            "machine decode() satisfies Codec::decode as decode_packet via Native {}",
            "via",
            "native bindings are retired",
        ),
    ] {
        let error = crate::tests::parse_error(source);
        let start = source.rfind(token).unwrap();
        assert_eq!(error.source_span.span.start, start);
        assert_eq!(error.source_span.span.end, start + token.len());
        assert!(error.message.contains(message), "{}", error.message);
    }
}

#[test]
fn rejects_stable_identities_above_u64_max() {
    let source = "data TooLarge { #18446744073709551616 value: u8; }";
    let error = crate::tests::parse_error(source);
    assert!(error.message.contains("nonnegative u64"));
}

#[test]
fn parses_independently_numbered_cases_and_structured_payloads() {
    let source = r#"
        data Lookup<T> {
            #1 case Found(#1 value: T, retired #2);
            #2 case Missing;
            retired #3;
        }
    "#;

    crate::tests::parse_source(source);
}

#[test]
fn parses_field_relevance_on_record_and_case_payload_bindings() {
    let source = r#"
        data CertifiedRecord {
            value: i32;
            proof [erased]: i32;
        }
        data CertifiedSum {
            case Wrapped(witness [erased]: i32);
        }
    "#;
    let parsed = crate::tests::parse_source(source);
    let mut items = parsed.root_items();
    let Some(syntax_trees::item::Item::Data(record)) = items.next() else {
        panic!("record data declaration");
    };
    let Some(syntax_trees::item::Item::Data(sum)) = items.next() else {
        panic!("sum data declaration");
    };
    let record_members = parsed.items.data_members(record.members);
    let syntax_trees::item::DataMember::Field(value) = &record_members[0] else {
        panic!("value field");
    };
    let syntax_trees::item::DataMember::Field(proof) = &record_members[1] else {
        panic!("proof field");
    };
    let sum_members = parsed.items.data_members(sum.members);
    let syntax_trees::item::DataMember::Variant(wrapped) = &sum_members[0] else {
        panic!("wrapped case");
    };
    let [witness] = parsed.items.data_payload_fields(wrapped.payload) else {
        panic!("one payload field");
    };

    assert_eq!(value.relevance, BindingRelevance::Relevant);
    assert_eq!(proof.relevance, BindingRelevance::Erased);
    assert_eq!(witness.relevance, BindingRelevance::Erased);
}

#[test]
fn rejects_unknown_or_duplicate_field_relevance_properties() {
    for (source, expected) in [
        (
            "data Bad { proof [copy]: i32; }",
            "unknown data-field binding property `copy`",
        ),
        (
            "data Bad { proof [erased, erased]: i32; }",
            "duplicate binding property `erased`",
        ),
    ] {
        let error = crate::tests::parse_error(source);
        assert!(error.message.contains(expected), "{}", error.message);
    }
}

fn assert_binding_relevance(source: &str) {
    let parsed = crate::tests::parse_source(source);
    let machine = crate::tests::root_machine(&parsed, "machine declaration");
    let [state] = parsed.items.state_handles(machine.states) else {
        panic!("one state");
    };
    let state = parsed.items.state(*state);
    let [receiver, n, bound] = parsed.items.state_parameters(state.parameters) else {
        panic!("three parameters");
    };
    let parameter_relevance = |handle| parsed.items.state_parameter(handle).relevance;
    assert_eq!(parameter_relevance(*receiver), BindingRelevance::Relevant);
    assert_eq!(parameter_relevance(*n), BindingRelevance::Relevant);
    assert_eq!(parameter_relevance(*bound), BindingRelevance::Erased);

    let [first, second] = parsed.items.statements(state.statements) else {
        panic!("two statements");
    };
    let local = |handle| match parsed.statements.statement(handle) {
        syntax_trees::statement::StatementNode::LocalData(local) => local,
        syntax_trees::statement::StatementNode::Assembly(_)
        | syntax_trees::statement::StatementNode::RootBinding(_)
        | syntax_trees::statement::StatementNode::AssemblyFact(_)
        | syntax_trees::statement::StatementNode::Assignment(_)
        | syntax_trees::statement::StatementNode::Call(_)
        | syntax_trees::statement::StatementNode::ProofOutputBindingStatement(_)
        | syntax_trees::statement::StatementNode::Expression(_)
        | syntax_trees::statement::StatementNode::Transition(_)
        | syntax_trees::statement::StatementNode::Dispatch(_)
        | syntax_trees::statement::StatementNode::AuthoredAssembly(_) => panic!("local binding"),
    };
    let x = local(*first);
    let y = local(*second);
    assert_eq!(x.relevance, BindingRelevance::Erased);
    assert!(!x.is_mutable);
    assert_eq!(y.relevance, BindingRelevance::Relevant);
    assert!(y.is_mutable);
}

#[test]
fn parses_binding_relevance_on_signature_parameters_and_locals() {
    assert_binding_relevance(
        r#"
        data Main { v: i32; }
        machine Main::main(main: @mutable Main, n: i32, bound [erased]: i32) {
            let x [erased]: i32 = 0;
            mutable y: i32 = 1;
        }
        "#,
    );
    assert_binding_relevance(
        r#"
        data Main { v: i32; }
        machine Main::main(main: @mutable Main, n []: i32, bound [erased,]: i32) {
            let x [erased,]: i32 = 0;
            mutable y []: i32 = 1;
        }
        "#,
    );

    for (source, expected) in [
        (
            "machine m(x [copy]: i32) {}",
            "unknown parameter binding property `copy`",
        ),
        (
            "machine m(x [erased, erased]: i32) {}",
            "duplicate binding property `erased`",
        ),
        (
            "data Main { v: i32; } machine Main::main(main: @mutable Main) { let x [bogus]: i32 = 0; }",
            "unknown local binding property `bogus`",
        ),
        (
            "machine m() { let x [erased, erased]: i32 = 0; }",
            "duplicate binding property `erased`",
        ),
    ] {
        let error = crate::tests::parse_error(source);
        assert!(error.message.contains(expected), "{}", error.message);
    }
}

#[test]
fn empty_binding_brackets_stay_relevant_on_signature_parameters_and_locals() {
    for source in [
        "machine m(x []: i32) {}",
        "data Main { v: i32; } machine Main::main(main: @mutable Main) { let x []: i32 = 0; }",
    ] {
        crate::tests::parse_source(source);
    }
}

#[test]
fn parses_zero_value_of_nested_generic_type_without_spacing_closes() {
    let source = r#"
        data Optional<T> {
            case None;
            case Some(value: T);
        }

        machine zero_is_none<T>()
        ensures
            zero_value::<Optional<T>>() == Optional::None
        {
        }
    "#;
    let parsed = crate::tests::parse_source(source);
    assert!(
        parsed
            .expressions
            .iter_expressions()
            .any(|(_, expression)| { matches!(expression, ExpressionNode::ZeroValue(_)) })
    );
    let machine = parsed
        .root_items()
        .find_map(|item| match item {
            Item::Machine(machine) if machine.name.as_str(&parsed) == "zero_is_none" => {
                Some(machine)
            }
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
        .expect("zero_is_none machine");
    assert_eq!(
        parsed.items.state_handles(machine.states).len(),
        1,
        "an empty checked body still has a zero-argument Unit entry"
    );
}

#[test]
fn rejects_mixed_record_and_case_data_regardless_of_member_order() {
    for source in [
        "data Mixed { #1 common: u8; #1 case First; }",
        "data Mixed { #1 case First; #1 common: u8; }",
        "data Mixed { common: u8; case First; }",
    ] {
        let error = crate::tests::parse_error(source);
        assert!(
            error
                .message
                .contains("cannot declare both fields and cases")
                && error.message.contains("data Kind"),
            "unexpected diagnostic for `{source}`: {}",
            error.message
        );
    }
}

#[test]
fn rejects_retired_case_pattern_selector() {
    let source = r#"
        machine inspect(command: Command) -> u64 {
            match command {
                Command { id as _, case as op } -> 0,
            }
        }
    "#;
    let error = crate::tests::parse_error(source);
    assert!(
        error.message.contains("`case` pattern selector is retired"),
        "unexpected diagnostic: {}",
        error.message
    );
}

#[test]
fn enforces_all_or_nothing_numbering_per_identity_scope() {
    for source in [
        "data Bad { #1 case First; case Second; }",
        "data Bad { #1 case First; #2 case Second; retired #2; }",
        "data Bad { #1 case First(#1 value: u8, other: u8); }",
        "data Bad { case First; retired #2; }",
    ] {
        crate::tests::parse_error(source);
    }
}

#[test]
fn preserves_erased_lifetime_parameters_separately_from_runtime_generics() {
    let source = r#"
        data View<'buf, T> {
            body: @'buf T;
        }

        machine borrow<'call>(value: @'call i32) -> @'call i32 {
            value
        }
    "#;

    let parsed = crate::tests::parse_source(source);

    let data = crate::tests::root_data(&parsed, "data declaration");
    assert_eq!(data.lifetime_parameters.len(), 1);
    assert_eq!(data.lifetime_parameters[0].as_str(&parsed), "buf");
    assert_eq!(data.type_parameters.count(), 1);

    let machine = crate::tests::root_machine(&parsed, "machine declaration");
    assert_eq!(machine.lifetime_parameters.len(), 1);
    assert_eq!(machine.lifetime_parameters[0].as_str(&parsed), "call");
    assert!(machine.type_parameters.is_empty());
}

#[test]
fn preserves_erased_lifetime_arguments_separately_from_runtime_generic_arguments() {
    let source = r#"
        data View<'buf, T> {
            body: @'buf T;
        }

        machine borrow<'call>(value: @'call i32) -> View<'call, i32> {}
    "#;

    let parsed = crate::tests::parse_source(source);
    let machine = crate::tests::root_machine(&parsed, "machine declaration");
    let state = parsed
        .items
        .state(parsed.items.state_handles(machine.states)[0]);
    let TypeReferenceNode::Generic {
        lifetime_arguments,
        arguments,
        ..
    } = parsed.type_references.type_reference(state.return_type)
    else {
        panic!("return type should retain the generic application");
    };
    assert_eq!(
        lifetime_arguments
            .iter()
            .map(|argument| argument.as_str(&parsed))
            .collect::<Vec<_>>(),
        ["call"]
    );
    assert_eq!(
        parsed
            .type_references
            .type_reference_handles(*arguments)
            .len(),
        1
    );
}

#[test]
fn rejects_duplicate_names_across_lifetime_and_runtime_generic_parameters() {
    let source = "data View<'value, value> { body: @'value i32; }";
    let diagnostic = crate::tests::parse_error(source);
    assert!(
        diagnostic
            .message
            .contains("duplicate generic parameter `value`")
    );
}

#[test]
fn rejects_lifetime_parameters_and_arguments_after_runtime_generics() {
    for source in [
        "data Bad<T, 'buf> { body: @'buf T; }",
        "data View<'buf, T> { body: @'buf T; } machine bad<'call>(value: @'call i32) -> View<i32, 'call> {}",
    ] {
        let tokens = Lexer::new(source)
            .tokenize()
            .expect("tokenize should succeed");
        let diagnostic =
            parse_syntax_trees(&tokens).expect_err("late lifetime generic must reject");
        assert!(
            diagnostic.message.contains("lifetime")
                && diagnostic
                    .message
                    .contains("precede type, const, and machine"),
            "unexpected diagnostic: {}",
            diagnostic.message
        );
    }
}

#[test]
fn parses_consecutive_bodyless_boundary_machines() {
    let source = r#"
        boundary data Carrier;

        boundary machine add(a: Carrier, b: Carrier) -> Carrier
        ensures add(a, b) == add(b, a);

        boundary machine multiply(a: Carrier, b: Carrier) -> Carrier
        ensures multiply(a, b) == multiply(b, a);
    "#;

    let parsed = crate::tests::parse_source(source);
    assert_eq!(parsed.root_item_count(), 3);
}

#[test]
fn parses_generic_standalone_conformance_arguments() {
    let source = r#"
        trait Converter<Source, Target> {
        }

        ScalarConversion satisfies Converter<i32, bool> {}
    "#;

    let parsed = crate::tests::parse_source(source);
    let conformance = crate::tests::root_conformance(&parsed, "conformance root item");
    let arguments = parsed
        .type_references
        .type_reference_handles(conformance.trait_arguments);
    assert_eq!(arguments.len(), 2);
    assert!(matches!(
        parsed.type_references.type_reference(arguments[0]),
        TypeReferenceNode::Named(name) if name.as_str(&parsed) == "i32"
    ));
    assert!(matches!(
        parsed.type_references.type_reference(arguments[1]),
        TypeReferenceNode::Named(name) if name.as_str(&parsed) == "bool"
    ));
    assert_eq!(
        conformance
            .alias
            .as_ref()
            .map(|alias| alias.as_str(&parsed)),
        Some("ScalarConversion")
    );
}

#[test]
fn parses_name_owned_generic_conformance_telescope() {
    let source = r#"
        data ConvertFn<Source> = machine(value: Source) -> u64;
        trait Converter<'view, Source, Target> {}

        GenericConversion<'scope, Source, const Width: u64, const Convert: ConvertFn<Source>>
            satisfies Converter<'scope, Source, u64>
        {}
    "#;

    let parsed = crate::tests::parse_source(source);
    let conformance = crate::tests::root_conformance(&parsed, "conformance root item");

    assert_eq!(conformance.lifetime_parameters.len(), 1);
    assert_eq!(conformance.lifetime_parameters[0].as_str(&parsed), "scope");
    assert_eq!(conformance.trait_lifetime_arguments.len(), 1);
    assert_eq!(
        conformance.trait_lifetime_arguments[0].as_str(&parsed),
        "scope"
    );
    let parameters = parsed.items.type_parameters(conformance.type_parameters);
    assert_eq!(parameters.len(), 3);
    assert_eq!(parameters[0].name.as_str(&parsed), "Source");
    assert!(matches!(parameters[0].kind, TypeParameterKind::Type));
    assert_eq!(parameters[1].name.as_str(&parsed), "Width");
    assert!(matches!(
        parameters[1].kind,
        TypeParameterKind::Const { .. }
    ));
    assert_eq!(parameters[2].name.as_str(&parsed), "Convert");
    assert!(matches!(
        parameters[2].kind,
        TypeParameterKind::Const { .. }
    ));
}

#[test]
fn named_implementation_lookahead_stays_within_the_fact_cursor() {
    use crate::declarations::items::named_implementation_prefix;
    use crate::token_input::cursor::Input;

    for (source, expected) in [
        ("Name /* gap */ satisfies", true),
        ("Name<T, F<U>> /* gap */ satisfies", true),
        ("Name<[T; (a > b)]> satisfies", true),
        ("Name<T> satisfies_more", false),
        ("machine satisfies Trait", false),
        ("Name<T; Next> satisfies Trait", false),
        ("Name<T {}> satisfies Trait", false),
        ("Name<T)> satisfies Trait", false),
        ("Name<T]> satisfies Trait", false),
        ("Name<T<U> satisfies Trait", false),
        ("Name<T> /* gap */", false),
    ] {
        let tokens = Lexer::new(source).tokenize().expect("tokenize prefix");
        let source_id = source_text::SourceId::default();
        let mut trees = syntax_trees::SyntaxTrees::new(source_id);
        let input = Input::new(source_id, &tokens, &mut trees);
        assert_eq!(named_implementation_prefix(input), expected, "{source}");
        if expected {
            let clause = input.after_raw_prefix(input.len() - 1);
            assert!(clause.at_contextual("satisfies"));
            assert!(!named_implementation_prefix(input.slice_before(clause)));
        }
    }
}

#[test]
fn generic_implementation_after_a_domain_owns_its_parameters() {
    let parsed = crate::tests::parse_source(
        "domain i32::Ready requires true
         Convert<T, const Width: u64> /* gap */ satisfies Converter<T> {}",
    );
    let mut items = parsed.root_items();
    let Some(Item::Domain(domain)) = items.next() else {
        panic!("expected domain");
    };
    assert_eq!(parsed.items.proof_facts(domain.facts).len(), 1);
    let Some(Item::Conformance(implementation)) = items.next() else {
        panic!("expected implementation");
    };
    let [element, width] = parsed.items.type_parameters(implementation.type_parameters) else {
        panic!("expected two implementation parameters");
    };
    assert_eq!(element.name.as_str(&parsed), "T");
    assert_eq!(width.name.as_str(&parsed), "Width");
    assert!(items.next().is_none());
}

#[test]
fn parses_named_implementation_block() {
    let source = r#"
        trait Evidence {
            machine witness(value: i32);
        }

        ConcreteEvidence satisfies Evidence {
            machine witness(value: i32) { }
        }
    "#;

    let parsed = crate::tests::parse_source(source);
    let conformance = crate::tests::root_conformance(&parsed, "conformance root item");
    assert_eq!(
        conformance
            .alias
            .as_ref()
            .map(|alias| alias.as_str(&parsed)),
        Some("ConcreteEvidence")
    );
    assert_eq!(
        parsed.items.conformance_members(conformance.members).len(),
        1
    );
}

#[test]
fn named_implementation_requires_a_closed_body() {
    for source in [
        "satisfies Evidence { }",
        "ConcreteEvidence satisfies Evidence;",
    ] {
        let tokens = Lexer::new(source)
            .tokenize()
            .expect("tokenize should succeed");
        assert!(
            parse_syntax_trees(&tokens).is_err(),
            "bodyless implementation must not parse: {source}"
        );
    }
}

#[test]
fn data_subject_satisfaction_is_rejected() {
    for source in [
        "trait Ranked<Item> { } data Card { } PowerOrder: Card satisfies Ranked<Card> { }",
        "trait Ranked<Item> { } data Card { } PowerOrder: Card satisfies Ranked<Card>;",
        "trait Ranked<Item> { } PowerOrder<Item>: Item satisfies Ranked<Item> { }",
    ] {
        let error = crate::tests::parse_error(source);
        crate::tests::expect_error(&error, "`data` cannot satisfy traits directly");
    }
}

#[test]
fn qualified_trait_requirement_names_are_rejected() {
    let error = crate::tests::parse_error(
        "trait Ranked<Item> { machine Self::before(value: @Item, other: @Item) -> bool; }",
    );
    crate::tests::expect_error(&error, "must use a bare name");
}

#[test]
fn retired_conformance_alias_order_is_rejected() {
    for source in [
        "Item satisfies Shape as Primary {}",
        "satisfies Evidence as ConcreteEvidence {}",
    ] {
        crate::tests::parse_error(source);
    }
}

#[test]
fn parses_closed_conformance_block_members() {
    let source = r#"
        trait Ranked<Item> {
            machine before(value: @Item, other: @Item) -> bool;
            machine rank_value(value: @Item) -> u32;
        }

        data Card { power: u32; }

        machine Card::stable_rank_value(value: @Card) -> u32 { }

        PowerOrder satisfies Ranked<Card> {
            machine before(value: @Card, other: @Card) -> bool { }

            machine rank_value(value: @Card) -> u32 { Card::stable_rank_value(value) }
        }
    "#;

    let parsed = crate::tests::parse_source(source);
    let conformance = crate::tests::root_conformance(&parsed, "conformance root item");
    let [before, rank_value] = parsed.items.conformance_members(conformance.members) else {
        panic!("two retained conformance members");
    };
    for (member, expected) in [(before, "before"), (rank_value, "rank_value")] {
        assert!(
            matches!(
                member,
                syntax_trees::item::ConformanceMember::Machine(machine)
                    if machine.name.as_str(&parsed) == expected
            ),
            "member `{expected}` is an inline machine"
        );
    }
}

#[test]
fn selection_row_names_its_slot_and_the_existing_machine() {
    let source = r#"
        trait Ranked<Item> { machine rank_value(value: @Item) -> u32; }
        data Card { power: u32; }
        PowerOrder satisfies Ranked<Card> {
            Ranked::rank_value = ranking::stable_rank_value;
        }
    "#;

    let parsed = crate::tests::parse_source(source);
    let conformance = crate::tests::root_conformance(&parsed, "conformance root item");
    let [member] = parsed.items.conformance_members(conformance.members) else {
        panic!("one retained conformance member");
    };
    let syntax_trees::item::ConformanceMember::Selection {
        declaring_trait,
        requirement,
        target,
    } = member
    else {
        panic!("the member is a selection row");
    };
    assert_eq!(declaring_trait.as_str(&parsed), "Ranked");
    assert_eq!(requirement.as_str(&parsed), "rank_value");
    assert_eq!(
        parsed
            .items
            .identifier_path_members(*target)
            .iter()
            .map(|member| member.as_str(&parsed))
            .collect::<Vec<_>>(),
        ["ranking", "stable_rank_value"]
    );
}

#[test]
fn closed_conformance_member_carries_one_exact_edge_for_its_own_requirement() {
    let source = r#"
        trait Ranked<Item> { machine before(value: @Item, other: @Item) -> bool; }
        data Card { }
        PowerOrder satisfies Ranked<Card> {
            machine before(value: @Card, other: @Card) -> bool
                satisfies Ranked<Card>::before
            { }
        }
    "#;

    let parsed = crate::tests::parse_source(source);
    let conformance = crate::tests::root_conformance(&parsed, "conformance root item");
    let [member] = parsed.items.conformance_members(conformance.members) else {
        panic!("one retained conformance member");
    };
    let syntax_trees::item::ConformanceMember::Machine(machine) = member else {
        panic!("the member is an inline machine");
    };
    let [edge] = parsed.items.satisfies_clauses(machine.satisfies) else {
        panic!("the member retains its one exact edge");
    };
    assert_eq!(edge.trait_name.as_str(&parsed), "Ranked");
}

#[test]
fn rejects_retired_machine_where_clause() {
    let source = r#"
        trait Converter<Message> { }

        machine inspect<T, Message>(value: @T)
        where
            T satisfies Converter<Message>
        { }
    "#;

    let error = crate::tests::parse_error(source);
    crate::tests::expect_error(&error, "found identifier `where`");
}

#[test]
fn parses_evidence_binder_in_machine_telescope() {
    let source = r#"
        trait Ranked<Element> {}

        machine sort<Element, const Order: Ranked<Element>>(
            values: @mutable [Element]
        ) {}
    "#;
    let parsed = crate::tests::parse_source(source);
    let machine = crate::tests::root_machine(&parsed, "machine");

    let parameters = parsed.items.type_parameters(machine.type_parameters);
    assert_eq!(parameters.len(), 2);
    assert_eq!(parameters[0].name.as_str(&parsed), "Element");
    assert_eq!(parameters[1].name.as_str(&parsed), "Order");
    assert!(matches!(
        parameters[1].kind,
        TypeParameterKind::Const { .. }
    ));
}

#[test]
fn rejects_subject_spelled_evidence_binder() {
    let source = r#"
        trait Ranked {}

        machine sort<Element, Order: Element satisfies Ranked>(
            values: @mutable [Element]
        ) {}
    "#;
    let error = crate::tests::parse_error(source);
    crate::tests::expect_error(&error, "a conformance has no data subject");
}

#[test]
fn rejects_retired_dyn_type_forms() {
    for source in [
        "machine inspect(order: dyn Ranked<Card>) {}",
        "machine inspect(order: dyn Ranked) {}",
        "machine inspect(order: dyn Ranked<_>) {}",
        "machine inspect(order: @dyn Ranked<Card>) {}",
        "machine inspect(order: @mutable dyn Ranked<Card>) {}",
        "machine inspect(order: @dyn Card::PowerOrder) {}",
        "data Choices { order: [dyn Ranked<Card>; 2]; }",
        "machine choose() { let order: u64 = PowerOrder as dyn Ranked<Card>; }",
    ] {
        let error = crate::tests::parse_error(source);
        crate::tests::expect_error(&error, "`dyn` types are retired");
        crate::tests::expect_error(&error, "machine values and `some` packages");
    }
}

#[test]
fn distinguishes_shared_mutable_and_write_only_reference_access() {
    let source = r#"
        machine borrow(shared: @u8, mutable: @mutable u8, output: @write u8) {}
    "#;

    let parsed = crate::tests::parse_source(source);
    let machine = crate::tests::root_machine(&parsed, "machine root item");
    let state = crate::tests::entry_state(&parsed, machine);
    let accesses = parsed
        .items
        .state_parameters(state.parameters)
        .iter()
        .map(|parameter| {
            let parameter = parsed.items.state_parameter(*parameter);
            let TypeReferenceNode::Reference { access, .. } = parsed
                .type_references
                .type_reference(parameter.type_reference)
            else {
                panic!("parameter should be borrowed");
            };
            *access
        })
        .collect::<Vec<_>>();

    assert_eq!(
        accesses,
        vec![
            ReferenceAccess::Shared,
            ReferenceAccess::Mutable,
            ReferenceAccess::WriteOnly,
        ]
    );
}

#[test]
fn parses_trait_header_evidence_binder() {
    let source = r#"
        trait CallingPolicy { }
        trait Calling<const Policy: CallingPolicy>
        { }
    "#;

    let parsed = crate::tests::parse_source(source);
    let trait_definition = parsed
        .root_items()
        .find_map(|item| match item {
            Item::Trait(trait_definition) if trait_definition.name.as_str(&parsed) == "Calling" => {
                Some(trait_definition)
            }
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
        .expect("generic trait");
    let parameters = parsed
        .items
        .type_parameters(trait_definition.type_parameters);
    assert_eq!(parameters.len(), 1);
    assert_eq!(parameters[0].name.as_str(&parsed), "Policy");
    assert!(matches!(
        parameters[0].kind,
        TypeParameterKind::Const { .. }
    ));
}

#[test]
fn parses_attached_main_state_name_as_main() {
    let source = r#"
        data Main {
        }

        machine Main::main(main: @mutable Main) {}
        "#;

    let parsed = crate::tests::parse_source(source);
    let machine = crate::tests::root_machine(&parsed, "machine root item");
    let state = crate::tests::entry_state(&parsed, machine);
    assert_eq!(state.name.as_str(&parsed), "main");
}

#[test]
fn retired_spawn_forms_name_the_task_runtime_migration() {
    for source in [
        "machine run() { spawn { Worker::run(); } }",
        "machine run() { let task: i32 = spawn { Worker::run() }; }",
    ] {
        let error = crate::tests::parse_error(source);
        let rendered = error.message;
        assert!(rendered.contains("spawn { ... }") && rendered.contains("Task<T>"));
    }
}

#[test]
fn retired_provides_declarations_name_the_external_leaf_migration() {
    for declaration in [
        "demo_target provides Flags { open_read -> Syscall(0) }",
        "host demo_target provides Flags { open_read -> Syscall(0) }",
    ] {
        let source = format!(
            "boundary trait Flags {{ machine open_read() -> i32 reaches none; }}\n{declaration}"
        );
        let error = crate::tests::parse_error(&source);
        assert!(
            error.message.contains("`provides` declarations")
                && error.message.contains("are removed")
                && error.message.contains("Build::bind_native")
        );
    }
}

#[test]
fn retired_library_block_names_the_boundary_provider_migration() {
    let source = r#"
        library TestHost = "TestHost.dylib" calling_convention c {
            entry host_write(fd: i32, count: u64) -> i32
                symbol "_host_write"
                boundary host
        }
    "#;
    let error = crate::tests::parse_error(source);
    assert!(
        error.message.contains("`library")
            && error.message.contains("was removed")
            && error.message.contains("Build::bind_native")
            && error.message.contains("ForeignBinding::DllImport"),
        "got: {}",
        error.message
    );
}

#[test]
fn retired_abi_declaration_names_requirement_owned_calling_policy() {
    let error = crate::tests::parse_error(r#"abi "C""#);
    assert!(error.message.contains("`boundary machine ...`"));
    assert!(error.message.contains("satisfied requirement"));
    assert!(error.message.contains("calling convention"));
    assert!(!error.message.contains("inferred from the image"));
    assert!(!error.message.contains("boundary(<Plan>)"));
}

#[test]
fn external_stack_demand_reads_three_semantic_tokens_across_trivia() {
    for demand in ["stack 32 bytes", "stack /* limit */ 32 // count\n bytes"] {
        let source = format!("boundary machine wait() reaches none {demand};");
        let parsed = crate::tests::parse_source(&source);
        assert_eq!(
            crate::tests::root_machine_unwrap(&parsed).admitted_same_stack_bytes,
            32
        );
    }

    let source = "boundary machine wait() reaches none stack 0 bytes;";
    let tokens = crate::frontend_fixture::Lexer::new(source)
        .tokenize()
        .unwrap();
    let error = crate::parse_syntax_trees(&tokens).unwrap_err();
    assert!(error.message.contains("positive byte count"));
}

#[test]
fn ordinary_stack_demand_reports_the_next_token_or_end_of_source() {
    let machine = "machine f() stack 8 bytes;";
    for (tail, width) in [("", 0), (" // end", 0), ("data D {}", 4)] {
        let source = format!("{machine}{tail}");
        let tokens = crate::frontend_fixture::Lexer::new(&source)
            .tokenize()
            .unwrap();
        let error = crate::parse_syntax_trees(&tokens).unwrap_err();
        assert_eq!(error.kind, diagnostics::ParseRefusalKind::InvalidClause);
        assert!(
            error
                .message
                .contains("allowed only on a `boundary machine`")
        );
        let start = source.find("data").unwrap_or(source.len());
        assert_eq!(error.source_span.span.start, start);
        assert_eq!(error.source_span.span.end, start + width);
    }
}

#[test]
fn caller_stack_is_an_explicit_external_requirement() {
    let text = "boundary trait Firmware { machine emit() reaches none stack 128 bytes; }";
    let parsed = crate::tests::parse_source(text);
    let Some(Item::Trait(interface)) = parsed.root_items().next() else {
        panic!("boundary trait");
    };
    let [emit] = parsed.items.state_signatures(interface.machines) else {
        panic!("one method");
    };
    assert_eq!(
        parsed
            .items
            .state_signature(*emit)
            .admitted_same_stack_bytes,
        128
    );

    for (wrong, expected) in [
        (text.replace("128 bytes", "0 bytes"), "positive byte count"),
        (
            text.replace("128 bytes;", "128 bytes stack 64 bytes;"),
            "duplicate",
        ),
        (
            text.replace("boundary trait", "trait"),
            "bodyless foreign boundary requirement",
        ),
        (
            text.replace("128 bytes;", "128 bytes { }"),
            "bodyless foreign boundary requirement",
        ),
    ] {
        let tokens = crate::frontend_fixture::Lexer::new(&wrong)
            .tokenize()
            .unwrap();
        let error = crate::parse_syntax_trees(&tokens).unwrap_err();
        assert!(error.message.contains(expected), "{}", error.message);
    }
}

#[test]
fn rejects_multiple_satisfies_clauses_on_one_machine() {
    crate::tests::parse_source(
        "machine clear(item: @mutable u32) satisfies A::clear { $item = 0; }",
    );
    for source in [
        "machine clear(item: @mutable u32) satisfies A::clear, B::clear { $item = 0; }",
        "machine clear(item: @mutable u32) satisfies A::clear satisfies B::clear { $item = 0; }",
        "machine clear(item: @mutable u32) satisfies A::clear reaches none satisfies B::clear { $item = 0; }",
    ] {
        let error = crate::tests::parse_error(source);
        assert_eq!(error.kind, diagnostics::ParseRefusalKind::RetiredSyntax);
        assert!(
            error.message.contains("at most one requirement"),
            "{source}: {}",
            error.message
        );
    }
}
