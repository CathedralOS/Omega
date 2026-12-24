// Tests type properties (`[copy]`, `[linear]`), traits and operator-token machines, operational/reach/crash contracts, and outcome-specific `ensures` rows.

use crate::frontend_fixture::Lexer;
use crate::parse_syntax_trees;
use language_core::DataSupplyMode;
use language_core::Multiplicity;
use language_core::OperatorSpelling;
use syntax_trees::expression::ExpressionNode;
use syntax_trees::item::CapabilityContractKind;
use syntax_trees::item::CapabilityMember;
use syntax_trees::item::CrashCause;
use syntax_trees::item::Item;
use syntax_trees::item::Machine;
use syntax_trees::statement::StatementNode;
use syntax_trees::statement::TransitionExit;

#[test]
fn retired_capability_entry_names_the_boundary_provider_migration() {
    let source = r#"
        capability TestHost {
            entry /* gap */ host_write(fd: i32, count: u64) -> i32 {
                requires true;
                boundary host;
            }
        }
    "#;
    let error = crate::tests::parse_error(source);
    let span = error.source_span.span;
    assert_eq!(&source[span.start..span.end], "entry");
    assert!(
        error
            .message
            .contains("`capability { entry ... }` was removed")
            && error.message.contains("`boundary trait`")
            && error.message.contains("Build::bind_native"),
        "got: {}",
        error.message
    );

    let current = r#"
        capability Current {
            entry /* gap */ : bool8;
            state inspect() {
                requires true;
            }
        }
    "#;
    let syntax = crate::tests::parse_source(current);
    let Some(Item::Capability(capability)) = syntax.root_items().next() else {
        panic!("expected capability");
    };
    let [CapabilityMember::Field(field), CapabilityMember::State(_)] =
        syntax.items.capability_members(capability.members)
    else {
        panic!("expected ordinary field followed by current state member");
    };
    assert_eq!(field.name.as_str(&syntax), "entry");
}

#[test]
fn capability_states_keep_their_own_contracts_and_member_boundaries() {
    for first_state in [
        "{ requires true; ensures true }",
        "requires true /* gap */ ensures true",
    ] {
        let source = format!(
            "capability Current {{ state read() {first_state} state write() requires true; entry: bool8; }}"
        );
        let syntax = crate::tests::parse_source(&source);
        let Some(Item::Capability(capability)) = syntax.root_items().next() else {
            panic!("expected capability");
        };
        let [
            CapabilityMember::State(read),
            CapabilityMember::State(write),
            CapabilityMember::Field(field),
        ] = syntax.items.capability_members(capability.members)
        else {
            panic!("expected two states and an entry field");
        };
        let [requires, ensures] = syntax.items.capability_contracts(read.contracts) else {
            panic!("expected two contracts on read");
        };
        assert!(matches!(requires.kind, CapabilityContractKind::Requires));
        assert!(matches!(ensures.kind, CapabilityContractKind::Ensures));
        let [requires] = syntax.items.capability_contracts(write.contracts) else {
            panic!("expected one contract on write");
        };
        assert!(matches!(requires.kind, CapabilityContractKind::Requires));
        assert_eq!(field.name.as_str(&syntax), "entry");
    }
    for tail in ["state write()", "entry: bool8;", ""] {
        let source = format!("capability Current {{ state read() {{ requires true; {tail}");
        let error = crate::tests::parse_error(&source);
        assert!(
            error.message.contains("expected capability contract"),
            "{error:?}"
        );
    }
}

#[test]
fn ordinary_entry_named_calls_do_not_become_retired_members() {
    for body in [
        "entry();",
        "entry(value);",
        "entry(other(value)) /* gap */ ;",
        "entry(other(value)) + 1",
        "entry()",
        "let answer: i32 = entry();",
    ] {
        let source = format!("machine entry() -> i32 {{ 7 }} machine run() {{ {body} }}");
        let tokens = Lexer::new(&source)
            .tokenize()
            .expect("tokenize ordinary entry call");
        parse_syntax_trees(&tokens).unwrap_or_else(|error| panic!("{body}: {}", error.message));
    }
}

#[test]
fn malformed_entry_call_reports_the_broken_group() {
    for (source, unexpected) in [
        ("machine run() { entry([value) {} }", ")"),
        ("machine run() { entry(value]) {} }", "]"),
    ] {
        let error = crate::tests::parse_error(source);
        let span = error.source_span.span;
        assert_eq!(
            &source[span.start..span.end],
            unexpected,
            "{source}: {error:?}"
        );
    }
}

#[test]
fn retired_explicit_machine_entry_members_name_the_machine_body_migration() {
    for retired in [
        "machine run { entry() {} }",
        "machine run { entry begin() {} }",
        "machine run { public entry() {} }",
        "machine run { public entry begin() {} }",
        "machine run { entry(other(value)) /* gap */ {} }",
        "machine run { entry(other(value)) -> u32 {} }",
        "machine run { entry() /* gap */ requires true {} }",
        "machine run { entry() ensures true {} }",
        "machine run { entry() crashes? Trap {} }",
        "machine run { entry() reaches Access {} }",
        "machine run { entry() blocks? {} }",
        "machine run { entry() suspends? {} }",
    ] {
        let error = crate::tests::parse_error(retired);
        assert!(
            error.message.contains("nested `entry` blocks were removed")
                && error.message.contains("`machine`")
                && error.message.contains("directly in its body")
                && error.message.contains("`public machine`"),
            "got for {retired:?}: {}",
            error.message
        );
    }
}

#[test]
fn retired_trailing_boundary_contracts_name_current_boundary_surfaces() {
    for retired in [
        "machine run() boundary host {}",
        "machine run() boundary LegacyHost {}",
        "capability Legacy { state run() { boundary host; } }",
        "capability Legacy { state run() { boundary LegacyHost; } }",
    ] {
        let error = crate::tests::parse_error(retired);
        assert!(
            error
                .message
                .contains("trailing `boundary host` and `boundary Name` clauses were removed")
                && error.message.contains("`boundary trait`")
                && error.message.contains("`boundary machine`")
                && error.message.contains("Build::bind_native"),
            "got for {retired:?}: {}",
            error.message
        );
    }
}

#[test]
fn user_defined_generic_and_borrowed_type_names_are_ordinary() {
    crate::tests::parse_source(
        r#"
        data Join<T> { value: T; }
        data relaxed { value: i32; }
        machine read(join: @Join<relaxed>, item: @relaxed) -> i32 {
            item.value
        }
    "#,
    );
    crate::tests::parse_source(
        "data Join { value: i32; } machine Join::join(join: @Join) -> i32 { join.value }",
    );
    crate::tests::parse_error("machine read(item: @relaxed i32) {}");
}

#[test]
fn linear_property_is_first_class_on_data_and_type_parameters() {
    let source = r#"
        data Receipt [linear] {}
        data Envelope<T [linear]> [linear] { value: T; }
    "#;
    let parsed = crate::tests::parse_source(source);
    let data: Vec<_> = parsed
        .root_items()
        .filter_map(|item| match item {
            Item::Data(data) => Some(data),
            Item::Capability(_)
            | Item::Conformance(_)
            | Item::Const(_)
            | Item::Domain(_)
            | Item::Measure(_)
            | Item::Package(_)
            | Item::Use(_)
            | Item::Machine(_)
            | Item::Trait(_)
            | Item::TypeAlias(_) => None,
        })
        .collect();

    assert_eq!(data.len(), 2);
    assert_eq!(data[0].properties.multiplicity, Multiplicity::Linear);
    assert_eq!(data[1].properties.multiplicity, Multiplicity::Linear);
    let parameter = &parsed.items.type_parameters(data[1].type_parameters)[0];
    assert_eq!(parameter.bounds.multiplicity, Multiplicity::Linear);
}

#[test]
fn multiplicity_property_lists_accept_trailing_commas() {
    let source = "data Copy [copy,] {} data Linear [linear,] {}";
    let parsed = crate::tests::parse_source(source);
    let multiplicities = parsed
        .root_items()
        .filter_map(|item| match item {
            Item::Data(data) => Some(data.properties.multiplicity),
            Item::Capability(_)
            | Item::Conformance(_)
            | Item::Const(_)
            | Item::Domain(_)
            | Item::Measure(_)
            | Item::Package(_)
            | Item::Use(_)
            | Item::Machine(_)
            | Item::Trait(_)
            | Item::TypeAlias(_) => None,
        })
        .collect::<Vec<_>>();

    assert_eq!(
        multiplicities,
        vec![Multiplicity::Unrestricted, Multiplicity::Linear,]
    );
}

#[test]
fn property_diagnostics_resume_after_trivia_except_at_retired_carry() {
    for (properties, message, at) in [
        (
            "copy, copy /* gap */",
            "duplicate type property `copy`",
            "]",
        ),
        ("linear, linear", "duplicate type property `linear`", "]"),
        ("linear, copy", "`linear` was already declared", "]"),
        ("copy, linear", "`copy` was already declared", "]"),
        ("carry", "not a valid type property", "carry"),
        ("if", "unknown type property", "]"),
    ] {
        let source = format!("data Bad [{}{properties}] {{}}", " ".repeat(520));
        let error = crate::tests::parse_error(&source);
        assert!(error.message.contains(message), "{error:?}");
        assert_eq!(
            error.source_span.span.start,
            source.find(at).unwrap(),
            "{properties}"
        );
    }
}

#[test]
fn copy_and_linear_properties_are_mutually_exclusive() {
    for source in ["data Bad [copy, linear] {}", "data Bad [linear, copy] {}"] {
        let error = crate::tests::parse_error(source);
        assert!(error.message.contains("mutually exclusive"));
    }
}

/// `wiki/spec/resources/suspension.md`: "`carry(...)` is invalid on nominal
/// data, transparent aliases and binders, including an exact restatement on
/// an alias." Each place is refused at the word `carry`, whatever its axes.
#[test]
fn carry_is_refused_on_data_aliases_and_binders() {
    let policy = "carry(suspension: forbidden, cpu: same, thread: any, address: stable)";
    for (source, column) in [
        (format!("data Lease [{policy}] {{}}"), 12),
        (format!("data Alias [copy, {policy}] = u64;"), 18),
        (format!("data Envelope<T [{policy}]> {{ value: T; }}"), 17),
        ("data Lease [carry(cpu: any)] {}".to_owned(), 12),
    ] {
        let error = crate::tests::parse_error(&source);
        assert!(
            error
                .message
                .contains("`carry(...)` is not a valid type property"),
            "{source}: {}",
            error.message
        );
        assert_eq!(error.source_span.span.start, column, "{source}");
    }
}

#[test]
fn send_property_stays_retired() {
    let retired = "data Bad [send] {}";
    let error = crate::tests::parse_error(retired);
    assert!(error.message.contains("`[send]` is retired"));
}

#[test]
fn boundary_data_parses_as_an_opaque_carrier_without_a_shape() {
    let parsed = crate::tests::parse_source("boundary data ProviderToken [linear];");
    let data = crate::tests::root_data(&parsed, "data item");

    assert_eq!(data.supply_mode, DataSupplyMode::BoundaryOpaque);
    assert!(data.members.is_empty());
    assert_eq!(data.properties.multiplicity, Multiplicity::Linear);
}

#[test]
fn parses_plain_and_boundary_traits() {
    let source = r#"
        trait Drawable<Shape> {
            machine draw(value: @Shape, canvas: @mutable Canvas);
        }

        boundary trait Console {
            machine write_line(text: String)
            reaches
                Console;
        }
        "#;

    let parsed = crate::tests::parse_source(source);
    let traits: Vec<_> = parsed
        .root_items()
        .filter_map(|item| match item {
            Item::Trait(trait_definition) => Some(trait_definition),
            Item::Capability(_)
            | Item::Conformance(_)
            | Item::Const(_)
            | Item::Data(_)
            | Item::Domain(_)
            | Item::Measure(_)
            | Item::Package(_)
            | Item::Use(_)
            | Item::Machine(_)
            | Item::TypeAlias(_) => None,
        })
        .collect();

    assert_eq!(traits.len(), 2);
    assert_eq!(traits[0].name.as_str(&parsed), "Drawable");
    assert!(!traits[0].is_boundary);
    assert_eq!(traits[0].machines.len(), 1);
    assert_eq!(traits[1].name.as_str(&parsed), "Console");
    assert!(traits[1].is_boundary);
    assert_eq!(traits[1].machines.len(), 1);
    let signature_handle = parsed.items.state_signatures(traits[1].machines)[0];
    let signature = parsed.items.state_signature(signature_handle);
    let service_reaches = parsed
        .type_references
        .type_reference_handles(signature.service_reaches);
    assert_eq!(service_reaches.len(), 1);
    assert!(
        matches!(parsed.type_references.type_reference(service_reaches[0]), syntax_trees::types::TypeReferenceNode::Named(name) if name.as_str(&parsed) == "Console")
    );
}

#[test]
fn parses_trait_owned_fixed_operator_requirements() {
    let source = r#"
        trait Ranked<T> {
            machine < compare(left: T, right: T) -> bool8;
            machine equivalent(left: T, right: T) -> bool8;
        }
    "#;
    let parsed = crate::tests::parse_source(source);
    let trait_definition = crate::tests::root_trait(&parsed, "Ranked trait");
    let requirements = parsed.items.state_signatures(trait_definition.machines);

    assert_eq!(requirements.len(), 2);
    assert_eq!(
        parsed.items.state_signature(requirements[0]).spelling,
        Some(OperatorSpelling::Less)
    );
    assert_eq!(parsed.items.state_signature(requirements[1]).spelling, None);
}

#[test]
fn rejects_retired_operator_introducer_on_trait_requirements() {
    for source in [
        "trait Ranked<T> { operator < compare(left: T, right: T) -> bool8; }",
        "trait Ranked<T> { operator equivalent(left: T, right: T) -> bool8; }",
    ] {
        let error = crate::tests::parse_error(source);
        crate::tests::expect_error(&error, "the `operator` introducer is retired");
    }
}

#[test]
fn parses_independent_operational_clauses_on_machines_and_requirements() {
    let source = r#"
        machine run() reaches Console suspends blocks {
        }

        trait Worker {
            machine wait() reaches Clock suspends blocks ensures true;
        }

        data CallbackFn = machine() suspends blocks;
        machine schedule<const Callback: CallbackFn>() {
        }
        "#;

    let parsed = crate::tests::parse_source(source);
    let machine = crate::tests::root_machine(&parsed, "machine item");
    assert!(machine.suspends);
    assert!(machine.blocks);
    assert_eq!(machine.suspends_keyword_source_spans.len(), 1);
    assert_eq!(machine.blocks_keyword_source_spans.len(), 1);
    let service_reaches = parsed
        .type_references
        .type_reference_handles(machine.service_reaches);
    assert_eq!(service_reaches.len(), 1);
    assert!(
        matches!(parsed.type_references.type_reference(service_reaches[0]), syntax_trees::types::TypeReferenceNode::Named(name) if name.as_str(&parsed) == "Console")
    );

    let trait_definition = crate::tests::root_trait(&parsed, "trait item");
    let signature_handle = parsed.items.state_signatures(trait_definition.machines)[0];
    let signature = parsed.items.state_signature(signature_handle);
    assert!(signature.suspends);
    assert!(signature.blocks);
    assert_eq!(signature.suspends_keyword_source_spans.len(), 1);
    assert_eq!(signature.blocks_keyword_source_spans.len(), 1);
    let service_reaches = parsed
        .type_references
        .type_reference_handles(signature.service_reaches);
    assert_eq!(service_reaches.len(), 1);
    assert!(
        matches!(parsed.type_references.type_reference(service_reaches[0]), syntax_trees::types::TypeReferenceNode::Named(name) if name.as_str(&parsed) == "Clock")
    );

    let alias = parsed
        .root_items()
        .find_map(|item| match item {
            Item::TypeAlias(alias) if alias.name.as_str(&parsed) == "CallbackFn" => Some(alias),
            Item::Capability(_)
            | Item::Conformance(_)
            | Item::Const(_)
            | Item::Data(_)
            | Item::Domain(_)
            | Item::Measure(_)
            | Item::Package(_)
            | Item::Use(_)
            | Item::Machine(_)
            | Item::Trait(_)
            | Item::TypeAlias(_) => None,
        })
        .expect("structural callable alias");
    let syntax_trees::types::TypeReferenceNode::Callable { signature: handle } =
        parsed.type_references.type_reference(alias.expansion)
    else {
        panic!("CallbackFn should be a callable type alias");
    };
    let contract = parsed.items.state_signature(*handle);
    assert!(contract.suspends);
    assert!(contract.blocks);
    assert_eq!(contract.suspends_keyword_source_spans.len(), 1);
    assert_eq!(contract.blocks_keyword_source_spans.len(), 1);

    let suspends_starts = source
        .match_indices("suspends")
        .map(|(start, _)| start)
        .collect::<Vec<_>>();
    let blocks_starts = source
        .match_indices("blocks")
        .map(|(start, _)| start)
        .collect::<Vec<_>>();
    assert_eq!(suspends_starts.len(), 3);
    assert_eq!(blocks_starts.len(), 3);
    for (index, source_span) in [
        machine.suspends_keyword_source_spans[0],
        signature.suspends_keyword_source_spans[0],
        contract.suspends_keyword_source_spans[0],
    ]
    .into_iter()
    .enumerate()
    {
        assert_eq!(source_span.span.start, suspends_starts[index]);
        assert_eq!(
            &source[source_span.span.start..source_span.span.end],
            "suspends"
        );
    }
    for (index, source_span) in [
        machine.blocks_keyword_source_spans[0],
        signature.blocks_keyword_source_spans[0],
        contract.blocks_keyword_source_spans[0],
    ]
    .into_iter()
    .enumerate()
    {
        assert_eq!(source_span.span.start, blocks_starts[index]);
        assert_eq!(
            &source[source_span.span.start..source_span.span.end],
            "blocks"
        );
    }
}

#[test]
fn parses_machine_requires_before_reaches_on_one_line() {
    let source = r#"
        data App { a: u32; b: u32; }

        machine App::main(app: @mutable App) requires app.a <= app.b reaches Console {
        }
        "#;

    let parsed = crate::tests::parse_source(source);
    let machine = crate::tests::root_machine(&parsed, "machine item");

    let service_reaches = parsed
        .type_references
        .type_reference_handles(machine.service_reaches);
    assert_eq!(service_reaches.len(), 1);
    assert!(
        matches!(parsed.type_references.type_reference(service_reaches[0]), syntax_trees::types::TypeReferenceNode::Named(name) if name.as_str(&parsed) == "Console")
    );

    let [contract] = parsed.items.capability_contracts(machine.contracts) else {
        panic!("machine should carry exactly one requires contract");
    };
    assert!(matches!(contract.kind, CapabilityContractKind::Requires));
    assert_eq!(parsed.items.proof_facts(contract.facts).len(), 1);
}

#[test]
fn parses_contract_clause_orderings_and_predicate_boundaries() {
    let source = r#"
        data App { a: u32; b: u32; }

        machine App::reaches_then_requires(app: @mutable App) reaches Console requires app.a <= app.b {
        }
        machine App::requires_semicolon_reaches(app: @mutable App) requires app.a <= app.b reaches Console {
        }
        machine App::requires_newline_reaches(app: @mutable App)
            requires app.a <= app.b
            reaches Console {
        }
        machine App::requires_only(app: @mutable App) requires app.a <= app.b {
        }
        machine App::reaches_only(app: @mutable App) reaches Console {
        }
        machine App::bare(app: @mutable App) {
        }
        machine App::predicate_then_reaches(app: @mutable App) ensures app.a settled reaches Console {
        }

        trait Visitor<Visited> {
            machine visit(value: @mutable Visited) requires value.a <= value.b reaches Console;
        }
        "#;

    let parsed = crate::tests::parse_source(source);

    let machine = |name: &str| {
        parsed
            .root_items()
            .find_map(|item| match item {
                Item::Machine(machine) if machine.name.as_str(&parsed) == name => Some(machine),
                Item::Capability(_)
                | Item::Conformance(_)
                | Item::Const(_)
                | Item::Data(_)
                | Item::Domain(_)
                | Item::Measure(_)
                | Item::Package(_)
                | Item::Use(_)
                | Item::Machine(_)
                | Item::Trait(_)
                | Item::TypeAlias(_) => None,
            })
            .unwrap_or_else(|| panic!("machine {name}"))
    };
    let reach_count = |machine: &Machine| {
        parsed
            .type_references
            .type_reference_handles(machine.service_reaches)
            .len()
    };
    let contracts = |machine: &Machine| parsed.items.capability_contracts(machine.contracts);

    for (name, reaches, contracts_count) in [
        ("App::reaches_then_requires", 1usize, 1usize),
        ("App::requires_semicolon_reaches", 1, 1),
        ("App::requires_newline_reaches", 1, 1),
        ("App::requires_only", 0, 1),
        ("App::reaches_only", 1, 0),
        ("App::bare", 0, 0),
        ("App::predicate_then_reaches", 1, 1),
    ] {
        let machine = machine(name);
        assert_eq!(reach_count(machine), reaches, "{name} service reaches");
        assert_eq!(
            contracts(machine).len(),
            contracts_count,
            "{name} contracts"
        );
    }

    let predicate_machine = machine("App::predicate_then_reaches");
    let [contract] = contracts(predicate_machine) else {
        panic!("predicate machine should carry one ensures contract");
    };
    assert!(matches!(contract.kind, CapabilityContractKind::Ensures));
    let [fact] = parsed.items.proof_facts(contract.facts) else {
        panic!("ensures contract should carry one fact");
    };
    let syntax_trees::item::ProofFact::Expression(expression) = fact else {
        panic!("predicate fact should be an expression");
    };
    assert!(matches!(
        parsed.expressions.expression(*expression),
        ExpressionNode::Call(_)
    ));

    let trait_definition = crate::tests::root_trait(&parsed, "trait item");
    let signature = parsed
        .items
        .state_signature(parsed.items.state_signatures(trait_definition.machines)[0]);
    assert_eq!(
        parsed
            .type_references
            .type_reference_handles(signature.service_reaches)
            .len(),
        1
    );
    let [signature_contract] = parsed.items.capability_contracts(signature.contracts) else {
        panic!("requirement should carry one requires contract");
    };
    assert!(matches!(
        signature_contract.kind,
        CapabilityContractKind::Requires
    ));
    assert_eq!(parsed.items.proof_facts(signature_contract.facts).len(), 1);
}

#[test]
fn rejects_malformed_requires_fact_lists() {
    for source in [
        "machine f(a: u32, b: u32) requires a <= b bogus stray { }",
        "machine f() requires; { }",
        "machine f() requires",
    ] {
        let tokens = Lexer::new(source)
            .tokenize()
            .expect("tokenize should succeed");
        assert!(
            parse_syntax_trees(&tokens).is_err(),
            "malformed requires should reject: {source}"
        );
    }
}

#[test]
fn parses_guarded_crash_buckets_on_machines_and_requirements() {
    let source = r#"
        machine divide(numerator: i32, denominator: i32)
        crashes Trap
            denominator == 0,
            numerator == 0
        crashes Abort
        {
        }

        trait Fallible {
            machine run(flag: bool8)
            crashes Abort
                flag;
        }
        "#;

    let parsed = crate::tests::parse_source(source);
    let machine = crate::tests::root_machine(&parsed, "machine item");
    let contracts = parsed.items.capability_contracts(machine.contracts);
    assert_eq!(contracts.len(), 2);
    let CapabilityContractKind::Crashes { cause, .. } = &contracts[0].kind else {
        panic!("first contract should be a crash bucket");
    };
    assert_eq!(*cause, CrashCause::Trap);
    assert_eq!(parsed.items.proof_facts(contracts[0].facts).len(), 2);

    let CapabilityContractKind::Crashes { cause, .. } = &contracts[1].kind else {
        panic!("second contract should be a crash bucket");
    };
    assert_eq!(*cause, CrashCause::Abort);
    assert!(parsed.items.proof_facts(contracts[1].facts).is_empty());

    let trait_definition = crate::tests::root_trait(&parsed, "trait item");
    let signature = parsed
        .items
        .state_signature(parsed.items.state_signatures(trait_definition.machines)[0]);
    let [contract] = parsed.items.capability_contracts(signature.contracts) else {
        panic!("requirement should carry one crash bucket");
    };
    let CapabilityContractKind::Crashes { cause, .. } = &contract.kind else {
        panic!("requirement contract should be a crash bucket");
    };
    assert_eq!(*cause, CrashCause::Abort);
    assert_eq!(parsed.items.proof_facts(contract.facts).len(), 1);
}

#[test]
fn parses_guarded_crash_bucket_on_boundary_operator_machine() {
    let source = r#"
        boundary machine / divide(numerator: i32, denominator: i32) -> i32
        crashes Trap
            denominator == 0;
    "#;
    let parsed = crate::tests::parse_source(source);
    let machine = crate::tests::root_machine(&parsed, "boundary operator machine");
    assert_eq!(machine.spelling, Some(OperatorSpelling::Divide));
    let [contract] = parsed.items.capability_contracts(machine.contracts) else {
        panic!("machine should carry one crash bucket");
    };
    let CapabilityContractKind::Crashes { cause, .. } = &contract.kind else {
        panic!("machine contract should be a crash bucket");
    };
    assert_eq!(*cause, CrashCause::Trap);
    assert_eq!(parsed.items.proof_facts(contract.facts).len(), 1);
    let keyword = contract
        .keyword_source_span
        .expect("machine crash keyword span");
    assert_eq!(&source[keyword.span.start..keyword.span.end], "crashes");
}

#[test]
fn rejects_retired_root_operator_declarations() {
    for (source, expected) in [
        (
            "operator + add(left: i32, right: i32) -> i32;",
            "standalone `operator` declarations are retired",
        ),
        (
            "public operator + add(left: i32, right: i32) -> i32;",
            "standalone `operator` declarations are retired",
        ),
        (
            "boundary operator [] Slice::index(items: @[u8], index: u64) -> u8;",
            "standalone `boundary operator` declarations are retired",
        ),
        (
            "public boundary operator [..] Slice::range(items: @[u8], start: u64, end: u64) -> @[u8];",
            "standalone `boundary operator` declarations are retired",
        ),
        (
            "operator named(left: i32, right: i32) -> i32;",
            "standalone `operator` declarations are retired",
        ),
    ] {
        let error = crate::tests::parse_error(source);
        assert_eq!(
            error.kind,
            diagnostics::ParseRefusalKind::RetiredSyntax,
            "got for {source:?}: {error:?}"
        );
        crate::tests::expect_error(&error, expected);
    }
}

#[test]
fn parses_fixed_operator_tokens_on_machine_declarations() {
    let source = r#"
        public machine + Vec2::add(left: Vec2, right: Vec2) -> Vec2 {
            add_vectors(left, right)
        }
        machine [] Slice::index(items: Slice, index: u64) -> u8 {
            0u8
        }
        machine [..] Slice::range(items: Slice, start: u64, end: u64) -> Slice {
            items
        }
        boundary machine == Vec2::equal(left: Vec2, right: Vec2) -> bool8;
        machine - subtract(left: u64, right: u64) -> u64 {
            left
        }
        machine ordinary(value: u64) -> u64 { value }
    "#;
    let parsed = crate::tests::parse_source(source);
    let machines = crate::tests::root_machines(&parsed);

    assert_eq!(machines.len(), 6);
    assert_eq!(machines[0].spelling, Some(OperatorSpelling::Add));
    assert!(machines[0].is_public);
    assert!(!machines[0].bodyless);
    assert_eq!(machines[0].name.as_str(&parsed), "Vec2::add");
    assert_eq!(machines[1].spelling, Some(OperatorSpelling::Index));
    assert_eq!(machines[2].spelling, Some(OperatorSpelling::Range));
    assert_eq!(machines[3].spelling, Some(OperatorSpelling::Equal));
    assert!(machines[3].boundary && machines[3].bodyless);
    assert_eq!(machines[4].spelling, Some(OperatorSpelling::Subtract));
    assert_eq!(machines[5].spelling, None);
}

#[test]
fn operator_spelling_preserves_the_catalog_and_token_boundaries() {
    for spelling in OperatorSpelling::ALL {
        let source = format!(
            "boundary machine {} bind(value: u8) -> u8;",
            spelling.symbol()
        );
        let parsed = crate::tests::parse_source(&source);
        assert_eq!(
            crate::tests::root_machine(&parsed, &source).spelling,
            Some(spelling)
        );
    }
    for (source, expected) in [
        ("machine > /* gap */ > bind()", "expected identifier"),
        ("machine > > bind()", "expected identifier"),
        ("machine >>| bind()", "a suffixed policy operator"),
        ("machine +! bind()", "a suffixed policy operator"),
        ("machine || bind()", "unknown operator spelling `||`"),
        (
            "machine >>>>>>>>>>>>>>>>>> bind()",
            "unknown operator spelling `>>>>>>>>>>>>>>>>>>`",
        ),
    ] {
        let error = crate::tests::parse_error(source);
        crate::tests::expect_error(&error, expected);
    }
}

#[test]
fn rejects_malformed_operator_tokens_on_machine_declarations() {
    for (source, expected) in [
        (
            "machine && add(left: i32, right: i32) -> i32 { left }",
            "unknown operator spelling `&&`",
        ),
        (
            "machine () add(left: i32) -> i32 { left }",
            "unknown operator spelling `()`",
        ),
        (
            "machine += add(left: i32, right: i32) -> i32 { left }",
            "unknown operator spelling `+=`",
        ),
        (
            "machine ! add(left: i32) -> i32 { left }",
            "unknown operator spelling `!`",
        ),
        (
            "machine + + add(left: i32, right: i32) -> i32 { left }",
            "expected identifier",
        ),
        (
            "machine + add(left: i32, right: i32) -> i32 satisfies Math::add { left }",
            "cannot declare an operator token",
        ),
        (
            "Evidence satisfies Shape { machine + area() -> u64 { 1u64 } }",
            "a conformance member supplies an implementation",
        ),
    ] {
        let error = crate::tests::parse_error(source);
        crate::tests::expect_error(&error, expected);
    }
}

#[test]
fn rejects_all_retired_invariant_declaration_forms_with_direction() {
    for (source, expected) in [
        (
            "invariant Positive(value: i32) { value > 0 }",
            "`invariant` declarations were removed",
        ),
        (
            "trait Counter { invariant self.value > 0; }",
            "`invariant` clauses are removed",
        ),
        (
            "machine Counter { invariant valid { } }",
            "machine `invariant` members were removed",
        ),
    ] {
        let error = crate::tests::parse_error(source);
        assert!(error.message.contains(expected), "got: {}", error.message);
    }
}

#[test]
fn rejects_retired_provider_item_and_operator_clause() {
    let error = crate::tests::parse_error("provider omega::host::WriteBytes : HostAbiCall;");
    crate::tests::expect_error(&error, "expected one of");

    let error = crate::tests::parse_error(
        "boundary machine [] Slice::index(items: @[u8], index: u64) -> u8 provider Slice;",
    );
    assert!(
        error.message.contains("expected") || error.message.contains("provider"),
        "unexpected error: {}",
        error.message
    );
}

#[test]
fn rejects_unknown_or_multiple_fixed_operator_tokens() {
    for source in [
        "machine && both(left: bool8, right: bool8) -> bool8 { left }",
        "machine + - ambiguous(left: i32, right: i32) -> i32 { left }",
    ] {
        let tokens = Lexer::new(source)
            .tokenize()
            .expect("tokenize should succeed");
        assert!(
            parse_syntax_trees(&tokens).is_err(),
            "unknown or multiple fixed tokens must reject: {source}"
        );
    }
}

#[test]
fn rejects_unknown_crash_causes() {
    let source = "machine fail() crashes Panic {}";
    let error = crate::tests::parse_error(source);
    crate::tests::expect_error(
        &error,
        "unknown crash cause `Panic`; expected `Trap` or `Abort`",
    );
}

#[test]
fn parses_explicit_crash_terminal_and_retires_trap_statement() {
    let source = r#"
        machine fail()
        crashes Abort
        {
            crash Abort;
        }
    "#;
    let parsed = crate::tests::parse_source(source);
    let machine = crate::tests::root_machine(&parsed, "machine item");
    let state = parsed
        .items
        .state(parsed.items.state_handles(machine.states)[0]);
    let [statement] = parsed.items.statements(state.statements) else {
        panic!("crash-only body should contain one statement");
    };
    let StatementNode::Transition(transition_handle) = parsed.statements.statement(*statement)
    else {
        panic!("crash should lower to an explicit transition exit");
    };
    let transition = parsed.statements.transition(*transition_handle);
    assert_eq!(transition.exit, TransitionExit::Crash(CrashCause::Abort));

    let error = crate::tests::parse_error("machine fail() { trap; }");
    assert!(error.message.contains("write `crash Trap;`"));
}

#[test]
fn rejects_duplicate_operational_clauses() {
    let source = "machine run() suspends suspends {}";
    let error = crate::tests::parse_error(source);
    crate::tests::expect_error(&error, "duplicate `suspends`");
}

#[test]
fn rejects_bare_reaches_before_a_body_terminator_or_another_clause() {
    for source in [
        "machine quiet() reaches {}",
        "trait Api { machine quiet() reaches; }",
        "boundary trait Api { machine quiet() reaches crashes none; }",
    ] {
        let error = crate::tests::parse_error(source);
        crate::tests::expect_error(&error, "write `reaches none`");
    }
}

#[test]
fn rejects_legacy_effects_reach_clause() {
    let source = "machine run() effects Console {}";
    let error = crate::tests::parse_error(source);
    crate::tests::expect_error(&error, "`effects` reach clause is retired");
    assert!(error.message.contains("`reaches <Service> + ...`"));
}

#[test]
fn parses_installation_bound_reach_on_bodyless_boundary_requirement() {
    let source = r#"
        boundary trait InterruptCompletion {
            machine complete(acknowledgement: u64)
            reaches <= MachineControl + PortIo;
        }
    "#;
    let parsed = crate::tests::parse_source(source);
    let trait_definition = crate::tests::root_trait(&parsed, "boundary trait");
    let signature = parsed
        .items
        .state_signature(parsed.items.state_signatures(trait_definition.machines)[0]);
    assert!(signature.service_reach_is_installation_bound);
    assert_eq!(signature.service_reaches.len(), 2);
}

#[test]
fn rejects_retired_standalone_boundary_requirement() {
    for source in [
        "public boundary requirement InterruptAcknowledgement::complete<T>(acknowledgement: T) -> bool8 reaches <= MachineControl;",
        "boundary requirement Task::finish(task: u64);",
        "boundary requirement Package::operation() {}",
        "boundary requirement Package::operation() satisfies Contract::operation;",
    ] {
        let error = crate::tests::parse_error(source);
        crate::tests::expect_error(&error, "was removed");
        crate::tests::expect_error(&error, "boundary trait");
    }
}

#[test]
fn rejects_top_level_installation_bound_reach_outside_fresh_boundary_requirement() {
    for source in [
        "machine complete() reaches <= MachineControl {}",
        "boundary machine complete() reaches <= MachineControl {}",
        "boundary machine complete() satisfies Completion::complete reaches <= MachineControl;",
        "Named satisfies Trait { machine complete() reaches <= MachineControl {} }",
    ] {
        let error = crate::tests::parse_error(source);
        crate::tests::expect_error(&error, "`reaches <= Bound`");
    }
}

#[test]
fn rejects_installation_bound_reach_outside_bodyless_boundary_requirement() {
    for source in [
        "trait Completion { machine complete() reaches <= MachineControl; }",
        "boundary trait Completion { machine complete() reaches <= MachineControl {} }",
        "data Op = machine() reaches <= MachineControl;",
    ] {
        let error = crate::tests::parse_error(source);
        crate::tests::expect_error(&error, "`reaches <= Bound`");
    }
}

#[test]
fn rejects_empty_or_mixed_installation_bound_reach_rows() {
    for source in [
        "boundary trait Completion { machine complete() reaches <=; }",
        "boundary trait Completion { machine complete() reaches MachineControl reaches <= PortIo; }",
        "boundary trait Completion { machine complete() reaches <= MachineControl reaches PortIo; }",
    ] {
        let error = crate::tests::parse_error(source);
        crate::tests::expect_error(&error, "installation-bound reach");
    }
}

#[test]
fn rejects_operational_members_in_service_reach_rows() {
    for (retired, replacement) in [
        ("Suspend", "suspends"),
        ("Block", "blocks"),
        ("thread_block", "blocks"),
    ] {
        let source = format!("machine run() reaches Console, {retired} {{}}");
        let error = crate::tests::parse_error(&source);
        assert!(error.message.contains("boundary-service identities only"));
        crate::tests::expect_error(&error, replacement);
    }
}

#[test]
fn parses_machine_contract_clauses() {
    let source = r#"
        machine distinct_indices(i: usize, j: usize)
        requires
            i < j
        ensures
            i != j
        {
        }
        "#;

    let parsed = crate::tests::parse_source(source);
    let machine = crate::tests::root_machine(&parsed, "machine root item");
    let contracts = parsed.items.capability_contracts(machine.contracts);

    assert_eq!(contracts.len(), 2);
    assert!(matches!(
        contracts[0].kind,
        CapabilityContractKind::Requires
    ));
    assert!(matches!(contracts[1].kind, CapabilityContractKind::Ensures));
    assert!(!contracts[0].facts.is_empty());
    assert!(!contracts[1].facts.is_empty());
    for (contract, keyword) in contracts.iter().zip(["requires", "ensures"]) {
        let span = contract
            .keyword_source_span
            .expect("authored contract keyword span");
        assert_eq!(&source[span.span.start..span.span.end], keyword);
    }
    assert_eq!(parsed.items.proof_facts(contracts[0].facts).len(), 1);
    assert_eq!(parsed.items.proof_facts(contracts[1].facts).len(), 1);
}

#[test]
fn rejects_named_requires_evidence_and_preserves_ensures_selectors() {
    let source = "machine forward(value: i32) requires input_proof: value > 0 {}";
    let error = crate::tests::parse_error(source);
    crate::tests::expect_error(&error, "named requires evidence is retired");

    let parsed = crate::tests::parse_source(
        "machine forward(value: i32) requires value > 0 ensures output_proof: value > 0 {}",
    );
    let machine = crate::tests::root_machine(&parsed, "machine");
    let contracts = parsed.items.capability_contracts(machine.contracts);
    assert!(contracts[0].binding.is_none());
    assert_eq!(
        contracts[1].binding.as_ref().unwrap().as_str(&parsed),
        "output_proof"
    );
}

#[test]
fn parses_outcome_specific_ensures_as_rows_without_group_identity() {
    let source = r#"
        data Outcome { case Success; case Failure; }
        machine choose() -> Outcome
        ensures Outcome::Success -> {
            true;
            selected: true;
        }
        { Outcome::Success }
    "#;
    let parsed = crate::tests::parse_source(source);
    let machine = crate::tests::root_machine(&parsed, "machine");
    let contracts = parsed.items.capability_contracts(machine.contracts);
    assert_eq!(contracts.len(), 2);
    for contract in contracts {
        let CapabilityContractKind::EnsuresForResultCase { result_case } = &contract.kind else {
            panic!("guarded guarantee row")
        };
        let names = parsed.items.identifier_path_members(*result_case);
        assert_eq!(names[0].as_str(&parsed), "Outcome");
        assert_eq!(names[1].as_str(&parsed), "Success");
        assert_eq!(parsed.items.proof_facts(contract.facts).len(), 1);
    }
    assert!(contracts[0].binding.is_none());
    assert_eq!(
        contracts[1]
            .binding
            .as_ref()
            .map(|name| name.as_str(&parsed)),
        Some("selected")
    );
}

#[test]
fn rejects_ambiguous_and_duplicate_outcome_specific_ensures_surfaces() {
    for (source, expected) in [
        (
            "machine choose() ensures result == Outcome::Success -> { true; } -> Outcome {}",
            "rejects Boolean guards",
        ),
        (
            "machine choose() ensures Outcome::Success() -> { true; } -> Outcome {}",
            "does not accept case literals",
        ),
        (
            "machine choose() -> Outcome ensures Outcome::Success -> { true; } ensures Outcome::Success -> { false; } {}",
            "duplicate outcome-specific ensures group",
        ),
        (
            "machine choose() -> Outcome ensures selected: true ensures Outcome::Success -> { selected: true; } {}",
            "duplicate machine-wide public ensures selector",
        ),
    ] {
        let error = crate::tests::parse_error(source);
        crate::tests::expect_error(&error, expected);
    }
}

#[test]
fn rejects_named_contract_with_multiple_propositions() {
    let source = r#"
        let carries(value: i32): bool8 = value > 0;
        machine invalid(value: i32)
        ensures proof: carries(value), carries(value)
        {
        }
    "#;
    let error = crate::tests::parse_error(source);
    crate::tests::expect_error(&error, "exactly one proposition");
}

#[test]
fn preserves_bodyless_guarantee_selectors_without_requires_evidence() {
    let source = r#"
        trait Evidence { machine witness(); }
        let ready(): bool8 = true;
        trait Worker {
            machine relay()
            requires ready()
            ensures output_proof: ready();
        }
    "#;
    let parsed = crate::tests::parse_source(source);
    let worker = parsed
        .root_items()
        .filter_map(|item| match item {
            Item::Trait(definition) => Some(definition),
            Item::Capability(_)
            | Item::Conformance(_)
            | Item::Const(_)
            | Item::Data(_)
            | Item::Domain(_)
            | Item::Measure(_)
            | Item::Package(_)
            | Item::Use(_)
            | Item::Machine(_)
            | Item::TypeAlias(_) => None,
        })
        .find(|definition| definition.name.as_str(&parsed) == "Worker")
        .expect("worker trait");
    let [requirement] = parsed.items.state_signatures(worker.machines) else {
        panic!("one worker requirement")
    };
    let contracts = parsed
        .items
        .capability_contracts(parsed.items.state_signature(*requirement).contracts);
    assert_eq!(contracts.len(), 2);
    assert!(contracts[0].binding.is_none());
    assert_eq!(
        contracts[1]
            .binding
            .as_ref()
            .map(|binding| binding.as_str(&parsed)),
        Some("output_proof")
    );
}

#[test]
fn parses_nested_machine_requires() {
    let source = r#"
        machine walk(value: i32) {
            transition value > 0 {
                true -> positive(value),
                false -> done()
            }

            machine positive(value: i32)
            requires
                value > 0
            {
            }

            machine done() {
            }
        }
    "#;

    let parsed = crate::tests::parse_source(source);
    let machine = crate::tests::root_machine(&parsed, "machine root item");
    let positive = machine
        .nested_machines
        .handles()
        .find_map(|handle| match parsed.items.item(handle) {
            Item::Machine(child) if child.name.as_str(&parsed) == "positive" => Some(child),
            Item::Capability(_)
            | Item::Conformance(_)
            | Item::Const(_)
            | Item::Data(_)
            | Item::Domain(_)
            | Item::Measure(_)
            | Item::Package(_)
            | Item::Use(_)
            | Item::Machine(_)
            | Item::Trait(_)
            | Item::TypeAlias(_) => None,
        })
        .expect("positive machine");
    let contracts = parsed.items.capability_contracts(positive.contracts);
    assert_eq!(contracts.len(), 1);
    assert!(matches!(
        contracts[0].kind,
        CapabilityContractKind::Requires
    ));
    assert_eq!(parsed.items.proof_facts(contracts[0].facts).len(), 1);
}

#[test]
fn parses_unguarded_crash_bucket_on_a_bodyless_machine_head() {
    let source = r#"
        boundary machine == Float::equal(left: f32, right: f32) -> bool8 crashes Trap;

        machine compare(left: f32, right: f32) -> bool8 crashes Abort {
            left == right
        }
    "#;
    let parsed = crate::tests::parse_source(source);
    let machines = crate::tests::root_machines(&parsed);
    let [equal, compare] = machines.as_slice() else {
        panic!("two machine items");
    };
    assert!(equal.bodyless && equal.boundary);
    assert_eq!(
        equal.spelling,
        Some(syntax_trees::operator_spelling::OperatorSpelling::Equal)
    );
    let [contract] = parsed.items.capability_contracts(equal.contracts) else {
        panic!("the bodyless head carries one crash bucket");
    };
    let CapabilityContractKind::Crashes { cause, .. } = &contract.kind else {
        panic!("crash bucket");
    };
    assert_eq!(*cause, CrashCause::Trap);
    assert!(parsed.items.proof_facts(contract.facts).is_empty());
    assert!(!compare.bodyless);
}

#[test]
fn bare_bodyless_machine_signature_parses_and_bodyless_satisfies_without_via_rejects() {
    let parsed =
        crate::tests::parse_source("machine Float::meaning32(value: f32) -> FloatMeaning;");
    let machine = crate::tests::root_machine(&parsed, "machine item");
    assert!(machine.bodyless && !machine.boundary && machine.spelling.is_none());
    assert_eq!(machine.name.as_str(&parsed), "Float::meaning32");

    let error =
        crate::tests::parse_error("machine realize(value: f32) -> f32 satisfies Math::identity;");
    crate::tests::expect_error(
        &error,
        "a bodyless machine must be declared `boundary machine ...;`",
    );
}

#[test]
fn contextual_clause_names_retain_their_first_contract_proposition() {
    let parsed = crate::tests::parse_source(
        r#"machine check(blocks: i64, suspends: bool8)
            requires blocks >= 0
            requires suspends
            blocks
            ensures blocks >= 0
            {}"#,
    );
    let machine = crate::tests::root_machine(&parsed, "machine");
    let contracts = parsed.items.capability_contracts(machine.contracts);
    assert_eq!(contracts.len(), 3);
    assert!(contracts.iter().all(|contract| contract.facts.count() == 1));
    assert!(machine.blocks);
}

#[test]
fn effect_rows_preserve_interleaved_signature_order() {
    use syntax_trees::types::TypeReferenceNode;

    let parsed = crate::tests::parse_source(
        "trait Router { machine forward() reaches Read<Header> invokes Decode<Payload> reaches Write<Footer> invokes Check<Packet> invokes Flush<Output>; machine reset() reaches none; }",
    );
    let router = crate::tests::root_trait(&parsed, "Router");
    let [forward, reset] = parsed.items.state_signatures(router.machines) else {
        panic!("expected forward and reset");
    };
    let forward = parsed.items.state_signature(*forward);
    let references = &parsed.type_references;
    let reaches = references.type_reference_handles(forward.service_reaches);
    let invokes = references.type_reference_handles(forward.invokes);
    assert_eq!(reaches.len(), 2);
    assert_eq!(invokes.len(), 3);
    let expected = [
        ("Read", "Header"),
        ("Write", "Footer"),
        ("Decode", "Payload"),
        ("Check", "Packet"),
        ("Flush", "Output"),
    ];
    for (handle, (service, argument)) in reaches.iter().chain(invokes).zip(expected) {
        let TypeReferenceNode::Generic {
            base_name,
            arguments,
            ..
        } = references.type_reference(*handle)
        else {
            panic!("expected {service} application");
        };
        assert_eq!(base_name.as_str(&parsed), service);
        let [parameter] = references.type_reference_handles(*arguments) else {
            panic!("expected one {service} argument");
        };
        let TypeReferenceNode::Named(name) = references.type_reference(*parameter) else {
            panic!("expected {argument}");
        };
        assert_eq!(name.as_str(&parsed), argument);
    }
    let reset = parsed.items.state_signature(*reset);
    assert!(!reset.service_reaches.start().is_valid());
    assert!(!reset.invokes.start().is_valid());
}

#[test]
fn effect_rows_preserve_static_service_arguments_in_reaches_and_invokes() {
    use syntax_trees::types::TypeReferenceNode;

    let source =
        "machine use_pair() reaches Sensor<17u64> + Sensor<29u64> invokes Sensor<17u64> {}";
    let parsed = crate::tests::parse_source(source);
    let machine = crate::tests::root_machine(&parsed, "applied service customer");
    let references = &parsed.type_references;
    let reaches = references.type_reference_handles(machine.service_reaches);
    let invokes = references.type_reference_handles(machine.invokes);
    assert_eq!(reaches.len(), 2);
    assert_eq!(invokes.len(), 1);
    for (effect, argument) in reaches
        .iter()
        .chain(invokes)
        .zip(["17u64", "29u64", "17u64"])
    {
        let TypeReferenceNode::Generic {
            base_name,
            arguments,
            ..
        } = references.type_reference(*effect)
        else {
            panic!("effect lost its static application");
        };
        assert_eq!(base_name.as_str(&parsed), "Sensor");
        let [value] = references.type_reference_handles(*arguments) else {
            panic!("expected a single static argument");
        };
        let TypeReferenceNode::ConstExpression(value) = references.type_reference(*value) else {
            panic!("expected a const service argument");
        };
        let span = parsed.expressions.source_span(*value).span;
        assert_eq!(&source[span.start..span.end], argument);
    }
}

#[test]
fn whitespace_and_comments_keep_a_postfix_predicate_on_its_receiver() {
    use syntax_trees::item::ProofFact;

    for gap in [" ", "\n", "\r\n", " /* note */ ", " // note\n"] {
        let source = format!("machine check(a: i32, b: i32) requires a{gap}positive, b > 0 {{}}");
        let parsed = crate::tests::parse_source(&source);
        let machine = crate::tests::root_machine(&parsed, "machine check");
        let [contract] = parsed.items.capability_contracts(machine.contracts) else {
            panic!("expected one requires clause");
        };
        let [
            ProofFact::Expression(predicate),
            ProofFact::Expression(comparison),
        ] = parsed.items.proof_facts(contract.facts)
        else {
            panic!("expected a predicate call and a comparison");
        };
        let ExpressionNode::Call(call) = parsed.expressions.expression(*predicate) else {
            panic!("expected a call with a receiver");
        };
        assert_eq!(call.target.as_str(&parsed), "positive");
        let ExpressionNode::Name { members, .. } = parsed.expressions.expression(call.receiver)
        else {
            panic!("expected a named receiver");
        };
        let [receiver] = parsed.expressions.identifier_path_members(*members) else {
            panic!("expected one receiver name");
        };
        assert_eq!(receiver.as_str(&parsed), "a");
        assert!(
            matches!(parsed.expressions.expression(*comparison), ExpressionNode::Binary(binary) if binary.operator == syntax_trees::expression::BinaryOperator::Greater)
        );
    }
}

#[test]
fn whitespace_and_comments_cannot_separate_two_comparisons() {
    for gap in [" ", "\n", "\r\n", " /* note */ ", " // note\n"] {
        let source = format!("machine check(a: i32, b: i32) requires a > 0{gap}b > 0 {{}}");
        let error = crate::tests::parse_error(&source);
        assert_eq!(
            error.message.as_ref(),
            "expected `;`, `,`, or end of proof facts"
        );
        assert_eq!(error.source_span.span.start, source.rfind('>').unwrap());
    }
}
