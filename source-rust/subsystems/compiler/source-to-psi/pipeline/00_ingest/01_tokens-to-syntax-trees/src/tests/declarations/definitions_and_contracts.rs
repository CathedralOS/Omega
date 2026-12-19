// Tests domain declarations and access policies, callable type aliases, static parameters, quotient types, local/record/proof-output bindings, and operational modality contracts.

use crate::frontend_fixture::Lexer;
use crate::parse_syntax_trees;
use language_core::DomainPredicatePresence;
use language_core::ReferenceAccess;
use std::sync::Arc;
use syntax_trees::expression::ExpressionNode;
use syntax_trees::item::Item;
use syntax_trees::item::ProofFact;
use syntax_trees::statement::StatementNode;
use syntax_trees::types::TypeReferenceNode;

fn machine_first_call_argument(
    parsed: &syntax_trees::SyntaxTrees,
    machine_name: &str,
) -> syntax_trees::expression::ExpressionHandle {
    let machine = parsed
        .root_items()
        .filter_map(|item| match item {
            Item::Machine(machine) => Some(machine),
            Item::Capability(_)
            | Item::Conformance(_)
            | Item::Const(_)
            | Item::Data(_)
            | Item::Domain(_)
            | Item::Measure(_)
            | Item::Package(_)
            | Item::Proposition(_)
            | Item::Use(_)
            | Item::Trait(_)
            | Item::TypeAlias(_) => None,
        })
        .find(|machine| machine.name.as_str(parsed) == machine_name)
        .expect("caller machine");
    let state = parsed.items.state(
        *parsed
            .items
            .state_handles(machine.states)
            .first()
            .expect("caller entry state"),
    );
    let StatementNode::Call(call) = parsed
        .statements
        .statement(parsed.items.statements(state.statements)[0])
    else {
        panic!("caller statement should be a call");
    };
    let call = call.call(parsed);
    parsed.expressions.expression_handles(call.arguments)[0]
}

#[test]
fn parses_domain_definition_surface() {
    let source = r#"
        domain Player::Alive
        requires
            self in Player::Valid;
            self.health > 0
        "#;

    let parsed = crate::tests::parse_source(source);
    let domains = crate::tests::root_domains(&parsed);

    assert_eq!(domains.len(), 1);
    assert_eq!(domains[0].name.as_str(&parsed), "Player::Alive");
    assert!(domains[0].target_type.is_valid());
    assert_eq!(
        domains[0].predicate_presence,
        DomainPredicatePresence::Present
    );
    assert_eq!(parsed.items.proof_facts(domains[0].facts).len(), 2);

    let facts = parsed.items.proof_facts(domains[0].facts);
    assert!(matches!(facts[0], ProofFact::Membership(_)));
    assert!(matches!(facts[1], ProofFact::Expression(_)));
    let source_slices = domains[0]
        .facts
        .handles()
        .map(|handle| {
            let span = parsed
                .items
                .proof_fact_source_span(handle)
                .expect("authored proof fact source span");
            &source[span.span.start..span.span.end]
        })
        .collect::<Vec<_>>();
    assert_eq!(source_slices, ["self in Player::Valid", "self.health > 0"]);
}

#[test]
fn fixed_domain_carriers_keep_their_names_when_the_family_binds_indices() {
    let source = "domain<P, T> Tag::Occupied<P, T>;
                  domain<T, P> T::Selected<P>;
                  domain<const Tag: u64> Tag::Number<Tag>;";
    let parsed = crate::tests::parse_source(source);
    let domains = crate::tests::root_domains(&parsed);
    assert_eq!(domains[0].name.as_str(&parsed), "Tag::Occupied");
    assert_eq!(domains[1].name.as_str(&parsed), "Selected");
    assert_eq!(domains[2].name.as_str(&parsed), "Tag::Number");
    assert_eq!(domains[0].index_arguments.count(), 2);
    assert_eq!(domains[1].index_arguments.count(), 1);
}

#[test]
fn parses_domain_on_applied_carrier_without_mixing_domain_arguments() {
    let source = "domain<T, const N: u64> Buffer<Pair<T, u32>, N>::Live<T>;";
    let parsed = crate::tests::parse_source(source);
    let domain = crate::tests::root_domain(&parsed, "domain");
    assert_eq!(domain.name.as_str(&parsed), "Buffer::Live");
    let TypeReferenceNode::Generic {
        base_name,
        arguments,
        ..
    } = parsed.type_references.type_reference(domain.target_type)
    else {
        panic!("domain carrier must retain its type application");
    };
    assert_eq!(base_name.as_str(&parsed), "Buffer");
    let carrier_arguments = parsed.type_references.type_reference_handles(*arguments);
    assert_eq!(carrier_arguments.len(), 2);
    let TypeReferenceNode::Generic {
        base_name,
        arguments,
        ..
    } = parsed.type_references.type_reference(carrier_arguments[0])
    else {
        panic!("nested carrier argument must retain its application");
    };
    assert_eq!(base_name.as_str(&parsed), "Pair");
    assert_eq!(
        parsed
            .type_references
            .type_reference_handles(*arguments)
            .len(),
        2
    );
    assert!(matches!(
        parsed.type_references.type_reference(carrier_arguments[1]),
        TypeReferenceNode::Named(name) if name.as_str(&parsed) == "N"
    ));
    let domain_arguments = parsed
        .type_references
        .type_reference_handles(domain.index_arguments);
    assert_eq!(domain_arguments.len(), 1);
    assert!(matches!(
        parsed.type_references.type_reference(domain_arguments[0]),
        TypeReferenceNode::Named(name) if name.as_str(&parsed) == "T"
    ));
}

#[test]
fn parses_domain_requires_and_access_policy_independently() {
    let source = r#"
        domain Reservation::Confirmed
        requires
            self.seats > 0
        access |layout|::IssuedByAny<
            2,
            [
                |reflect|::callable(Reservations::confirm),
                |reflect|::callable(Imported::Reservations::restore)
            ]
        >;
        "#;

    let parsed = crate::tests::parse_source(source);
    let domain = crate::tests::root_domain(&parsed, "domain");

    assert_eq!(domain.predicate_presence, DomainPredicatePresence::Present);
    assert_eq!(parsed.items.proof_facts(domain.facts).len(), 1);
    let policy = domain.access_policy.as_ref().expect("the access policy");
    let application = policy.application.as_ref().expect("static arguments");
    assert_eq!(application.arguments.len(), 2);
}

#[test]
fn rejects_retired_established_by_domain_clause() {
    for source in [
        "domain D::Issued established by M;",
        "domain u64::Issued established by issue, Factory::issue;",
        "domain u64::Issued requires self > 0 established by issue;",
        "domain u64::Issued access Issuers established by issue;",
        "domain u64::Issued established by issue access Issuers;",
    ] {
        let error = crate::tests::parse_error(source);
        crate::tests::expect_error(&error, "the `established by` domain clause is retired");
        assert!(
            error.message.contains("access |layout|::IssuedBy<"),
            "got: {}",
            error.message
        );
        assert!(
            error.message.contains("IssuedByAny<"),
            "got: {}",
            error.message
        );
    }
    let error = crate::tests::parse_error("domain u64::Issued access;");
    crate::tests::expect_error(&error, "identifier");
}

#[test]
fn parses_explicit_progress_profile_classification() {
    let source = r#"
        domain SchedulerHandle::WeakFair
        satisfies ProgressProfile
        access |layout|::IssuedBy<|reflect|::callable(SchedulerAdmission::grant_weak_fair)>;
        "#;

    let parsed = crate::tests::parse_source(source);
    let domain = crate::tests::root_domain(&parsed, "domain");

    assert_eq!(
        domain.classification,
        Some(language_core::DomainClassification::ProgressProfile)
    );
    assert!(domain.access_policy.is_some());
}

#[test]
fn rejects_unknown_or_duplicate_domain_classifications() {
    for (source, expected) in [
        (
            "domain Scheduler::Fair satisfies UserProfile;",
            "unknown compiler-owned domain classification `UserProfile`",
        ),
        (
            "domain Scheduler::Fair satisfies ProgressProfile satisfies ProgressProfile;",
            "at most one compiler-owned classification",
        ),
    ] {
        let error = crate::tests::parse_error(source);
        assert!(error.message.contains(expected), "got: {}", error.message);
    }
}

#[test]
fn rejects_domain_classification_after_requires() {
    let source = r#"
        domain Scheduler::Fair
        requires true
        satisfies ProgressProfile
        access |layout|::IssuedBy<|reflect|::callable(SchedulerAdmission::grant)>;
        "#;
    let error = crate::tests::parse_error(source);
    crate::tests::expect_error(
        &error,
        "classification must appear immediately after the domain head",
    );
}

fn access_policy_path(source: &str) -> Option<String> {
    let parsed = crate::tests::parse_source(source);
    let domain = crate::tests::root_domain(&parsed, "domain");
    domain.access_policy.as_ref().map(|policy| {
        policy
            .path
            .iter()
            .map(|member| member.as_str(&parsed))
            .collect::<Vec<_>>()
            .join("::")
    })
}

/// domains.md, "Domain-owned read and write authority": a domain states
/// its predicates and selects one named policy with `access`.
#[test]
fn parses_a_domain_access_policy_after_its_predicates() {
    assert_eq!(
        access_policy_path("domain Cell::Controlled access CellAccess;").as_deref(),
        Some("CellAccess")
    );
    assert_eq!(
        access_policy_path(
            "domain Controller::Controlled requires self.configuration <= 100 \
                 access policies::ControllerAccess;"
        )
        .as_deref(),
        Some("policies::ControllerAccess")
    );
    assert_eq!(access_policy_path("domain i32::Km;"), None);
}

/// access.md: `access IssuedBy<reflect::callable(choose_folder)>` applies
/// the policy at static arguments.
#[test]
fn parses_an_access_policy_applied_at_static_arguments() {
    let parsed = crate::tests::parse_source(
        "domain Folder::Writable access IssuedBy<|reflect|::callable(choose_folder)>; use {omega}/language/core/types/reflect.omg;",
    );
    let domain = crate::tests::root_domain(&parsed, "domain");
    let policy = domain.access_policy.as_ref().expect("the access policy");
    assert_eq!(policy.path.len(), 1);
    assert!(policy.application.is_some());
}

#[test]
fn parses_issued_by_any_access_policy_with_array_literal_argument() {
    for source in [
        "domain Handle::Open access |layout|::IssuedByAny<2, [|reflect|::callable(open_file), |reflect|::callable(open_dir)]>;",
        "domain Sealed::Closed access |layout|::IssuedByAny<0, []>;",
    ] {
        let parsed = crate::tests::parse_source(source);
        let domain = crate::tests::root_domain(&parsed, "domain");
        let policy = domain.access_policy.as_ref().expect("the access policy");
        let application = policy.application.as_ref().expect("static arguments");
        assert_eq!(application.arguments.len(), 2);
        assert!(application.arguments[1].type_reference.is_valid());
    }
}

#[test]
fn rejects_legacy_domain_route_bodies_with_migration_guidance() {
    let source = r#"
        domain Reservation::Issued {
            Reservations::issue;
        }
        "#;

    let error = crate::tests::parse_error(source);
    crate::tests::expect_error(&error, "domain route bodies are retired");
    assert!(error.message.contains("access |layout|::IssuedBy<"));
}

#[test]
fn rejects_legacy_domain_body_predicates_with_migration_guidance() {
    let source = r#"
        domain Player::Alive {
            self.health > 0;
        }
        "#;

    let error = crate::tests::parse_error(source);
    crate::tests::expect_error(&error, "write domain predicates in `requires`");
    assert!(error.message.contains("access |layout|::IssuedBy<"));
}

#[test]
fn rejects_empty_domain_bodies_with_migration_guidance() {
    for source in [
        "domain u64::Tagged {}",
        "domain u64::Positive requires self > 0 { }",
        "domain<T> T::Tagged {}",
    ] {
        let error = crate::tests::parse_error(source);
        crate::tests::expect_error(&error, "empty domain bodies are retired");
        assert!(error.message.contains("end the declaration with `;`"));
    }
}

#[test]
fn domain_semicolon_preserves_following_mathematical_declarations() {
    for following in [
        "let same(value: u64): bool = value == value;",
        "let identity(value: u64): u64 = value;",
    ] {
        let source = format!("domain u64::Positive requires self > 0;\n{following}");
        let parsed = crate::tests::parse_source(&source);
        let domain = parsed
            .root_items()
            .find_map(|item| match item {
                Item::Domain(domain) => Some(domain),
                Item::Capability(_)
                | Item::Conformance(_)
                | Item::Const(_)
                | Item::Data(_)
                | Item::Measure(_)
                | Item::Package(_)
                | Item::Proposition(_)
                | Item::Use(_)
                | Item::Machine(_)
                | Item::Trait(_)
                | Item::TypeAlias(_) => None,
            })
            .expect("domain declaration remains present");
        assert_eq!(parsed.items.proof_facts(domain.facts).len(), 1);
    }
}

#[test]
fn rejects_nested_domain_operators_with_top_level_home_guidance() {
    let source = r#"
        domain i32::Degrees {
            operator + add(left: i32, right: i32) -> i32;
        }
        "#;

    let error = crate::tests::parse_error(source);
    crate::tests::expect_error(&error, "domain operators must be top-level declarations");
    assert!(
        error
            .message
            .contains("`machine <token> Type::Domain::operation ...`")
    );
}

#[test]
fn parses_domain_predicate_absence_distinct_from_true_predicate() {
    let source = r#"
        domain Reservation::Issued;
        domain Reservation::Recorded;
        domain Reservation::Universal
        requires
            true;
        "#;

    let parsed = crate::tests::parse_source(source);
    let domains = crate::tests::root_domains(&parsed);

    assert_eq!(domains.len(), 3);
    for domain in &domains[..2] {
        assert_eq!(domain.predicate_presence, DomainPredicatePresence::Absent);
        assert!(domain.facts.is_empty());
    }
    assert_eq!(
        domains[2].predicate_presence,
        DomainPredicatePresence::Present
    );
    assert_eq!(parsed.items.proof_facts(domains[2].facts).len(), 1);
}

#[test]
fn parses_transparent_domain_alias_as_an_independent_record() {
    let source = r#"
        public domain Socket::Usable =
            Socket::Connected & Socket::Authenticated;
        "#;

    let parsed = crate::tests::parse_source(source);
    let domain = crate::tests::root_domain(&parsed, "alias domain");

    let alias = domain.alias.as_ref().expect("transparent alias record");
    assert!(domain.is_public);
    let paths = alias
        .constituents
        .iter()
        .map(|path| {
            parsed
                .items
                .identifier_path_members(*path)
                .iter()
                .map(|member| member.as_str(&parsed))
                .collect::<Vec<_>>()
                .join("::")
        })
        .collect::<Vec<_>>();
    assert_eq!(paths, ["Socket::Connected", "Socket::Authenticated"]);
    assert_eq!(domain.predicate_presence, DomainPredicatePresence::Absent);
    assert!(domain.facts.is_empty());
}

#[test]
fn parses_explicit_parameter_with_named_carrier_type() {
    let source = r#"
        data Main {
        }

        machine Main::main(main: @mutable Main) {}
        "#;

    let parsed = crate::tests::parse_source(source);
    let machine = crate::tests::root_machine(&parsed, "machine root item");
    let state = crate::tests::entry_state(&parsed, machine);
    let parameter = parsed.items.state_parameter(
        parsed
            .items
            .state_parameters(state.parameters)
            .first()
            .copied()
            .expect("explicit parameter"),
    );

    let TypeReferenceNode::Reference {
        referee, access, ..
    } = parsed
        .type_references
        .type_reference(parameter.type_reference)
    else {
        panic!("explicit mutable borrow should retain its reference ownership mode");
    };
    assert_eq!(*access, ReferenceAccess::Mutable);
    assert!(matches!(
        parsed.type_references.type_reference(*referee),
        TypeReferenceNode::Named(name) if name.as_str(&parsed) == "Main"
    ));
}

#[test]
fn parses_explicit_write_only_borrow_with_exact_access_mode() {
    let source = r#"
        machine fill(destination: @write bool, value: bool) {
            $destination = value;
        }

        machine caller(destination: @mutable bool) {
            fill(@write destination, true);
        }
    "#;

    let parsed = crate::tests::parse_source(source);
    let argument = machine_first_call_argument(&parsed, "caller");
    let ExpressionNode::Borrow(borrow) = parsed.expressions.expression(argument) else {
        panic!("argument should retain one closed borrow-expression node");
    };
    assert_eq!(borrow.access, ReferenceAccess::WriteOnly);
    assert_eq!(
        parsed.display_expression_name(argument),
        "@write destination"
    );
}

#[test]
fn parses_explicit_shared_borrow_with_exact_access_mode() {
    let source = r#"
        machine observe(value: @bool) {}

        machine caller(source: @bool) {
            observe(@source);
        }
    "#;

    let parsed = crate::tests::parse_source(source);
    let argument = machine_first_call_argument(&parsed, "caller");
    let ExpressionNode::Borrow(borrow) = parsed.expressions.expression(argument) else {
        panic!("argument should retain one closed shared-borrow expression node");
    };
    assert_eq!(borrow.access, ReferenceAccess::Shared);
    assert_eq!(parsed.display_expression_name(argument), "@source");
}

#[test]
fn uninvoked_declaration_paths_retain_both_static_telescopes_when_copied() {
    let source = r#"
        use {omega}/language/core/types/reflect.omg;
        machine inspect() {
            |reflect|::callable(Operations::<'scope, u32>::update::<'item, u64>);
            |reflect|::field(Buffer::<u32>::used);
        }
        "#;
    let parsed = crate::tests::parse_source(source);
    let mut copied = syntax_trees::SyntaxTrees::new(Default::default());
    let operands = parsed
        .expressions
        .iter_expressions()
        .filter_map(|(handle, node)| {
            let ExpressionNode::Name {
                members: _,
                application: path_application,
            } = node
            else {
                return None;
            };
            path_application.as_ref().map(|_| handle)
        })
        .collect::<Vec<_>>();
    assert_eq!(operands.len(), 2);
    for (operand, expected) in operands.into_iter().zip([
        "Operations::<'scope, u32>::update::<'item, u64>",
        "Buffer::<u32>::used",
    ]) {
        assert_eq!(parsed.display_expression_name(operand), expected);
        let copy = copied.copy_expression_from(&parsed, operand);
        assert_eq!(copied.display_expression_name(copy), expected);
        let ExpressionNode::Name {
            members: _,
            application: path_application,
        } = copied.expressions.expression(copy)
        else {
            panic!("a copied declaration remains a path, not an invocation")
        };
        let application = path_application.as_ref().expect("outer application");
        assert_eq!(application.arguments.len(), 1);
        let member = copied
            .expressions
            .static_member(application.member)
            .expect("selected member belongs to the destination table");
        if expected.starts_with("Operations") {
            assert_eq!(application.lifetime_arguments.len(), 1);
            let local = member.application.as_ref().expect("member application");
            assert_eq!(local.arguments.len(), 1);
            assert_eq!(local.lifetime_arguments.len(), 1);
        } else {
            assert!(application.lifetime_arguments.is_empty());
            assert!(member.application.is_none());
        }
    }
}

#[test]
fn parses_explicit_parameter_use_as_ordinary_name() {
    let source = r#"
        data Main {
        }

        machine Main::main(main: @mutable Main) {
            main;
        }
        "#;

    let parsed = crate::tests::parse_source(source);
    let machine = crate::tests::root_machine(&parsed, "machine root item");
    let state = crate::tests::entry_state(&parsed, machine);
    let statement = parsed.statements.statement(
        parsed
            .items
            .statements(state.statements)
            .first()
            .copied()
            .expect("expression statement"),
    );
    let StatementNode::Expression(expression) = statement else {
        panic!("expected expression statement");
    };

    let ExpressionNode::Name {
        members: path,
        application: None,
    } = parsed.expressions.expression(*expression)
    else {
        panic!("explicit parameter must remain an ordinary name");
    };
    assert_eq!(
        parsed.expressions.identifier_path_members(path.to_owned())[0].as_str(&parsed),
        "main"
    );
}

#[test]
fn parses_nested_call_arguments_as_contiguous_expression_spans() {
    let source = r#"
        data Player {
            xp: i32;
            level: i32;
        }

        data Main {
            xp_table: Player;
        }

        machine Main::main(main: @mutable Main, player: @mutable Player) {
            player.xp = max(0, player.xp - xp_required(player.level));

            machine xp_required(level: i32) -> i32 {
                10
            }
        }
        "#;

    let parsed = crate::tests::parse_source(source);
    let machine = crate::tests::root_machine(&parsed, "machine root item");
    let state = crate::tests::entry_state(&parsed, machine);
    let statement = parsed.statements.statement(
        parsed
            .items
            .statements(state.statements)
            .first()
            .copied()
            .expect("assignment statement"),
    );
    let StatementNode::Assignment(assignment) = statement else {
        panic!("expected assignment statement");
    };

    assert_eq!(
        parsed.display_expression_name(assignment.value),
        "max(0, player.xp - xp_required(player.level))"
    );
}

#[test]
fn parses_positional_erased_evidence_call_lane_after_semicolon() {
    let source = r#"
        machine Main::main(value: i32, first_proof: Evidence, second_proof: Evidence) {
            consume(value; first_proof, second_proof);
        }
    "#;
    let parsed = crate::tests::parse_source(source);
    let machine = crate::tests::root_machine(&parsed, "machine");
    let state = parsed
        .items
        .state(parsed.items.state_handles(machine.states)[0]);
    let statement = parsed
        .statements
        .statement(parsed.items.statements(state.statements)[0]);
    let StatementNode::Call(call) = statement else {
        panic!("expected call statement");
    };
    let call = call.call(&parsed);

    assert_eq!(
        parsed.expressions.expression_handles(call.arguments).len(),
        1
    );
    assert!(
        parsed
            .expressions
            .evidence_arguments(call.evidence_arguments)
            .iter()
            .map(|name| name.as_str(&parsed))
            .eq(["first_proof", "second_proof"])
    );
}

#[test]
fn parses_evidence_only_call_lane_with_leading_semicolon() {
    let source = r#"
        machine Main::main(proof: Evidence) {
            consume(; proof);
        }
    "#;
    let parsed = crate::tests::parse_source(source);
    let machine = crate::tests::root_machine(&parsed, "machine");
    let state = parsed
        .items
        .state(parsed.items.state_handles(machine.states)[0]);
    let StatementNode::Call(call) = parsed
        .statements
        .statement(parsed.items.statements(state.statements)[0])
    else {
        panic!("expected call statement");
    };
    let call = call.call(&parsed);
    assert!(
        parsed
            .expressions
            .expression_handles(call.arguments)
            .is_empty()
    );
    assert_eq!(
        parsed
            .expressions
            .evidence_arguments(call.evidence_arguments)[0]
            .as_str(&parsed),
        "proof"
    );
}

#[test]
fn parses_evidence_lane_on_named_transition_without_dropping_it() {
    let source = r#"
        machine Main::main(proof: Evidence) {
            transition { _ -> next(; proof) }
            machine next() {}
        }
    "#;
    let parsed = crate::tests::parse_source(source);
    let machine = crate::tests::root_machine(&parsed, "machine");
    let state = parsed
        .items
        .state(parsed.items.state_handles(machine.states)[0]);
    let transition =
        &crate::tests::dispatch(&parsed, parsed.items.statements(state.statements)[0]).arms[0];
    let syntax_trees::statement::TransitionTargetNode::Named(expression) =
        parsed.statements.transition_target(transition.target)
    else {
        panic!("expected named transition target");
    };
    let call = parsed.expressions.call(*expression);
    let [proof] = parsed
        .expressions
        .evidence_arguments(call.evidence_arguments)
    else {
        panic!("expected one evidence term");
    };
    assert_eq!(proof.as_str(&parsed), "proof");
}

#[test]
fn tail_self_call_retains_authored_call_until_resolution() {
    let source = r#"
        machine repeat(remaining: u64) -> u64
        terminates by remaining -> Nat::Descending
        {
            repeat(remaining - 1)
        }
    "#;
    let parsed = crate::tests::parse_source(source);
    let machine = crate::tests::root_machine(&parsed, "machine");
    let state = parsed
        .items
        .state(parsed.items.state_handles(machine.states)[0]);
    let StatementNode::Transition(transition) = parsed
        .statements
        .statement(parsed.items.statements(state.statements)[0])
    else {
        panic!("the final value completes the invocation");
    };
    assert!(transition.ends_dispatch);
    assert!(matches!(
        transition.guard,
        syntax_trees::statement::TransitionGuardNode::Always
    ));
    let syntax_trees::statement::TransitionTargetNode::Value(expression) =
        parsed.statements.transition_target(transition.target)
    else {
        panic!("parsing retains the authored value; resolution owns tail normalization");
    };
    let ExpressionNode::Call(call) = parsed.expressions.expression(*expression) else {
        panic!("the terminal expression retains its exact authored call");
    };
    let source_span = call.target.source_span();
    assert_eq!(
        &source[source_span.span.start..source_span.span.end],
        "repeat"
    );
    assert_eq!(source_span.span.start, source.rfind("repeat").unwrap());
}

#[test]
fn rejects_self_as_ordinary_declaration_name() {
    let source = r#"
        data self {}
        "#;

    crate::tests::parse_error(source);
}

#[test]
fn callable_alias_owns_its_complete_contract() {
    let source = r#"
        data Callback<T> = machine(value: T) -> u32 reaches none suspends blocks
            requires value > 0u32, value <= 100u32
            ensures result >= value;
        machine retain<const Transform: Callback<u32>>(value: u32) -> u32
            suspends blocks { suspends blocks Transform(value) }
    "#;
    let parsed = crate::tests::parse_source(source);
    let Some(Item::TypeAlias(alias)) = parsed.root_items().next() else {
        panic!("expected Callback alias");
    };
    let TypeReferenceNode::Callable { signature } =
        parsed.type_references.type_reference(alias.expansion)
    else {
        panic!("the alias defines a callable");
    };
    let contract = parsed.items.state_signature(*signature);
    assert_eq!(parsed.items.state_parameters(contract.parameters).len(), 1);
    assert!(contract.return_type.is_valid());
    assert!(
        contract.suspends
            && contract.blocks
            && contract.contract_axes == language_core::CallableContractAxes::CLOSED_NONE
    );
    assert_eq!(
        contract.suspend_modality,
        language_core::OperationalModality::Must
    );
    assert_eq!(
        contract.block_modality,
        language_core::OperationalModality::Must
    );
    assert_eq!(contract.service_reach_keyword_source_spans.len(), 1);
    assert_eq!(
        parsed.items.capability_contracts(contract.contracts).len(),
        2
    );
}

#[test]
fn structural_callable_signatures_only_parse_as_the_complete_alias_rhs() {
    for text in [
        "machine retain(callback: machine()) {}",
        "machine factory() -> machine() {}",
        "data Registry { callback: machine(); }",
        "machine run() { let callback: machine() = selected; }",
        "machine run<const Callback: machine()>() {}",
        "data Factory = machine() -> machine();",
        "data Factory = machine(inner: machine());",
        "data Callbacks = [machine()];",
        "data MaybeCallback = Maybe<machine()>;",
    ] {
        crate::tests::parse_error(text);
    }
    crate::tests::parse_source("data Callback = machine(); data Factory = machine() -> Callback; data Registry { callback: Callback; }
         machine retain(callback: Callback) -> Callback { callback }");
}

#[test]
fn parses_machine_parameter_with_mandatory_contract() {
    let source = r#"
        data Card {}
        data Deck {}
        data KeyFn = machine(value: @Card) -> u64
            reaches Console
            requires value in Card::Scorable;

        machine Deck::best<const Key: KeyFn>(deck: @Deck, card: @Card) -> u64
        {
            0
        }
        "#;

    let parsed = crate::tests::parse_source(source);
    let alias = parsed
        .root_items()
        .find_map(|item| match item {
            Item::TypeAlias(alias) if alias.name.as_str(&parsed) == "KeyFn" => Some(alias),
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
        .expect("KeyFn callable alias");
    let syntax_trees::types::TypeReferenceNode::Callable { signature } =
        parsed.type_references.type_reference(alias.expansion)
    else {
        panic!("KeyFn should be a callable type alias");
    };
    let contract = parsed.items.state_signature(*signature);
    assert_eq!(parsed.items.state_parameters(contract.parameters).len(), 1);
    assert!(contract.return_type.is_valid());
    assert_eq!(
        parsed
            .type_references
            .type_reference_handles(contract.service_reaches)
            .len(),
        1
    );
    assert_eq!(
        parsed.items.capability_contracts(contract.contracts).len(),
        1
    );
    let machine = crate::tests::root_machine(&parsed, "generic machine");
    let parameters = parsed.items.type_parameters(machine.type_parameters);
    assert_eq!(parameters.len(), 1);
    assert_eq!(parameters[0].name.as_str(&parsed), "Key");
    assert!(matches!(
        parameters[0].kind,
        syntax_trees::item::TypeParameterKind::Const { .. }
    ));
}

#[test]
fn trait_parents_survive_nested_lists_and_stack_reuse() {
    let syntax = crate::tests::parse_source(
        "trait Transport: Readable + Writable<Pair<Header, Payload>, Footer> + Flushable {} trait Reader: Readable<Packet> {}",
    );
    let references = &syntax.type_references;
    let mut items = syntax.root_items();
    let Some(Item::Trait(transport)) = items.next() else {
        panic!("expected Transport");
    };
    let Some(Item::Trait(reader)) = items.next() else {
        panic!("expected Reader");
    };
    let [readable, writable, flushable] = references.type_reference_handles(transport.parents)
    else {
        panic!("expected three transport parents");
    };
    let [single] = references.type_reference_handles(reader.parents) else {
        panic!("expected one reader parent");
    };
    let arguments = |handle, expected: &str| {
        let TypeReferenceNode::Generic {
            base_name,
            arguments,
            ..
        } = references.type_reference(handle)
        else {
            panic!("expected {expected} application");
        };
        assert_eq!(base_name.as_str(&syntax), expected);
        references.type_reference_handles(*arguments)
    };
    let [pair, footer] = arguments(*writable, "Writable") else {
        panic!("expected pair and footer");
    };
    let [header, payload] = arguments(*pair, "Pair") else {
        panic!("expected header and payload");
    };
    let [packet] = arguments(*single, "Readable") else {
        panic!("expected packet");
    };
    for (handle, expected) in [
        (readable, "Readable"),
        (flushable, "Flushable"),
        (header, "Header"),
        (payload, "Payload"),
        (footer, "Footer"),
        (packet, "Packet"),
    ] {
        let TypeReferenceNode::Named(name) = references.type_reference(*handle) else {
            panic!("expected {expected}");
        };
        assert_eq!(name.as_str(&syntax), expected);
    }
}

#[test]
fn parses_nested_callback_requirement_oracle_and_interleaved_clauses() {
    let source = r#"
        data BoundedStep = machine(input: u64) -> u64
            reaches none requires input <= 64 ensures result <= 64 && result >= input;
        boundary trait CallbackApply {
            machine apply<const Selected: BoundedStep>(value: u64) -> u64
                reaches none requires value <= 64 ensures result <= 64;
        }
        SharedApply satisfies CallbackApply {
            machine apply<const Action: BoundedStep>(value: u64) -> u64
                requires value <= 64
                ensures result <= 64
            { Action(value) }
        }
    "#;
    let parsed = crate::tests::parse_source(source);
    let requirement = parsed
        .root_items()
        .find_map(|item| match item {
            Item::Trait(definition) => Some(definition),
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
            | Item::TypeAlias(_) => None,
        })
        .expect("CallbackApply trait");
    let apply = parsed
        .items
        .state_signature(parsed.items.state_signatures(requirement.machines)[0]);
    let [selected] = parsed.items.type_parameters(apply.type_parameters) else {
        panic!("expected one Selected static parameter");
    };
    assert!(matches!(
        selected.kind,
        syntax_trees::item::TypeParameterKind::Const { .. }
    ));
    assert_eq!(parsed.items.capability_contracts(apply.contracts).len(), 2);

    // An extra same-level terminator before the body is refused under machine header delimiters.
    let extra_semicolon = r#"
        data BoundedStep = machine(input: u64) -> u64 reaches none requires input <= 64 ensures result <= 64;
        machine apply<const Action: BoundedStep>(value: u64) -> u64
            requires value <= 64;
        { Action(value) }
    "#;
    let error = crate::tests::parse_error(extra_semicolon);
    assert!(
        !error.message.is_empty(),
        "extra same-level terminator before body must be refused"
    );
}

#[test]
fn parses_nominal_callable_as_a_typed_static_parameter() {
    let source = r"boundary machine register<const Selected: |window|::WindowProcedure::call>(); use window.omg;";
    let parsed = crate::tests::parse_source(source);
    let machine = crate::tests::root_machine(&parsed, "generic machine");
    assert!(machine.bodyless);
    let [parameter] = parsed.items.type_parameters(machine.type_parameters) else {
        panic!("expected one static parameter");
    };
    let syntax_trees::item::TypeParameterKind::Const { type_reference } = parameter.kind else {
        panic!("Selected should retain its declared type");
    };
    let syntax_trees::types::TypeReferenceNode::Named(name) =
        parsed.type_references.type_reference(type_reference)
    else {
        panic!("qualified nominal requirement path");
    };
    assert_eq!(name.as_str(&parsed), "|window|::WindowProcedure::call");
}

#[test]
fn rejects_retired_target_prefixed_machine_declarations() {
    for source in [
        r#"
        linux_x86_64 machine helper() -> u64 { 1 }
        "#,
        r#"
        boundary trait ProcessExit { machine exit_process(code: i32) -> Never reaches ProcessExit; }
        linux_x86_64 boundary machine terminate_process(code: i32) -> Never
            satisfies ProcessExit::exit_process;
        "#,
    ] {
        let error = crate::tests::parse_error(source);
        assert_eq!(
            error.kind,
            diagnostics::ParseRefusalKind::RetiredSyntax,
            "expected RetiredSyntax for `{source}`, got {error:?}",
        );
        assert!(
            error
                .message
                .contains("target-prefixed machine declarations are retired"),
            "unexpected message: {}",
            error.message,
        );
    }
}

#[test]
fn parses_structural_and_nominal_machine_parameter_contracts_together() {
    let source = r#"
        data SchemaFn = machine(value: u64) -> u64;
        machine apply<const Schema: SchemaFn, const Selected: WindowProcedure::call>()
        {
        }
        "#;

    let parsed = crate::tests::parse_source(source);
    let machine = crate::tests::root_machine(&parsed, "generic machine");
    let parameters = parsed.items.type_parameters(machine.type_parameters);
    assert!(matches!(
        parameters[0].kind,
        syntax_trees::item::TypeParameterKind::Const { .. }
    ));
    assert!(matches!(
        parameters[1].kind,
        syntax_trees::item::TypeParameterKind::Const { .. }
    ));
}

#[test]
fn retains_nominal_machine_parameter_trait_application() {
    let source = r#"
        trait Visitor<Context> {
            machine visit(context: @mutable Context);
        }
        machine walk<Context, const Step: Visitor<Context>::visit>(context: @mutable Context)
        {
            Step(context);
        }
    "#;
    let parsed = crate::tests::parse_source(source);
    let machine = parsed
        .root_items()
        .find_map(|item| match item {
            Item::Machine(machine) if machine.name.as_str(&parsed) == "walk" => Some(machine),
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
        .expect("generic machine");
    let step = parsed
        .items
        .type_parameters(machine.type_parameters)
        .iter()
        .find(|parameter| parameter.name.as_str(&parsed) == "Step")
        .expect("machine parameter");
    let syntax_trees::item::TypeParameterKind::Const { type_reference } = step.kind else {
        panic!("Step should retain its declared type");
    };
    let syntax_trees::types::TypeReferenceNode::StaticSelection(owner) =
        parsed.type_references.type_reference(type_reference)
    else {
        panic!("applied nominal requirement");
    };
    let application = owner.application.as_ref().unwrap();
    assert_eq!(owner.path[0].as_str(&parsed), "Visitor");
    assert_eq!(application.arguments[0].path[0].as_str(&parsed), "Context");
    let member = parsed
        .expressions
        .static_member(application.member)
        .unwrap();
    assert_eq!(member.path[0].as_str(&parsed), "visit");
}

#[test]
fn rejects_detached_nominal_callable_contracts() {
    let source = "machine register<const Selected: machine>() requires machine Selected satisfies Hook::step; {}";
    let error = crate::tests::parse_error(source);
    crate::tests::expect_error(&error, "const Selected: Trait::requirement");
}

#[test]
fn machine_requirements_cannot_reclassify_type_parameters() {
    for (contract, expected) in [
        (
            "requires machine F(value: u32) -> u32;",
            "const F: Callback",
        ),
        (
            "requires machine F satisfies Visitor::visit;",
            "const F: Trait::requirement",
        ),
    ] {
        let source = format!("machine apply<F>(value: F) {contract} {{}}");
        let error = crate::tests::parse_error(&source);
        crate::tests::expect_error(&error, expected);
    }
}

#[test]
fn rejects_one_off_machine_member_requirements_instead_of_discarding_them() {
    let source = r#"
        data Device {}

        machine poll_once<T>(device: @mutable T)
        requires machine T::poll(value: @mutable T)
        {
        }
        "#;

    let error = crate::tests::parse_error(source);
    assert!(
        error
            .message
            .contains("one-off `requires machine T::member(...)` requirements are unsupported"),
        "unexpected diagnostic: {}",
        error.message
    );
}

#[test]
fn parses_higher_order_machine_parameter_contract() {
    let source = r#"
        data InnerFn = machine(value: u64) -> u64;
        data SchemaFn = machine<const Inner: InnerFn>(value: u64) -> u64;
        machine apply<const Schema: SchemaFn, const Sample: InnerFn>(value: u64) -> u64
        {
            Schema::<Sample>(value)
        }
        "#;

    let parsed = crate::tests::parse_source(source);
    let machine = crate::tests::root_machine(&parsed, "generic machine");
    let parameters = parsed.items.type_parameters(machine.type_parameters);
    assert_eq!(parameters.len(), 2);
    assert!(matches!(
        parameters[0].kind,
        syntax_trees::item::TypeParameterKind::Const { .. }
    ));
    assert!(matches!(
        parameters[1].kind,
        syntax_trees::item::TypeParameterKind::Const { .. }
    ));
}

#[test]
fn rejects_retired_machine_parameter_binder() {
    let source = r#"
        machine map<machine F>() -> u64 {
            0
        }
        "#;
    let error = crate::tests::parse_error(source);
    assert_eq!(error.kind, diagnostics::ParseRefusalKind::RetiredSyntax);
    crate::tests::expect_error(&error, "const F: Callback");
}

#[test]
fn parses_machine_parameter_on_proof_data_declaration() {
    let source = r#"
        data StreamStep = machine(index: u64) -> u64;
        data Stream<const S: StreamStep>
        {
            case More(tail: Stream<S>);
        }
    "#;
    let parsed = crate::tests::parse_source(source);
    let data = crate::tests::root_data(&parsed, "Stream declaration");
    let parameters = parsed.items.type_parameters(data.type_parameters);
    assert_eq!(parameters.len(), 1);
    assert!(matches!(
        parameters[0].kind,
        syntax_trees::item::TypeParameterKind::Const { .. }
    ));
}

#[test]
fn parses_proof_quotient_data_declaration() {
    let source = r#"
        data Carrier {
            case Value;
        }

        data Quotient = Carrier % Laws::equivalent;
    "#;
    let parsed = crate::tests::parse_source(source);
    let quotient = parsed
        .root_items()
        .find_map(|item| match item {
            Item::Data(data) if data.name.as_str(&parsed) == "Quotient" => data.quotient.as_ref(),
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
        .expect("Quotient metadata");
    assert!(matches!(
        parsed.type_references.type_reference(quotient.carrier),
        TypeReferenceNode::Named(name) if name.as_str(&parsed) == "Carrier"
    ));
    assert_eq!(
        parsed
            .items
            .identifier_path_members(quotient.relation)
            .iter()
            .map(|member| member.as_str(&parsed))
            .collect::<Vec<_>>(),
        vec!["Laws", "equivalent"]
    );
}

#[test]
fn parses_quotient_equivalence_selection_requirement() {
    let source = r#"
        data Carrier { case Value; }
        data Quotient = Carrier % same
        requires same satisfies Equivalence<Carrier, same> as Laws;
    "#;
    let parsed = crate::tests::parse_source(source);
    let selection = parsed
        .root_items()
        .find_map(|item| match item {
            Item::Data(data) if data.name.as_str(&parsed) == "Quotient" => {
                data.quotient.as_ref()?.equivalence.as_ref()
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
        .expect("quotient equivalence selection");
    assert_eq!(selection.trait_name.as_str(&parsed), "Equivalence");
    assert_eq!(selection.conformance_name.as_str(&parsed), "Laws");

    let retired = crate::tests::parse_error(
        "data Carrier { case Value; }\ndata Quotient = Carrier % same\nwhere same satisfies Equivalence<Carrier, same> as Laws;",
    );
    crate::tests::expect_error(&retired, "found identifier `where`");
}

#[test]
fn parses_generic_quotient_relation_and_conformance_arguments() {
    // OWNER_QUESTIONS.md, "Generic quotients name the applied relation and
    // its proof": the relation's arguments follow `%` and `requires`, the
    // conformance's follow `as`.
    let source = r#"
        data SequenceLength<T> = Seq<T> % same_length<T>
            requires same_length<T> satisfies MereEquivalence<Seq<T>, same_length<T>>
            as SameLength<T>;
    "#;
    let parsed = crate::tests::parse_source(source);
    let quotient = parsed
        .root_items()
        .find_map(|item| match item {
            Item::Data(data) => data.quotient.as_ref(),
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
        .expect("quotient metadata");
    let selection = quotient
        .equivalence
        .as_ref()
        .expect("equivalence selection");
    let named = |span| {
        parsed
            .type_references
            .type_reference_handles(span)
            .iter()
            .map(
                |&argument| match parsed.type_references.type_reference(argument) {
                    TypeReferenceNode::Named(name) => name.as_str(&parsed).to_owned(),
                    TypeReferenceNode::Reference { .. }
                    | TypeReferenceNode::Constrained { .. }
                    | TypeReferenceNode::FixedArray { .. }
                    | TypeReferenceNode::Slice { .. }
                    | TypeReferenceNode::Generic { .. }
                    | TypeReferenceNode::StaticSelection(_)
                    | TypeReferenceNode::ConstructorCarrier(_)
                    | TypeReferenceNode::Callable { .. }
                    | TypeReferenceNode::ConstExpression(_)
                    | TypeReferenceNode::SomeOpening(_)
                    | TypeReferenceNode::Unit => "?".to_owned(),
                },
            )
            .collect::<Vec<_>>()
    };
    assert_eq!(named(quotient.relation_arguments), ["T"]);
    assert_eq!(named(selection.relation_arguments), ["T"]);
    assert_eq!(named(selection.conformance_arguments), ["T"]);

    // Without them, each list is empty.
    let plain = crate::tests::parse_source(
        "data Carrier { case Value; }\ndata Quotient = Carrier % same\nrequires same satisfies Equivalence<Carrier, same> as Laws;",
    );
    let quotient = plain
        .root_items()
        .find_map(|item| match item {
            Item::Data(data) => data.quotient.as_ref(),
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
        .expect("quotient metadata");
    assert!(quotient.relation_arguments.is_empty());
    let selection = quotient
        .equivalence
        .as_ref()
        .expect("equivalence selection");
    assert!(selection.relation_arguments.is_empty() && selection.conformance_arguments.is_empty());
}

#[test]
fn parses_static_machine_symbol_call_argument() {
    let source = r#"
        data Card {}
        data Mapper<T> = machine(value: @T);

        machine map<T, const F: Mapper<T>>(value: @T)
        {
        }

        machine caller(card: @Card) {
            map::<Card::power>(card);
        }
    "#;
    let parsed = crate::tests::parse_source(source);
    let (_, call) = parsed
        .expressions
        .iter_expressions()
        .find_map(|(handle, expression)| match expression {
            ExpressionNode::Call(call) if !call.machine_arguments.is_empty() => {
                Some((handle, call))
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
            | ExpressionNode::Name { .. }
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => None,
        })
        .expect("generic call expression");
    assert_eq!(call.machine_arguments.len(), 1);
    assert_eq!(
        crate::tests::argument_path(&parsed, &call.machine_arguments[0].path),
        vec!["Card", "power"]
    );
}

#[test]
fn static_call_lookahead_keeps_delimiters_inside_argument_groups() {
    let parsed = crate::tests::parse_source(
        r#"machine caller() {
            select::<match value { 0 -> 1, _ -> 2 }>();
            select::<(Record { value: 3 }).value + 1>();
            select::<[u8; 3]>();
        }"#,
    );
    let calls = parsed
        .expressions
        .iter_expressions()
        .filter_map(|(_, expression)| match expression {
            ExpressionNode::Call(call) if call.target.as_str(&parsed) == "select" => Some(call),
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
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(calls.len(), 3);
    assert!(calls.iter().all(|call| call.machine_arguments.len() == 1));
}

#[test]
fn parses_nested_static_conformance_application() {
    let source = r#"
        trait Encodes<T> {}
        data Bytes {}
        data Message {}

        SequenceEncoding<Element, Output> satisfies Encodes<Output> {}

        machine send<T, const Encoding: Encodes<T>>() {}
        machine caller() {
            send::<Message, SequenceEncoding<'scope, Bytes, Message>>();
        }
    "#;
    let parsed = crate::tests::parse_source(source);
    let call = parsed
        .expressions
        .iter_expressions()
        .find_map(|(_, expression)| match expression {
            ExpressionNode::Call(call) if call.target.as_str(&parsed) == "send" => Some(call),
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
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => None,
        })
        .expect("generic call expression");
    let application = call.machine_arguments[1]
        .application
        .as_ref()
        .expect("nested conformance application");
    assert_eq!(
        call.machine_arguments[1].path[0].as_str(&parsed),
        "SequenceEncoding"
    );
    assert_eq!(application.lifetime_arguments[0].as_str(&parsed), "scope");
    assert_eq!(application.arguments.len(), 2);
    assert_eq!(application.arguments[0].path[0].as_str(&parsed), "Bytes");
    assert_eq!(application.arguments[1].path[0].as_str(&parsed), "Message");
    assert_eq!(
        call.display_name(&parsed),
        "send::<Message, SequenceEncoding<'scope, Bytes, Message>>()"
    );
}

#[test]
fn parses_evidence_term_member_as_a_distinct_proof_static_argument() {
    let source = r#"
        data WitnessFn = machine();
        machine consume<const Witness: WitnessFn>()
        {}

        machine caller() {
            consume::<proof.modulus>();
        }
    "#;
    let parsed = crate::tests::parse_source(source);
    let call = parsed
        .expressions
        .iter_expressions()
        .find_map(|(_, expression)| match expression {
            ExpressionNode::Call(call) if call.target.as_str(&parsed) == "consume" => Some(call),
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
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => None,
        })
        .expect("generic call expression");
    let [argument] = call.machine_arguments.as_ref() else {
        panic!("one proof-static argument")
    };
    assert!(argument.path.is_empty());
    assert!(argument.const_literal.is_none());
    let projection = argument
        .evidence_projection
        .as_ref()
        .expect("term.member projection");
    assert_eq!(projection.term.as_str(&parsed), "proof");
    assert_eq!(projection.member.as_str(&parsed), "modulus");
    assert_eq!(call.display_name(&parsed), "consume::<proof.modulus>()");
}

#[test]
fn named_locals_require_a_type_with_or_without_an_initializer() {
    let parsed = crate::tests::parse_source(
        "machine main() { let value: u64 = produce(); mutable flag: bool = true; let prepared: u64; } machine produce() -> u64 { 29u64 }",
    );
    let machine = crate::tests::root_machine(&parsed, "main is the first machine");
    let state = crate::tests::entry_state(&parsed, machine);
    let locals = parsed
        .items
        .statements(state.statements)
        .iter()
        .filter_map(|handle| match parsed.statements.statement(*handle) {
            StatementNode::LocalData(local) => Some(local),
            StatementNode::Assembly(_)
            | StatementNode::RootBinding(_)
            | StatementNode::AssemblyFact(_)
            | StatementNode::Assignment(_)
            | StatementNode::Call(_)
            | StatementNode::ProofOutputBindingStatement(_)
            | StatementNode::Expression(_)
            | StatementNode::Transition(_)
            | StatementNode::Dispatch(_)
            | StatementNode::AuthoredAssembly(_) => None,
        })
        .collect::<Vec<_>>();
    let [value, flag, prepared] = locals.as_slice() else {
        panic!("three local declarations")
    };
    assert!(value.type_reference.is_valid() && value.initial_value.is_valid());
    assert!(flag.type_reference.is_valid() && flag.initial_value.is_valid() && flag.is_mutable);
    assert!(prepared.type_reference.is_valid() && !prepared.initial_value.is_valid());

    for binding in [
        "let absent;",
        "let value = 1u32;",
        "mutable flag = 1u32;",
        "let value = produce();",
        "mutable flag = true;",
        "let y = x;",
        "mutable y = x;",
    ] {
        let source = format!("machine main(x: u32) {{ {binding} }}");
        let refusal = crate::tests::parse_error(&source);
        assert_eq!(
            refusal.kind,
            crate::ParseRefusalKind::MissingLocalTypeAnnotation,
            "{binding}: {refusal:?}"
        );
        assert!(
            refusal
                .message
                .contains("a named local must declare its type"),
            "{binding}: {refusal:?}"
        );
    }
}

#[test]
fn writable_binding_syntax_is_local_and_contextual() {
    crate::tests::parse_source(
        "machine f(mutable: u8, out: @mutable u8) { mutable updated: u8 = mutable; $out = updated; }
         machine g() { let mutable: u8 = 1; }
         machine mutable() {}
         machine call() { mutable(); }",
    );
    for source in [
        "machine f() { let mutable count: u8 = 0; }",
        "machine f(mutable count: u8) {}",
        "data Callback = machine(mutable count: u8) reaches none;",
    ] {
        assert!(
            crate::tests::parse_error(source)
                .message
                .contains("writable local")
        );
    }
}

#[test]
fn an_empty_record_pattern_keeps_its_consuming_marker() {
    let parsed = crate::tests::parse_source(
        "data Zero [linear] {} machine consume(value: Zero) { let {} = move value; }",
    );
    let machine = crate::tests::root_machine(&parsed, "machine root item");
    let state = crate::tests::entry_state(&parsed, machine);
    let locals = parsed
        .items
        .statements(state.statements)
        .iter()
        .filter_map(|handle| match parsed.statements.statement(*handle) {
            StatementNode::LocalData(local) => Some(local),
            StatementNode::Assembly(_)
            | StatementNode::RootBinding(_)
            | StatementNode::AssemblyFact(_)
            | StatementNode::Assignment(_)
            | StatementNode::Call(_)
            | StatementNode::ProofOutputBindingStatement(_)
            | StatementNode::Expression(_)
            | StatementNode::Transition(_)
            | StatementNode::Dispatch(_)
            | StatementNode::AuthoredAssembly(_) => None,
        })
        .collect::<Vec<_>>();
    let [marker] = locals.as_slice() else {
        panic!("one empty pattern marker")
    };
    assert_eq!(marker.role, language_core::LocalBindingRole::RecordPattern);
    assert!(
        parsed
            .expressions
            .match_fields(marker.pattern_fields)
            .is_empty()
    );
}

#[test]
fn record_pattern_marker_carries_its_field_roster() {
    let source = r#"
        data Pair { left__value: i32; right: i32; other: i32; }
        machine inspect(pair: Pair) {
            let { left__value, right as _, other as renamed } = pair;
        }
    "#;
    let parsed = crate::tests::parse_source(source);
    let machine = crate::tests::root_machine(&parsed, "machine root item");
    let state = crate::tests::entry_state(&parsed, machine);
    let locals = parsed
        .items
        .statements(state.statements)
        .iter()
        .filter_map(|handle| match parsed.statements.statement(*handle) {
            StatementNode::LocalData(local) => Some(local),
            StatementNode::Assembly(_)
            | StatementNode::RootBinding(_)
            | StatementNode::AssemblyFact(_)
            | StatementNode::Assignment(_)
            | StatementNode::Call(_)
            | StatementNode::ProofOutputBindingStatement(_)
            | StatementNode::Expression(_)
            | StatementNode::Transition(_)
            | StatementNode::Dispatch(_)
            | StatementNode::AuthoredAssembly(_) => None,
        })
        .collect::<Vec<_>>();
    let [marker, bound @ ..] = locals.as_slice() else {
        panic!("the pattern leaves a marker local");
    };

    assert_eq!(marker.role, language_core::LocalBindingRole::RecordPattern);
    assert_eq!(
        marker.name.as_str(&parsed),
        "__destructure",
        "the marker's name encodes nothing"
    );
    let roster = parsed
        .expressions
        .match_fields(marker.pattern_fields)
        .iter()
        .map(|field| {
            (
                field.member.as_str(&parsed),
                match &field.action {
                    syntax_trees::expression::MatchFieldAction::Bind(binding) => {
                        Some(binding.as_str(&parsed))
                    }
                    syntax_trees::expression::MatchFieldAction::Waive => None,
                    syntax_trees::expression::MatchFieldAction::Equal(_) => {
                        panic!("a let pattern compares nothing")
                    }
                },
            )
        })
        .collect::<Vec<_>>();
    assert_eq!(
        roster,
        [
            ("left__value", Some("left__value")),
            ("right", None),
            ("other", Some("renamed")),
        ],
        "every named field is kept in authored order, waived ones included"
    );
    assert_eq!(
        bound
            .iter()
            .map(|local| local.name.as_str(&parsed))
            .collect::<Vec<_>>(),
        ["left__value", "renamed"],
        "only bound fields become value locals"
    );
    assert!(
        bound.iter().all(|local| local.pattern_fields.is_empty()),
        "only the marker carries a roster"
    );
}

#[test]
fn record_pattern_head_accepts_a_file_qualified_nested_generic_type() {
    let source = r#"
        use env.omg;
        machine inspect(marker: |env|::Envelope<u32>::Marker) -> bool {
            let |env|::Envelope<u32>::Marker { flag } = marker;
            flag
        }
    "#;
    let parsed = crate::tests::parse_source(source);
    let machine = crate::tests::root_machine(&parsed, "machine root item");
    let state = crate::tests::entry_state(&parsed, machine);
    let locals = parsed
        .items
        .statements(state.statements)
        .iter()
        .filter_map(|handle| match parsed.statements.statement(*handle) {
            StatementNode::LocalData(local) => Some(local),
            StatementNode::Assembly(_)
            | StatementNode::RootBinding(_)
            | StatementNode::AssemblyFact(_)
            | StatementNode::Assignment(_)
            | StatementNode::Call(_)
            | StatementNode::ProofOutputBindingStatement(_)
            | StatementNode::Expression(_)
            | StatementNode::Transition(_)
            | StatementNode::Dispatch(_)
            | StatementNode::AuthoredAssembly(_) => None,
        })
        .collect::<Vec<_>>();
    let [marker, bound] = locals.as_slice() else {
        panic!("expected pattern marker and bound field local");
    };
    assert_eq!(marker.role, language_core::LocalBindingRole::RecordPattern);
    assert!(marker.type_reference.is_valid());
    assert_eq!(bound.name.as_str(&parsed), "flag");
}

#[test]
fn proof_output_binding_separates_type_and_prop_lanes() {
    let source = r#"
        machine produce() -> i32
        ensures proof: true
        { proof = true; 7 }

        machine consume() -> i32 {
            let (value; proof: local_proof) = produce();
            value
        }
    "#;
    let parsed = crate::tests::parse_source(source);
    let machine = parsed
        .root_items()
        .find_map(|item| match item {
            Item::Machine(machine) if machine.name.as_str(&parsed) == "consume" => Some(machine),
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
        .expect("consume machine");
    let state = crate::tests::entry_state(&parsed, machine);
    let package = parsed
        .items
        .statements(state.statements)
        .iter()
        .find_map(|handle| match parsed.statements.statement(*handle) {
            StatementNode::ProofOutputBindingStatement(package) => Some(package),
            StatementNode::Assembly(_)
            | StatementNode::RootBinding(_)
            | StatementNode::AssemblyFact(_)
            | StatementNode::Assignment(_)
            | StatementNode::Call(_)
            | StatementNode::Expression(_)
            | StatementNode::LocalData(_)
            | StatementNode::Transition(_)
            | StatementNode::Dispatch(_)
            | StatementNode::AuthoredAssembly(_) => None,
        })
        .expect("one internal proof-output binding carrier");
    let selectors = parsed.statements.proof_output_selectors(package.bindings);
    assert_eq!(selectors.len(), 2);
    assert_eq!(selectors[0].output_field.as_str(&parsed), "value");
    assert_eq!(selectors[0].binding.as_str(&parsed), "value");
    assert_eq!(selectors[1].output_field.as_str(&parsed), "proof");
    assert_eq!(selectors[1].binding.as_str(&parsed), "local_proof");

    let mut copied = syntax_trees::SyntaxTrees::new(Default::default());
    let statements = parsed.items.statements(state.statements);
    copied.copy_statements_from(&parsed, statements);
    let second = copied.copy_statements_from(&parsed, statements);
    let StatementNode::ProofOutputBindingStatement(output) = copied.statements.statement(second[0])
    else {
        panic!("expected a copied proof output binding");
    };
    assert_eq!(output.bindings.start().arena_index(), 3);
    let selectors = copied.statements.proof_output_selectors(output.bindings);
    assert_eq!(selectors[0].output_field.as_str(&copied), "value");
    assert_eq!(selectors[1].binding.as_str(&copied), "local_proof");
}

#[test]
fn retired_generated_proof_package_has_directed_migration() {
    let source = r#"
        machine produce() ensures proof: true { proof = true; }
        machine consume() { let { proof: local } = produce(); }
    "#;
    let error = crate::tests::parse_error(source);
    assert!(error.message.contains("proof-output packages were removed"));
    assert!(error.message.contains("let (value; out: local)"));
}

fn parse_domain_facts(source: &str) -> (syntax_trees::SyntaxTrees, Vec<ProofFact>) {
    let parsed = crate::tests::parse_source(source);
    let facts = parsed
        .root_items()
        .find_map(|item| match item {
            Item::Domain(domain) => Some(domain.facts),
            Item::Capability(_)
            | Item::Conformance(_)
            | Item::Const(_)
            | Item::Data(_)
            | Item::Measure(_)
            | Item::Package(_)
            | Item::Proposition(_)
            | Item::Use(_)
            | Item::Machine(_)
            | Item::Trait(_)
            | Item::TypeAlias(_) => None,
        })
        .expect("one domain");
    let facts = parsed.items.proof_facts(facts).to_vec();
    (parsed, facts)
}

#[test]
fn compound_proof_membership_keeps_ordinary_boolean_precedence() {
    use syntax_trees::expression::BinaryOperator;
    for (source, membership_on_left) in [
        (
            "domain Value::D requires false || self in Value::Case",
            false,
        ),
        (
            "domain Value::D requires self in Value::Case || false",
            true,
        ),
    ] {
        let (parsed, facts) = parse_domain_facts(source);
        let [ProofFact::Expression(root)] = facts.as_slice() else {
            panic!("compound fact must retain its Boolean operation: {facts:?}");
        };
        let ExpressionNode::Binary(binary) = parsed.expressions.expression(*root) else {
            panic!("expected Boolean operation");
        };
        assert_eq!(binary.operator, BinaryOperator::Or);
        let (membership, boolean) = if membership_on_left {
            (binary.left, binary.right)
        } else {
            (binary.right, binary.left)
        };
        assert!(matches!(
            parsed.expressions.expression(boolean),
            ExpressionNode::Boolean(false)
        ));
        let ExpressionNode::Membership(membership) = parsed.expressions.expression(membership)
        else {
            panic!("membership must apply to its operand, not the Boolean operation");
        };
        assert!(matches!(
            parsed.expressions.expression(membership.value),
            ExpressionNode::Name { .. }
        ));
        let path = parsed
            .expressions
            .identifier_path_members(membership.domain)
            .iter()
            .map(|part| part.as_str(&parsed))
            .collect::<Vec<_>>();
        assert_eq!(path, ["Value", "Case"]);
    }
}

#[test]
fn proof_fact_membership_carries_indexed_domain_application_by_argument() {
    let (parsed, facts) = parse_domain_facts(
        r#"
        domain Extent::Access
        requires
            self in Granted & Resident<SlotPlacement, Slot>
        "#,
    );
    let [
        ProofFact::Membership(granted),
        ProofFact::Membership(resident),
    ] = facts.as_slice()
    else {
        panic!("an `&` chain lowers to one membership fact per domain, got {facts:?}");
    };
    assert_eq!(
        parsed.items.identifier_path_members(granted.domain)[0].as_str(&parsed),
        "Granted"
    );
    assert!(granted.domain_arguments.is_empty());
    assert_eq!(
        parsed.items.identifier_path_members(resident.domain)[0].as_str(&parsed),
        "Resident"
    );
    let arguments = parsed
        .type_references
        .type_reference_handles(resident.domain_arguments)
        .iter()
        .map(
            |argument| match parsed.type_references.type_reference(*argument) {
                TypeReferenceNode::Named(name) => name.as_str(&parsed).to_owned(),
                other @ TypeReferenceNode::Reference { .. }
                | other @ TypeReferenceNode::Constrained { .. }
                | other @ TypeReferenceNode::FixedArray { .. }
                | other @ TypeReferenceNode::Slice { .. }
                | other @ TypeReferenceNode::Generic { .. }
                | other @ TypeReferenceNode::StaticSelection(_)
                | other @ TypeReferenceNode::ConstructorCarrier(_)
                | other @ TypeReferenceNode::Callable { .. }
                | other @ TypeReferenceNode::ConstExpression(_)
                | other @ TypeReferenceNode::SomeOpening(_)
                | other @ TypeReferenceNode::Unit => {
                    panic!("index argument should be a named leaf, got {other:?}")
                }
            },
        )
        .collect::<Vec<_>>();
    assert_eq!(arguments, ["SlotPlacement", "Slot"]);
}

#[test]
fn proof_fact_alternatives_keep_their_domain_indices() {
    let (parsed, facts) = parse_domain_facts(
        "domain Extent::Access requires self in Granted::<First> | Resident<Second, Third>",
    );
    let [ProofFact::Expression(expression)] = facts.as_slice() else {
        panic!("expected an alternative");
    };
    let ExpressionNode::Binary(alternatives) = parsed.expressions.expression(*expression) else {
        panic!("expected a disjunction");
    };
    for (operand, arity) in [(alternatives.left, 1), (alternatives.right, 2)] {
        let ExpressionNode::Membership(test) = parsed.expressions.expression(operand) else {
            panic!("expected a membership test");
        };
        assert_eq!(
            parsed
                .type_references
                .type_reference_handles(test.domain_arguments)
                .len(),
            arity
        );
    }
}

#[test]
fn file_qualified_names_can_start_domain_and_range_proof_facts() {
    let (parsed, facts) = parse_domain_facts(
        "use policy.omg; use limits.omg;
         domain Sample::Admitted requires
             self in |policy|::Sample::Ready,
             self.count in |limits|::minimum + 1 ..= 10,
             self.count in |limits|::minimum & 7 .. 8;",
    );
    let [
        ProofFact::Membership(membership),
        ProofFact::Expression(_),
        ProofFact::Expression(_),
    ] = facts.as_slice()
    else {
        panic!("expected domain membership followed by inclusive and exclusive ranges");
    };
    let path = parsed
        .items
        .identifier_path_members(membership.domain)
        .iter()
        .map(|member| member.as_str(&parsed))
        .collect::<Vec<_>>();
    assert_eq!(path, ["|policy|::Sample", "Ready"]);
}

#[test]
fn a_qualified_domain_in_a_proof_fact_keeps_its_index_argument() {
    for separator in ["", "::"] {
        let source = format!(
            "domain Extent::Access requires self in Carry::AnyCpu{separator}<SlotPlacement>"
        );
        let (parsed, facts) = parse_domain_facts(&source);
        let [ProofFact::Membership(membership)] = facts.as_slice() else {
            panic!("expected one domain membership, got {facts:?}");
        };
        let arguments = parsed
            .type_references
            .type_reference_handles(membership.domain_arguments);
        let [argument] = arguments else {
            panic!("expected one index argument, got {arguments:?}");
        };
        let TypeReferenceNode::Named(name) = parsed.type_references.type_reference(*argument)
        else {
            panic!("expected a named index argument");
        };
        assert_eq!(name.as_str(&parsed), "SlotPlacement");
    }
}

#[test]
fn declaration_lookahead_rewinds_private_rows_and_preserves_source_custody() {
    use crate::declarations::items::starts_following_item;
    use crate::token_input::cursor::Input;
    use syntax_trees::SyntaxTrees;

    for (source, expected) in [
        ("operator < limit;", false),
        ("domain[0] > 0;", false),
        ("operator + invoke::<Outer<Inner<i32>>>(limit) > 0;", false),
        ("operator + add(left: i32, right: i32) -> i32;", false),
        ("public domain [u8; (1 + 2)]::Bytes requires true;", true),
        ("operator + add(left: ) -> i32;", false),
        ("domain [u8; ]::Bytes;", false),
    ] {
        let tokens = Lexer::new(source).tokenize().expect("lookahead tokens");

        let source_id = source_text::SourceId::default();
        let mut trees = SyntaxTrees::new_with_generation(source_id, 7);
        let input = Input::new(source_id, &tokens, &mut trees);
        let established = trees.expressions.insert(ExpressionNode::Boolean(true));
        trees.roots.constant_extent_probes.push((established, true));
        let roots = trees.roots.clone();
        let retained_source = tokens.source_owner().unwrap();
        let source_owners = Arc::strong_count(retained_source);
        let mut untouched = trees.clone();
        let expected_next = untouched.expressions.insert(ExpressionNode::Boolean(false));
        drop(untouched);

        let outer = trees.append_checkpoint();
        for _ in 0..2 {
            assert_eq!(
                starts_following_item(&mut trees, input),
                expected,
                "{source}"
            );
            assert_eq!(trees.roots, roots);
            assert_eq!(trees.expressions.iter_expressions().count(), 1);
            assert!(matches!(
                trees.expressions.expression(established),
                ExpressionNode::Boolean(true)
            ));
            assert_eq!(Arc::strong_count(retained_source), source_owners);
        }
        let next = trees.expressions.insert(ExpressionNode::Boolean(false));
        assert_eq!(next, expected_next, "private probe handles must not escape");
        trees.rewind_appended(outer);
        assert_eq!(trees.roots, roots);
        assert_eq!(trees.expressions.iter_expressions().count(), 1);
    }
}

/// Under question-mark operational modality, omitting `crashes` / `crashes?`
/// uniformly promises no crash routes on boundary requirements and ordinary
/// declarations alike, while `crashes none` is retired.
#[test]
fn boundary_requirement_crash_routes_follow_question_mark_modality() {
    let parses = |source: &str| {
        let tokens = Lexer::new(source).tokenize().expect("valid tokens");
        parse_syntax_trees(&tokens)
    };
    for written in [
        "",
        "crashes? Trap",
        "crashes Trap",
        "crashes? Trap crashes Abort",
    ] {
        let source =
            format!("boundary trait Mark {{ machine read() -> u64 reaches none {written}; }}");
        assert!(parses(&source).is_ok(), "{written}");
    }
    let retired =
        parses("boundary trait Mark { machine read() -> u64 reaches none crashes none; }")
            .expect_err("`crashes none` is retired");
    assert_eq!(retired.kind, diagnostics::ParseRefusalKind::RetiredSyntax);
    crate::tests::expect_error(&retired, "`crashes none` is retired");

    // An ordinary trait's requirement keeps its omitted clause.
    assert!(parses("trait Plain { machine read() -> u64; }").is_ok());
}

#[test]
fn boundary_requirement_publishes_explicit_empty_reach_without_repeating_it_on_realizers() {
    let source = r#"
        public boundary trait Mark { machine read() -> u64 reaches none; }
        MarkerMark satisfies Mark { machine read() -> u64 { 7 } }
        machine main() { let value: u64 = Mark::read(); }
    "#;
    let parsed = crate::tests::parse_source(source);
    let requirement = parsed
        .root_items()
        .find_map(|item| match item {
            Item::Trait(definition) => Some(definition),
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
            | Item::TypeAlias(_) => None,
        })
        .expect("boundary trait");
    let signature = parsed.items.state_signatures(requirement.machines)[0];
    let signature = parsed.items.state_signature(signature);
    assert!(signature.service_reaches.is_empty());
    assert_eq!(signature.service_reach_keyword_source_spans.len(), 1);

    let missing = source.replace("read() -> u64 reaches none;", "read() -> u64;");
    let tokens = Lexer::new(&missing).tokenize().expect("valid tokens");
    let error =
        parse_syntax_trees(&tokens).expect_err("a boundary requirement cannot infer its ceiling");
    crate::tests::expect_error(
        &error,
        "Mark::read` must declare an explicit `reaches` clause",
    );

    let nested = r#"
        data StepFn = machine() -> u64 reaches Mark;
        boundary trait Mark {
            machine relay<const Step: StepFn>() -> u64
            ensures true;
        }
    "#;
    let error = crate::tests::parse_error(nested);
    crate::tests::expect_error(
        &error,
        "Mark::relay` must declare an explicit `reaches` clause",
    );
}

#[test]
fn explicit_empty_rows_spell_none() {
    // `reaches none` is the empty service row with its keyword span
    // retained; omitting `crashes` uniformly promises no crash routes.
    let source = r#"
            public boundary trait Mark { machine read() -> u64 reaches none; }
            public machine quiet() -> u64 reaches none { 7 }
        "#;
    let parsed = crate::tests::parse_source(source);
    let requirement = parsed
        .root_items()
        .find_map(|item| match item {
            Item::Trait(definition) => Some(definition),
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
            | Item::TypeAlias(_) => None,
        })
        .expect("boundary trait");
    let signature = parsed.items.state_signatures(requirement.machines)[0];
    let signature = parsed.items.state_signature(signature);
    assert!(signature.service_reaches.is_empty());
    assert_eq!(signature.service_reach_keyword_source_spans.len(), 1);
    let quiet = parsed
        .root_items()
        .find_map(|item| match item {
            Item::Machine(machine) if machine.name.as_str(&parsed) == "quiet" => Some(machine),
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
        .expect("quiet machine");
    assert!(
        parsed
            .type_references
            .type_reference_handles(quiet.service_reaches)
            .is_empty()
    );
    assert_eq!(quiet.service_reach_keyword_source_spans.len(), 1);
    assert!(
        parsed
            .items
            .capability_contracts(quiet.contracts)
            .is_empty()
    );

    for (rejected, message) in [
        (
            "reaches none Mark;",
            "`reaches none` admits no service members",
        ),
        ("reaches none crashes none;", "`crashes none` is retired"),
    ] {
        let source = format!("public boundary trait Mark {{ machine read() -> u64 {rejected} }}");
        let tokens = Lexer::new(&source).tokenize().expect("valid tokens");
        let error = parse_syntax_trees(&tokens).expect_err(rejected);
        crate::tests::expect_error(&error, message);
    }
}

#[test]
fn question_mark_modality_parses_terminates_opt_out_and_rejects_retired_forms() {
    let omitted = crate::tests::parse_source("machine finish() -> u64 { 1 }");
    assert!(crate::tests::root_machine_unwrap(&omitted).terminates_guarantee);

    let opted_out = crate::tests::parse_source("machine loop_forever() terminates? {}");
    assert!(!crate::tests::root_machine_unwrap(&opted_out).terminates_guarantee);

    let sig_parsed = crate::tests::parse_source(
        "data Total = machine() -> u64; data Partial = machine() -> u64 terminates?;",
    );
    let mut aliases = sig_parsed.root_items().filter_map(|item| match item {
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
    });
    let total_sig = match sig_parsed
        .type_references
        .type_reference(aliases.next().expect("Total").expansion)
    {
        TypeReferenceNode::Callable { signature } => sig_parsed.items.state_signature(*signature),
        TypeReferenceNode::Reference { .. }
        | TypeReferenceNode::Constrained { .. }
        | TypeReferenceNode::FixedArray { .. }
        | TypeReferenceNode::Slice { .. }
        | TypeReferenceNode::Generic { .. }
        | TypeReferenceNode::StaticSelection(_)
        | TypeReferenceNode::ConstructorCarrier(_)
        | TypeReferenceNode::ConstExpression(_)
        | TypeReferenceNode::Named(_)
        | TypeReferenceNode::SomeOpening(_)
        | TypeReferenceNode::Unit => panic!("callable alias"),
    };
    let partial_sig = match sig_parsed
        .type_references
        .type_reference(aliases.next().expect("Partial").expansion)
    {
        TypeReferenceNode::Callable { signature } => sig_parsed.items.state_signature(*signature),
        TypeReferenceNode::Reference { .. }
        | TypeReferenceNode::Constrained { .. }
        | TypeReferenceNode::FixedArray { .. }
        | TypeReferenceNode::Slice { .. }
        | TypeReferenceNode::Generic { .. }
        | TypeReferenceNode::StaticSelection(_)
        | TypeReferenceNode::ConstructorCarrier(_)
        | TypeReferenceNode::ConstExpression(_)
        | TypeReferenceNode::Named(_)
        | TypeReferenceNode::SomeOpening(_)
        | TypeReferenceNode::Unit => panic!("callable alias"),
    };
    assert!(total_sig.terminates_guarantee);
    assert!(!partial_sig.terminates_guarantee);

    for (rejected, expected_kind, expected_msg) in [
        (
            "machine bare() -> u64 terminates { 1 }",
            diagnostics::ParseRefusalKind::RetiredSyntax,
            "bare `terminates` is retired",
        ),
        (
            "trait T { machine bare() -> u64 terminates; }",
            diagnostics::ParseRefusalKind::RetiredSyntax,
            "bare `terminates` is retired",
        ),
        (
            "data Bare = machine() -> u64 terminates;",
            diagnostics::ParseRefusalKind::RetiredSyntax,
            "bare `terminates` is retired",
        ),
        (
            "machine conflict(n: u64) terminates? terminates by n {}",
            diagnostics::ParseRefusalKind::InvalidClause,
            "cannot be combined with `terminates?`",
        ),
        (
            "machine conflict(n: u64) terminates by n terminates? {}",
            diagnostics::ParseRefusalKind::InvalidClause,
            "cannot be combined with a `terminates by` ranking witness",
        ),
    ] {
        let error = crate::tests::parse_error(rejected);
        assert_eq!(error.kind, expected_kind, "{rejected}: {error:?}");
        crate::tests::expect_error(&error, expected_msg);
    }
}

#[test]
fn question_mark_modality_distinguishes_never_may_and_must_for_suspends_and_blocks() {
    use language_core::OperationalModality;

    for (clause, expected_suspend, expected_block) in [
        ("", OperationalModality::Never, OperationalModality::Never),
        (
            "suspends?",
            OperationalModality::May,
            OperationalModality::Never,
        ),
        (
            "suspends",
            OperationalModality::Must,
            OperationalModality::Never,
        ),
        (
            "blocks?",
            OperationalModality::Never,
            OperationalModality::May,
        ),
        (
            "blocks",
            OperationalModality::Never,
            OperationalModality::Must,
        ),
        (
            "suspends? blocks?",
            OperationalModality::May,
            OperationalModality::May,
        ),
        (
            "suspends blocks?",
            OperationalModality::Must,
            OperationalModality::May,
        ),
        (
            "suspends? blocks",
            OperationalModality::May,
            OperationalModality::Must,
        ),
        (
            "suspends blocks",
            OperationalModality::Must,
            OperationalModality::Must,
        ),
    ] {
        let machine_src = format!("machine run() {clause} {{}}");
        let parsed = crate::tests::parse_source(&machine_src);
        let machine = crate::tests::root_machine_unwrap(&parsed);
        assert_eq!(machine.suspend_modality, expected_suspend, "{machine_src}");
        assert_eq!(machine.block_modality, expected_block, "{machine_src}");
        assert_eq!(machine.suspends, expected_suspend.is_possible());
        assert_eq!(machine.blocks, expected_block.is_possible());

        let sig_src = format!("data Fn = machine() {clause};");
        let parsed = crate::tests::parse_source(&sig_src);
        let Some(Item::TypeAlias(alias)) = parsed.root_items().next() else {
            panic!("alias");
        };
        let TypeReferenceNode::Callable { signature } =
            parsed.type_references.type_reference(alias.expansion)
        else {
            panic!("callable");
        };
        let sig = parsed.items.state_signature(*signature);
        assert_eq!(sig.suspend_modality, expected_suspend, "{sig_src}");
        assert_eq!(sig.block_modality, expected_block, "{sig_src}");
        assert_eq!(sig.suspends, expected_suspend.is_possible());
        assert_eq!(sig.blocks, expected_block.is_possible());

        let trait_src = format!("trait T {{ machine run() {clause}; }}");
        let parsed = crate::tests::parse_source(&trait_src);
        let trait_def = crate::tests::root_trait(&parsed, "trait");
        let sig = parsed
            .items
            .state_signature(parsed.items.state_signatures(trait_def.machines)[0]);
        assert_eq!(sig.suspend_modality, expected_suspend, "{trait_src}");
        assert_eq!(sig.block_modality, expected_block, "{trait_src}");
    }
}

#[test]
fn question_mark_modality_parses_crashes_may_vs_must_and_rejects_crashes_none() {
    use language_core::OperationalModality;
    use syntax_trees::item::CapabilityContractKind;

    for (clause, expected_modality) in [
        ("crashes? Trap", OperationalModality::May),
        ("crashes Trap", OperationalModality::Must),
    ] {
        let machine_src = format!("machine run() {clause} {{}}");
        let parsed = crate::tests::parse_source(&machine_src);
        let machine = crate::tests::root_machine_unwrap(&parsed);
        let contracts = parsed.items.capability_contracts(machine.contracts);
        assert_eq!(contracts.len(), 1, "{machine_src}");
        assert_eq!(
            contracts[0].kind,
            CapabilityContractKind::Crashes {
                cause: syntax_trees::item::CrashCause::Trap,
                modality: expected_modality,
            },
            "{machine_src}",
        );

        let sig_src = format!("data Fn = machine() {clause};");
        let parsed = crate::tests::parse_source(&sig_src);
        let Some(Item::TypeAlias(alias)) = parsed.root_items().next() else {
            panic!("alias");
        };
        let TypeReferenceNode::Callable { signature } =
            parsed.type_references.type_reference(alias.expansion)
        else {
            panic!("callable");
        };
        let sig = parsed.items.state_signature(*signature);
        let contracts = parsed.items.capability_contracts(sig.contracts);
        assert_eq!(contracts.len(), 1, "{sig_src}");
        assert_eq!(
            contracts[0].kind,
            CapabilityContractKind::Crashes {
                cause: syntax_trees::item::CrashCause::Trap,
                modality: expected_modality,
            },
            "{sig_src}",
        );
    }

    for rejected in [
        "machine run() crashes none {}",
        "data Fn = machine() crashes none;",
        "boundary trait Mark { machine read() -> u64 reaches none crashes none; }",
    ] {
        let error = crate::tests::parse_error(rejected);
        assert_eq!(
            error.kind,
            diagnostics::ParseRefusalKind::RetiredSyntax,
            "{rejected}: {error:?}",
        );
        crate::tests::expect_error(&error, "`crashes none` is retired");
    }
}

#[test]
fn contextual_declaration_names_can_start_later_domain_facts() {
    for separator in [";", ","] {
        for predicate in ["operator < 2", "domain[0] > 0", "trait == 1", "const > 0"] {
            let source = format!(
                "domain i32::Ready requires self >= 0{separator} {predicate}; domain i32::Next requires true;"
            );
            let tree = crate::tests::parse_source(&source);
            let domains = crate::tests::root_domains(&tree);
            assert_eq!(domains.len(), 2);
            assert_eq!(tree.items.proof_facts(domains[0].facts).len(), 2);
            assert_eq!(tree.items.proof_facts(domains[1].facts).len(), 1);
        }
    }
}

#[test]
fn adjacent_domains_without_a_separator_keep_their_own_predicates() {
    let source = (0..12)
        .map(|n| format!("domain i32::Ready{n} requires true\n"))
        .collect::<String>();
    let tree = crate::tests::parse_source(&source);
    assert_eq!(crate::tests::root_domains(&tree).len(), 12);
}

#[test]
fn long_domain_conjunction_preserves_one_subject_and_the_authored_span() {
    let authored = "self in A & B & C & D & E & F::<T>";
    let source = format!("domain Value::Allowed requires {authored}, self.count in lo & 7 ..= hi");
    let parsed = crate::tests::parse_source(&source);
    let facts = crate::tests::root_domains(&parsed)[0].facts;
    let rows = parsed.items.proof_facts(facts);
    assert_eq!(rows.len(), 7);
    let mut subject = None;
    for ((handle, fact), name) in facts
        .handles()
        .zip(rows)
        .zip(["A", "B", "C", "D", "E", "F"])
    {
        let ProofFact::Membership(test) = fact else {
            panic!("expected a standalone membership for {name}");
        };
        assert_eq!(test.value, *subject.get_or_insert(test.value));
        assert_eq!(
            parsed.items.identifier_path_members(test.domain)[0].as_str(&parsed),
            name
        );
        assert_eq!(test.domain_arguments.is_empty(), name != "F");
        let span = parsed.items.proof_fact_source_span(handle).unwrap();
        assert_eq!(&source[span.span.start..span.span.end], authored);
    }
    assert!(matches!(rows[6], ProofFact::Expression(_)));
}

#[test]
fn late_domain_alternative_keeps_source_order_and_indices() {
    use syntax_trees::expression::BinaryOperator;
    let (parsed, facts) = parse_domain_facts(
        "domain Value::Allowed requires self in A & B & C & D & E<T> | F::<U> & G",
    );
    let [ProofFact::Expression(root)] = facts.as_slice() else {
        panic!("an alternative keeps the whole chain as a single fact");
    };
    let mut current = *root;
    let mut subject = None;
    for name in ["G", "F", "E", "D", "C", "B", "A"] {
        let operand = if name == "A" {
            current
        } else {
            let ExpressionNode::Binary(binary) = parsed.expressions.expression(current) else {
                panic!("expected a binary operation for {name}");
            };
            let operator = if name == "F" {
                BinaryOperator::Or
            } else {
                BinaryOperator::And
            };
            assert_eq!(binary.operator, operator);
            current = binary.left;
            binary.right
        };
        let ExpressionNode::Membership(test) = parsed.expressions.expression(operand) else {
            panic!("expected {name} membership");
        };
        assert_eq!(test.value, *subject.get_or_insert(test.value));
        assert_eq!(
            parsed.expressions.identifier_path_members(test.domain)[0].as_str(&parsed),
            name
        );
        assert_eq!(test.domain_arguments.is_empty(), !matches!(name, "E" | "F"));
    }
}
