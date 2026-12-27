//! Dispatch restrictions apply to every parsed machine, before type resolution.
use crate::tests::{parse_error, parse_source};
use syntax_trees::dispatch::Rule;

fn refuses(source: &str, rule: Rule, site: &str) {
    let error = parse_error(source);
    assert_eq!(error.kind, diagnostics::ParseRefusalKind::InvalidSyntax);
    assert_eq!(
        &*error.message,
        format!("[{}] {}", rule.code(), rule.message())
    );
    let span = error.source_span.span;
    assert_eq!(&source[span.start..span.end], site);
}

#[test]
fn checks_authored_operands_before_folding_or_choosing_a_successor() {
    for (dispatch, rule, site) in [
        ("(left(), right()) { _ -> 0 }", Rule::SubjectCall, "left()"),
        (
            "{ _ -> blocks pick().next(input; proof) }",
            Rule::ArgumentCall,
            "pick()",
        ),
        (
            "item { Packet { count } if false && check(count) -> count, _ -> 0 }",
            Rule::GuardCall,
            "check(count)",
        ),
        (
            "{ false && ready() -> 1, _ -> 0 }",
            Rule::GuardCall,
            "ready()",
        ),
        (
            "{ _ -> invoke (reader())(value) }",
            Rule::ArgumentCall,
            "reader()",
        ),
        (
            "{ _ -> store(items[index()]) }",
            Rule::ArgumentCall,
            "index()",
        ),
        (
            "{ _ -> Result { value: items[index()] } }",
            Rule::ResultCall,
            "index()",
        ),
        (
            "{ _ -> match x { _ -> 0 } }",
            Rule::NestedDispatch,
            "match x { _ -> 0 }",
        ),
    ] {
        refuses(
            &format!("machine choose() {{ transition {dispatch} }}"),
            rule,
            site,
        );
    }
}

#[test]
fn follows_domain_operands_and_static_arguments_before_const_evaluation() {
    for (dispatch, rule, site) in [
        (
            "x in Domain::<(f(x))> { _ -> 0 }",
            Rule::SubjectCall,
            "f(x)",
        ),
        (
            "{ x in Domain::<(f(x))> -> 1, _ -> 0 }",
            Rule::GuardCall,
            "f(x)",
        ),
        ("{ _ -> x as +Domain<(f(x))> }", Rule::ResultCall, "f(x)"),
        ("{ _ -> g::<(f(x))>(x) }", Rule::ArgumentCall, "f(x)"),
        (
            "{ _ -> g::<Nested<(f(x))>>(x) }",
            Rule::ArgumentCall,
            "f(x)",
        ),
        (
            "{ _ -> x in Domain::<(match x { _ -> x })> }",
            Rule::NestedDispatch,
            "match x { _ -> x }",
        ),
    ] {
        refuses(
            &format!("machine choose() {{ transition {dispatch} }}"),
            rule,
            site,
        );
    }
    parse_source(
        "machine choose() {
            let local: bool8 = x in Domain::<(f(x))>;
            transition { x in Domain::<(1 + 2)> -> g::<Nested<(1 + 2)>>(x), _ -> x }
        }",
    );
}

#[test]
fn nested_machines_and_trait_defaults_check_their_own_completion_positions() {
    for source in [
        "machine choose() { transition { _ -> child() } machine child() { match flag { _ -> 4 } } }",
        "trait Choice { machine choose() -> u32 { match flag { _ -> 4 } } }",
        "machine choose() { (match flag { _ -> 4 }) }",
    ] {
        let error = parse_error(source);
        assert!(error.message.starts_with("[terminal-match]"), "{error:?}");
    }
}

#[test]
fn local_matches_rejoin_and_terminal_calls_forward_their_result() {
    parse_source(
        "machine choose() {
        let value: u32 = match flag {
            true -> { work(); match inner { _ -> 3 } },
            _ -> { crash Trap; }
        };
        transition flag {
            true -> suspends? blocks? invoke readers[value](value),
            false -> { crash Abort; },
            _ -> {}
        }
        machine child() { transition flag { _ -> 4 } }
    }",
    );
}

#[test]
fn rejects_nonterminal_dispatch_and_transitions_inside_local_matches() {
    refuses(
        "machine choose() { transition { _ -> {} } work(); }",
        Rule::NonterminalTransition,
        "transition { _ -> {} }",
    );
    refuses(
        "machine choose() { match flag { _ -> { transition { _ -> {} } } }; }",
        Rule::TransitionInMatch,
        "transition { _ -> {} }",
    );
}

#[test]
fn only_a_standalone_crash_may_be_a_nonempty_transition_block() {
    for body in [
        "work(); crash Abort;",
        "crash Trap; work();",
        "42",
        "next()",
    ] {
        let source = format!("machine choose() {{ transition {{ _ -> {{ {body} }} }} }}");
        let error = parse_error(&source);
        assert!(
            error.message.starts_with("[transition-arm-block]"),
            "{error:?}"
        );
    }
}

#[test]
fn deeply_nested_expressions_keep_the_audit_off_the_machine_stack() {
    let source = format!(
        "machine choose() {{ transition {{ _ -> read() {} }} }}",
        "+ 1".repeat(20_000)
    );
    refuses(&source, Rule::ResultCall, "read()");
}
