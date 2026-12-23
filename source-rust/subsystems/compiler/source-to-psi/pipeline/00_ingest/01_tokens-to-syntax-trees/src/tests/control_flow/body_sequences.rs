// Tests machine body statement sequences, tail-expression completion edges, dispatch-arm block isolation, and nested machine boundaries.

use syntax_trees::item::Item;
use syntax_trees::statement::StatementNode;
use syntax_trees::statement::TransitionGuardNode;

#[test]
fn final_values_are_completion_edges_but_semicolon_expressions_are_not() {
    for body in [
        "callee()",
        "(callee())",
        "callee() + 1",
        "42 machine helper() {}",
    ] {
        let source = format!("machine run() -> u64 {{ {body} }}");
        let trees = crate::tests::parse_source(&source);
        let machine = crate::tests::root_machine(&trees, "machine");
        let state = crate::tests::entry_state(&trees, machine);
        let statements = trees.items.statements(state.statements);
        let StatementNode::Transition(completion_handle) =
            trees.statements.statement(statements[0])
        else {
            panic!("final value must carry its completion edge");
        };
        let completion = trees.statements.transition(*completion_handle);
        assert!(matches!(completion.guard, TransitionGuardNode::Always));
        assert!(!completion.continuation.is_valid());
        assert!(completion.ends_dispatch);
        assert!(matches!(
            trees.statements.transition_target(completion.target),
            syntax_trees::statement::TransitionTargetNode::Value(_)
        ));
    }
    let trees = crate::tests::parse_source("machine run() { callee(); 42; }");
    let machine = crate::tests::root_machine(&trees, "machine");
    let state = crate::tests::entry_state(&trees, machine);
    let statements = trees.items.statements(state.statements);
    assert!(matches!(
        trees.statements.statement(statements[0]),
        StatementNode::Call(_)
    ));
    assert!(matches!(
        trees.statements.statement(statements[1]),
        StatementNode::Expression(_)
    ));
}

#[test]
fn nested_block_statements_keep_their_tails_out_of_the_enclosing_body() {
    use syntax_trees::expression::ExpressionNode;
    let parsed = crate::tests::parse_source(
        "machine run() {
            before();
            let result: u64 = match flag {
                true -> {
                    first();
                    let value: u64 = match ready {
                        true -> { inner(); 1 },
                        _ -> { 2 }
                    };
                    last();
                    value
                },
                _ -> { fallback(); }
            };
            after();
        }",
    );
    let mut copied = syntax_trees::SyntaxTrees::new_with_generation(parsed.source_id, 90);
    copied.extend_from(&parsed);
    for trees in [&parsed, &copied] {
        let machine = crate::tests::root_machine(trees, "machine");
        let state = crate::tests::entry_state(trees, machine);
        let call_name = |handle| {
            let StatementNode::Call(call) = trees.statements.statement(handle) else {
                panic!("call statement")
            };
            trees.expressions.call(call.expression).target.as_str(trees)
        };
        let arm_block = |handle, index: usize| {
            let StatementNode::LocalData(local_handle) = trees.statements.statement(handle) else {
                panic!("local binding")
            };
            let local = trees.statements.local_data(*local_handle);
            let ExpressionNode::Match(dispatch) = trees.expressions.expression(local.initial_value)
            else {
                panic!("match initializer")
            };
            let value = trees.expressions.match_arms(dispatch.arms)[index].value;
            let ExpressionNode::Block(block) = trees.expressions.expression(value) else {
                panic!("block arm")
            };
            *block
        };
        let &[before, result, after] = trees.items.statements(state.statements) else {
            panic!("three machine statements")
        };
        assert_eq!((call_name(before), call_name(after)), ("before", "after"));
        let outer = arm_block(result, 0);
        let &[first, value, last] = trees.statements.block_statements(outer.statements) else {
            panic!("three outer statements")
        };
        assert_eq!((call_name(first), call_name(last)), ("first", "last"));
        assert!(matches!(
            trees.expressions.expression(outer.tail),
            ExpressionNode::Name { .. }
        ));
        let inner = arm_block(value, 0);
        let &[call] = trees.statements.block_statements(inner.statements) else {
            panic!("one inner statement")
        };
        assert_eq!(call_name(call), "inner");
        assert!(matches!(
            trees.expressions.expression(inner.tail),
            ExpressionNode::Integer(_)
        ));
        let tail_only = arm_block(value, 1);
        assert!(tail_only.statements.is_empty() && tail_only.tail.is_valid());
        let unit = arm_block(result, 1);
        let &[fallback] = trees.statements.block_statements(unit.statements) else {
            panic!("one fallback statement")
        };
        assert_eq!(call_name(fallback), "fallback");
        assert!(!unit.tail.is_valid());
    }
}

#[test]
fn copied_trait_defaults_keep_each_body_and_its_statement_order() {
    let parsed = crate::tests::parse_source(
        "trait Tasks {
            machine start() { prepare(); run(); finish(); }
            machine idle() {}
            machine stop() { close(); }
        }",
    );
    let mut copied = syntax_trees::SyntaxTrees::new_with_generation(parsed.source_id, 90);
    copied.extend_from(&parsed);
    let definition = crate::tests::root_trait(&copied, "copied trait");
    let signatures = copied.items.state_signatures(definition.machines);
    assert_eq!(signatures.len(), 3);
    for (&signature, expected) in
        signatures
            .iter()
            .zip([&["prepare", "run", "finish"][..], &[], &["close"]])
    {
        let body = copied
            .items
            .state_signature(signature)
            .default_body
            .expect("default body");
        let statements = copied.items.statements(body.statements);
        assert_eq!(statements.len(), expected.len());
        for (&handle, &name) in statements.iter().zip(expected) {
            let StatementNode::Call(call) = copied.statements.statement(handle) else {
                panic!("call in trait default")
            };
            assert_eq!(
                copied
                    .expressions
                    .call(call.expression)
                    .target
                    .as_str(&copied),
                name
            );
        }
    }
}

#[test]
fn nested_machine_declarations_and_copies_retain_direct_child_cohorts() {
    let source =
        "machine outer() -> u64 { 42 machine first() { machine inner() {} } machine second() {} }";
    let trees = crate::tests::parse_source(source);
    let outer = crate::tests::root_machine(&trees, "outer machine");
    assert_eq!(trees.root_items().count(), 1);
    assert_eq!(outer.nested_machines.len(), 2);
    let children = outer
        .nested_machines
        .handles()
        .map(|handle| {
            let Item::Machine(child) = trees.items.item(handle) else {
                panic!("machine child");
            };
            (child.name.as_str(&trees), child.nested_machines.len())
        })
        .collect::<Vec<_>>();
    assert_eq!(children, [("first", 1), ("second", 0)]);

    let mut copied = syntax_trees::SyntaxTrees::default();
    let Item::Machine(outer_copy) = copied.copy_item_from(&trees, &Item::Machine(outer.clone()))
    else {
        panic!("machine copy");
    };
    let children = outer_copy
        .nested_machines
        .handles()
        .map(|handle| {
            let Item::Machine(child) = copied.items.item(handle) else {
                panic!("copied machine child");
            };
            (child.name.as_str(&copied), child.nested_machines.len())
        })
        .collect::<Vec<_>>();
    assert_eq!(children, [("first", 1), ("second", 0)]);
}

#[test]
fn nested_machine_siblings_survive_a_later_child_with_its_own_children() {
    let source = "machine prepare() { machine begin() {} machine finish() { machine load() {} machine save() {} } } machine publish() { machine send() {} machine confirm() {} } machine leaf() { ready(); }";
    let trees = crate::tests::parse_source(source);
    let mut roots = trees.root_items().map(|item| {
        let Item::Machine(machine) = item else {
            panic!("expected a machine root");
        };
        machine
    });
    let children = |machine: &syntax_trees::item::Machine| {
        machine.nested_machines.handles().map(|handle| {
            let Item::Machine(child) = trees.items.item(handle) else {
                panic!("expected a nested machine");
            };
            child
        })
    };
    let mut siblings = children(roots.next().unwrap());
    assert_eq!(siblings.next().unwrap().name.as_str(&trees), "begin");
    let finish = siblings.next().unwrap();
    assert_eq!(finish.name.as_str(&trees), "finish");
    assert!(siblings.next().is_none());
    assert!(
        children(finish)
            .map(|child| child.name.as_str(&trees))
            .eq(["load", "save"])
    );
    assert!(
        children(roots.next().unwrap())
            .map(|child| child.name.as_str(&trees))
            .eq(["send", "confirm"])
    );
    let leaf = roots.next().unwrap();
    assert_eq!(leaf.name.as_str(&trees), "leaf");
    assert!(!leaf.bodyless && leaf.nested_machines.is_empty());
    assert!(!leaf.nested_machines.start().is_valid());
    assert!(roots.next().is_none());
}

#[test]
fn nested_machine_layout_rejects_resumed_statements_and_package_exports() {
    for (source, expected) in [
        (
            "machine outer() { machine helper() {} helper(); }",
            "executable statements cannot follow",
        ),
        (
            "machine outer() { public machine helper() {} }",
            "cannot be package-exported",
        ),
    ] {
        for declaration in [source.to_owned(), format!("trait Parent {{ {source} }}")] {
            let error = crate::tests::parse_error(&declaration);
            assert!(error.message.contains(expected), "{}", error.message);
        }
    }
}

#[test]
fn entry_and_nested_bodies_preserve_expanded_statement_order_and_boundaries() {
    let body = "let first: u64 = 1; fence(); transition { _ -> done() } asm machine fence() { lfence; sfence; ret; }";
    for source in [
        format!("machine process() {{ {body} machine done() {{}} }}"),
        format!("machine process() {{ machine begin() {{ {body} }} machine done() {{}} }}"),
    ] {
        let trees = crate::tests::parse_source(&source);
        let Item::Machine(machine) = trees.root_items().next().unwrap() else {
            panic!("machine root")
        };
        let machine = if trees
            .items
            .state(trees.items.state_handles(machine.states)[0])
            .statements
            .is_empty()
        {
            machine
                .nested_machines
                .handles()
                .find_map(|handle| match trees.items.item(handle) {
                    Item::Machine(child) if child.name.as_str(&trees) == "begin" => Some(child),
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
                .expect("nested begin")
        } else {
            machine
        };
        let states = trees.items.state_handles(machine.states);
        assert_eq!(states.len(), 1);
        let statements = trees
            .items
            .statements(trees.items.state(states[0]).statements);
        let [local, assembly, dispatch] = statements else {
            panic!("local, assembly, dispatch");
        };
        assert!(matches!(
            trees.statements.statement(*local),
            StatementNode::LocalData(_)
        ));
        assert!(matches!(
            trees.statements.statement(*assembly),
            StatementNode::Call(_)
        ));
        let helper = machine
            .nested_machines
            .handles()
            .find_map(|handle| match trees.items.item(handle) {
                Item::Machine(helper) if helper.name.as_str(&trees) == "fence" => Some(helper),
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
            .expect("nested fence");
        let entry = trees
            .items
            .state(trees.items.state_handles(helper.states)[0]);
        let [statement] = trees.items.statements(entry.statements) else {
            panic!("assembly body")
        };
        let StatementNode::AuthoredAssembly(assembly) = trees.statements.statement(*statement)
        else {
            panic!("authored assembly");
        };
        let assembly = trees.statements.authored_assembly(*assembly);
        let [block] = assembly.blocks.as_ref() else {
            panic!("one implicit block");
        };
        let names: Vec<_> = block
            .instructions
            .iter()
            .map(|op| op.mnemonic.as_str(&trees))
            .collect();
        assert_eq!(names, ["lfence", "sfence", "ret"]);
        assert!(matches!(
            trees.statements.statement(*dispatch),
            StatementNode::Dispatch(_)
        ));
    }
}

#[test]
fn every_machine_body_rejects_bare_arrows() {
    for (source, expected) in [
        ("machine process() { -> done() }", "machine entry bodies"),
        (
            "machine process() { machine begin() { -> done() } }",
            "machine entry bodies",
        ),
    ] {
        let error = crate::tests::parse_error(source);
        assert!(error.message.starts_with(expected), "{}", error.message);
        assert_eq!(error.source_span.span.start, source.find("->").unwrap());
    }
}
