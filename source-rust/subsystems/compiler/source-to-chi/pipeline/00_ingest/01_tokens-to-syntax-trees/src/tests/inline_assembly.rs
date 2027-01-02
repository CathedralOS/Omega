// Tests `asm machine` declarations, scoped assembly blocks, loop ranking witnesses, clobber rejections, and lexical helper isolation.

use crate::tests::{entry_state, parse_error, parse_source, root_machine_unwrap};
use syntax_trees::expression::ExpressionNode;
use syntax_trees::statement::{AssemblyOperands, StatementNode, TransitionTargetNode};

#[test]
fn rejected_assembly_bodies_leave_previous_operands_intact() {
    use crate::assembly::parse::parse_machine_body;
    use crate::frontend_fixture::Lexer;
    use crate::token_input::cursor::Input;
    use source_text::SourceId;
    use syntax_trees::SyntaxTrees;

    let source_id = SourceId(1);
    let mut trees = SyntaxTrees::new(source_id);
    let parse = |trees: &mut SyntaxTrees, source: &str| {
        let tokens = Lexer::new(source).tokenize().unwrap();
        let mut structure = tokens::TokenStructure::default();
        structure.index_lossless(&tokens);
        let input = Input::new(source_id, &tokens, &structure, trees);
        parse_machine_body(trees, input, false).is_ok()
    };
    let complete = "registers eax = count { mov eax, count; ret }";
    assert!(parse(&mut trees, complete));
    let expressions = trees.expressions.expression_count();
    assert!(expressions > 0);
    for rejected in [
        "registers eax = count, { ret }",
        "registers eax = count { mov eax, count ret }",
        "{ jmp next(count) ret }",
    ] {
        assert!(!parse(&mut trees, rejected));
        assert_eq!(trees.expressions.expression_count(), expressions);
        assert_eq!(trees.statements.statement_count(), 1);
        assert_eq!(trees.statements.transition_target_count(), 0);
    }
    assert!(parse(&mut trees, complete));
    assert_eq!(trees.expressions.expression_count(), 2 * expressions);
    assert_eq!(trees.statements.statement_count(), 2);
}

#[test]
fn preserves_authored_mnemonics_operands_and_facts() {
    let source = r#"
        data Main { port: u16; value: u8; ready: bool8; }
        asm machine Main::main(main: @mutable Main) registers eax = 1 requires main.ready ensures main.ready {
            transition -> first;
            asm machine first requires main.ready {
                vendor.op main.port, main.value;
                jmp done(main.port)
            }
        }
    "#;
    let tree = parse_source(source);
    assert_eq!(
        tree.statements.statement_count(),
        1,
        "one authored assembly statement"
    );
    let machine = root_machine_unwrap(&tree);
    let state = entry_state(&tree, machine);
    let statements = tree.items.statements(state.statements);
    let [statement] = statements else {
        panic!("one authored assembly scope");
    };
    let StatementNode::AuthoredAssembly(handle) = tree.statements.statement(*statement) else {
        panic!("authored assembly");
    };
    let authored = tree.statements.authored_assembly(*handle);
    let [_, block] = authored.blocks.as_ref() else {
        panic!("entry and one labeled block");
    };
    assert_eq!(block.label.as_ref().unwrap().as_str(&tree), "first");
    assert_eq!(block.requires.len(), 1);
    assert_eq!(authored.requires.len(), 1);
    assert_eq!(authored.ensures.len(), 1);
    for fact in block
        .requires
        .iter()
        .chain(authored.requires.iter())
        .chain(authored.ensures.iter())
    {
        assert!(matches!(
            tree.expressions.expression(*fact),
            ExpressionNode::Member(_)
        ));
    }
    let [op, jump] = block.instructions.as_ref() else {
        panic!("two authored instructions");
    };
    assert_eq!(op.mnemonic.as_str(&tree), "vendor.op");
    let span = op.mnemonic.source_span().span;
    assert_eq!(&source[span.start..span.end], "vendor.op");
    let AssemblyOperands::Expressions(args) = &op.operands else {
        panic!("ordinary operands");
    };
    assert_eq!(args.len(), 2);
    for argument in args.iter() {
        assert!(matches!(
            tree.expressions.expression(*argument),
            ExpressionNode::Member(_)
        ));
    }
    assert_eq!(jump.mnemonic.as_str(&tree), "jmp");
    let AssemblyOperands::Transition(target) = jump.operands else {
        panic!("jump target");
    };
    let TransitionTargetNode::Named(call) = tree.statements.transition_target(target) else {
        panic!("named successor");
    };
    let ExpressionNode::Call(call) = tree.expressions.expression(*call) else {
        panic!("successor call");
    };
    assert_eq!(call.arguments.len(), 1);
}

#[test]
fn assembly_statements_require_a_machine_declaration() {
    for statement in [
        "asm { nop }",
        "asm requires true ensures true { nop }",
        "asm clobbers none { nop }",
        "asm { entry: nop }",
    ] {
        let error = parse_error(&format!("machine f() {{ {statement} }}"));
        assert!(
            error.message.contains("Declare an `asm machine`"),
            "{error:?}"
        );
    }
}

#[test]
fn rejects_malformed_asm_syntax_at_the_parser_boundary() {
    for (block, expected) in [
        (
            "asm machine f() { out main.port, main.value hlt }",
            "multiple asm instructions must be separated by `;`",
        ),
        ("asm machine f() clobbers { hlt }", "clobbers are inferred"),
        (
            "asm machine f() clobbers none { hlt }",
            "clobbers are inferred",
        ),
        (
            "asm machine f() registers eax = 1 terminates by eax -> |nat|::Nat::Descending { hlt }",
            "put `terminates by` on the cyclic nested `asm machine` block",
        ),
        (
            "asm machine f() { jmp loop; asm machine loop terminates by eax -> Other::Nat::Descending { jmp loop; } }",
            "an assembly loop rank uses the view `|nat|::Nat::Descending`",
        ),
        (
            "asm machine f() { jmp loop; asm machine loop terminates by eax -> Nat::Ascending { jmp loop; } }",
            "an assembly loop rank uses the view `|nat|::Nat::Descending`",
        ),
        (
            "asm machine f() { jmp loop; asm machine loop terminates eax { jmp loop; } }",
            "ranks its loop with `terminates by <register>",
        ),
    ] {
        let error = parse_error(block);
        assert!(error.message.contains(expected), "{block}: {error:?}");
    }
}

#[test]
fn an_assembly_machine_declares_scoped_blocks_and_an_explicit_adjacent_edge() {
    let tree = parse_source(
        "asm machine answer() -> u32 { mov eax, 42; transition -> finish; asm machine finish requires eax == 42u32 { ret; } }",
    );
    let machine = root_machine_unwrap(&tree);
    let state = entry_state(&tree, machine);
    let [statement] = tree.items.statements(state.statements) else {
        panic!("one assembly body");
    };
    let StatementNode::AuthoredAssembly(body) = tree.statements.statement(*statement) else {
        panic!("assembly body");
    };
    let body = tree.statements.authored_assembly(*body);
    let [entry, finish] = &*body.blocks else {
        panic!("two local blocks");
    };
    assert!(entry.parent.is_none());
    assert_eq!(entry.adjacent.as_ref().unwrap().as_str(&tree), "finish");
    assert_eq!(finish.parent, Some(0));
    assert_eq!(finish.requires.len(), 1);
    assert_eq!(finish.instructions[0].mnemonic.as_str(&tree), "ret");
    assert!(machine.nested_machines.is_empty());
}

#[test]
fn a_nested_assembly_machine_ranks_its_loop_by_a_register() {
    let tree = parse_source(
        "asm machine countdown() -> u32 { mov eax, 2; jmp loop; asm machine loop requires eax > 0u32 terminates by eax -> |nat|::Nat::Descending { sub eax, 1; jnz loop; ret; } }",
    );
    let machine = root_machine_unwrap(&tree);
    let state = entry_state(&tree, machine);
    let [statement] = tree.items.statements(state.statements) else {
        panic!("one assembly body");
    };
    let StatementNode::AuthoredAssembly(body) = tree.statements.statement(*statement) else {
        panic!("assembly body");
    };
    let body = tree.statements.authored_assembly(*body);
    let [entry, looped] = &*body.blocks else {
        panic!("two local blocks");
    };
    assert!(entry.ranking.is_none());
    let rank = looped.ranking.expect("the loop block ranks itself");
    assert!(matches!(
        tree.expressions.expression(rank),
        ExpressionNode::Name { .. }
    ));
    assert_eq!(looped.requires.len(), 1);
}

#[test]
fn assembly_helpers_are_lexical_children_with_private_control_flow() {
    for source in [
        "machine outer() { fence(); asm machine fence() { lfence; ret; } machine sibling() {} }",
        "machine outer() -> u32 { 42 asm /* gap */ machine fence() { transition -> end; asm machine end { ret; } } machine sibling() {} }",
    ] {
        let tree = parse_source(source);
        let outer = root_machine_unwrap(&tree);
        assert_eq!(outer.nested_machines.len(), 2);
        let first = outer.nested_machines.handles().next().unwrap();
        let syntax_trees::item::Item::Machine(helper) = tree.items.item(first) else {
            panic!("expected assembly helper");
        };
        assert_eq!(helper.name.as_str(&tree), "fence");
        assert!(helper.nested_machines.is_empty());
        let [statement] = tree.items.statements(entry_state(&tree, helper).statements) else {
            panic!("one assembly graph");
        };
        let StatementNode::AuthoredAssembly(body) = tree.statements.statement(*statement) else {
            panic!("expected assembly");
        };
        assert!(!tree.statements.authored_assembly(*body).blocks.is_empty());
    }
    assert!(
        parse_error("machine outer() { public asm machine fence() { ret; } }")
            .message
            .contains("cannot be package-exported")
    );
}

#[test]
fn assembly_machine_can_implement_a_named_requirement() {
    let tree = parse_source("Barrier satisfies Ordering { asm machine fence() { lfence; ret; } }");
    let implementation = crate::tests::root_conformance(&tree, "named implementation");
    let [syntax_trees::item::ConformanceMember::Machine(member)] =
        tree.items.conformance_members(implementation.members)
    else {
        panic!("expected a single machine member");
    };
    assert_eq!(member.name.as_str(&tree), "fence");
    assert_eq!(entry_state(&tree, member).statements.len(), 1);
}

#[test]
fn rejects_clobber_lists_on_entries_and_continuations() {
    for source in [
        "asm machine f() clobbers none { ret; }",
        "asm machine f() registers eax = 0 clobbers rax { ret; }",
        "asm machine f() { transition -> end; asm machine end clobbers none { ret; } }",
    ] {
        let error = parse_error(source);
        assert!(error.message.contains("clobbers are inferred"), "{error:?}");
    }
}

#[test]
fn verbatim_clause_parses_on_asm_machines_in_any_clause_order_and_stays_contextual() {
    for source in [
        "asm machine f(value: u32) -> u32 verbatim registers eax = value { nop; add eax, 1; }",
        "asm machine f(value: u32) -> u32 registers eax = value verbatim { nop; add eax, 1; }",
        "asm machine f(value: u32) -> u32 requires value < 10 verbatim registers eax = value { nop; add eax, 1; }",
        "asm machine f(value: u32) -> u32 verbatim requires value < 10 { mov eax, value; }",
    ] {
        let tree = parse_source(source);
        let machine = root_machine_unwrap(&tree);
        assert!(machine.assembly_verbatim, "{source}");
        let state = entry_state(&tree, machine);
        assert!(state.assembly_verbatim, "{source}");
        let [statement] = tree.items.statements(state.statements) else {
            panic!("one assembly body");
        };
        let StatementNode::AuthoredAssembly(body) = tree.statements.statement(*statement) else {
            panic!("assembly body");
        };
        assert!(
            tree.statements.authored_assembly(*body).verbatim,
            "{source}"
        );
    }

    // `verbatim` remains a contextual clause word, not a reserved keyword.
    let ordinary =
        parse_source("machine keep(verbatim: u32) -> u32 requires verbatim > 0 { verbatim }");
    let machine = root_machine_unwrap(&ordinary);
    assert!(!machine.assembly_verbatim);
}

#[test]
fn rejects_invalid_and_duplicate_verbatim_clauses() {
    for (source, expected) in [
        (
            "machine f() verbatim { }",
            "`verbatim` is valid only on `asm machine` declarations",
        ),
        (
            "asm machine f() verbatim verbatim { nop; }",
            "duplicate `verbatim` assembly clause",
        ),
        (
            "asm machine f() verbatim registers eax = 0 verbatim { nop; }",
            "duplicate `verbatim` assembly clause",
        ),
        (
            "asm machine f() registers eax = 0 verbatim verbatim { nop; }",
            "duplicate `verbatim` assembly clause",
        ),
        (
            "asm machine f() { transition -> inner; asm machine inner verbatim { nop; } }",
            "`verbatim` is valid only on an independently entered `asm machine` declaration",
        ),
    ] {
        let error = parse_error(source);
        assert!(error.message.contains(expected), "{source}: {error:?}");
    }
}

#[test]
fn domain_declaration_does_not_consume_following_asm_machine_prefix() {
    use crate::Item;

    for (source, domain_first) in [
        (
            "domain u64::Small requires self < 10;\nasm machine nothing() verbatim { nop; }\n",
            true,
        ),
        (
            "asm machine nothing() verbatim { nop; }\ndomain u64::Small requires self < 10;\n",
            false,
        ),
        (
            "domain u64::Small requires self < 10;\npublic asm machine nothing() verbatim { nop; }\n",
            true,
        ),
    ] {
        let tree = parse_source(source);
        let items: Vec<_> = tree.root_items().collect();
        assert_eq!(items.len(), 2, "{source}");
        let (domain_item, machine_item) = if domain_first {
            (items[0], items[1])
        } else {
            (items[1], items[0])
        };
        let Item::Domain(domain) = domain_item else {
            panic!("expected domain item in {source}");
        };
        assert_eq!(domain.facts.count(), 1, "{source}");
        let Item::Machine(machine) = machine_item else {
            panic!("expected asm machine item in {source}");
        };
        assert!(machine.assembly_verbatim, "{source}");
        let state = entry_state(&tree, machine);
        assert!(state.assembly_verbatim, "{source}");
        let [statement] = tree.items.statements(state.statements) else {
            panic!("expected one assembly body in {source}");
        };
        let StatementNode::AuthoredAssembly(body) = tree.statements.statement(*statement) else {
            panic!("expected authored assembly body in {source}");
        };
        assert!(
            tree.statements.authored_assembly(*body).verbatim,
            "{source}"
        );
    }

    // Real domain continuation facts starting with `asm` still parse as facts.
    let continuation =
        parse_source("domain u64::Small requires self < 10; asm < 5;\nmachine keep() {}\n");
    let continuation_items: Vec<_> = continuation.root_items().collect();
    assert_eq!(continuation_items.len(), 2);
    let Item::Domain(domain) = continuation_items[0] else {
        panic!("expected domain item");
    };
    assert_eq!(domain.facts.count(), 2);
    assert!(matches!(continuation_items[1], Item::Machine(_)));

    // An ordinary machine following a domain still rejects `verbatim`.
    let error =
        parse_error("domain u64::Small requires self < 10;\nmachine nothing() verbatim { }\n");
    assert!(
        error
            .message
            .contains("`verbatim` is valid only on `asm machine` declarations"),
        "{error:?}"
    );
}
