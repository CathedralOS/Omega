use crate::declarations::assembly;
use crate::frontend_fixture::{Lexer, parse_syntax_trees};
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::ExpressionNode;
use syntax_trees::item::{Item, Machine};
use syntax_trees::statement::{AssemblyExit, StatementHandle, StatementNode};

fn prepare_source(source: &str) -> Result<SyntaxTrees, Vec<diagnostics::Diagnostic>> {
    let tokens = Lexer::new(source).tokenize().expect("lex assembly source");
    let mut syntax = parse_syntax_trees(&tokens).expect("parse authored assembly");
    assembly::prepare(&mut syntax)?;
    Ok(syntax)
}

fn root_machine(syntax: &SyntaxTrees) -> &Machine {
    syntax
        .root_items()
        .find_map(|item| match item {
            Item::Machine(machine) => Some(machine),
            _ => None,
        })
        .expect("machine root item")
}

fn instruction_statements(
    parsed: &syntax_trees::SyntaxTrees,
    statements: &[StatementHandle],
) -> Vec<StatementHandle> {
    let mut instructions = Vec::new();
    for handle in statements {
        match parsed.statements.statement(*handle) {
            StatementNode::Assembly(graph) => {
                let blocks = parsed
                    .statements
                    .assembly_blocks(parsed.statements.assembly(*graph).blocks);
                assert_eq!(blocks.len(), 1, "one implicit catalog block");
                assert!(blocks[0].requires.is_empty() && blocks[0].ensures.is_empty());
                instructions.extend_from_slice(
                    parsed
                        .statements
                        .assembly_instructions(blocks[0].instructions),
                );
            }
            _ => instructions.push(*handle),
        }
    }
    instructions
}

fn main_statements(parsed: &syntax_trees::SyntaxTrees) -> Vec<StatementHandle> {
    let machine = root_machine(parsed);
    let entry = parsed.items.state_handles(machine.states)[0];
    let statements = parsed
        .items
        .statements(parsed.items.state(entry).statements);
    instruction_statements(parsed, statements)
}

#[test]
fn prepares_x86_memory_fences_as_zero_operand_intrinsics() {
    let source = r#"
        data Main {}

        asm machine Main::main(main: @mutable Main) {
            lfence; sfence; mfence;
            ret;
        }
        "#;

    let parsed = prepare_source(source).expect("prepare assembly instructions");
    let statements = main_statements(&parsed);

    assert_eq!(statements.len(), 3);
    for (statement, target) in statements
        .iter()
        .zip(["asm#lfence", "asm#sfence", "asm#mfence"])
    {
        let StatementNode::Call(call) = parsed.statements.statement(*statement) else {
            panic!("fence should desugar to a call statement");
        };
        let call = call.call(&parsed);
        assert_eq!(call.target.as_str(&parsed), target);
        assert!(!call.receiver.is_valid());
        assert_eq!(call.arguments.count(), 0);
    }
}

#[test]
fn prepares_x86_interrupt_control_as_zero_operand_intrinsics() {
    let source = r#"
        data Main {}

        asm machine Main::main(main: @mutable Main) reaches MachineControl {
            cli; sti;
            ret;
        }
        "#;

    let parsed = prepare_source(source).expect("prepare assembly instructions");
    let statements = main_statements(&parsed);

    assert_eq!(statements.len(), 2);
    for (statement, target) in statements.iter().zip(["asm#cli", "asm#sti"]) {
        let StatementNode::Call(call) = parsed.statements.statement(*statement) else {
            panic!("interrupt control should desugar to a call statement");
        };
        let call = call.call(&parsed);
        assert_eq!(call.target.as_str(&parsed), target);
        assert!(!call.receiver.is_valid());
        assert_eq!(call.arguments.count(), 0);
    }
}

#[test]
fn prepares_x86_flags_as_explicit_value_operations() {
    let source = r#"
        data Main { saved: u64; }

        asm machine Main::main(main: @mutable Main) reaches MachineControl {
            pushfq main.saved;
            popfq main.saved;
            ret;
        }
        "#;

    let parsed = prepare_source(source).expect("prepare assembly instructions");
    let statements = main_statements(&parsed);
    assert_eq!(statements.len(), 2);

    let StatementNode::Assignment(snapshot) = parsed.statements.statement(statements[0]) else {
        panic!("pushfq should desugar to a destination assignment");
    };
    let ExpressionNode::Call(call) = parsed.expressions.expression(snapshot.value) else {
        panic!("pushfq assignment should contain the snapshot intrinsic");
    };
    assert_eq!(call.target.as_str(&parsed), "asm#pushfq");
    assert_eq!(call.arguments.count(), 0);

    let StatementNode::Call(restore) = parsed.statements.statement(statements[1]) else {
        panic!("popfq should desugar to a call statement");
    };
    let restore = restore.call(&parsed);
    assert_eq!(restore.target.as_str(&parsed), "asm#popfq");
    assert_eq!(restore.arguments.count(), 1);
}

#[test]
fn prepares_x86_msr_as_structured_value_operations() {
    let source = r#"
        data Main { value: u64; }

        asm machine Main::main(main: @mutable Main) reaches MachineControl {
            rdmsr main.value, 3221225600;
            wrmsr 3221225600, main.value;
            ret;
        }
        "#;

    let parsed = prepare_source(source).expect("prepare assembly instructions");
    let statements = main_statements(&parsed);
    assert_eq!(statements.len(), 2);

    let StatementNode::Assignment(read) = parsed.statements.statement(statements[0]) else {
        panic!("rdmsr should desugar to a destination assignment");
    };
    let ExpressionNode::Call(read_call) = parsed.expressions.expression(read.value) else {
        panic!("rdmsr assignment should contain the read intrinsic");
    };
    assert_eq!(read_call.target.as_str(&parsed), "asm#rdmsr");
    assert_eq!(read_call.arguments.count(), 1);

    let StatementNode::Call(write) = parsed.statements.statement(statements[1]) else {
        panic!("wrmsr should desugar to a call statement");
    };
    let write = write.call(&parsed);
    assert_eq!(write.target.as_str(&parsed), "asm#wrmsr");
    assert_eq!(write.arguments.count(), 2);
}

#[test]
fn prepares_x86_control_registers_as_structured_value_operations() {
    let source = r#"
        data Main { value: u64; }

        asm machine Main::main(main: @mutable Main) reaches MachineControl {
            read_cr0 main.value;
            write_cr0 main.value;
            read_cr2 main.value;
            read_cr3 main.value;
            write_cr3 main.value;
            read_cr4 main.value;
            write_cr4 main.value;
            ret;
        }
        "#;

    let parsed = prepare_source(source).expect("prepare assembly instructions");
    let statements = main_statements(&parsed);
    assert_eq!(statements.len(), 7);

    for (statement_index, target) in [
        (0, "asm#read_cr0"),
        (2, "asm#read_cr2"),
        (3, "asm#read_cr3"),
        (5, "asm#read_cr4"),
    ] {
        let StatementNode::Assignment(read) =
            parsed.statements.statement(statements[statement_index])
        else {
            panic!("control-register read should desugar to assignment");
        };
        let ExpressionNode::Call(call) = parsed.expressions.expression(read.value) else {
            panic!("control-register assignment should contain read intrinsic");
        };
        assert_eq!(call.target.as_str(&parsed), target);
        assert_eq!(call.arguments.count(), 0);
    }

    for (statement_index, target) in [
        (1, "asm#write_cr0"),
        (4, "asm#write_cr3"),
        (6, "asm#write_cr4"),
    ] {
        let StatementNode::Call(write) = parsed.statements.statement(statements[statement_index])
        else {
            panic!("control-register write should desugar to call");
        };
        let write = write.call(&parsed);
        assert_eq!(write.target.as_str(&parsed), target);
        assert_eq!(write.arguments.count(), 1);
    }
}

#[test]
fn prepares_multi_instruction_asm_in_nested_machines_and_trait_defaults() {
    let parsed = prepare_source(
        r#"
        trait Idle<Processor> {
            machine idle(value: @mutable Processor) {
                pause();
                asm machine pause() { hlt; hlt; ret; }
            }
        }
        machine main() {
            next();
            asm machine next() { hlt; hlt; ret; }
        }
    "#,
    )
    .expect("prepare assembly instructions");
    let default_body = parsed
        .root_items()
        .find_map(|item| match item {
            Item::Trait(definition) => {
                let signature = parsed.items.state_signatures(definition.machines)[0];
                parsed.items.state_signature(signature).default_body
            }
            _ => None,
        })
        .expect("default body");
    for children in [
        default_body.nested_machines,
        root_machine(&parsed).nested_machines,
    ] {
        let child = children.handles().next().expect("nested declaration");
        let Item::Machine(child) = parsed.items.item(child) else {
            panic!("nested machine")
        };
        let state = parsed.items.state_handles(child.states)[0];
        let statements = parsed
            .items
            .statements(parsed.items.state(state).statements);
        assert_eq!(instruction_statements(&parsed, statements).len(), 2);
    }
}

#[test]
fn rejects_asm_availability_and_unmodeled_operation_classes() {
    use diagnostics::{RefusalKind, ResolutionRefusalKind};

    for (instruction, expected_span) in [
        ("eret", "eret"),
        ("lidt main.value", "lidt"),
        ("retf", "retf"),
        ("ldrb x0, main.value", "ldrb"),
        ("ldur x0, main.value", "ldur"),
    ] {
        let source = format!(
            r#"
            data Main {{ value: i32; }}
            asm machine Main::main(main: @mutable Main) {{ {instruction}; ret; }}
            "#
        );
        let errors = prepare_source(&source).expect_err("asm instruction should reject");
        let diagnostic = errors
            .iter()
            .find(|error| {
                error.refusal_kind
                    == Some(RefusalKind::Resolution(
                        ResolutionRefusalKind::UnsupportedAssemblyInstruction,
                    ))
            })
            .unwrap_or_else(|| {
                panic!(
                    "expected UnsupportedAssemblyInstruction for `{instruction}`, got `{errors:?}`"
                )
            });
        let span = diagnostic.source_span.expect("instruction span").span;
        assert!(
            source[span.start..span.end].starts_with(expected_span),
            "expected span starting with `{expected_span}` for `{instruction}`, got `{}`",
            &source[span.start..span.end]
        );
    }
}

#[test]
fn a_machine_transition_requires_its_named_block_to_be_adjacent() {
    use diagnostics::{RefusalKind, ResolutionRefusalKind};

    let source = "asm machine answer() -> u32 {
        mov eax, 42; transition -> finish;
        asm machine between { transition -> finish; }
        asm machine finish { ret; }
    }";
    let errors = prepare_source(source).unwrap_err();
    let diagnostic = errors
        .iter()
        .find(|error| {
            error.refusal_kind
                == Some(RefusalKind::Resolution(
                    ResolutionRefusalKind::InvalidAssemblyControlFlow,
                ))
        })
        .unwrap_or_else(|| panic!("expected InvalidAssemblyControlFlow, got `{errors:?}`"));
    let span = diagnostic.source_span.expect("target block span").span;
    assert_eq!(&source[span.start..span.end], "finish");
}

#[test]
fn register_addition_and_subtraction_retain_modular_arithmetic() {
    use numerics::arithmetic::ArithmeticDomain;
    use syntax_trees::expression::BinaryOperator;
    let prepared =
        prepare_source("asm machine answer() { mov eax, 0; sub eax, 1; add eax, 1; ret; }")
            .expect("prepare arithmetic instructions");
    let arithmetic: Vec<_> = prepared
        .expressions
        .iter_expressions()
        .filter_map(|(_, node)| {
            let ExpressionNode::Binary(binary) = node else {
                return None;
            };
            (binary.policy == ArithmeticDomain::Wrapping).then_some(binary.operator)
        })
        .collect();
    assert_eq!(arithmetic, [BinaryOperator::Subtract, BinaryOperator::Add]);
}

#[test]
fn prepares_register_move_as_an_ordinary_checked_assignment() {
    let source = r#"
        data Main {
            value: i32;
            buffer: [u64; 4];
        }

        asm machine Main::main(main: @mutable Main, scratch: @write u64) {
            mov main.value, 3;
            movq $scratch, main.buffer[1];
            ret;
        }
        "#;

    let parsed = prepare_source(source).expect("prepare assembly instructions");
    let statements = main_statements(&parsed);

    assert_eq!(statements.len(), 2, " two desugared moves");
    let StatementNode::Assignment(first) = parsed.statements.statement(statements[0]) else {
        panic!("mov should desugar to an assignment");
    };
    assert!(matches!(
        parsed.expressions.expression(first.value),
        ExpressionNode::Integer(_)
    ));
    let StatementNode::Assignment(second) = parsed.statements.statement(statements[1]) else {
        panic!("movq should desugar to an assignment");
    };
    assert!(matches!(
        parsed.expressions.expression(second.value),
        ExpressionNode::Indexed(_)
    ));
}

#[test]
fn each_assembly_owns_its_register_bindings_and_preserves_adjacent_locals() {
    let tree = prepare_source(
        r#"
        machine main() {
            mutable eax: u32 = 0;
            first();
            second();
            eax = 3;
            asm machine first() { mov eax, 1; ret; }
            asm machine second() { mov eax, 2; ret; }
        }
    "#,
    )
    .expect("prepare both register scopes");
    let outer = main_statements(&tree);
    let [local, _, _, assignment] = outer.as_slice() else {
        panic!("calls between local and assignment")
    };
    let StatementNode::LocalData(local) = tree.statements.statement(*local) else {
        panic!("outer local")
    };
    assert_eq!(local.name.as_str(&tree), "eax");
    let assignment_target = |handle| {
        let StatementNode::Assignment(assignment) = tree.statements.statement(handle) else {
            panic!("assignment")
        };
        let ExpressionNode::Name { members, .. } = tree.expressions.expression(assignment.target)
        else {
            panic!("name")
        };
        tree.expressions.identifier_path_members(*members)[0].as_str(&tree)
    };
    assert_eq!(assignment_target(*assignment), "eax");
    let mut registers = Vec::new();
    for child in root_machine(&tree).nested_machines.handles() {
        let Item::Machine(machine) = tree.items.item(child) else {
            panic!("machine")
        };
        let state = tree.items.state_handles(machine.states)[0];
        let body = instruction_statements(
            &tree,
            tree.items.statements(tree.items.state(state).statements),
        );
        let [register, write] = body.as_slice() else {
            panic!("register and write")
        };
        let StatementNode::LocalData(register) = tree.statements.statement(*register) else {
            panic!("register")
        };
        let name = register.name.as_str(&tree);
        assert_ne!(name, "eax");
        assert_eq!(name, assignment_target(*write));
        registers.push(name);
    }
    assert_eq!(registers.len(), 2);
    assert_ne!(registers[0], registers[1]);
}

#[test]
fn prepares_memory_transfers_as_place_assignments() {
    let source = r#"
        data Main {
            value: u64;
            buffer: [u64; 4];
        }

        asm machine Main::main(main: @mutable Main) {
            str main.value, main.buffer[0];
            ldr main.value, main.buffer[0];
            ret;
        }
        "#;

    let parsed = prepare_source(source).expect("prepare assembly instructions");
    let statements = main_statements(&parsed);

    let entry = parsed.items.state_handles(root_machine(&parsed).states)[0];
    assert_eq!(
        parsed.items.state(entry).assembly_target_requirement,
        language_core::inline_assembly::AsmTargetApplicability::Aarch64
    );

    assert_eq!(statements.len(), 2, "two desugared transfers");
    let StatementNode::Assignment(store) = parsed.statements.statement(statements[0]) else {
        panic!("str should desugar to an assignment");
    };
    assert!(matches!(
        parsed.expressions.expression(store.target),
        ExpressionNode::Indexed(_)
    ));
    let StatementNode::Assignment(load) = parsed.statements.statement(statements[1]) else {
        panic!("ldr should desugar to an assignment");
    };
    assert!(matches!(
        parsed.expressions.expression(load.value),
        ExpressionNode::Indexed(_)
    ));

    for (instruction, mnemonic) in [
        ("ldr main.value, [main.buffer]", "ldr"),
        ("str [main.buffer], main.value", "str"),
    ] {
        let source = format!(
            r#"
            data Main {{ value: u64; buffer: [u64; 4]; }}
            asm machine Main::main(main: @mutable Main) {{ {instruction}; ret; }}
            "#
        );
        let errors = prepare_source(&source)
            .expect_err("a bracketed transfer operand keeps the bracket refusal");
        let diagnostic = errors
            .iter()
            .find(|error| {
                error.refusal_kind
                    == Some(diagnostics::RefusalKind::Resolution(
                        diagnostics::ResolutionRefusalKind::UnsupportedAssemblyAddressing,
                    ))
            })
            .unwrap_or_else(|| {
                panic!(
                    "expected UnsupportedAssemblyAddressing for `{instruction}`, got `{errors:?}`"
                )
            });
        let span = diagnostic.source_span.expect("instruction span").span;
        assert!(
            source[span.start..span.end].starts_with(mnemonic),
            "expected span starting with `{mnemonic}`, got `{}`",
            &source[span.start..span.end]
        );
    }
}

#[test]
fn rejects_bracketed_memory_operands_on_register_moves() {
    for (instruction, mnemonic) in [
        ("mov main.value, [main.other]", "mov"),
        ("mov [main.value], main.other", "mov"),
        ("movq main.value, [main.buffer]", "movq"),
    ] {
        let source = format!(
            r#"
            data Main {{ value: i32; other: i32; buffer: [u64; 4]; }}
            asm machine Main::main(main: @mutable Main) {{ {instruction}; ret; }}
            "#
        );
        let errors = prepare_source(&source).expect_err("bracketed operand should reject");
        let diagnostic = errors
            .iter()
            .find(|error| {
                error.refusal_kind
                    == Some(diagnostics::RefusalKind::Resolution(
                        diagnostics::ResolutionRefusalKind::UnsupportedAssemblyAddressing,
                    ))
            })
            .unwrap_or_else(|| {
                panic!(
                    "expected UnsupportedAssemblyAddressing for `{instruction}`, got `{errors:?}`"
                )
            });
        let span = diagnostic.source_span.expect("instruction span").span;
        assert!(
            source[span.start..span.end].starts_with(mnemonic),
            "expected span starting with `{mnemonic}`, got `{}`",
            &source[span.start..span.end]
        );
    }
}

#[test]
fn assembly_machines_infer_catalog_and_entry_register_clobbers() {
    for (source, expected) in [
        ("asm machine main() { lfence; ret; }", &[][..]),
        (
            "asm machine main() registers eax = 1 { ret; }",
            &["rax"][..],
        ),
        (
            "asm machine main() { out 0x20, 0x20; ret; }",
            &["r10", "r11", "r15", "rax", "rdx"][..],
        ),
    ] {
        let tree = prepare_source(source).expect("prepare inferred clobbers");
        let machine = root_machine(&tree);
        let state = tree
            .items
            .state(tree.items.state_handles(machine.states)[0]);
        let graph = tree
            .items
            .statements(state.statements)
            .iter()
            .find_map(|handle| {
                if let StatementNode::Assembly(graph) = tree.statements.statement(*handle) {
                    Some(tree.statements.assembly(*graph))
                } else {
                    None
                }
            })
            .expect("checked assembly graph");
        let names: Vec<&str> = graph.realized_clobbers.iter().map(String::as_str).collect();
        assert_eq!(names, expected, "{source}");
    }
}

#[test]
fn prepares_asm_requires_facts_at_entry_and_exit() {
    let source = r#"
        data Main { port: u16; value: u8; ready: bool; }
        asm machine Main::main(main: @mutable Main) {
            transition -> write;
            asm machine write requires main.ready ensures main.ready {
                out main.port, main.value;
                ret;
            }
        }
    "#;
    let parsed = prepare_source(source).expect("prepare assembly facts");
    let machine = root_machine(&parsed);
    let state = parsed
        .items
        .state(parsed.items.state_handles(machine.states)[0]);
    let statements = parsed.items.statements(state.statements);
    assert_eq!(statements.len(), 1);
    let StatementNode::Assembly(graph) = parsed.statements.statement(statements[0]) else {
        panic!("one structured assembly scope");
    };
    let blocks = parsed
        .statements
        .assembly_blocks(parsed.statements.assembly(*graph).blocks);
    assert_eq!(blocks.len(), 2);
    let block = &blocks[1];
    assert_eq!(block.requires.count(), 1);
    assert_eq!(block.ensures.count(), 1);
    for expression in parsed
        .statements
        .assembly_expressions(block.requires)
        .iter()
        .chain(parsed.statements.assembly_expressions(block.ensures))
    {
        assert!(matches!(
            parsed.expressions.expression(*expression),
            ExpressionNode::Member(_)
        ));
    }
    let instructions = parsed.statements.assembly_instructions(block.instructions);
    assert_eq!(instructions.len(), 1);
    assert!(matches!(parsed.statements.statement(instructions[0]),
        StatementNode::Call(call) if call.call(&parsed).target.as_str(&parsed) == "asm#port_out"));
}

#[test]
fn rejects_unknown_asm_mnemonics() {
    for (block, mnemonic) in [("db 0xF4", "db"), ("invlpg", "invlpg")] {
        let source = format!(
            r#"
            data Main {{
                value: i32;
            }}

            asm machine Main::main(main: @mutable Main) {{
                {block}; ret;
            }}
            "#
        );

        let errors = prepare_source(&source)
            .expect_err("unknown mnemonic must be refused by the instruction catalog");
        let diagnostic = errors
            .iter()
            .find(|error| {
                error.refusal_kind
                    == Some(diagnostics::RefusalKind::Resolution(
                        diagnostics::ResolutionRefusalKind::UnknownAssemblyMnemonic,
                    ))
            })
            .unwrap_or_else(|| panic!("expected UnknownAssemblyMnemonic for {block}: {errors:?}"));
        let span = diagnostic.source_span.expect("mnemonic span").span;
        assert!(
            source[span.start..span.end].starts_with(mnemonic),
            "expected span starting with `{mnemonic}`, got `{}`",
            &source[span.start..span.end]
        );
    }
}

#[test]
fn prepares_asm_jmp_block_as_transition_statement() {
    let source = r#"
        data Main {
            value: i32;
        }

        asm machine Main::main(main: @mutable Main) {
            jmp other()
        }
        machine other() {}
        "#;

    let parsed = prepare_source(source).expect("prepare assembly instructions");
    let machine = root_machine(&parsed);
    let entry = parsed.items.state_handles(machine.states)[0];
    let state = parsed.items.state(entry);
    let instructions = instruction_statements(&parsed, parsed.items.statements(state.statements));
    let statement = *instructions.first().expect("asm transition");
    assert!(matches!(
        parsed.statements.statement(statement),
        StatementNode::Transition(_)
    ));
}

#[test]
fn jump_label_can_share_the_spelling_of_an_unsupported_register_view() {
    let tree = prepare_source("asm machine main() { jmp al; asm machine al { lfence; ret; } }")
        .expect("label names are independent of register aliases");
    let machine = root_machine(&tree);
    let state = tree.items.state_handles(machine.states)[0];
    let [statement] = tree.items.statements(tree.items.state(state).statements) else {
        panic!("one assembly graph and no scratch bindings");
    };
    let StatementNode::Assembly(graph) = tree.statements.statement(*statement) else {
        panic!("prepared assembly");
    };
    let [entry, target] = tree
        .statements
        .assembly_blocks(tree.statements.assembly(*graph).blocks)
    else {
        panic!("two labeled basic blocks");
    };
    let AssemblyExit::Jump(label) = &entry.exit else {
        panic!("local jump");
    };
    assert_eq!(label.as_str(&tree), "al");
    assert_eq!(target.label.as_str(&tree), label.as_str(&tree));
}

#[test]
fn prepares_asm_mnemonics_as_intrinsic_calls() {
    let source = r#"
        data Main {
            port: u16;
        }
        asm machine Main::main(main: @mutable Main, status: u8) {
            hlt;
            out main.port, status;
            in status, main.port;
            ret;
        }
        "#;

    let parsed = prepare_source(source).expect("prepare assembly instructions");
    let machine = root_machine(&parsed);
    let entry = parsed.items.state_handles(machine.states)[0];
    let state = parsed.items.state(entry);
    let statements = instruction_statements(&parsed, parsed.items.statements(state.statements));
    assert_eq!(statements.len(), 3, "three assembly instructions");

    let StatementNode::Call(hlt) = parsed.statements.statement(statements[0]).clone() else {
        panic!("hlt should desugar to a call statement");
    };
    let hlt = hlt.call(&parsed);
    assert_eq!(hlt.target.as_str(&parsed), "asm#hlt");
    assert!(!hlt.receiver.is_valid());
    assert_eq!(hlt.arguments.count(), 0);

    let StatementNode::Call(out) = parsed.statements.statement(statements[1]).clone() else {
        panic!("out should desugar to a call statement");
    };
    let out = out.call(&parsed);
    assert_eq!(out.target.as_str(&parsed), "asm#port_out");
    assert_eq!(out.arguments.count(), 2);

    let StatementNode::Assignment(read) = parsed.statements.statement(statements[2]).clone() else {
        panic!("in should desugar to an assignment");
    };
    let ExpressionNode::Call(port_in) = parsed.expressions.expression(read.value).clone() else {
        panic!("in assignment value should be the intrinsic call");
    };
    assert_eq!(port_in.target.as_str(&parsed), "asm#port_in");
    assert_eq!(port_in.arguments.count(), 1);
    assert!(!port_in.receiver.is_valid());
}

#[test]
fn refuses_invalid_control_flow_contracts() {
    use diagnostics::{RefusalKind, ResolutionRefusalKind};

    for (block, expected_kind) in [
        (
            "asm machine test() { hlt }",
            ResolutionRefusalKind::InvalidAssemblyControlFlow,
        ),
        (
            "asm machine test() { jmp done(); hlt }",
            ResolutionRefusalKind::InvalidAssemblyControlFlow,
        ),
    ] {
        let source = format!("{block} machine done() {{}}");
        let errors = prepare_source(&source).expect_err("catalog validation should reject");
        let diagnostic = errors
            .iter()
            .find(|error| error.refusal_kind == Some(RefusalKind::Resolution(expected_kind)))
            .unwrap_or_else(|| panic!("{block}: expected {expected_kind:?}, got {errors:?}"));
        assert!(diagnostic.source_span.is_some(), "{block}: {diagnostic:?}");
    }
}

#[test]
fn entry_and_nested_bodies_preserve_expanded_statement_order_and_boundaries() {
    let body = "let first: u64 = 1; fence(); transition { _ -> done() } asm machine fence() { lfence; sfence; ret; }";
    for source in [
        format!("machine process() {{ {body} machine done() {{}} }}"),
        format!("machine process() {{ machine begin() {{ {body} }} machine done() {{}} }}"),
    ] {
        let trees = prepare_source(&source).expect("prepare assembly in each body route");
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
                    _ => None,
                })
                .expect("nested begin")
        } else {
            machine
        };
        let states = trees.items.state_handles(machine.states);
        assert_eq!(states.len(), 1);
        let statements = instruction_statements(
            &trees,
            trees
                .items
                .statements(trees.items.state(states[0]).statements),
        );
        assert_eq!(statements.len(), 3);
        assert!(matches!(
            trees.statements.statement(statements[0]),
            StatementNode::LocalData(_)
        ));
        assert!(matches!(
            trees.statements.statement(statements[1]),
            StatementNode::Call(_)
        ));
        let fence = machine
            .nested_machines
            .handles()
            .find_map(|handle| match trees.items.item(handle) {
                Item::Machine(child) if child.name.as_str(&trees) == "fence" => Some(child),
                _ => None,
            })
            .expect("nested fence");
        let entry = trees
            .items
            .state(trees.items.state_handles(fence.states)[0]);
        let body = instruction_statements(&trees, trees.items.statements(entry.statements));
        assert_eq!(body.len(), 2);
        for (handle, expected) in [(body[0], "asm#lfence"), (body[1], "asm#sfence")] {
            assert!(
                matches!(trees.statements.statement(handle), StatementNode::Call(call) if call.call(&trees).target.as_str(&trees) == expected)
            );
        }
        assert!(matches!(
            trees.statements.statement(statements[2]),
            StatementNode::Dispatch(_)
        ));
    }
}

#[test]
fn full_and_deferred_resolution_check_the_authored_instruction_catalog() {
    let source = "asm machine main() { unknown_mnemonic; ret; }";
    let tokens = Lexer::new(source).tokenize().unwrap();
    let syntax = parse_syntax_trees(&tokens).expect("the assembly block is well formed");
    let full = crate::resolver::resolve_complete(crate::ResolutionRequest::new(syntax.clone()))
        .map(|_| ())
        .expect_err("unknown instruction");
    let deferred = crate::resolver::resolve_deferred(crate::ResolutionRequest::new(syntax))
        .map(|_| ())
        .expect_err("unknown instruction");
    for errors in [full, deferred] {
        assert!(
            errors.iter().any(|error| {
                error.refusal_kind
                    == Some(diagnostics::ResolutionRefusalKind::UnknownAssemblyMnemonic.into())
            }),
            "{errors:?}"
        );
    }
}

#[test]
fn prepares_mov_cr3_privilege_exits_and_fxstate_with_negative_twins() {
    use diagnostics::{RefusalKind, ResolutionRefusalKind};

    // Positive: `mov cr3, root`, `mov saved, cr3`, `fxsave64`, `fxrstor64`, `iretq` (5-word and `@frame`), `sysret`/`sysretq`.
    let positive = r#"
        asm machine test_all(root: u64, saved: @write u64, fault_addr: @write u64, buf: @mutable [u8; 512]) {
            swapgs;
            mov $fault_addr, cr2;
            mov $saved, cr3;
            mov cr3, root;
            fxsave64 @mutable $buf;
            fxrstor64 @$buf;
            swapgs;
            ret;
        }
        asm machine interrupt_return(user_rip: u64, user_cs: u64, user_flags: u64, user_stack: u64, user_ss: u64) {
            iretq user_rip, user_cs, user_flags, user_stack, user_ss
        }
        asm machine from_frame(frame: @[u64; 5]) { iretq frame }
        asm machine syscall_return(user_rip: u64, user_flags: u64) { sysret user_rip, user_flags }
        asm machine syscall_return64(user_rip: u64, user_flags: u64) { sysretq user_rip, user_flags }
    "#;
    let parsed = prepare_source(positive).expect("valid privilege/fxstate asm must prepare");
    let machine = root_machine(&parsed);
    let entry = parsed.items.state_handles(machine.states)[0];
    assert_eq!(
        parsed.items.state(entry).assembly_target_requirement,
        language_core::inline_assembly::AsmTargetApplicability::X86_64
    );

    // Negative twins:
    for (bad_asm, expected_kind) in [
        ("swapgs root", ResolutionRefusalKind::InvalidAssemblyOperand),
        ("ret 1", ResolutionRefusalKind::InvalidAssemblyOperand),
        (
            "mov cr2, root",
            ResolutionRefusalKind::InvalidAssemblyOperand,
        ),
        (
            "mov cr2, cr2",
            ResolutionRefusalKind::InvalidAssemblyOperand,
        ),
        (
            "mov cr3, cr2",
            ResolutionRefusalKind::InvalidAssemblyOperand,
        ),
        (
            "mov cr3, cr3",
            ResolutionRefusalKind::InvalidAssemblyOperand,
        ),
        ("iretq", ResolutionRefusalKind::InvalidAssemblyOperand),
        (
            "iretq user_rip, user_cs, user_flags",
            ResolutionRefusalKind::InvalidAssemblyOperand,
        ),
        ("sysret", ResolutionRefusalKind::InvalidAssemblyOperand),
        (
            "sysretq user_rip",
            ResolutionRefusalKind::InvalidAssemblyOperand,
        ),
        (
            "iretq user_rip, user_cs, user_flags, user_stack, user_ss; nop",
            ResolutionRefusalKind::InvalidAssemblyControlFlow,
        ),
        (
            "sysretq user_rip, user_flags; nop",
            ResolutionRefusalKind::InvalidAssemblyControlFlow,
        ),
        (
            "fxsave64 [buf]",
            ResolutionRefusalKind::UnsupportedAssemblyAddressing,
        ),
        (
            "fxrstor64 [buf]",
            ResolutionRefusalKind::UnsupportedAssemblyAddressing,
        ),
        (
            "fxsave @mutable buf",
            ResolutionRefusalKind::UnsupportedAssemblyInstruction,
        ),
    ] {
        let source = format!(
            "asm machine bad(user_rip: u64, user_cs: u64, user_flags: u64, user_stack: u64, user_ss: u64, buf: @mutable [u8; 512]) {{ {bad_asm}; ret; }}"
        );
        let errors =
            prepare_source(&source).expect_err(&format!("expected refusal for `{bad_asm}`"));
        assert!(
            errors
                .iter()
                .any(|e| e.refusal_kind == Some(RefusalKind::Resolution(expected_kind))),
            "for `{bad_asm}`, expected {expected_kind:?}, got {errors:?}"
        );
    }

    // Negative twin: `ensures` on a block terminating with `iretq` or `sysretq` must reject.
    for exit in [
        "iretq user_rip, user_cs, user_flags, user_stack, user_ss",
        "sysretq user_rip, user_flags",
    ] {
        let source = format!(
            "asm machine bad(user_rip: u64, user_cs: u64, user_flags: u64, user_stack: u64, user_ss: u64) {{ transition -> leave; asm machine leave ensures user_rip == user_rip {{ {exit} }} }}"
        );
        let errors = prepare_source(&source).expect_err("ensures on non-local exit must reject");
        assert!(
            errors.iter().any(|e| {
                e.refusal_kind
                    == Some(RefusalKind::Resolution(
                        ResolutionRefusalKind::InvalidAssemblyControlFlow,
                    ))
            }),
            "expected InvalidAssemblyControlFlow for `{exit}`, got {errors:?}"
        );
    }
}
