//! Compare selected call declarations when bodies are completed together or individually.

use crate::resolution::frontend_fixture::Lexer;
use crate::resolution::tables::body_expressions;
use crate::resolution::{ResolutionRequest, resolve};
use crate::source_resolved::{
    SymbolResolvedTrees, expression::ExpressionNode, machine::MachineBodyStatus,
};

fn call_identities(program: &SymbolResolvedTrees) -> Vec<String> {
    body_expressions(program)
        .iter_expressions()
        .filter_map(|(_, expression)| {
            let ExpressionNode::Call(call) = expression else {
                return None;
            };
            assert!(
                call.target_symbol.is_valid(),
                "unselected call: {:?}",
                call.target
            );
            let target = program.symbols.get(call.target_symbol);
            let declaration = program.symbols.symbol_source_span(call.target_symbol);
            let parent = if target.parent.is_valid() {
                program.symbols.symbol_source_span(target.parent)
            } else {
                None
            };
            assert!(
                declaration.is_some() || parent.is_some(),
                "selected declaration needs source identity"
            );
            Some(format!(
                "{:?} {:?} {:?} {:?}",
                call.target.source_span(),
                target.kind,
                declaration,
                parent
            ))
        })
        .collect()
}

fn compare(source_text: &str) -> (SymbolResolvedTrees, SymbolResolvedTrees) {
    let full = resolve(super::source_request(source_text)).unwrap();
    let mut frontier =
        crate::resolution::resolve_deferred(super::source_request(source_text)).unwrap();
    let selected = frontier.shared_trees();
    loop {
        let next = frontier.pending_machines().next();
        let Some(machine) = next else { break };
        frontier = frontier
            .complete_machine_bodies(&[machine])
            .unwrap()
            .into_resolved_frontier();
    }
    let mut expected = call_identities(&full);
    let mut completed = call_identities(frontier.trees());
    expected.sort();
    completed.sort();
    assert!(!expected.is_empty());
    assert_eq!(completed, expected);
    assert!(
        selected
            .machines
            .iter()
            .filter(|machine| machine.body_is_present)
            .all(|machine| machine.body_status == MachineBodyStatus::Deferred)
    );
    (full, std::sync::Arc::unwrap_or_clone(selected))
}

#[test]
fn a_qualified_contract_call_keeps_its_entry_when_bodies_are_completed() {
    compare(
        r#"
        machine Flags::identity(flag: bool) -> bool { flag }
        machine check(flag: bool) -> bool
        ensures result == Flags::identity(flag)
        { flag }
        "#,
    );
}

#[test]
fn call_results_keep_nested_calls_and_preceding_locals_without_runtime_body_rows() {
    let (full, selected) = compare(
        r#"
        machine identity<T>(value: T) -> T { value }
        machine increment(value: u64) -> u64 { value + 1 }
        machine caller(value: u64) -> u64 {
            let first: u64 = value + 2;
            let second: u64 = first + 3;
            identity::<u64>(increment(second))
        }
    "#,
    );
    assert!(
        body_expressions(&selected).iter_expressions().count()
            < full.tables.bodies.expressions.iter_expressions().count()
    );
}

#[test]
fn call_results_retain_match_capture_around_selected_payload_calls() {
    compare(
        r#"
        data Cell { value: i32; }
        data Envelope { case Active(cell: @mutable Cell); case Empty; }
        machine store(cell: @mutable Cell) -> bool { cell.value == 41 }
        machine caller(envelope: Envelope) -> bool {
            match envelope {
                Envelope::Active { cell } -> store(@mutable cell),
                Envelope::Empty -> false
            }
        }
    "#,
    );
}

#[test]
fn call_results_keep_each_target_body_selected_declaration() {
    compare(
        r#"
        linux_x86_64 machine helper(value: u64) -> u64 { value + 1 }
        macos_arm64 machine helper(value: u64) -> u64 { value + 2 }
        linux_x86_64 machine caller(value: u64) -> u64 { helper(value) }
        macos_arm64 machine caller(value: u64) -> u64 { helper(value) }
    "#,
    );
}

#[test]
fn call_results_keep_owned_and_inherited_conformance_routing() {
    compare(
        r#"
        trait Reading {
            machine read(value: u64) -> u64;
            machine forward(value: u64) -> u64 { Reading::read(value) }
        }
        First satisfies Reading {
            machine read(value: u64) -> u64 { value }
            machine forward(value: u64) -> u64 { Reading::read(value) }
        }
        Second satisfies Reading {
            machine read(value: u64) -> u64 { value + 1 }
        }
    "#,
    );
}

#[test]
fn structural_equation_calls_keep_their_callee_occurrence() {
    let text = r#"
        data Buffer<Element, const N: u64> { items: [Element; N]; }
        machine inspect<Kind, Element, const N: u64>(value: @Buffer<Element, N>) -> u64
        requires Kind == Buffer<Element, N> { 1u64 }
        machine caller(value: @Buffer<u8, 2>) -> u64 {
            inspect::<Buffer<u8, 2>, u8, 2>(value);
            inspect::<Buffer<u8, 2>, u8, 2>(value)
        }
    "#;
    compare(text);
}

/*
    Resolution first tries the ordinary pass alone. A call that leaves out
    `Element` and `N` still needs equation completion, so the provisional
    route must run and the resolved call must carry all three arguments.
*/
#[test]
fn a_partial_structural_equation_call_recovers_its_omitted_arguments() {
    let text = r#"
        data Buffer<Element, const N: u64> { items: [Element; N]; }
        machine inspect<Kind, Element, const N: u64>(value: @Buffer<Element, N>) -> u64
        requires Kind == Buffer<Element, N> { 1u64 }
        machine caller(value: @Buffer<u8, 2>) -> u64 {
            inspect::<Buffer<u8, 2>>(value)
        }
    "#;
    let (full, _) = compare(text);
    let argument_counts = body_expressions(&full)
        .iter_expressions()
        .filter_map(|(_, expression)| match expression {
            ExpressionNode::Call(call) if call.target.as_str() == "inspect" => {
                Some(call.machine_arguments.len())
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(argument_counts, [3]);
}

#[test]
fn a_structural_equation_machine_still_cannot_escape_as_a_plain_name() {
    let text = r#"
        data Buffer<Element, const N: u64> { items: [Element; N]; }
        machine inspect<Kind, Element, const N: u64>(value: @Buffer<Element, N>) -> u64
        requires Kind == Buffer<Element, N> { 1u64 }
        data Reader = machine(value: @Buffer<u8, 2>) -> u64;
        machine caller() { let selected: Reader = inspect; }
    "#;
    let tokens = Lexer::new(text).tokenize().unwrap();
    let mut sources = crate::source_inputs::SourceMap::default();
    let source_id = sources
        .add("equation-selection/main.omg".into(), text.to_owned())
        .source_id;
    let syntax = crate::frontend_fixture::parse_syntax_trees_with_id(source_id, &tokens).unwrap();
    let result = resolve(ResolutionRequest {
        syntax,
        sources: Some(std::sync::Arc::new(sources)),
        top_level_bindings: Vec::new(),
        retained_base: None,
    });
    let Err(errors) = result else {
        panic!("the unresolved structural selection must refuse");
    };
    let diagnostic = errors
        .iter()
        .find(|error| {
            error.refusal_kind
                == Some(diagnostics::RefusalKind::Resolution(
                    diagnostics::ResolutionRefusalKind::UnsolvedStructuralEquationSelection,
                ))
        })
        .unwrap_or_else(|| panic!("expected UnsolvedStructuralEquationSelection, got {errors:?}"));
    let span = diagnostic.source_span.expect("noncall selection span").span;
    assert_eq!(&text[span.start..span.end], "inspect");
}

#[test]
fn conjunctions_keep_only_structural_definitions() {
    for (requirement, expected) in [
        ("Kind == Buffer<Element, N> && Element == u8", 1),
        ("Kind == Buffer<Element, N> || Element == u8", 0),
        ("!(Kind == Buffer<Element, N>)", 0),
    ] {
        let text = format!(
            "const N: u64 = 9u64;\n\
             data Buffer<Element, const N: u64> {{ items: [Element; N]; }}\n\
             machine inspect<Kind, Element, const N: u64>(value: @Buffer<Element, N>) -> u64\n\
             requires {requirement} {{ 1u64 }}"
        );
        let tokens = Lexer::new(&text).tokenize().unwrap();
        let mut sources = crate::source_inputs::SourceMap::default();
        let source_id = sources
            .add("equation-definitions/main.omg".into(), text)
            .source_id;
        let syntax =
            crate::frontend_fixture::parse_syntax_trees_with_id(source_id, &tokens).unwrap();
        let resolved = resolve(ResolutionRequest {
            syntax,
            sources: Some(std::sync::Arc::new(sources)),
            top_level_bindings: Vec::new(),
            retained_base: None,
        })
        .unwrap();
        let machine = resolved
            .machines
            .iter()
            .find(|machine| !machine.type_parameters.is_empty())
            .unwrap();
        let equations = resolved.machine_declared_type_equations(machine);
        assert_eq!(equations.len(), expected, "{requirement}");
        if expected != 0 {
            let parameters = resolved.machine_type_parameters(machine);
            assert!(matches!(&equations[0].parameter,
                crate::source_resolved::types::TypeReference::Named { name, symbol, .. }
                    if name.as_str() == "Kind" && *symbol == parameters[0].symbol));
            let crate::source_resolved::types::TypeReference::Generic(definition) =
                &equations[0].definition
            else {
                panic!("the definition keeps its constructor")
            };
            let arguments = resolved.child_type_references(definition.arguments);
            assert_eq!(arguments.len(), 2);
            for (argument, parameter) in arguments.iter().zip(&parameters[1..]) {
                assert!(
                    matches!(argument,
                    crate::source_resolved::types::TypeReference::Named { symbol, .. }
                        if *symbol == parameter.symbol),
                    "each argument must name its actual declared binder: {argument:?}"
                );
            }
        }
    }
}

#[test]
fn build_bind_uses_the_selected_operation_record_before_root_operand_grammar() {
    use crate::source_resolved::statement::StatementNode;

    for (parameters, arguments) in [
        ("a: u64, b: u64", "1, 2"),
        ("a: u64, b: u64, c: u64", "1, 2, 3"),
    ] {
        for (owner, binder) in [("Local", "<const Build: Writer>"), ("Build", "")] {
            let source = format!(
                "trait Writer {{ machine bind({parameters}); }}
                machine write({parameters}) {{}}
                {owner} satisfies Writer {{ Writer::bind = write; }}
                machine apply{binder}() {{ Build::bind({arguments}); }}"
            );
            let program = resolve(super::source_request(&source))
                .unwrap_or_else(|errors| panic!("{source}: {errors:?}"));
            let machine = program
                .machines
                .iter()
                .find(|machine| machine.name.as_str() == "apply")
                .unwrap();
            let state = program.machine_state(program.machine_state_handles(machine.states)[0]);
            let [StatementNode::Call(call)] = program.state_body(state) else {
                panic!("expected an ordinary call: {:?}", program.state_body(state));
            };
            assert!(call.target_symbol.is_valid(), "{source}: {call:?}");
        }
    }

    let source = "data Build {} machine apply<const Build: u64>(builder: @mutable Build) {
        Build::bind(builder, Slot, main);
    }";
    let program = resolve(super::source_request(source)).unwrap();
    let machine = program
        .machines
        .iter()
        .find(|machine| machine.name.as_str() == "apply")
        .unwrap();
    let state = program.machine_state(program.machine_state_handles(machine.states)[0]);
    assert!(matches!(
        program.state_body(state),
        [StatementNode::RootBinding(_)]
    ));
}

/*
    A selection row names its realization by spelling, and normalization
    realizes only the machines that spelling reaches. The row must still pick
    the one named machine among same-shaped declarations, and a spelling that
    reaches no machine must be refused rather than filled by another one.
*/
#[test]
fn a_selection_row_realizes_only_the_machine_its_spelling_selects() {
    let decoys = (0..8)
        .map(|index| format!("machine decoy{index}(a: u64) {{}}\n"))
        .collect::<String>();
    let source = format!(
        "trait Writer {{ machine bind(a: u64); }}
        {decoys}machine write(a: u64) {{}}
        Build satisfies Writer {{ Writer::bind = write; }}"
    );
    let program = resolve(super::source_request(&source))
        .unwrap_or_else(|errors| panic!("{source}: {errors:?}"));
    let write = program
        .machines
        .iter()
        .find(|machine| machine.name.as_str() == "write")
        .unwrap()
        .symbol;
    let rows = program
        .conformances
        .iter()
        .flat_map(|conformance| conformance.rows.iter())
        .collect::<Vec<_>>();
    let [row] = rows.as_slice() else {
        panic!("one selection row: {rows:?}")
    };
    assert_eq!(row.realization_machine, write);

    let missing = source.replace("Writer::bind = write;", "Writer::bind = absent;");
    let errors = resolve(super::source_request(&missing)).unwrap_err();
    let [error] = errors.as_slice() else {
        panic!("{errors:?}")
    };
    assert_eq!(
        error.refusal_kind,
        Some(diagnostics::RefusalKind::Resolution(
            diagnostics::ResolutionRefusalKind::InvalidConformanceMember
        )),
        "{error:?}"
    );
    let span = error.source_span.expect("conformance member span").span;
    assert_eq!(&missing[span.start..span.end], "bind");
}

#[test]
fn malformed_selected_root_bindings_report_the_authored_bind_or_operand() {
    for (args, expected) in [("builder, slot", "bind"), ("builder, 7, entry", "7")] {
        let source = format!(
            "data Build {{}} machine plan(builder: Build) {{\n    Build::bind({args});\n}}\n"
        );
        let errors = resolve(super::source_request(&source)).unwrap_err();
        let [error] = errors.as_slice() else {
            panic!("{errors:?}")
        };
        assert_eq!(
            error.refusal_kind,
            Some(diagnostics::RefusalKind::Resolution(
                diagnostics::ResolutionRefusalKind::InvalidRootBinding
            )),
            "{error:?}"
        );
        let span = error.source_span.unwrap().span;
        assert_eq!(&source[span.start..span.end], expected);
    }
}

#[test]
fn a_selected_root_binding_cannot_run_in_a_block_value() {
    let source = "data Build {} machine plan(builder: Build, choice: u64) -> u64 {
        match choice { _ -> { Build::bind(builder, slot, entry); 0 } }
    }";
    let errors = resolve(super::source_request(source)).unwrap_err();
    let [error] = errors.as_slice() else {
        panic!("{errors:?}")
    };
    assert_eq!(
        error.refusal_kind,
        Some(diagnostics::RefusalKind::Resolution(
            diagnostics::ResolutionRefusalKind::InvalidRootBinding
        )),
        "{error:?}"
    );
    let span = error.source_span.unwrap().span;
    assert_eq!(&source[span.start..span.end], "Build");
}

#[test]
fn a_static_call_selects_its_owner_before_looking_for_a_member() {
    for member in ["play", "missing"] {
        for body in [
            format!("let value: u32 = Choice::{member}(); value"),
            format!("Choice::{member}(); 3u32"),
            format!("transition {{ _ -> Choice::{member}() }}"),
        ] {
            let text = format!(
                "trait Choice {{ machine unrelated() -> u32; }}
                trait Player {{ machine play() -> u32; }}
                machine preview<const Choice: Player>() -> u32 {{ {body} }}"
            );
            let errors = resolve(super::source_request(&text)).expect_err("ambiguous owner");
            let error = errors
                .iter()
                .find(|e| {
                    e.refusal_kind
                        == Some(diagnostics::RefusalKind::Resolution(
                            diagnostics::ResolutionRefusalKind::AmbiguousStaticCallOwner,
                        ))
                })
                .unwrap_or_else(|| panic!("{errors:?}"));
            let at = error.source_span.expect("the written qualifier").span;
            assert_eq!(&text[at.start..at.end], "Choice");
        }
    }
    let named = "trait Choice { machine unrelated() -> u32; }
        trait Player { machine play() -> u32; }
        Choice satisfies Player { machine play() -> u32 { 7u32 } }
        machine preview() -> u32 { Choice::play() }";
    let errors = resolve(super::source_request(named)).expect_err("ambiguous declaration");
    let error = errors
        .iter()
        .find(|error| {
            error.refusal_kind
                == Some(diagnostics::RefusalKind::Resolution(
                    diagnostics::ResolutionRefusalKind::AmbiguousStaticCallOwner,
                ))
        })
        .unwrap_or_else(|| panic!("{errors:?}"));
    let at = error.source_span.expect("the written qualifier").span;
    assert_eq!(&named[at.start..at.end], "Choice");

    let text = "domain u32::Small requires self < 20u32;
        trait Player { machine play() -> u32; }
        machine preview<const u32: Player>(v: u32 in u32::Small) -> u32 { let selected: u32 = u32::play(); selected }";
    let (resolved, _) = compare(text);
    let selected = body_expressions(&resolved)
        .iter_expressions()
        .find_map(|(_, node)| {
            let ExpressionNode::Call(call) = node else {
                return None;
            };
            (call.target.as_str() == "play").then_some(call.target_symbol)
        })
        .expect("the operation supplied by the record");
    assert_eq!(
        resolved.symbols.name(resolved.symbols.get(selected).parent),
        "Player"
    );
}

#[test]
fn an_ordinary_value_does_not_mask_the_owner_of_a_static_call() {
    use crate::source_resolved::statement::{StatementNode, TransitionTargetNode};
    use symbols::{SymbolHandle, SymbolKind};

    let source = "trait Player { machine play() -> u32; }
        Choice satisfies Player { machine play() -> u32 { 7u32 } }
        machine by_binder<const Choice: u32>() -> u32 { Choice::play() +% Choice }
        machine by_parameter(Choice: u32) -> u32 { Choice::play(); Choice }
        machine by_local() -> u32 { let Choice: u32 = 9u32; Choice::play() +% Choice }
        machine by_transition(Choice: u32) -> u32 { transition { _ -> Choice::play() } }";
    let (program, _) = compare(source);
    let assert_selection = |owner: SymbolHandle, target: SymbolHandle| {
        assert_eq!(program.symbols.get(owner).kind, SymbolKind::Conformance);
        assert_eq!(program.symbols.name(owner), "Choice");
        assert_eq!(program.symbols.name(target), "play");
        assert_eq!(
            program.symbols.name(program.symbols.get(target).parent),
            "Player"
        );
    };
    let expressions = body_expressions(&program);
    let mut operands = Vec::new();
    let mut expression_calls = 0;
    for (_, node) in expressions.iter_expressions() {
        match node {
            ExpressionNode::Call(call) if call.target.as_str() == "play" => {
                let receiver = expressions
                    .name_path_node(call.receiver)
                    .expect("named implementation");
                assert_selection(receiver.symbol, call.target_symbol);
                expression_calls += 1;
            }
            ExpressionNode::Name(path)
                if path.symbol.is_valid() && program.symbols.name(path.symbol) == "Choice" =>
            {
                operands.push(program.symbols.get(path.symbol).kind);
            }
            _ => {}
        }
    }
    assert_eq!(expression_calls, 3);
    for kind in [
        SymbolKind::TypeParameter,
        SymbolKind::Parameter,
        SymbolKind::Local,
    ] {
        assert!(
            operands.contains(&kind),
            "missing ordinary operand {kind:?}"
        );
    }
    let body = |name: &str| {
        let machine = program
            .machines
            .iter()
            .find(|machine| machine.name.as_str() == name)
            .unwrap();
        let state = program.machine_state(program.machine_state_handles(machine.states)[0]);
        program.state_body(state)
    };
    let [StatementNode::Call(call), ..] = body("by_parameter") else {
        panic!("statement call")
    };
    assert_selection(call.receiver_symbol, call.target_symbol);
    let [StatementNode::Transition(transition)] = body("by_transition") else {
        panic!("terminal call")
    };
    let TransitionTargetNode::Value(expression) = program
        .tables
        .bodies
        .statements
        .transition_target(transition.target)
    else {
        panic!("an invocation forwarding its result")
    };
    let ExpressionNode::Call(call) = expressions.expression(*expression) else {
        panic!("terminal machine call")
    };
    assert_selection(
        expressions.name_path_node(call.receiver).unwrap().symbol,
        call.target_symbol,
    );
}

#[test]
fn a_constant_and_a_static_call_can_share_their_name() {
    let constant = "const Choice: u32 = 3u32;";
    let implementation = "Choice satisfies Player { machine play() -> u32 { 7u32 } }";
    for declarations in [[constant, implementation], [implementation, constant]] {
        let source = format!(
            "trait Player {{ machine play() -> u32; }} {} {}
             machine preview() -> u32 {{ Choice::play() +% Choice }}",
            declarations[0], declarations[1]
        );
        let (program, _) = compare(&source);
        let expressions = body_expressions(&program);
        let sum = expressions
            .iter_expressions()
            .find_map(|(_, node)| match node {
                ExpressionNode::Binary(sum) => Some(sum),
                _ => None,
            })
            .unwrap();
        let right = expressions
            .name_path_node(sum.right)
            .expect("constant operand");
        assert_eq!(
            program.symbols.get(right.symbol).kind,
            symbols::SymbolKind::Const
        );
        let ExpressionNode::Call(call) = expressions.expression(sum.left) else {
            panic!("qualified call")
        };
        let owner = expressions
            .name_path_node(call.receiver)
            .expect("qualified receiver");
        assert_eq!(
            program.symbols.get(owner.symbol).kind,
            symbols::SymbolKind::Conformance
        );
    }
}

#[test]
fn a_domain_operation_retains_its_qualified_callee() {
    for extra in ["", ", Small: u16"] {
        let source = format!(
            "domain u16::Small requires self < 20u16;
             machine > Small::greater(left: u16 in Small, right: u16) -> bool {{ (left as -Small) > right }}
             machine preview(left: u16 in Small{extra}) -> bool {{ Small::greater(left, 2u16) }}"
        );
        compare(&source);
    }
    let ambiguous = "domain u16::Small requires self < 20u16;
         trait Player { machine play() -> u32; }
         Small satisfies Player { machine play() -> u32 { 7u32 } }
         machine preview(Small: u16) -> u32 { Small::play() }";
    let errors = resolve(super::source_request(ambiguous))
        .expect_err("both the attached domain and implementation can own the call");
    let diagnostic = errors
        .iter()
        .find(|error| {
            error.refusal_kind
                == Some(diagnostics::RefusalKind::Resolution(
                    diagnostics::ResolutionRefusalKind::AmbiguousStaticCallOwner,
                ))
        })
        .unwrap_or_else(|| panic!("expected AmbiguousStaticCallOwner, got {errors:?}"));
    let span = diagnostic.source_span.expect("qualifier span").span;
    assert_eq!(&ambiguous[span.start..span.end], "Small");
}

#[test]
fn role_separated_builtin_type_names_keep_carrier_and_callable_roles_distinct() {
    use crate::source_resolved::types::TypeReference;
    use symbols::SymbolKind;

    // A non-type binder named like a carrier does not hijack `u32 in u32::Small`
    // in a generic data declaration, while a mismatched type binder still rejects.
    let holder = "domain u32::Small requires self < 20u32;
        data Holder<const u32: u64> { value: u32 in u32::Small; }
        machine probe(h: Holder<7u64>) -> u32 { h.value as -u32::Small }";
    let resolved = resolve(super::source_request(holder)).expect("Holder resolves");
    let data = resolved
        .data_definitions
        .iter()
        .find(|item| item.name.as_str() == "Holder")
        .expect("Holder declaration");
    let [crate::source_resolved::data::DataMember::Field(field)] =
        resolved.data_members(data.members)
    else {
        panic!("expected one field on Holder");
    };
    let TypeReference::Constrained(constrained) = &field.type_reference else {
        panic!("expected constrained field type");
    };
    let TypeReference::Named { symbol, .. } = resolved.child_type_reference(constrained.base_type)
    else {
        panic!("expected named builtin carrier");
    };
    assert_eq!(resolved.symbols.get(*symbol).kind, SymbolKind::BuiltinType);

    let bad_carrier = "domain u32::Small requires self < 20u32;
        data Bad<T> { value: u32 in T::Small; }";
    let errors = resolve(super::source_request(bad_carrier)).expect_err("mismatched type binder");
    let diagnostic = errors
        .iter()
        .find(|error| {
            error.refusal_kind
                == Some(diagnostics::RefusalKind::Resolution(
                    diagnostics::ResolutionRefusalKind::InvalidDomainCarrier,
                ))
        })
        .unwrap_or_else(|| panic!("expected InvalidDomainCarrier, got {errors:?}"));
    let span = diagnostic
        .source_span
        .expect("domain qualification span")
        .span;
    assert_eq!(&bad_carrier[span.start..span.end], "T::Small");

    // Callable and legacy implementation binders named `u32` keep `u32` in type position.
    let callable = "domain u32::Small requires self < 20u32;
        data Transform = machine(v: u32) -> u32;
        trait Player { machine play(v: u32) -> u32; }
        machine u32(v: u32) -> u32 { v }
        machine apply<const F: Transform>(v: u32) -> u32 { F(v) }
        machine with_callable<const u32: Transform>(v: u32 in u32::Small) -> u32 { u32(v as -u32::Small) }
        machine with_impl<u32 satisfies Player>(v: u32 in u32::Small) -> u32 { u32::play(v as -u32::Small) }
        machine caller() -> u32 { apply::<u32>(5u32) }";
    let (resolved, _) = compare(callable);
    let apply_arg = body_expressions(&resolved)
        .iter_expressions()
        .find_map(|(_, node)| {
            let ExpressionNode::Call(call) = node else {
                return None;
            };
            (call.target.as_str() == "apply").then(|| call.machine_arguments[0].symbol)
        })
        .expect("static argument to apply");
    assert_eq!(resolved.symbols.get(apply_arg).kind, SymbolKind::State);
    assert_eq!(
        resolved
            .symbols
            .name(resolved.symbols.get(apply_arg).parent),
        "u32"
    );

    // A named package opening introduces a type name and rejects builtin spellings.
    let opening = "data Box<some T> { item: @T; }
        machine take(b: @Box<some u32>) {}";
    let errors = resolve(super::source_request(opening)).expect_err("builtin opening name");
    let diagnostic = errors
        .iter()
        .find(|error| {
            error.refusal_kind
                == Some(diagnostics::RefusalKind::Resolution(
                    diagnostics::ResolutionRefusalKind::BuiltinTypeNameShadowing,
                ))
        })
        .unwrap_or_else(|| panic!("expected BuiltinTypeNameShadowing, got {errors:?}"));
    let span = diagnostic.source_span.expect("opening name span").span;
    assert_eq!(&opening[span.start..span.end], "u32");

    // Multiple eligible static call owners sharing a builtin spelling reject before member lookup.
    let competing = "trait Player { machine play() -> u32; }
        trait Other { machine play() -> u32; }
        u32 satisfies Player { machine play() -> u32 { 7u32 } }
        machine preview<const u32: Other>() -> u32 { u32::play() }";
    let errors = resolve(super::source_request(competing)).expect_err("competing builtin owners");
    let diagnostic = errors
        .iter()
        .find(|error| {
            error.refusal_kind
                == Some(diagnostics::RefusalKind::Resolution(
                    diagnostics::ResolutionRefusalKind::AmbiguousStaticCallOwner,
                ))
        })
        .unwrap_or_else(|| panic!("expected AmbiguousStaticCallOwner, got {errors:?}"));
    let span = diagnostic.source_span.expect("qualifier span").span;
    assert_eq!(&competing[span.start..span.end], "u32");
}
