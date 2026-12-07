use super::{CandidateTarget, Kind, reconcile_copy_targets};
use crate::resolver::{ResolutionRequest, resolve_complete as resolve};
use crate::source_resolved::expression::ExpressionNode;
use crate::source_symbols::SymbolTableBuilder;
use std::sync::Arc;
use symbols::{SymbolKind, SymbolNameRef};

#[test]
fn copied_calls_authenticate_evidence_methods_without_erasing_their_bindings() {
    let text = r#"
            trait Predicate {
                machine valid(value: u64) -> bool;
                machine other(value: u64) -> bool;
            }
            machine first<const Model: Predicate>(value: u64) -> bool {
                Model::valid(value)
            }
            machine second<const Model: Predicate>(value: u64) -> bool {
                Model::valid(value)
            }
            machine different<const Model: Predicate>(value: u64) -> bool {
                Model::other(value)
            }
        "#;
    let mut sources = crate::source_inputs::SourceMap::default();
    let source = sources
        .add("calls/evidence.omg".into(), text.into())
        .source_id;
    let tokens = crate::frontend_fixture::Lexer::new(text)
        .tokenize()
        .unwrap();
    let syntax = crate::frontend_fixture::parse_syntax_trees_with_id(source, &tokens).unwrap();
    let mut program = resolve(ResolutionRequest {
        syntax,
        sources: Some(Arc::new(sources)),
        top_level_bindings: Vec::new(),
        retained_base: None,
    })
    .unwrap();
    let predicate = program
        .traits
        .iter()
        .find(|declaration| declaration.name.as_str() == "Predicate")
        .unwrap()
        .symbol;
    let receiver_symbol_of =
        |trees: &crate::source_resolved::SymbolResolvedTrees,
         receiver: crate::source_resolved::expression::ExpressionHandle| {
            if !receiver.is_valid() {
                return symbols::SymbolHandle::invalid();
            }
            match trees.tables.bodies.expressions.expression(receiver) {
                ExpressionNode::Name(path) => path.symbol,
                _ => symbols::SymbolHandle::invalid(),
            }
        };
    let calls = program
        .tables
        .bodies
        .expressions
        .iter_expressions()
        .filter_map(|(_, expression)| {
            let ExpressionNode::Call(call) = expression else {
                return None;
            };
            let target = program.symbols.get(call.target_symbol);
            let receiver_symbol = receiver_symbol_of(&program, call.receiver);
            (target.kind == SymbolKind::State
                && target.parent == predicate
                && receiver_symbol.is_valid()
                && program.symbols.get(receiver_symbol).kind == SymbolKind::TypeParameter)
                .then_some((
                    call.target_symbol,
                    receiver_symbol,
                    call.target.source_span(),
                    call.authored_call_binding,
                ))
        })
        .collect::<Vec<_>>();
    let valid = calls
        .iter()
        .filter(|(symbol, _, _, _)| program.symbols.name(*symbol) == "valid")
        .collect::<Vec<_>>();
    assert_eq!(valid.len(), 2);
    let left = valid[0].0;
    let right = valid[1].0;
    assert_eq!(left, right);
    assert_ne!(valid[0].1, valid[1].1);
    assert_eq!(
        reconcile_copy_targets(
            &program,
            valid[0].2,
            Kind::Call,
            CandidateTarget::Resolved(left),
            CandidateTarget::Resolved(right)
        )
        .unwrap(),
        CandidateTarget::Resolved(left)
    );
    for (selected, _, _, binding) in &calls {
        assert_eq!(
            binding
                .expect("each authored call retains its binding")
                .selected,
            *selected
        );
    }
    let other = calls
        .iter()
        .find(|(symbol, _, _, _)| program.symbols.name(*symbol) == "other")
        .unwrap()
        .0;
    assert!(
        reconcile_copy_targets(
            &program,
            valid[0].2,
            Kind::Call,
            CandidateTarget::Resolved(left),
            CandidateTarget::Resolved(other)
        )
        .is_err()
    );

    let malformed = program.symbols.append_children(
        predicate,
        [(SymbolKind::State, SymbolNameRef::Static("valid"))],
    );
    let malformed = SymbolTableBuilder::child_handles(malformed).next().unwrap();
    assert_eq!(
        program.symbols.display_path(left, "::"),
        program.symbols.display_path(malformed, "::")
    );
    assert!(
        reconcile_copy_targets(
            &program,
            calls[0].2,
            Kind::Call,
            CandidateTarget::Resolved(left),
            CandidateTarget::Resolved(malformed)
        )
        .is_err()
    );
}
#[test]
fn projected_evidence_metadata_survives_reactivation_without_restoring_lookup() {
    let text = r#"
            trait Parent<Value> { machine valid(value: Value) -> bool; }
            trait Model<Value>: Parent<Value> {}
            trait Base<Value> { machine check(value: Value) -> Value; }
            trait Refined<Value, const Policy: Model<Value>> = Base<Value> {
                machine Base::check
                ensures Policy::valid(result);
            }
        "#;
    let mut sources = crate::source_inputs::SourceMap::default();
    let source = sources
        .add("calls/activation.omg".into(), text.into())
        .source_id;
    let parse = || {
        let tokens = crate::frontend_fixture::Lexer::new(text)
            .tokenize()
            .unwrap();
        crate::frontend_fixture::parse_syntax_trees_with_id(source, &tokens).unwrap()
    };
    let sources = Arc::new(sources);
    let mut projected = resolve(ResolutionRequest {
        syntax: parse(),
        sources: Some(Arc::clone(&sources)),
        top_level_bindings: Vec::new(),
        retained_base: None,
    })
    .unwrap();
    let original = projected
        .tables
        .bodies
        .expressions
        .iter_expressions()
        .find_map(|(_, expression)| {
            let ExpressionNode::Call(call) = expression else {
                return None;
            };
            (projected.symbols.name(call.target_symbol) == "valid").then(|| {
                call.authored_call_binding
                    .expect("original contract call binding")
                    .original
            })
        })
        .expect("the applied refinement carries its original call");
    let old_binder = projected.symbols.get(original).parent;
    let old_owner = projected.symbols.get(old_binder).parent;
    assert_eq!(projected.symbols.name(old_owner), "Refined");
    let bound = projected
        .traits
        .iter()
        .find(|declaration| declaration.symbol == old_owner)
        .unwrap()
        .conformance_bounds
        .iter()
        .find(|bound| bound.binder == old_binder)
        .unwrap();
    let arguments = bound.arguments;
    let argument_values = projected.child_type_references(arguments).to_vec();
    assert_eq!(argument_values.len(), 1);
    let signature =
        crate::names::requirement_namespaces::evidence_requirement(&projected, original)
            .unwrap()
            .unwrap()
            .clone();
    let declared =
        super::super::call_identity::selected_declaration_source(&projected, original).unwrap();
    projected.roots.traits.retain(|_| false);
    let mut inactive = sources.as_ref().clone();
    inactive.retain_selected_sources(|_| false);
    projected.symbols = projected
        .symbols
        .clone()
        .begin_source_activation(Arc::new(inactive), Vec::new())
        .unwrap()
        .finish()
        .begin_source_activation(Arc::clone(&sources), Vec::new())
        .unwrap()
        .finish();
    let mut projected = projected.clone();
    projected.rebuild_tables();
    assert!(projected.traits.is_empty());
    assert_eq!(projected.child_type_references(arguments), argument_values);
    assert!(!projected.symbols.symbol_source_is_selected(old_owner));
    let reference = source_text::SourceSpan::new(source, source_text::Span::new(0, 1));
    assert!(
        projected
            .symbols
            .find_top_level_by_name_and_kinds_from_source(
                "Refined",
                &[SymbolKind::Trait],
                reference
            )
            .is_none()
    );
    assert_eq!(
        crate::names::requirement_namespaces::evidence_requirement(&projected, original).unwrap(),
        Some(&signature)
    );
    assert_eq!(
        super::super::call_identity::selected_declaration_source(&projected, original).unwrap(),
        declared
    );
    assert!(!projected.symbols.symbol_source_is_selected(old_owner));
    assert!(
        projected
            .symbols
            .find_top_level_by_name_and_kinds_from_source(
                "Refined",
                &[SymbolKind::Trait],
                reference
            )
            .is_none()
    );

    let resumed = crate::generated_source::resolve_extension(crate::ExtensionRequest {
        base: Arc::new(projected),
        syntax: parse(),
        sources: Arc::clone(&sources),
        top_level_bindings: Vec::new(),
    })
    .unwrap();
    let mut resumed = resumed.trees().clone();
    assert_eq!(resumed.child_type_references(arguments), argument_values);
    let owners = resumed
        .traits
        .iter()
        .filter(|declaration| declaration.name.as_str() == "Refined")
        .map(|declaration| declaration.symbol)
        .collect::<Vec<_>>();
    assert_eq!(owners.len(), 1);
    assert_ne!(owners[0], old_owner);
    assert!(!resumed.symbols.symbol_source_is_selected(old_owner));
    assert!(resumed.symbols.symbol_source_is_selected(owners[0]));
    let active_calls = resumed
        .traits
        .iter()
        .find(|declaration| declaration.symbol == owners[0])
        .unwrap()
        .refinement_clauses
        .iter()
        .flat_map(|clause| resumed.signature_contracts(clause.signature.contracts))
        .flat_map(|contract| resumed.proof_facts(contract.facts))
        .filter_map(|fact| match fact {
            crate::source_resolved::domain::ProofFact::Expression(expression) => Some(*expression),
            crate::source_resolved::domain::ProofFact::Membership(_) => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(active_calls.len(), 1);
    let mut selected = Vec::new();
    let mut active_count = 0;
    let mut retained_original_count = 0;
    for (expression, node) in resumed.tables.bodies.expressions.iter_expressions() {
        let ExpressionNode::Call(call) = node else {
            continue;
        };
        if resumed.symbols.name(call.target_symbol) != "valid" {
            continue;
        }
        let binding = call.authored_call_binding.expect("contract call binding");
        assert_eq!(binding.original, original);
        assert_eq!(binding.selected, call.target_symbol);
        assert_eq!(
            super::super::call_identity::selected_declaration_source(&resumed, binding.original)
                .unwrap(),
            declared
        );
        assert_eq!(
            super::super::call_identity::selected_declaration_source(&resumed, binding.selected)
                .unwrap(),
            declared
        );
        if active_calls.contains(&expression) {
            active_count += 1;
            assert_ne!(binding.selected, binding.original);
            let binder = resumed.symbols.get(binding.selected).parent;
            assert_ne!(binder, old_binder);
            assert_eq!(resumed.symbols.get(binder).parent, owners[0]);
            selected.push(binding.selected);
        } else if binding.selected == binding.original {
            retained_original_count += 1;
        }
    }
    assert_eq!(active_count, 1);
    assert!(retained_original_count > 0);
    assert_eq!(
        super::super::call_identity::selected_declaration_source(&resumed, original).unwrap(),
        declared
    );
    let malformed = resumed.symbols.append_children(
        old_binder,
        [(SymbolKind::State, SymbolNameRef::Static("valid"))],
    );
    let malformed = SymbolTableBuilder::child_handles(malformed).next().unwrap();
    assert!(super::super::call_identity::selected_declaration_source(&resumed, malformed).is_err());
    assert!(super::super::call_identity::selected_declaration_source(&resumed, original).is_err());
    assert_eq!(
        super::super::call_identity::selected_declaration_source(&resumed, selected[0]).unwrap(),
        declared
    );
    assert!(!resumed.symbols.symbol_source_is_selected(old_owner));
}
#[test]
fn copied_static_callable_entries_keep_their_selected_applications() {
    let text = r#"
            machine identity<Value>(value: Value) -> Value { value }
            data FunctionFn<Value> = machine(value: Value) -> Value;
            machine invoke<Value, const Function: FunctionFn<Value>>(value: Value) -> Value
            { Function(value) }
            machine relay<Value>(value: Value) -> Value {
                invoke::<Value, identity<Value>>(value)
            }
        "#;
    let mut sources = crate::source_inputs::SourceMap::default();
    let source = sources
        .add("calls/static.omg".into(), text.into())
        .source_id;
    let parse = || {
        let tokens = crate::frontend_fixture::Lexer::new(text)
            .tokenize()
            .unwrap();
        crate::frontend_fixture::parse_syntax_trees_with_id(source, &tokens).unwrap()
    };
    let sources = Arc::new(sources);
    let mut projected = resolve(ResolutionRequest {
        syntax: parse(),
        sources: Some(Arc::clone(&sources)),
        top_level_bindings: Vec::new(),
        retained_base: None,
    })
    .unwrap();
    let machine = projected
        .machines
        .iter()
        .find(|m| m.name.as_str() == "identity")
        .unwrap();
    let original_owner = machine.symbol;
    let original = projected
        .machine_state(projected.machine_state_handles(machine.states)[0])
        .symbol;
    assert!(projected.symbols.symbol_source_span(original).is_none());
    let declared =
        super::super::call_identity::selected_declaration_source(&projected, original).unwrap();
    let occurrence = projected
        .authored_declaration_selections()
        .iter()
        .find(|selection| {
            selection.kind() == Kind::StaticArgument
                && selection
                    .target()
                    .as_resolved()
                    .is_some_and(|target| target.selected_symbol() == original)
        })
        .expect("the generic callable is selected as a static argument")
        .source_span();
    projected.roots.machines.retain(|_| false);
    let mut inactive = sources.as_ref().clone();
    inactive.retain_selected_sources(|_| false);
    projected.symbols = projected
        .symbols
        .clone()
        .begin_source_activation(Arc::new(inactive), Vec::new())
        .unwrap()
        .finish()
        .begin_source_activation(Arc::clone(&sources), Vec::new())
        .unwrap()
        .finish();
    projected.rebuild_tables();
    assert!(!projected.symbols.symbol_source_is_selected(original_owner));
    let resumed = crate::generated_source::resolve_extension(crate::ExtensionRequest {
        base: Arc::new(projected),
        syntax: parse(),
        sources: Arc::clone(&sources),
        top_level_bindings: Vec::new(),
    })
    .unwrap();
    let mut resumed = resumed.trees().clone();
    let machine = resumed
        .machines
        .iter()
        .find(|m| m.name.as_str() == "identity")
        .unwrap();
    let current_owner = machine.symbol;
    let current = resumed
        .machine_state(resumed.machine_state_handles(machine.states)[0])
        .symbol;
    assert_ne!(current_owner, original_owner);
    assert_ne!(current, original);
    assert!(!resumed.symbols.symbol_source_is_selected(original_owner));
    assert!(resumed.symbols.symbol_source_is_selected(current_owner));
    assert_eq!(
        reconcile_copy_targets(
            &resumed,
            occurrence,
            Kind::StaticArgument,
            CandidateTarget::Resolved(original),
            CandidateTarget::Resolved(current)
        )
        .unwrap(),
        CandidateTarget::Resolved(original)
    );
    assert!(
        resumed
            .authored_declaration_selections()
            .iter()
            .any(|selection| {
                selection.kind() == Kind::StaticArgument
                    && selection.source_span() == occurrence
                    && selection
                        .target()
                        .as_resolved()
                        .is_some_and(|target| target.selected_symbol() == original)
            })
    );
    let relay = resumed
        .machines
        .iter()
        .find(|machine| machine.name.as_str() == "relay")
        .unwrap();
    let relay_value = resumed
        .machine_type_parameters(relay)
        .iter()
        .find(|parameter| parameter.name.as_str() == "Value")
        .unwrap()
        .symbol;
    let current_arguments = resumed
        .tables
        .bodies
        .expressions
        .iter_expressions()
        .filter_map(|(_, expression)| {
            let ExpressionNode::Call(call) = expression else {
                return None;
            };
            call.machine_arguments
                .iter()
                .find(|argument| argument.symbol == current)
        })
        .collect::<Vec<_>>();
    assert!(!current_arguments.is_empty());
    for argument in current_arguments {
        let application = argument
            .application
            .as_ref()
            .expect("selected generic application");
        assert_eq!(application.arguments.len(), 1);
        assert_eq!(application.arguments[0].symbol, relay_value);
        assert_eq!(
            resumed.symbols.get(application.arguments[0].symbol).parent,
            relay.symbol
        );
        assert_eq!(argument.symbol, current);
        let input = argument
            .authored_selection
            .expect("copied argument retains its exact ledger attachment");
        let selection = resumed
            .authored_declaration_selections()
            .get(input)
            .expect("rejoined argument occurrence remains current");
        assert_eq!(selection.kind(), Kind::StaticArgument);
        assert_eq!(selection.top_level_static_argument_position(), Some(1));
        assert_eq!(argument.authored_selection_target, Some(current));
    }
    assert_eq!(
        super::super::call_identity::selected_declaration_source(&resumed, current).unwrap(),
        declared
    );
    let other_machine = resumed
        .machines
        .iter()
        .find(|m| m.name.as_str() == "relay")
        .unwrap();
    let other = resumed
        .machine_state(resumed.machine_state_handles(other_machine.states)[0])
        .symbol;
    assert!(
        reconcile_copy_targets(
            &resumed,
            occurrence,
            Kind::StaticArgument,
            CandidateTarget::Resolved(original),
            CandidateTarget::Resolved(other)
        )
        .is_err()
    );
    let extra = resumed.symbols.append_children(
        current_owner,
        [(SymbolKind::State, SymbolNameRef::Static("not_entry"))],
    );
    let extra = SymbolTableBuilder::child_handles(extra).next().unwrap();
    assert!(
        reconcile_copy_targets(
            &resumed,
            occurrence,
            Kind::StaticArgument,
            CandidateTarget::Resolved(current),
            CandidateTarget::Resolved(extra)
        )
        .is_err()
    );
}

#[test]
fn projected_alias_operator_in_default_trait_member_reuses_unpartitioned_selection() {
    use crate::declaration_selection::{
        AuthoredDeclarationSelectionExposure as Exposure,
        AuthoredDeclarationSelectionLateBinding as LateBinding,
    };

    let text = r#"
public const Bias: u64 = 1u64;
public data Padded<const Count: u64> = [u8; Count + Bias];
public trait Forward<Value> {
    machine forward<const Count: u64>(value: Value) -> Value { value }
}
public Selected<const Count: u64> satisfies Forward<Padded<Count>> {}
"#;
    let mut sources = crate::source_inputs::SourceMap::default();
    let source = sources
        .add("buffers/buffers.omg".into(), text.into())
        .source_id;
    let tokens = crate::frontend_fixture::Lexer::new(text)
        .tokenize()
        .unwrap();
    let syntax = crate::frontend_fixture::parse_syntax_trees_with_id(source, &tokens).unwrap();
    let mut program = resolve(ResolutionRequest {
        syntax,
        sources: Some(Arc::new(sources)),
        top_level_bindings: Vec::new(),
        retained_base: None,
    })
    .unwrap();

    let binaries = program
        .tables
        .bodies
        .expressions
        .iter_expressions()
        .filter_map(|(handle, node)| matches!(node, ExpressionNode::Binary(_)).then_some(handle))
        .collect::<Vec<_>>();
    assert!(
        binaries.len() >= 2,
        "expected both authored and alias-expanded copies of `Count + Bias`"
    );

    let partitioned = binaries
        .iter()
        .copied()
        .filter(|&handle| {
            program
                .tables
                .bodies
                .expressions
                .compiler_selection_partition(handle)
                .is_some()
        })
        .collect::<Vec<_>>();
    assert!(
        !partitioned.is_empty(),
        "default trait member copy of `Count + Bias` should carry a compiler partition"
    );

    let unpartitioned_span = program
        .tables
        .bodies
        .expressions
        .source_span(partitioned[0]);
    let expected_occurrence = program
        .authored_declaration_selections()
        .at_source_span(unpartitioned_span)
        .find(|selection| {
            selection.kind() == Kind::Operator && selection.compiler_partition().is_none()
        })
        .expect("alias RHS `+` has an unpartitioned operator selection")
        .occurrence_id();

    for handle in &binaries {
        let attached = program
            .tables
            .bodies
            .expressions
            .authored_selection_occurrences(*handle)
            .collect::<Vec<_>>();
        assert_eq!(
            attached,
            vec![expected_occurrence],
            "every projected copy of `Count + Bias` must attach the alias RHS operator occurrence"
        );
    }

    // Negative twin: if the compiler partition itself has an ambiguous pair of
    // operator selections at that span, `attach_projected_alias_expressions`
    // must fail closed rather than falling back to the unpartitioned entry.
    let partition = program
        .tables
        .bodies
        .expressions
        .compiler_selection_partition(partitioned[0])
        .unwrap();
    let dummy = program.tables.bodies.expressions.insert(
        program
            .tables
            .bodies
            .expressions
            .expression(partitioned[0])
            .clone(),
    );
    program
        .tables
        .bodies
        .expressions
        .set_source_span(dummy, unpartitioned_span);
    program
        .tables
        .bodies
        .expressions
        .set_compiler_selection_partition(dummy, partition);
    program
        .record_late_bound_authored_declaration_selection_in_partition(
            unpartitioned_span,
            Exposure::PrivateImplementation,
            Kind::Operator,
            Some(partition),
            LateBinding::CheckedOperator,
        )
        .unwrap();
    program
        .record_late_bound_authored_declaration_selection_in_partition(
            unpartitioned_span,
            Exposure::PublicInterface,
            Kind::Operator,
            Some(partition),
            LateBinding::CheckedOperator,
        )
        .unwrap();
    super::attach_projected_alias_expressions(&mut program, &[dummy], 0).unwrap();
    assert_eq!(
        program
            .tables
            .bodies
            .expressions
            .authored_selection_occurrences(dummy)
            .count(),
        0,
        "ambiguous selections in the expression's own partition must not fall back to None"
    );
}
