use super::*;
use crate::declaration_selection::AuthoredDeclarationSelectionExposure as Exposure;
use crate::declaration_selection::AuthoredDeclarationSelectionKind as Kind;
use crate::declaration_selection::AuthoredDeclarationSelectionLateBinding as LateBinding;
use crate::source_inputs::SourceMap;
use crate::source_state::expression::NamePath;
use crate::source_state::machine::Machine;
use crate::source_state::name::Identifier;
use crate::source_state::state::State;
use crate::source_state::statement::StatementNode;
use crate::source_state::types::{ProductTypeInput, TypeOperandOrigin};
use crate::source_symbols::SymbolTableBuilder;
use source_admission::SourceOrigin;
use source_text::{SourceSpan, Span};
use std::path::PathBuf;
use std::sync::Arc;
use symbols::SymbolNameRef;

fn source() -> (
    TypedTrees,
    SymbolHandle,
    SymbolHandle,
    AuthoredDeclarationSelectionOccurrenceId,
) {
    let mut sources = SourceMap::default();
    let source = sources
        .add_with_metadata(
            PathBuf::from("package/questions.omg"),
            "A B entry B unknown Callback callable".into(),
            PathBuf::from("package"),
            semantic_vocabulary::PackageKeyIdentity::from_digest([0x51; 32]),
            SourceOrigin::User,
        )
        .source_id;
    let span = |start, end| SourceSpan::new(source, Span::new(start, end));
    let mut builder = SymbolTableBuilder::with_sources(Some(Arc::new(sources)));
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let names = builder.insert_children(
        root,
        [
            (SymbolKind::Machine, SymbolNameRef::Source(span(0, 1))),
            (SymbolKind::Machine, SymbolNameRef::Source(span(2, 3))),
            (
                SymbolKind::CallableContract,
                SymbolNameRef::Source(span(20, 28)),
            ),
        ],
    );
    let (a, b) = (names.handle_at(0), names.handle_at(1));
    let a_entry = builder
        .insert_children(a, [(SymbolKind::State, SymbolNameRef::Source(span(4, 9)))])
        .handle_at(0);
    builder.insert_children(
        a_entry,
        [(SymbolKind::Parameter, SymbolNameRef::Source(span(29, 37)))],
    );
    let b_entry = builder
        .insert_children(b, [(SymbolKind::State, SymbolNameRef::Source(span(4, 9)))])
        .handle_at(0);
    let mut typed = TypedTrees {
        symbols: builder.finish(),
        ..Default::default()
    };
    let selected = typed
        .record_resolved_authored_declaration_selection_once(
            span(10, 11),
            Exposure::PrivateImplementation,
            Kind::StaticArgument,
            b,
        )
        .unwrap();
    let unresolved = typed
        .record_late_bound_authored_declaration_selection(
            span(12, 19),
            Exposure::PrivateImplementation,
            Kind::MemberAccess,
            LateBinding::CheckedMember,
        )
        .unwrap();
    for (symbol, state, occurrence, target) in
        [(a, a_entry, selected, b), (b, b_entry, unresolved, b)]
    {
        let expression = typed.expression_table.insert_name_path(&NamePath::resolved(
            vec![Identifier::generated("B")],
            target,
            target,
        ));
        typed
            .expression_table
            .attach_authored_selection_occurrences(expression, [occurrence]);
        let statement_nodes = typed
            .statement_table
            .insert_statements([StatementNode::Expression(expression)]);
        let states = typed.machine_states.insert_many([State {
            symbol: state,
            statement_nodes,
            ..Default::default()
        }]);
        typed.push_machine(Machine {
            symbol,
            states,
            ..Default::default()
        });
    }
    (typed, a, b, selected)
}

#[test]
fn a_marked_product_type_without_a_selecting_operand_is_refused() {
    use crate::source_state::types::{DomainConstraint, TypeConstraintNode, TypeReferenceNode};

    let mut builder = SymbolTableBuilder::default();
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let children = builder.insert_children(
        root,
        [
            (SymbolKind::Machine, SymbolNameRef::Static("build")),
            (SymbolKind::Data, SymbolNameRef::Static("Role")),
            (SymbolKind::Domain, SymbolNameRef::Static("Qualified")),
        ],
    );
    let owner = children.handle_at(0);
    let role = children.handle_at(1);
    let domain = children.handle_at(2);
    let mut typed = TypedTrees {
        symbols: builder.finish(),
        ..Default::default()
    };
    let carrier = typed.type_reference_table.insert(TypeReferenceNode::Named {
        symbol: role,
        name: Identifier::generated("Role"),
    });
    let constraints = typed
        .type_reference_table
        .insert_constraints([TypeConstraintNode::Domain(DomainConstraint {
            symbol: domain,
            ..Default::default()
        })]);
    let reference = typed
        .type_reference_table
        .insert(TypeReferenceNode::Constrained {
            base_type: carrier,
            constraints,
        });
    typed.push_machine(Machine {
        symbol: owner,
        attached_data_application: reference,
        ..Default::default()
    });
    let admitted = DeclarationSelection::from_symbols([owner]);
    let completed = CompletedOperators::default();
    let lexical = capture(&typed, &admitted, &completed, &[]).unwrap();
    for symbol in [role, domain] {
        assert!(lexical.dependencies.iter().any(|row| row.target == symbol));
    }
    let unselected = |declaration| {
        Arc::new(ProductTypeInput {
            operand: Default::default(),
            occurrence: Default::default(),
            declaration,
        })
    };
    let assert_refused = |typed: &TypedTrees| {
        let refused = capture(typed, &admitted, &completed, &[]).unwrap_err();
        assert!(
            refused
                .to_string()
                .contains("does not match its selected operand"),
            "{refused}"
        );
    };
    typed
        .type_reference_table
        .set_operand_origin(carrier, TypeOperandOrigin::ProductInput(unselected(role)));
    assert_refused(&typed);
    typed
        .type_reference_table
        .set_operand_origin(carrier, TypeOperandOrigin::Lexical);
    let TypeConstraintNode::Domain(qualification) =
        &mut typed.type_reference_table.constraints_mut(constraints)[0]
    else {
        unreachable!()
    };
    qualification.product_input = Some(unselected(domain));
    assert_refused(&typed);
}

#[test]
fn a_selected_alias_keeps_its_exact_source_head_and_written_arguments() {
    use crate::source_state::type_aliases::TypeAliasApplication;
    use crate::source_state::types::TypeReferenceNode;

    let mut sources = SourceMap::default();
    let file = sources
        .add_with_metadata(
            PathBuf::from("package/alias.omg"),
            "Pack Pack".into(),
            PathBuf::from("package"),
            semantic_vocabulary::PackageKeyIdentity::from_digest([0x47; 32]),
            SourceOrigin::User,
        )
        .source_id;
    let declaration_source = SourceSpan::new(file, Span::new(0, 4));
    let reference = SourceSpan::new(file, Span::new(5, 9));
    let mut builder = SymbolTableBuilder::with_sources(Some(Arc::new(sources)));
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let declaration = builder
        .insert_children(
            root,
            [(
                SymbolKind::TypeAlias,
                SymbolNameRef::Source(declaration_source),
            )],
        )
        .handle_at(0);
    let mut typed = TypedTrees {
        symbols: builder.finish(),
        ..Default::default()
    };
    let table = &mut typed.type_reference_table;
    let instance = table.insert(TypeReferenceNode::Unit);
    let arguments = table.insert_type_reference_handles([instance]);
    let application = table.insert(TypeReferenceNode::Generic {
        base_symbol: declaration,
        base_name: Identifier::generated("Pack"),
        lifetime_arguments: Vec::new(),
        arguments,
    });
    let input = ProductTypeInput {
        operand: reference,
        occurrence: reference,
        declaration,
    };
    table.set_operand_origin(
        application,
        TypeOperandOrigin::ProductInput(Arc::new(input)),
    );
    let mut alias = TypeAliasApplication {
        instance,
        application,
        declaration,
        declaration_source,
        reference,
        arguments,
        ..Default::default()
    };
    assert_eq!(product_alias_input(&typed, &alias), Ok(Some(input)));
    alias.arguments = arena::HandleSpan::empty();
    assert!(product_alias_input(&typed, &alias).is_err());
    alias.arguments = arguments;
    alias.declaration_source = reference;
    assert!(product_alias_input(&typed, &alias).is_err());
}

#[test]
fn admitted_roots_capture_exact_owner_and_occurrence_without_unrelated_body() {
    let (typed, a, b, occurrence) = source();
    let captured = capture(
        &typed,
        &DeclarationSelection::from_symbols([a]),
        &CompletedOperators::default(),
        &[],
    )
    .unwrap();
    assert_eq!(captured.declarations, vec![a]);
    assert_eq!(
        captured.questions,
        vec![RawSelectionQuestion {
            lexical_owner: a,
            occurrence,
            role: RawSelectionRole::Execution,
            target: RawSelectionTarget::Declaration(b),
            designation: None,
        }]
    );
}

#[test]
fn cast_domain_dependencies_distinguish_absent_selected_and_invalid_coordinates() {
    use crate::source_state::types::TypeReferenceNode;
    use numeric_literals::{IntegerLanding, IntegerLiteral, LandedIntegerType};
    use numerics::integer_carrier::FixedInteger;

    let mut builder = SymbolTableBuilder::default();
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let children = builder.insert_children(
        root,
        crate::source_symbols::builtin_type_symbols()
            .into_iter()
            .chain([
                (SymbolKind::Machine, SymbolNameRef::Static("convert")),
                (SymbolKind::Domain, SymbolNameRef::Static("SelectedDomain")),
            ]),
    );
    let owner = children.handles().nth(symbols::BUILTIN_TYPE_COUNT).unwrap();
    let domain = children
        .handles()
        .nth(symbols::BUILTIN_TYPE_COUNT + 1)
        .unwrap();
    let state = builder
        .insert_children(owner, [(SymbolKind::State, SymbolNameRef::Static("entry"))])
        .handle_at(0);
    let mut symbols = builder.finish();
    symbols.install_integer_types([FixedInteger::U8, FixedInteger::U64]);
    let mut typed = TypedTrees {
        symbols,
        ..Default::default()
    };
    let target_symbol = typed
        .symbols
        .builtin_atom_symbol(symbols::BuiltinTypeAtom::U64)
        .unwrap();
    let target = typed.type_reference_table.insert(TypeReferenceNode::Named {
        symbol: target_symbol,
        name: Identifier::generated("u64"),
    });
    assert_eq!(
        typed
            .type_reference_table
            .primitive_type(target, &typed.symbols),
        Some(symbols::PrimitiveType::U64)
    );
    let domain_id = typed.semantic_domains.intern("SelectedDomain");
    typed.push_domain_definition(crate::source_state::domain::DomainDefinition {
        symbol: domain,
        name: Identifier::generated("SelectedDomain"),
        target_type: target,
        semantic_id: domain_id,
        ..Default::default()
    });
    let value = typed.expression_table.insert(ExpressionNode::Integer(
        IntegerLiteral::from_value(42).with_landing(IntegerLanding {
            landed_type: LandedIntegerType::U8,
            domain: numerics::arithmetic::ArithmeticDomain::Exact,
        }),
    ));
    let cast = typed.expression_table.insert(ExpressionNode::Cast(
        crate::source_state::expression::TableCastExpression {
            value,
            target_type: target,
            operand_type: Default::default(),
            recast_storage_type: Default::default(),
            result_type: target,
            target_label: Default::default(),
            domain: numerics::arithmetic::ArithmeticDomain::Exact,
            semantic_domain: Default::default(),
            semantic_domain_arguments: Default::default(),
            semantic_domain_symbol: SymbolHandle::invalid(),
            semantic_domain_id: semantic_vocabulary::SemanticDomainId::NULL,
            form: language_core::cast_form::CastForm::Value,
        },
    ));
    let statements = typed
        .statement_table
        .insert_statements([StatementNode::Expression(cast)]);
    let states = typed.machine_states.insert_many([State {
        symbol: state,
        statement_nodes: statements,
        ..Default::default()
    }]);
    typed.push_machine(Machine {
        symbol: owner,
        states,
        ..Default::default()
    });
    let admitted = DeclarationSelection::from_symbols([owner]);
    let operators = CompletedOperators::default();
    let ordinary = capture(&typed, &admitted, &operators, &[]).unwrap();
    assert!(ordinary.dependencies.iter().all(|dependency| {
        dependency.target != domain && dependency.target != SymbolHandle::invalid()
    }));

    let mut domain_name = arena::HandleSpan::empty();
    typed
        .expression_table
        .push_name_path_member(&mut domain_name, Identifier::generated("SelectedDomain"));
    let ExpressionNode::Cast(node) = typed.expression_table.expression_mut(cast) else {
        unreachable!()
    };
    node.semantic_domain = domain_name;
    node.semantic_domain_id = domain_id;
    let refusal = capture(&typed, &admitted, &operators, &[]).unwrap_err();
    assert!(
        refusal
            .to_string()
            .contains("missing or stale declaration coordinate"),
        "{refusal}"
    );

    let ExpressionNode::Cast(node) = typed.expression_table.expression_mut(cast) else {
        unreachable!()
    };
    node.semantic_domain_symbol = domain;
    let selected = capture(&typed, &admitted, &operators, &[]).unwrap();
    assert!(selected.dependencies.contains(&RawSelectionDependency {
        lexical_owner: owner,
        target: domain,
        role: RawSelectionRole::Execution,
        kind: RawDependencyKind::Declaration,
    }));

    let ExpressionNode::Cast(node) = typed.expression_table.expression_mut(cast) else {
        unreachable!()
    };
    node.semantic_domain_symbol = SymbolHandle::from_parts(u32::MAX, 1);
    let refusal = capture(&typed, &admitted, &operators, &[]).unwrap_err();
    assert!(
        refusal
            .to_string()
            .contains("missing or stale declaration coordinate"),
        "{refusal}"
    );
}

#[test]
fn an_admitted_unresolved_occurrence_refuses_with_its_actual_binding_reason() {
    let (typed, a, b, _) = source();
    let refused = capture(
        &typed,
        &DeclarationSelection::from_symbols([a, b]),
        &CompletedOperators::default(),
        &[],
    )
    .unwrap_err();
    assert!(refused.to_string().contains("CheckedMember"), "{refused}");
}

fn cast_source(
    form: language_core::cast_form::CastForm,
) -> (TypedTrees, SymbolHandle, SymbolHandle, ExpressionHandle) {
    let (mut typed, owner, _, _) = source();
    let state = typed.machine_by_symbol(owner).unwrap().states.start();
    let StatementNode::Expression(value) = typed
        .statement_table
        .statement(typed.machine_states.get(state).statement_nodes.start())
    else {
        panic!("the source fixture owns one expression");
    };
    let value = *value;
    let target = typed
        .symbols
        .insert_generated_root_from(owner, SymbolKind::Data, "Target");
    let target_type =
        typed
            .type_reference_table
            .insert(crate::source_state::types::TypeReferenceNode::Named {
                symbol: target,
                name: Identifier::generated("Target"),
            });
    let cast = typed.expression_table.insert(ExpressionNode::Cast(
        crate::source_state::expression::TableCastExpression {
            value,
            target_type,
            operand_type: Default::default(),
            recast_storage_type: Default::default(),
            result_type: target_type,
            target_label: Default::default(),
            domain: numerics::arithmetic::ArithmeticDomain::Exact,
            semantic_domain: Default::default(),
            semantic_domain_arguments: Default::default(),
            semantic_domain_symbol: SymbolHandle::invalid(),
            semantic_domain_id: semantic_vocabulary::SemanticDomainId::NULL,
            form,
        },
    ));
    let body = typed
        .statement_table
        .insert_statements([StatementNode::Expression(cast)]);
    typed.machine_states.get_mut(state).statement_nodes = body;
    (typed, owner, target, cast)
}

#[test]
fn intrinsic_casts_keep_operand_selections_and_target_dependencies_without_a_domain() {
    use language_core::{
        ReferenceAccess,
        cast_form::{CastEntry, CastEntryKind, CastForm},
    };
    use numerics::arithmetic::ArithmeticDomain;
    let mut cases = vec![
        (CastForm::Value, ArithmeticDomain::Exact),
        (
            CastForm::Recast(ReferenceAccess::Shared),
            ArithmeticDomain::Exact,
        ),
    ];
    for kind in [
        CastEntryKind::Add,
        CastEntryKind::Keep,
        CastEntryKind::Remove,
    ] {
        for policy in [
            ArithmeticDomain::Wrapping,
            ArithmeticDomain::Saturating,
            ArithmeticDomain::Trapping,
        ] {
            cases.push((
                CastForm::Entry(CastEntry {
                    kind,
                    first: true,
                    after_carrier: false,
                    slice_element: false,
                }),
                policy,
            ));
        }
    }
    for (form, policy) in cases {
        let (mut typed, owner, target, expression) = cast_source(form);
        let ExpressionNode::Cast(cast) = typed.expression_table.expression_mut(expression) else {
            panic!("the source fixture owns one cast");
        };
        cast.domain = policy;
        let captured = capture(
            &typed,
            &DeclarationSelection::from_symbols([owner]),
            &CompletedOperators::default(),
            &[],
        )
        .expect("an intrinsic cast has no semantic-domain declaration dependency");
        assert_eq!(
            captured.questions.len(),
            1,
            "the operand's genuine authored selection survives"
        );
        assert_eq!(captured.questions[0].lexical_owner, owner);
        assert!(captured.dependencies.iter().any(|row| row.target == target));
    }
}

#[test]
fn declared_cast_domains_remain_dependencies_and_incomplete_coordinates_still_refuse() {
    use language_core::cast_form::{CastEntry, CastEntryKind, CastForm};
    let (mut typed, owner, target, expression) = cast_source(CastForm::Value);
    let domain = typed
        .symbols
        .insert_generated_root_from(owner, SymbolKind::Domain, "D");
    let ExpressionNode::Cast(cast) = typed.expression_table.expression_mut(expression) else {
        panic!("the source fixture owns one cast");
    };
    cast.semantic_domain_symbol = domain;
    let captured = capture(
        &typed,
        &DeclarationSelection::from_symbols([owner]),
        &CompletedOperators::default(),
        &[],
    )
    .expect("a declared semantic domain keeps its exact dependency");
    assert!(captured.dependencies.iter().any(|row| row.target == target));
    assert!(captured.dependencies.iter().any(|row| row.target == domain));
    for malformed in 0..7 {
        let (mut typed, owner, _, expression) = cast_source(CastForm::Value);
        let mut domain_name = arena::HandleSpan::empty();
        typed
            .expression_table
            .push_name_path_member(&mut domain_name, Identifier::generated("D"));
        let missing_type = typed.type_reference_table.insert(
            crate::source_state::types::TypeReferenceNode::Named {
                symbol: SymbolHandle::invalid(),
                name: Identifier::generated("Missing"),
            },
        );
        let arguments = typed
            .type_reference_table
            .insert_type_reference_handles([missing_type]);
        let ExpressionNode::Cast(cast) = typed.expression_table.expression_mut(expression) else {
            panic!("the source fixture owns one cast");
        };
        match malformed {
            0 => cast.semantic_domain = domain_name,
            1 => cast.semantic_domain_arguments = arguments,
            2 => cast.semantic_domain_id = semantic_vocabulary::SemanticDomainId(1),
            3 => {
                cast.form = CastForm::Entry(CastEntry {
                    kind: CastEntryKind::Add,
                    first: true,
                    after_carrier: false,
                    slice_element: false,
                })
            }
            4 => cast.semantic_domain_symbol = SymbolHandle::from_parts(9_999, 1),
            5 => cast.target_type = missing_type,
            _ => {
                cast.semantic_domain = domain_name;
                cast.domain = numerics::arithmetic::ArithmeticDomain::Wrapping;
                cast.form = CastForm::Entry(CastEntry {
                    kind: CastEntryKind::Add,
                    first: true,
                    after_carrier: false,
                    slice_element: false,
                });
            }
        }
        let refused = capture(
            &typed,
            &DeclarationSelection::from_symbols([owner]),
            &CompletedOperators::default(),
            &[],
        )
        .expect_err("a declared cast coordinate must remain exact");
        assert!(
            refused
                .to_string()
                .contains("missing or stale declaration coordinate"),
            "{refused}"
        );
    }
}

fn runtime_source(
    statement: bool,
) -> (
    TypedTrees,
    SymbolHandle,
    crate::source_state::SourceNode,
    RuntimeCallBinding,
) {
    use crate::source_state::callable_values::RuntimeCallableContract;
    use crate::source_state::expression::TableCallExpression;
    use crate::source_state::signature::{StateParameter, StateSignature};
    use crate::source_state::statement::TableCall;
    use crate::source_state::types::TypeReferenceNode;
    let (mut typed, a, _, _) = source();
    let holder = typed
        .symbols
        .symbols()
        .nodes()
        .iter()
        .find_map(|(symbol, row)| (row.kind == SymbolKind::Parameter).then_some(symbol))
        .unwrap();
    let signature_symbol = typed
        .symbols
        .symbols()
        .nodes()
        .iter()
        .find_map(|(symbol, row)| (row.kind == SymbolKind::CallableContract).then_some(symbol))
        .unwrap();
    let contract = typed
        .runtime_callable_contracts
        .insert(RuntimeCallableContract {
            signature: StateSignature {
                symbol: signature_symbol,
                ..Default::default()
            },
            lexical_owner: a,
            resolved_source: None,
        });
    let carrier = typed
        .type_reference_table
        .insert(TypeReferenceNode::Callable { contract });
    let parameters = typed.state_parameters.insert_many([StateParameter {
        symbol: holder,
        type_reference: carrier,
        ..Default::default()
    }]);
    let callee = typed.expression_table.insert_name_path(&NamePath::resolved(
        vec![Identifier::generated("callable")],
        holder,
        holder,
    ));
    let binding = RuntimeCallBinding { callee, contract };
    let occurrence = typed
        .record_late_bound_authored_declaration_selection(
            typed.symbols.symbol_source_span(holder).unwrap(),
            Exposure::PrivateImplementation,
            Kind::Call,
            LateBinding::CheckedCall,
        )
        .unwrap();
    let (body, node) = if statement {
        let body = typed
            .statement_table
            .insert_statements([StatementNode::Call(Box::new(TableCall {
                runtime_call: Some(binding),
                authored_call_selection: Some(occurrence),
                ..Default::default()
            }))]);
        (
            body,
            crate::source_state::SourceNode::Statement(body.handles().next().unwrap()),
        )
    } else {
        let call =
            typed
                .expression_table
                .insert(ExpressionNode::Call(Box::new(TableCallExpression {
                    authored_operator: None,
                    runtime_call: Some(binding),
                    authored_call_selection: Some(occurrence),
                    ..Default::default()
                })));
        typed
            .expression_table
            .attach_authored_selection_occurrences(call, [occurrence]);
        let body = typed
            .statement_table
            .insert_statements([StatementNode::Expression(call)]);
        (body, crate::source_state::SourceNode::Expression(call))
    };
    let state = typed
        .machine_by_symbol(a)
        .unwrap()
        .states
        .handles()
        .next()
        .unwrap();
    {
        let mut state = typed.machine_states.get_mut(state);
        state.parameters = parameters;
        state.statement_nodes = body;
    }
    (typed, a, node, binding)
}

#[test]
fn computed_call_questions_retain_exact_runtime_binding_for_both_call_forms() {
    for statement in [false, true] {
        let (typed, a, node, binding) = runtime_source(statement);
        let captured = capture(
            &typed,
            &DeclarationSelection::from_symbols([a]),
            &CompletedOperators::default(),
            &[],
        )
        .unwrap();
        let calls = captured
            .questions
            .iter()
            .filter(|question| matches!(question.target, RawSelectionTarget::RuntimeCall { .. }))
            .collect::<Vec<_>>();
        assert_eq!(calls.len(), 1);
        assert_eq!(
            calls[0].target,
            RawSelectionTarget::RuntimeCall { node, binding }
        );
        assert!(
            captured
                .dependencies
                .iter()
                .any(|dependency| dependency.lexical_owner == a
                    && dependency.target
                        == match typed.expression_table.expression(binding.callee) {
                            ExpressionNode::Name(path) => path.symbol,
                            _ => unreachable!(),
                        })
        );
    }
}

#[test]
fn a_computed_call_without_its_binding_or_current_contract_is_refused() {
    let (mut typed, a, node, _) = runtime_source(false);
    let crate::source_state::SourceNode::Expression(node) = node else {
        unreachable!()
    };
    let ExpressionNode::Call(call) = typed.expression_table.expression_mut(node) else {
        unreachable!()
    };
    let binding = call.runtime_call.take().unwrap();
    let refused = capture(
        &typed,
        &DeclarationSelection::from_symbols([a]),
        &CompletedOperators::default(),
        &[],
    )
    .unwrap_err();
    assert!(refused.to_string().contains("CheckedCall"), "{refused}");
    let ExpressionNode::Call(call) = typed.expression_table.expression_mut(node) else {
        unreachable!()
    };
    call.runtime_call = Some(RuntimeCallBinding {
        contract: Default::default(),
        ..binding
    });
    let refused = capture(
        &typed,
        &DeclarationSelection::from_symbols([a]),
        &CompletedOperators::default(),
        &[],
    )
    .unwrap_err();
    assert!(
        refused.to_string().contains("current callable contract"),
        "{refused}"
    );
}

#[test]
fn casts_omit_only_absent_semantic_domain_coordinates() {
    use crate::source_state::expression::TableCastExpression;
    for fault in 0..3 {
        let (mut typed, owner, _, _) = source();
        let value = typed.expression_table.insert(ExpressionNode::Boolean(true));
        let expression = typed
            .expression_table
            .insert(ExpressionNode::Cast(TableCastExpression {
                value,
                target_type: Default::default(),
                operand_type: Default::default(),
                recast_storage_type: Default::default(),
                result_type: Default::default(),
                target_label: Default::default(),
                domain: numerics::arithmetic::ArithmeticDomain::Wrapping,
                semantic_domain: Default::default(),
                semantic_domain_arguments: Default::default(),
                semantic_domain_symbol: if fault == 1 {
                    SymbolHandle::from_arena_index(9999)
                } else {
                    SymbolHandle::invalid()
                },
                semantic_domain_id: semantic_vocabulary::SemanticDomainId(u32::from(fault == 2)),
                form: Default::default(),
            }));
        let state = typed
            .machine_by_symbol(owner)
            .unwrap()
            .states
            .handles()
            .next()
            .unwrap();
        typed.machine_states.get_mut(state).statement_nodes = typed
            .statement_table
            .insert_statements([StatementNode::Expression(expression)]);
        // This tests source-coordinate capture, before cast type checking.
        // Missing and stale declared-domain coordinates are not omitted.
        let result = capture(
            &typed,
            &DeclarationSelection::from_symbols([owner]),
            &CompletedOperators::default(),
            &[],
        );
        if fault == 0 {
            result.unwrap();
        } else {
            assert!(
                result
                    .unwrap_err()
                    .to_string()
                    .contains("missing or stale declaration coordinate")
            );
        }
    }
}

#[test]
fn completed_operator_answers_require_the_exact_owner_expression_and_occurrence() {
    use crate::source_state::expression::{BinaryOperator, TableBinaryExpression};
    let (mut typed, a, b, selected) = source();
    let span = typed
        .authored_declaration_selections()
        .get(selected)
        .unwrap()
        .source_span();
    let occurrence = typed
        .record_late_bound_authored_declaration_selection(
            span,
            Exposure::PrivateImplementation,
            Kind::Operator,
            LateBinding::CheckedOperator,
        )
        .unwrap();
    let value = typed.expression_table.insert(ExpressionNode::Boolean(true));
    let node = ExpressionNode::Binary(TableBinaryExpression {
        left: value,
        operator: BinaryOperator::Equal,
        right: value,
        policy: numerics::arithmetic::ArithmeticDomain::Exact,
        policy_operands: None,
        negation: false,
    });
    let expression = typed.expression_table.insert(node.clone());
    typed
        .expression_table
        .attach_authored_selection_occurrences(expression, [occurrence]);
    let state = typed
        .machine_by_symbol(a)
        .unwrap()
        .states
        .handles()
        .next()
        .unwrap();
    let body = typed
        .statement_table
        .insert_statements([StatementNode::Expression(expression)]);
    typed.machine_states.get_mut(state).statement_nodes = body;
    let admitted = DeclarationSelection::from_symbols([a]);
    let mut answers = CompletedOperators::default();
    let refused = capture(&typed, &admitted, &answers, &[]).unwrap_err();
    assert!(refused.to_string().contains("CheckedOperator"));
    assert_eq!(refused.source_span(), Some(span));
    answers.record_builtin(&typed, b, expression).unwrap();
    answers.finish();
    assert!(
        capture(&typed, &admitted, &answers, &[])
            .unwrap_err()
            .to_string()
            .contains("CheckedOperator")
    );
    answers.record_builtin(&typed, a, expression).unwrap();
    answers.finish();
    let captured = capture(&typed, &admitted, &answers, &[]).unwrap();
    assert!(
        captured
            .questions
            .iter()
            .any(|question| question.occurrence == occurrence
                && question.lexical_owner == a
                && question.target
                    == RawSelectionTarget::Intrinsic(
                        AuthoredDeclarationSelectionIntrinsic::BuiltinOperator,
                    ))
    );

    // A copied expression retains the source occurrence, but has not been read.
    let copied = typed.expression_table.insert(node);
    typed
        .expression_table
        .attach_authored_selection_occurrences(copied, [occurrence]);
    let copied_body = typed
        .statement_table
        .insert_statements([StatementNode::Expression(copied)]);
    typed.machine_states.get_mut(state).statement_nodes = copied_body;
    assert!(
        capture(&typed, &admitted, &answers, &[])
            .unwrap_err()
            .to_string()
            .contains("CheckedOperator")
    );
    answers.record_builtin(&typed, a, copied).unwrap();
    answers.finish();
    capture(&typed, &admitted, &answers, &[]).unwrap();

    // Neither a new occurrence nor an explicit declaration choice inherits it.
    let other = typed
        .record_late_bound_authored_declaration_selection(
            span,
            Exposure::PrivateImplementation,
            Kind::Operator,
            LateBinding::CheckedOperator,
        )
        .unwrap();
    assert!(!answers.contains(a, copied, other));
    typed
        .expression_table
        .attach_authored_selection_occurrences(copied, [other]);
    assert!(
        capture(&typed, &admitted, &answers, &[])
            .unwrap_err()
            .to_string()
            .contains("CheckedOperator")
    );
    let mut conflicting = typed.clone();
    conflicting
        .finalize_authored_declaration_selection(occurrence, LateBinding::CheckedOperator, b)
        .unwrap();
    assert!(
        answers
            .record_builtin(&conflicting, a, expression)
            .unwrap_err()
            .to_string()
            .contains("conflicts")
    );
    typed.expression_table.clear();
    typed.expression_table.insert(ExpressionNode::Boolean(true));
    assert!(
        answers
            .record_builtin(&typed, a, expression)
            .unwrap_err()
            .to_string()
            .contains("stale expression")
    );
}

#[test]
fn capture_with_shared_inputs_and_sidecars_matches_fresh_capture() {
    use crate::source_state::references::MachineSidecarIndex;

    let (typed, a, b, _) = source();
    let answers = CompletedOperators::default();
    let shared_inputs = SharedProductInputs::build(&typed);
    let sidecars = MachineSidecarIndex::default();

    let admitted_ok = DeclarationSelection::from_symbols([a]);
    let fresh = capture_with_bodies(&typed, &admitted_ok, &admitted_ok, &answers, &[], &[], &[])
        .expect("fresh capture should succeed");
    let first_shared = capture_with_bodies_and_shared(
        &typed,
        &admitted_ok,
        &admitted_ok,
        &answers,
        &[],
        &[],
        &[],
        &shared_inputs,
        &sidecars,
    )
    .expect("first shared capture should succeed");
    let second_shared = capture_with_bodies_and_shared(
        &typed,
        &admitted_ok,
        &admitted_ok,
        &answers,
        &[],
        &[],
        &[],
        &shared_inputs,
        &sidecars,
    )
    .expect("second shared capture should succeed");

    assert_eq!(format!("{first_shared:?}"), format!("{fresh:?}"));
    assert_eq!(format!("{second_shared:?}"), format!("{fresh:?}"));

    let admitted_unresolved = DeclarationSelection::from_symbols([a, b]);
    let fresh_err = capture_with_bodies(
        &typed,
        &admitted_unresolved,
        &admitted_unresolved,
        &answers,
        &[],
        &[],
        &[],
    )
    .expect_err("unresolved body should refuse");
    let shared_err = capture_with_bodies_and_shared(
        &typed,
        &admitted_unresolved,
        &admitted_unresolved,
        &answers,
        &[],
        &[],
        &[],
        &shared_inputs,
        &sidecars,
    )
    .expect_err("unresolved body should refuse with shared inputs");
    assert_eq!(shared_err.to_string(), fresh_err.to_string());
}
