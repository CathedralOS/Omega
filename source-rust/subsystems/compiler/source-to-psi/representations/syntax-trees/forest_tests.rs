// Integration tests for `SyntaxTrees` copying, page adoption, constant normalization custody, retained text, and contextual equality.

use crate::SyntaxEquivalent;
use crate::SyntaxTrees;
use crate::expression::{
    ExpressionHandle, ExpressionNode, TableCallExpression, TableMemberExpression,
};
use crate::identifier::Identifier;
use crate::item::{
    DataDefinition, Item, Machine, PackageDeclaration, State, StateHandle, StateSignature,
    TraitDefinition,
};
use crate::statement::{StatementNode, TableAssignment, TableCall};
use crate::types::{TypeReferenceHandle, TypeReferenceNode};
use arena::HandleSpan;
use numeric_literals::IntegerLiteral;
use source_text::{SourceId, SourceSpan, Span};

fn shared_case_subject_syntax() -> (SyntaxTrees, ExpressionHandle, ExpressionHandle) {
    use crate::expression::{TableIndexedExpression, TableMembershipExpression};
    let mut source = SyntaxTrees::new(Default::default());
    let collection = source.expressions.insert(ExpressionNode::Boolean(false));
    let selector = source
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(1)));
    let subject = source
        .expressions
        .insert(ExpressionNode::Indexed(TableIndexedExpression {
            collection,
            index: selector,
        }));
    let classifier = source
        .expressions
        .append_identifier_path_member(Identifier::generated("Both"));
    let membership = source.expressions.insert_membership_expression(
        TableMembershipExpression {
            value: subject,
            domain: HandleSpan::from_parts(classifier, 1),
            domain_arguments: HandleSpan::empty(),
        },
        Default::default(),
    );
    let payload = source.expressions.insert_member_expression(
        TableMemberExpression {
            access_source_span: SourceSpan::new(SourceId(7), Span::new(11, 15)),
            receiver: subject,
            qualifier: None,
            member: Identifier::generated("a"),
            position: None,
            case_variant: Some(std::sync::Arc::new(Identifier::generated("Both"))),
        },
        Default::default(),
    );
    (source, membership, payload)
}

fn copied_case_subject(
    destination: &SyntaxTrees,
    membership: ExpressionHandle,
    payload: ExpressionHandle,
) -> ExpressionHandle {
    let ExpressionNode::Membership(membership_handle) =
        destination.expressions.expression(membership)
    else {
        panic!("copied membership");
    };
    let membership = destination.expressions.membership(*membership_handle);
    let ExpressionNode::Member(payload_handle) = destination.expressions.expression(payload) else {
        panic!("copied payload");
    };
    let payload = destination.expressions.member(*payload_handle);
    assert_eq!(membership.value, payload.receiver);
    assert_eq!(
        payload.access_source_span,
        SourceSpan::new(SourceId(7), Span::new(11, 15))
    );
    membership.value
}

#[test]
fn expression_copy_preserves_shared_subject_and_isolates_transactions() {
    let (mut source, membership, payload) = shared_case_subject_syntax();
    let ExpressionNode::Membership(observation_handle) = source.expressions.expression(membership)
    else {
        panic!("source membership");
    };
    let observation = source.expressions.membership(*observation_handle);
    let independent = source.expressions.expression(observation.value).clone();
    let independent = source
        .expressions
        .insert_spanned(independent, Default::default());
    let independent_payload = source.expressions.insert_member_expression(
        TableMemberExpression {
            access_source_span: SourceSpan::new(SourceId(7), Span::new(11, 15)),
            receiver: independent,
            qualifier: None,
            member: Identifier::generated("a"),
            position: None,
            case_variant: Some(std::sync::Arc::new(Identifier::generated("Both"))),
        },
        SourceSpan::default(),
    );
    let children =
        source
            .expressions
            .insert_expression_handles([membership, payload, independent_payload]);
    let root = source
        .expressions
        .insert(ExpressionNode::ArrayLiteral(children));
    let mut destination = SyntaxTrees::new(Default::default());
    let first = destination.copy_expression_from(&source, root);
    let second = destination.copy_expression_from(&source, root);
    let subject = |copied| {
        let ExpressionNode::ArrayLiteral(children) = destination.expressions.expression(copied)
        else {
            panic!("copied array root");
        };
        let children = destination.expressions.expression_handles(*children);
        let subject = copied_case_subject(&destination, children[0], children[1]);
        let ExpressionNode::Member(independent_handle) =
            destination.expressions.expression(children[2])
        else {
            panic!("copied independent payload");
        };
        let independent = destination.expressions.member(*independent_handle);
        assert_ne!(subject, independent.receiver);
        subject
    };
    assert_ne!(subject(first), subject(second));
}

#[test]
fn item_copy_preserves_shared_body_subject_and_isolates_instances() {
    let (mut source, membership, payload) = shared_case_subject_syntax();
    let statement = source
        .statements
        .insert(StatementNode::Assignment(TableAssignment {
            target: payload,
            value: membership,
        }));
    let statement = source.items.append_statement_handle(statement);
    let state = source.items.insert_state(&State {
        assembly_target_requirement: Default::default(),
        name: Identifier::generated("entry"),
        parameters: HandleSpan::empty(),
        return_type: TypeReferenceHandle::invalid(),
        contracts: HandleSpan::empty(),
        statements: HandleSpan::from_parts(statement, 1),
    });
    let state = source.items.append_state_handle(state);
    let fact = source
        .items
        .append_proof_fact(crate::item::ProofFact::Expression(membership));
    let contract = source
        .items
        .append_capability_contract(crate::item::CapabilityContract {
            kind: crate::item::CapabilityContractKind::Requires,
            keyword_source_span: None,
            binding: None,
            facts: HandleSpan::from_parts(fact, 1),
        });
    let mut machine = single_state_machine(state);
    machine.contracts = HandleSpan::from_parts(contract, 1);
    let item = Item::Machine(machine);
    let mut destination = SyntaxTrees::new(Default::default());
    let first = destination.copy_item_from(&source, &item);
    let second = destination.copy_item_from(&source, &item);
    let subject = |copied: &Item| {
        let Item::Machine(machine) = copied else {
            panic!("copied machine");
        };
        let state = destination.items.state_handles(machine.states)[0];
        let statements = destination.items.state(state).statements;
        let statement = destination.items.statements(statements)[0];
        let StatementNode::Assignment(assignment) = destination.statements.statement(statement)
        else {
            panic!("copied assignment");
        };
        let crate::item::ProofFact::Expression(fact) =
            &destination.items.requirement_facts(machine.contracts)[0]
        else {
            panic!("copied expression fact");
        };
        assert_eq!(*fact, assignment.value);
        copied_case_subject(&destination, assignment.value, assignment.target)
    };
    assert_ne!(subject(&first), subject(&second));
}

#[test]
fn adopts_parser_pages_without_remapping_roots() {
    let mut first = SyntaxTrees::new_with_generation(SourceId(10), 1);
    let first_root = first.push_root_item(Item::Package(PackageDeclaration::default()));
    let mut second = SyntaxTrees::new_with_generation(SourceId(20), 2);
    let second_root = second.push_root_item(Item::Package(PackageDeclaration::default()));

    first.adopt_page(second);
    assert_eq!(first.root_item_handles(), [first_root, second_root]);
    assert!(matches!(first.root_item(first_root), Item::Package(_)));
    assert!(matches!(first.root_item(second_root), Item::Package(_)));
    assert_eq!(first.page_count(), 2);

    first.begin_page(3);
    let generated = first.push_root_item(Item::Package(PackageDeclaration::default()));
    assert_eq!(generated.generation(), 3);
    assert_eq!(first.page_count(), 3);
}

fn assembled_first_statement(
    file: &SyntaxTrees,
    expect: &'static str,
) -> (SyntaxTrees, crate::statement::StatementHandle) {
    let mut assembled = SyntaxTrees::new(Default::default());
    assembled.extend_from(file);

    let Item::Machine(machine) = assembled.root_items().next().expect("machine root") else {
        panic!("expected machine root item");
    };
    let state_handle = assembled
        .items
        .state_handles(machine.states)
        .first()
        .copied()
        .expect("entry state handle");
    let state = assembled.items.state(state_handle);
    let statement_handle = assembled
        .items
        .statements(state.statements)
        .first()
        .copied()
        .expect(expect);
    (assembled, statement_handle)
}

fn single_state_machine(state: arena::Handle<StateHandle>) -> Machine {
    Machine {
        nested_machines: HandleSpan::empty(),
        name: Identifier::generated("main"),
        generic_data_template: Default::default(),
        default_body_trait: Default::default(),
        attached_data: None,
        spelling: None,
        is_public: false,
        boundary: false,
        bodyless: false,
        lifetime_parameters: Vec::new(),
        type_parameters: HandleSpan::empty(),
        satisfies: HandleSpan::empty(),
        conformance_bounds: Vec::new(),
        terminates_guarantee: false,
        ranking_subjects: HandleSpan::empty(),
        ranking_view: HandleSpan::empty(),
        ranking_view_arguments: HandleSpan::empty(),
        ranking_range: crate::expression::ExpressionHandle::invalid(),
        service_reach_is_installation_bound: false,
        service_reach_keyword_source_spans: Vec::new(),
        service_reaches: HandleSpan::empty(),
        invokes: HandleSpan::empty(),
        suspends_keyword_source_spans: Vec::new(),
        blocks_keyword_source_spans: Vec::new(),
        suspends: false,
        blocks: false,
        suspend_modality: language_core::OperationalModality::Never,
        block_modality: language_core::OperationalModality::Never,
        admitted_same_stack_bytes: 0,
        declares_no_crash_route: false,
        contracts: HandleSpan::empty(),
        states: HandleSpan::from_parts(state, 1),
    }
}

#[test]
fn constant_initializer_normalization_survives_copy_and_clone() {
    let span = |start| SourceSpan::new(SourceId(3), Span::new(start, start + 4));
    let mut source = SyntaxTrees::new(Default::default());
    let operand = source.expressions.insert(ExpressionNode::Boolean(false));
    source.expressions.set_source_span(operand, span(24));
    let authored_expression = source.expressions.insert(ExpressionNode::Unary(
        crate::expression::TableUnaryExpression {
            operator: crate::expression::UnaryOperator::LogicalNot,
            operand,
        },
    ));
    source
        .expressions
        .set_source_span(authored_expression, span(20));
    let value = source.expressions.insert(ExpressionNode::Boolean(true));
    source.expressions.set_source_span(value, span(20));
    let normalization = crate::item::ConstInitializerNormalization {
        authored_custody: Default::default(),
        declaration_custody: Default::default(),
        authored_expression,
        result_value: "boolean4:true".to_owned().into(),
        selections: vec![crate::types::ConstArgumentOrigin {
            reference: span(24),
            declaration: span(4),
            initializer: span(12),
            evaluated_value: "boolean5:false".to_owned().into(),
        }],
        builtin_operators: vec![span(20)],
        call_selections: Vec::new(),
    };
    let mut definition = crate::item::ConstDefinition::from(crate::item::ConstSyntax {
        name: Identifier::generated("ENABLED"),
        initializer: authored_expression,
        ..Default::default()
    });
    definition.preparation_mut().materialized_initializer = Some(value);
    definition.preparation_mut().normalization = Some(normalization.clone());
    let constant = Item::Const(definition);
    source.push_root_item(constant.clone());
    let bytes = record_storage::encode(&source, record_storage::RecordLimits::default()).unwrap();
    let restored: SyntaxTrees =
        record_storage::decode(&bytes, record_storage::RecordLimits::default()).unwrap();
    assert_eq!(restored, source);
    let Item::Const(restored_constant) = restored.root_items().next().expect("restored constant")
    else {
        panic!("expected constant root item")
    };
    assert!(matches!(
        restored
            .expressions
            .expression(restored_constant.initializer),
        ExpressionNode::Unary(_)
    ));
    let mut cloned = source.clone();
    assert_eq!(cloned, source);
    cloned
        .expressions
        .replace_expression(operand, ExpressionNode::Boolean(true));
    assert!(source.expressions.expression(operand).same_syntax(
        &ExpressionNode::Boolean(false),
        &source.text,
        &source.text
    ));

    let mut destination = SyntaxTrees::new(Default::default());
    for _ in 0..8 {
        destination
            .expressions
            .insert(ExpressionNode::Boolean(false));
    }
    let first = destination.copy_item_from(&source, &constant);
    destination.extend_from(&source);
    let second = destination
        .root_items()
        .next()
        .expect("extended constant")
        .clone();
    let mut copied_operands = Vec::new();
    for copied in [first, second] {
        let Item::Const(copied) = copied else {
            panic!("copied constant");
        };
        let receipt = copied
            .preparation()
            .normalization
            .as_ref()
            .expect("retained normalization");
        assert_eq!(receipt.result_value, normalization.result_value);
        assert_eq!(receipt.selections, normalization.selections);
        assert_eq!(receipt.builtin_operators, normalization.builtin_operators);
        assert_ne!(copied.value(), value);
        assert_ne!(receipt.authored_expression, authored_expression);
        assert_eq!(receipt.authored_expression, copied.initializer);
        assert_ne!(receipt.authored_expression, copied.value());
        assert!(
            destination
                .expressions
                .expression(copied.value())
                .same_syntax(
                    &ExpressionNode::Boolean(true),
                    &destination.text,
                    &destination.text
                )
        );
        assert_eq!(
            destination.expressions.source_span(copied.value()),
            span(20)
        );
        assert_eq!(
            destination
                .expressions
                .source_span(receipt.authored_expression),
            span(20)
        );
        let ExpressionNode::Unary(unary) = destination
            .expressions
            .expression(receipt.authored_expression)
        else {
            panic!("retained authored unary expression");
        };
        assert_eq!(unary.operator, crate::expression::UnaryOperator::LogicalNot);
        assert_ne!(unary.operand, operand);
        assert!(
            destination
                .expressions
                .expression(unary.operand)
                .same_syntax(
                    &ExpressionNode::Boolean(false),
                    &destination.text,
                    &destination.text
                )
        );
        assert_eq!(destination.expressions.source_span(unary.operand), span(24));
        copied_operands.push(unary.operand);
    }
    assert_ne!(copied_operands[0], copied_operands[1]);
    destination
        .expressions
        .replace_expression(copied_operands[0], ExpressionNode::Boolean(true));
    assert!(
        destination
            .expressions
            .expression(copied_operands[1])
            .same_syntax(
                &ExpressionNode::Boolean(false),
                &destination.text,
                &destination.text
            )
    );
    assert!(source.expressions.expression(operand).same_syntax(
        &ExpressionNode::Boolean(false),
        &source.text,
        &source.text
    ));
}

#[test]
fn semantic_nan_declaration_survives_copy_without_encoding() {
    use numeric_literals::EvaluatedConstant;
    use numeric_literals::FloatFormat;
    for format in [FloatFormat::F32, FloatFormat::F64] {
        let mut source = SyntaxTrees::new(Default::default());
        let value = source
            .expressions
            .insert(ExpressionNode::UndeterminedNaN(format));
        let mut definition = crate::item::ConstDefinition::from(crate::item::ConstSyntax {
            initializer: value,
            ..Default::default()
        });
        definition.preparation_mut().normalization =
            Some(crate::item::ConstInitializerNormalization {
                authored_expression: value,
                result_value: EvaluatedConstant::UndeterminedNaN(format),
                ..Default::default()
            });
        let constant = Item::Const(definition);
        let mut destination = SyntaxTrees::new(Default::default());
        let Item::Const(copied) = destination.copy_item_from(&source, &constant) else {
            panic!("copied constant");
        };
        assert!(
            destination
                .expressions
                .expression(copied.value())
                .same_syntax(
                    &ExpressionNode::UndeterminedNaN(format),
                    &destination.text,
                    &destination.text
                )
        );
        let receipt = copied
            .preparation()
            .normalization
            .as_ref()
            .expect("retained semantic result");
        assert_eq!(
            receipt.result_value,
            EvaluatedConstant::UndeterminedNaN(format)
        );
        assert_eq!(receipt.result_value.encoding(), None);
    }
}

#[test]
fn normalized_structural_expression_copy_remaps_children_and_preserves_source() {
    let mut source = SyntaxTrees::new(Default::default());
    let child = source.expressions.insert(ExpressionNode::Boolean(true));
    let children = source.expressions.insert_expression_handles([child]);
    let expression = source
        .expressions
        .insert(ExpressionNode::ArrayLiteral(children));
    let source_span = SourceSpan::new(SourceId(3), Span::new(10, 16));
    source.expressions.set_source_span(expression, source_span);
    let argument = source
        .type_references
        .insert_named(Identifier::generated("normalized-array"));
    source.type_references.retain_const_argument_normalization(
        argument,
        source_span,
        Box::from("array9:[bool; 1]13:boolean4:true"),
        [],
        [],
    );
    source
        .type_references
        .retain_const_argument_expression(argument, expression);
    let mut destination = SyntaxTrees::new(Default::default());
    for _ in 0..8 {
        destination
            .expressions
            .insert(ExpressionNode::Boolean(false));
    }
    let first = destination.copy_type_reference_handle(&source, argument);
    let second = destination.copy_type_reference_handle(&source, argument);
    let mut copied_children = Vec::new();
    for copied in [first, second] {
        let copied_expression = destination
            .type_references
            .const_argument_normalization(copied)
            .unwrap()
            .authored_expression;
        assert_ne!(copied_expression, expression);
        assert_eq!(
            destination.expressions.source_span(copied_expression),
            source_span
        );
        let ExpressionNode::ArrayLiteral(children) =
            destination.expressions.expression(copied_expression)
        else {
            panic!("copied array");
        };
        let copied_child = destination.expressions.expression_handles(*children)[0];
        assert_ne!(copied_child, child);
        assert!(matches!(
            destination.expressions.expression(copied_child),
            ExpressionNode::Boolean(true)
        ));
        copied_children.push(copied_child);
    }
    assert_ne!(copied_children[0], copied_children[1]);
}

#[test]
fn constant_argument_origin_survives_deep_copy_and_root_extension() {
    let span = |source_id, start| SourceSpan::new(SourceId(source_id), Span::new(start, start + 4));
    let origin = crate::types::ConstArgumentOrigin {
        reference: span(1, 40),
        declaration: span(2, 12),
        initializer: span(2, 24),
        evaluated_value: "integer3:u641:2".to_owned().into(),
    };
    let mut source = SyntaxTrees::new(Default::default());
    let second = crate::types::ConstArgumentOrigin {
        reference: span(1, 48),
        ..origin.clone()
    };
    let origins = [origin.clone(), second];
    let operators = [span(1, 44), span(1, 52)];
    let result_encoding = "integer3:u641:4";
    let argument = source
        .type_references
        .insert_named(Identifier::generated("4"));
    source.type_references.retain_const_argument_normalization(
        argument,
        span(1, 40),
        Box::from(result_encoding),
        origins.clone(),
        operators,
    );
    let arguments = source
        .type_references
        .insert_type_reference_handles([argument]);
    let application = source
        .type_references
        .insert_generic(Identifier::generated("Buffer"), arguments);
    let instance = source
        .type_references
        .insert_named(Identifier::generated("Buffer<2>"));
    source
        .type_references
        .retain_generic_application_origin(instance, application);

    let mut destination = SyntaxTrees::new(Default::default());
    for _ in 0..16 {
        destination.type_references.insert_unit();
    }
    let copied = destination.copy_type_reference_handle(&source, instance);
    let copied_application = destination
        .type_references
        .generic_application_origin(copied);
    let TypeReferenceNode::Generic { arguments, .. } = destination
        .type_references
        .type_reference(copied_application)
    else {
        panic!("copied application");
    };
    let copied_argument = destination
        .type_references
        .type_reference_handles(*arguments)[0];
    assert_ne!(copied_argument, argument);
    let copied_normalization = destination
        .type_references
        .const_argument_normalization(copied_argument)
        .expect("copied normalization");
    assert_eq!(
        copied_normalization.canonical_result_encoding.as_ref(),
        result_encoding
    );
    assert_eq!(
        destination
            .type_references
            .const_argument_builtin_operators(copied_normalization.builtin_operators),
        &operators
    );
    assert_eq!(
        destination
            .type_references
            .const_argument_origins(copied_normalization.selections),
        &origins
    );

    source.push_root_item(Item::Data(DataDefinition {
        access_policy: None,
        name: Identifier::generated("Buffer<2>"),
        is_public: false,
        supply_mode: language_core::DataSupplyMode::CheckedShape,
        lifetime_parameters: Vec::new(),
        type_parameters: HandleSpan::empty(),
        conformance_bounds: Vec::new(),
        generic_instance: Some(application),
        properties: Default::default(),
        quotient: None,
        requires_facts: HandleSpan::empty(),
        members: HandleSpan::empty(),
    }));
    destination.extend_from(&source);
    let Item::Data(data) = destination.root_items().next().expect("extended data") else {
        panic!("extended data");
    };
    let TypeReferenceNode::Generic { arguments, .. } = destination
        .type_references
        .type_reference(data.generic_instance.expect("instance application"))
    else {
        panic!("extended application");
    };
    let extended_argument = destination
        .type_references
        .type_reference_handles(*arguments)[0];
    assert_ne!(extended_argument, copied_argument);
    let extended_normalization = destination
        .type_references
        .const_argument_normalization(extended_argument)
        .expect("extended normalization");
    assert_eq!(
        extended_normalization.canonical_result_encoding.as_ref(),
        result_encoding
    );
    assert_eq!(
        destination
            .type_references
            .const_argument_builtin_operators(extended_normalization.builtin_operators),
        &operators
    );
    assert_eq!(
        destination
            .type_references
            .const_argument_origins(extended_normalization.selections),
        &origins
    );
    let original_normalization = source
        .type_references
        .const_argument_normalization(argument)
        .expect("original normalization");
    assert_eq!(
        source
            .type_references
            .const_argument_origins(original_normalization.selections),
        &origins
    );
}

#[test]
#[should_panic]
fn duplicate_constant_argument_origin_cannot_overwrite_custody() {
    let mut syntax = SyntaxTrees::new(Default::default());
    let argument = syntax
        .type_references
        .insert_named(Identifier::generated("2"));
    syntax.type_references.retain_const_argument_normalization(
        argument,
        Default::default(),
        Box::from(""),
        [],
        [],
    );
    syntax.type_references.retain_const_argument_normalization(
        argument,
        Default::default(),
        Box::from(""),
        [],
        [],
    );
}

#[test]
fn copying_nested_generic_origins_remaps_handles_and_preserves_occurrence_tokens() {
    let token = |name: &str, start| {
        Identifier::new(
            name,
            SourceSpan::new(Default::default(), Span::new(start, start + name.len())),
        )
    };
    let mut source = SyntaxTrees::new(Default::default());
    let secret = source.type_references.insert_named(token("Secret", 40));
    let arguments = source
        .type_references
        .insert_type_reference_handles([secret]);
    let inner_application = source
        .type_references
        .insert_generic(token("Envelope", 30), arguments);
    let inner = source
        .type_references
        .insert_named(token("Envelope<Secret>", 30));
    source
        .type_references
        .retain_generic_application_origin(inner, inner_application);
    let arguments = source
        .type_references
        .insert_type_reference_handles([inner]);
    let outer_application = source
        .type_references
        .insert_generic(token("Envelope", 20), arguments);
    let outer = source
        .type_references
        .insert_named(token("Envelope<Envelope<Secret>>", 20));
    source
        .type_references
        .retain_generic_application_origin(outer, outer_application);

    let mut destination = SyntaxTrees::new(Default::default());
    for _ in 0..16 {
        destination.type_references.insert_unit();
    }
    let copied = destination.copy_type_reference_handle(&source, outer);
    assert_ne!(copied, outer);
    let application = destination
        .type_references
        .generic_application_origin(copied);
    let TypeReferenceNode::Generic {
        base_name,
        arguments,
        ..
    } = destination.type_references.type_reference(application)
    else {
        panic!("outer application");
    };
    assert_eq!(base_name.source_span(), token("Envelope", 20).source_span());
    let inner = destination
        .type_references
        .type_reference_handles(*arguments)[0];
    let application = destination
        .type_references
        .generic_application_origin(inner);
    let TypeReferenceNode::Generic {
        base_name,
        arguments,
        ..
    } = destination.type_references.type_reference(application)
    else {
        panic!("inner application");
    };
    assert_eq!(base_name.source_span(), token("Envelope", 30).source_span());
    let secret = destination
        .type_references
        .type_reference_handles(*arguments)[0];
    let TypeReferenceNode::Named(name) = destination.type_references.type_reference(secret) else {
        panic!("exact private payload");
    };
    assert_eq!(name.as_str(&destination), "Secret");
    assert_eq!(name.source_span(), token("Secret", 40).source_span());
    assert!(
        destination.type_references.generic_nodes().is_empty(),
        "inert origins are not new synthesis work"
    );
}

#[test]
fn syntax_copy_preserves_generic_instance_origin() {
    let mut source = SyntaxTrees::new(Default::default());
    let argument = source
        .type_references
        .insert(TypeReferenceNode::Named(Identifier::generated("Message")));
    let arguments = source
        .type_references
        .insert_type_reference_handles([argument]);
    let origin = source.type_references.insert(TypeReferenceNode::Generic {
        base_name: Identifier::generated("Carrier"),
        lifetime_arguments: Vec::new(),
        arguments,
    });
    source.push_root_item(Item::Data(DataDefinition {
        access_policy: None,
        name: Identifier::generated("irrelevant synthetic name"),
        is_public: false,
        supply_mode: language_core::DataSupplyMode::CheckedShape,
        lifetime_parameters: Vec::new(),
        type_parameters: HandleSpan::empty(),
        conformance_bounds: Vec::new(),
        generic_instance: Some(origin),
        properties: Default::default(),
        quotient: None,
        requires_facts: HandleSpan::empty(),
        members: HandleSpan::empty(),
    }));

    let mut copied = SyntaxTrees::new(Default::default());
    copied.extend_from(&source);
    let Item::Data(data) = copied.root_items().next().expect("copied data") else {
        panic!("copied root must remain data");
    };
    let origin = data.generic_instance.expect("copied generic origin");
    assert!(data.conformance_bounds.is_empty());
    assert!(matches!(
        copied.type_references.type_reference(origin),
        TypeReferenceNode::Generic { base_name, .. } if base_name.as_str(&copied) == "Carrier"
    ));
}

#[test]
fn syntax_trees_extend_from_preserves_trait_and_data_visibility() {
    let mut file = SyntaxTrees::new(Default::default());
    file.push_root_item(Item::Trait(TraitDefinition {
        is_boundary: false,
        is_public: true,
        name: Identifier::generated("PublicTrait"),
        lifetime_parameters: Vec::new(),
        type_parameters: HandleSpan::empty(),
        conformance_bounds: Vec::new(),
        parents: HandleSpan::empty(),
        requires: HandleSpan::empty(),
        machines: HandleSpan::empty(),
        fields: HandleSpan::empty(),
        requires_facts: HandleSpan::empty(),
        refines: None,
        refinement_clauses: Vec::new(),
    }));
    file.push_root_item(Item::Data(DataDefinition {
        access_policy: None,
        name: Identifier::generated("PublicData"),
        is_public: true,
        members: HandleSpan::empty(),
        supply_mode: language_core::DataSupplyMode::CheckedShape,
        lifetime_parameters: Vec::new(),
        type_parameters: arena::HandleSpan::empty(),
        conformance_bounds: Vec::new(),
        generic_instance: None,
        properties: Default::default(),
        quotient: None,
        requires_facts: arena::HandleSpan::empty(),
    }));

    let mut assembled = SyntaxTrees::new(Default::default());
    assembled.extend_from(&file);

    let mut roots = assembled.root_items();
    let Item::Trait(trait_definition) = roots.next().expect("trait root") else {
        panic!("expected trait root item");
    };
    let Item::Data(data_definition) = roots.next().expect("data root") else {
        panic!("expected data root item");
    };
    assert!(trait_definition.is_public);
    assert!(data_definition.is_public);
}

#[test]
fn syntax_trees_extend_from_preserves_root_payload_handles() {
    let mut file = SyntaxTrees::new(Default::default());
    let suspends_keyword_source_span = SourceSpan::new(Default::default(), Span::new(10, 18));
    let blocks_keyword_source_span = SourceSpan::new(Default::default(), Span::new(20, 26));
    let return_type = file
        .type_references
        .insert(TypeReferenceNode::Named(Identifier::generated("i32")));
    let state = file.items.insert_state(&State {
        assembly_target_requirement: Default::default(),
        name: Identifier::generated("entry"),
        parameters: HandleSpan::empty(),
        return_type,
        contracts: HandleSpan::empty(),
        statements: HandleSpan::empty(),
    });
    let state = file.items.append_state_handle(state);
    file.push_root_item(Item::Machine(Machine {
        nested_machines: HandleSpan::empty(),
        name: Identifier::generated("main"),
        generic_data_template: Default::default(),
        default_body_trait: Default::default(),
        attached_data: None,
        spelling: None,
        is_public: true,
        boundary: false,
        bodyless: true,
        lifetime_parameters: Vec::new(),
        type_parameters: HandleSpan::empty(),
        satisfies: HandleSpan::empty(),
        conformance_bounds: Vec::new(),
        terminates_guarantee: false,
        ranking_subjects: HandleSpan::empty(),
        ranking_view: HandleSpan::empty(),
        ranking_view_arguments: HandleSpan::empty(),
        ranking_range: crate::expression::ExpressionHandle::invalid(),
        service_reach_is_installation_bound: false,
        service_reach_keyword_source_spans: Vec::new(),
        service_reaches: HandleSpan::empty(),
        invokes: HandleSpan::empty(),
        suspends_keyword_source_spans: vec![suspends_keyword_source_span],
        blocks_keyword_source_spans: vec![blocks_keyword_source_span],
        suspends: true,
        blocks: true,
        suspend_modality: language_core::OperationalModality::May,
        block_modality: language_core::OperationalModality::May,
        admitted_same_stack_bytes: 0,
        declares_no_crash_route: false,
        contracts: HandleSpan::empty(),
        states: HandleSpan::from_parts(state, 1),
    }));

    let mut assembled = SyntaxTrees::new(Default::default());
    assembled.extend_from(&file);

    let Item::Machine(machine) = assembled.root_items().next().expect("machine root") else {
        panic!("expected machine root item");
    };
    assert!(machine.is_public, "syntax assembly must retain visibility");
    assert_eq!(
        machine.suspends_keyword_source_spans,
        [suspends_keyword_source_span]
    );
    assert_eq!(
        machine.blocks_keyword_source_spans,
        [blocks_keyword_source_span]
    );
    let state_handle = assembled
        .items
        .state_handles(machine.states)
        .first()
        .copied()
        .expect("entry state handle");
    let state = assembled.items.state(state_handle);
    assert_eq!(state.name.as_str(&assembled), "entry");
    assert!(state.return_type.is_valid());
}

#[test]
fn syntax_signature_copy_preserves_operational_keyword_sources() {
    let mut source = SyntaxTrees::new(Default::default());
    let suspends_keyword_source_span = SourceSpan::new(Default::default(), Span::new(30, 38));
    let blocks_keyword_source_span = SourceSpan::new(Default::default(), Span::new(40, 46));
    let signature = source.items.insert_state_signature(&StateSignature {
        name: Identifier::generated("wait"),
        spelling: None,
        lifetime_parameters: Vec::new(),
        type_parameters: HandleSpan::empty(),
        conformance_bounds: Vec::new(),
        parameters: HandleSpan::empty(),
        native_callback_parameters: Vec::new(),
        return_type: TypeReferenceHandle::invalid(),
        service_reach_is_installation_bound: false,
        service_reach_keyword_source_spans: Vec::new(),
        service_reaches: HandleSpan::empty(),
        invokes: HandleSpan::empty(),
        suspends_keyword_source_spans: vec![suspends_keyword_source_span],
        blocks_keyword_source_spans: vec![blocks_keyword_source_span],
        suspends: true,
        blocks: true,
        suspend_modality: language_core::OperationalModality::May,
        block_modality: language_core::OperationalModality::May,
        admitted_same_stack_bytes: 0,
        contracts: HandleSpan::empty(),
        default_body: Some(Default::default()),
        terminates_guarantee: false,
        contract_axes: language_core::CallableContractAxes::OPEN,
    });

    let mut copied_trees = SyntaxTrees::new(Default::default());
    let copied =
        copied_trees.copy_state_signature_from(&source, source.items.state_signature(signature));

    assert_eq!(
        copied.suspends_keyword_source_spans,
        [suspends_keyword_source_span]
    );
    assert_eq!(
        copied.blocks_keyword_source_spans,
        [blocks_keyword_source_span]
    );
    assert!(copied.suspends);
    assert!(copied.blocks);
}

#[test]
fn syntax_trees_extend_from_preserves_statement_call_arguments() {
    let mut file = SyntaxTrees::new(Default::default());
    let argument = file
        .expressions
        .insert(crate::expression::ExpressionNode::Integer(
            IntegerLiteral::from_value(0),
        ));
    let argument = file.expressions.append_expression_handle(argument);
    let self_name = file
        .expressions
        .append_identifier_path_member(Identifier::generated("self"));
    let self_value = file.expressions.insert(ExpressionNode::Name {
        members: HandleSpan::from_parts(self_name, 1),
        application: None,
    });
    let callee = file.expressions.insert_member_expression(
        TableMemberExpression {
            receiver: self_value,
            access_source_span: Default::default(),
            qualifier: None,
            member: Identifier::generated("take_non_negative"),
            position: None,
            case_variant: None,
        },
        Default::default(),
    );
    let proof = file
        .expressions
        .append_identifier_path_member(Identifier::generated("non_negative"));
    let expression = file
        .expressions
        .insert(ExpressionNode::Call(std::sync::Arc::new(
            TableCallExpression {
                callee,
                target_is_static: false,
                is_runtime_invoke: false,
                receiver: self_value,
                target: Identifier::generated("take_non_negative"),
                lifetime_arguments: std::sync::Arc::from([]),
                machine_arguments: std::sync::Arc::from([]),
                arguments: HandleSpan::from_parts(argument, 1),
                evidence_arguments: HandleSpan::from_parts(proof, 1),
                operational_acknowledgement: Default::default(),
            },
        )));
    let call = file.statements.insert(StatementNode::Call(TableCall {
        expression,
        discards_result: false,
    }));
    let call = file.items.append_statement_handle(call);
    let state = file.items.insert_state(&State {
        assembly_target_requirement: Default::default(),
        name: Identifier::generated("entry"),
        parameters: HandleSpan::empty(),
        return_type: TypeReferenceHandle::invalid(),
        contracts: HandleSpan::empty(),
        statements: HandleSpan::from_parts(call, 1),
    });
    let state = file.items.append_state_handle(state);
    file.push_root_item(Item::Machine(single_state_machine(state)));

    let (assembled, statement_handle) = assembled_first_statement(&file, "call statement");
    let StatementNode::Call(call) = assembled.statements.statement(statement_handle) else {
        panic!("expected call statement");
    };
    let call = call.call(&assembled);
    let [evidence] = assembled
        .expressions
        .evidence_arguments(call.evidence_arguments)
    else {
        panic!("one evidence argument")
    };
    assert_eq!(evidence.as_str(&assembled), "non_negative");
    assert_eq!(
        assembled.display_expression_name(call.callee),
        "self.take_non_negative"
    );
    assert_eq!(
        assembled
            .expressions
            .expression_handles(call.arguments)
            .len(),
        1
    );
}

#[test]
fn syntax_trees_extend_from_preserves_nested_expression_argument_spans() {
    let mut file = SyntaxTrees::new(Default::default());
    let target_name = file
        .expressions
        .append_identifier_path_member(Identifier::generated("xp"));
    let target = file.expressions.insert(ExpressionNode::Name {
        members: HandleSpan::from_parts(target_name, 1),
        application: None,
    });

    let player_name = file
        .expressions
        .append_identifier_path_member(Identifier::generated("player"));
    let player = file.expressions.insert(ExpressionNode::Name {
        members: HandleSpan::from_parts(player_name, 1),
        application: None,
    });
    let player_level = file.expressions.insert_member_expression(
        TableMemberExpression {
            access_source_span: SourceSpan::new(SourceId(7), Span::new(11, 15)),
            receiver: player,
            qualifier: None,
            member: Identifier::generated("level"),
            position: None,
            case_variant: None,
        },
        Default::default(),
    );

    let nested_arguments = file.expressions.insert_expression_handles([player_level]);
    let nested_callee = file.expressions.insert_member_expression(
        TableMemberExpression {
            receiver: player,
            access_source_span: Default::default(),
            qualifier: None,
            member: Identifier::generated("xp_required"),
            position: None,
            case_variant: None,
        },
        Default::default(),
    );
    let nested_call = file
        .expressions
        .insert(ExpressionNode::Call(std::sync::Arc::new(
            TableCallExpression {
                callee: nested_callee,
                target_is_static: false,
                is_runtime_invoke: false,
                receiver: player,
                target: Identifier::generated("xp_required"),
                lifetime_arguments: std::sync::Arc::from([]),
                machine_arguments: std::sync::Arc::from([]),
                arguments: nested_arguments,
                evidence_arguments: Default::default(),
                operational_acknowledgement: Default::default(),
            },
        )));

    let zero = file
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(0)));
    let max_arguments = file
        .expressions
        .insert_expression_handles([zero, nested_call]);
    let max_name = file
        .expressions
        .append_identifier_path_member(Identifier::generated("max"));
    let max_callee = file.expressions.insert(ExpressionNode::Name {
        members: HandleSpan::from_parts(max_name, 1),
        application: None,
    });
    let max_call = file
        .expressions
        .insert(ExpressionNode::Call(std::sync::Arc::new(
            TableCallExpression {
                callee: max_callee,
                target_is_static: false,
                is_runtime_invoke: false,
                receiver: ExpressionHandle::invalid(),
                target: Identifier::generated("max"),
                lifetime_arguments: std::sync::Arc::from([]),
                machine_arguments: std::sync::Arc::from([]),
                arguments: max_arguments,
                evidence_arguments: Default::default(),
                operational_acknowledgement: Default::default(),
            },
        )));

    let statement = file
        .statements
        .insert(StatementNode::Assignment(TableAssignment {
            target,
            value: max_call,
        }));
    let statement = file.items.append_statement_handle(statement);
    let state = file.items.insert_state(&State {
        assembly_target_requirement: Default::default(),
        name: Identifier::generated("entry"),
        parameters: HandleSpan::empty(),
        return_type: TypeReferenceHandle::invalid(),
        contracts: HandleSpan::empty(),
        statements: HandleSpan::from_parts(statement, 1),
    });
    let state = file.items.append_state_handle(state);
    file.push_root_item(Item::Machine(single_state_machine(state)));

    let (assembled, statement_handle) = assembled_first_statement(&file, "assignment statement");
    let StatementNode::Assignment(assignment) = assembled.statements.statement(statement_handle)
    else {
        panic!("expected assignment statement");
    };

    assert_eq!(
        assembled.display_expression_name(assignment.value),
        "max(0, player.xp_required(player.level))"
    );
}

#[test]
fn retained_name_pages_survive_clone_copy_and_owner_retirement() {
    use source_text::{SourceId, SourceSpan, Span};
    let source = source_files::SlabStr::from("first second");
    let mut original = SyntaxTrees::new(SourceId(1));
    let page = original.text.retain(source.clone());
    let first = Identifier::source_backed(page, SourceSpan::new(SourceId(1), Span::new(0, 5)));
    let original_name = original
        .expressions
        .append_identifier_path_member(first.clone());
    let original_expression = original.expressions.insert(ExpressionNode::Name {
        members: HandleSpan::from_parts(original_name, 1),
        application: None,
    });
    let checkpoint = original.clone();
    assert_eq!(
        source.strong_count(),
        3,
        "one reference per forest, independent of name count"
    );
    let mut destination = SyntaxTrees::new(SourceId(1));
    let other_text = source_files::SlabStr::from("other");
    let other_page = destination.text.retain(other_text);
    let other_name =
        Identifier::source_backed(other_page, SourceSpan::new(SourceId(1), Span::new(0, 5)));
    let copied = destination.copy_expression_from(&original, original_expression);
    drop(original);
    drop(source);
    assert_eq!(first.as_str(&checkpoint), "first");
    assert_eq!(first.as_str(&destination), "first");
    assert_eq!(other_name.as_str(&destination), "other");
    assert_eq!(destination.display_expression_name(copied), "first");
    let generated = Identifier::new("generated", first.source_span());
    assert_eq!(
        generated.as_str(&destination),
        "generated",
        "authored coordinates do not define generated spelling"
    );
    drop(checkpoint);
    assert_eq!(destination.display_expression_name(copied), "first");
}

#[test]
fn contextual_syntax_equality_includes_detached_nodes_and_logical_name_text() {
    use source_text::{SourceId, SourceSpan, Span};
    fn forest(spelling: &str) -> SyntaxTrees {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let page = syntax.text.retain(source_files::SlabStr::from(spelling));
        syntax
            .expressions
            .append_identifier_path_member(Identifier::source_backed(
                page,
                SourceSpan::new(SourceId(1), Span::new(0, spelling.len())),
            ));
        syntax
    }
    let left = forest("same");
    let right = forest("same");
    assert_eq!(
        left, right,
        "independent owner identities do not change logical equality"
    );
    assert_ne!(
        left,
        forest("else"),
        "unreachable arena rows remain part of completion input"
    );
    let mut generated = SyntaxTrees::new(SourceId(1));
    generated
        .expressions
        .append_identifier_path_member(Identifier::generated("same"));
    assert_eq!(
        left, generated,
        "name equality retains its existing spelling-only contract"
    );
    let mut changed = right.clone();
    changed.expressions.insert(ExpressionNode::Boolean(true));
    assert_ne!(left, changed);
}

#[test]
fn constant_destination_debt_is_remapped_without_settling_or_refreshing_stale_inputs() {
    let mut source = SyntaxTrees::new(Default::default());
    let destination_type = source
        .type_references
        .insert(TypeReferenceNode::Named(Identifier::generated("i32")));
    let value = source
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(7)));
    let other = source.expressions.insert(ExpressionNode::Boolean(false));
    let name = Identifier::generated("PENDING");
    let obligation = crate::item::ConstDestinationObligation {
        declaration: name.source_span(),
        destination: destination_type,
        initializer: value,
    };
    let mut constant = crate::item::ConstDefinition::from(crate::item::ConstSyntax {
        name,
        type_reference: destination_type,
        initializer: value,
        ..Default::default()
    });
    constant.preparation_mut().pending_qualification = Some(obligation.clone());
    let mut destination = SyntaxTrees::new(Default::default());
    for _ in 0..8 {
        destination
            .expressions
            .insert(ExpressionNode::Boolean(true));
    }
    destination
        .type_references
        .insert(TypeReferenceNode::Named(Identifier::generated("u64")));
    let Item::Const(copied) = destination.copy_item_from(&source, &Item::Const(constant.clone()))
    else {
        panic!("copied constant");
    };
    assert_ne!(copied.value(), value);
    assert!(copied.preparation().qualification.is_none());
    let pending = copied
        .preparation()
        .pending_qualification
        .as_ref()
        .expect("pending destination retained");
    assert_eq!(pending.declaration, copied.name.source_span());
    assert_eq!(pending.destination, copied.type_reference);
    assert_eq!(pending.initializer, copied.value());

    let stale = crate::item::ConstDestinationObligation {
        initializer: other,
        ..obligation
    };
    constant.preparation_mut().pending_qualification = Some(stale.clone());
    let Item::Const(copied) = destination.copy_item_from(&source, &Item::Const(constant)) else {
        panic!("copied stale constant");
    };
    assert!(copied.preparation().qualification.is_none());
    let pending = copied
        .preparation()
        .pending_qualification
        .as_ref()
        .expect("stale debt cannot vanish");
    assert_eq!(pending, &stale);
    assert_ne!(pending.initializer, copied.value());
}

#[test]
fn copying_const_result_preserves_distinct_computation_and_materialized_value() {
    let mut source = SyntaxTrees::new(Default::default());
    let authored = source.expressions.insert(ExpressionNode::Boolean(true));
    let materialized = source.expressions.insert(ExpressionNode::Boolean(false));
    let argument = source
        .type_references
        .insert_named(Identifier::generated("result"));
    source.type_references.retain_const_argument_normalization(
        argument,
        Default::default(),
        Box::from(""),
        [],
        [],
    );
    source
        .type_references
        .retain_const_argument_expression(argument, authored);
    source
        .type_references
        .retain_const_argument_materialized_expression(argument, materialized);
    let mut copied = SyntaxTrees::new(Default::default());
    for _ in 0..8 {
        copied.expressions.insert(ExpressionNode::Boolean(true));
    }
    let argument = copied.copy_type_reference_handle(&source, argument);
    let normalization = copied
        .type_references
        .const_argument_normalization(argument)
        .unwrap();
    assert_ne!(normalization.authored_expression, authored);
    assert_ne!(normalization.materialized_expression, materialized);
    assert!(matches!(
        copied
            .expressions
            .expression(normalization.authored_expression),
        ExpressionNode::Boolean(true)
    ));
    assert!(matches!(
        copied
            .expressions
            .expression(normalization.materialized_expression),
        ExpressionNode::Boolean(false)
    ));
}

#[test]
fn reset_retain_capacity_recycles_syntax_trees_across_files() {
    let mut trees = SyntaxTrees::new(SourceId(1));
    trees.reserve_for_source_bytes(4096);
    let retained = trees.text.retain(source_files::SlabStr::from("first_name"));
    let first_expr = trees.expressions.insert(ExpressionNode::Boolean(true));
    trees
        .expressions
        .set_source_span(first_expr, SourceSpan::new(SourceId(1), Span::new(0, 4)));
    let _root = trees.push_root_item(Item::Package(PackageDeclaration {
        path: HandleSpan::empty(),
    }));
    let first_ident =
        Identifier::source_backed(retained, SourceSpan::new(SourceId(1), Span::new(0, 10)));
    assert_eq!(first_ident.as_str(&trees), "first_name");
    assert_eq!(trees.root_item_count(), 1);
    assert_eq!(trees.expressions.expression_count(), 1);

    trees.reset_retain_capacity_with_generation(SourceId(2), 5);
    assert_eq!(trees.source_id, SourceId(2));
    assert_eq!(trees.root_item_count(), 0);
    assert_eq!(trees.expressions.expression_count(), 0);
    assert!(!trees.expressions.contains_expression(first_expr));

    let next_retained = trees
        .text
        .retain(source_files::SlabStr::from("second_name"));
    let next_expr = trees.expressions.insert(ExpressionNode::Boolean(false));
    assert_eq!(next_expr.generation(), 5);
    assert_eq!(next_expr.arena_index(), 1);
    let next_ident = Identifier::source_backed(
        next_retained,
        SourceSpan::new(SourceId(2), Span::new(0, 11)),
    );
    assert_eq!(next_ident.as_str(&trees), "second_name");
}

#[test]
fn compact_identifier_and_float_spelling_roundtrip_all_variants_and_relocation() {
    use crate::{FloatSpelling, PageRelocation, SyntaxRelocate};
    use record_storage::{RecordLimits, decode, encode};

    assert_eq!(std::mem::size_of::<Identifier>(), 24);
    assert_eq!(std::mem::size_of::<FloatSpelling>(), 24);

    let mut owner = crate::SyntaxTextOwner::default();
    let source = owner.retain(source_files::SlabStr::from("alpha 3.14159"));
    let long_generated = "synthesized_identifier_longer_than_twenty_two_bytes";
    let wide_span = SourceSpan::new(SourceId(usize::MAX), Span::new(0, 5));

    let samples = vec![
        Identifier::default(),
        Identifier::generated(""),
        Identifier::generated("entry"),
        Identifier::generated(long_generated),
        Identifier::new("self", SourceSpan::new(SourceId(1), Span::new(0, 4))),
        Identifier::new(
            long_generated,
            SourceSpan::new(SourceId(1), Span::new(0, 5)),
        ),
        Identifier::source_backed(source, SourceSpan::new(SourceId(1), Span::new(0, 5))),
        Identifier::source_backed(source, wide_span),
    ];
    let float_samples = vec![
        FloatSpelling::source_backed(source, SourceSpan::new(SourceId(1), Span::new(6, 13))),
        FloatSpelling::generated("2.5f64"),
        FloatSpelling::new("-1.25", SourceSpan::new(SourceId(1), Span::new(6, 13))),
    ];

    let encoded = encode(
        &(owner.clone(), samples.clone(), float_samples.clone()),
        RecordLimits::default(),
    )
    .unwrap();
    let (decoded_owner, decoded_idents, decoded_floats): (
        crate::SyntaxTextOwner,
        Vec<Identifier>,
        Vec<FloatSpelling>,
    ) = decode(&encoded, RecordLimits::default()).unwrap();

    for (orig, dec) in samples.iter().zip(&decoded_idents) {
        assert_eq!(orig.as_str(&owner), dec.as_str(&decoded_owner));
        assert_eq!(orig.source_span(), dec.source_span());
    }
    for (orig, dec) in float_samples.iter().zip(&decoded_floats) {
        assert_eq!(orig.as_str(&owner), dec.as_str(&decoded_owner));
        assert!(orig.same_syntax(dec, &owner, &decoded_owner));
    }

    let mut relocated = Identifier::generated("entry");
    relocated.relocate(&PageRelocation {
        from_generation: 1,
        generation: 2,
        from_source: SourceId(0),
        source: SourceId(9),
    });
    assert_eq!(relocated.as_str(&owner), "entry");
    assert_eq!(relocated.source_span().source_id, SourceId(9));
}

#[test]
fn lazy_assembly_and_type_preparation_preserve_checkpoint_adopt_and_record_roundtrip() {
    use record_storage::{RecordLimits, decode, encode};

    let mut left = SyntaxTrees::new_with_generation(SourceId(1), 1);
    let checkpoint = left.append_checkpoint();
    let _asm = left
        .statements
        .insert_authored_assembly(crate::statement::AuthoredAssembly::default());
    assert!(left.statements.has_authored_assemblies());
    left.rewind_appended(checkpoint);
    assert!(!left.statements.has_authored_assemblies());

    let mut right = SyntaxTrees::new_with_generation(SourceId(2), 2);
    let ty = right
        .type_references
        .insert_named(Identifier::generated("Alias"));
    right.type_references.retain_alias_header_reference(ty);
    left.adopt_page(right);
    assert!(left.type_references.is_alias_header_reference(ty));

    let bytes = encode(&left, RecordLimits::default()).unwrap();
    let decoded: SyntaxTrees = decode(&bytes, RecordLimits::default()).unwrap();
    assert_eq!(decoded, left);
    assert!(decoded.type_references.is_alias_header_reference(ty));
    assert!(!decoded.statements.has_authored_assemblies());
}
