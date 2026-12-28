// Integration tests for `SyntaxTrees` page adoption, constant normalization custody, retained text, and contextual equality.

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
    file: SyntaxTrees,
    expect: &'static str,
) -> (SyntaxTrees, crate::statement::StatementHandle) {
    let mut assembled = SyntaxTrees::new(Default::default());
    assembled.adopt_page(file);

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
        assembly_verbatim: false,
        declares_no_crash_route: false,
        contracts: HandleSpan::empty(),
        states: HandleSpan::from_parts(state, 1),
    }
}

#[test]
fn constant_initializer_normalization_survives_record_roundtrip_clone_and_adopt() {
    let span = |start| SourceSpan::new(SourceId(3), Span::new(start, start + 4));
    let mut source = SyntaxTrees::new_with_generation(Default::default(), 2);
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
    source.push_root_item(constant);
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
    destination.adopt_page(source);
    let Item::Const(adopted) = destination.root_items().next().expect("adopted constant") else {
        panic!("adopted constant");
    };
    let receipt = adopted
        .preparation()
        .normalization
        .as_ref()
        .expect("retained normalization");
    assert_eq!(receipt.result_value, normalization.result_value);
    assert_eq!(receipt.selections, normalization.selections);
    assert_eq!(receipt.builtin_operators, normalization.builtin_operators);
    assert_eq!(adopted.value(), value);
    assert_eq!(receipt.authored_expression, authored_expression);
    assert_eq!(receipt.authored_expression, adopted.initializer);
    assert_ne!(receipt.authored_expression, adopted.value());
    assert!(
        destination
            .expressions
            .expression(adopted.value())
            .same_syntax(
                &ExpressionNode::Boolean(true),
                &destination.text,
                &destination.text
            )
    );
    assert_eq!(
        destination.expressions.source_span(adopted.value()),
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
    assert_eq!(unary.operand, operand);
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
}

#[test]
fn semantic_nan_declaration_survives_page_adoption_without_encoding() {
    use numeric_literals::{EvaluatedConstant, FloatFormat};
    for format in [FloatFormat::F32, FloatFormat::F64] {
        let mut source = SyntaxTrees::new_with_generation(Default::default(), 2);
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
        source.push_root_item(Item::Const(definition));
        let mut destination = SyntaxTrees::new(Default::default());
        destination.adopt_page(source);
        let Item::Const(adopted) = destination.root_items().next().expect("adopted constant")
        else {
            panic!("adopted constant");
        };
        assert!(
            destination
                .expressions
                .expression(adopted.value())
                .same_syntax(
                    &ExpressionNode::UndeterminedNaN(format),
                    &destination.text,
                    &destination.text
                )
        );
        let receipt = adopted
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
fn constant_argument_origin_survives_page_adoption() {
    let span = |source_id, start| SourceSpan::new(SourceId(source_id), Span::new(start, start + 4));
    let origin = crate::types::ConstArgumentOrigin {
        reference: span(1, 40),
        declaration: span(2, 12),
        initializer: span(2, 24),
        evaluated_value: "integer3:u641:2".to_owned().into(),
    };
    let mut source = SyntaxTrees::new_with_generation(Default::default(), 2);
    let second = crate::types::ConstArgumentOrigin {
        reference: span(1, 48),
        ..origin.clone()
    };
    let origins = [origin.clone(), second];
    let operators = [span(1, 44), span(1, 52)];
    let result_encoding = "integer3:u641:4";
    let authored = source.expressions.insert(ExpressionNode::Boolean(true));
    let materialized = source.expressions.insert(ExpressionNode::Boolean(false));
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
    source
        .type_references
        .retain_const_argument_expression(argument, authored);
    source
        .type_references
        .retain_const_argument_materialized_expression(argument, materialized);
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

    let mut destination = SyntaxTrees::new(Default::default());
    for _ in 0..16 {
        destination.type_references.insert_unit();
    }
    destination.adopt_page(source);
    let adopted_application = destination
        .type_references
        .generic_application_origin(instance);
    assert_eq!(adopted_application, application);
    let Item::Data(data) = destination.root_items().next().expect("adopted data") else {
        panic!("adopted data");
    };
    let TypeReferenceNode::Generic { arguments, .. } = destination
        .type_references
        .type_reference(data.generic_instance.expect("instance application"))
    else {
        panic!("adopted application");
    };
    let adopted_argument = destination
        .type_references
        .type_reference_handles(*arguments)[0];
    assert_eq!(adopted_argument, argument);
    let adopted_normalization = destination
        .type_references
        .const_argument_normalization(adopted_argument)
        .expect("adopted normalization");
    assert_eq!(
        adopted_normalization.canonical_result_encoding.as_ref(),
        result_encoding
    );
    assert_eq!(adopted_normalization.authored_expression, authored);
    assert_eq!(adopted_normalization.materialized_expression, materialized);
    assert!(matches!(
        destination
            .expressions
            .expression(adopted_normalization.authored_expression),
        ExpressionNode::Boolean(true)
    ));
    assert!(matches!(
        destination
            .expressions
            .expression(adopted_normalization.materialized_expression),
        ExpressionNode::Boolean(false)
    ));
    assert_eq!(
        destination
            .type_references
            .const_argument_builtin_operators(adopted_normalization.builtin_operators),
        &operators
    );
    assert_eq!(
        destination
            .type_references
            .const_argument_origins(adopted_normalization.selections),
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
fn nested_generic_origins_preserve_occurrence_tokens_through_page_adoption() {
    let token = |name: &str, start| {
        Identifier::new(
            name,
            SourceSpan::new(Default::default(), Span::new(start, start + name.len())),
        )
    };
    let mut source = SyntaxTrees::new_with_generation(Default::default(), 2);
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
    destination.adopt_page(source);
    let application = destination
        .type_references
        .generic_application_origin(outer);
    let TypeReferenceNode::Generic {
        base_name,
        arguments,
        ..
    } = destination.type_references.type_reference(application)
    else {
        panic!("outer application");
    };
    assert_eq!(base_name.source_span(), token("Envelope", 20).source_span());
    let adopted_inner = destination
        .type_references
        .type_reference_handles(*arguments)[0];
    let application = destination
        .type_references
        .generic_application_origin(adopted_inner);
    let TypeReferenceNode::Generic {
        base_name,
        arguments,
        ..
    } = destination.type_references.type_reference(application)
    else {
        panic!("inner application");
    };
    assert_eq!(base_name.source_span(), token("Envelope", 30).source_span());
    let adopted_secret = destination
        .type_references
        .type_reference_handles(*arguments)[0];
    let TypeReferenceNode::Named(name) = destination.type_references.type_reference(adopted_secret)
    else {
        panic!("exact private payload");
    };
    assert_eq!(name.as_str(&destination), "Secret");
    assert_eq!(name.source_span(), token("Secret", 40).source_span());
}

#[test]
fn syntax_page_adoption_preserves_generic_instance_origin() {
    let mut source = SyntaxTrees::new_with_generation(Default::default(), 2);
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

    let mut adopted = SyntaxTrees::new(Default::default());
    adopted.adopt_page(source);
    let Item::Data(data) = adopted.root_items().next().expect("adopted data") else {
        panic!("adopted root must remain data");
    };
    let origin = data.generic_instance.expect("adopted generic origin");
    assert!(data.conformance_bounds.is_empty());
    assert!(matches!(
        adopted.type_references.type_reference(origin),
        TypeReferenceNode::Generic { base_name, .. } if base_name.as_str(&adopted) == "Carrier"
    ));
}

#[test]
fn syntax_trees_adopt_page_preserves_trait_and_data_visibility() {
    let mut file = SyntaxTrees::new_with_generation(Default::default(), 2);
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
    assembled.adopt_page(file);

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
fn syntax_trees_adopt_page_preserves_root_payload_handles() {
    let mut file = SyntaxTrees::new_with_generation(Default::default(), 2);
    let suspends_keyword_source_span = SourceSpan::new(Default::default(), Span::new(10, 18));
    let blocks_keyword_source_span = SourceSpan::new(Default::default(), Span::new(20, 26));
    let return_type = file
        .type_references
        .insert(TypeReferenceNode::Named(Identifier::generated("i32")));
    let state = file.items.insert_state(&State {
        assembly_target_requirement: Default::default(),
        assembly_verbatim: false,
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
        assembly_verbatim: false,
        declares_no_crash_route: false,
        contracts: HandleSpan::empty(),
        states: HandleSpan::from_parts(state, 1),
    }));

    let mut assembled = SyntaxTrees::new(Default::default());
    assembled.adopt_page(file);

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
fn syntax_signature_preserves_operational_keyword_sources_through_page_adoption() {
    let mut source = SyntaxTrees::new_with_generation(Default::default(), 2);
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

    let mut adopted_trees = SyntaxTrees::new(Default::default());
    adopted_trees.adopt_page(source);
    let adopted = adopted_trees.items.state_signature(signature);

    assert_eq!(
        adopted.suspends_keyword_source_spans,
        [suspends_keyword_source_span]
    );
    assert_eq!(
        adopted.blocks_keyword_source_spans,
        [blocks_keyword_source_span]
    );
    assert!(adopted.suspends);
    assert!(adopted.blocks);
}

#[test]
fn syntax_trees_adopt_page_preserves_statement_call_arguments() {
    let mut file = SyntaxTrees::new_with_generation(Default::default(), 2);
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
        assembly_verbatim: false,
        name: Identifier::generated("entry"),
        parameters: HandleSpan::empty(),
        return_type: TypeReferenceHandle::invalid(),
        contracts: HandleSpan::empty(),
        statements: HandleSpan::from_parts(call, 1),
    });
    let state = file.items.append_state_handle(state);
    file.push_root_item(Item::Machine(single_state_machine(state)));

    let (assembled, statement_handle) = assembled_first_statement(file, "call statement");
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
fn syntax_trees_adopt_page_preserves_nested_expression_argument_spans() {
    let mut file = SyntaxTrees::new_with_generation(Default::default(), 2);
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
        assembly_verbatim: false,
        name: Identifier::generated("entry"),
        parameters: HandleSpan::empty(),
        return_type: TypeReferenceHandle::invalid(),
        contracts: HandleSpan::empty(),
        statements: HandleSpan::from_parts(statement, 1),
    });
    let state = file.items.append_state_handle(state);
    file.push_root_item(Item::Machine(single_state_machine(state)));

    let (assembled, statement_handle) = assembled_first_statement(file, "assignment statement");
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
fn retained_name_pages_survive_clone_page_adoption_and_owner_retirement() {
    use source_text::{SourceId, SourceSpan, Span};
    let source = source_files::SlabStr::from("first second");
    let mut original = SyntaxTrees::new_with_generation(SourceId(1), 2);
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
    destination.adopt_page(original);
    drop(source);
    assert_eq!(first.as_str(&checkpoint), "first");
    assert_eq!(first.as_str(&destination), "first");
    assert_eq!(other_name.as_str(&destination), "other");
    assert_eq!(
        destination.display_expression_name(original_expression),
        "first"
    );
    let generated = Identifier::new("generated", first.source_span());
    assert_eq!(
        generated.as_str(&destination),
        "generated",
        "authored coordinates do not define generated spelling"
    );
    drop(checkpoint);
    assert_eq!(
        destination.display_expression_name(original_expression),
        "first"
    );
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
fn empty_receiver_path_recognizes_invalid_and_empty_name_handles() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    assert!(syntax.has_empty_receiver_path(ExpressionHandle::invalid()));
    let empty_name = syntax.expressions.insert(ExpressionNode::Name {
        members: HandleSpan::empty(),
        application: None,
    });
    assert!(syntax.has_empty_receiver_path(empty_name));
    let member = syntax
        .expressions
        .append_identifier_path_member(Identifier::generated("self"));
    let non_empty_name = syntax.expressions.insert(ExpressionNode::Name {
        members: HandleSpan::from_parts(member, 1),
        application: None,
    });
    assert!(!syntax.has_empty_receiver_path(non_empty_name));
    let literal = syntax.expressions.insert(ExpressionNode::Boolean(true));
    assert!(!syntax.has_empty_receiver_path(literal));
}

#[test]
fn copy_nested_data_header_renames_shadowed_binders_and_lifetimes_in_place() {
    use crate::item::{GenericConformanceBound, TypeParameter, TypeParameterKind};
    use crate::types::FixedArrayLength;

    let mut syntax = SyntaxTrees::new(SourceId(1));
    let outer_type = syntax
        .type_references
        .insert_named(Identifier::generated("T"));
    let ref_type = syntax.type_references.insert_reference_with_lifetime(
        outer_type,
        language_core::ReferenceAccess::Shared,
        Some(Identifier::generated("a")),
    );
    let array_type = syntax.type_references.insert_fixed_array(
        ref_type,
        FixedArrayLength::ConstParameter(Identifier::generated("N")),
    );
    let unchanged_type = syntax
        .type_references
        .insert_named(Identifier::generated("u64"));
    let param_array = syntax.items.append_type_parameter(TypeParameter {
        name: Identifier::generated("Values"),
        kind: TypeParameterKind::Const {
            type_reference: array_type,
        },
        bounds: Default::default(),
    });
    let param_plain = syntax.items.append_type_parameter(TypeParameter {
        name: Identifier::generated("Count"),
        kind: TypeParameterKind::Const {
            type_reference: unchanged_type,
        },
        bounds: Default::default(),
    });
    let mut parameters = HandleSpan::empty();
    parameters.push_contiguous(param_array);
    parameters.push_contiguous(param_plain);

    let bound_args = syntax
        .type_references
        .insert_type_reference_handles([outer_type]);
    let bounds = vec![GenericConformanceBound {
        binder: Identifier::generated("T"),
        trait_name: Identifier::generated("Trait"),
        lifetime_arguments: vec![Identifier::generated("a")],
        arguments: bound_args,
    }];

    let (renamed_params, renamed_bounds) = syntax.copy_nested_data_header(
        parameters,
        &bounds,
        &[
            (Box::from("T"), Identifier::generated("Outer.T")),
            (Box::from("N"), Identifier::generated("Outer.N")),
        ],
        &[(Box::from("a"), Identifier::generated("Outer.a"))],
    );

    assert_eq!(renamed_params.len(), 2);
    let TypeParameterKind::Const {
        type_reference: renamed_array,
    } = renamed_params[0].kind
    else {
        panic!("expected const parameter");
    };
    assert_ne!(renamed_array, array_type);
    let TypeReferenceNode::FixedArray {
        element_type: renamed_ref,
        length: FixedArrayLength::Expression(renamed_length),
    } = syntax.type_references.type_reference(renamed_array)
    else {
        panic!("expected renamed fixed array");
    };
    assert_eq!(
        syntax
            .type_references
            .type_reference(*renamed_length)
            .as_named()
            .unwrap()
            .as_str(&syntax),
        "Outer.N"
    );
    let TypeReferenceNode::Reference {
        referee: renamed_inner,
        lifetime: Some(renamed_lifetime),
        ..
    } = syntax.type_references.type_reference(*renamed_ref)
    else {
        panic!("expected renamed reference");
    };
    assert_eq!(renamed_lifetime.as_str(&syntax), "Outer.a");
    assert_eq!(
        syntax
            .type_references
            .type_reference(*renamed_inner)
            .as_named()
            .unwrap()
            .as_str(&syntax),
        "Outer.T"
    );
    // Unchanged parameter keeps its exact handle (copy-on-change).
    let TypeParameterKind::Const {
        type_reference: kept_plain,
    } = renamed_params[1].kind
    else {
        panic!("expected unchanged const parameter");
    };
    assert_eq!(kept_plain, unchanged_type);

    assert_eq!(renamed_bounds.len(), 1);
    assert_eq!(renamed_bounds[0].binder.as_str(&syntax), "Outer.T");
    assert_eq!(
        renamed_bounds[0].lifetime_arguments[0].as_str(&syntax),
        "Outer.a"
    );
    let renamed_bound_arg = syntax
        .type_references
        .type_reference_handles(renamed_bounds[0].arguments)[0];
    assert_eq!(
        syntax
            .type_references
            .type_reference(renamed_bound_arg)
            .as_named()
            .unwrap()
            .as_str(&syntax),
        "Outer.T"
    );
    // Original enclosing type handle remains untouched.
    assert_eq!(
        syntax
            .type_references
            .type_reference(outer_type)
            .as_named()
            .unwrap()
            .as_str(&syntax),
        "T"
    );
}

#[test]
fn reset_retain_capacity_recycles_syntax_trees_across_files() {
    let mut trees = SyntaxTrees::new(SourceId(1));
    trees.reserve_for_source_bytes(4096);
    let retained = trees.text.retain(source_files::SlabStr::from("first_name"));
    let first_expression = trees.expressions.insert(ExpressionNode::Boolean(true));
    trees.expressions.set_source_span(
        first_expression,
        SourceSpan::new(SourceId(1), Span::new(0, 4)),
    );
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
    assert!(!trees.expressions.contains_expression(first_expression));

    let next_retained = trees
        .text
        .retain(source_files::SlabStr::from("second_name"));
    let next_expression = trees.expressions.insert(ExpressionNode::Boolean(false));
    assert_eq!(next_expression.generation(), 5);
    assert_eq!(next_expression.arena_index(), 1);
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
    let value_type = right
        .type_references
        .insert_named(Identifier::generated("Alias"));
    right
        .type_references
        .retain_alias_header_reference(value_type);
    left.adopt_page(right);
    assert!(left.type_references.is_alias_header_reference(value_type));

    let bytes = encode(&left, RecordLimits::default()).unwrap();
    let decoded: SyntaxTrees = decode(&bytes, RecordLimits::default()).unwrap();
    assert_eq!(decoded, left);
    assert!(
        decoded
            .type_references
            .is_alias_header_reference(value_type)
    );
    assert!(!decoded.statements.has_authored_assemblies());
}
