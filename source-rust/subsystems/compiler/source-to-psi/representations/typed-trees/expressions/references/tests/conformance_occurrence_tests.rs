use super::*;
use crate::source_state::static_applications::StaticConformanceSelection;
#[derive(Default)]
struct Sink(Vec<SymbolHandle>);
impl Extend<SymbolHandle> for Sink {
    fn extend<T: IntoIterator<Item = SymbolHandle>>(&mut self, iter: T) {
        self.0.extend(iter);
    }
}
impl TypedReferences for Sink {}

pub(crate) fn occurrence_call(
    program: &mut TypedTrees,
    owner: SymbolHandle,
) -> (ExpressionHandle, StaticMachineApplicationHandle) {
    let application = program.expression_table.retain_static_machine_application(
        Default::default(),
        Default::default(),
        &[],
    );
    let source = program
        .expression_table
        .static_machine_application_mut(application);
    source.lexical_owner = owner;
    source.conformance_selection = Some(Box::new(StaticConformanceSelection::default()));
    let expression = program
        .expression_table
        .insert(ExpressionNode::Call(Box::new(TableCallExpression {
            authored_operator: None,
            runtime_call: None,
            authored_call_selection: None,
            authored_call_binding: None,
            authored_machine_application: application,
            requirement_application: Default::default(),
            exact_coercion_target: Default::default(),
            receiver: Default::default(),
            target_symbol: Default::default(),
            static_machine_parameter: Default::default(),
            callback_result_relation: Default::default(),
            target: Default::default(),
            static_requirement_dispatch: None,
            machine_arguments: Box::new([]),
            quotient_operation: None,
            private_layout_operation: None,
            installed_interrupt_operation: None,
            layout_query: None,
            native_code_layout: None,
            build_selection: Default::default(),
            arguments: Default::default(),
            evidence_arguments: Box::new([]),
            operational_acknowledgement: Default::default(),
        })));
    (expression, application)
}

#[test]
fn product_inputs_follow_supplying_owners_in_arena_order() {
    use crate::declaration_selection::{
        BuildOperation, ProductDeclarationOperand, ProductDeclarationRequest, ProductOperandRole,
    };
    use crate::source_state::expression::BuildSelectionCall;
    use crate::source_state::product_operand::ProductOperandApplication;
    use symbols::{SymbolKind, SymbolNameRef};

    let mut symbols = crate::source_symbols::SymbolTableBuilder::default();
    let first = symbols.insert_root(SymbolKind::Machine, SymbolNameRef::Static("first"));
    let second = symbols.insert_root(SymbolKind::Machine, SymbolNameRef::Static("second"));
    let markers = ["retained", "from_first", "from_second", "wrong_role"]
        .map(|name| symbols.insert_root(SymbolKind::Data, SymbolNameRef::Static(name)));
    let mut program = TypedTrees {
        symbols: symbols.finish(),
        ..Default::default()
    };
    let instance =
        program
            .symbols
            .insert_generated_root_from(first, SymbolKind::Machine, "instance");
    let operand = ProductDeclarationOperand {
        path: "subject".into(),
        ..Default::default()
    };
    let request = ProductDeclarationRequest {
        source_span: Default::default(),
        operation: BuildOperation::ServiceAudit,
        operands: Box::new([operand.clone()]),
    };
    let selection = program
        .expression_table
        .insert_build_selection_call(BuildSelectionCall {
            request: BuildSelectionRequest::Declaration(std::sync::Arc::new(request)),
            operation: language_core::build_protocol::SelectionProtocolOperation::Prepare,
        });
    let expression = program
        .expression_table
        .insert(ExpressionNode::Call(Box::new(TableCallExpression {
            build_selection: selection,
            ..Default::default()
        })));
    let statements = program
        .statement_table
        .insert_statements([StatementNode::Expression(expression)]);
    let states = program
        .tables
        .machine_states
        .insert_many([crate::source_state::state::State {
            statement_nodes: statements,
            ..Default::default()
        }]);
    program.push_machine(Machine {
        symbol: first,
        states,
        ..Default::default()
    });
    program.push_machine(Machine {
        symbol: second,
        ..Default::default()
    });

    // The first row survives solely through retention. The two live rows
    // share the first machine's authored request but have different suppliers.
    for (ordinal, supplier, author, role) in [
        (0, first, second, ProductOperandRole::Provider),
        (2, second, instance, ProductOperandRole::BoundarySubject),
        (1, first, instance, ProductOperandRole::BoundarySubject),
        (3, second, instance, ProductOperandRole::Provider),
    ] {
        let supplying_application = program.expression_table.retain_static_machine_application(
            Default::default(),
            Default::default(),
            &[],
        );
        program
            .expression_table
            .static_machine_application_mut(supplying_application)
            .lexical_owner = supplier;
        let handle = program
            .product_operand_applications
            .insert(ProductOperandApplication {
                owner: author,
                role: Some(role),
                operand: operand.clone(),
                declaration: markers[ordinal],
                supplying_application,
                ..Default::default()
            });
        if ordinal == 0 {
            program.retain_dependency_product_application(handle);
        }
    }
    struct Visits {
        owner: SymbolHandle,
        markers: [SymbolHandle; 4],
        rows: Vec<(SymbolHandle, SymbolHandle)>,
    }
    impl Extend<SymbolHandle> for Visits {
        fn extend<T: IntoIterator<Item = SymbolHandle>>(&mut self, _: T) {}
    }
    impl TypedReferences for Visits {
        fn declaration(&mut self, owner: SymbolHandle) -> bool {
            self.owner = owner;
            true
        }
        fn declaration_description_dependency(&mut self, symbol: SymbolHandle) {
            if self.markers.contains(&symbol) {
                self.rows.push((self.owner, symbol));
            }
        }
    }
    let mut visits = Visits {
        owner: SymbolHandle::invalid(),
        markers,
        rows: Vec::new(),
    };
    visit_program(&program, &mut visits);
    assert_eq!(
        visits.rows,
        [
            (first, markers[0]),
            (first, markers[1]),
            (second, markers[2])
        ]
    );
}

#[test]
fn repeated_source_context_preparation_keeps_retained_body_rows_shared() {
    let mut symbols = crate::source_symbols::SymbolTableBuilder::default();
    let owner = symbols.insert_root(
        symbols::SymbolKind::Machine,
        symbols::SymbolNameRef::Static("owner"),
    );
    let mut program = TypedTrees {
        symbols: symbols.finish(),
        ..Default::default()
    };
    let (expression, application) = occurrence_call(&mut program, owner);
    let statements = program.statement_table.insert_statements([
        StatementNode::Call(Box::new(crate::source_state::statement::TableCall {
            authored_machine_application: application,
            ..Default::default()
        })),
        StatementNode::Expression(expression),
    ]);
    let states = program
        .tables
        .machine_states
        .insert_many([crate::source_state::state::State {
            statement_nodes: statements,
            ..Default::default()
        }]);
    program.push_machine(Machine {
        symbol: owner,
        states,
        ..Default::default()
    });
    program.retain_static_argument_contexts().unwrap();
    let retained = program.clone();
    program.retain_static_argument_contexts().unwrap();
    assert_eq!(program, retained);
    assert!(std::ptr::eq(
        program.expression_table.expression(expression),
        retained.expression_table.expression(expression)
    ));
    assert!(std::ptr::eq(
        program.statement_table.statement(statements.start()),
        retained.statement_table.statement(statements.start())
    ));
    assert!(std::ptr::eq(
        program
            .expression_table
            .static_machine_application(application),
        retained
            .expression_table
            .static_machine_application(application)
    ));
}

#[test]
fn named_type_operands_retain_their_application_and_original_scope() {
    let mut symbols = crate::source_symbols::SymbolTableBuilder::default();
    let root = symbols.insert_root(
        symbols::SymbolKind::Root,
        symbols::SymbolNameRef::Static("root"),
    );
    let children = symbols.insert_children(
        root,
        [
            (
                symbols::SymbolKind::Machine,
                symbols::SymbolNameRef::Static("owner"),
            ),
            (
                symbols::SymbolKind::Data,
                symbols::SymbolNameRef::Static("Ticket"),
            ),
            (
                symbols::SymbolKind::Local,
                symbols::SymbolNameRef::Static("value"),
            ),
        ],
    );
    let owner = children.handle_at(0);
    let ticket = children.handle_at(1);
    let value = children.handle_at(2);
    let mut program = TypedTrees {
        symbols: symbols.finish(),
        ..Default::default()
    };
    let (expression, _) = occurrence_call(&mut program, owner);
    let arguments = [ticket, value].map(|symbol| StaticMachineArgument {
        symbol,
        path: Box::new([crate::source_state::name::Identifier::generated(
            program.symbols.name(symbol),
        )]),
        ..Default::default()
    });
    let ExpressionNode::Call(call) = program.expression_table.expression_mut(expression) else {
        unreachable!();
    };
    call.machine_arguments = Box::new(arguments.clone());
    // The original occurrence has not been prepared; retain exactly its
    // authored tuple before asking the shared source-context owner.
    let application = program.expression_table.retain_static_machine_application(
        Default::default(),
        Default::default(),
        &arguments,
    );
    let ExpressionNode::Call(call) = program.expression_table.expression_mut(expression) else {
        unreachable!();
    };
    call.authored_machine_application = application;
    program
        .retain_call_static_argument_context(expression, owner)
        .unwrap();
    let call = program.expression_table.call_node(expression).unwrap();
    let retained = StaticArgumentCall::Expression(expression, call);
    let [selected, local] = retained.arguments(&program) else {
        unreachable!();
    };
    assert!(
        program
            .type_reference_table
            .contains_type_reference(selected.type_reference)
    );
    assert_eq!(
        program.type_reference_symbol(selected.type_reference),
        ticket
    );
    assert_eq!(
        program
            .type_reference_table
            .operand_lifetime_owner(selected.type_reference),
        owner
    );
    assert!(
        !local.type_reference.is_valid(),
        "a runtime value is not a type operand"
    );
    assert_eq!(
        call.machine_arguments.as_ref(),
        retained.arguments(&program)
    );
    let prepared = program.clone();
    program
        .retain_call_static_argument_context(expression, owner)
        .unwrap();
    assert_eq!(
        program, prepared,
        "revisiting the same call must reuse its prepared operands"
    );
}

#[test]
fn conformance_census_excludes_removed_same_owner_expression() {
    let mut program = TypedTrees::default();
    let owner = SymbolHandle::from_parts(1, 1);
    let (removed, application) = occurrence_call(&mut program, owner);
    let mut machine = Machine {
        symbol: owner,
        ..Default::default()
    };
    program.push_machine_owned_data(
        &mut machine,
        crate::source_state::machine::OwnedData {
            initial_value: removed,
            ..Default::default()
        },
    );
    machine.owned_data = Default::default();
    program.push_machine(machine);
    assert!(
        program
            .expression_table
            .iter_expressions()
            .any(|(h, _)| h == removed)
    );
    assert!(
        !program
            .live_conformance_occurrence_applications()
            .contains(&application)
    );
}

#[test]
fn conformance_census_keeps_uncalled_retained_body() {
    let mut program = TypedTrees::default();
    let owner = SymbolHandle::from_parts(1, 1);
    let (expression, application) = occurrence_call(&mut program, owner);
    let mut machine = Machine {
        symbol: owner,
        ..Default::default()
    };
    program.push_machine_owned_data(
        &mut machine,
        crate::source_state::machine::OwnedData {
            initial_value: expression,
            ..Default::default()
        },
    );
    program.push_machine(machine);
    assert_eq!(
        program.live_conformance_occurrence_applications(),
        vec![application]
    );
}

#[test]
fn conformance_census_keeps_non_machine_declaration_expression() {
    let mut program = TypedTrees::default();
    let owner = SymbolHandle::from_parts(1, 1);
    let (expression, application) = occurrence_call(&mut program, owner);
    program.push_const_declaration(crate::source_state::constant::ConstDeclaration {
        symbol: owner,
        authored_initializer: expression,
        ..Default::default()
    });
    assert_eq!(
        program.live_conformance_occurrence_applications(),
        vec![application]
    );
}

#[test]
fn cyclic_derived_occurrence_views_do_not_recurse_or_admit() {
    let mut program = TypedTrees::default();
    let a = program.expression_table.retain_static_machine_application(
        SymbolHandle::invalid(),
        Default::default(),
        &[],
    );
    let b = program.expression_table.retain_static_machine_application(
        SymbolHandle::invalid(),
        Default::default(),
        &[],
    );
    for (handle, next) in [(a, b), (b, a)] {
        program
            .expression_table
            .static_machine_application_mut(handle)
            .conformance_selection = Some(Box::new(StaticConformanceSelection {
            operand_ordinal: 0,
            application: Some(Box::new(
                crate::source_state::ClosedConformanceApplication {
                    callable_application: next,
                    ..Default::default()
                },
            )),
        }));
    }
    let mut sink = Sink::default();
    visit_static_machine_bindings(&program, &mut sink, a);
    assert!(sink.0.is_empty());
    assert_eq!(
        program
            .expression_table
            .static_machine_applications()
            .count(),
        2
    );
}
