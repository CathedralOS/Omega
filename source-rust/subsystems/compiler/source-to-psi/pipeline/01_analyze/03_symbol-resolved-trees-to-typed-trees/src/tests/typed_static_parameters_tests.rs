//! Typed static parameters and explicit requirement-binding contracts enforced
//! across Stage 02, Stage 03, and `typed-trees`.

use crate::qualified_operator_home_tests::{bundled_core_sources, packages, packages_diagnostic};
use crate::source_state::trait_definition::AppliedTraitScope;
use diagnostics::{RefusalKind, ResolutionRefusalKind, TypingRefusalKind};

#[test]
fn named_callable_requires_all_static_arguments_without_a_finite_family() {
    let source = "data Reader = machine() -> u32 reaches none;
         machine read<Storage, Element>() -> u32 { 1u32 }
         machine select_reader() -> Reader { read::<u64, u32> }";
    let resolved = crate::resolve_fixture(source);
    let typed = crate::lower_symbol_resolved_trees(&resolved).unwrap();
    let declaration = typed.realized_machine_named("read").unwrap().symbol;
    let owner = typed
        .realized_machine_named("select_reader")
        .unwrap()
        .symbol;
    let table = &typed.expression_table;
    let (application, _) = table
        .static_machine_applications()
        .find(|(_, row)| row.binding_declaration == declaration && row.lexical_owner == owner)
        .expect("closed reader selection");
    let arguments = table.static_machine_application_arguments(application);
    assert_eq!(arguments.len(), 2);
    assert_eq!(arguments[0].path[0].as_str(), "u64");
    assert_eq!(arguments[1].path[0].as_str(), "u32");

    let open = crate::resolve_fixture(&source.replace("read::<u64, u32>", "read::<u64>"));
    let error = crate::lower_symbol_resolved_trees(&open).expect_err("missing Element");
    assert_eq!(
        error.refusal_kind,
        Some(RefusalKind::Typing(
            TypingRefusalKind::RuntimeCallableInvalid
        ))
    );
    assert!(error.message.contains("every static argument closed"));
}

#[test]
fn named_callable_checks_the_family_after_the_closed_prefix() {
    let source = "data Reader = machine<Width: u32>() -> u32
             requires Width == 16 || Width == 32 reaches none;
         machine read<Storage, Width: u32>() -> u32 { Width }
         machine select_reader() -> Reader { read::<u64> }";
    let resolved = crate::resolve_fixture(source);
    crate::lower_symbol_resolved_trees(&resolved).unwrap();
    let restricted =
        crate::resolve_fixture(&source.replace("Storage, Width", "Storage, const Width"));
    let error =
        crate::lower_symbol_resolved_trees(&restricted).expect_err("runtime-capable family");
    assert_eq!(
        error.refusal_kind,
        Some(RefusalKind::Typing(
            TypingRefusalKind::RuntimeCallableInvalid
        ))
    );
    assert!(error.message.contains("`const`-only machine"));
}

#[test]
fn named_callable_counts_only_distinct_additional_evidence_binders() {
    use crate::source_state::{data::TypeParameterKind, machine::GenericConformanceBound};
    let resolved =
        crate::resolve_fixture("machine read<Storage>() {} machine provide<Policy>() {}");
    let typed = crate::lower_symbol_resolved_trees(&resolved).unwrap();
    let mut reader = typed.realized_machine_named("read").unwrap().clone();
    let provider = typed.realized_machine_named("provide").unwrap();
    let bound = |machine| {
        let parameter = typed.machine_type_parameters(machine).first().unwrap();
        GenericConformanceBound {
            binder: parameter.symbol,
            binder_name: parameter.name.clone(),
            trait_symbol: symbols::SymbolHandle::invalid(),
            trait_name: Default::default(),
            lifetime_arguments: Vec::new(),
            arguments: Vec::new(),
        }
    };
    reader.conformance_bounds = vec![bound(&reader), bound(provider), bound(provider)];
    let parameters = typed.machine_callable_parameters(&reader);
    assert_eq!(parameters.len(), 2);
    assert_eq!(
        typed.machine_callable_parameter_count(&reader),
        parameters.len()
    );
    assert_eq!(parameters[0].name.as_str(), "Storage");
    assert_eq!(parameters[1].name.as_str(), "Policy");
    assert!(matches!(
        parameters[1].kind,
        TypeParameterKind::Implementation
    ));
}

#[test]
fn pinned_call_lifetimes_keep_statement_and_expression_operands_in_order() {
    let resolved = crate::resolve_fixture(
        "machine consume<'storage, 'view, Value>() {}
         machine read<'storage, 'view, Value>() -> u32 { 1u32 }
         machine inspect<'input, 'output>() -> u32 {
             consume::<'output, 'input, u32>();
             read::<'input, 'output, u32>()
         }",
    );
    let typed = crate::lower_symbol_resolved_trees(&resolved).unwrap();
    let table = &typed.expression_table;
    let owner = typed.realized_machine_named("inspect").unwrap().symbol;
    for (name, arguments) in [
        ("consume", ["output", "input"]),
        ("read", ["input", "output"]),
    ] {
        let declaration = typed.realized_machine_named(name).unwrap().symbol;
        let (handle, application) = table
            .static_machine_applications()
            .find(|(_, row)| row.lifetime_binding_declaration == declaration)
            .unwrap();
        assert_eq!(application.lexical_owner, owner);
        assert_eq!(table.static_machine_application_arguments(handle).len(), 1);
        let bindings = table.static_machine_application_lifetimes(handle);
        assert_eq!(bindings.len(), 2);
        assert_eq!(bindings[0].parameter.as_str(), "storage");
        assert_eq!(bindings[1].parameter.as_str(), "view");
        assert_eq!(bindings[0].argument.as_str(), arguments[0]);
        assert_eq!(bindings[1].argument.as_str(), arguments[1]);
    }
}

#[test]
fn pinned_call_lifetimes_require_a_state_parent() {
    use crate::source_resolved::name::DiagnosticName;
    use crate::source_state::{TypedTrees, references::StaticArgumentCall, statement::TableCall};
    use symbols::{SymbolHandle, SymbolKind, SymbolNameRef};

    let mut symbols = crate::source_symbols::SymbolTableBuilder::default();
    let state = symbols.insert_root(SymbolKind::State, SymbolNameRef::Static("read"));
    let resolved = crate::source_resolved::SymbolResolvedTrees {
        symbols: symbols.finish(),
        ..Default::default()
    };
    let mut typed = TypedTrees::default();
    let call = TableCall {
        target_symbol: state,
        ..Default::default()
    };
    let error = crate::signatures::lexical_context::pin_call_lifetimes(
        Some(&resolved),
        &mut typed,
        SymbolHandle::invalid(),
        StaticArgumentCall::Statement(&call),
        &[DiagnosticName::generated_static("input")],
    )
    .expect_err("a state needs a declaring machine");
    assert!(error.message.contains("declared target"));
    assert_eq!(
        typed.expression_table.static_machine_applications().count(),
        0
    );
}

#[test]
fn pinned_call_lifetimes_refuse_invalid_targets_and_arity_before_retaining_operands() {
    use crate::signatures::lexical_context::pin_expression_lifetimes;
    use crate::source_resolved::name::DiagnosticName;
    use crate::source_state::expression::{
        ExpressionNode, StaticMachineArgument, TableCallExpression,
    };

    let resolved = crate::resolve_fixture("machine read<'storage, 'view, Value>() {}");
    let mut typed = crate::lower_symbol_resolved_trees(&resolved).unwrap();
    let declaration = typed.realized_machine_named("read").unwrap().symbol;
    let written = [DiagnosticName::generated_static("input")];
    let initial_count = typed.expression_table.static_machine_applications().count();
    for (target_symbol, reason) in [
        (symbols::SymbolHandle::invalid(), "declared target"),
        (declaration, "argument count"),
    ] {
        let call = TableCallExpression {
            target_symbol,
            machine_arguments: Box::new([StaticMachineArgument::default()]),
            ..Default::default()
        };
        let expression = typed
            .expression_table
            .insert(ExpressionNode::Call(Box::new(call)));
        let error = pin_expression_lifetimes(
            Some(&resolved),
            &mut typed,
            declaration,
            expression,
            &written,
        )
        .expect_err("invalid explicit lifetime group");
        assert_eq!(
            error.refusal_kind,
            Some(RefusalKind::Typing(
                TypingRefusalKind::InvalidLifetimeArgument
            ))
        );
        assert!(error.message.contains(reason));
        assert_eq!(
            typed.expression_table.static_machine_applications().count(),
            initial_count
        );
        assert!(
            !typed
                .expression_table
                .call_node(expression)
                .unwrap()
                .authored_machine_application
                .is_valid()
        );
    }
}

#[test]
fn nested_machine_bindings_keep_their_owners_across_deep_lexical_chains() {
    let resolved = crate::resolve_fixture(
        "machine outer<Source>() {
             machine prepare<Destination>() {
                 machine stage() {
                     machine encode<const Format: u32>() {
                         machine forward() {
                             machine publish<Policy>() {}
                         }
                     }
                 }
             }
         }",
    );
    let typed = crate::lower_symbol_resolved_trees(&resolved).unwrap();
    let declaration = |name: &str| {
        typed
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == name)
            .unwrap()
    };
    let declared = |name: &str| {
        typed
            .machine_type_parameters(declaration(name))
            .last()
            .unwrap()
            .symbol
    };
    let expected = [
        declared("outer"),
        declared("prepare"),
        declared("encode"),
        declared("publish"),
    ];
    let publish = declaration("publish");
    let parameters = typed.machine_type_parameters(publish);
    // Only machine headers contribute rows in this fixture. Each header
    // publishes one span with its inherited and local parameters together.
    let published_rows: usize = typed
        .machines()
        .iter()
        .map(|machine| machine.type_parameters.len())
        .sum();
    assert_eq!(typed.data_type_parameters.len(), published_rows);
    assert_eq!(parameters.len(), expected.len());
    for (parameter, symbol) in parameters.iter().zip(expected) {
        assert_eq!(parameter.symbol, symbol);
    }
    assert_eq!(parameters[0].name.as_str(), "Source");
    assert_eq!(parameters[1].name.as_str(), "Destination");
    assert_eq!(parameters[2].name.as_str(), "Format");
    assert_eq!(
        parameters[2],
        typed.machine_type_parameters(declaration("encode"))[2]
    );
    assert_eq!(parameters[3].name.as_str(), "Policy");
    let captured =
        crate::signatures::lexical_context::captured_arguments(Some(&resolved), publish.symbol, 0);
    assert_eq!(captured.len(), 3);
    for (argument, parameter) in captured.iter().zip(parameters) {
        assert_eq!(argument.symbol, parameter.symbol);
        assert_eq!(
            argument.path.as_ref(),
            std::slice::from_ref(&parameter.name)
        );
    }
    assert!(
        crate::signatures::lexical_context::captured_arguments(
            Some(&resolved),
            declaration("outer").symbol,
            0,
        )
        .is_empty()
    );
}

#[test]
fn nested_machine_bindings_precede_authored_arguments_exactly_once() {
    use crate::expressions::expression::lower_static_machine_argument;
    use crate::source_resolved::expression::{StaticMachineArgument, StaticSymbolApplication};
    use crate::source_resolved::name::DiagnosticName;

    let resolved = crate::resolve_fixture(
        "machine assemble<Environment>() {
             machine convert<Destination>() {}
             machine reset() {}
         }
         machine standalone() {}",
    );
    let mut typed = crate::lower_symbol_resolved_trees(&resolved).unwrap();
    let symbol = |name: &str| {
        typed
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == name)
            .unwrap()
            .symbol
    };
    let assemble = symbol("assemble");
    let convert = symbol("convert");
    let reset = symbol("reset");
    let standalone = symbol("standalone");
    let environment =
        typed.machine_type_parameters(typed.machine_by_symbol(assemble).unwrap())[0].symbol;
    let authored = StaticMachineArgument {
        path: Box::new([DiagnosticName::generated_static("u32")]),
        ..Default::default()
    };
    let direct = crate::signatures::lexical_context::call_arguments(
        Some(&resolved),
        &mut typed,
        assemble,
        None,
        convert,
        std::slice::from_ref(&authored),
        &[],
    )
    .unwrap();
    assert_eq!(direct.len(), 2);
    assert_eq!(direct[0].symbol, environment);
    assert_eq!(direct[1].path[0].as_str(), "u32");

    let applied = StaticMachineArgument {
        symbol: convert,
        application: Some(Box::new(StaticSymbolApplication {
            member: arena::Handle::invalid(),
            lifetime_arguments: Box::default(),
            arguments: Box::new([authored]),
        })),
        ..Default::default()
    };
    let selected =
        lower_static_machine_argument(Some(&resolved), &mut typed, None, &applied).unwrap();
    assert_eq!(selected.application.unwrap().arguments, direct);

    let nested = StaticMachineArgument {
        symbol: reset,
        ..Default::default()
    };
    let selected =
        lower_static_machine_argument(Some(&resolved), &mut typed, None, &nested).unwrap();
    let captured = selected.application.unwrap().arguments;
    assert_eq!(captured.len(), 1);
    assert_eq!(captured[0].symbol, environment);
    let bare = StaticMachineArgument {
        symbol: standalone,
        ..Default::default()
    };
    let selected = lower_static_machine_argument(Some(&resolved), &mut typed, None, &bare).unwrap();
    assert!(selected.application.is_none());
}

#[test]
fn trait_lifetime_slots_keep_repeated_and_reordered_binders() {
    let resolved = crate::resolve_fixture(
        "trait Lease<'left, 'right, 'view> {}
         Borrowed<'storage, 'access> satisfies Lease<'access, 'storage, 'access> {}
         trait Reads<'source, 'target> { machine read() reaches none; }
         machine inspect<'input, 'output>() satisfies Reads<'output, 'input>::read reaches none {}",
    );
    let typed = crate::lower_symbol_resolved_trees(&resolved).unwrap();
    let borrowed = typed
        .conformances()
        .iter()
        .find(|record| typed.symbols.name(record.symbol) == "Borrowed")
        .expect("named conformance");
    assert_eq!(borrowed.trait_lifetime_arguments, [1, 0, 1]);
    let inspect = typed
        .machines()
        .iter()
        .find(|machine| machine.name.as_str() == "inspect")
        .expect("machine with an exact requirement");
    let requirements = typed.machine_trait_conformances(inspect);
    assert_eq!(requirements.len(), 1);
    assert_eq!(requirements[0].trait_lifetime_arguments, [1, 0]);
}

#[test]
fn trait_lifetime_slots_refuse_an_unknown_later_binder() {
    let resolved = crate::resolve_fixture(
        "trait Lease<'left, 'right> {}
         Borrowed<'storage> satisfies Lease<'storage, 'missing> {}",
    );
    let error = crate::lower_symbol_resolved_trees(&resolved).expect_err("missing lifetime");
    assert_eq!(
        error.refusal_kind,
        Some(RefusalKind::Typing(
            TypingRefusalKind::InvalidLifetimeArgument
        ))
    );
    assert!(error.message.contains("Borrowed") && error.message.contains("missing"));
}

#[test]
fn trait_lifetime_slots_report_the_missing_machine_argument() {
    let source = "trait Reads<'source, 'target> { machine read() reaches none; }
                  machine inspect<'input>() satisfies Reads<'input, 'missing>::read reaches none {}";
    let resolved = crate::resolve_fixture(source);
    let error = crate::lower_symbol_resolved_trees(&resolved).expect_err("missing lifetime");
    assert_eq!(
        error.refusal_kind,
        Some(RefusalKind::Typing(
            TypingRefusalKind::InvalidLifetimeArgument
        ))
    );
    let span = error.source_span.expect("lifetime argument span").span;
    assert_eq!(&source[span.start..span.end], "missing");
}

#[test]
fn declared_conformer_cannot_be_more_visible_than_its_requirement() {
    let private_trait_public_conformer = r#"
        trait Secret {
            machine step(x: u64) -> u64 reaches none;
        }
        public machine exposed(x: u64) -> u64 satisfies Secret::step reaches none {
            x
        }
    "#;
    let error = packages_diagnostic(&[(31, "main.omg", private_trait_public_conformer)], &[])
        .expect_err("a public machine satisfying a private trait requirement must reject");
    assert_eq!(
        error.refusal_kind,
        Some(RefusalKind::Typing(
            TypingRefusalKind::MachineDeclarationInvalid
        )),
        "{error:?}"
    );
    assert!(
        error
            .message
            .contains("cannot declare `satisfies Secret` because `Secret` is private"),
        "{}",
        error.message
    );

    let private_conformer = private_trait_public_conformer.replace("public machine", "machine");
    packages(&[(31, "main.omg", &private_conformer)], &[])
        .expect("a private machine satisfying a private trait requirement is accepted");

    let public_trait_public_conformer =
        private_trait_public_conformer.replace("trait Secret", "public trait Secret");
    packages(&[(31, "main.omg", &public_trait_public_conformer)], &[])
        .expect("a public machine satisfying a public trait requirement is accepted");
}

#[test]
fn calling_vocabulary_and_named_implementation_argument_accept_const_policy() {
    let source = r#"
        public data BoundarySignature { tag: u8; }
        public data BoundaryPlanResult { tag: u8; }
        public trait CallingPolicy {
            machine plan(signature: BoundarySignature) -> BoundaryPlanResult reaches none;
        }
        public trait Calling<const Policy: CallingPolicy> {}
        public StandardC satisfies CallingPolicy {
            machine plan(signature: BoundarySignature) -> BoundaryPlanResult reaches none {
                BoundaryPlanResult { tag: signature.tag }
            }
        }
        public boundary trait ForeignApi: Calling<StandardC> {
            machine ping() reaches none;
        }
    "#;
    let typed = packages(&[(31, "calling.omg", source)], &[]).unwrap();
    let vocabularies =
        crate::source_state::calling_vocabulary::standard_calling_vocabularies(&typed);
    assert_eq!(
        vocabularies.len(),
        1,
        "Calling<const Policy: CallingPolicy> must be recognized as a calling vocabulary"
    );
    let (calling, policy) = vocabularies[0];
    assert_eq!(calling.name.as_str(), "Calling");
    assert_eq!(policy.name.as_str(), "CallingPolicy");

    let foreign = typed
        .traits()
        .iter()
        .find(|definition| definition.name.as_str() == "ForeignApi")
        .unwrap();
    let Some([parent]) = typed.trait_requirements(foreign).as_array() else {
        panic!("expected one Calling<StandardC> parent requirement");
    };
    let calling_scope = AppliedTraitScope::new(
        &typed,
        calling,
        crate::source_state::trait_definition::TraitApplicationArguments {
            lexical_owner: foreign.symbol,
            enclosing_data_applications: &[],
            arguments: typed
                .type_reference_table
                .type_reference_handles(parent.arguments),
            lifetimes: &parent.lifetime_arguments,
        },
    )
    .expect("Calling<StandardC> scope");
    let Some([policy_param]) = typed.trait_type_parameters(calling).as_array() else {
        panic!("expected one Policy parameter");
    };
    let selected = calling_scope
        .named_implementation_argument(&typed, policy_param.symbol)
        .expect("const Policy: CallingPolicy must resolve StandardC");
    assert_eq!(
        selected.conformance.alias.as_ref().unwrap().as_str(),
        "StandardC"
    );
}

#[test]
fn const_implementation_and_callable_info_parameters_resolve_on_data_and_traits() {
    use crate::source_state::data::TypeParameterKind;
    use crate::source_state::types::TypeReferenceNode;

    let files = bundled_core_sources();
    let app = r#"
        use {omega}/language/core/memory/layout.omg as layout;
        use {omega}/language/core/types/reflect.omg as reflect;

        public data Packet { value: u64; }
        public boundary trait Timer {
            machine tick() reaches none;
        }
        public PacketLayout satisfies |layout|::FixedLayout<Packet> {
            machine plan(
                schema: |layout|::Schema,
                target: |layout|::LayoutTarget
            ) -> |layout|::LayoutPlan reaches none {
                |layout|::layout_plan_place_private::<DirectSlot>(
                    |layout|::layout_plan_empty(),
                    8
                )
            }
        }
        public DirectSlot satisfies |layout|::PrivateCallbackSlot<
            Packet,
            PacketLayout,
            |reflect|::callable(Timer::tick)
        > {}
        public ForwardedSlot<const Req: |reflect|::CallableInfo> satisfies |layout|::PrivateCallbackSlot<
            Packet,
            PacketLayout,
            Req
        > {}
        public data CustomStorage<T, const Policy: |layout|::FixedLayout<T>> {
            tag: u8;
        }
        public data Holder {
            bundled: |layout|::LayoutStorage<Packet, PacketLayout>;
            custom: CustomStorage<Packet, PacketLayout>;
        }
        const BAD_CONST: u64 = 7u64;
    "#;

    let mut units = files
        .iter()
        .map(|(name, text)| (0, name.as_str(), text.as_str()))
        .collect::<Vec<_>>();
    units.push((31, "main.omg", app));
    let mut typed = packages(&units, &[])
        .expect("bundled LayoutStorage and PrivateCallbackSlot const parameters must type");

    // 1. Bundled `LayoutStorage<T, const Policy: FixedLayout<T>>` and custom
    //    `CustomStorage<T, const Policy: FixedLayout<T>>` both resolve cleanly.
    let holder = typed
        .data_definitions()
        .iter()
        .find(|data| data.name.as_str() == "Holder")
        .unwrap();
    let fields: Vec<_> = typed
        .data_member_fields(typed.data_members(holder))
        .collect();
    let bundled_args = typed
        .layout_storage_arguments(fields[0].type_reference)
        .expect("bundled LayoutStorage<Packet, PacketLayout> must be recognized");
    assert_eq!(
        typed.symbols.name(
            typed
                .type_reference_table
                .type_symbol(bundled_args.semantic_type)
        ),
        "Packet"
    );

    let custom_storage = typed
        .data_definitions()
        .iter()
        .find(|data| data.name.as_str() == "CustomStorage")
        .unwrap();
    let Some([_, policy_param]) = typed.data_type_parameters(custom_storage).as_array() else {
        panic!("expected two parameters on CustomStorage");
    };
    let TypeParameterKind::Const { type_reference } = policy_param.kind else {
        panic!("expected const Policy parameter");
    };
    let schema = typed
        .static_record_schema(type_reference, custom_storage.symbol)
        .expect("CustomStorage const Policy must resolve FixedLayout<T> schema");
    assert_eq!(schema.declaration.name.as_str(), "FixedLayout");

    let TypeReferenceNode::Generic { arguments, .. } = typed
        .type_reference_table
        .type_reference(fields[1].type_reference)
    else {
        panic!("expected CustomStorage generic application");
    };
    let [_, supplied_policy] = typed
        .type_reference_table
        .type_reference_handles(*arguments)
    else {
        panic!("expected two arguments to CustomStorage");
    };
    let TypeReferenceNode::Named { symbol, .. } =
        typed.type_reference_table.type_reference(*supplied_policy)
    else {
        panic!("expected PacketLayout argument");
    };
    assert_eq!(
        typed.symbols.get(*symbol).kind,
        symbols::SymbolKind::Conformance,
        "const FixedLayout<T> argument on data declaration must resolve to Conformance"
    );

    // 2. Bundled `PrivateCallbackSlot<T, const Layout: FixedLayout<T>, const Requirement: |reflect|::CallableInfo>`
    //    resolves end-to-end through `private_callback_slot_application`, verifying both
    //    `AppliedTraitScope::bound_scope` and `|reflect|::callable(Timer::tick)`.
    let direct_slot = typed
        .conformances()
        .iter()
        .find(|c| {
            c.alias
                .as_ref()
                .is_some_and(|name| name.as_str() == "DirectSlot")
        })
        .unwrap()
        .symbol;
    let plan_owner = typed
        .conformances()
        .iter()
        .find(|c| {
            c.alias
                .as_ref()
                .is_some_and(|name| name.as_str() == "PacketLayout")
        })
        .unwrap()
        .symbol;
    let place_argument = typed
        .expression_table
        .iter_backing_expressions()
        .find_map(|(_, expression)| {
            let crate::source_state::expression::ExpressionNode::Call(call) = expression else {
                return None;
            };
            call.private_layout_operation
                .as_ref()
                .filter(|request| request.selected_slot.symbol == direct_slot)
                .map(|request| request.selected_slot.clone())
        })
        .expect("layout_plan_place_private::<DirectSlot> private_layout_operation");
    let slot_app = typed
        .private_callback_slot_application(&place_argument, plan_owner, &[])
        .expect(
            "bundled PrivateCallbackSlot with const Layout and const CallableInfo must resolve",
        );
    assert_eq!(slot_app.application.declaration, direct_slot);
    assert!(
        slot_app.selection.requirement_identity.contains("Timer")
            && slot_app.selection.requirement_identity.contains("tick"),
        "{}",
        slot_app.selection.requirement_identity
    );

    // 3. Reject non-description arguments to `const Requirement: |reflect|::CallableInfo`.
    for bad_arg in ["Timer::tick", "u64", "7u64", "BAD_CONST"] {
        let bad_app = app.replace(
            "DirectSlot satisfies |layout|::PrivateCallbackSlot<\n            Packet,\n            PacketLayout,\n            |reflect|::callable(Timer::tick)\n        >",
            &format!(
                "DirectSlot satisfies |layout|::PrivateCallbackSlot<\n            Packet,\n            PacketLayout,\n            {bad_arg}\n        >"
            ),
        );
        let mut bad_units = files
            .iter()
            .map(|(name, text)| (0, name.as_str(), text.as_str()))
            .collect::<Vec<_>>();
        bad_units.push((31, "main.omg", &bad_app));
        let error = packages_diagnostic(&bad_units, &[])
            .expect_err(&format!("PrivateCallbackSlot with `{bad_arg}` must reject"));
        assert_eq!(
            error.refusal_kind,
            Some(RefusalKind::Resolution(
                ResolutionRefusalKind::NonCallableRequirementArgument
            )),
            "unexpected error for `{bad_arg}`: {error:?}"
        );
    }

    // 4. Reject forwarding a non-CallableInfo type parameter to `const Requirement: |reflect|::CallableInfo`.
    let bad_forward = app.replace(
        "ForwardedSlot<const Req: |reflect|::CallableInfo>",
        "ForwardedSlot<Req>",
    );
    let mut bad_units = files
        .iter()
        .map(|(name, text)| (0, name.as_str(), text.as_str()))
        .collect::<Vec<_>>();
    bad_units.push((31, "main.omg", &bad_forward));
    let error = packages_diagnostic(&bad_units, &[])
        .expect_err("forwarding a type parameter into const CallableInfo must reject");
    assert_eq!(
        error.refusal_kind,
        Some(RefusalKind::Resolution(
            ResolutionRefusalKind::NonCallableRequirementArgument
        )),
        "unexpected error for non-CallableInfo type parameter: {error:?}"
    );
}

#[test]
fn const_parameter_types_report_the_unresolved_name_in_the_declaring_file() {
    let handler = (31, "handler.omg", "public trait Handler { machine run(); }");
    let registrar = |bound: &str| {
        format!(
            "use handler.omg as h;
         boundary trait Registrar {{ machine install<const Selected: {bound}>() reaches none; }}"
        )
    };
    for bound in ["u64", "|h|::Handler", "|h|::Handler::run", "[u8; 2]"] {
        packages(&[(31, "main.omg", &registrar(bound)), handler], &[])
            .unwrap_or_else(|error| panic!("{bound}: {error}"));
    }
    for (bound, name) in [
        ("Missing", "Missing"),
        ("|h|::Other::run", "|h|::Other::run"),
        ("|absent|::Handler", "|absent|::Handler"),
        ("Missing<u8>", "Missing"),
        ("[Missing; 2]", "Missing"),
        ("@Missing", "Missing"),
    ] {
        let main = registrar(bound);
        let error = packages_diagnostic(&[(31, "main.omg", &main), handler], &[])
            .expect_err("an unbound const parameter type must not reach signature checking");
        assert_eq!(
            error.refusal_kind,
            Some(RefusalKind::Typing(TypingRefusalKind::InvalidConstArgument)),
            "{bound}: {error:?}"
        );
        let span = error.source_span.unwrap().span;
        assert_eq!(&main[span.start..span.end], name);
    }
    let builtin = packages_diagnostic(&[(31, "main.omg", &registrar("u0")), handler], &[])
        .expect_err("a malformed builtin keeps its own diagnostic");
    assert_eq!(
        builtin.refusal_kind,
        Some(RefusalKind::Typing(
            TypingRefusalKind::InvalidBuiltinTypeSpelling
        ))
    );
}

#[test]
fn named_array_lengths_require_a_constant_or_const_binder_at_the_written_path() {
    let sizes = (
        31,
        "sizes.omg",
        "public const COUNT: u64 = 2; public machine size() -> u64 { 2 }",
    );
    let registrar = |length: &str| {
        format!(
            "use sizes.omg as s;
             boundary trait Registrar {{ machine install<const Selected: [u8; {length}]>() reaches none; }}"
        )
    };
    for source in [
        registrar("|s|::COUNT"),
        "machine read<const N: u64>(bytes: [u8; N]) {}".to_owned(),
        "const N: u64 = 2; data Table { bytes: [u8; N]; }".to_owned(),
    ] {
        packages(&[(31, "main.omg", &source), sizes], &[])
            .unwrap_or_else(|error| panic!("{source}: {error}"));
    }
    for (source, name) in [
        (registrar("Missing"), "Missing"),
        (registrar("|s|::Missing"), "|s|::Missing"),
        (registrar("|s|::size"), "|s|::size"),
        ("data Table { bytes: [u8; Missing]; }".to_owned(), "Missing"),
        (
            "machine read(bytes: [[u8; Missing]; 2]) {}".to_owned(),
            "Missing",
        ),
        ("data Bytes = [u8; Missing];".to_owned(), "Missing"),
    ] {
        let error = packages_diagnostic(&[(31, "main.omg", &source), sizes], &[])
            .expect_err("a named length must supply an extent");
        assert_eq!(
            error.refusal_kind,
            Some(RefusalKind::Typing(
                TypingRefusalKind::InvalidFixedArrayExtent
            )),
            "{source}: {error:?}"
        );
        let span = error.source_span.unwrap().span;
        assert_eq!(&source[span.start..span.end], name);
    }
}

#[test]
fn const_trait_schema_parameter_does_not_materialize_runtime_operation_record() {
    let static_only = r#"
public trait OpenPolicy {
    machine plan(x: u64) -> u64;
}

public trait Calling<const Policy: OpenPolicy> {}

public machine run<const Policy: OpenPolicy>(x: u64) -> u64 {
    Policy::plan(x)
}
"#;
    let typed_static = packages(&[(31, "main.omg", static_only)], &[])
        .expect("open trait as static const schema must type");
    let open_policy = typed_static
        .traits()
        .iter()
        .find(|t| t.name.as_str() == "OpenPolicy")
        .expect("OpenPolicy trait")
        .symbol;
    assert!(
        typed_static
            .data_definition_by_symbol(open_policy)
            .is_none(),
        "static const parameter schema must not synthesize a runtime operation-record DataDefinition"
    );

    let runtime_use = r#"
public trait OpenPolicy {
    machine plan(x: u64) -> u64;
}

public machine take(policy: OpenPolicy) -> u64 {
    policy.plan(1u64)
}
"#;
    let typed_runtime = packages(&[(31, "main.omg", runtime_use)], &[])
        .expect("runtime trait type lowers for stage 05 check");
    let runtime_policy = typed_runtime
        .traits()
        .iter()
        .find(|t| t.name.as_str() == "OpenPolicy")
        .expect("OpenPolicy trait")
        .symbol;
    assert!(
        typed_runtime
            .data_definition_by_symbol(runtime_policy)
            .is_some(),
        "runtime value position must still synthesize the operation-record DataDefinition"
    );
}

#[test]
fn static_record_schema_matches_inherited_parent_trait_and_rejects_unrelated_or_mismatched() {
    let source = r#"
public trait Parent<T> {
    machine apply(value: T) -> T reaches none;
}

public trait Child<T>: Parent<T> {
    machine extra(value: T) -> T reaches none;
}

public trait Other<T> {
    machine apply(value: T) -> T reaches none;
}

public ChildU64 satisfies Child<u64> {
    machine apply(value: u64) -> u64 reaches none { value }
    machine extra(value: u64) -> u64 reaches none { value }
}

public OtherU64 satisfies Other<u64> {
    machine apply(value: u64) -> u64 reaches none { value }
}

public machine use_parent<T, const P: Parent<T>>(value: T) -> T reaches none {
    P::apply(value)
}

public machine forward_child<T, const C: Child<T>>(value: T) -> T reaches none {
    use_parent::<T, C>(value)
}

public machine call_direct(value: u64) -> u64 reaches none {
    use_parent::<u64, ChildU64>(value)
}
"#;
    let typed = packages(&[(31, "main.omg", source)], &[])
        .expect("inherited static record trait schemas must type");

    let parent_u64 = {
        let parent_trait = typed
            .traits()
            .iter()
            .find(|t| t.name.as_str() == "Parent")
            .unwrap();
        let child_u64 = typed
            .conformances()
            .iter()
            .find(|c| c.alias.as_ref().is_some_and(|n| n.as_str() == "ChildU64"))
            .unwrap();
        AppliedTraitScope::from_conformance(&typed, child_u64)
            .and_then(|scope| scope.declaring_scope(&typed, parent_trait.symbol))
            .expect("ChildU64 inherits Parent<u64>")
    };

    let child_u64 = typed
        .conformances()
        .iter()
        .find(|c| c.alias.as_ref().is_some_and(|n| n.as_str() == "ChildU64"))
        .unwrap()
        .symbol;
    let other_u64 = typed
        .conformances()
        .iter()
        .find(|c| c.alias.as_ref().is_some_and(|n| n.as_str() == "OtherU64"))
        .unwrap()
        .symbol;

    let (_, matched, _) = typed
        .resolve_static_record_target(child_u64, &parent_u64, true)
        .expect("ChildU64 satisfies inherited Parent<u64>");
    assert!(
        parent_u64.same_application(&typed, &matched),
        "resolved inherited scope must match required Parent<u64>"
    );

    assert!(
        typed
            .resolve_static_record_target(other_u64, &parent_u64, true)
            .is_err(),
        "unrelated trait conformance OtherU64 must not match Parent<u64>"
    );

    let forward_child = typed
        .machines()
        .iter()
        .find(|m| m.name.as_str() == "forward_child")
        .unwrap();
    let c_param = typed
        .machine_type_parameters(forward_child)
        .iter()
        .find(|p| p.name.as_str() == "C")
        .unwrap();
    let crate::source_state::data::TypeParameterKind::Const {
        type_reference: c_type,
    } = c_param.kind
    else {
        panic!("expected const C parameter");
    };
    let use_parent = typed
        .machines()
        .iter()
        .find(|m| m.name.as_str() == "use_parent")
        .unwrap();
    let p_param = typed
        .machine_type_parameters(use_parent)
        .iter()
        .find(|p| p.name.as_str() == "P")
        .unwrap();
    let crate::source_state::data::TypeParameterKind::Const {
        type_reference: p_type,
    } = p_param.kind
    else {
        panic!("expected const P parameter");
    };
    let actual_c = typed
        .static_record_schema(c_type, forward_child.symbol)
        .expect("const C schema");
    let required_p = typed
        .static_record_schema(p_type, use_parent.symbol)
        .expect("const P schema");
    assert!(
        actual_c
            .matched_schema_scope(&typed, &required_p, false)
            .is_some(),
        "forwarding const C: Child<T> to const P: Parent<T> must match inherited Parent"
    );
}

#[test]
fn layout_storage_domain_in_trait_preceding_core_layout_types_and_rejects_mismatch() {
    let files = bundled_core_sources();
    let base = r#"
        use {omega}/language/core/memory/layout.omg as layout;

        public data Packet { value: u64; }
        public data Other { value: u64; }
        public domain Packet::Ready;
        public domain Other::OtherReady;

        public PacketLayout satisfies |layout|::FixedLayout<Packet> {
            machine plan(
                schema: |layout|::Schema,
                target: |layout|::LayoutTarget
            ) -> |layout|::LayoutPlan reaches none {
                |layout|::layout_plan_empty()
            }
        }

        public data LaidPacket = |layout|::LayoutStorage<Packet, PacketLayout>;

        public boundary trait Service {
            machine inspect(packet: @LaidPacket in __DOMAIN__) reaches none;
        }
    "#;

    let run = |domain: &str| {
        let app = base.replace("__DOMAIN__", domain);
        // Place `main.omg` before bundled `core/layout.omg` so `Service` is
        // lowered before `|layout|::FixedLayout` appears in `typed.traits()`.
        let mut units = vec![(31, "main.omg", app.as_str())];
        units.extend(
            files
                .iter()
                .map(|(name, text)| (0, name.as_str(), text.as_str())),
        );
        packages(&units, &[])
    };

    run("Packet::Ready").expect(
        "domain on LayoutStorage's semantic type must apply regardless of file parse order",
    );

    let err = run("Other::OtherReady")
        .expect_err("domain on an unrelated carrier must still be rejected");
    assert!(
        err.contains("does not apply to type"),
        "unexpected diagnostic: {err}"
    );
}
