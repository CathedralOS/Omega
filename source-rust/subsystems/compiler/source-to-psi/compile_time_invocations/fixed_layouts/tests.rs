use super::*;

const AUTHORED: &str =
    include_str!("../../../../../../samples/spec/layouts/fixed_layout_storage/local/main.omg");

fn with_reflection(source: &str) -> Result<TypedTrees, String> {
    let library = crate::test_support::fixture_repository::root().join("source/library");
    crate::test_support::schema_customer_source::actual_library_source(
        &library,
        source,
        semantic_vocabulary::PackageKeyIdentity::from_digest([1; 32]).unwrap(),
    )
}

/// Evaluates the layouts `scopes` demand of `source`, the way source
/// preparation does. The request has no entry, so nothing else is demanded.
fn evaluate(
    source: &mut TypedTrees,
    scopes: &[FixedLayoutTargetScope],
    accounting: &mut SourceCompletionAccounting,
) -> Result<(), Vec<Diagnostic>> {
    evaluate_selected(source, scopes, &[], accounting)
}

fn evaluate_selected(
    source: &mut TypedTrees,
    scopes: &[FixedLayoutTargetScope],
    selected: &[SymbolHandle],
    accounting: &mut SourceCompletionAccounting,
) -> Result<(), Vec<Diagnostic>> {
    crate::compile_time_invocations::evaluate_demanded_values(
        source,
        &crate::compile_time_invocations::ValueDemand {
            deferred_subject_machines: None,
            compilation: lowered_source_publication::Compilation {
                calling: None,
                providers: None,
                declaration_metadata: &[],
                entries: &[],
                subjects: &[],
                purpose: source_provenance::DependencyScope::Product,
                selected,
                bindings: &[],
                supplies: &[],
            },
            constant_providers: Default::default(),
            layout_scopes: scopes,
            authority: None,
            source_consent: None,
        },
        accounting,
    )
    .map(drop)
}

fn query_machine(source: &TypedTrees, name: &str) -> SymbolHandle {
    source
        .machines()
        .iter()
        .find(|machine| {
            machine.name.as_str() == name
                && source.symbols.symbol_source_origin(machine.symbol)
                    != Some(source_admission::SourceOrigin::Toolchain)
        })
        .unwrap()
        .symbol
}

#[test]
fn an_empty_layout_scope_preserves_the_unrequested_application() {
    // The same kept application must remain a real deferred request when
    // no computation asks for its geometry; no successful plan is invented.
    let mut source = with_reflection(AUTHORED).unwrap();
    let entry = query_machine(&source, "main");
    let facts = layout_plans::LayoutTargetFacts {
        profile: "linux_x86_64".into(),
        pointer_size: 8,
        pointer_alignment: 8,
        case_tag_size: 4,
        case_tag_alignment: 4,
        little_endian: true,
    };
    let scope = FixedLayoutTargetScope {
        checks_subject: false,
        target: facts.profile.clone(),
        facts: Some(facts),
        entry_declarations: Vec::new(),
        provider_declarations: Vec::new(),
    };
    let mut foreign = scope.clone();
    foreign.facts.as_mut().unwrap().profile = "windows_x86_64".into();
    let mut accounting = crate::compile_time_invocations::SourceCompletionAccounting::default();
    let errors = evaluate(&mut source, &[foreign], &mut accounting)
        .expect_err("empty roots do not authenticate another target's facts");
    assert_eq!(
        errors[0].refusal_kind,
        Some(diagnostics::RefusalKind::Driver(
            DriverRefusalKind::FixedLayoutScopeInvalid
        ))
    );
    assert!(accounting.receipts().is_empty());
    evaluate(&mut source, &[scope], &mut accounting)
        .expect("an unused layout application needs no policy invocation");
    assert!(source.plan_laid_layouts.is_empty());
    assert!(source.plan_laid_target_layouts.is_empty());
    assert!(accounting.receipts().is_empty());
    assert!(source.deferred_refusals_of(entry).any(|row| {
        row.request == crate::source_state::deferred_refusals::DeferredRequest::LayoutPolicyStorage
    }));
}

#[test]
fn an_entryless_recast_demands_its_own_storage_only_on_checked_targets() {
    let policy = AUTHORED.split("machine make()").next().unwrap();
    let other = policy[policy.find("PairLayout satisfies").unwrap()..]
        .replace("PairLayout", "UnusedLayout")
        .replace("Layout<Pair>", "Layout<Unused>")
        .replace("size_fixed: 16", "size_fixed: 1");
    let source = format!(
        r#"{policy}
public data Unused {{ lo: u64; hi: u64; }}
{other}
public machine inspect_pair_storage(value: @|layout|::LayoutStorage<Pair, PairLayout>,
    unused: @|layout|::LayoutStorage<Unused, UnusedLayout>) -> u8 {{
    let bytes: @[u8; 16] = value as @[u8; 16];
    bytes[8]
}}
public machine inspect_policy_storage<const Policy: |layout|::FixedLayout<Pair>>(
    value: @|layout|::LayoutStorage<Pair, Policy>) -> u8 {{
    let bytes: @[u8; 16] = value as @[u8; 16];
    bytes[8]
}}"#
    );
    let mut source = with_reflection(&source).unwrap();
    let consumers =
        ["inspect_pair_storage", "inspect_policy_storage"].map(|name| query_machine(&source, name));
    let scopes = ["linux_x86_64", "windows_x86_64"].map(|target| FixedLayoutTargetScope {
        target: target.into(),
        facts: Some(layout_plans::LayoutTargetFacts {
            profile: target.into(),
            pointer_size: 8,
            pointer_alignment: 8,
            case_tag_size: 4,
            case_tag_alignment: 4,
            little_endian: true,
        }),
        checks_subject: target == "windows_x86_64",
        entry_declarations: Vec::new(),
        provider_declarations: Vec::new(),
    });
    let mut accounting = SourceCompletionAccounting::default();
    evaluate_selected(&mut source, &scopes, &consumers, &mut accounting)
        .unwrap_or_else(|diagnostics| panic!("{}", diagnostics::join_messages(&diagnostics)));
    let [plan] = source.plan_laid_layouts.as_slice() else {
        panic!("only the viewed layout is demanded")
    };
    let [realization] = plan.target_layouts(&source).as_array().unwrap();
    assert_eq!(realization.target_facts.profile, "windows_x86_64");
    assert_eq!(
        realization
            .geometry
            .validated_layout
            .record()
            .unwrap()
            .offsets
            .as_deref(),
        Some([8, 0].as_slice())
    );
    assert_eq!(
        realization.geometry.validated_layout.record().unwrap().size,
        Some(16)
    );
    assert_eq!(
        realization
            .geometry
            .validated_layout
            .record()
            .unwrap()
            .align,
        8
    );
    assert_eq!(accounting.receipts().len(), 1);
}

#[test]
fn generic_layout_policy_retains_its_declared_machine_and_observed_geometry() {
    // The same closed layout plan must use the declared member in source
    // metadata and its captured body in the actual invocation receipt.
    let authored = AUTHORED
    .replace(
        "PairLayout satisfies |layout|::FixedLayout<Pair>",
        "public data OtherPair [copy] { lo: u64 in Delivered; hi: u64; }\nPairLayout<T> satisfies |layout|::FixedLayout<T>",
    );
    let subject = |argument: &str| {
        with_reflection(&authored.replace(
            "LayoutStorage<Pair, PairLayout>",
            &format!("LayoutStorage<Pair, PairLayout<{argument}>>"),
        ))
    };
    // Different records can have identical geometry. Typing must refuse the
    // wrong FixedLayout application before its policy can be evaluated.
    let refusal = subject("OtherPair").expect_err("wrong policy subject");
    assert!(
        refusal.contains("implementation `PairLayout<OtherPair>` does not supply the declared `FixedLayout` application of `LayoutStorage`"),
        "{refusal}"
    );

    let mut source = subject("Pair").unwrap();
    let root = query_machine(&source, "main");
    let facts = layout_plans::LayoutTargetFacts {
        profile: "linux_x86_64".into(),
        pointer_size: 8,
        pointer_alignment: 8,
        case_tag_size: 4,
        case_tag_alignment: 4,
        little_endian: true,
    };
    let mut accounting = crate::compile_time_invocations::SourceCompletionAccounting::default();
    evaluate(
        &mut source,
        &[FixedLayoutTargetScope {
            checks_subject: false,
            target: facts.profile.clone(),
            facts: Some(facts),
            entry_declarations: vec![root],
            provider_declarations: Vec::new(),
        }],
        &mut accounting,
    )
    .unwrap();
    let [plan] = source.plan_laid_layouts.as_slice() else {
        panic!("one exact layout for Pair");
    };
    let policy = source.conformance_by_symbol(plan.policy_symbol).unwrap();
    let [member] = policy.rows.as_slice() else {
        panic!("the authored plan member");
    };
    assert_eq!(plan.policy_plan_machine_symbol, member.realization_machine);
    let Some([layout]) = plan.target_layouts(&source).as_array() else {
        panic!("one plan for the selected target");
    };
    assert_eq!(layout.machine, member.realization_machine);
    assert_eq!(
        layout
            .geometry
            .validated_layout
            .record()
            .unwrap()
            .offsets
            .as_deref(),
        Some([8, 0].as_slice())
    );
    assert_eq!(
        layout.geometry.validated_layout.record().unwrap().size,
        Some(16)
    );
    assert_eq!(layout.geometry.validated_layout.record().unwrap().align, 8);
    assert!(!source.deferred_refusals_of(root).any(|row| row.request
        == crate::source_state::deferred_refusals::DeferredRequest::LayoutPolicyStorage));
    let [crate::compile_time_invocations::PureEvaluationRecord::Invocation(receipt)] =
        accounting.receipts()
    else {
        panic!("one physical policy invocation");
    };
    assert_ne!(receipt.machine(), member.realization_machine);
    assert!(source.machine_by_symbol(receipt.machine()).is_none());
    assert_eq!(receipt.machine_template(), Some(member.realization_machine));
    accounting.validate_charges().unwrap();
}

#[test]
fn an_applied_policy_must_supply_the_record_callers_exact_lifetime() {
    let source = r#"
        use {omega}/language/core/memory/layout.omg;
        data Payload [copy] { value: u64; }
        data Cell<'item, T> [copy] { value: @'item T; }
        Policy<'slot, T> satisfies |layout|::FixedLayout<Cell<'slot, T>> {
            machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan reaches none {
                mutable entries: [|layout|::FieldEntry; 64];
                entries[0] = |layout|::FieldEntry { key: schema.fields[0].key, representation: |layout|::FieldPlan::At { offset: 0 } };
                |layout|::LayoutPlan { entries: entries, entry_count: 1, size_fixed: 8, size_is_dynamic: false, align: 8 }
            }
        }
        machine inspect<'first, 'second>(record: @|layout|::LayoutStorage<Cell<'first, Payload>, Policy<'first, Payload>>, other: @'second u64) {}
    "#;
    let mut typed =
        with_reflection(source).expect("the selected policy uses the record's supplying lifetime");
    let entry = query_machine(&typed, "inspect");
    let scope = FixedLayoutTargetScope {
        checks_subject: false,
        target: "linux_x86_64".into(),
        facts: Some(layout_plans::LayoutTargetFacts {
            profile: "linux_x86_64".into(),
            pointer_size: 8,
            pointer_alignment: 8,
            case_tag_size: 4,
            case_tag_alignment: 4,
            little_endian: true,
        }),
        entry_declarations: vec![entry],
        provider_declarations: vec![],
    };
    let mut accounting = SourceCompletionAccounting::default();
    evaluate(&mut typed, &[scope], &mut accounting)
        .unwrap_or_else(|diagnostics| panic!("{}", diagnostics::join_messages(&diagnostics)));
    assert_eq!(typed.plan_laid_layouts.len(), 1);
    assert_eq!(typed.plan_laid_target_layouts.len(), 1);
    assert_eq!(accounting.receipts().len(), 1);
    let other = source.replace("Policy<'first, Payload>", "Policy<'second, Payload>");
    let refusal = with_reflection(&other).expect_err("independent caller lifetimes must differ");
    assert!(
        refusal.contains("does not supply the declared `FixedLayout` application"),
        "{refusal}"
    );
}

#[test]
fn a_borrowed_record_field_uses_the_target_pointer_extent() {
    let typed = with_reflection(
        r#"
        use {omega}/language/core/memory/layout.omg;
        data Payload [copy] { a: u64; b: u64; c: u64; }
        data Packet<'a> [copy] { witness: @'a Payload; }
        data ScalarLoan<'a> [copy] { witness: @'a u64; }
        machine main() {}
    "#,
    )
    .unwrap();
    let data = |name: &str| {
        typed
            .data_definitions()
            .iter()
            .find(|data| data.name.as_str() == name)
            .unwrap()
    };
    for pointer_size in [4, 8] {
        let target = layout_plans::LayoutTargetFacts {
            profile: "record-borrow".into(),
            pointer_size,
            pointer_alignment: pointer_size,
            case_tag_size: 4,
            case_tag_alignment: 4,
            little_endian: true,
        };
        let fields = super::legacy_reflection::layout_schema(&typed, data("Packet"), &target)
            .unwrap()
            .fields;
        assert_eq!(fields.len(), 1);
        assert_eq!(
            (fields[0].byte_size, fields[0].byte_alignment),
            (pointer_size, pointer_size)
        );
        assert!(
            super::legacy_reflection::layout_schema(&typed, data("ScalarLoan"), &target).is_err()
        );
    }
}

#[test]
fn a_fresh_record_literal_constructs_its_selected_storage() {
    let source = AUTHORED.replace(
        "mutable value: |layout|::LayoutStorage<Pair, PairLayout>;",
        "mutable value: |layout|::LayoutStorage<Pair, PairLayout> = Pair { .. };",
    );
    let typed = with_reflection(&source).unwrap();
    let machine = typed
        .machine_by_symbol(query_machine(&typed, "make"))
        .unwrap();
    let local = typed
        .machine_states(machine)
        .iter()
        .flat_map(|state| typed.body_statement_handles(state.statement_nodes))
        .find_map(
            |statement| match typed.statement_table.statement(statement) {
                crate::source_state::statement::StatementNode::LocalData(local) => Some(local),
                _ => None,
            },
        )
        .expect("make constructs the local value");
    let handle = local.initial_value;
    let crate::source_state::expression::ExpressionNode::StructLiteral(literal) =
        typed.expression_table.expression(handle)
    else {
        panic!("the local constructs Pair");
    };
    let storage = typed
        .layout_storage_arguments(literal.application_type)
        .expect("the literal constructs the policy-selected layout");
    assert_eq!(
        typed.normalized_type_identity(storage.application),
        typed.normalized_type_identity(
            typed
                .expression_table
                .construction_required_type_reference(handle)
        )
    );
}

#[test]
fn a_closed_record_in_a_generic_consumer_demands_only_its_closed_policy() {
    let authored = AUTHORED
        .replace(
            "PairLayout satisfies",
            "PairLayout<const Marker: u64> satisfies",
        )
        .replace(
            "LayoutStorage<Pair, PairLayout>",
            "LayoutStorage<Pair, PairLayout<7u64>>",
        )
        .replace("value.hi == 9u64", "high::<7u64>(@value) == 9u64");
    let mut source = with_reflection(&format!(
        "{authored}\nmachine high<const Marker: u64>(pair: @|layout|::LayoutStorage<Pair, PairLayout<Marker>>) -> u64 {{ pair.hi }}"
    ))
    .unwrap();
    let root = query_machine(&source, "main");
    let scope = FixedLayoutTargetScope {
        target: "linux_x86_64".into(),
        facts: Some(layout_plans::LayoutTargetFacts {
            profile: "linux_x86_64".into(),
            pointer_size: 8,
            pointer_alignment: 8,
            case_tag_size: 4,
            case_tag_alignment: 4,
            little_endian: true,
        }),
        checks_subject: false,
        entry_declarations: vec![root],
        provider_declarations: Vec::new(),
    };
    let mut accounting = SourceCompletionAccounting::default();
    evaluate(&mut source, &[scope], &mut accounting)
        .unwrap_or_else(|diagnostics| panic!("{}", diagnostics::join_messages(&diagnostics)));
    assert_eq!(source.plan_laid_layouts.len(), 1);
    assert_eq!(accounting.receipts().len(), 1);
}

#[test]
fn a_layout_first_closed_by_a_reached_machine_application_receives_its_plan() {
    let policy = AUTHORED
        .split("machine make()")
        .next()
        .unwrap()
        .replace(
            "PairLayout satisfies",
            "PairLayout<const Marker: u64> satisfies",
        )
        .replace(
            "size_fixed: 16",
            "size_fixed: match Marker == 11u64 { true -> 24u64, _ -> 16u64 }",
        );
    let authored = format!(
        r#"{policy}
machine inspect<const Marker: u64>() -> u64 {{
    mutable value: |layout|::LayoutStorage<Pair, PairLayout<Marker>>;
    value.lo = 42u64 as +Delivered;
    value.hi = 9u64;
    value.hi
}}
machine main() -> u64 {{ inspect::<7u64>() }}
machine unused() -> u64 {{ inspect::<11u64>() }}
"#
    );
    let source = with_reflection(&authored).unwrap();
    let entry = query_machine(&source, "main");
    let scopes = [FixedLayoutTargetScope {
        checks_subject: false,
        target: "linux_x86_64".into(),
        facts: Some(layout_plans::LayoutTargetFacts {
            profile: "linux_x86_64".into(),
            pointer_size: 8,
            pointer_alignment: 8,
            case_tag_size: 4,
            case_tag_alignment: 4,
            little_endian: true,
        }),
        entry_declarations: vec![entry],
        provider_declarations: vec![],
    }];
    let frozen = crate::driver::prepare_typed_source::SourcePreparationRequest {
        program: source,
        admission: crate::driver::prepare_typed_source::SourceAdmission {
            layout_scopes: &scopes,
            ..Default::default()
        },
        compilation: lowered_source_publication::Compilation {
            entries: &[entry],
            selected: &[],
            declaration_metadata: &[],
            subjects: &[],
            purpose: source_provenance::DependencyScope::Product,
            calling: None,
            providers: None,
            bindings: &[],
            supplies: &[],
        },
        accounting: Default::default(),
    }
    .prepare()
    .unwrap_or_else(|failure| panic!("{}", diagnostics::join_messages(&failure.diagnostics)));
    let prepared = frozen.program.trees();
    let [plan] = prepared.plan_laid_layouts.as_slice() else {
        panic!("only the policy instantiated from the selected entry is owed");
    };
    let [target] = plan.target_layouts(prepared).as_array().unwrap();
    assert_eq!(target.target_facts.profile, "linux_x86_64");
    assert_eq!(
        target.geometry.validated_layout.record().unwrap().size,
        Some(16)
    );
    assert_eq!(frozen.accounting.receipts().len(), 1);
}

#[test]
fn authored_policy_observes_only_its_invocations_issued_target() {
    // The two targets use the same carriers. Only the profile bytes issued to
    // this invocation distinguish their two legitimate placement sizes.
    let program = AUTHORED
        .replace(
            "use {omega}/language/core/memory/layout.omg;",
            r#"use {omega}/language/core/memory/layout.omg;
machine packet_size<'target>(target: @'target |layout|::LayoutTarget, outer_align: u64, nested_align: u64) -> u64 reaches none {
    let facts: |layout|::LayoutTargetFacts<'target> = |layout|::layout_target_facts(target);
    transition facts.profile.length == 12 && outer_align == 1u64 && nested_align == 1u64 { true -> 16u64, _ -> 24u64 }
}"#,
        )
        .replace("size_fixed: 16", "size_fixed: packet_size(@target, schema.fields[31].align, schema.cases[31].payload_fields[31].align)");
    let mut source = with_reflection(&program).unwrap();
    let root = query_machine(&source, "main");
    let scopes = ["linux_x86_64", "windows_x86_64"].map(|name| FixedLayoutTargetScope {
        checks_subject: false,
        target: name.into(),
        facts: Some(layout_plans::LayoutTargetFacts {
            profile: name.into(),
            pointer_size: 8,
            pointer_alignment: 8,
            case_tag_size: 4,
            case_tag_alignment: 4,
            little_endian: true,
        }),
        entry_declarations: vec![root],
        provider_declarations: Vec::new(),
    });
    let mut accounting = crate::compile_time_invocations::SourceCompletionAccounting::default();
    let workers = worker_budget::ExecutionBudget::with_workers(2).unwrap();
    workers
        .run(|| evaluate(&mut source, &scopes, &mut accounting))
        .unwrap_or_else(|errors| panic!("{}", diagnostics::join_messages(&errors)));
    let [plan] = source.plan_laid_layouts.as_slice() else {
        panic!("one authored policy");
    };
    let observations: Vec<_> = plan
        .target_layouts(&source)
        .iter()
        .map(|row| {
            (
                row.target_facts.profile.as_str(),
                row.geometry.validated_layout.record().unwrap().size,
            )
        })
        .collect();
    assert_eq!(
        observations,
        [("linux_x86_64", Some(16)), ("windows_x86_64", Some(24))]
    );
    assert_eq!(accounting.receipts().len(), 2);
    accounting.validate_charges().unwrap();
}

#[test]
fn repeated_inactive_fields_still_require_established_alignment() {
    let source = with_reflection(AUTHORED).unwrap();
    let make = source.realized_machine_named("make").unwrap();
    let [entry] = source.machine_states(make).as_array().unwrap();
    let storage = source.layout_storage_arguments(entry.return_type).unwrap();
    let program = PreparedBuildMachineProgram::prepare(&source, None)
        .unwrap()
        .for_layout_policies();
    let facts = layout_plans::LayoutTargetFacts {
        profile: "linux_x86_64".into(),
        pointer_size: 8,
        pointer_alignment: 8,
        case_tag_size: 4,
        case_tag_alignment: 4,
        little_endian: true,
    };
    let call = layout_call(&source, &program, make.symbol, storage, &facts).unwrap();
    assert!(program.prepare_planned(&call.plan).is_ok());
    fn member<'a>(record: &'a mut BuildTimeValue, name: &str) -> &'a mut BuildTimeValue {
        let BuildTimeValue::Struct { fields, .. } = record else {
            panic!("schema record")
        };
        &mut fields
            .iter_mut()
            .find(|(label, _)| label == name)
            .unwrap()
            .1
    }
    let mut schema_value = schema::argument(&call.schema).unwrap();
    let schema = &mut schema_value;
    let BuildTimeValue::Array(fields) = member(schema, "fields") else {
        panic!("schema fields")
    };
    // Pair has two live fields. The repeated remainder is ordinary affine
    // SchemaField data with the same constructor requirements as a live row.
    for field in &mut fields[2..] {
        *member(field, "align") = BuildTimeValue::Int(0);
    }
    let invalid = program
        .plan_selected(
            make.symbol,
            make.symbol,
            &call.policy,
            storage.plan_requirement(&source, make.symbol).unwrap(),
            [schema_value, BuildTimeValue::LayoutTarget(facts.clone())],
        )
        .unwrap()
        .for_target(&facts);
    let diagnostic = program
        .prepare_planned(&invalid)
        .err()
        .expect("an invalid inactive constructor must be refused");
    let message = diagnostics::join_messages(&diagnostic);
    assert!(
        message.contains("require") || message.contains("invariant"),
        "{message}"
    );
}

#[test]
fn an_authored_tagged_policy_keeps_its_scoped_payloads_and_case_mapping() {
    let fixture = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../application/tests/fixtures/layouts/run/tagged_reading/main.omg"
    ));
    let mut source = with_reflection(fixture).unwrap();
    let entry = query_machine(&source, "main");
    let target = "linux_x86_64";
    let scope = FixedLayoutTargetScope {
        checks_subject: false,
        target: target.into(),
        facts: Some(layout_plans::LayoutTargetFacts {
            profile: target.into(),
            pointer_size: 8,
            pointer_alignment: 8,
            case_tag_size: 4,
            case_tag_alignment: 4,
            little_endian: true,
        }),
        entry_declarations: vec![entry],
        provider_declarations: Vec::new(),
    };
    let mut accounting = SourceCompletionAccounting::default();
    evaluate(&mut source, &[scope], &mut accounting)
        .unwrap_or_else(|errors| panic!("{}", diagnostics::join_messages(&errors)));
    let [plan] = source.plan_laid_layouts.as_slice() else {
        panic!("one storage application")
    };
    let [row] = plan.target_layouts(&source).as_array().unwrap();
    let FixedStoragePlan::Tagged(placement) = &row.geometry.validated_layout else {
        panic!("tagged layout")
    };
    let geometry = placement.sum_geometry();
    assert_eq!(
        (geometry.storage.byte_size, geometry.storage.byte_alignment),
        (2, 1)
    );
    assert_eq!(geometry.tag_for_case(0), Some(42));
    assert_eq!(geometry.tag_for_case(1), Some(7));
    assert_eq!(geometry.case_for_tag(1), None);
    assert_eq!(geometry.case_field_offsets, [vec![1], vec![1]]);
    let cases = source
        .plan_laid_schema_cases
        .span(row.schema_argument.unwrap().cases)
        .unwrap();
    assert_eq!(
        cases
            .iter()
            .map(|case| (case.identity, case.ordinal))
            .collect::<Vec<_>>(),
        [(Some(3), 1), (Some(9), 0)]
    );
    let payload = |case: &PlanLaidSchemaCase| {
        source.plan_laid_schema_fields.span(case.fields).unwrap()[0].clone()
    };
    assert_eq!(payload(&cases[0]).identity, Some(1));
    assert_eq!(payload(&cases[1]).identity, Some(1));
    assert_ne!(payload(&cases[0]).key, payload(&cases[1]).key);
    assert_ne!(
        payload(&cases[0]).schema_field,
        payload(&cases[1]).schema_field
    );
    accounting.validate_charges().unwrap();
}

#[test]
fn record_field_capacity_admits_46_fields_and_refuses_65_fields() {
    fn wide_record_source(field_count: usize) -> String {
        let mut fields = String::new();
        for index in 0..field_count {
            fields.push_str(&format!("    f{index}: u64;\n"));
        }
        format!(
            "use {{omega}}/language/core/memory/c_layout.omg;\n\
             data Wide {{\n{fields}}}\n\
             machine entry() -> u64 reaches none {{\n\
                 let storage: |c_layout|::CLayout<Wide>;\n\
                 storage.f0\n\
             }}\n"
        )
    }

    let facts = layout_plans::LayoutTargetFacts {
        profile: "linux_x86_64".into(),
        pointer_size: 8,
        pointer_alignment: 8,
        case_tag_size: 4,
        case_tag_alignment: 4,
        little_endian: true,
    };
    let mut valid_source = with_reflection(&wide_record_source(46)).unwrap();
    let entry = query_machine(&valid_source, "entry");
    let valid_scope = FixedLayoutTargetScope {
        checks_subject: true,
        target: facts.profile.clone(),
        facts: Some(facts.clone()),
        entry_declarations: vec![entry],
        provider_declarations: Vec::new(),
    };
    let mut accounting = crate::compile_time_invocations::SourceCompletionAccounting::default();
    evaluate_selected(&mut valid_source, &[valid_scope], &[entry], &mut accounting)
        .expect("a 46-field CLayout record must fit within the 64-field Schema capacity");
    let [plan] = valid_source.plan_laid_layouts.as_slice() else {
        panic!("expected one evaluated 46-field layout plan");
    };
    let [realization] = plan.target_layouts(&valid_source).as_array().unwrap();
    let crate::source_state::FixedStoragePlan::Record(layout) =
        &realization.geometry.validated_layout
    else {
        panic!("expected record storage for the 46-field CLayout");
    };
    assert_eq!(layout.size, Some(46 * 8));
    assert_eq!(layout.align, 8);
    let expected_offsets: Vec<u64> = (0..46).map(|index| index * 8).collect();
    assert_eq!(layout.offsets.as_deref(), Some(expected_offsets.as_slice()));

    let mut oversized_source = with_reflection(&wide_record_source(65)).unwrap();
    let oversized_entry = query_machine(&oversized_source, "entry");
    let oversized_scope = FixedLayoutTargetScope {
        checks_subject: true,
        target: facts.profile.clone(),
        facts: Some(facts),
        entry_declarations: vec![oversized_entry],
        provider_declarations: Vec::new(),
    };
    let mut oversized_accounting =
        crate::compile_time_invocations::SourceCompletionAccounting::default();
    let errors = evaluate_selected(
        &mut oversized_source,
        &[oversized_scope],
        &[oversized_entry],
        &mut oversized_accounting,
    )
    .expect_err("a 65-field record must be refused past Schema's 64-field capacity");
    let message = diagnostics::join_messages(&errors);
    assert!(
        message.contains("complete field capacity"),
        "expected capacity refusal, got: {message}"
    );
}

#[test]
fn overlapping_integer_fields_require_an_explicit_shared_group() {
    let fixture = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../application/tests/fixtures/layouts/run/untagged_reading/main.omg"
    ));
    let evaluate_reading = |fixture: &str| {
        let mut source = with_reflection(fixture).unwrap();
        let main = query_machine(&source, "main");
        let facts = layout_plans::LayoutTargetFacts {
            profile: "linux_x86_64".into(),
            pointer_size: 8,
            pointer_alignment: 8,
            case_tag_size: 4,
            case_tag_alignment: 4,
            little_endian: true,
        };
        let scope = FixedLayoutTargetScope {
            checks_subject: false,
            target: facts.profile.clone(),
            facts: Some(facts),
            entry_declarations: vec![main],
            provider_declarations: Vec::new(),
        };
        let mut accounting = SourceCompletionAccounting::default();
        evaluate(&mut source, &[scope], &mut accounting)
            .map_err(|errors| diagnostics::join_messages(&errors))?;
        let [plan] = source.plan_laid_layouts.as_slice() else {
            panic!("expected one selected layout")
        };
        let [target] = plan.target_layouts(&source).as_array().unwrap();
        Ok::<_, String>(target.geometry.validated_layout.clone())
    };

    let FixedStoragePlan::Overlay { record, members } = evaluate_reading(fixture).unwrap() else {
        panic!("expected an overlay")
    };
    assert_eq!(record.offsets.as_deref(), Some([0, 0].as_slice()));
    assert_eq!(record.size, Some(1));
    assert_eq!(members.len(), 2);
    assert_ne!(members[0].0, members[1].0);
    assert!(members.iter().all(|&(_, group)| group == 7));
    for source in [
        fixture.replace("entry_count: 4", "entry_count: 3"),
        fixture.replacen("group: 7", "group: 8", 1),
    ] {
        let reason = evaluate_reading(&source).unwrap_err();
        assert!(reason.contains("overlap"), "{reason}");
    }
}

#[test]
fn an_installed_plan_does_not_make_its_record_wait_on_its_own_layout() {
    // `main` writes `LayoutStorage<Pair, PairLayout>` and runs on Linux;
    // `plain` only reads a `Pair` and runs on Windows. Once the Linux plan is
    // installed on `Pair`, the plan is a result, not a storage type `Pair`
    // writes: the Windows scope, which selects `Pair` but not `main`, must not
    // demand that layout with `Pair` waiting on itself.
    let source = format!("{AUTHORED}\npublic machine plain(pair: Pair) -> u64 {{ pair.hi }}\n");
    let mut source = with_reflection(&source).unwrap();
    let scope = |target: &str, entry: &str| FixedLayoutTargetScope {
        checks_subject: false,
        target: target.into(),
        facts: Some(layout_plans::LayoutTargetFacts {
            profile: target.into(),
            pointer_size: 8,
            pointer_alignment: 8,
            case_tag_size: 4,
            case_tag_alignment: 4,
            little_endian: true,
        }),
        entry_declarations: vec![query_machine(&source, entry)],
        provider_declarations: Vec::new(),
    };
    let scopes = [
        scope("linux_x86_64", "main"),
        scope("windows_x86_64", "plain"),
    ];
    let mut accounting = SourceCompletionAccounting::default();
    evaluate(&mut source, &scopes, &mut accounting)
        .unwrap_or_else(|diagnostics| panic!("{}", diagnostics::join_messages(&diagnostics)));
    let [plan] = source.plan_laid_layouts.as_slice() else {
        panic!("one exact layout for Pair");
    };
    let targets = plan
        .target_layouts(&source)
        .iter()
        .map(|layout| layout.target_facts.profile.to_string())
        .collect::<Vec<_>>();
    assert_eq!(targets, ["linux_x86_64"]);
    // Specialization reads the evaluated program again and finds nothing
    // missing: Windows never writes the storage.
    let specialized = crate::compile_time_invocations::evaluate_specialized_layouts(
        &source,
        &crate::compile_time_invocations::ValueDemand {
            deferred_subject_machines: None,
            compilation: lowered_source_publication::Compilation {
                calling: None,
                providers: None,
                declaration_metadata: &[],
                entries: &[],
                subjects: &[],
                purpose: source_provenance::DependencyScope::Product,
                selected: &[],
                bindings: &[],
                supplies: &[],
            },
            constant_providers: Default::default(),
            layout_scopes: &scopes,
            authority: None,
            source_consent: None,
        },
        &[],
        &mut accounting,
    )
    .unwrap_or_else(|diagnostics| panic!("{}", diagnostics::join_messages(&diagnostics)));
    assert!(specialized.is_none());
}

#[test]
fn side_table_discovers_and_validates_fixed_layout_without_typed_trees() {
    use crate::compile_time_invocations::BuildTimeValue;
    use crate::compile_time_invocations::fixed_layouts::side_table::{
        build_schema_argument_from_side_tables, discover_fixed_layouts_from_side_tables,
        validate_returned_layout_from_side_tables,
    };
    use crate::compile_time_invocations::side_table::SideTableContext;
    use source_text::SourceId;
    use symbol_resolved_trees_to_typed_trees::type_resolved_syntax_program;
    use syntax_trees_to_symbol_resolved_trees::{ResolutionRequest, resolve_to_side_table};
    use typed_trees_to_prepared_typed_trees::prepare_syntax_side_table;

    let source = "data Pair { left: u32; right: u64; }";
    let tokens = crate::test_support::frontend_fixture::Lexer::new(source)
        .tokenize()
        .unwrap();
    let syntax =
        crate::test_support::frontend_fixture::parse_syntax_trees_with_id(SourceId(41), &tokens)
            .unwrap();
    let resolved = resolve_to_side_table(ResolutionRequest::new(syntax));
    assert!(resolved.is_ok());
    let typed = type_resolved_syntax_program(resolved);
    assert!(typed.is_ok());
    let prepared = prepare_syntax_side_table(
        &typed.ast,
        &typed.dense_index,
        &typed.resolved,
        &typed.typed,
    );
    assert!(prepared.is_ok());

    let context = SideTableContext {
        syntax: &typed.ast,
        dense_index: &typed.dense_index,
        resolved: &typed.resolved,
        typed: &typed.typed,
        prepared: &prepared,
    };
    let target = layout_plans::LayoutTargetFacts {
        profile: "linux_x86_64".into(),
        pointer_size: 8,
        pointer_alignment: 8,
        case_tag_size: 4,
        case_tag_alignment: 4,
        little_endian: true,
    };
    let demands = discover_fixed_layouts_from_side_tables(&context, &target).unwrap();
    assert_eq!(demands.len(), 1);
    assert_eq!(demands[0].data_name, "Pair");
    assert_eq!(demands[0].schema.fields.len(), 2);
    let _schema_arg = build_schema_argument_from_side_tables(&demands[0].schema).unwrap();

    let mut entries = vec![
        BuildTimeValue::Struct {
            type_name: "LayoutFieldEntry".into(),
            fields: vec![
                ("key".into(), BuildTimeValue::Int(1)),
                (
                    "representation".into(),
                    BuildTimeValue::Case {
                        variant: "At".into(),
                        payload: vec![("offset".into(), BuildTimeValue::Int(0))],
                    },
                ),
            ],
        },
        BuildTimeValue::Struct {
            type_name: "LayoutFieldEntry".into(),
            fields: vec![
                ("key".into(), BuildTimeValue::Int(2)),
                (
                    "representation".into(),
                    BuildTimeValue::Case {
                        variant: "At".into(),
                        payload: vec![("offset".into(), BuildTimeValue::Int(8))],
                    },
                ),
            ],
        },
    ];
    entries.resize(64, entries[0].clone());
    let valid_plan = BuildTimeValue::Struct {
        type_name: "LayoutPlan".into(),
        fields: vec![
            ("entry_count".into(), BuildTimeValue::Int(2)),
            ("entries".into(), BuildTimeValue::Array(entries.clone())),
            ("size_is_dynamic".into(), BuildTimeValue::Bool(false)),
            ("size_fixed".into(), BuildTimeValue::Int(16)),
            ("align".into(), BuildTimeValue::Int(8)),
        ],
    };
    let validated = validate_returned_layout_from_side_tables(
        &demands[0].schema,
        &demands[0].field_names,
        &valid_plan,
    )
    .unwrap();
    assert_eq!(validated.byte_size, 16);
    assert_eq!(validated.byte_alignment, 8);

    // Negative twin: undersized layout plan must fail closed.
    let undersized_plan = BuildTimeValue::Struct {
        type_name: "LayoutPlan".into(),
        fields: vec![
            ("entry_count".into(), BuildTimeValue::Int(2)),
            ("entries".into(), BuildTimeValue::Array(entries)),
            ("size_is_dynamic".into(), BuildTimeValue::Bool(false)),
            ("size_fixed".into(), BuildTimeValue::Int(4)),
            ("align".into(), BuildTimeValue::Int(8)),
        ],
    };
    assert!(
        validate_returned_layout_from_side_tables(
            &demands[0].schema,
            &demands[0].field_names,
            &undersized_plan,
        )
        .is_err(),
        "undersized fixed-layout plan must fail closed"
    );
}
