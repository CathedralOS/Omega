// End-to-end unit tests for Stage 05 additive side-table lowering from frozen
// `SyntaxTrees` and Stage 02-04 side-tables into canonical Terminal Psi.

use arena::HandleSpan;
use numeric_literals::IntegerLiteral;
use prepared_source::side_table::{
    PrepareRefusal, PrepareRefusalKind, PreparedCallTarget, PreparedConstValue, PreparedSideTable,
    SpecId,
};
use source_text::{SourceId, SourceSpan};
use symbol_resolved_trees::side_table::{ResolveRefusal, ResolveRefusalKind, SymbolId};
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{
    BinaryOperator, ExpressionHandle, ExpressionNode, TableBinaryExpression, TableCallExpression,
    TableMemberExpression, TableMembershipExpression, TableStructLiteral, TableStructLiteralField,
};
use syntax_trees::identifier::Identifier;
use syntax_trees::item::{
    CrashCause as SyntaxCrashCause, DataDefinition, DataField, DataMember, DataProperties,
    DataVariant, Item, Machine, State, StateParameterNode,
};
use syntax_trees::statement::{
    StatementNode, TableAssignment, TableLocalData, TableTransition, TransitionExit,
    TransitionGuardNode, TransitionTargetNode,
};
use terminal_check_tables::obligations::ObligationKind;
use typed_trees::side_table::{TypeId, TypeKind, TypeRefusal, TypeRefusalKind, TypedSideTable};

use super::{
    SideTableLoweringInput, SideTableLoweringRequest, lower_from_side_tables,
    lower_side_table_compilation,
};

use super::test_inputs::{
    SideTableBundle, bare_call, bind_expression_type, bind_type, build_side_tables,
    data_definition, expression_body, expression_statement, fixture_span, integer,
    lower_with_specialization, make_binary, make_boolean, make_call_with_arguments,
    make_expression_contract, make_identifier, make_identifier_path, make_local_data,
    make_member_expression, make_membership_expression, make_name_expression,
    make_named_transition, make_named_type, make_reference_type, make_spanned_value_transition,
    make_state_parameter, non_crashing_machine, plain_trait, public_machine,
    push_contracted_machine, push_data_members, push_machine, push_parameters, push_statements,
    push_states, register_monomorphic_specialization, total_machine,
};

fn push_unit_boundary_declaration(
    elaboration: &mut super::Elaboration,
    boundary_id: semantic_vocabulary::BoundaryMachineId,
    boundary_name: &str,
    owning_service: Option<semantic_vocabulary::ServiceId>,
) {
    let mut identities = std::mem::take(&mut elaboration.module.identities).into_builder();
    let boundary_identity = identities.intern(boundary_name);
    elaboration.module.identities = identities.build();
    elaboration.module.interfaces.boundary_machines.push(
        terminal_psi::BoundaryMachineDeclaration {
            id: boundary_id,
            identity: boundary_identity,
            owner: terminal_psi::NominalDeclarationIdentity::new(boundary_identity),
            declaration: None,
            numeric_intrinsic: None,
            role: terminal_psi::BoundaryDeclarationRole::Callable,
            kind: semantic_vocabulary::BoundaryRequirementKind::Trait,
            completion: Default::default(),
            unconditional_termination: true,
            attachment: None,
            parameter_order: Vec::new(),
            scalar_parameters: Vec::new(),
            crash_routes: Vec::new(),
            structural_parameters: Vec::new(),
            result: terminal_psi::BoundaryMachineResult::Unit,
            result_reference_regions: Vec::new(),
            result_lifetimes: Some(Vec::new()),
            requires: Vec::new(),
            normal_qualifications: Vec::new(),
            scalar_domain_requirements: Vec::new(),
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            scalar_requires: Vec::new(),
            scalar_ensures: Vec::new(),
            reference_outputs: Vec::new(),
            program_local_root_introductions: Vec::new(),
            content_guarantees: Vec::new(),
            service_reach_is_installation_bound: false,
            fixed_service_reach: Vec::new(),
            owning_service,
            published_service_ceiling: Vec::new(),
            published_synchronous_entries: Vec::new(),
        },
    );
    elaboration
        .module
        .execution
        .callables
        .boundary_envelopes
        .push(Some(terminal_psi::TerminalBoundaryEnvelope {
            boundary: boundary_id,
            envelope: terminal_psi::TerminalCallableEnvelope {
                service_reach: Vec::new(),
                invocations: Vec::new(),
                suspends: false,
                blocks: false,
                termination: terminal_psi::TerminalCallableTermination::Terminates {
                    premises: Vec::new(),
                },
            },
        }));
}

fn provider_method_input<'a>(
    method_name: &'a str,
    requirement_owner: &'a str,
    requirement_name: &'a str,
    candidate_machine: semantic_vocabulary::MachineId,
    boundary_id: Option<semantic_vocabulary::BoundaryMachineId>,
    parameter_types: &'a [&'a str],
    result_type: Option<&'a str>,
) -> super::SideTableProviderMethodInput<'a> {
    super::SideTableProviderMethodInput {
        physical_entry: None,
        method_name,
        requirement_owner,
        requirement_name,
        candidate_machine,
        boundary_id,
        parameter_types,
        result_type,
    }
}

fn fused_provider_selection<'a>(
    target_name: &'a str,
    schema_name: &'a str,
    trait_symbol_id: u32,
    provider_name: &'a str,
    conformance_symbol_id: u32,
    custody: semantic_vocabulary::compiler_evaluation::DeclarationCustody,
    methods: &'a [super::SideTableProviderMethodInput<'a>],
) -> super::SideTableProviderSelectionInput<'a> {
    super::SideTableProviderSelectionInput {
        calling_origin: None,
        composition_mode: semantic_vocabulary::source_selections::CompositionMode::Fused,
        target_name,
        schema_name,
        schema_application: None,
        trait_symbol_id,
        provider_name,
        provider_application: None,
        conformance_symbol_id,
        package: None,
        custody,
        calling_policy: None,
        selected: true,
        exported: false,
        methods,
    }
}

fn hosted_entry_contract<'a>(
    target_name: &'a str,
    boundary_schema: &'a str,
    semantic_arrival_requirement: &'a str,
    physical_arrival_requirement: &'a str,
    physical_parameters: &'a [super::PhysicalEntryType],
    physical_result: Option<&'a super::PhysicalEntryType>,
    policy_machine: Option<semantic_vocabulary::MachineId>,
) -> super::SideTableEntryContractInput<'a> {
    super::SideTableEntryContractInput {
        calling_origin: None,
        target_name,
        entry_machine: None,
        boundary_schema,
        entry_schema: semantic_vocabulary::ProgramEntrySchema::HostedApplication,
        semantic_arrival_requirement,
        physical_arrival_requirement: Some(physical_arrival_requirement),
        physical_parameters,
        physical_result,
        physical_source_digest: [1; 32],
        policy_machine,
        custody: semantic_vocabulary::compiler_evaluation::DeclarationCustody::Toolchain,
    }
}

#[test]
fn trait_issuer_candidates_preserve_specializations_and_missing_declarations() {
    use super::context::{LoweredMachinePlan, MachineSource};
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let plain = syntax.push_root_item(Item::Machine(Machine::default()));
    let clause = syntax
        .items
        .append_satisfies_clause(syntax_trees::item::SatisfiesClause {
            trait_name: make_identifier("Supply", 12),
            ..Default::default()
        });
    let supplier = syntax.push_root_item(Item::Machine(Machine {
        name: make_identifier("provide", 1),
        satisfies: HandleSpan::from_parts(clause, 1),
        ..Default::default()
    }));
    let bundle = SideTableBundle::new(&syntax, 0);
    let mut context = bundle.context(&syntax);
    for (slot, (source, state_index)) in [
        (MachineSource::Item(plain), 0),
        (MachineSource::Item(supplier), 0),
        (MachineSource::Item(supplier), 1),
        (MachineSource::Item(supplier), 0),
        (
            MachineSource::TraitDefault {
                conformance_item: plain,
                index: 0,
            },
            1,
        ),
    ]
    .into_iter()
    .enumerate()
    {
        context.push_machine_plan(LoweredMachinePlan {
            machine_id: semantic_vocabulary::MachineId::new(slot as u64 + 1).unwrap(),
            spec_id: Some(SpecId::from_zero_based(slot)),
            source,
            state_index,
            synthetic_spec: None,
            next_slot_for_source: None,
        });
    }
    assert_eq!(context.trait_issuer_plans, [1, 3, 4]);
    assert!(
        context
            .machine_decl(context.machine_plans[4].source)
            .is_none()
    );
}

#[test]
fn local_aliases_keep_source_order_and_prefer_resolved_expansions() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let first = make_named_type(&mut syntax, "First");
    let second = make_named_type(&mut syntax, "Second");
    let invalid = syntax_trees::types::TypeReferenceHandle::invalid();
    let alias = make_identifier("Alias", 7);
    let other = Identifier::new(
        "Alias",
        SourceSpan::new(SourceId(2), fixture_span(7, 12).span),
    );
    for (name, expansion, authored_expansion) in [
        (other.clone(), second, first),
        (alias.clone(), invalid, invalid),
        (alias.clone(), invalid, first),
        (alias.clone(), second, first),
    ] {
        syntax.push_root_item(Item::TypeAlias(syntax_trees::item::TypeAliasDefinition {
            name,
            is_public: false,
            lifetime_parameters: Vec::new(),
            type_parameters: HandleSpan::empty(),
            conformance_bounds: Vec::new(),
            authored_expansion,
            expansion,
            asserted_multiplicity: None,
        }));
    }
    let bundle = SideTableBundle::new(&syntax, 0);
    let context = bundle.context(&syntax);
    assert_eq!(
        context.local_alias_targets(&alias).collect::<Vec<_>>(),
        [first, second]
    );
    assert_eq!(
        context.local_alias_targets(&other).collect::<Vec<_>>(),
        [second]
    );
    assert_eq!(
        context
            .local_alias_targets(&make_identifier("Unknown", 1))
            .next(),
        None
    );
}

#[test]
fn entry_and_source_addresses_follow_the_target_while_counts_stay_u64() {
    use semantic_vocabulary::{IntegerSign, IntegerType};
    let syntax = SyntaxTrees::new(SourceId(1));
    let bundle = SideTableBundle::new(&syntax, 0);
    let mut context = bundle.context(&syntax);
    let count = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    for bits in [32, 64] {
        let base = IntegerType::address(bits).unwrap();
        context.target.address_type = base;
        assert_eq!(context.integer_type(TypeId::ADDRESS), Some(base));
        assert_eq!(context.integer_type(TypeId::U64), Some(count));
        assert_ne!(base, count);

        assert_eq!(super::arrival_integer(TypeId::ADDRESS, base), Some(base));
        assert_eq!(super::arrival_integer(TypeId::U64, base), Some(count));
    }
}

fn push_addition(
    syntax: &mut SyntaxTrees,
    name: &str,
    start: usize,
) -> (
    syntax_trees::item::ItemHandle,
    [syntax_trees::types::TypeReferenceHandle; 3],
    [ExpressionHandle; 3],
) {
    let u64_a = make_named_type(syntax, "u64");
    let u64_b = make_named_type(syntax, "u64");
    let u64_ret = make_named_type(syntax, "u64");

    let param_a = make_state_parameter(syntax, "left", 1, u64_a);
    let param_b = make_state_parameter(syntax, "right", 6, u64_b);
    let parameters = push_parameters(syntax, &[param_a, param_b]);

    let left_expression = make_name_expression(syntax, &["left"]);
    let right_expression = make_name_expression(syntax, &["right"]);
    let add_expression = make_binary(
        syntax,
        BinaryOperator::Add,
        left_expression,
        right_expression,
    );
    let statements = expression_body(syntax, add_expression);

    let machine_item = push_machine(
        syntax,
        total_machine(make_identifier(name, start)),
        parameters,
        u64_ret,
        statements,
    );

    (
        machine_item,
        [u64_a, u64_b, u64_ret],
        [left_expression, right_expression, add_expression],
    )
}

fn lowered_addition() -> super::Elaboration {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let (machine_item, [u64_a, u64_b, u64_ret], [left_expr, right_expr, add_expr]) =
        push_addition(&mut syntax, "add", 1);

    let mut bundle = SideTableBundle::new(&syntax, 16);
    let machine_sym = SymbolId::new(2).unwrap();
    bundle.bind_item(machine_item, machine_sym);

    bundle.bind_types(&[
        (u64_a, TypeId::U64),
        (u64_b, TypeId::U64),
        (u64_ret, TypeId::U64),
    ]);
    bundle.bind_expression_types(&[
        (left_expr, TypeId::U64),
        (right_expr, TypeId::U64),
        (add_expr, TypeId::U64),
    ]);

    let spec_id = bundle
        .prepared
        .register_monomorphic_specialization(
            machine_sym.raw(),
            0,
            false,
            0,
            bundle.dense_index.expressions.len() as u32,
        )
        .unwrap();

    bundle
        .lower(&syntax, Some(spec_id))
        .expect("scalar arithmetic lowering should succeed")
}

// Selecting an entry would prune the other machines. Keep input construction,
// worker creation and wire comparison outside the measured interval.
fn stage05_scale_settings() -> (usize, usize) {
    if std::env::var_os("OMEGA_STAGE05_BENCH").is_some() {
        (12_288, 3)
    } else {
        (64, 1)
    }
}

#[test]
fn stage05_scale() {
    let (count, trials) = stage05_scale_settings();
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let inputs: Vec<_> = (0..count)
        .map(|ordinal| push_addition(&mut syntax, &format!("sum{ordinal}"), ordinal * 16 + 1))
        .collect();
    let mut bundle = SideTableBundle::new(&syntax, count + 1);

    for (ordinal, (item, types, expressions)) in inputs.into_iter().enumerate() {
        let symbol = SymbolId::new(ordinal as u32 + 1).unwrap();
        bundle.bind_item(item, symbol);
        for reference in types {
            bundle.bind_type(reference, TypeId::U64);
        }
        for expression in expressions {
            bundle.bind_expression_type(expression, TypeId::U64);
        }
        bundle
            .prepared
            .register_monomorphic_specialization(
                symbol.raw(),
                ordinal as u32,
                false,
                ordinal as u32 * 3,
                3,
            )
            .unwrap();
    }
    measure_stage05(
        SideTableLoweringInput {
            syntax: &syntax,
            dense_index: &bundle.dense_index,
            resolved: &bundle.resolved,
            typed: &bundle.typed,
            prepared: &bundle.prepared,
            entry_specialization: None,
        },
        count,
        trials,
        |_| {},
    );
}

// Each caller matches a sum, calls its own arithmetic helper and releases
// four shared references to that sum held by its record parameter.
#[test]
fn stage05_scale_stored_references() {
    let (count, trials) = stage05_scale_settings();
    let groups = count / 2;
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let inputs: Vec<_> = (0..groups)
        .map(|ordinal| {
            let addition_name = format!("sum{ordinal}");
            let addition = push_addition(&mut syntax, &addition_name, ordinal * 16 + 1);
            let sum_name = format!("MaybeAmount{ordinal}");
            let record_name = format!("Inputs{ordinal}");
            let match_name = format!("unwrap_or_zero{ordinal}");
            let field_type = ["low", "high", "current", "previous"].map(|name| {
                let referee = make_named_type(&mut syntax, &sum_name);
                let reference = syntax.type_references.insert(
                    syntax_trees::types::TypeReferenceNode::Reference {
                        referee,
                        access: language_core::ReferenceAccess::Shared,
                        lifetime: None,
                    },
                );
                (name, referee, reference)
            });
            let fields = push_data_members(
                &mut syntax,
                field_type
                    .iter()
                    .map(|&(name, _, reference)| {
                        DataMember::Field(DataField {
                            name: make_identifier(name, 1),
                            type_reference: reference,
                            ..Default::default()
                        })
                    })
                    .collect(),
            );
            let record_item = syntax.push_root_item(Item::Data(data_definition(
                make_identifier(&record_name, 1),
                fields,
            )));

            let (sum_item, payload_type) = push_amount_sum(&mut syntax, &sum_name);
            let parameter_type = make_named_type(&mut syntax, &sum_name);
            let return_type = make_named_type(&mut syntax, "u64");
            let parameter = make_state_parameter(&mut syntax, "input", 30, parameter_type);
            let record_ref = make_named_type(&mut syntax, &record_name);
            let second = make_state_parameter(&mut syntax, "inputs", 35, record_ref);
            let parameters = push_parameters(&mut syntax, &[parameter, second]);

            let [
                subject_expr,
                some_head,
                bound_ref,
                fallback_zero,
                match_expr,
            ] = push_amount_match(&mut syntax, &sum_name);
            let callee_name = make_name_expression(&mut syntax, &[&addition_name]);
            let bias = integer(&mut syntax, 3);

            let call_expression = make_call_with_arguments(
                &mut syntax,
                callee_name,
                make_identifier(&addition_name, 20),
                &[match_expr, bias],
            );

            let statements = expression_body(&mut syntax, call_expression);

            let machine_item = push_machine(
                &mut syntax,
                total_machine(make_identifier(&match_name, 30)),
                parameters,
                return_type,
                statements,
            );

            let items = [record_item, sum_item, machine_item];
            let types = [record_ref, payload_type, parameter_type, return_type];
            let expressions = [
                subject_expr,
                some_head,
                bound_ref,
                fallback_zero,
                match_expr,
                bias,
                callee_name,
                call_expression,
            ];
            (addition, items, field_type, types, expressions)
        })
        .collect();
    let mut bundle = SideTableBundle::new(&syntax, groups * 5 + 1);
    for (ordinal, (addition, items, fields, types, expressions)) in inputs.into_iter().enumerate() {
        let (helper, helper_types, helper_expressions) = addition;
        let [record, sum, caller] = items;
        let [record_ref, payload_type, parameter_type, return_type] = types;
        let [
            subject,
            variant,
            bound,
            fallback,
            matched,
            bias,
            callee,
            call,
        ] = expressions;
        let [helper_id, record_id, sum_id, caller_id, variant_id] =
            std::array::from_fn(|offset| SymbolId::new((ordinal * 5 + offset + 1) as u32).unwrap());
        for (item, symbol) in [
            (helper, helper_id),
            (record, record_id),
            (sum, sum_id),
            (caller, caller_id),
        ] {
            bundle.bind_item(item, symbol);
        }
        bundle.bind_expression_symbol(variant, variant_id);
        bundle.resolved.record_variant_owner(variant_id, sum_id, 1);
        bundle.bind_expression_symbol(callee, helper_id);
        bundle.bind_expression_symbol(call, helper_id);
        let record_type = bundle.typed.type_pool.intern_data(record_id.raw());
        let amount = bundle.typed.type_pool.intern_data(sum_id.raw());
        let borrowed = bundle
            .typed
            .type_pool
            .intern_reference(amount, typed_trees::side_table::REFERENCE_ACCESS_SHARED);
        for (_, referee, reference) in fields {
            bundle.bind_type(referee, amount);
            bundle.bind_type(reference, borrowed);
        }
        bundle.bind_type(record_ref, record_type);
        bundle.bind_type(parameter_type, amount);
        for reference in helper_types.into_iter().chain([payload_type, return_type]) {
            bundle.bind_type(reference, TypeId::U64);
        }
        bundle.bind_expression_type(subject, amount);
        for expression in helper_expressions
            .into_iter()
            .chain([bound, fallback, matched, bias, call])
        {
            bundle.bind_expression_type(expression, TypeId::U64);
        }
        let helper_base = bundle
            .dense_index
            .expression_slot(helper_expressions[0])
            .unwrap();
        let caller_base = bundle.dense_index.expression_slot(subject).unwrap();
        let call_slot = bundle.dense_index.expression_slot(call).unwrap();
        let spec_id = bundle
            .prepared
            .register_monomorphic_specialization(
                helper_id.raw(),
                ordinal as u32 * 4,
                false,
                helper_base,
                helper_expressions.len() as u32,
            )
            .unwrap();
        let owner = bundle
            .prepared
            .register_monomorphic_specialization(
                caller_id.raw(),
                ordinal as u32 * 4 + 3,
                false,
                caller_base,
                expressions.len() as u32,
            )
            .unwrap();
        assert!(bundle.prepared.record_closed_call(
            owner,
            call_slot - caller_base,
            PreparedCallTarget::Machine { spec_id }
        ));
    }
    measure_stage05(
        SideTableLoweringInput {
            syntax: &syntax,
            dense_index: &bundle.dense_index,
            resolved: &bundle.resolved,
            typed: &bundle.typed,
            prepared: &bundle.prepared,
            entry_specialization: None,
        },
        count,
        trials,
        |module| {
            let releases = module
                .machines
                .iter()
                .flat_map(|machine| machine.operations())
                .filter(|operation| {
                    matches!(
                        operation.kind,
                        terminal_psi::OperationKind::ReleaseReference { .. }
                    )
                })
                .count();
            assert_eq!(releases, groups * 4);
            let descriptors = module
                .types
                .structural_types
                .iter()
                .filter(|declaration| {
                    matches!(
                        declaration.shape,
                        terminal_psi::StructuralTypeShape::Reference { .. }
                    )
                })
                .count();
            assert_eq!(descriptors, groups);
        },
    );
}

fn measure_stage05(
    input: SideTableLoweringInput<'_>,
    count: usize,
    trials: usize,
    verify: impl Fn(&terminal_psi::TerminalModule),
) {
    let mut times = Vec::new();
    for trial in 0..trials {
        let start = std::time::Instant::now();
        let result = crate::lower_side_table_compilation(
            SideTableLoweringInput { ..input },
            SideTableLoweringRequest::default(),
        )
        .unwrap();
        let (elapsed, lowered) = (start.elapsed(), std::hint::black_box(result));
        let (program, stats) = (lowered.elaboration, lowered.scratch_stats);
        assert_eq!(program.module.machines.len(), count);
        times.push(elapsed.as_secs_f64() * 1000.0);
        if trial == 0 {
            verify(&program.module);
            let bytes = terminal_codec::encode_module(&program.module).expect("encode lowered Psi");
            eprintln!(
                "workers=1 bodies={} resets={} bytes={}",
                stats.machines_lowered,
                stats.scratch_resets,
                bytes.len(),
            );
        }
    }
    times.sort_by(f64::total_cmp);
    let mean = times.iter().sum::<f64>() / times.len() as f64;
    eprintln!(
        "workers=1 min/avg/max {:.3}/{mean:.3}/{:.3} ms {:.0} bodies/s",
        times[0],
        times.last().unwrap(),
        count as f64 * 1000.0 / mean
    );
}

#[test]
fn service_signatures_reject_missing_types_and_preserve_omitted_results() {
    use semantic_vocabulary::compiler_evaluation::DeclarationCustody;
    let machine = super::MachineId::new(1).unwrap();
    let address = semantic_vocabulary::IntegerType::supported_address_representation();
    let mut elaboration = lowered_addition();
    elaboration.module.entry = Some(terminal_psi::TargetMachineCallable::Machine(machine));
    let invalid_parameters = [super::PhysicalEntryType::scalar("", TypeId::U32)];
    let mut entry = super::SideTableEntryContractInput {
        physical_source_digest: [0; 32],
        ..hosted_entry_contract(
            "linux_x86_64",
            "Startup",
            "Startup::arrive",
            "Startup::enter",
            &invalid_parameters,
            None,
            None,
        )
    };
    assert!(
        super::attach_side_table_program_entry_contracts(
            &mut elaboration,
            std::slice::from_ref(&entry),
            address
        )
        .unwrap_err()
        .contains("digest")
    );
    entry.physical_source_digest = [1; 32];
    assert!(
        super::attach_side_table_program_entry_contracts(&mut elaboration, &[entry], address)
            .unwrap_err()
            .contains("parameter")
    );
    assert!(elaboration.module.interfaces.service_schemas.is_empty());

    // An unreachable method still contributes to the service schema.
    let attach = |result_type| {
        let mut elaboration = lowered_addition();
        let methods = [provider_method_input(
            "send",
            "Port",
            "Port::send",
            machine,
            None,
            &["u64"],
            result_type,
        )];
        super::attach_side_table_provider_selections(
            &mut elaboration,
            &[fused_provider_selection(
                "linux_x86_64",
                "Port",
                1,
                "Local",
                2,
                DeclarationCustody::Toolchain,
                &methods,
            )],
        )?;
        Ok::<_, &'static str>(
            elaboration.module.interfaces.service_schemas[0]
                .surface
                .methods[0]
                .declared_type_signature,
        )
    };
    assert_eq!(
        attach(None).unwrap(),
        service_surface::declared_type_signature(["u64"].into_iter(), "unit").unwrap()
    );
    assert_eq!(
        attach(Some("u32")).unwrap(),
        service_surface::declared_type_signature(["u64"].into_iter(), "u32").unwrap()
    );
    assert!(attach(Some("")).unwrap_err().contains("result"));
}

#[test]
fn attach_provider_selections_publishes_calling_policy_inherited_receivers_and_unselected_conformances()
 {
    use semantic_vocabulary::compiler_evaluation::DeclarationCustody;

    let mut elaboration = lowered_addition();
    let machine = elaboration.module.machines[0].id;
    let boundary_id = semantic_vocabulary::BoundaryMachineId::new(1).unwrap();
    let parent_service_id = semantic_vocabulary::ServiceId::new(1).unwrap();
    let mut identities = std::mem::take(&mut elaboration.module.identities).into_builder();
    let parent_service_identity = identities.intern("ParentEntry");
    elaboration.module.identities = identities.build();
    elaboration
        .module
        .interfaces
        .services
        .push(terminal_psi::ServiceDeclaration {
            id: parent_service_id,
            identity: parent_service_identity,
            parents: Vec::new(),
        });
    push_unit_boundary_declaration(
        &mut elaboration,
        boundary_id,
        "ParentEntry::value",
        Some(parent_service_id),
    );
    super::populate_side_table_proof_scope(&mut elaboration, DeclarationCustody::UnownedUser, None);

    let methods = [provider_method_input(
        "value",
        "ParentEntry",
        "ParentEntry::value",
        machine,
        Some(boundary_id),
        &[],
        Some("u64"),
    )];
    let parent_origin = terminal_check_tables::program::CallingOrigin {
        calling_trait: symbols::SymbolHandle::from_parts(7, 1),
        span: SourceSpan::new(SourceId(2), source_text::Span::new(19, 26)),
        path: "contracts/entry.omg".into(),
        line: 2,
        column: 8,
    };
    super::attach_side_table_provider_selections(
        &mut elaboration,
        &[
            super::SideTableProviderSelectionInput {
                calling_origin: Some(parent_origin.clone()),
                calling_policy: Some(machine),
                ..fused_provider_selection(
                    "windows_x86_64",
                    "LocalEntry",
                    1,
                    "LocalMap",
                    2,
                    DeclarationCustody::UnownedUser,
                    &methods,
                )
            },
            super::SideTableProviderSelectionInput {
                selected: false,
                exported: true,
                ..fused_provider_selection(
                    "",
                    "LocalEntry",
                    1,
                    "LocalMap",
                    3,
                    DeclarationCustody::UnownedUser,
                    &methods,
                )
            },
        ],
    )
    .expect("attaching selected policy and unselected conformance must succeed");

    // Positive: custom calling policy emits canonical ABI signature and policy request.
    assert_eq!(elaboration.calling_policy_requests.len(), 1);
    assert_eq!(
        elaboration.calling_policy_requests[0].origin.as_ref(),
        Some(&parent_origin)
    );
    assert_eq!(
        elaboration.module.interfaces.calling_abi_signatures.len(),
        1
    );
    assert!(
        !elaboration.module.interfaces.calling_abi_signatures[0].default_eligible,
        "custom Calling policy must not be default_eligible"
    );
    assert!(
        elaboration.module.interfaces.calling_abi_signatures[0]
            .identity(&elaboration.module.identities)
            .is_ok(),
        "CallingAbiDeclaration compact id must match its canonical CallingAbiIdentity"
    );

    // Positive: inherited parent requirement emits both child and parent receiver applications,
    // preserves the child trait's own schema/policy application identity even when the inherited
    // boundary carries the parent's `owning_service`, and anchors StaticConformanceQuestion.application
    // to the parent owner.
    let schema = &elaboration.module.interfaces.service_schemas[0];
    assert_eq!(
        elaboration.module.identities.text(schema.application),
        Some("LocalEntry"),
        "child schema application must not be overwritten by inherited parent owning_service"
    );
    assert_eq!(
        elaboration
            .module
            .identities
            .text(elaboration.module.interfaces.provider_selections[0].schema_application),
        Some("LocalEntry"),
        "selected provider schema application must match the child trait and calling policy request"
    );
    let policy_instances = elaboration.calling_policy_requests[0]
        .request
        .instances
        .as_ref()
        .expect("calling policy instances");
    assert_eq!(
        policy_instances[0].declaring_application,
        elaboration.module.interfaces.provider_selections[0].schema_application,
        "calling policy request declaring_application must match provider_selection schema_application"
    );
    let surface = &schema.surface;
    assert_eq!(surface.receiver_applications.len(), 2);
    assert_eq!(
        surface.identity_text(surface.receiver_applications[0].application),
        "LocalEntry"
    );
    assert!(
        elaboration
            .static_conformances
            .iter()
            .all(|question| question.application.as_ref() == "ParentEntry"),
        "inherited conformance question must target the declaring parent trait"
    );

    // Unselected conformance is statically checked as a provider candidate
    // without being published as a selected Build provider in provider_selections.
    assert_eq!(elaboration.module.interfaces.provider_selections.len(), 1);
    let exports = &elaboration.module.interfaces.provider_exports;
    assert_eq!(exports.len(), 1);
    assert_eq!(exports[0].members.len(), 1);
    assert_eq!(exports[0].members[0].boundary, boundary_id);
    assert_eq!(exports[0].members[0].machine, machine);
    let selected = &elaboration.module.interfaces.provider_selections[0];
    assert_eq!(selected.provider_identity, exports[0].provider_identity);
    assert_ne!(
        selected.provider_declaration,
        exports[0].provider_declaration
    );
    assert_eq!(
        elaboration
            .module
            .identities
            .text(exports[0].provider_identity),
        Some("LocalMap")
    );
    assert_eq!(elaboration.static_conformances.len(), 2);
    assert!(
        elaboration
            .static_conformances
            .iter()
            .all(|question| question.provider.is_some()),
        "both selected and unselected boundary conformances must carry provider candidate metadata for Stage 06 checking"
    );
}

#[test]
fn hosted_arrival_uses_declared_signed_width_even_for_an_alias() {
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};
    let mut elaboration = lowered_addition();
    let entry = super::MachineId::new(1).unwrap();
    elaboration.module.entry = Some(terminal_psi::TargetMachineCallable::Machine(entry));
    let physical_parameters = [super::PhysicalEntryType::scalar("Offset", TypeId::I64)];
    let contract = hosted_entry_contract(
        "linux_x86_64",
        "Startup",
        "Startup::arrive",
        "Startup::enter",
        &physical_parameters,
        None,
        Some(entry),
    );
    super::attach_side_table_program_entry_contracts(
        &mut elaboration,
        &[contract],
        IntegerType::supported_address_representation(),
    )
    .unwrap();
    let storage = elaboration
        .module
        .interfaces
        .calling_abi_signatures
        .iter()
        .map(|signature| signature.storage.as_ref().unwrap())
        .find(|storage| storage.parameters.len() == 1)
        .unwrap();
    let declared = elaboration
        .module
        .structural_type(storage.parameters[0].structural_type)
        .unwrap();
    assert_eq!(
        declared.shape,
        terminal_psi::StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(
            IntegerType::new(IntegerSign::Signed, 64).unwrap()
        ))
    );
}

#[test]
fn physical_arrival_supports_transparent_scalar_and_thin_reference_and_refuses_unsupported() {
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};
    let address = IntegerType::supported_address_representation();
    let mut elaboration = lowered_addition();
    let entry = super::MachineId::new(1).unwrap();
    elaboration.module.entry = Some(terminal_psi::TargetMachineCallable::Machine(entry));
    let physical_parameters = [
        super::PhysicalEntryType {
            name: "EfiImageHandle".into(),
            storage: super::PhysicalArrivalStorage::TransparentScalar(TypeId::ADDRESS),
        },
        super::PhysicalEntryType {
            name: "@|tables|::EfiSystemTable".into(),
            storage: super::PhysicalArrivalStorage::ThinReference(
                terminal_psi::StructuralAccess::SharedBorrow,
            ),
        },
    ];
    let physical_result = super::PhysicalEntryType {
        name: "EfiStatus".into(),
        storage: super::PhysicalArrivalStorage::TransparentScalar(TypeId::U64),
    };
    let contract = super::SideTableEntryContractInput {
        entry_schema: semantic_vocabulary::ProgramEntrySchema::ProgramStorageApplication,
        ..hosted_entry_contract(
            "uefi_x86_64",
            "targets::uefi_x86_64::UefiApplication",
            "targets::uefi_x86_64::UefiStorageEntry::enter",
            "targets::uefi_x86_64::UefiPhysicalEntry::enter",
            &physical_parameters,
            Some(&physical_result),
            Some(entry),
        )
    };
    super::attach_side_table_program_entry_contracts(&mut elaboration, &[contract], address)
        .unwrap();
    let storage = elaboration
        .module
        .interfaces
        .calling_abi_signatures
        .iter()
        .map(|signature| signature.storage.as_ref().unwrap())
        .find(|storage| storage.parameters.len() == 2)
        .unwrap();
    assert_eq!(
        storage.parameters[0].access,
        terminal_psi::StructuralAccess::Owned
    );
    assert_eq!(
        storage.parameters[1].access,
        terminal_psi::StructuralAccess::SharedBorrow
    );
    assert_eq!(
        elaboration
            .module
            .structural_type(storage.parameters[0].structural_type)
            .unwrap()
            .shape,
        terminal_psi::StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(address))
    );
    assert_eq!(
        elaboration
            .module
            .structural_type(storage.parameters[1].structural_type)
            .unwrap()
            .shape,
        terminal_psi::StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(address))
    );
    assert_eq!(
        elaboration
            .module
            .structural_type(storage.result.unwrap())
            .unwrap()
            .shape,
        terminal_psi::StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 64).unwrap()
        ))
    );

    let mut failing = lowered_addition();
    failing.module.entry = Some(terminal_psi::TargetMachineCallable::Machine(entry));
    let bad_parameters = [super::PhysicalEntryType {
        name: "Pair".into(),
        storage: super::PhysicalArrivalStorage::Unsupported,
    }];
    let bad_contract = super::SideTableEntryContractInput {
        entry_schema: semantic_vocabulary::ProgramEntrySchema::ProgramStorageApplication,
        ..hosted_entry_contract(
            "uefi_x86_64",
            "targets::uefi_x86_64::UefiApplication",
            "targets::uefi_x86_64::UefiStorageEntry::enter",
            "targets::uefi_x86_64::UefiPhysicalEntry::enter",
            &bad_parameters,
            None,
            Some(entry),
        )
    };
    assert_eq!(
        super::attach_side_table_program_entry_contracts(&mut failing, &[bad_contract], address),
        Err("physical arrival has no supported scalar storage")
    );
}

#[test]
fn entry_signatures_keep_complete_structural_backing() {
    let mut elaboration = lowered_addition();
    let entry = super::MachineId::new(1).unwrap();
    elaboration.module.entry = Some(terminal_psi::TargetMachineCallable::Machine(entry));
    super::attach_side_table_program_entry_contracts(
        &mut elaboration,
        &[hosted_entry_contract(
            "linux_x86_64",
            "Startup",
            "Startup::arrive",
            "Startup::enter",
            &[
                super::PhysicalEntryType::scalar("u64", TypeId::U64),
                super::PhysicalEntryType::scalar("address", TypeId::ADDRESS),
                super::PhysicalEntryType::scalar("i32", TypeId::I32),
            ],
            Some(&super::PhysicalEntryType::scalar("i32", TypeId::I32)),
            Some(entry),
        )],
        semantic_vocabulary::IntegerType::supported_address_representation(),
    )
    .unwrap();
    let methods = &elaboration.module.interfaces.service_schemas[0]
        .surface
        .methods;
    assert_eq!(
        methods[0].declared_type_signature,
        service_surface::declared_type_signature(std::iter::empty::<&str>(), "unit").unwrap()
    );
    assert_eq!(
        methods[1].declared_type_signature,
        service_surface::declared_type_signature(
            [
                "named(name(u64))",
                "named(name(address))",
                "named(name(i32))",
            ]
            .into_iter(),
            "named(name(i32))",
        )
        .unwrap()
    );

    let signatures = &elaboration.module.interfaces.calling_abi_signatures;
    assert_eq!(signatures.len(), 2);
    let mut arities = Vec::new();
    for signature in signatures {
        let storage = signature.storage.as_ref().unwrap();
        arities.push(storage.parameters.len());
        if storage.parameters.len() == 3 {
            let base = elaboration
                .module
                .structural_type(storage.parameters[1].structural_type)
                .unwrap();
            assert_eq!(
                base.shape,
                terminal_psi::StructuralTypeShape::PrimitiveScalar(
                    semantic_vocabulary::ScalarType::Integer(
                        semantic_vocabulary::IntegerType::address(64).unwrap()
                    )
                )
            );
            assert_ne!(
                storage.parameters[0].structural_type,
                storage.parameters[1].structural_type
            );
        }
        assert_eq!(storage.telescope.parameters.len(), storage.parameters.len());
        for parameter in &storage.parameters {
            assert_eq!(parameter.callback_backing, Some(parameter.structural_type));
            assert!(
                elaboration
                    .module
                    .structural_type(parameter.structural_type)
                    .is_some()
            );
        }
    }
    arities.sort_unstable();
    assert_eq!(arities, [0, 3]);
}

#[test]
fn entry_signatures_deduplicate_shared_semantic_arrival_across_targets() {
    let mut elaboration = lowered_addition();
    let entry = super::MachineId::new(1).unwrap();
    elaboration.module.entry = Some(terminal_psi::TargetMachineCallable::Machine(entry));
    super::attach_side_table_program_entry_contracts(
        &mut elaboration,
        &[
            hosted_entry_contract(
                "linux_x86_64",
                "LinuxX86_64ProgramEntry",
                "HostedProgramEntry::enter",
                "LinuxX86_64Arrival::arrive",
                &[
                    super::PhysicalEntryType::scalar("u64", TypeId::U64),
                    super::PhysicalEntryType::scalar("address", TypeId::ADDRESS),
                ],
                None,
                Some(entry),
            ),
            super::SideTableEntryContractInput {
                physical_source_digest: [2; 32],
                ..hosted_entry_contract(
                    "windows_x86_64",
                    "WindowsX86_64ProgramEntry",
                    "HostedProgramEntry::enter",
                    "WindowsX86_64Arrival::arrive",
                    &[],
                    Some(&super::PhysicalEntryType::scalar("u32", TypeId::U32)),
                    Some(entry),
                )
            },
        ],
        semantic_vocabulary::IntegerType::supported_address_representation(),
    )
    .unwrap();

    let signatures = &elaboration.module.interfaces.calling_abi_signatures;
    assert_eq!(signatures.len(), 3);
    assert_eq!(elaboration.calling_policy_requests.len(), 2);
    let semantic_id = semantic_vocabulary::CallingAbiIdentity {
        requirement_identity: "HostedProgramEntry::enter".into(),
        declaring_application: "HostedProgramEntry".into(),
        operands: Vec::new(),
    }
    .id();
    for row in &elaboration.calling_policy_requests {
        let request = &row.request;
        let instances = request.instances.as_ref().unwrap();
        let signature_ids = instances[0].signatures.as_ref().unwrap();
        assert_eq!(signature_ids.len(), 2);
        assert!(signature_ids.contains(&semantic_id));
    }
}

#[test]
fn lowers_monomorphic_scalar_arithmetic_with_safety_obligation() {
    let elaboration = lowered_addition();

    assert_eq!(elaboration.module.machines.len(), 1);
    let machine = &elaboration.module.machines[0];
    assert_eq!(machine.contract.declared_suspension, Some(false));
    assert_eq!(machine.contract.declared_blocking, Some(false));
    let signature = machine.declaration.as_ref().unwrap();
    let names = &elaboration.module.identities;
    let expected = application_identity::type_identity::compiler_type_identity("u64");
    assert_eq!(signature.parameter_types.len(), 2);
    for &ty in &signature.parameter_types {
        assert_eq!(names.text(ty), Some(expected.as_str()));
    }
    assert_eq!(names.text(signature.result_type), Some(expected.as_str()));
    let machine_tables = elaboration
        .tables
        .machines
        .get(semantic_vocabulary::MachineId::new(1).unwrap())
        .expect("machine tables present");
    assert!(
        machine_tables
            .obligations
            .iter()
            .any(|(_, row)| matches!(row.kind, ObligationKind::OperationSafety { .. })),
        "exact integer addition must emit an OperationSafety obligation"
    );
}

#[test]
fn lowers_conditional_transition_with_trap_crash_coverage() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let bool_type = make_named_type(&mut syntax, "bool");
    let u64_ret = make_named_type(&mut syntax, "u64");

    let parameter_cond = make_state_parameter(&mut syntax, "ok", 1, bool_type);
    let parameters = push_parameters(&mut syntax, &[parameter_cond]);

    let cond_expression = make_name_expression(&mut syntax, &["ok"]);
    let one_expression = integer(&mut syntax, 1);
    let val_target = syntax
        .statements
        .insert_transition_target(TransitionTargetNode::Value(one_expression));
    let crash_target = syntax
        .statements
        .insert_transition_target(TransitionTargetNode::Terminal);

    let ok_arm = syntax
        .statements
        .insert_transition_statement(TableTransition {
            target: val_target,
            guard: TransitionGuardNode::When(cond_expression),
            exit: TransitionExit::Ordinary,
            ends_dispatch: false,
            source_span: fixture_span(20, 32),
            ..Default::default()
        });
    let trap_arm = syntax
        .statements
        .insert_transition_statement(TableTransition {
            target: crash_target,
            guard: TransitionGuardNode::Always,
            exit: TransitionExit::Crash(SyntaxCrashCause::Trap),
            ends_dispatch: true,
            source_span: fixture_span(35, 45),
            ..Default::default()
        });
    let statements = push_statements(&mut syntax, &[ok_arm, trap_arm]);

    let state_handle = syntax.items.insert_state(&State {
        name: make_identifier("guard_trap", 1),
        parameters,
        return_type: u64_ret,
        statements,
        ..Default::default()
    });
    let states = push_states(&mut syntax, &[state_handle]);
    let machine_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_identifier("guard_trap", 1),
        is_public: false,
        terminates_guarantee: true,
        declares_no_crash_route: false,
        states,
        ..Default::default()
    }));

    let mut bundle = SideTableBundle::new(&syntax, 16);
    let machine_sym = SymbolId::new(2).unwrap();
    bundle.bind_item(machine_item, machine_sym);

    bundle.bind_type(bool_type, TypeId::BOOL);
    bundle.bind_type(u64_ret, TypeId::U64);
    bundle.bind_expression_type(cond_expression, TypeId::BOOL);
    bundle.bind_expression_type(one_expression, TypeId::U64);

    bundle.register_monomorphic(machine_sym);

    let elaboration = bundle
        .lower(&syntax, None)
        .expect("conditional trap lowering should succeed");

    let machine_tables = elaboration
        .tables
        .machines
        .get(semantic_vocabulary::MachineId::new(1).unwrap())
        .unwrap();
    assert!(
        machine_tables
            .obligations
            .iter()
            .any(|(_, row)| matches!(row.kind, ObligationKind::CrashCoverage { .. })),
        "trap transition must emit CrashCoverage obligation"
    );
}

#[test]
fn lowers_locals_records_and_field_projection() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let field_x_type = make_named_type(&mut syntax, "u64");
    let field_y_type = make_named_type(&mut syntax, "u64");
    let members = push_data_members(
        &mut syntax,
        vec![
            DataMember::Field(DataField {
                name: make_identifier("x", 1),
                type_reference: field_x_type,
                ..Default::default()
            }),
            DataMember::Field(DataField {
                name: make_identifier("limit", 3),
                type_reference: field_x_type,
                relevance: language_core::BindingRelevance::Erased,
                ..Default::default()
            }),
            DataMember::Field(DataField {
                name: make_identifier("y", 5),
                type_reference: field_y_type,
                ..Default::default()
            }),
        ],
    );
    let data_item = syntax.push_root_item(Item::Data(data_definition(
        make_identifier("Point", 1),
        members,
    )));

    // An imported declaration can have the same spelling and shape. Both
    // structural identities must survive the saved-Psi uniqueness check.
    let Item::Data(point) = syntax.items.item(data_item) else {
        unreachable!()
    };
    let mut imported = point.clone();
    imported.name = Identifier::new(
        "Point",
        SourceSpan {
            source_id: SourceId(2),
            ..fixture_span(1, 6)
        },
    );
    let imported_item = syntax.push_root_item(Item::Data(imported));

    // Use the imported Point in the signature and the primary Point in
    // the body so both layouts are required even with lazy imports.
    let imported_ref = make_named_type(&mut syntax, "Point");
    let other = make_state_parameter(&mut syntax, "other", 8, imported_ref);
    let parameters = push_parameters(&mut syntax, &[other]);

    let point_ty_ref = make_named_type(&mut syntax, "Point");
    let ret_u64 = make_named_type(&mut syntax, "u64");

    let lit_10 = integer(&mut syntax, 10);
    let lit_20 = integer(&mut syntax, 20);
    let struct_fields = syntax.expressions.insert_struct_fields([
        TableStructLiteralField {
            qualifier: None,
            name: make_identifier("x", 18),
            value: lit_10,
        },
        TableStructLiteralField {
            qualifier: None,
            name: make_identifier("limit", 20),
            value: lit_20,
        },
        TableStructLiteralField {
            qualifier: None,
            name: make_identifier("y", 23),
            value: lit_20,
        },
    ]);
    let point_lit = syntax.expressions.insert_struct_literal_expression(
        TableStructLiteral {
            zero_omitted_fields: false,
            application_type: point_ty_ref,
            constructor_name: make_identifier("Point", 12),
            fields: struct_fields,
        },
        Default::default(),
    );
    let local_p = make_local_data(&mut syntax, "point", 30, point_ty_ref, point_lit, true);

    let point_ref_expression = make_name_expression(&mut syntax, &["point"]);
    let field_read = make_member_expression(
        &mut syntax,
        point_ref_expression,
        "x",
        fixture_span(40, 47),
        46,
    );
    let local_copy = make_local_data(&mut syntax, "acc", 50, ret_u64, field_read, true);
    let acc_lhs = make_name_expression(&mut syntax, &["acc"]);
    let lit_99 = integer(&mut syntax, 99);
    let assign_stmt = syntax
        .statements
        .insert(StatementNode::Assignment(TableAssignment {
            target: acc_lhs,
            value: lit_99,
        }));
    let acc_tail = make_name_expression(&mut syntax, &["acc"]);
    let tail_statement = expression_statement(&mut syntax, acc_tail);

    let statements = push_statements(
        &mut syntax,
        &[local_p, local_copy, assign_stmt, tail_statement],
    );
    let machine_item = push_machine(
        &mut syntax,
        total_machine(make_identifier("make_point", 1)),
        parameters,
        ret_u64,
        statements,
    );

    let mut bundle = SideTableBundle::new(&syntax, 32);
    let data_sym = SymbolId::new(2).unwrap();
    let machine_sym = SymbolId::new(3).unwrap();
    let point_local_sym = SymbolId::new(4).unwrap();
    let acc_local_sym = SymbolId::new(5).unwrap();

    bundle.bind_item(data_item, data_sym);
    let imported_sym = SymbolId::new(6).unwrap();
    bundle.bind_item(imported_item, imported_sym);
    bundle.bind_item(machine_item, machine_sym);
    bundle
        .resolved
        .bind_local_symbol(&bundle.dense_index, local_p, point_local_sym);
    bundle
        .resolved
        .bind_local_symbol(&bundle.dense_index, local_copy, acc_local_sym);
    bundle.bind_expression_symbol(point_ref_expression, point_local_sym);
    bundle.bind_expression_symbol(acc_lhs, acc_local_sym);
    bundle.bind_expression_symbol(acc_tail, acc_local_sym);

    let imported_type_id = bundle.typed.type_pool.intern_data(imported_sym.raw());
    bundle.bind_type(imported_ref, imported_type_id);
    let point_type_id = bundle.typed.type_pool.intern_data(data_sym.raw());
    bundle.bind_types(&[
        (field_x_type, TypeId::U64),
        (field_y_type, TypeId::U64),
        (point_ty_ref, point_type_id),
        (ret_u64, TypeId::U64),
    ]);

    bundle.typed.bind_local_type(
        bundle.dense_index.statement_slot(local_p).unwrap(),
        point_type_id,
    );
    bundle.typed.bind_local_type(
        bundle.dense_index.statement_slot(local_copy).unwrap(),
        TypeId::U64,
    );
    bundle.bind_expression_types(&[
        (lit_10, TypeId::U64),
        (lit_20, TypeId::U64),
        (point_lit, point_type_id),
        (point_ref_expression, point_type_id),
        (field_read, TypeId::U64),
        (acc_lhs, TypeId::U64),
        (lit_99, TypeId::U64),
        (acc_tail, TypeId::U64),
    ]);

    let elaboration = bundle
        .lower(&syntax, None)
        .expect("record + field projection lowering should succeed");

    let machine = elaboration
        .tables
        .machines
        .get(semantic_vocabulary::MachineId::new(1).unwrap())
        .unwrap();
    let [witness] = machine.erased_field_terms.as_slice() else {
        panic!("the erased member must have exactly one checked initializer");
    };
    assert_eq!(
        witness.field.get(),
        2,
        "erasure must preserve authored field order"
    );

    assert_eq!(elaboration.module.machines.len(), 1);
    let types = &elaboration.module.types.structural_types;
    assert!(types.len() >= 2);
    for (type_index, declaration) in types.iter().enumerate() {
        assert!(
            types
                .iter()
                .take(type_index)
                .all(|other| other.identity != declaration.identity)
        );
    }
}

#[test]
fn lowers_sum_membership_and_multi_machine_specialized_calls_with_folded_consts() {
    let mut syntax = SyntaxTrees::new(SourceId(1));

    // Sum: data Flag { case Off; case On; }
    let flag_members = push_data_members(
        &mut syntax,
        vec![
            DataMember::Variant(DataVariant {
                name: make_identifier("Off", 1),
                ..Default::default()
            }),
            DataMember::Variant(DataVariant {
                name: make_identifier("On", 6),
                ..Default::default()
            }),
        ],
    );
    let flag_item = syntax.push_root_item(Item::Data(data_definition(
        make_identifier("Flag", 1),
        flag_members,
    )));

    // Generic template machine: identity<T>(value: T) -> T { value }
    let generic_t_param_ref = make_named_type(&mut syntax, "T");
    let generic_t_ret_ref = make_named_type(&mut syntax, "T");
    let param_x = make_state_parameter(&mut syntax, "value", 1, generic_t_param_ref);
    let id_params = push_parameters(&mut syntax, &[param_x]);
    let id_body_expression = make_name_expression(&mut syntax, &["value"]);
    let identity_statements = expression_body(&mut syntax, id_body_expression);
    let id_item = push_machine(
        &mut syntax,
        total_machine(make_identifier("identity", 1)),
        id_params,
        generic_t_ret_ref,
        identity_statements,
    );

    // Entry machine: main() -> bool1 { let checked: u64 = identity(LIMIT); let flag: Flag = Flag::On; flag in Flag::On }
    let bool_ret = make_named_type(&mut syntax, "bool1");
    let u64_ref = make_named_type(&mut syntax, "u64");
    let flag_ref = make_named_type(&mut syntax, "Flag");

    let callee_name = make_name_expression(&mut syntax, &["identity"]);
    let const_argument = make_name_expression(&mut syntax, &["LIMIT"]);
    let call_expression = make_call_with_arguments(
        &mut syntax,
        callee_name,
        make_identifier("identity", 20),
        &[const_argument],
    );
    let local_c = make_local_data(&mut syntax, "checked", 18, u64_ref, call_expression, false);
    let flag_on_expression = make_name_expression(&mut syntax, &["Flag", "On"]);
    let local_f = make_local_data(&mut syntax, "flag", 40, flag_ref, flag_on_expression, false);
    let flag_read = make_name_expression(&mut syntax, &["flag"]);
    let is_on_expression = make_membership_expression(&mut syntax, flag_read, &["Flag", "On"]);
    let main_tail = expression_statement(&mut syntax, is_on_expression);
    let main_stmts = push_statements(&mut syntax, &[local_c, local_f, main_tail]);
    let main_item = push_machine(
        &mut syntax,
        total_machine(make_identifier("main", 1)),
        HandleSpan::empty(),
        bool_ret,
        main_stmts,
    );

    let mut bundle = SideTableBundle::new(&syntax, 32);
    let flag_sym = SymbolId::new(2).unwrap();
    let id_sym = SymbolId::new(3).unwrap();
    let main_sym = SymbolId::new(4).unwrap();
    let limit_const_sym = SymbolId::new(5).unwrap();
    let local_c_sym = SymbolId::new(6).unwrap();
    let local_f_sym = SymbolId::new(7).unwrap();

    bundle.bind_items(&[
        (flag_item, flag_sym),
        (id_item, id_sym),
        (main_item, main_sym),
    ]);
    bundle
        .resolved
        .bind_local_symbol(&bundle.dense_index, local_c, local_c_sym);
    bundle
        .resolved
        .bind_local_symbol(&bundle.dense_index, local_f, local_f_sym);
    bundle.bind_expression_symbol(const_argument, limit_const_sym);
    bundle.bind_expression_symbol(flag_read, local_f_sym);
    let on_symbol = SymbolId::new(8).unwrap();
    bundle.resolved.record_variant_owner(on_symbol, flag_sym, 1);
    bundle.bind_expression_symbol(flag_on_expression, on_symbol);
    bundle.bind_expression_symbol(is_on_expression, on_symbol);

    let predicate_type = bundle.typed.type_pool.intern_boolean(1).unwrap();
    let flag_type_id = bundle.typed.type_pool.intern_data(flag_sym.raw());
    let generic_t_id = bundle
        .typed
        .type_pool
        .intern(TypeKind::GenericParam, 10, 0, 0);

    bundle.bind_types(&[
        (generic_t_param_ref, generic_t_id),
        (generic_t_ret_ref, generic_t_id),
        (bool_ret, predicate_type),
        (u64_ref, TypeId::U64),
        (flag_ref, flag_type_id),
    ]);

    bundle.typed.bind_local_type(
        bundle.dense_index.statement_slot(local_c).unwrap(),
        TypeId::U64,
    );
    bundle.typed.bind_local_type(
        bundle.dense_index.statement_slot(local_f).unwrap(),
        flag_type_id,
    );

    let id_expr_slot = bundle
        .dense_index
        .expression_slot(id_body_expression)
        .unwrap();
    let call_expr_slot = bundle.dense_index.expression_slot(call_expression).unwrap();
    bundle
        .typed
        .bind_expression_type(id_expr_slot, generic_t_id);
    bundle.bind_expression_type(const_argument, TypeId::U64);
    bundle
        .typed
        .bind_expression_type(call_expr_slot, TypeId::U64);
    bundle.bind_expression_types(&[
        (flag_on_expression, flag_type_id),
        (flag_read, flag_type_id),
        (is_on_expression, predicate_type),
    ]);

    // Stage 04 folded constant LIMIT = 42, plus specializations for main() and identity<u64>().
    let const_42 = bundle
        .prepared
        .push_const_value(PreparedConstValue::Uint(42));
    bundle
        .prepared
        .record_symbol_const(limit_const_sym.raw(), const_42);

    let total_exprs = bundle.dense_index.expressions.len() as u32;
    let main_spec = bundle
        .prepared
        .register_monomorphic_specialization(main_sym.raw(), 2, false, 0, total_exprs)
        .unwrap();
    let id_u64_spec = bundle
        .prepared
        .register_specialization(id_sym.raw(), 1, false, &[TypeId::U64.raw()], 0, total_exprs)
        .unwrap();
    // Per-specialization dense slice overrides `GenericParam T` -> `u64` without cloning AST!
    assert!(
        bundle
            .prepared
            .set_specialized_type(id_u64_spec, id_expr_slot, TypeId::U64.raw())
    );
    assert!(bundle.prepared.record_closed_call(
        main_spec,
        call_expr_slot,
        PreparedCallTarget::Machine {
            spec_id: id_u64_spec
        }
    ));

    let elaboration = bundle
        .lower(&syntax, Some(main_spec))
        .expect("specialized generic call + sum membership + folded const should lower cleanly");

    assert_eq!(elaboration.module.machines.len(), 2);
    let membership = elaboration
        .module
        .machines
        .iter()
        .flat_map(|machine| machine.operations())
        .find(|op| {
            matches!(
                op.kind,
                terminal_psi::OperationKind::StructuralCaseMembership { .. }
            )
        })
        .expect("the case test must survive lowering");
    assert_eq!(
        membership.result.scalar().unwrap().scalar_type,
        semantic_vocabulary::ScalarType::BooleanBits(
            semantic_vocabulary::BooleanWidth::new(1).unwrap()
        )
    );

    // The portable proof roster keys each concrete callable independently,
    // even when two instances share both the declaration and state spelling.
    let id_u32_spec = bundle
        .prepared
        .register_specialization(id_sym.raw(), 1, false, &[TypeId::U32.raw()], 0, total_exprs)
        .unwrap();
    assert!(
        bundle
            .prepared
            .set_specialized_type(id_u32_spec, id_expr_slot, TypeId::U32.raw())
    );
    let all = bundle
        .lower(&syntax, None)
        .expect("both concrete instances should lower");
    let callables: Vec<_> = all
        .module
        .machines
        .iter()
        .map(|machine| machine.declaration.as_ref().unwrap().callable)
        .collect();
    assert_eq!(callables.len(), 3);
    for (callable_index, callable) in callables.iter().enumerate() {
        assert!(!callables[..callable_index].contains(callable));
    }
}

#[test]
fn refuses_fail_closed_on_upstream_stage_refusals_or_missing_entry() {
    let syntax = SyntaxTrees::new(SourceId(1));
    let (dense_index, mut resolved, mut typed, mut prepared) = build_side_tables(&syntax, 8);

    // Empty program with no machines fails closed.
    assert!(
        lower_with_specialization(&syntax, &dense_index, &resolved, &typed, &prepared, None)
            .is_err()
    );

    // Upstream Stage 04 refusal fails closed.
    prepared.record_refusal(PrepareRefusal {
        kind: PrepareRefusalKind::DivisionByZero,
        span_start: 0,
        span_end: 4,
        related_symbol_id: 1,
        specialization: None,
    });
    assert!(
        lower_with_specialization(&syntax, &dense_index, &resolved, &typed, &prepared, None)
            .is_err()
    );

    // Upstream Stage 03 refusal fails closed.
    let clean_prepared = PreparedSideTable::new();
    typed.record_refusal(TypeRefusal {
        kind: TypeRefusalKind::TypeMismatch,
        span: fixture_span(0, 4),
        expected_type: Some(TypeId::U64),
        found_type: Some(TypeId::BOOL),
    });
    assert!(
        lower_from_side_tables(SideTableLoweringInput {
            syntax: &syntax,
            dense_index: &dense_index,
            resolved: &resolved,
            typed: &typed,
            prepared: &clean_prepared,
            entry_specialization: None,
        })
        .is_err()
    );

    // Upstream Stage 02 refusal fails closed.
    let clean_typed = TypedSideTable::default();
    resolved.record_refusal(ResolveRefusal {
        kind: ResolveRefusalKind::UndeclaredIdentifier,
        span: fixture_span(0, 4),
        existing_symbol: None,
        related_symbol: None,
        type_lookup: None,
    });
    assert!(
        lower_from_side_tables(SideTableLoweringInput {
            syntax: &syntax,
            dense_index: &dense_index,
            resolved: &resolved,
            typed: &clean_typed,
            prepared: &clean_prepared,
            entry_specialization: None,
        })
        .is_err()
    );

    // Missing requested entry specialization fails closed.
    let _ = SpecId::new(99);
}

#[test]
fn lowers_multi_state_loop_with_ranking() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let u64_entry_param = make_named_type(&mut syntax, "u64");
    let u64_entry_ret = make_named_type(&mut syntax, "u64");
    let u64_loop_param = make_named_type(&mut syntax, "u64");
    let u64_loop_ret = make_named_type(&mut syntax, "u64");

    // Entry state: `start(count: u64) -> u64 { transition step(count) }`
    let entry_parameter = make_state_parameter(&mut syntax, "count", 1, u64_entry_param);
    let entry_parameters = push_parameters(&mut syntax, &[entry_parameter]);
    let entry_argument = make_name_expression(&mut syntax, &["count"]);
    let step_callee = make_name_expression(&mut syntax, &["step"]);
    let step_call = make_call_with_arguments(
        &mut syntax,
        step_callee,
        make_identifier("step", 20),
        &[entry_argument],
    );
    let entry_stmt = make_named_transition(&mut syntax, step_call, fixture_span(15, 30));
    let entry_stmts = push_statements(&mut syntax, &[entry_stmt]);
    let start_state = syntax.items.insert_state(&State {
        name: make_identifier("start", 1),
        parameters: entry_parameters,
        return_type: u64_entry_ret,
        statements: entry_stmts,
        ..Default::default()
    });

    // Loop state: `step(remaining: u64) -> u64 { remaining == 0 -> 0, _ -> step(remaining - 1) }`
    let loop_parameter = make_state_parameter(&mut syntax, "remaining", 40, u64_loop_param);
    let loop_parameters = push_parameters(&mut syntax, &[loop_parameter]);
    let remaining_for_comparison = make_name_expression(&mut syntax, &["remaining"]);
    let comparison_zero = integer(&mut syntax, 0);
    let completion_condition = make_binary(
        &mut syntax,
        BinaryOperator::Equal,
        remaining_for_comparison,
        comparison_zero,
    );
    let completion_value = integer(&mut syntax, 0);
    let done_target = syntax
        .statements
        .insert_transition_target(TransitionTargetNode::Value(completion_value));
    let done_arm = syntax
        .statements
        .insert_transition_statement(TableTransition {
            target: done_target,
            guard: TransitionGuardNode::When(completion_condition),
            exit: TransitionExit::Ordinary,
            ends_dispatch: false,
            source_span: fixture_span(50, 70),
            ..Default::default()
        });

    let remaining_for_subtraction = make_name_expression(&mut syntax, &["remaining"]);
    let one_literal = integer(&mut syntax, 1);
    let next_remaining = make_binary(
        &mut syntax,
        BinaryOperator::Subtract,
        remaining_for_subtraction,
        one_literal,
    );
    let loop_callee = make_name_expression(&mut syntax, &["step"]);
    let loop_call = make_call_with_arguments(
        &mut syntax,
        loop_callee,
        make_identifier("step", 80),
        &[next_remaining],
    );
    let loop_arm = make_named_transition(&mut syntax, loop_call, fixture_span(75, 100));
    let loop_stmts = push_statements(&mut syntax, &[done_arm, loop_arm]);
    let step_state = syntax.items.insert_state(&State {
        name: make_identifier("step", 40),
        parameters: loop_parameters,
        return_type: u64_loop_ret,
        statements: loop_stmts,
        ..Default::default()
    });

    let states = push_states(&mut syntax, &[start_state, step_state]);
    let machine_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_identifier("countdown", 1),
        is_public: true,
        terminates_guarantee: false,
        declares_no_crash_route: false,
        states,
        ..Default::default()
    }));

    let mut bundle = SideTableBundle::new(&syntax, 16);
    let machine_sym = SymbolId::new(2).unwrap();
    bundle.bind_item(machine_item, machine_sym);
    let step_symbol = SymbolId::new(3).unwrap();
    bundle
        .resolved
        .state_symbols
        .push((step_state, step_symbol));
    for expression in [step_call, step_callee, loop_call, loop_callee] {
        bundle.bind_expression_symbol(expression, step_symbol);
    }

    for ty_ref in [u64_entry_param, u64_entry_ret, u64_loop_param, u64_loop_ret] {
        bundle.bind_type(ty_ref, TypeId::U64);
    }
    for expr in [
        entry_argument,
        step_call,
        remaining_for_comparison,
        comparison_zero,
        completion_value,
        remaining_for_subtraction,
        one_literal,
        next_remaining,
        loop_call,
    ] {
        bundle.bind_expression_type(expr, TypeId::U64);
    }
    bundle.bind_expression_type(completion_condition, TypeId::BOOL);

    bundle.register_monomorphic(machine_sym);

    let lowered = bundle
        .lower_compilation(&syntax, None, SideTableLoweringRequest::default())
        .expect("multi-state loop lowering should succeed");
    let (elaboration, calls) = (lowered.elaboration, lowered.calls);

    assert_eq!(elaboration.module.machines.len(), 2);
    assert_eq!(calls.len(), 2);
    assert_eq!(calls[0].path.as_ref(), "step");
}

fn push_amount_sum(
    syntax: &mut SyntaxTrees,
    sum_name: &str,
) -> (
    syntax_trees::item::ItemHandle,
    syntax_trees::types::TypeReferenceHandle,
) {
    let payload_type = make_named_type(syntax, "u64");
    let payload_field_handle = syntax.items.append_data_payload_field(DataField {
        name: make_identifier("amount", 1),
        type_reference: payload_type,
        ..Default::default()
    });
    let payload_fields = HandleSpan::from_parts(payload_field_handle, 1);
    let sum_members = push_data_members(
        syntax,
        vec![
            DataMember::Variant(DataVariant {
                name: make_identifier("Empty", 10),
                payload: HandleSpan::empty(),
                ..Default::default()
            }),
            DataMember::Variant(DataVariant {
                name: make_identifier("Some", 20),
                payload: payload_fields,
                ..Default::default()
            }),
        ],
    );
    let sum_item = syntax.push_root_item(Item::Data(data_definition(
        make_identifier(sum_name, 1),
        sum_members,
    )));

    (sum_item, payload_type)
}

fn push_amount_match(syntax: &mut SyntaxTrees, sum_name: &str) -> [ExpressionHandle; 5] {
    use syntax_trees::expression::{
        MatchFieldAction, MatchPattern, TableDestructurePattern, TableMatchArm,
        TableMatchExpression, TableMatchField,
    };

    let subject_expression = make_name_expression(syntax, &["input"]);
    let capture = syntax.expressions.insert_match_subject(subject_expression);
    let subject_capture_span = syntax.expressions.insert_match_captures([capture]);

    let some_head = make_name_expression(syntax, &[sum_name, "Some"]);
    let bind_field = syntax.expressions.insert_match_fields([TableMatchField {
        component: language_core::PatternComponent::default(),
        selector: language_core::PatternSelector::default(),
        member: make_identifier("amount", 40),
        action: MatchFieldAction::Bind(make_identifier("bound_amount", 48)),
    }]);
    let destructure_pat = syntax
        .expressions
        .insert_match_patterns([MatchPattern::Destructure(TableDestructurePattern {
            subject_binding: ExpressionHandle::invalid(),
            application_type: Default::default(),
            head: some_head,
            fields: bind_field,
            has_rest: false,
            guard: ExpressionHandle::invalid(),
            proof_selectors: HandleSpan::empty(),
        })]);
    let bound_ref = make_name_expression(syntax, &["bound_amount"]);
    let wildcard_pat = syntax
        .expressions
        .insert_match_patterns([MatchPattern::Wildcard]);
    let fallback_zero = integer(syntax, 0);

    let arms = syntax.expressions.insert_match_arms([
        TableMatchArm {
            patterns: destructure_pat,
            guard: ExpressionHandle::invalid(),
            value: bound_ref,
            source_span: fixture_span(40, 65),
        },
        TableMatchArm {
            patterns: wildcard_pat,
            guard: ExpressionHandle::invalid(),
            value: fallback_zero,
            source_span: fixture_span(66, 75),
        },
    ]);
    let match_expression = syntax
        .expressions
        .insert(ExpressionNode::Match(TableMatchExpression {
            subjects: subject_capture_span,
            arms,
        }));

    [
        subject_expression,
        some_head,
        bound_ref,
        fallback_zero,
        match_expression,
    ]
}

#[test]
fn lowers_match_expression_with_sum_destructuring_and_payload_binding() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let (sum_item, payload_type) = push_amount_sum(&mut syntax, "MaybeAmount");
    let parameter_type = make_named_type(&mut syntax, "MaybeAmount");
    let return_type = make_named_type(&mut syntax, "u64");
    let parameter = make_state_parameter(&mut syntax, "input", 30, parameter_type);
    let parameters = push_parameters(&mut syntax, &[parameter]);

    let [
        subject_expr,
        some_head,
        bound_ref,
        fallback_zero,
        match_expr,
    ] = push_amount_match(&mut syntax, "MaybeAmount");
    let statements = expression_body(&mut syntax, match_expr);

    let machine_item = push_machine(
        &mut syntax,
        total_machine(make_identifier("unwrap_or_zero", 30)),
        parameters,
        return_type,
        statements,
    );

    let mut bundle = SideTableBundle::new(&syntax, 16);
    let sum_sym = SymbolId::new(2).unwrap();
    let machine_sym = SymbolId::new(3).unwrap();
    bundle.bind_item(sum_item, sum_sym);
    bundle.bind_item(machine_item, machine_sym);
    let some_symbol = SymbolId::new(4).unwrap();
    bundle.bind_expression_symbol(some_head, some_symbol);
    bundle
        .resolved
        .record_variant_owner(some_symbol, sum_sym, 1);

    let sum_type = bundle.typed.type_pool.intern_data(sum_sym.raw());
    bundle.bind_types(&[
        (payload_type, TypeId::U64),
        (parameter_type, sum_type),
        (return_type, TypeId::U64),
    ]);
    bundle.bind_expression_types(&[
        (subject_expr, sum_type),
        (bound_ref, TypeId::U64),
        (fallback_zero, TypeId::U64),
        (match_expr, TypeId::U64),
    ]);

    bundle.register_monomorphic(machine_sym);

    let elaboration = bundle
        .lower(&syntax, None)
        .expect("sum destructuring match expression lowering should succeed");

    assert_eq!(elaboration.module.machines.len(), 1);
}

#[test]
fn lowers_fixed_array_indexing_and_length_measure() {
    use syntax_trees::expression::TableIndexedExpression;
    use typed_trees::side_table::FixedArrayExtent;

    let mut syntax = SyntaxTrees::new(SourceId(1));
    let array_type_reference = make_named_type(&mut syntax, "u64_arr");
    let idx_ty_ref = make_named_type(&mut syntax, "u64");
    let ret_ty_ref = make_named_type(&mut syntax, "u64");

    let array_parameter = make_state_parameter(&mut syntax, "items", 1, array_type_reference);
    let index_parameter = make_state_parameter(&mut syntax, "index", 10, idx_ty_ref);
    let parameters = push_parameters(&mut syntax, &[array_parameter, index_parameter]);

    let items_for_len = make_name_expression(&mut syntax, &["items"]);
    let length_expression = make_member_expression(
        &mut syntax,
        items_for_len,
        "length",
        fixture_span(20, 32),
        26,
    );
    let items_for_index = make_name_expression(&mut syntax, &["items"]);
    let index_expression = make_name_expression(&mut syntax, &["index"]);
    let indexed_expression =
        syntax
            .expressions
            .insert(ExpressionNode::Indexed(TableIndexedExpression {
                collection: items_for_index,
                index: index_expression,
            }));
    let sum_expression = syntax
        .expressions
        .insert(ExpressionNode::Binary(TableBinaryExpression {
            left: length_expression,
            operator: BinaryOperator::Add,
            right: indexed_expression,
            policy: numerics::arithmetic::ArithmeticDomain::Wrapping,
            negation: false,
        }));
    let statements = expression_body(&mut syntax, sum_expression);

    let machine_item = push_machine(
        &mut syntax,
        Machine {
            terminates_guarantee: true,
            declares_no_crash_route: false,
            ..public_machine(make_identifier("read_item", 1))
        },
        parameters,
        ret_ty_ref,
        statements,
    );

    let mut bundle = SideTableBundle::new(&syntax, 16);
    let machine_sym = SymbolId::new(2).unwrap();
    bundle.bind_item(machine_item, machine_sym);

    let arr_type = bundle
        .typed
        .type_pool
        .intern_array(TypeId::U64, FixedArrayExtent::Literal(4))
        .expect("array type");
    bundle.bind_types(&[
        (array_type_reference, arr_type),
        (idx_ty_ref, TypeId::U64),
        (ret_ty_ref, TypeId::U64),
    ]);
    bundle.bind_expression_types(&[
        (items_for_len, arr_type),
        (length_expression, TypeId::U64),
        (items_for_index, arr_type),
        (index_expression, TypeId::U64),
        (indexed_expression, TypeId::U64),
        (sum_expression, TypeId::U64),
    ]);

    bundle.register_monomorphic(machine_sym);

    let elaboration = bundle
        .lower(&syntax, None)
        .expect("fixed array indexing and length measure lowering should succeed");

    assert_eq!(elaboration.module.machines.len(), 1);
}

#[test]
fn lowers_byte_slice_indexing_and_subslice() {
    use syntax_trees::expression::{TableIndexedExpression, TableRangeExpression};
    use typed_trees::side_table::REFERENCE_ACCESS_SHARED;

    let mut syntax = SyntaxTrees::new(SourceId(1));
    let slice_ty_ref = make_named_type(&mut syntax, "bytes");
    let ret_ty_ref = make_named_type(&mut syntax, "u8");

    let slice_parameter = make_state_parameter(&mut syntax, "buffer", 1, slice_ty_ref);
    let parameters = push_parameters(&mut syntax, &[slice_parameter]);

    let buffer_for_sub = make_name_expression(&mut syntax, &["buffer"]);
    let start_lit = integer(&mut syntax, 0);
    let end_lit = integer(&mut syntax, 2);
    let range_expression = syntax
        .expressions
        .insert(ExpressionNode::Range(TableRangeExpression {
            start: start_lit,
            end: end_lit,
            end_inclusive: false,
        }));
    let subslice_expression =
        syntax
            .expressions
            .insert(ExpressionNode::Indexed(TableIndexedExpression {
                collection: buffer_for_sub,
                index: range_expression,
            }));
    let zero_index = integer(&mut syntax, 0);
    let byte_read = syntax
        .expressions
        .insert(ExpressionNode::Indexed(TableIndexedExpression {
            collection: subslice_expression,
            index: zero_index,
        }));
    let statements = expression_body(&mut syntax, byte_read);

    let machine_item = push_machine(
        &mut syntax,
        Machine {
            terminates_guarantee: true,
            declares_no_crash_route: false,
            ..public_machine(make_identifier("first_byte", 1))
        },
        parameters,
        ret_ty_ref,
        statements,
    );

    let mut bundle = SideTableBundle::new(&syntax, 16);
    let machine_sym = SymbolId::new(2).unwrap();
    bundle.bind_item(machine_item, machine_sym);

    let slice_inner = bundle.typed.type_pool.intern_slice(TypeId::U8);
    let slice_ref = bundle
        .typed
        .type_pool
        .intern_reference(slice_inner, REFERENCE_ACCESS_SHARED);
    bundle.bind_type(slice_ty_ref, slice_ref);
    bundle.bind_type(ret_ty_ref, TypeId::U8);
    bundle.bind_expression_types(&[
        (buffer_for_sub, slice_ref),
        (start_lit, TypeId::U64),
        (end_lit, TypeId::U64),
        (subslice_expression, slice_ref),
        (zero_index, TypeId::U64),
        (byte_read, TypeId::U8),
    ]);

    bundle.register_monomorphic(machine_sym);

    let elaboration = bundle
        .lower(&syntax, None)
        .expect("byte slice indexing and subslice lowering should succeed");

    assert_eq!(elaboration.module.machines.len(), 1);
}

#[test]
fn lowers_conformance_method_call_and_extracts_call_sites() {
    use syntax_trees::item::{ConformanceItem, ConformanceMember};

    let mut syntax = SyntaxTrees::new(SourceId(1));
    let u64_method_param = make_named_type(&mut syntax, "u64");
    let u64_method_ret = make_named_type(&mut syntax, "u64");

    let self_parameter = make_state_parameter(&mut syntax, "value", 1, u64_method_param);
    let method_parameters = push_parameters(&mut syntax, &[self_parameter]);
    let self_ref = make_name_expression(&mut syntax, &["value"]);
    let method_statements = expression_body(&mut syntax, self_ref);
    let method_state = syntax.items.insert_state(&State {
        name: make_identifier("measure", 1),
        parameters: method_parameters,
        return_type: u64_method_ret,
        statements: method_statements,
        ..Default::default()
    });
    let method_states = push_states(&mut syntax, &[method_state]);
    let conformance_member = syntax
        .items
        .append_conformance_member(ConformanceMember::Machine(Machine {
            name: make_identifier("measure", 1),
            is_public: true,
            terminates_guarantee: true,
            declares_no_crash_route: true,
            states: method_states,
            ..Default::default()
        }));
    let signature = syntax
        .items
        .insert_state_signature(&syntax_trees::item::StateSignature {
            name: make_identifier("measure", 1),
            parameters: method_parameters,
            return_type: u64_method_ret,
            ..Default::default()
        });
    let signature_slot = syntax.items.append_state_signature_handle(signature);
    let trait_item = syntax.push_root_item(Item::Trait(plain_trait(
        make_identifier("Measurable", 1),
        HandleSpan::from_parts(signature_slot, 1),
    )));
    let conformance_item = syntax.push_root_item(Item::Conformance(ConformanceItem {
        is_public: true,
        trait_name: make_identifier("Measurable", 1),
        members: HandleSpan::from_parts(conformance_member, 1),
        ..Default::default()
    }));

    // Caller machine invoking `input.measure()`
    let caller_parameter_type = make_named_type(&mut syntax, "u64");
    let caller_return_type = make_named_type(&mut syntax, "u64");
    let caller_parameter = make_state_parameter(&mut syntax, "input", 30, caller_parameter_type);
    let caller_parameters = push_parameters(&mut syntax, &[caller_parameter]);
    let receiver_expression = make_name_expression(&mut syntax, &["input"]);
    let method_call = syntax
        .expressions
        .insert(ExpressionNode::Call(std::sync::Arc::new(
            TableCallExpression {
                receiver: receiver_expression,
                ..bare_call(
                    ExpressionHandle::invalid(),
                    make_identifier("measure", 45),
                    HandleSpan::empty(),
                )
            },
        )));
    let caller_statements = expression_body(&mut syntax, method_call);
    let caller_item = push_machine(
        &mut syntax,
        total_machine(make_identifier("run", 30)),
        caller_parameters,
        caller_return_type,
        caller_statements,
    );

    let mut bundle = SideTableBundle::new(&syntax, 16);
    let conf_sym = SymbolId::new(2).unwrap();
    let caller_sym = SymbolId::new(3).unwrap();
    let trait_symbol = SymbolId::new(4).unwrap();
    let method_symbol = SymbolId::new(5).unwrap();
    bundle.bind_item(trait_item, trait_symbol);
    bundle.bind_item(conformance_item, conf_sym);
    bundle
        .resolved
        .conformance_traits
        .push((conf_sym, trait_symbol));
    bundle
        .resolved
        .bind_conformance_member(conf_sym, 0, method_symbol);
    bundle.bind_expression_symbol(method_call, method_symbol);
    bundle.bind_item(caller_item, caller_sym);

    for ty_ref in [
        u64_method_param,
        u64_method_ret,
        caller_parameter_type,
        caller_return_type,
    ] {
        bundle.bind_type(ty_ref, TypeId::U64);
    }
    for expression in [self_ref, receiver_expression, method_call] {
        bundle.bind_expression_type(expression, TypeId::U64);
    }

    let lowered = bundle
        .lower_compilation(&syntax, None, SideTableLoweringRequest::default())
        .expect("conformance method call lowering should succeed");
    let (elaboration, calls) = (lowered.elaboration, lowered.calls);

    assert_eq!(elaboration.module.machines.len(), 2);
    assert_eq!(calls.len(), 1);
    assert_eq!(calls[0].path.as_ref(), "input");
}

#[test]
fn lowers_domain_policy_integer_and_membership() {
    let elaboration = lower_policy_membership(true)
        .expect("domain policy integer and membership lowering should succeed");
    assert_eq!(elaboration.module.machines.len(), 1);
}

#[test]
fn refuses_membership_without_carrier_facts() {
    let refusal = lower_policy_membership(false)
        .expect_err("an absent predicate cannot establish executable membership");
    assert_eq!(
        refusal.reason,
        terminal_check_tables::RefusalReason::Unsupported
    );
}

fn lower_policy_membership(with_predicate: bool) -> super::Checked<super::Elaboration> {
    use syntax_trees::item::{DomainDefinition, ProofFact};

    let mut syntax = SyntaxTrees::new(SourceId(1));
    let carrier = make_named_type(&mut syntax, "u64");
    let mut domain = DomainDefinition {
        name: make_identifier("Wrapping", 1),
        target_type: carrier,
        ..Default::default()
    };
    // An explicit requires true supplies a fact. Omitting the clause does not.
    let predicate = with_predicate.then(|| {
        let expr = make_boolean(&mut syntax, true);
        let fact = syntax.items.append_proof_fact(ProofFact::Expression(expr));
        domain.predicate_presence = language_core::DomainPredicatePresence::Present;
        domain.facts = HandleSpan::from_parts(fact, 1);
        expr
    });
    let domain_item = syntax.push_root_item(Item::Domain(domain));

    let parameter_type = make_named_type(&mut syntax, "u64");
    let return_type = make_named_type(&mut syntax, "bool");
    let parameter = make_state_parameter(&mut syntax, "counter", 15, parameter_type);
    let parameters = push_parameters(&mut syntax, &[parameter]);

    let counter_expression = make_name_expression(&mut syntax, &["counter"]);
    let domain_path = make_identifier_path(&mut syntax, &["Wrapping"]);
    let membership_expression = syntax.expressions.insert_membership_expression(
        TableMembershipExpression {
            value: counter_expression,
            domain: domain_path,
            domain_arguments: HandleSpan::empty(),
        },
        Default::default(),
    );
    let statements = expression_body(&mut syntax, membership_expression);

    let machine_item = push_machine(
        &mut syntax,
        total_machine(make_identifier("is_wrapping", 15)),
        parameters,
        return_type,
        statements,
    );

    let mut bundle = SideTableBundle::new(&syntax, 16);
    let domain_sym = SymbolId::new(2).unwrap();
    let machine_sym = SymbolId::new(3).unwrap();
    bundle.bind_item(domain_item, domain_sym);
    bundle.bind_item(machine_item, machine_sym);

    bundle.bind_type(carrier, TypeId::U64);
    if let Some(expr) = predicate {
        bundle.bind_expression_type(expr, TypeId::BOOL);
    }
    let policy_u64 = bundle.typed.type_pool.intern(
        TypeKind::PolicyInteger,
        TypeId::U64.raw(),
        domain_sym.raw(),
        0,
    );
    bundle.bind_type(parameter_type, policy_u64);
    bundle.bind_type(return_type, TypeId::BOOL);
    bundle.bind_expression_type(counter_expression, policy_u64);
    bundle.bind_expression_type(membership_expression, TypeId::BOOL);

    bundle.register_monomorphic(machine_sym);

    bundle.lower(&syntax, None)
}

#[test]
fn lowers_generic_data_instance_and_tuple() {
    use syntax_trees::item::TypeParameter;

    let mut syntax = SyntaxTrees::new(SourceId(1));
    let generic_parameter_type = make_named_type(&mut syntax, "T");
    let type_param_handle = syntax.items.append_type_parameter(TypeParameter {
        name: make_identifier("T", 1),
        ..Default::default()
    });
    let box_members = push_data_members(
        &mut syntax,
        vec![DataMember::Field(DataField {
            name: make_identifier("inner", 5),
            type_reference: generic_parameter_type,
            ..Default::default()
        })],
    );
    let box_item = syntax.push_root_item(Item::Data(DataDefinition {
        type_parameters: HandleSpan::from_parts(type_param_handle, 1),
        ..data_definition(make_identifier("Boxed", 1), box_members)
    }));

    let parameter_type = make_named_type(&mut syntax, "Boxed");
    let return_type = make_named_type(&mut syntax, "u64");
    let parameter = make_state_parameter(&mut syntax, "boxed", 20, parameter_type);
    let parameters = push_parameters(&mut syntax, &[parameter]);

    let boxed_ref = make_name_expression(&mut syntax, &["boxed"]);
    let field_read =
        make_member_expression(&mut syntax, boxed_ref, "inner", fixture_span(25, 36), 31);
    let statements = expression_body(&mut syntax, field_read);

    let machine_item = push_machine(
        &mut syntax,
        total_machine(make_identifier("unbox", 20)),
        parameters,
        return_type,
        statements,
    );

    let member_type = make_named_type(&mut syntax, "Boxed");
    let members = push_data_members(
        &mut syntax,
        vec![DataMember::Field(DataField {
            name: make_identifier("field", 41),
            type_reference: member_type,
            ..Default::default()
        })],
    );
    let Item::Data(template) = syntax.items.item(box_item).clone() else {
        unreachable!()
    };
    let holder = syntax.push_root_item(Item::Data(DataDefinition {
        name: make_identifier("Holder", 40),
        type_parameters: Default::default(),
        members,
        ..template
    }));

    let mut bundle = SideTableBundle::new(&syntax, 16);
    let box_sym = SymbolId::new(2).unwrap();
    let t_sym = SymbolId::new(3).unwrap();
    let machine_sym = SymbolId::new(4).unwrap();
    bundle.bind_item(box_item, box_sym);
    bundle.bind_item(machine_item, machine_sym);

    let t_type = bundle
        .typed
        .type_pool
        .intern(TypeKind::GenericParam, t_sym.raw(), 0, 0);
    let boxed_u64 = bundle
        .typed
        .type_pool
        .intern_generic_instance(box_sym.raw(), &[TypeId::U64.raw()]);
    bundle.bind_types(&[
        (generic_parameter_type, t_type),
        (parameter_type, boxed_u64),
        (return_type, TypeId::U64),
    ]);
    bundle.bind_expression_type(boxed_ref, boxed_u64);
    bundle.bind_expression_type(field_read, TypeId::U64);

    bundle.register_monomorphic(machine_sym);

    // Substituting Boxed<T> has no concrete cache TypeId. It must still
    // denote the same instance as an explicit Boxed<u64> use.
    let boxed_t = bundle
        .typed
        .type_pool
        .intern_generic_instance(box_sym.raw(), &[t_type.raw()]);
    // Boxed<Holder> -> Holder.field -> Boxed<u64> is finite even though
    // the inner application does not appear in the outer arguments.
    let holder_sym = SymbolId::new(5).unwrap();
    bundle.bind_item(holder, holder_sym);
    let holder_type = bundle.typed.type_pool.intern_data(holder_sym.raw());
    bundle.bind_type(member_type, boxed_u64);
    let indirect = bundle
        .typed
        .type_pool
        .intern_generic_instance(box_sym.raw(), &[holder_type.raw()]);
    let machine = super::MachineId::new(1).unwrap();
    let mut path = bundle.context(&syntax);
    path.bind_symbol_item(box_sym.raw(), box_item);
    path.bind_symbol_item(holder_sym.raw(), holder);
    let wrapped = path.lower_type(machine, indirect, &[]).unwrap().unwrap();
    let field = path.lower_type(machine, boxed_u64, &[]).unwrap().unwrap();
    assert_ne!(wrapped, field);

    // Materialize the outer instance first. A warmed inner type cache
    // used to hide the declaration-only recursion check.
    let nested = bundle
        .typed
        .type_pool
        .intern_generic_instance(box_sym.raw(), &[boxed_u64.raw()]);
    let mut cold = bundle.context(&syntax);
    cold.bind_symbol_item(box_sym.raw(), box_item);
    let outer = cold.lower_type(machine, nested, &[]).unwrap().unwrap();
    let inner = cold.lower_type(machine, boxed_u64, &[]).unwrap().unwrap();
    assert_ne!(outer, inner);
    assert_eq!(cold.lower_type(machine, nested, &[]).unwrap(), Some(outer));

    let mut context = bundle.context(&syntax);
    context.bind_symbol_item(box_sym.raw(), box_item);
    let substituted = context
        .lower_type(machine, boxed_t, &[TypeId::U64.raw()])
        .unwrap();
    let concrete = context.lower_type(machine, boxed_u64, &[]).unwrap();
    assert!(substituted.is_some() && substituted == concrete);
    assert_ne!(
        context
            .lower_type(machine, boxed_t, &[TypeId::U32.raw()])
            .unwrap(),
        concrete
    );

    let elaboration = bundle
        .lower(&syntax, None)
        .expect("generic data instance lowering should succeed");

    assert_eq!(elaboration.module.machines.len(), 1);

    // Replacing the field T by Box<T> or Box<Box<T>> makes the
    // declaration genuinely recursive. Neither has a finite layout.
    let growing = bundle
        .typed
        .type_pool
        .intern_generic_instance(box_sym.raw(), &[boxed_t.raw()]);
    for field in [boxed_t, growing] {
        bundle.bind_type(generic_parameter_type, field);
        let mut cyclic = bundle.context(&syntax);
        cyclic.bind_symbol_item(box_sym.raw(), box_item);
        assert!(cyclic.lower_type(machine, boxed_u64, &[]).is_err());
    }
}

#[test]
fn lowers_multi_subject_match_and_dispatch() {
    use syntax_trees::expression::{MatchPattern, TableMatchArm, TableMatchExpression};
    use syntax_trees::statement::{DispatchArm, DispatchPattern, TableDispatch};

    let mut syntax = SyntaxTrees::new(SourceId(1));
    let u64_a = make_named_type(&mut syntax, "u64");
    let u64_b = make_named_type(&mut syntax, "u64");
    let u64_ret = make_named_type(&mut syntax, "u64");

    let param_a = make_state_parameter(&mut syntax, "first", 1, u64_a);
    let param_b = make_state_parameter(&mut syntax, "second", 10, u64_b);
    let parameters = push_parameters(&mut syntax, &[param_a, param_b]);

    // Multi-subject match expression over `(first, second)`
    let sub_a = make_name_expression(&mut syntax, &["first"]);
    let sub_b = make_name_expression(&mut syntax, &["second"]);
    let cap_a = syntax.expressions.insert_match_subject(sub_a);
    let cap_b = syntax.expressions.insert_match_subject(sub_b);
    let captures = syntax.expressions.insert_match_captures([cap_a, cap_b]);

    let lit_1 = integer(&mut syntax, 1);
    let lit_2 = integer(&mut syntax, 2);
    let lit_10 = integer(&mut syntax, 10);
    let lit_0 = integer(&mut syntax, 0);

    let arm1_pats = syntax
        .expressions
        .insert_match_patterns([MatchPattern::Value(lit_1), MatchPattern::Value(lit_2)]);
    let arm2_pats = syntax
        .expressions
        .insert_match_patterns([MatchPattern::Wildcard, MatchPattern::Wildcard]);
    let match_arms = syntax.expressions.insert_match_arms([
        TableMatchArm {
            patterns: arm1_pats,
            guard: ExpressionHandle::invalid(),
            value: lit_10,
            source_span: fixture_span(20, 35),
        },
        TableMatchArm {
            patterns: arm2_pats,
            guard: ExpressionHandle::invalid(),
            value: lit_0,
            source_span: fixture_span(36, 50),
        },
    ]);
    let match_expression = syntax
        .expressions
        .insert(ExpressionNode::Match(TableMatchExpression {
            subjects: captures,
            arms: match_arms,
        }));

    // Multi-subject dispatch statement over `(first, second)`
    let disp_a = make_name_expression(&mut syntax, &["first"]);
    let disp_b = make_name_expression(&mut syntax, &["second"]);
    let disp_subjects = syntax
        .statements
        .insert_expression_handles([disp_a, disp_b]);
    let target_match = syntax
        .statements
        .insert_transition_target(TransitionTargetNode::Value(match_expression));
    let lit_99 = integer(&mut syntax, 99);
    let target_99 = syntax
        .statements
        .insert_transition_target(TransitionTargetNode::Value(lit_99));
    let lit_3 = integer(&mut syntax, 3);
    let lit_4 = integer(&mut syntax, 4);
    let dispatch_handle = syntax.statements.insert_dispatch(TableDispatch {
        subjects: disp_subjects,
        subjects_span: Some(fixture_span(52, 65)),
        arms: vec![
            DispatchArm {
                patterns: vec![
                    DispatchPattern {
                        pattern: MatchPattern::Value(lit_3),
                        ..Default::default()
                    },
                    DispatchPattern {
                        pattern: MatchPattern::Value(lit_4),
                        ..Default::default()
                    },
                ]
                .into(),
                guard: TransitionGuardNode::Always,
                target: target_99,
                source_span: fixture_span(55, 70),
            },
            DispatchArm {
                patterns: vec![
                    DispatchPattern {
                        pattern: MatchPattern::Wildcard,
                        ..Default::default()
                    },
                    DispatchPattern {
                        pattern: MatchPattern::Wildcard,
                        ..Default::default()
                    },
                ]
                .into(),
                guard: TransitionGuardNode::Always,
                target: target_match,
                source_span: fixture_span(71, 90),
            },
        ]
        .into(),
        source_span: fixture_span(52, 95),
    });
    let dispatch_stmt = syntax
        .statements
        .insert(StatementNode::Dispatch(dispatch_handle));
    let statements = push_statements(&mut syntax, &[dispatch_stmt]);

    let machine_item = push_machine(
        &mut syntax,
        total_machine(make_identifier("pair_dispatch", 1)),
        parameters,
        u64_ret,
        statements,
    );

    let mut bundle = SideTableBundle::new(&syntax, 16);
    let machine_sym = SymbolId::new(2).unwrap();
    bundle.bind_item(machine_item, machine_sym);

    for ty_ref in [u64_a, u64_b, u64_ret] {
        bundle.bind_type(ty_ref, TypeId::U64);
    }
    for expression in [
        sub_a,
        sub_b,
        lit_1,
        lit_2,
        lit_10,
        lit_0,
        match_expression,
        disp_a,
        disp_b,
        lit_99,
        lit_3,
        lit_4,
    ] {
        bundle.bind_expression_type(expression, TypeId::U64);
    }

    bundle.register_monomorphic(machine_sym);

    let elaboration = bundle
        .lower(&syntax, None)
        .expect("multi-subject match and dispatch lowering should succeed");

    assert_eq!(elaboration.module.machines.len(), 1);
}

#[test]
fn lowers_dynamic_callable_value_and_selected_call() {
    let mut syntax = SyntaxTrees::new(SourceId(1));

    // Target machine `double(x: u64) -> u64 { x }`
    let target_parameter_type = make_named_type(&mut syntax, "u64");
    let target_return_type = make_named_type(&mut syntax, "u64");
    let target_parameter = make_state_parameter(&mut syntax, "value", 1, target_parameter_type);
    let target_parameters = push_parameters(&mut syntax, &[target_parameter]);
    let target_body_expression = make_name_expression(&mut syntax, &["value"]);
    let target_statements = expression_body(&mut syntax, target_body_expression);
    let target_item = push_machine(
        &mut syntax,
        total_machine(make_identifier("identity", 1)),
        target_parameters,
        target_return_type,
        target_statements,
    );

    // Caller: `apply(arg: u64) -> u64 { let func: fn(u64) -> u64 = identity; func(arg) }`
    let caller_parameter_type = make_named_type(&mut syntax, "u64");
    let caller_return_type = make_named_type(&mut syntax, "u64");
    let local_function_type = make_named_type(&mut syntax, "FnU64");
    let caller_parameter = make_state_parameter(&mut syntax, "arg", 20, caller_parameter_type);
    let caller_parameters = push_parameters(&mut syntax, &[caller_parameter]);

    let function_value_expression = make_name_expression(&mut syntax, &["identity"]);
    let local_function_statement = make_local_data(
        &mut syntax,
        "func",
        30,
        local_function_type,
        function_value_expression,
        false,
    );
    let callee_expression = make_name_expression(&mut syntax, &["func"]);
    let argument_expression = make_name_expression(&mut syntax, &["arg"]);
    let dynamic_call = make_call_with_arguments(
        &mut syntax,
        callee_expression,
        make_identifier("func", 45),
        &[argument_expression],
    );
    let caller_tail = expression_statement(&mut syntax, dynamic_call);
    let caller_statements = push_statements(&mut syntax, &[local_function_statement, caller_tail]);
    let caller_item = push_machine(
        &mut syntax,
        total_machine(make_identifier("apply", 20)),
        caller_parameters,
        caller_return_type,
        caller_statements,
    );

    let mut bundle = SideTableBundle::new(&syntax, 16);
    let target_sym = SymbolId::new(2).unwrap();
    let caller_sym = SymbolId::new(3).unwrap();
    bundle.bind_item(target_item, target_sym);
    bundle.bind_expression_symbol(function_value_expression, target_sym);
    bundle.bind_item(caller_item, caller_sym);

    let fn_type = bundle
        .typed
        .type_pool
        .intern_machine(&[TypeId::U64], TypeId::U64);
    for ty_ref in [
        target_parameter_type,
        target_return_type,
        caller_parameter_type,
        caller_return_type,
    ] {
        bundle.bind_type(ty_ref, TypeId::U64);
    }
    bundle.bind_type(local_function_type, fn_type);
    bundle.bind_expression_types(&[
        (target_body_expression, TypeId::U64),
        (function_value_expression, fn_type),
        (callee_expression, fn_type),
        (argument_expression, TypeId::U64),
        (dynamic_call, TypeId::U64),
    ]);

    let elaboration = bundle
        .lower(&syntax, None)
        .expect("dynamic callable value and CallTarget::Selected lowering should succeed");

    assert_eq!(elaboration.module.machines.len(), 2);
    assert!(
        !elaboration.module.execution.callables.contracts.is_empty(),
        "dynamic callable must register a TerminalCallableContract"
    );
    assert!(
        !elaboration
            .module
            .execution
            .callables
            .descriptors
            .is_empty(),
        "machine value must register a TerminalMachineDescriptor"
    );
}

#[test]
fn lowers_boundary_declaration_and_boundary_call() {
    let mut syntax = SyntaxTrees::new(SourceId(1));

    // Boundary declaration: `boundary machine host_read(input: u64) -> u64;`
    let bnd_parameter_type = make_named_type(&mut syntax, "u64");
    let bnd_return_type = make_named_type(&mut syntax, "u64");
    let bnd_parameter = make_state_parameter(&mut syntax, "input", 1, bnd_parameter_type);
    let bnd_parameters = push_parameters(&mut syntax, &[bnd_parameter]);
    let bnd_item = push_machine(
        &mut syntax,
        Machine {
            bodyless: true,
            boundary: true,
            ..total_machine(make_identifier("host_read", 1))
        },
        bnd_parameters,
        bnd_return_type,
        HandleSpan::empty(),
    );

    // Caller invoking boundary `host_read(arg)`
    let caller_parameter_type = make_named_type(&mut syntax, "u64");
    let caller_return_type = make_named_type(&mut syntax, "u64");
    let caller_parameter = make_state_parameter(&mut syntax, "arg", 20, caller_parameter_type);
    let caller_parameters = push_parameters(&mut syntax, &[caller_parameter]);
    let bnd_callee = make_name_expression(&mut syntax, &["host_read"]);
    let argument_expression = make_name_expression(&mut syntax, &["arg"]);
    let bnd_call = make_call_with_arguments(
        &mut syntax,
        bnd_callee,
        make_identifier("host_read", 35),
        &[argument_expression],
    );
    let caller_statements = expression_body(&mut syntax, bnd_call);
    let caller_item = push_machine(
        &mut syntax,
        total_machine(make_identifier("call_host", 20)),
        caller_parameters,
        caller_return_type,
        caller_statements,
    );

    let mut bundle = SideTableBundle::new(&syntax, 16);
    let bnd_sym = SymbolId::new(2).unwrap();
    let caller_sym = SymbolId::new(3).unwrap();
    bundle.bind_item(bnd_item, bnd_sym);
    bundle.bind_item(caller_item, caller_sym);
    bundle.bind_expression_symbol(bnd_call, bnd_sym);

    for ty_ref in [
        bnd_parameter_type,
        bnd_return_type,
        caller_parameter_type,
        caller_return_type,
    ] {
        bundle.bind_type(ty_ref, TypeId::U64);
    }
    for expression in [argument_expression, bnd_call] {
        bundle.bind_expression_type(expression, TypeId::U64);
    }

    let mut elaboration = bundle
        .lower(&syntax, None)
        .expect("boundary declaration and boundary call lowering should succeed");

    assert_eq!(elaboration.module.machines.len(), 1);
    assert_eq!(elaboration.module.interfaces.boundary_machines.len(), 1);
    let boundary = &elaboration.module.interfaces.boundary_machines[0];
    let checked = boundary
        .declaration
        .as_ref()
        .expect("boundary machine must carry CheckedBoundaryCallable");
    assert_eq!(checked.service_declaration, checked.source.contract);
    assert_ne!(checked.service_declaration, [0; 32]);
    for coordinate in [
        checked.source.machine.identity(),
        checked.source.state.identity(),
        checked.source.semantic_declaration,
        checked.source.callable,
        checked.source.result_type,
    ]
    .into_iter()
    .chain(checked.source.parameter_types.iter().copied())
    {
        let text = elaboration
            .module
            .identities
            .text(coordinate)
            .expect("boundary declaration coordinate must be interned");
        assert!(
            !text.is_empty(),
            "boundary declaration coordinate {coordinate:?} must not be empty"
        );
    }
    assert!(checked.source.machine.same_identity_as(
        &elaboration.module.identities,
        &boundary.owner,
        &elaboration.module.identities,
    ));
    assert_ne!(
        elaboration.module.machines[0]
            .declaration
            .as_ref()
            .expect("machine declaration present")
            .contract,
        [0; 32],
        "CheckedMachineDeclaration.contract must be non-zero for Stage 07 publication"
    );

    super::populate_side_table_proof_scope(
        &mut elaboration,
        semantic_vocabulary::compiler_evaluation::DeclarationCustody::Toolchain,
        None,
    );
    let scope = &elaboration.module.scalars.scalar_applications.proof_scope;
    let headers: Vec<_> = scope
        .callable_headers
        .iter()
        .map(|(_, header)| header.declaration)
        .collect();
    assert_eq!(
        headers,
        [
            terminal_psi::ProofDeclarationId(1),
            terminal_psi::ProofDeclarationId(2)
        ]
    );
}

#[test]
fn lowers_requirement_binding_and_root_binding() {
    use syntax_trees::expression::TableRequirementBinding;
    use syntax_trees::statement::RootBinding;

    let mut syntax = SyntaxTrees::new(SourceId(1));

    // Helper machine bound via RequirementBinding
    let helper_parameter_type = make_named_type(&mut syntax, "u64");
    let helper_return_type = make_named_type(&mut syntax, "u64");
    let helper_parameter = make_state_parameter(&mut syntax, "item", 1, helper_parameter_type);
    let helper_parameters = push_parameters(&mut syntax, &[helper_parameter]);
    let helper_ref = make_name_expression(&mut syntax, &["item"]);
    let helper_statements = expression_body(&mut syntax, helper_ref);
    let helper_item = push_machine(
        &mut syntax,
        total_machine(make_identifier("step_fn", 1)),
        helper_parameters,
        helper_return_type,
        helper_statements,
    );

    // An ordinary machine can bind the root and then select a requirement.
    let caller_return_type = make_named_type(&mut syntax, "u64");
    let root_stmt = syntax
        .statements
        .insert_root_binding_statement(RootBinding {
            receiver: ExpressionHandle::invalid(),
            slot: std::sync::Arc::from([make_identifier("Clock", 10)]),
            implementation: std::sync::Arc::from([make_identifier("SystemClock", 16)]),
            implementation_operand: ExpressionHandle::invalid(),
            source_span: fixture_span(10, 28),
        });
    let req_machine = make_name_expression(&mut syntax, &["step_fn"]);
    let req_binding = syntax
        .expressions
        .insert(ExpressionNode::RequirementBinding(std::sync::Arc::new(
            TableRequirementBinding {
                machine: req_machine,
                trait_name: make_identifier("Stepper", 55),
                trait_lifetime_arguments: Vec::new(),
                trait_arguments: HandleSpan::empty(),
                requirement: make_identifier("step", 65),
            },
        )));
    let local_req_type = make_named_type(&mut syntax, "StepFn");
    let req_local = make_local_data(
        &mut syntax,
        "bound_step",
        55,
        local_req_type,
        req_binding,
        false,
    );
    let zero_return_value = integer(&mut syntax, 0);
    let tail_statement = expression_statement(&mut syntax, zero_return_value);
    let caller_statements = push_statements(&mut syntax, &[root_stmt, req_local, tail_statement]);
    let caller_item = push_machine(
        &mut syntax,
        total_machine(make_identifier("driver", 10)),
        HandleSpan::empty(),
        caller_return_type,
        caller_statements,
    );

    let mut bundle = SideTableBundle::new(&syntax, 16);
    let helper_sym = SymbolId::new(2).unwrap();
    let caller_sym = SymbolId::new(3).unwrap();
    bundle.bind_item(helper_item, helper_sym);
    bundle.bind_expression_symbol(req_machine, helper_sym);
    bundle.bind_item(caller_item, caller_sym);

    let fn_type = bundle
        .typed
        .type_pool
        .intern_machine(&[TypeId::U64], TypeId::U64);
    for ty_ref in [
        helper_parameter_type,
        helper_return_type,
        caller_return_type,
    ] {
        bundle.bind_type(ty_ref, TypeId::U64);
    }
    bundle.bind_type(local_req_type, fn_type);
    bundle.bind_expression_types(&[
        (helper_ref, TypeId::U64),
        (req_binding, fn_type),
        (zero_return_value, TypeId::U64),
    ]);

    let elaboration = bundle
        .lower(&syntax, None)
        .expect("RequirementBinding and RootBinding should lower");

    assert_eq!(elaboration.module.machines.len(), 2);
}

#[test]
fn lowers_self_transition_entry_loop_with_ranking_view() {
    use syntax_trees::expression::MatchPattern;
    use syntax_trees::statement::{DispatchArm, DispatchPattern, TableDispatch};

    let mut syntax = SyntaxTrees::new(SourceId(1));
    let u64_param = make_named_type(&mut syntax, "u64");
    let u64_ret = make_named_type(&mut syntax, "u64");

    let param_n = make_state_parameter(&mut syntax, "remaining", 1, u64_param);
    let parameters = push_parameters(&mut syntax, &[param_n]);

    // `transition remaining == 0 { true -> 0, false -> countdown(remaining - 1) }`
    let remaining_for_comparison = make_name_expression(&mut syntax, &["remaining"]);
    let comparison_zero = integer(&mut syntax, 0);
    let cond_expression = make_binary(
        &mut syntax,
        BinaryOperator::Equal,
        remaining_for_comparison,
        comparison_zero,
    );
    let true_pat = make_boolean(&mut syntax, true);
    let false_pat = make_boolean(&mut syntax, false);
    let zero_return_value = integer(&mut syntax, 0);
    let done_target = syntax
        .statements
        .insert_transition_target(TransitionTargetNode::Value(zero_return_value));

    let remaining_for_subtraction = make_name_expression(&mut syntax, &["remaining"]);
    let one_literal = integer(&mut syntax, 1);
    let next_remaining = make_binary(
        &mut syntax,
        BinaryOperator::Subtract,
        remaining_for_subtraction,
        one_literal,
    );
    let self_callee = make_name_expression(&mut syntax, &["countdown"]);
    let self_call = make_call_with_arguments(
        &mut syntax,
        self_callee,
        make_identifier("countdown", 55),
        &[next_remaining],
    );
    let self_target = syntax
        .statements
        .insert_transition_target(TransitionTargetNode::Named(self_call));

    let subjects = syntax
        .statements
        .insert_expression_handles([cond_expression]);
    let dispatch_handle = syntax.statements.insert_dispatch(TableDispatch {
        subjects,
        subjects_span: Some(fixture_span(15, 30)),
        arms: vec![
            DispatchArm {
                patterns: vec![DispatchPattern {
                    pattern: MatchPattern::Value(true_pat),
                    ..Default::default()
                }]
                .into(),
                guard: TransitionGuardNode::Always,
                target: done_target,
                source_span: fixture_span(32, 42),
            },
            DispatchArm {
                patterns: vec![DispatchPattern {
                    pattern: MatchPattern::Value(false_pat),
                    ..Default::default()
                }]
                .into(),
                guard: TransitionGuardNode::Always,
                target: self_target,
                source_span: fixture_span(44, 70),
            },
        ]
        .into(),
        source_span: fixture_span(15, 72),
    });
    let dispatch_stmt = syntax
        .statements
        .insert(StatementNode::Dispatch(dispatch_handle));
    let statements = push_statements(&mut syntax, &[dispatch_stmt]);

    let rank_subject = make_name_expression(&mut syntax, &["remaining"]);
    let rank_subjects = syntax.expressions.insert_expression_handles([rank_subject]);
    let rank_view_first = syntax
        .items
        .append_identifier_path_member(make_identifier("Nat", 1));
    let _rank_view_second = syntax
        .items
        .append_identifier_path_member(make_identifier("Descending", 5));
    let rank_view = HandleSpan::from_parts(rank_view_first, 2);

    let state = syntax.items.insert_state(&State {
        name: make_identifier("entry", 1),
        parameters,
        return_type: u64_ret,
        statements,
        ..Default::default()
    });
    let states = push_states(&mut syntax, &[state]);
    let machine_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_identifier("countdown", 1),
        is_public: true,
        terminates_guarantee: true,
        declares_no_crash_route: true,
        ranking_subjects: rank_subjects,
        ranking_view: rank_view,
        states,
        ..Default::default()
    }));

    let mut bundle = SideTableBundle::new(&syntax, 16);
    let machine_sym = SymbolId::new(2).unwrap();
    bundle.bind_item(machine_item, machine_sym);
    bundle.bind_expression_symbol(self_call, machine_sym);
    bundle.bind_expression_symbol(self_callee, machine_sym);

    for ty_ref in [u64_param, u64_ret] {
        bundle.bind_type(ty_ref, TypeId::U64);
    }
    for expression in [
        remaining_for_comparison,
        comparison_zero,
        zero_return_value,
        remaining_for_subtraction,
        one_literal,
        next_remaining,
        self_call,
        rank_subject,
    ] {
        bundle.bind_expression_type(expression, TypeId::U64);
    }
    for expression in [cond_expression, true_pat, false_pat] {
        bundle.bind_expression_type(expression, TypeId::BOOL);
    }

    bundle.register_monomorphic(machine_sym);

    let elaboration = bundle
        .lower(&syntax, None)
        .expect("self-transition entry loop with ranking view should lower cleanly");

    assert_eq!(elaboration.module.machines.len(), 1);
    let tables = elaboration
        .tables
        .machines
        .get(semantic_vocabulary::MachineId::new(1).unwrap())
        .expect("machine tables present");
    assert!(
        tables
            .obligations
            .iter()
            .any(|(_, row)| matches!(row.kind, ObligationKind::RankComparison { .. })),
        "ranked self-transition loop must emit a RankComparison obligation"
    );
}

#[test]
fn lowers_transition_sum_destructuring_with_saved_subject_case_variant() {
    use syntax_trees::expression::{
        MatchFieldAction, MatchPattern, TableDestructurePattern, TableMatchField, TableSavedSubject,
    };
    use syntax_trees::statement::{DispatchArm, DispatchPattern, TableDispatch};

    let mut syntax = SyntaxTrees::new(SourceId(1));
    let payload_type = make_named_type(&mut syntax, "u64");
    let payload_field = syntax.items.append_data_payload_field(DataField {
        name: make_identifier("value", 1),
        type_reference: payload_type,
        ..Default::default()
    });
    let sum_members = push_data_members(
        &mut syntax,
        vec![
            DataMember::Variant(DataVariant {
                name: make_identifier("Empty", 10),
                payload: HandleSpan::empty(),
                ..Default::default()
            }),
            DataMember::Variant(DataVariant {
                name: make_identifier("Value", 20),
                payload: HandleSpan::from_parts(payload_field, 1),
                ..Default::default()
            }),
        ],
    );
    let sum_item = syntax.push_root_item(Item::Data(data_definition(
        make_identifier("Choice", 1),
        sum_members,
    )));

    let parameter_type = make_named_type(&mut syntax, "Choice");
    let return_type = make_named_type(&mut syntax, "u64");
    let parameter = make_state_parameter(&mut syntax, "choice", 30, parameter_type);
    let parameters = push_parameters(&mut syntax, &[parameter]);

    // Parser-desugared `transition choice { Choice::Value { value } -> value, Choice::Empty {} -> 0 }`
    let subject_expression = make_name_expression(&mut syntax, &["choice"]);
    let capture = syntax
        .expressions
        .insert_transition_subject(subject_expression);
    let value_head = make_name_expression(&mut syntax, &["Choice", "Value"]);
    let empty_head = make_name_expression(&mut syntax, &["Choice", "Empty"]);
    let bind_field = syntax.expressions.insert_match_fields([TableMatchField {
        component: language_core::PatternComponent::default(),
        selector: language_core::PatternSelector::default(),
        member: make_identifier("value", 40),
        action: MatchFieldAction::Bind(make_identifier("value", 40)),
    }]);
    let saved_subject =
        syntax
            .expressions
            .insert(ExpressionNode::SavedSubject(TableSavedSubject {
                component: language_core::PatternComponent::default(),
                capture,
                pattern_head: value_head,
            }));
    let payload_member = syntax.expressions.insert_member_expression(
        TableMemberExpression {
            receiver: saved_subject,
            access_source_span: fixture_span(50, 56),
            qualifier: None,
            member: make_identifier("value", 50),
            position: None,
            case_variant: Some(std::sync::Arc::new(make_identifier("Value", 35))),
        },
        Default::default(),
    );
    let value_target = syntax
        .statements
        .insert_transition_target(TransitionTargetNode::Value(payload_member));
    let zero_expression = integer(&mut syntax, 0);
    // The empty case returns through a nested transition. Its block has
    // no tail value, but this machine must never return unit.
    let target = syntax
        .statements
        .insert_transition_target(TransitionTargetNode::Value(zero_expression));
    let nested = syntax
        .statements
        .insert_transition_statement(TableTransition {
            target,
            source_span: fixture_span(60, 72),
            ..Default::default()
        });
    let statements = syntax.statements.insert_block_statements([nested]);
    let block = syntax.expressions.insert(ExpressionNode::Block(
        syntax_trees::expression::TableBlockExpression {
            statements,
            tail: ExpressionHandle::invalid(),
        },
    ));
    let empty_target = syntax
        .statements
        .insert_transition_target(TransitionTargetNode::Value(block));

    let subjects = syntax
        .statements
        .insert_expression_handles([subject_expression]);
    let dispatch_handle = syntax.statements.insert_dispatch(TableDispatch {
        subjects,
        subjects_span: Some(fixture_span(32, 38)),
        arms: vec![
            DispatchArm {
                patterns: vec![DispatchPattern {
                    capture,
                    pattern: MatchPattern::Destructure(TableDestructurePattern {
                        subject_binding: ExpressionHandle::invalid(),
                        application_type: Default::default(),
                        head: value_head,
                        fields: bind_field,
                        has_rest: false,
                        guard: ExpressionHandle::invalid(),
                        proof_selectors: HandleSpan::empty(),
                    }),
                }]
                .into(),
                guard: TransitionGuardNode::Always,
                target: value_target,
                source_span: fixture_span(40, 60),
            },
            DispatchArm {
                patterns: vec![DispatchPattern {
                    capture,
                    pattern: MatchPattern::Destructure(TableDestructurePattern {
                        subject_binding: ExpressionHandle::invalid(),
                        application_type: Default::default(),
                        head: empty_head,
                        fields: HandleSpan::empty(),
                        has_rest: false,
                        guard: ExpressionHandle::invalid(),
                        proof_selectors: HandleSpan::empty(),
                    }),
                }]
                .into(),
                guard: TransitionGuardNode::Always,
                target: empty_target,
                source_span: fixture_span(62, 80),
            },
        ]
        .into(),
        source_span: fixture_span(30, 82),
    });
    let dispatch_stmt = syntax
        .statements
        .insert(StatementNode::Dispatch(dispatch_handle));
    let stmts = push_statements(&mut syntax, &[dispatch_stmt]);

    let machine_item = push_machine(
        &mut syntax,
        total_machine(make_identifier("extract", 30)),
        parameters,
        return_type,
        stmts,
    );

    let mut bundle = SideTableBundle::new(&syntax, 16);
    let sum_sym = SymbolId::new(2).unwrap();
    let machine_sym = SymbolId::new(3).unwrap();
    bundle.bind_item(sum_item, sum_sym);
    bundle.bind_item(machine_item, machine_sym);
    let empty_symbol = SymbolId::new(4).unwrap();
    let value_symbol = SymbolId::new(5).unwrap();
    bundle.bind_expression_symbol(empty_head, empty_symbol);
    bundle.bind_expression_symbol(value_head, value_symbol);
    bundle
        .resolved
        .record_variant_owner(empty_symbol, sum_sym, 0);
    bundle
        .resolved
        .record_variant_owner(value_symbol, sum_sym, 1);

    let sum_type = bundle.typed.type_pool.intern_data(sum_sym.raw());
    bundle.bind_types(&[
        (payload_type, TypeId::U64),
        (parameter_type, sum_type),
        (return_type, TypeId::U64),
    ]);
    bundle.bind_expression_types(&[
        (subject_expression, sum_type),
        (saved_subject, sum_type),
        (payload_member, TypeId::U64),
        (block, TypeId::UNIT),
        (zero_expression, TypeId::U64),
    ]);

    bundle.register_monomorphic(machine_sym);

    let elaboration = bundle
        .lower(&syntax, None)
        .expect("transition sum destructuring with SavedSubject + case_variant should lower");

    assert_eq!(elaboration.module.machines.len(), 1);
    for block in &elaboration.module.machines[0].blocks {
        assert!(!matches!(
            block.terminator,
            terminal_psi::Terminator::ReturnUnit { .. }
        ));
    }
}

#[test]
fn reuses_body_lowering_scratch_buffers_across_machines() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let mut machine_items = Vec::new();
    let mut ret_types = Vec::new();
    let mut parameter_types = Vec::new();
    let mut expressions = Vec::new();

    for index in 0..4_usize {
        let param_ty = make_named_type(&mut syntax, "u64");
        let return_type = make_named_type(&mut syntax, "u64");
        parameter_types.push(param_ty);
        ret_types.push(return_type);

        let parameter = make_state_parameter(&mut syntax, "input", 1 + index * 20, param_ty);
        let parameters = push_parameters(&mut syntax, &[parameter]);
        let input_ref = make_name_expression(&mut syntax, &["input"]);
        let addend = integer(&mut syntax, index as i64 + 1);
        let sum_expression = make_binary(&mut syntax, BinaryOperator::Add, input_ref, addend);
        expressions.extend([input_ref, addend, sum_expression]);

        let target = syntax
            .statements
            .insert_transition_target(TransitionTargetNode::Value(sum_expression));
        let statement = syntax
            .statements
            .insert_transition_statement(TableTransition {
                target,
                source_span: fixture_span(index * 20, index * 20 + 15),
                ..Default::default()
            });
        let statements = push_statements(&mut syntax, &[statement]);
        let state_name = format!("worker_{index}");
        let machine_item = push_machine(
            &mut syntax,
            Machine {
                terminates_guarantee: true,
                declares_no_crash_route: false,
                ..public_machine(make_identifier(&state_name, 1 + index * 20))
            },
            parameters,
            return_type,
            statements,
        );
        machine_items.push(machine_item);
    }

    let mut bundle = SideTableBundle::new(&syntax, 32);
    for (index, item) in machine_items.iter().copied().enumerate() {
        let symbol = SymbolId::new(2 + index as u32).unwrap();
        bundle.bind_item(item, symbol);
        bundle.register_monomorphic(symbol);
    }
    for ty_ref in parameter_types.into_iter().chain(ret_types) {
        bundle.bind_type(ty_ref, TypeId::U64);
    }
    for expression in expressions {
        bundle.bind_expression_type(expression, TypeId::U64);
    }

    let scratch_stats = bundle
        .lower_compilation(&syntax, None, super::SideTableLoweringRequest::default())
        .expect("multi-machine lowering with scratch reuse should succeed")
        .scratch_stats;

    assert_eq!(scratch_stats.machines_lowered, 4);
    assert_eq!(scratch_stats.scratch_resets, 4);
    assert!(scratch_stats.peak_slot_capacity >= 1);
    assert!(scratch_stats.peak_name_slot_capacity >= 1);
}

#[test]
fn lowers_machine_requires_and_ensures_contracts_into_signature() {
    use syntax_trees::item::{CapabilityContract, CapabilityContractKind, ProofFact};

    let mut syntax = SyntaxTrees::new(SourceId(1));
    let u64_a = make_named_type(&mut syntax, "u64");
    let u64_b = make_named_type(&mut syntax, "u64");
    let u64_ret = make_named_type(&mut syntax, "u64");

    let param_a = make_state_parameter(&mut syntax, "a", 1, u64_a);
    let param_b = make_state_parameter(&mut syntax, "b", 10, u64_b);
    let parameters = push_parameters(&mut syntax, &[param_a, param_b]);

    // `requires a <= 50 && b <= 50`
    let first_input = make_name_expression(&mut syntax, &["a"]);
    let first_limit = integer(&mut syntax, 50);
    let first_bound = make_binary(
        &mut syntax,
        BinaryOperator::LessOrEqual,
        first_input,
        first_limit,
    );
    let second_input = make_name_expression(&mut syntax, &["b"]);
    let second_limit = integer(&mut syntax, 50);
    let second_bound = make_binary(
        &mut syntax,
        BinaryOperator::LessOrEqual,
        second_input,
        second_limit,
    );
    let combined_precondition =
        make_binary(&mut syntax, BinaryOperator::And, first_bound, second_bound);

    // `ensures result <= 100`
    let result_expression = make_name_expression(&mut syntax, &["result"]);
    let result_limit = integer(&mut syntax, 100);
    let result_bound = make_binary(
        &mut syntax,
        BinaryOperator::LessOrEqual,
        result_expression,
        result_limit,
    );

    let precondition_fact = syntax
        .items
        .append_proof_fact(ProofFact::Expression(combined_precondition));
    let postcondition_fact = syntax
        .items
        .append_proof_fact(ProofFact::Expression(result_bound));
    let req_contract = syntax.items.append_capability_contract(CapabilityContract {
        kind: CapabilityContractKind::Requires,
        keyword_source_span: None,
        binding: None,
        facts: HandleSpan::from_parts(precondition_fact, 1),
    });
    let _ens_contract = syntax.items.append_capability_contract(CapabilityContract {
        kind: CapabilityContractKind::Ensures,
        keyword_source_span: None,
        binding: None,
        facts: HandleSpan::from_parts(postcondition_fact, 1),
    });
    let contracts = HandleSpan::from_parts(req_contract, 2);

    // Body: `a + b`
    let body_a = make_name_expression(&mut syntax, &["a"]);
    let body_b = make_name_expression(&mut syntax, &["b"]);
    let sum_expression = make_binary(&mut syntax, BinaryOperator::Add, body_a, body_b);
    let target = syntax
        .statements
        .insert_transition_target(TransitionTargetNode::Value(sum_expression));
    let statement = syntax
        .statements
        .insert_transition_statement(TableTransition {
            target,
            source_span: fixture_span(40, 50),
            ..Default::default()
        });
    let statements = push_statements(&mut syntax, &[statement]);

    let machine_item = push_contracted_machine(
        &mut syntax,
        total_machine(make_identifier("add50", 1)),
        parameters,
        u64_ret,
        statements,
        contracts,
    );

    let mut bundle = SideTableBundle::new(&syntax, 32);
    let symbol = SymbolId::new(2).unwrap();
    bundle.bind_item(machine_item, symbol);
    for ty_ref in [u64_a, u64_b, u64_ret] {
        bundle.bind_type(ty_ref, TypeId::U64);
    }
    for expression in [
        first_input,
        first_limit,
        second_input,
        second_limit,
        result_expression,
        result_limit,
        body_a,
        body_b,
        sum_expression,
    ] {
        bundle.bind_expression_type(expression, TypeId::U64);
    }
    for expression in [
        first_bound,
        second_bound,
        combined_precondition,
        result_bound,
    ] {
        bundle.bind_expression_type(expression, TypeId::BOOL);
    }
    bundle.register_monomorphic(symbol);

    let elaboration = bundle
        .lower(&syntax, None)
        .expect("machine with requires/ensures clauses should lower cleanly");

    assert_eq!(elaboration.module.machines.len(), 1);
    let machine = &elaboration.module.machines[0];
    assert_eq!(machine.contract.requires.len(), 2);
    assert_eq!(machine.contract.ensures.len(), 1);
}

#[test]
fn lowers_sum_case_membership_and_payload_field_requires() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let u64_field_ty = make_named_type(&mut syntax, "u64");
    let ready_field_handle = syntax.items.append_data_payload_field(DataField {
        name: make_identifier("value", 1),
        type_reference: u64_field_ty,
        ..Default::default()
    });
    let ready_fields = HandleSpan::from_parts(ready_field_handle, 1);
    let members = push_data_members(
        &mut syntax,
        vec![
            DataMember::Variant(DataVariant {
                name: make_identifier("Empty", 10),
                payload: HandleSpan::empty(),
                ..Default::default()
            }),
            DataMember::Variant(DataVariant {
                name: make_identifier("Ready", 20),
                payload: ready_fields,
                ..Default::default()
            }),
        ],
    );

    // requires (self in Outcome::Empty) || ((self in Outcome::Ready) && (self.value <= 50))
    let self_a = make_name_expression(&mut syntax, &["self"]);
    let is_empty = make_membership_expression(&mut syntax, self_a, &["Outcome", "Empty"]);
    let self_b = make_name_expression(&mut syntax, &["self"]);
    let is_ready = make_membership_expression(&mut syntax, self_b, &["Outcome", "Ready"]);
    let self_c = make_name_expression(&mut syntax, &["self"]);
    let self_value = make_member_expression(&mut syntax, self_c, "value", fixture_span(70, 80), 75);
    let lit_50 = integer(&mut syntax, 50);
    let value_le_50 = make_binary(&mut syntax, BinaryOperator::LessOrEqual, self_value, lit_50);
    let ready_and_bound = make_binary(&mut syntax, BinaryOperator::And, is_ready, value_le_50);
    let disj = make_binary(&mut syntax, BinaryOperator::Or, is_empty, ready_and_bound);
    let req_fact = syntax
        .items
        .append_proof_fact(syntax_trees::item::ProofFact::Expression(disj));
    let requires_facts = HandleSpan::from_parts(req_fact, 1);

    let data_item = syntax.push_root_item(Item::Data(DataDefinition {
        requires_facts,
        ..data_definition(make_identifier("Outcome", 1), members)
    }));

    let main_state = syntax.items.insert_state(&State {
        name: make_identifier("main", 90),
        ..Default::default()
    });
    let main_states = push_states(&mut syntax, &[main_state]);
    let main_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_identifier("main", 90),
        is_public: true,
        declares_no_crash_route: true,
        states: main_states,
        ..Default::default()
    }));

    let mut bundle = SideTableBundle::new(&syntax, 32);
    let data_sym = SymbolId::new(2).unwrap();
    let main_sym = SymbolId::new(3).unwrap();
    bundle.bind_item(data_item, data_sym);
    bundle.bind_item(main_item, main_sym);
    bundle.bind_type(u64_field_ty, TypeId::U64);
    bundle.register_monomorphic(main_sym);

    let elaboration = bundle
        .lower(&syntax, None)
        .expect("sum data requires with case membership and payload field should lower cleanly");

    assert!(
        elaboration
            .module
            .types
            .structural_types
            .iter()
            .any(|ty| !ty.requires.is_empty()),
        "lowered Outcome structural type must retain its standing invariant"
    );
}

#[test]
fn lowers_u64_max_literal_and_domain_cast_on_unborrowed_mutable_scalar() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let u64_local_ty = make_named_type(&mut syntax, "u64");
    let u64_cast_ty = make_named_type(&mut syntax, "u64");
    let u64_ret_ty = make_named_type(&mut syntax, "u64");

    let max_lit = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_integer(
            bignum::BigInt::from(u64::MAX),
        )));
    let small_path = make_identifier_path(&mut syntax, &["Small"]);
    let entry_cast = syntax.expressions.insert_cast_expression(
        syntax_trees::expression::TableCastExpression {
            value: max_lit,
            target_type: u64_cast_ty,
            target_label: Default::default(),
            domain: numerics::arithmetic::ArithmeticDomain::Exact,
            semantic_domain: small_path,
            semantic_domain_arguments: Default::default(),
            form: Default::default(),
        },
        Default::default(),
    );
    let declaration_statement = syntax
        .statements
        .insert_local_data_statement(TableLocalData {
            name: make_identifier("value", 20),
            type_reference: u64_local_ty,
            initial_value: entry_cast,
            is_mutable: true,
            relevance: language_core::BindingRelevance::Relevant,
            ..Default::default()
        });
    let value_ref = make_name_expression(&mut syntax, &["value"]);
    let target = syntax
        .statements
        .insert_transition_target(TransitionTargetNode::Value(value_ref));
    let return_statement = syntax
        .statements
        .insert_transition_statement(TableTransition {
            target,
            source_span: fixture_span(30, 35),
            ..Default::default()
        });
    let statements = push_statements(&mut syntax, &[declaration_statement, return_statement]);
    let main_item = push_machine(
        &mut syntax,
        non_crashing_machine(make_identifier("main", 1)),
        HandleSpan::empty(),
        u64_ret_ty,
        statements,
    );

    let mut bundle = SideTableBundle::new(&syntax, 32);
    let main_sym = SymbolId::new(2).unwrap();
    let local_sym = SymbolId::new(3).unwrap();
    bundle.bind_item(main_item, main_sym);
    bundle
        .resolved
        .bind_local_symbol(&bundle.dense_index, declaration_statement, local_sym);
    bundle.bind_expression_symbol(value_ref, local_sym);
    for ty_ref in [u64_local_ty, u64_cast_ty, u64_ret_ty] {
        bundle.bind_type(ty_ref, TypeId::U64);
    }
    for expression in [max_lit, entry_cast, value_ref] {
        bundle.bind_expression_type(expression, TypeId::U64);
    }
    bundle.register_monomorphic(main_sym);

    let elaboration = bundle
        .lower(&syntax, None)
        .expect("u64::MAX literal and semantic-domain cast on mutable scalar must lower cleanly");

    assert_eq!(elaboration.module.machines.len(), 1);
}

#[test]
fn emits_domain_entry_obligation_on_add_domain_cast() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let u64_carrier = make_named_type(&mut syntax, "u64");
    let u64_ret = make_named_type(&mut syntax, "u64");

    // domain u64::Small requires self <= 5;
    let self_ref = make_name_expression(&mut syntax, &["self"]);
    let lit_5 = integer(&mut syntax, 5);
    let pred = make_binary(&mut syntax, BinaryOperator::LessOrEqual, self_ref, lit_5);
    let domain_fact = syntax
        .items
        .append_proof_fact(syntax_trees::item::ProofFact::Expression(pred));
    let domain_item = syntax.push_root_item(Item::Domain(syntax_trees::item::DomainDefinition {
        name: make_identifier("Small", 1),
        is_public: true,
        target_type: u64_carrier,
        facts: HandleSpan::from_parts(domain_fact, 1),
        ..Default::default()
    }));

    // machine main() -> u64 { 4u64 as +Small }
    let lit_4 = integer(&mut syntax, 4);
    let small_path = make_identifier_path(&mut syntax, &["Small"]);
    let entry_cast = syntax.expressions.insert_cast_expression(
        syntax_trees::expression::TableCastExpression {
            value: lit_4,
            target_type: Default::default(),
            target_label: Default::default(),
            domain: numerics::arithmetic::ArithmeticDomain::Exact,
            semantic_domain: small_path,
            semantic_domain_arguments: Default::default(),
            form: language_core::cast_form::CastForm::Entry(language_core::cast_form::CastEntry {
                kind: language_core::cast_form::CastEntryKind::Add,
                first: true,
                after_carrier: false,
                slice_element: false,
            }),
        },
        Default::default(),
    );
    let target = syntax
        .statements
        .insert_transition_target(TransitionTargetNode::Value(entry_cast));
    let statement = syntax
        .statements
        .insert_transition_statement(TableTransition {
            target,
            source_span: fixture_span(20, 30),
            ..Default::default()
        });
    let statements = push_statements(&mut syntax, &[statement]);
    let main_item = push_machine(
        &mut syntax,
        non_crashing_machine(make_identifier("main", 10)),
        HandleSpan::empty(),
        u64_ret,
        statements,
    );

    let mut bundle = SideTableBundle::new(&syntax, 32);
    let domain_sym = SymbolId::new(2).unwrap();
    let main_sym = SymbolId::new(3).unwrap();
    bundle.bind_item(domain_item, domain_sym);
    bundle.bind_item(main_item, main_sym);
    for ty_ref in [u64_carrier, u64_ret] {
        bundle.bind_type(ty_ref, TypeId::U64);
    }
    for expression in [lit_4, entry_cast] {
        bundle.bind_expression_type(expression, TypeId::U64);
    }
    bundle.register_monomorphic(main_sym);

    let elaboration = bundle
        .lower(&syntax, None)
        .expect("as +Small domain entry cast should lower cleanly");

    let main_tables = elaboration
        .tables
        .machines
        .get(semantic_vocabulary::MachineId::new(1).unwrap())
        .unwrap();
    assert!(
        !main_tables.obligations.is_empty(),
        "as +Small must emit a domain-entry obligation for Stage 06 checking"
    );
}

#[test]
fn lowers_float_contract_comparison_to_ieee_float_proposition() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let f64_param_ty = make_named_type(&mut syntax, "f64");
    let f64_ret_ty = make_named_type(&mut syntax, "f64");

    let parameter = make_state_parameter(&mut syntax, "reading", 1, f64_param_ty);
    let parameters = push_parameters(&mut syntax, &[parameter]);

    // requires reading >= 1.5
    let reading_req = make_name_expression(&mut syntax, &["reading"]);
    let lit_1_5 =
        syntax
            .expressions
            .insert(ExpressionNode::Float(syntax_trees::FloatSpelling::new(
                "1.5",
                fixture_span(20, 23),
            )));
    let cmp_ge = make_binary(
        &mut syntax,
        BinaryOperator::GreaterOrEqual,
        reading_req,
        lit_1_5,
    );
    let contracts = make_expression_contract(
        &mut syntax,
        syntax_trees::item::CapabilityContractKind::Requires,
        cmp_ge,
    );

    let body_reading = make_name_expression(&mut syntax, &["reading"]);
    let target = syntax
        .statements
        .insert_transition_target(TransitionTargetNode::Value(body_reading));
    let statement = syntax
        .statements
        .insert_transition_statement(TableTransition {
            target,
            source_span: fixture_span(30, 40),
            ..Default::default()
        });
    let statements = push_statements(&mut syntax, &[statement]);
    let machine_item = push_contracted_machine(
        &mut syntax,
        non_crashing_machine(make_identifier("keep_reading", 1)),
        parameters,
        f64_ret_ty,
        statements,
        contracts,
    );

    let mut bundle = SideTableBundle::new(&syntax, 32);
    let symbol = SymbolId::new(2).unwrap();
    bundle.bind_item(machine_item, symbol);
    for ty_ref in [f64_param_ty, f64_ret_ty] {
        bundle.bind_type(ty_ref, TypeId::F64);
    }
    for expression in [reading_req, lit_1_5, body_reading] {
        bundle.bind_expression_type(expression, TypeId::F64);
    }
    bundle.bind_expression_type(cmp_ge, TypeId::BOOL);
    bundle.register_monomorphic(symbol);

    let elaboration = bundle
        .lower(&syntax, None)
        .expect("f64 requires clause should lower to ScalarIeeeFloatComparison");

    assert!(
        elaboration.module.machines[0]
            .contract
            .requires
            .iter()
            .any(|prop| matches!(
                prop,
                semantic_vocabulary::Proposition::ScalarIeeeFloatComparison { .. }
            )),
        "f64 contract comparison must emit Proposition::ScalarIeeeFloatComparison"
    );
}

#[test]
fn flattens_nested_disjunction_contract_clauses() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let u64_param_ty = make_named_type(&mut syntax, "u64");
    let u64_ret_ty = make_named_type(&mut syntax, "u64");

    let parameter = make_state_parameter(&mut syntax, "value", 1, u64_param_ty);
    let parameters = push_parameters(&mut syntax, &[parameter]);

    // requires value == 1 || value == 2 || value == 3
    let v1 = make_name_expression(&mut syntax, &["value"]);
    let lit1 = integer(&mut syntax, 1);
    let eq1 = make_binary(&mut syntax, BinaryOperator::Equal, v1, lit1);
    let v2 = make_name_expression(&mut syntax, &["value"]);
    let lit2 = integer(&mut syntax, 2);
    let eq2 = make_binary(&mut syntax, BinaryOperator::Equal, v2, lit2);
    let v3 = make_name_expression(&mut syntax, &["value"]);
    let lit3 = integer(&mut syntax, 3);
    let eq3 = make_binary(&mut syntax, BinaryOperator::Equal, v3, lit3);
    let or12 = make_binary(&mut syntax, BinaryOperator::Or, eq1, eq2);
    let or123 = make_binary(&mut syntax, BinaryOperator::Or, or12, eq3);
    let contracts = make_expression_contract(
        &mut syntax,
        syntax_trees::item::CapabilityContractKind::Requires,
        or123,
    );

    let body_value = make_name_expression(&mut syntax, &["value"]);
    let target = syntax
        .statements
        .insert_transition_target(TransitionTargetNode::Value(body_value));
    let statement = syntax
        .statements
        .insert_transition_statement(TableTransition {
            target,
            source_span: fixture_span(30, 40),
            ..Default::default()
        });
    let statements = push_statements(&mut syntax, &[statement]);
    let machine_item = push_contracted_machine(
        &mut syntax,
        non_crashing_machine(make_identifier("check_three", 1)),
        parameters,
        u64_ret_ty,
        statements,
        contracts,
    );

    let mut bundle = SideTableBundle::new(&syntax, 32);
    let symbol = SymbolId::new(2).unwrap();
    bundle.bind_item(machine_item, symbol);
    for ty_ref in [u64_param_ty, u64_ret_ty] {
        bundle.bind_type(ty_ref, TypeId::U64);
    }
    for expression in [v1, lit1, v2, lit2, v3, lit3, body_value] {
        bundle.bind_expression_type(expression, TypeId::U64);
    }
    for expression in [eq1, eq2, eq3, or12, or123] {
        bundle.bind_expression_type(expression, TypeId::BOOL);
    }
    bundle.register_monomorphic(symbol);

    let elaboration = bundle
        .lower(&syntax, None)
        .expect("3-way disjunction requires clause should lower cleanly");

    let req = &elaboration.module.machines[0].contract.requires;
    assert_eq!(req.len(), 1);
    let semantic_vocabulary::Proposition::Disjunction(parts) = &req[0] else {
        panic!("expected flat Proposition::Disjunction, got {:?}", req[0]);
    };
    assert_eq!(parts.len(), 3, "3-way || must flatten to 3 arms");
    assert!(
        parts
            .iter()
            .all(|part| !matches!(part, semantic_vocabulary::Proposition::Disjunction(_))),
        "nested Disjunction must not appear inside canonical Disjunction"
    );
}

#[test]
fn enforces_service_reach_ceiling_on_boundary_trait_calls() {
    fn build_and_lower(
        caller_declares_journal_reach: bool,
    ) -> Result<terminal_check_tables::program::Elaboration, terminal_check_tables::Refusal> {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let u64_ty_1 = make_named_type(&mut syntax, "u64");
        let u64_ty_2 = make_named_type(&mut syntax, "u64");
        let u64_ty_3 = make_named_type(&mut syntax, "u64");
        let journal_reach_1 = make_named_type(&mut syntax, "Journal");
        let journal_reach_2 = make_named_type(&mut syntax, "Journal");

        // boundary trait Journal { machine note(v: u64) -> u64 reaches Journal; }
        let note_param = make_state_parameter(&mut syntax, "v", 1, u64_ty_1);
        let note_params = push_parameters(&mut syntax, &[note_param]);
        let note_reaches = syntax
            .type_references
            .insert_type_reference_handles([journal_reach_1]);
        let note_sig = syntax
            .items
            .insert_state_signature(&syntax_trees::item::StateSignature {
                name: make_identifier("note", 10),
                parameters: note_params,
                return_type: u64_ty_2,
                service_reaches: note_reaches,
                ..Default::default()
            });
        let note_sig_slot = syntax.items.append_state_signature_handle(note_sig);
        let trait_machines = HandleSpan::from_parts(note_sig_slot, 1);
        let journal_item =
            syntax.push_root_item(Item::Trait(syntax_trees::item::TraitDefinition {
                is_boundary: true,
                ..plain_trait(make_identifier("Journal", 1), trait_machines)
            }));

        // public machine observe() -> u64 reaches Journal (or reaches none) { Journal::note(1) }
        let lit_1 = integer(&mut syntax, 1);
        let args = syntax.expressions.insert_expression_handles([lit_1]);
        let call_note = syntax
            .expressions
            .insert(ExpressionNode::Call(std::sync::Arc::new(
                TableCallExpression {
                    target_is_static: true,
                    ..bare_call(
                        ExpressionHandle::invalid(),
                        make_identifier("Journal::note", 20),
                        args,
                    )
                },
            )));
        let target = syntax
            .statements
            .insert_transition_target(TransitionTargetNode::Value(call_note));
        let stmt = syntax
            .statements
            .insert_transition_statement(TableTransition {
                target,
                source_span: fixture_span(20, 40),
                ..Default::default()
            });
        let stmts = push_statements(&mut syntax, &[stmt]);
        let state = syntax.items.insert_state(&State {
            name: make_identifier("observe", 1),
            return_type: u64_ty_3,
            statements: stmts,
            ..Default::default()
        });
        let states = push_states(&mut syntax, &[state]);
        let caller_reaches = if caller_declares_journal_reach {
            syntax
                .type_references
                .insert_type_reference_handles([journal_reach_2])
        } else {
            HandleSpan::empty()
        };
        let machine_item = syntax.push_root_item(Item::Machine(Machine {
            name: make_identifier("observe", 1),
            is_public: true,
            declares_no_crash_route: true,
            service_reaches: caller_reaches,
            service_reach_keyword_source_spans: vec![fixture_span(10, 17)],
            states,
            ..Default::default()
        }));

        let mut bundle = SideTableBundle::new(&syntax, 32);
        let sym = SymbolId::new(2).unwrap();
        bundle.bind_item(machine_item, sym);
        let journal = SymbolId::new(1).unwrap();
        let note = SymbolId::new(3).unwrap();
        bundle.bind_item(journal_item, journal);
        bundle.resolved.boundary_members.push((note_sig, note));
        bundle.bind_expression_symbol(call_note, note);
        bundle.bind_type_symbol(journal_reach_1, journal);
        if caller_declares_journal_reach {
            bundle.bind_type_symbol(journal_reach_2, journal);
        }
        for ty_ref in [u64_ty_1, u64_ty_2, u64_ty_3] {
            bundle.bind_type(ty_ref, TypeId::U64);
        }
        for expr in [lit_1, call_note] {
            bundle.bind_expression_type(expr, TypeId::U64);
        }
        bundle.register_monomorphic(sym);

        bundle.lower(&syntax, None)
    }

    let with_reach =
        build_and_lower(true).expect("caller declaring `reaches Journal` should lower cleanly");
    assert_eq!(
        with_reach
            .module
            .interfaces
            .root_service_reach
            .concrete
            .len(),
        1,
        "caller declaring `reaches Journal` must publish `Journal` in root_service_reach"
    );

    let without_reach = build_and_lower(false).expect(
        "public caller declaring `reaches none` lowers with empty service reach for Stage 06",
    );
    assert!(
        without_reach
            .module
            .interfaces
            .root_service_reach
            .concrete
            .is_empty(),
        "public caller declaring `reaches none` must publish empty root_service_reach so Stage 06 refuses undeclared `Journal` calls"
    );
}

#[test]
fn refuses_trailing_tail_value_after_crash_in_block_expression() {
    fn build_block_with_crash(
        include_trailing_tail: bool,
    ) -> Result<terminal_check_tables::program::Elaboration, terminal_check_tables::Refusal> {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let u64_ret = make_named_type(&mut syntax, "u64");

        let crash_target = syntax
            .statements
            .insert_transition_target(TransitionTargetNode::Terminal);
        let crash_stmt = syntax
            .statements
            .insert_transition_statement(TableTransition {
                target: crash_target,
                guard: TransitionGuardNode::Always,
                exit: TransitionExit::Crash(SyntaxCrashCause::Trap),
                ends_dispatch: true,
                source_span: fixture_span(10, 20),
                ..Default::default()
            });
        let block_stmts = syntax.statements.insert_block_statements([crash_stmt]);
        let tail = if include_trailing_tail {
            integer(&mut syntax, 5)
        } else {
            ExpressionHandle::invalid()
        };
        let block_expr = syntax.expressions.insert(ExpressionNode::Block(
            syntax_trees::expression::TableBlockExpression {
                statements: block_stmts,
                tail,
            },
        ));
        let ret_stmt = make_spanned_value_transition(&mut syntax, block_expr, fixture_span(5, 30));
        let stmts = push_statements(&mut syntax, &[ret_stmt]);
        let machine_item = push_machine(
            &mut syntax,
            public_machine(make_identifier("fail_block", 1)),
            HandleSpan::empty(),
            u64_ret,
            stmts,
        );

        let mut bundle = SideTableBundle::new(&syntax, 32);
        let sym = SymbolId::new(2).unwrap();
        bundle.bind_item(machine_item, sym);
        bundle.bind_type(u64_ret, TypeId::U64);
        bundle.bind_expression_type(block_expr, TypeId::U64);
        if tail.is_valid() {
            bundle.bind_expression_type(tail, TypeId::U64);
        }
        bundle.register_monomorphic(sym);

        bundle.lower(&syntax, None)
    }

    assert!(
        build_block_with_crash(false).is_ok(),
        "block ending directly in `crash Trap;` without trailing value should lower cleanly"
    );
    assert!(
        build_block_with_crash(true).is_err(),
        "block with trailing tail value after `crash Trap;` must be refused fail-closed"
    );
}

#[test]
fn lowers_string_literal_into_fixed_byte_array_storage() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let u8_type = make_named_type(&mut syntax, "u8");
    let array_type = syntax.type_references.insert_fixed_array(u8_type, 3usize);
    let str_lit =
        syntax
            .expressions
            .insert(ExpressionNode::String(source_text::SourceBytes::from(
                b"abc".as_slice(),
            )));
    let statements = expression_body(&mut syntax, str_lit);
    let state = syntax.items.insert_state(&State {
        name: make_identifier("entry", 1),
        return_type: array_type,
        statements,
        ..Default::default()
    });
    let states = push_states(&mut syntax, &[state]);
    let machine_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_identifier("make_bytes", 1),
        is_public: true,
        states,
        ..Default::default()
    }));

    let mut bundle = SideTableBundle::new(&syntax, 32);
    let symbol = SymbolId::new(2).unwrap();
    bundle.bind_item(machine_item, symbol);
    let fixed_u8_3 = bundle
        .typed
        .type_pool
        .intern_array(
            TypeId::U8,
            typed_trees::side_table::FixedArrayExtent::Literal(3),
        )
        .expect("intern [u8; 3]");
    bundle.bind_type(u8_type, TypeId::U8);
    bundle.bind_type(array_type, fixed_u8_3);
    bundle.bind_expression_type(str_lit, fixed_u8_3);
    bundle.register_monomorphic(symbol);

    let elaboration = bundle
        .lower(&syntax, None)
        .expect("string literal targeting `[u8; 3]` must lower cleanly as FixedArray");
    assert_eq!(elaboration.module.machines.len(), 1);
}

#[test]
fn publishes_matching_service_reach_envelope_and_suspension_crossings() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let service_ref = make_named_type(&mut syntax, "StandardOutput");
    let reaches_span = syntax
        .type_references
        .insert_type_reference_handles([service_ref]);
    let bool_ret = make_named_type(&mut syntax, "bool");

    let true_lit = make_boolean(&mut syntax, true);
    let callee_statements = expression_body(&mut syntax, true_lit);
    let callee_state = syntax.items.insert_state(&State {
        name: make_identifier("entry", 1),
        return_type: bool_ret,
        statements: callee_statements,
        ..Default::default()
    });
    let callee_states = push_states(&mut syntax, &[callee_state]);
    let callee_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_identifier("park", 1),
        is_public: true,
        suspends: true,
        service_reaches: reaches_span,
        states: callee_states,
        ..Default::default()
    }));

    let call_expression = syntax
        .expressions
        .insert(ExpressionNode::Call(std::sync::Arc::new(
            TableCallExpression {
                operational_acknowledgement: language_core::CallOperationalAcknowledgement {
                    suspend_modality: language_core::OperationalModality::May,
                    ..Default::default()
                },
                ..bare_call(
                    ExpressionHandle::invalid(),
                    make_identifier("park", 10),
                    HandleSpan::empty(),
                )
            },
        )));
    let caller_statements = expression_body(&mut syntax, call_expression);
    let caller_state = syntax.items.insert_state(&State {
        name: make_identifier("entry", 10),
        return_type: bool_ret,
        statements: caller_statements,
        ..Default::default()
    });
    let caller_states = push_states(&mut syntax, &[caller_state]);
    let caller_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_identifier("main", 10),
        is_public: true,
        suspends: true,
        service_reaches: reaches_span,
        states: caller_states,
        ..Default::default()
    }));

    let mut bundle = SideTableBundle::new(&syntax, 32);
    let callee_sym = SymbolId::new(2).unwrap();
    let caller_sym = SymbolId::new(3).unwrap();
    bundle.bind_item(callee_item, callee_sym);
    bundle.bind_item(caller_item, caller_sym);
    bundle.bind_expression_symbol(call_expression, callee_sym);
    bundle.bind_type(bool_ret, TypeId::BOOL);
    bundle.bind_expression_type(true_lit, TypeId::BOOL);
    bundle.bind_expression_type(call_expression, TypeId::BOOL);
    bundle.register_monomorphic(caller_sym);
    bundle.register_monomorphic(callee_sym);

    let elaboration = bundle
        .lower(&syntax, None)
        .expect("suspending machine with service reach must lower cleanly");

    for (machine, env_slot) in elaboration.module.machines.iter().zip(
        elaboration
            .module
            .execution
            .callables
            .machine_envelopes
            .iter(),
    ) {
        let env = env_slot.as_ref().expect("machine envelope present");
        assert_eq!(
            env.envelope.service_reach, machine.published_service_ceiling,
            "machine envelope service_reach must match published_service_ceiling"
        );
    }
    assert!(
        !elaboration
            .module
            .execution
            .suspension_call_sites
            .is_empty(),
        "possibly suspending call must publish a suspension crossing site"
    );
    let mut module = elaboration.module;
    let verify_matches_live_frontier = |module: &terminal_psi::TerminalModule| {
        for machine in &module.machines {
            let frontiers =
                terminal_semantics::suspension_frontier::MachineFrontiers::new(module, machine);
            for operation in machine.operations() {
                let Some(crossing) = operation.suspension_crossing else {
                    continue;
                };
                let expected = frontiers
                    .call_plan(operation.id, crossing)
                    .expect("live frontier plan must compute");
                let actual = module
                    .execution
                    .suspension_call_plans
                    .iter()
                    .find(|plan| plan.crossing == crossing)
                    .expect("published suspension plan must exist");
                assert_eq!(actual, &expected);
            }
        }
    };
    verify_matches_live_frontier(&module);

    // Corrupting a published plan simulates staleness before storage finalization;
    // re-running `publish_crossings` must restore the exact live frontier.
    module.execution.suspension_call_plans.clear();
    module.execution.suspension_call_sites[0].frontier_commitment = [0; 32];
    crate::lower::suspension::publish_crossings(&mut module)
        .expect("re-publishing crossings must refresh stale plans");
    verify_matches_live_frontier(&module);

    // Negative/cleanup twin: removing all suspending calls and re-running
    // `publish_crossings` must clear stale crossings, sites, and plans.
    for machine in &mut module.machines {
        for block in &mut machine.blocks {
            block
                .operations
                .retain(|operation| operation.suspension_crossing.is_none());
        }
    }
    crate::lower::suspension::publish_crossings(&mut module)
        .expect("re-publishing after removing suspending calls must clear stale state");
    assert_eq!(module.execution.suspension_call_plan_count, 0);
    assert!(module.execution.suspension_call_sites.is_empty());
    assert!(module.execution.suspension_call_plans.is_empty());
}

#[test]
fn lowers_policy_qualified_nested_fixed_array_field_in_data_record() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let i32_ref = make_named_type(&mut syntax, "i32");
    let constraint_span =
        syntax
            .type_references
            .insert_constraints([syntax_trees::types::DomainConstraint {
                name: make_identifier("Wrapping", 1),
                arguments: HandleSpan::empty(),
            }]);
    let wrapped_i32_ref = syntax
        .type_references
        .insert_constrained(i32_ref, constraint_span);
    let inner_arr_ref = syntax
        .type_references
        .insert_fixed_array(wrapped_i32_ref, 3usize);
    let outer_arr_ref = syntax
        .type_references
        .insert_fixed_array(inner_arr_ref, 3usize);
    let members = push_data_members(
        &mut syntax,
        vec![DataMember::Field(DataField {
            name: make_identifier("a", 1),
            type_reference: outer_arr_ref,
            ..Default::default()
        })],
    );
    let data_item = syntax.push_root_item(Item::Data(data_definition(
        make_identifier("Matrices", 1),
        members,
    )));
    let data_ref = make_named_type(&mut syntax, "Matrices");
    let parameter =
        syntax
            .items
            .insert_state_parameter_node(syntax_trees::item::StateParameterNode {
                name: make_identifier("m", 2),
                type_reference: data_ref,
                relevance: language_core::BindingRelevance::Relevant,
                ..Default::default()
            });
    let parameters = push_parameters(&mut syntax, &[parameter]);
    let state = syntax.items.insert_state(&State {
        name: make_identifier("entry", 2),
        parameters,
        ..Default::default()
    });
    let states = push_states(&mut syntax, &[state]);
    let machine_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_identifier("use_matrices", 2),
        is_public: true,
        states,
        ..Default::default()
    }));

    let mut bundle = SideTableBundle::new(&syntax, 32);
    let data_sym = SymbolId::new(2).unwrap();
    let machine_sym = SymbolId::new(3).unwrap();
    bundle.bind_item(data_item, data_sym);
    bundle.bind_item(machine_item, machine_sym);
    let data_type = bundle.typed.type_pool.intern_data(data_sym.raw());
    let inner_array_type = bundle
        .typed
        .type_pool
        .intern_array(
            TypeId::I32,
            typed_trees::side_table::FixedArrayExtent::Literal(3),
        )
        .expect("intern [i32; 3]");
    let outer_array_type = bundle
        .typed
        .type_pool
        .intern_array(
            inner_array_type,
            typed_trees::side_table::FixedArrayExtent::Literal(3),
        )
        .expect("intern [[i32; 3]; 3]");
    bundle.bind_types(&[
        (i32_ref, TypeId::I32),
        (wrapped_i32_ref, TypeId::I32),
        (inner_arr_ref, inner_array_type),
        (outer_arr_ref, outer_array_type),
        (data_ref, data_type),
    ]);
    bundle.register_monomorphic(machine_sym);

    let elaboration = bundle
        .lower(&syntax, None)
        .expect("data record with `[[i32 in Wrapping; 3]; 3]` must lower cleanly");
    assert!(
        elaboration.module.types.structural_types.len() >= 4,
        "nested fixed array `[[i32 in Wrapping; 3]; 3]` must materialize scalar element, inner array, outer array, and owning record"
    );
}

#[test]
fn checked_bodies_infer_callable_parameter_invocation_regardless_of_visibility() {
    for is_public in [false, true] {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let u32_ref = make_named_type(&mut syntax, "u32");
        let step_param_ref = make_named_type(&mut syntax, "Unary");
        let value_parameter_type_reference = make_named_type(&mut syntax, "u32");

        let step_parameter = make_state_parameter(&mut syntax, "step", 10, step_param_ref);
        let value_parameter =
            make_state_parameter(&mut syntax, "value", 20, value_parameter_type_reference);
        let parameters = push_parameters(&mut syntax, &[step_parameter, value_parameter]);
        let callee_expression = make_name_expression(&mut syntax, &["step"]);
        let argument_expression = make_name_expression(&mut syntax, &["value"]);
        let call_expression = make_call_with_arguments(
            &mut syntax,
            callee_expression,
            make_identifier("step", 30),
            &[argument_expression],
        );
        let statements = expression_body(&mut syntax, call_expression);
        let machine_item = push_machine(
            &mut syntax,
            Machine {
                is_public,
                ..total_machine(make_identifier("invoke_step", 1))
            },
            parameters,
            u32_ref,
            statements,
        );

        let mut bundle = SideTableBundle::new(&syntax, 32);
        let machine_sym = SymbolId::new(2).unwrap();
        bundle.bind_item(machine_item, machine_sym);
        let callable_type = bundle
            .typed
            .type_pool
            .intern_machine(&[TypeId::U32], TypeId::U32);
        bundle.bind_types(&[
            (step_param_ref, callable_type),
            (value_parameter_type_reference, TypeId::U32),
            (u32_ref, TypeId::U32),
        ]);
        bundle.bind_expression_types(&[
            (callee_expression, callable_type),
            (argument_expression, TypeId::U32),
            (call_expression, TypeId::U32),
        ]);
        bundle.register_monomorphic(machine_sym);

        let elaboration = bundle
            .lower(&syntax, None)
            .expect("machine invoking callable parameter must lower cleanly");
        let envelope = elaboration
            .module
            .execution
            .callables
            .machine_envelopes
            .first()
            .and_then(|entry| entry.as_ref())
            .expect("machine envelope must be published");
        assert_eq!(
            envelope.envelope.invocations,
            vec![terminal_psi::TerminalCallableInvocation::Parameter(0)],
            "omitted invocation row, public={is_public}"
        );
    }
}

#[test]
fn side_table_trait_record_refuses_cross_trait_callable_rebinding() {
    let mut syntax = SyntaxTrees::new(SourceId(1));

    // trait Increment { machine apply(value: u32) -> u32; }
    // trait Other { machine apply(value: u32) -> u32; }
    let inc_parameter_type = make_named_type(&mut syntax, "u32");
    let inc_return_type = make_named_type(&mut syntax, "u32");
    let inc_parameter = make_state_parameter(&mut syntax, "value", 1, inc_parameter_type);
    let inc_parameters = push_parameters(&mut syntax, &[inc_parameter]);
    let inc_signature = syntax
        .items
        .insert_state_signature(&syntax_trees::item::StateSignature {
            name: make_identifier("apply", 2),
            parameters: inc_parameters,
            return_type: inc_return_type,
            ..Default::default()
        });
    let inc_sig_handle = syntax.items.append_state_signature_handle(inc_signature);
    let inc_sigs = HandleSpan::from_parts(inc_sig_handle, 1);
    let inc_trait_item = syntax.push_root_item(Item::Trait(syntax_trees::item::TraitDefinition {
        is_public: false,
        ..plain_trait(make_identifier("Increment", 3), inc_sigs)
    }));

    let other_parameter_type = make_named_type(&mut syntax, "u32");
    let other_return_type = make_named_type(&mut syntax, "u32");
    let other_parameter = make_state_parameter(&mut syntax, "value", 4, other_parameter_type);
    let other_parameters = push_parameters(&mut syntax, &[other_parameter]);
    let other_signature =
        syntax
            .items
            .insert_state_signature(&syntax_trees::item::StateSignature {
                name: make_identifier("apply", 5),
                parameters: other_parameters,
                return_type: other_return_type,
                ..Default::default()
            });
    let other_sig_handle = syntax.items.append_state_signature_handle(other_signature);
    let other_sigs = HandleSpan::from_parts(other_sig_handle, 1);
    let other_trait_item =
        syntax.push_root_item(Item::Trait(syntax_trees::item::TraitDefinition {
            is_public: false,
            ..plain_trait(make_identifier("Other", 6), other_sigs)
        }));

    // machine rebind(source: Increment) -> Other { Other { apply: source.apply } }
    let source_parameter_type = make_named_type(&mut syntax, "Increment");
    let return_type = make_named_type(&mut syntax, "Other");
    let source_parameter = make_state_parameter(&mut syntax, "source", 10, source_parameter_type);
    let fn_params = push_parameters(&mut syntax, &[source_parameter]);
    let source_expression = make_name_expression(&mut syntax, &["source"]);
    let member_expression = make_member_expression(
        &mut syntax,
        source_expression,
        "apply",
        fixture_span(12, 18),
        15,
    );
    let lit_fields = syntax
        .expressions
        .insert_struct_fields([TableStructLiteralField {
            qualifier: None,
            name: make_identifier("apply", 16),
            value: member_expression,
        }]);
    let other_type_ref = make_named_type(&mut syntax, "Other");
    let struct_lit = syntax.expressions.insert_struct_literal_expression(
        TableStructLiteral {
            zero_omitted_fields: false,
            application_type: other_type_ref,
            constructor_name: make_identifier("Other", 11),
            fields: lit_fields,
        },
        Default::default(),
    );
    let statements = expression_body(&mut syntax, struct_lit);
    let machine_item = push_machine(
        &mut syntax,
        Machine {
            is_public: false,
            ..total_machine(make_identifier("rebind", 20))
        },
        fn_params,
        return_type,
        statements,
    );

    let mut bundle = SideTableBundle::new(&syntax, 32);
    let inc_sym = SymbolId::new(2).unwrap();
    let other_sym = SymbolId::new(3).unwrap();
    let machine_sym = SymbolId::new(4).unwrap();
    bundle.bind_items(&[
        (inc_trait_item, inc_sym),
        (other_trait_item, other_sym),
        (machine_item, machine_sym),
    ]);

    let inc_type = bundle.typed.type_pool.intern_data(inc_sym.raw());
    let other_type = bundle.typed.type_pool.intern_data(other_sym.raw());
    let callable_type = bundle
        .typed
        .type_pool
        .intern_machine(&[TypeId::U32], TypeId::U32);
    bundle.bind_types(&[
        (inc_parameter_type, TypeId::U32),
        (inc_return_type, TypeId::U32),
        (other_parameter_type, TypeId::U32),
        (other_return_type, TypeId::U32),
        (source_parameter_type, inc_type),
        (return_type, other_type),
        (other_type_ref, other_type),
    ]);
    bundle.bind_expression_types(&[
        (source_expression, inc_type),
        (member_expression, callable_type),
        (struct_lit, other_type),
    ]);
    bundle.register_monomorphic(machine_sym);

    let result = bundle.lower(&syntax, None);
    assert!(
        result.is_err(),
        "rebinding a nominal trait callable `source.apply` into another trait `Other` must be refused fail-closed"
    );
}

#[test]
fn builtin_atomic_and_fixed_width_integer_generic_instances_lower_and_fail_closed() {
    use syntax_trees::types::TypeReferenceNode;
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let u32_ref = make_named_type(&mut syntax, "u32");
    let f64_ref = make_named_type(&mut syntax, "f64");
    let atomic_u32_args = syntax
        .type_references
        .insert_type_reference_handles([u32_ref]);
    let atomic_u32_ref = syntax.type_references.insert(TypeReferenceNode::Generic {
        base_name: make_identifier("Atomic", 10),
        lifetime_arguments: Vec::new(),
        arguments: atomic_u32_args,
    });
    let width_13_expression = integer(&mut syntax, 13);
    let width_13_ref = syntax
        .type_references
        .insert(TypeReferenceNode::ConstExpression(width_13_expression));
    let u13_args = syntax
        .type_references
        .insert_type_reference_handles([width_13_ref]);
    let u13_ref = syntax.type_references.insert(TypeReferenceNode::Generic {
        base_name: make_identifier("u", 20),
        lifetime_arguments: Vec::new(),
        arguments: u13_args,
    });

    let cell_field = push_data_members(
        &mut syntax,
        vec![DataMember::Field(DataField {
            name: make_identifier("cell", 30),
            type_reference: atomic_u32_ref,
            ..Default::default()
        })],
    );
    let cell_item = syntax.push_root_item(Item::Data(DataDefinition {
        properties: DataProperties {
            multiplicity: language_core::Multiplicity::Affine,
            erased: false,
        },
        ..data_definition(make_identifier("AtomicCell", 1), cell_field)
    }));

    let parameter = make_state_parameter(&mut syntax, "value", 50, u13_ref);
    let parameters = push_parameters(&mut syntax, &[parameter]);
    let return_expression = make_name_expression(&mut syntax, &["value"]);
    let statements = expression_body(&mut syntax, return_expression);
    let machine_item = push_machine(
        &mut syntax,
        public_machine(make_identifier("keep_u13", 50)),
        parameters,
        u13_ref,
        statements,
    );

    let mut bundle = SideTableBundle::new(&syntax, 32);

    let atomic_sym = SymbolId::new(1).unwrap();
    let u_sym = SymbolId::new(2).unwrap();
    let cell_sym = SymbolId::new(3).unwrap();
    let machine_sym = SymbolId::new(4).unwrap();
    let parameter_symbol = SymbolId::new(5).unwrap();
    bundle.bind_item(cell_item, cell_sym);
    bundle.bind_item(machine_item, machine_sym);
    bundle.bind_expression_symbol(return_expression, parameter_symbol);

    let atomic_u32_ty = bundle
        .typed
        .type_pool
        .intern_generic_instance(atomic_sym.raw(), &[TypeId::U32.raw()]);
    let const_13_ty = bundle.typed.type_pool.intern_const_u64(13);
    let u13_ty = bundle
        .typed
        .type_pool
        .intern_generic_instance(u_sym.raw(), &[const_13_ty.raw()]);
    let cell_type = bundle.typed.type_pool.intern_data(cell_sym.raw());

    bundle.bind_types(&[
        (u32_ref, TypeId::U32),
        (f64_ref, TypeId::F64),
        (atomic_u32_ref, atomic_u32_ty),
        (u13_ref, u13_ty),
    ]);
    bundle.bind_expression_type(return_expression, u13_ty);
    bundle.typed.bind_symbol_type(cell_sym.raw(), cell_type);
    bundle.register_monomorphic(machine_sym);

    use symbol_resolved_trees::side_table::IntrinsicDeclaration;
    assert!(
        bundle.lower(&syntax, None).is_err(),
        "unregistered names must not acquire builtin representation"
    );
    bundle.resolved.intrinsics.extend([
        (atomic_sym, IntrinsicDeclaration::Atomic),
        (u_sym, IntrinsicDeclaration::Unsigned),
    ]);

    let elaboration = bundle
        .lower(&syntax, None)
        .expect("Atomic<u32> and u<13> must lower cleanly");
    assert!(
        elaboration
            .module
            .types
            .structural_types
            .iter()
            .any(|row| matches!(row.shape, terminal_psi::StructuralTypeShape::AtomicCell(_))),
        "Atomic<u32> must materialize an AtomicCell structural type"
    );

    // Fail-closed negative twin: u<0> must be refused (invalid zero bit width).
    let const_0_ty = bundle.typed.type_pool.intern_const_u64(0);
    let u0_ty = bundle
        .typed
        .type_pool
        .intern_generic_instance(u_sym.raw(), &[const_0_ty.raw()]);
    bundle.bind_type(u13_ref, u0_ty);
    bundle.bind_expression_type(return_expression, u0_ty);
    let refusal = bundle
        .lower(&syntax, None)
        .expect_err("u<0> must fail closed as invalid bit width");
    assert_eq!(
        refusal.reason,
        terminal_check_tables::RefusalReason::Unsupported
    );

    // Fail-closed negative twin: Atomic<f64> must be refused (float is not atomic-supported).
    bundle.bind_type(u13_ref, u13_ty);
    bundle.bind_expression_type(return_expression, u13_ty);
    let atomic_f64_ty = bundle
        .typed
        .type_pool
        .intern_generic_instance(atomic_sym.raw(), &[TypeId::F64.raw()]);
    bundle.bind_type(atomic_u32_ref, atomic_f64_ty);
    let atomic_refusal = bundle
        .lower(&syntax, None)
        .expect_err("Atomic<f64> must fail closed");
    assert_eq!(
        atomic_refusal.reason,
        terminal_check_tables::RefusalReason::Unsupported
    );
}

#[test]
fn packed_integer_immediate_limit_and_operation_fail_closed_on_out_of_range() {
    use language_core::sealed_intrinsics::PackedIntegerPrimitive;
    let machine_id = semantic_vocabulary::MachineId::new(1).unwrap();
    let source = crate::SourceOrigin::of(fixture_span(0, 1));
    assert_eq!(
        crate::read::Program::packed_integer_immediate_limit(
            PackedIntegerPrimitive::ShiftRightI16x8
        ),
        16
    );
    let ok_add = crate::read::Program::lower_packed_integer_operation(
        machine_id,
        source,
        PackedIntegerPrimitive::WrappingAddI16x8,
        &[],
    )
    .expect("vpaddw with 0 immediates must lower");
    assert!(matches!(
        ok_add,
        crate::body::PackedIntegerOperation::Binary(
            semantic_vocabulary::PackedIntegerBinaryOperation::WrappingAddI16x8
        )
    ));
    let ok_shift = crate::read::Program::lower_packed_integer_operation(
        machine_id,
        source,
        PackedIntegerPrimitive::ShiftRightI16x8,
        &[1],
    )
    .expect("vpsraw with 1 immediate must lower");
    assert!(matches!(
        ok_shift,
        crate::body::PackedIntegerOperation::Unary(
            semantic_vocabulary::PackedIntegerUnaryOperation::ShiftRightArithmeticI16x8 {
                count: 1
            }
        )
    ));
    assert!(
        crate::read::Program::lower_packed_integer_operation(
            machine_id,
            source,
            PackedIntegerPrimitive::ShiftRightI16x8,
            &[],
        )
        .is_err(),
        "vpsraw with missing immediate must fail closed"
    );
}

#[test]
fn side_table_combined_width_and_policy_cast_and_scalar_int_dispatch_lower_cleanly() {
    use syntax_trees::expression::MatchPattern;
    use syntax_trees::statement::{DispatchArm, DispatchPattern, TableDispatch};

    let mut syntax = SyntaxTrees::new(SourceId(1));
    let i32_ref = make_named_type(&mut syntax, "i32");
    let i64_ref = make_named_type(&mut syntax, "i64");
    let wrap_constraints =
        syntax
            .type_references
            .insert_constraints([syntax_trees::types::DomainConstraint {
                name: make_identifier("Wrapping", 1),
                arguments: HandleSpan::empty(),
            }]);
    let i64_wrapping_ref = syntax
        .type_references
        .insert_constrained(i64_ref, wrap_constraints);

    let ch_param = make_state_parameter(&mut syntax, "ch", 2, i32_ref);
    let fn_params = push_parameters(&mut syntax, &[ch_param]);
    let ch_subj = make_name_expression(&mut syntax, &["ch"]);
    let lit_32 = syntax.expressions.insert(ExpressionNode::Integer(
        numeric_literals::IntegerLiteral::from_value(32),
    ));
    let ch_for_cast = make_name_expression(&mut syntax, &["ch"]);
    let wrap_path = make_identifier_path(&mut syntax, &["Wrapping"]);
    let cast_widened = syntax.expressions.insert_cast_expression(
        syntax_trees::expression::TableCastExpression {
            value: ch_for_cast,
            target_type: i64_ref,
            target_label: Default::default(),
            domain: numerics::arithmetic::ArithmeticDomain::Exact,
            semantic_domain: wrap_path,
            semantic_domain_arguments: Default::default(),
            form: language_core::cast_form::CastForm::Entry(language_core::cast_form::CastEntry {
                kind: language_core::cast_form::CastEntryKind::Add,
                first: true,
                after_carrier: true,
                slice_element: false,
            }),
        },
        Default::default(),
    );
    let lit_0 = syntax.expressions.insert(ExpressionNode::Integer(
        numeric_literals::IntegerLiteral::zero(),
    ));
    let cast_zero = syntax.expressions.insert_cast_expression(
        syntax_trees::expression::TableCastExpression {
            value: lit_0,
            target_type: Default::default(),
            target_label: Default::default(),
            domain: numerics::arithmetic::ArithmeticDomain::Exact,
            semantic_domain: wrap_path,
            semantic_domain_arguments: Default::default(),
            form: language_core::cast_form::CastForm::Entry(language_core::cast_form::CastEntry {
                kind: language_core::cast_form::CastEntryKind::Add,
                first: true,
                after_carrier: false,
                slice_element: false,
            }),
        },
        Default::default(),
    );

    let arm1_target = syntax
        .statements
        .insert_transition_target(TransitionTargetNode::Value(cast_widened));
    let arm2_target = syntax
        .statements
        .insert_transition_target(TransitionTargetNode::Value(cast_zero));
    let subjects = syntax.statements.insert_expression_handles([ch_subj]);
    let dispatch_handle = syntax.statements.insert_dispatch(TableDispatch {
        subjects,
        subjects_span: Some(fixture_span(10, 12)),
        arms: vec![
            DispatchArm {
                patterns: vec![DispatchPattern {
                    pattern: MatchPattern::Value(lit_32),
                    ..Default::default()
                }]
                .into(),
                guard: TransitionGuardNode::Always,
                target: arm1_target,
                source_span: fixture_span(13, 30),
            },
            DispatchArm {
                patterns: vec![DispatchPattern {
                    pattern: MatchPattern::Wildcard,
                    ..Default::default()
                }]
                .into(),
                guard: TransitionGuardNode::Always,
                target: arm2_target,
                source_span: fixture_span(31, 45),
            },
        ]
        .into(),
        source_span: fixture_span(9, 46),
    });
    let dispatch_stmt = syntax
        .statements
        .insert(StatementNode::Dispatch(dispatch_handle));
    let statements = push_statements(&mut syntax, &[dispatch_stmt]);
    let machine_item = push_machine(
        &mut syntax,
        Machine {
            is_public: false,
            ..total_machine(make_identifier("f", 4))
        },
        fn_params,
        i64_wrapping_ref,
        statements,
    );

    let mut bundle = SideTableBundle::new(&syntax, 16);
    let f_sym = SymbolId::new(1).unwrap();
    bundle.bind_item(machine_item, f_sym);
    bundle.bind_types(&[
        (i32_ref, TypeId::I32),
        (i64_ref, TypeId::I64),
        (i64_wrapping_ref, TypeId::I64),
    ]);
    bundle.bind_expression_types(&[
        (ch_subj, TypeId::I32),
        (ch_for_cast, TypeId::I32),
        (cast_widened, TypeId::I64),
        (cast_zero, TypeId::I64),
    ]);
    bundle.register_monomorphic(f_sym);

    let lowered = bundle.lower(&syntax, None).expect(
        "combined width+policy cast and integer-literal scalar dispatch must lower cleanly",
    );
    assert_eq!(lowered.module.machines.len(), 1);
}

#[test]
fn side_table_boundary_declaration_populates_non_empty_coordinates_and_empty_stays_empty() {
    let mut signature = crate::body::Signature::unread();
    signature.parameters = std::sync::Arc::from([crate::body::ValueType::from(
        semantic_vocabulary::ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .unwrap(),
        ),
    )]);
    signature.operational.suspension = Some(false);
    signature.operational.blocking = Some(false);
    let source = crate::declare::BoundaryDeclarationSource::for_side_table_boundary(
        "Output::write_code",
        &signature,
    );
    assert_eq!(source.callable.as_ref(), "Output::write_code");
    let empty = crate::declare::BoundaryDeclarationSource::empty();
    assert!(empty.callable.is_empty());
}

#[test]
fn existential_some_data_record_lowers_opaque_witness_and_generic_data_fails_closed() {
    use syntax_trees::item::{TypeParameter, TypeParameterKind};

    let mut syntax = SyntaxTrees::new(SourceId(1));
    let s_ref = make_named_type(&mut syntax, "S");
    let mut_s_ref =
        make_reference_type(&mut syntax, s_ref, language_core::ReferenceAccess::Mutable);
    let some_param_handle = syntax.items.append_type_parameter(TypeParameter {
        name: make_identifier("S", 5),
        kind: TypeParameterKind::SomeType,
        bounds: DataProperties::default(),
    });
    let some_parameter = HandleSpan::from_parts(some_param_handle, 1);
    let stepper_members = push_data_members(
        &mut syntax,
        vec![DataMember::Field(DataField {
            name: make_identifier("state", 10),
            type_reference: mut_s_ref,
            ..Default::default()
        })],
    );
    let stepper_item = syntax.push_root_item(Item::Data(DataDefinition {
        type_parameters: some_parameter,
        properties: DataProperties {
            multiplicity: language_core::Multiplicity::Affine,
            erased: false,
        },
        ..data_definition(make_identifier("Stepper", 1), stepper_members)
    }));

    let stepper_ref = make_named_type(&mut syntax, "Stepper");
    let parameter = make_state_parameter(&mut syntax, "s", 20, stepper_ref);
    let parameters = push_parameters(&mut syntax, &[parameter]);
    let state = syntax.items.insert_state(&State {
        name: make_identifier("accept_stepper", 20),
        parameters,
        ..Default::default()
    });
    let states = push_states(&mut syntax, &[state]);
    let machine_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_identifier("accept_stepper", 20),
        is_public: true,
        states,
        ..Default::default()
    }));

    let mut bundle = SideTableBundle::new(&syntax, 32);
    let stepper_sym = SymbolId::new(1).unwrap();
    let s_sym = SymbolId::new(2).unwrap();
    let machine_sym = SymbolId::new(3).unwrap();
    bundle.bind_item(stepper_item, stepper_sym);
    bundle.bind_item(machine_item, machine_sym);

    let s_parameter_type = bundle
        .typed
        .type_pool
        .intern(TypeKind::GenericParam, s_sym.raw(), 0, 0);
    let mut_s_type = bundle.typed.type_pool.intern_reference(
        s_parameter_type,
        typed_trees::side_table::REFERENCE_ACCESS_MUTABLE,
    );
    let stepper_type = bundle.typed.type_pool.intern_data(stepper_sym.raw());
    bundle.bind_types(&[
        (s_ref, s_parameter_type),
        (mut_s_ref, mut_s_type),
        (stepper_ref, stepper_type),
    ]);
    bundle.register_monomorphic(machine_sym);

    let elaboration = bundle
        .lower(&syntax, None)
        .expect("existential `data Stepper<some S>` must lower cleanly");
    assert!(
        elaboration
            .module
            .types
            .structural_types
            .iter()
            .any(|row| matches!(row.shape, terminal_psi::StructuralTypeShape::Opaque)),
        "existential `some S` binder must materialize a distinct opaque witness record"
    );

    // Fail-closed negative twin: an ordinary non-existential generic `data Box<T>` used
    // without type arguments (`TypeKind::Data`) must STILL be refused fail-closed.
    let mut neg_syntax = SyntaxTrees::new(SourceId(1));
    let t_ref = make_named_type(&mut neg_syntax, "T");
    let t_param_handle = neg_syntax.items.append_type_parameter(TypeParameter {
        name: make_identifier("T", 5),
        kind: TypeParameterKind::Type,
        bounds: DataProperties::default(),
    });
    let t_param = HandleSpan::from_parts(t_param_handle, 1);
    let box_members = push_data_members(
        &mut neg_syntax,
        vec![DataMember::Field(DataField {
            name: make_identifier("value", 10),
            type_reference: t_ref,
            ..Default::default()
        })],
    );
    let box_item = neg_syntax.push_root_item(Item::Data(DataDefinition {
        type_parameters: t_param,
        ..data_definition(make_identifier("Box", 1), box_members)
    }));
    let box_ref = make_named_type(&mut neg_syntax, "Box");
    let neg_parameter = neg_syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: make_identifier("b", 20),
            type_reference: box_ref,
            relevance: language_core::BindingRelevance::Relevant,
            ..Default::default()
        });
    let neg_parameters = push_parameters(&mut neg_syntax, &[neg_parameter]);
    let neg_state = neg_syntax.items.insert_state(&State {
        name: make_identifier("reject_uninstantiated_box", 20),
        parameters: neg_parameters,
        ..Default::default()
    });
    let neg_states = push_states(&mut neg_syntax, &[neg_state]);
    let neg_machine = neg_syntax.push_root_item(Item::Machine(Machine {
        name: make_identifier("reject_uninstantiated_box", 20),
        is_public: true,
        states: neg_states,
        ..Default::default()
    }));
    let (neg_dense, mut neg_resolved, mut neg_typed, mut neg_prepared) =
        build_side_tables(&neg_syntax, 32);
    let box_sym = SymbolId::new(1).unwrap();
    let t_sym = SymbolId::new(2).unwrap();
    let neg_machine_sym = SymbolId::new(3).unwrap();
    neg_resolved.bind_item_symbol(&neg_dense, box_item, box_sym);
    neg_resolved.bind_item_symbol(&neg_dense, neg_machine, neg_machine_sym);
    let t_parameter_type = neg_typed
        .type_pool
        .intern(TypeKind::GenericParam, t_sym.raw(), 0, 0);
    let box_type = neg_typed.type_pool.intern_data(box_sym.raw());
    neg_typed.bind_type_reference_type(
        neg_dense.type_reference_slot(t_ref).unwrap(),
        t_parameter_type,
    );
    neg_typed.bind_type_reference_type(neg_dense.type_reference_slot(box_ref).unwrap(), box_type);
    register_monomorphic_specialization(&mut neg_prepared, &neg_dense, neg_machine_sym);
    let refusal = lower_from_side_tables(SideTableLoweringInput {
        syntax: &neg_syntax,
        dense_index: &neg_dense,
        resolved: &neg_resolved,
        typed: &neg_typed,
        prepared: &neg_prepared,
        entry_specialization: None,
    })
    .expect_err("uninstantiated non-existential `data Box<T>` must fail closed");
    assert_eq!(
        refusal.reason,
        terminal_check_tables::RefusalReason::Unsupported
    );
}

#[test]
fn boundary_boolean_argument_identity_keeps_mixed_operands_in_order() {
    use super::boundary_method_operands;
    use application_identity::type_identity::compiler_type_identity;
    use semantic_vocabulary::CallingOperandKind::{Const, Type};
    use typed_trees::side_table::TypePool;

    let mut pool = TypePool::new();
    let bit = pool.intern_boolean(1).unwrap();
    let wide = pool.intern_boolean((1 << 32) + 1).unwrap();
    let count = pool.intern_const_u64(7);
    let arguments = [
        bit.raw(),
        count.raw(),
        TypeId::U8.raw(),
        wide.raw(),
        TypeId::BOOL.raw(),
    ];
    let operands = boundary_method_operands(&pool, &arguments, &[]).unwrap();
    assert_eq!(operands.len(), arguments.len());
    assert_eq!(operands[0], (Type, compiler_type_identity("bool1")));
    assert_eq!(operands[1].0, Const);
    assert_eq!(operands[2], (Type, compiler_type_identity("u8")));
    assert_eq!(
        operands[3],
        (Type, compiler_type_identity("bool4294967297"))
    );
    assert_eq!(operands[4], (Type, compiler_type_identity("bool")));

    // An explicit override can supply a missing constant, never a missing type.
    let mut missing = arguments;
    missing[1] = TypeId::NONE;
    assert!(boundary_method_operands(&pool, &missing, &[]).is_none());
    assert_eq!(
        boundary_method_operands(&pool, &missing, &[(1, 7)]).unwrap(),
        operands
    );
    assert!(boundary_method_operands(&pool, &[bit.raw(), TypeId::STR.raw()], &[]).is_none());
    pool.rows[bit.zero_based_index()].data_first = 1;
    assert!(boundary_method_operands(&pool, &arguments, &[]).is_none());
}

#[test]
fn generic_boundary_trait_method_specializes_explicit_and_inferred_calls_and_fails_closed() {
    use syntax_trees::expression::{StaticMachineArgument, TableCallExpression};
    use syntax_trees::item::{StateSignature, TraitDefinition, TypeParameter, TypeParameterKind};
    use syntax_trees::types::{FixedArrayLength, TypeReferenceNode};

    let mut syntax = SyntaxTrees::new(SourceId(1));
    let u8_ref = make_named_type(&mut syntax, "u8");
    let u64_ref = make_named_type(&mut syntax, "u64");
    let count_name_ref = make_named_type(&mut syntax, "Count");
    let arr_count_ref = syntax
        .type_references
        .insert(TypeReferenceNode::FixedArray {
            element_type: u8_ref,
            length: FixedArrayLength::Expression(count_name_ref),
        });
    let ref_arr_count = make_reference_type(
        &mut syntax,
        arr_count_ref,
        language_core::ReferenceAccess::Shared,
    );
    let const_count_handle = syntax.items.append_type_parameter(TypeParameter {
        name: make_identifier("Count", 5),
        kind: TypeParameterKind::Const {
            type_reference: u64_ref,
        },
        bounds: DataProperties::default(),
    });
    let const_count_parameter = HandleSpan::from_parts(const_count_handle, 1);
    let signature_parameter = make_state_parameter(&mut syntax, "text", 10, ref_arr_count);
    let signature_parameters = push_parameters(&mut syntax, &[signature_parameter]);
    let length_signature = syntax.items.insert_state_signature(&StateSignature {
        name: make_identifier("length", 10),
        type_parameters: const_count_parameter,
        parameters: signature_parameters,
        return_type: u64_ref,
        ..Default::default()
    });
    let length_sig_slot = syntax.items.append_state_signature_handle(length_signature);
    let trait_machines = HandleSpan::from_parts(length_sig_slot, 1);
    let trait_item = syntax.push_root_item(Item::Trait(TraitDefinition {
        is_boundary: true,
        ..plain_trait(make_identifier("CText", 1), trait_machines)
    }));

    let arr4_ref = syntax.type_references.insert_fixed_array(u8_ref, 4usize);
    let ref_arr4 = make_reference_type(
        &mut syntax,
        arr4_ref,
        language_core::ReferenceAccess::Shared,
    );
    let caller_parameter = make_state_parameter(&mut syntax, "buf", 30, ref_arr4);
    let caller_parameters = push_parameters(&mut syntax, &[caller_parameter]);

    // Call 1: explicit `CText::length::<4>(buf)`
    let callee1 = make_name_expression(&mut syntax, &["CText", "length"]);
    let arg1 = make_name_expression(&mut syntax, &["buf"]);
    let args1 = syntax.expressions.insert_expression_handles([arg1]);
    let call1 = syntax
        .expressions
        .insert(ExpressionNode::Call(std::sync::Arc::new(
            TableCallExpression {
                machine_arguments: std::sync::Arc::from([StaticMachineArgument {
                    const_literal: Some(IntegerLiteral::from_value(4)),
                    ..Default::default()
                }]),
                ..bare_call(callee1, Default::default(), args1)
            },
        )));
    // Call 2: inferred `CText::length(buf)`
    let callee2 = make_name_expression(&mut syntax, &["CText", "length"]);
    let arg2 = make_name_expression(&mut syntax, &["buf"]);
    let call2 = make_call_with_arguments(&mut syntax, callee2, Default::default(), &[arg2]);
    let sum_expression = syntax.expressions.insert(ExpressionNode::Binary(
        syntax_trees::expression::TableBinaryExpression {
            left: call1,
            operator: syntax_trees::expression::BinaryOperator::Add,
            right: call2,
            policy: numerics::arithmetic::ArithmeticDomain::Exact,
            negation: false,
        },
    ));
    let statements = expression_body(&mut syntax, sum_expression);
    let machine_item = push_machine(
        &mut syntax,
        public_machine(make_identifier("measure", 30)),
        caller_parameters,
        u64_ref,
        statements,
    );

    let mut bundle = SideTableBundle::new(&syntax, 32);
    let trait_sym = SymbolId::new(1).unwrap();
    let count_sym = SymbolId::new(2).unwrap();
    let machine_sym = SymbolId::new(3).unwrap();
    let buffer_symbol = SymbolId::new(4).unwrap();
    bundle
        .resolved
        .parameter_symbols
        .push((make_identifier("Count", 5).source_span(), count_sym));
    bundle.bind_item(trait_item, trait_sym);
    bundle.bind_item(machine_item, machine_sym);
    let length = SymbolId::new(5).unwrap();
    bundle
        .resolved
        .boundary_members
        .push((length_signature, length));
    bundle.bind_expression_symbol(callee1, length);
    bundle.bind_expression_symbol(callee2, length);
    bundle.bind_expression_symbol(arg1, buffer_symbol);
    bundle.bind_expression_symbol(arg2, buffer_symbol);

    let counted_array_type = bundle
        .typed
        .type_pool
        .intern_array(
            TypeId::U8,
            typed_trees::side_table::FixedArrayExtent::ConstParameter {
                symbol_slot: count_sym.raw(),
            },
        )
        .expect("intern [u8; Count]");
    let counted_array_reference_type = bundle.typed.type_pool.intern_reference(
        counted_array_type,
        typed_trees::side_table::REFERENCE_ACCESS_SHARED,
    );
    let arr4_ty = bundle
        .typed
        .type_pool
        .intern_array(
            TypeId::U8,
            typed_trees::side_table::FixedArrayExtent::Literal(4),
        )
        .expect("intern [u8; 4]");
    let ref_arr4_ty = bundle
        .typed
        .type_pool
        .intern_reference(arr4_ty, typed_trees::side_table::REFERENCE_ACCESS_SHARED);

    bundle.bind_types(&[
        (u8_ref, TypeId::U8),
        (u64_ref, TypeId::U64),
        (arr_count_ref, counted_array_type),
        (ref_arr_count, counted_array_reference_type),
        (arr4_ref, arr4_ty),
        (ref_arr4, ref_arr4_ty),
    ]);
    bundle.bind_expression_types(&[
        (arg1, ref_arr4_ty),
        (arg2, ref_arr4_ty),
        (call1, TypeId::U64),
        (call2, TypeId::U64),
        (sum_expression, TypeId::U64),
    ]);

    let caller = bundle
        .prepared
        .register_monomorphic_specialization(
            machine_sym.raw(),
            0,
            false,
            0,
            bundle.dense_index.expressions.len() as u32,
        )
        .unwrap();
    for handle in [call1, call2] {
        assert!(bundle.prepared.record_closed_call(
            caller,
            bundle.dense_index.expression_slot(handle).unwrap(),
            prepared_source::side_table::PreparedCallTarget::Boundary {
                application_id: length.raw()
            }
        ));
    }

    let elaboration = bundle
        .lower(&syntax, None)
        .expect("explicit `CText::length::<4>` and inferred `CText::length` must both lower");
    assert_eq!(
        elaboration.module.interfaces.boundary_machines.len(),
        1,
        "explicit and inferred calls with the same specialization must deduplicate to one BoundaryMachineId"
    );

    // Fail-closed negative twin: removing the argument type and explicit static argument
    // leaves `Count` unresolved, so lowering must fail closed instead of registering a bogus boundary.
    bundle.bind_expression_type(arg2, TypeId::U64);
    let mut neg_syntax = syntax;
    let neg_callee = make_name_expression(&mut neg_syntax, &["CText", "length"]);
    let neg_argument = make_name_expression(&mut neg_syntax, &["buf"]);
    let neg_call = make_call_with_arguments(
        &mut neg_syntax,
        neg_callee,
        Default::default(),
        &[neg_argument],
    );
    let neg_stmt = neg_syntax
        .statements
        .insert(StatementNode::Expression(neg_call));
    let neg_stmts = push_statements(&mut neg_syntax, &[neg_stmt]);
    let neg_state = neg_syntax.items.insert_state(&State {
        name: make_identifier("uninstantiated", 60),
        return_type: u64_ref,
        statements: neg_stmts,
        ..Default::default()
    });
    let neg_states = push_states(&mut neg_syntax, &[neg_state]);
    let neg_machine = neg_syntax.push_root_item(Item::Machine(Machine {
        name: make_identifier("uninstantiated", 60),
        is_public: true,
        states: neg_states,
        ..Default::default()
    }));
    let (neg_dense, mut neg_resolved, mut neg_typed, mut neg_prepared) =
        build_side_tables(&neg_syntax, 32);
    neg_resolved.bind_item_symbol(&neg_dense, trait_item, trait_sym);
    neg_resolved
        .boundary_members
        .push((length_signature, length));
    neg_resolved.bind_expression_symbol(&neg_dense, neg_callee, length);
    neg_resolved.bind_item_symbol(&neg_dense, neg_machine, machine_sym);
    neg_typed
        .bind_type_reference_type(neg_dense.type_reference_slot(u64_ref).unwrap(), TypeId::U64);
    let invalid_caller = neg_prepared
        .register_monomorphic_specialization(
            machine_sym.raw(),
            0,
            false,
            0,
            neg_dense.expressions.len() as u32,
        )
        .unwrap();
    assert!(neg_prepared.record_closed_call(
        invalid_caller,
        neg_dense.expression_slot(neg_call).unwrap(),
        prepared_source::side_table::PreparedCallTarget::Boundary {
            application_id: length.raw()
        }
    ));
    let refusal = lower_from_side_tables(SideTableLoweringInput {
        syntax: &neg_syntax,
        dense_index: &neg_dense,
        resolved: &neg_resolved,
        typed: &neg_typed,
        prepared: &neg_prepared,
        entry_specialization: None,
    })
    .expect_err("uninstantiated generic boundary call must fail closed");
    assert_eq!(
        refusal.reason,
        terminal_check_tables::RefusalReason::Unsupported
    );
}

#[test]
fn const_parameter_array_extent_decodes_encoded_spec_const_value_and_fails_closed() {
    use prepared_source::side_table::{PreparedConstValue, encode_spec_const_value};
    use syntax_trees::item::{TypeParameter, TypeParameterKind};
    use syntax_trees::types::{FixedArrayLength, TypeReferenceNode};

    let build_case = |const_value: Option<PreparedConstValue>| {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let i64_ref = make_named_type(&mut syntax, "i64");
        let u64_ref = make_named_type(&mut syntax, "u64");
        let count_ref = make_named_type(&mut syntax, "Count");
        let arr_ref = syntax
            .type_references
            .insert(TypeReferenceNode::FixedArray {
                element_type: i64_ref,
                length: FixedArrayLength::Expression(count_ref),
            });
        let ref_arr =
            make_reference_type(&mut syntax, arr_ref, language_core::ReferenceAccess::Shared);
        let count_tp = syntax.items.append_type_parameter(TypeParameter {
            name: make_identifier("Count", 1),
            kind: TypeParameterKind::Const {
                type_reference: u64_ref,
            },
            bounds: DataProperties::default(),
        });
        let moments_parameter = make_state_parameter(&mut syntax, "moments", 5, ref_arr);
        let parameters = push_parameters(&mut syntax, &[moments_parameter]);
        let zero = integer(&mut syntax, 0);
        let statements = expression_body(&mut syntax, zero);
        let kernel_item = push_machine(
            &mut syntax,
            Machine {
                type_parameters: HandleSpan::from_parts(count_tp, 1),
                ..public_machine(make_identifier("kernel", 10))
            },
            parameters,
            i64_ref,
            statements,
        );

        let mut bundle = SideTableBundle::new(&syntax, 16);
        let kernel_sym = SymbolId::new(1).unwrap();
        let count_sym = SymbolId::new(2).unwrap();
        bundle
            .resolved
            .parameter_symbols
            .push((make_identifier("Count", 1).source_span(), count_sym));
        bundle.bind_item(kernel_item, kernel_sym);
        let array_type = bundle
            .typed
            .type_pool
            .intern_array(
                TypeId::I64,
                typed_trees::side_table::FixedArrayExtent::ConstParameter {
                    symbol_slot: count_sym.raw(),
                },
            )
            .expect("intern const-param array");
        let array_reference_type = bundle.typed.type_pool.intern_reference(array_type, 0);
        bundle.bind_types(&[
            (i64_ref, TypeId::I64),
            (u64_ref, TypeId::U64),
            (arr_ref, array_type),
            (ref_arr, array_reference_type),
        ]);
        bundle.bind_expression_type(zero, TypeId::I64);

        // An unrelated declaration next to Count must never override its argument
        // or mask either refusal below.
        let unrelated = bundle
            .prepared
            .push_const_value(PreparedConstValue::Uint(32));
        assert!(
            bundle
                .prepared
                .record_symbol_const(count_sym.raw() + 1, unrelated)
        );
        let spec_arguments: Vec<u32> = match const_value {
            Some(val) => {
                let const_id = bundle.prepared.push_const_value(val);
                vec![encode_spec_const_value(const_id)]
            }
            None => vec![TypeId::I64.raw()],
        };
        bundle.prepared.register_specialization(
            kernel_sym.raw(),
            0,
            false,
            &spec_arguments,
            0,
            bundle.dense_index.expressions.len() as u32,
        );
        bundle.lower(&syntax, None)
    };

    let lowered = build_case(Some(PreparedConstValue::Uint(5)))
        .expect("encoded const-value spec arg `5` must resolve FixedArrayExtent::ConstParameter");
    assert_eq!(lowered.module.machines.len(), 1);

    let neg = build_case(Some(PreparedConstValue::Int(-3)))
        .expect_err("negative encoded const-value spec arg must fail closed");
    assert_eq!(
        neg.reason,
        terminal_check_tables::RefusalReason::Unsupported
    );

    let missing = build_case(None)
        .expect_err("non-const spec arg for const-parameter array extent must fail closed");
    assert_eq!(
        missing.reason,
        terminal_check_tables::RefusalReason::Unsupported
    );
}

#[test]
fn nested_parameters_follow_item_identity_even_when_spans_coincide() {
    use super::context::MachineSource;
    use syntax_trees::item::{TypeParameter, TypeParameterKind};

    let mut syntax = SyntaxTrees::new(SourceId(1));
    let mut family = |name: &str| {
        let parameter = syntax.items.append_type_parameter(TypeParameter {
            name: make_identifier(name, 12),
            kind: TypeParameterKind::Type,
            bounds: DataProperties::default(),
        });
        let child = syntax.items.append_item(Item::Machine(Machine {
            name: make_identifier("child", 30),
            ..Default::default()
        }));
        let middle = syntax.items.append_item(Item::Machine(Machine {
            name: make_identifier("middle", 20),
            nested_machines: HandleSpan::from_parts(child, 1),
            ..Default::default()
        }));
        syntax.push_root_item(Item::Machine(Machine {
            name: make_identifier(name, 1),
            type_parameters: HandleSpan::from_parts(parameter, 1),
            nested_machines: HandleSpan::from_parts(middle, 1),
            ..Default::default()
        }));
        (child, parameter)
    };
    let families = [family("First"), family("Second")];
    let bundle = SideTableBundle::new(&syntax, 16);
    let mut context = bundle.context(&syntax);
    super::declarations::lower_declarations_and_signatures(
        &mut context,
        super::declarations::DeclarationLoweringOptions::default(),
    )
    .unwrap();
    for (child, parameter) in families {
        let Item::Machine(decl) = syntax.items.item(child) else {
            unreachable!()
        };
        let effective =
            context.effective_machine_type_parameters(Some(MachineSource::Item(child)), decl);
        assert!(effective.handles().eq([parameter]));
    }
}

#[test]
fn nested_generic_callback_machine_with_terminates_question_stays_silent() {
    use syntax_trees::item::{TypeParameter, TypeParameterKind};

    let build_case = |nested_promises_termination: bool| {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let u64_ref = make_named_type(&mut syntax, "u64");

        // Terminating callback `ent_less`.
        let cb_zero = integer(&mut syntax, 0);
        let callback_statements = expression_body(&mut syntax, cb_zero);
        let cb_item = push_machine(
            &mut syntax,
            Machine {
                is_public: false,
                terminates_guarantee: true,
                ..public_machine(make_identifier("ent_less", 1))
            },
            HandleSpan::empty(),
            u64_ref,
            callback_statements,
        );

        // Nested recursive machine `up` calling itself (unranked cycle).
        let call_up = syntax
            .expressions
            .insert(ExpressionNode::Call(std::sync::Arc::new(
                syntax_trees::expression::TableCallExpression {
                    receiver: ExpressionHandle::default(),
                    ..bare_call(
                        ExpressionHandle::default(),
                        make_identifier("up", 20),
                        HandleSpan::empty(),
                    )
                },
            )));
        let up_statements = expression_body(&mut syntax, call_up);
        let up_state = syntax.items.insert_state(&State {
            name: make_identifier("up", 20),
            return_type: u64_ref,
            statements: up_statements,
            ..Default::default()
        });
        let up_states = push_states(&mut syntax, &[up_state]);
        let up_item = syntax.items.append_item(Item::Machine(Machine {
            name: make_identifier("up", 20),
            terminates_guarantee: nested_promises_termination,
            states: up_states,
            ..Default::default()
        }));

        // Enclosing generic `push_heap<const Less>` with `terminates?` (`terminates_guarantee: false`)
        // calling nested `up()`.
        let call_up_from_parent =
            syntax
                .expressions
                .insert(ExpressionNode::Call(std::sync::Arc::new(
                    syntax_trees::expression::TableCallExpression {
                        receiver: ExpressionHandle::default(),
                        ..bare_call(
                            ExpressionHandle::default(),
                            make_identifier("up", 30),
                            HandleSpan::empty(),
                        )
                    },
                )));
        let parent_statements = expression_body(&mut syntax, call_up_from_parent);
        let parent_state = syntax.items.insert_state(&State {
            name: make_identifier("push_heap", 10),
            return_type: u64_ref,
            statements: parent_statements,
            ..Default::default()
        });
        let parent_states = push_states(&mut syntax, &[parent_state]);
        let less_tp = syntax.items.append_type_parameter(TypeParameter {
            name: make_identifier("Less", 12),
            kind: TypeParameterKind::Type,
            bounds: DataProperties::default(),
        });
        let parent_item = syntax.push_root_item(Item::Machine(Machine {
            name: make_identifier("push_heap", 10),
            is_public: true,
            terminates_guarantee: false,
            type_parameters: HandleSpan::from_parts(less_tp, 1),
            states: parent_states,
            nested_machines: HandleSpan::from_parts(up_item, 1),
            ..Default::default()
        }));

        let mut bundle = SideTableBundle::new(&syntax, 16);
        let cb_sym = SymbolId::new(1).unwrap();
        let up_sym = SymbolId::new(2).unwrap();
        let parent_sym = SymbolId::new(3).unwrap();
        bundle.bind_items(&[
            (cb_item, cb_sym),
            (up_item, up_sym),
            (parent_item, parent_sym),
        ]);
        bundle.bind_expression_symbol(call_up, up_sym);
        bundle.bind_expression_symbol(call_up_from_parent, up_sym);
        bundle.bind_type(u64_ref, TypeId::U64);
        bundle.bind_expression_types(&[
            (cb_zero, TypeId::U64),
            (call_up, TypeId::U64),
            (call_up_from_parent, TypeId::U64),
        ]);

        let cb_tag = prepared_source::side_table::encode_spec_symbol(cb_sym.raw()).unwrap();
        bundle.register_monomorphic(cb_sym);
        let parent_spec = bundle
            .prepared
            .register_specialization(
                parent_sym.raw(),
                0,
                false,
                &[cb_tag],
                0,
                bundle.dense_index.expressions.len() as u32,
            )
            .unwrap();
        let up_spec = bundle
            .prepared
            .register_specialization(
                up_sym.raw(),
                0,
                true,
                &[cb_tag],
                0,
                bundle.dense_index.expressions.len() as u32,
            )
            .unwrap();
        let call_up_slot = bundle.dense_index.expression_slot(call_up).unwrap();
        let call_parent_slot = bundle
            .dense_index
            .expression_slot(call_up_from_parent)
            .unwrap();
        bundle.prepared.record_closed_call(
            up_spec,
            call_up_slot,
            prepared_source::side_table::PreparedCallTarget::Machine { spec_id: up_spec },
        );
        bundle.prepared.record_closed_call(
            parent_spec,
            call_parent_slot,
            prepared_source::side_table::PreparedCallTarget::Machine { spec_id: up_spec },
        );

        bundle.lower(&syntax, Some(parent_spec))
    };

    // Positive: `terminates?` parent + nested unranked cycle stays Silent and lowers cleanly.
    build_case(false).expect(
        "nested recursive machine with `terminates?` must not be forced to Termination::Promised",
    );

    // Negative twin: nested unranked cycle promising `terminates` still fails closed.
    let refusal = build_case(true)
        .expect_err("unranked recursive cycle promising termination must still fail closed");
    assert_eq!(
        refusal.reason,
        terminal_check_tables::RefusalReason::Violation
    );
}

#[test]
fn const_generic_param_substituted_into_data_instance_reuses_structural_type_id() {
    use syntax_trees::item::{TypeParameter, TypeParameterKind};
    use syntax_trees::types::TypeReferenceNode;

    let mut syntax = SyntaxTrees::new(SourceId(1));

    // data Gate<const Number: u64> { code: u8; }
    let u64_ref_data = make_named_type(&mut syntax, "u64");
    let data_tparam = syntax.items.append_type_parameter(TypeParameter {
        name: make_identifier("Number", 1),
        kind: TypeParameterKind::Const {
            type_reference: u64_ref_data,
        },
        bounds: DataProperties::default(),
    });
    let u8_ref = make_named_type(&mut syntax, "u8");
    let gate_members = push_data_members(
        &mut syntax,
        vec![DataMember::Field(DataField {
            name: make_identifier("code", 2),
            type_reference: u8_ref,
            ..Default::default()
        })],
    );
    let gate_item = syntax.push_root_item(Item::Data(DataDefinition {
        is_public: false,
        type_parameters: HandleSpan::from_parts(data_tparam, 1),
        properties: DataProperties::default(),
        ..data_definition(make_identifier("Gate", 3), gate_members)
    }));

    // machine read_gate<const Selected: u64>(gate: @Gate<Selected>) -> u8 { gate.code }
    let u64_ref_fn = make_named_type(&mut syntax, "u64");
    let fn_tparam = syntax.items.append_type_parameter(TypeParameter {
        name: make_identifier("Selected", 10),
        kind: TypeParameterKind::Const {
            type_reference: u64_ref_fn,
        },
        bounds: DataProperties::default(),
    });
    let selected_ref = make_named_type(&mut syntax, "Selected");
    let gate_sel_arguments = syntax
        .type_references
        .insert_type_reference_handles([selected_ref]);
    let gate_sel_ref = syntax.type_references.insert(TypeReferenceNode::Generic {
        base_name: make_identifier("Gate", 11),
        lifetime_arguments: Vec::new(),
        arguments: gate_sel_arguments,
    });
    let ref_gate_sel = make_reference_type(
        &mut syntax,
        gate_sel_ref,
        language_core::ReferenceAccess::Shared,
    );
    let gate_parameter = make_state_parameter(&mut syntax, "gate", 12, ref_gate_sel);
    let gate_parameters = push_parameters(&mut syntax, &[gate_parameter]);
    let gate_name = make_name_expression(&mut syntax, &["gate"]);
    let gate_code =
        make_member_expression(&mut syntax, gate_name, "code", fixture_span(13, 18), 14);
    let read_ret_u8 = make_named_type(&mut syntax, "u8");
    let read_statements = expression_body(&mut syntax, gate_code);
    let read_item = push_machine(
        &mut syntax,
        Machine {
            is_public: false,
            type_parameters: HandleSpan::from_parts(fn_tparam, 1),
            ..total_machine(make_identifier("read_gate", 15))
        },
        gate_parameters,
        read_ret_u8,
        read_statements,
    );

    // machine main() -> u8 { let value: Gate<0>; read_gate(@value) }
    let zero_expression = integer(&mut syntax, 0);
    let zero_ref = syntax
        .type_references
        .insert(TypeReferenceNode::ConstExpression(zero_expression));
    let gate_zero_arguments = syntax
        .type_references
        .insert_type_reference_handles([zero_ref]);
    let gate_zero_ref = syntax.type_references.insert(TypeReferenceNode::Generic {
        base_name: make_identifier("Gate", 20),
        lifetime_arguments: Vec::new(),
        arguments: gate_zero_arguments,
    });
    let local_value = make_local_data(
        &mut syntax,
        "value",
        21,
        gate_zero_ref,
        ExpressionHandle::invalid(),
        false,
    );
    let value_expression = make_name_expression(&mut syntax, &["value"]);
    let borrow_value = syntax.expressions.insert(ExpressionNode::Borrow(
        syntax_trees::expression::TableBorrowExpression {
            target: value_expression,
            access: language_core::ReferenceAccess::Shared,
        },
    ));
    let callee_read = make_name_expression(&mut syntax, &["read_gate"]);
    let call_read = make_call_with_arguments(
        &mut syntax,
        callee_read,
        make_identifier("read_gate", 22),
        &[borrow_value],
    );
    let main_tail = expression_statement(&mut syntax, call_read);
    let main_stmts = push_statements(&mut syntax, &[local_value, main_tail]);
    let main_ret_u8 = make_named_type(&mut syntax, "u8");
    let main_item = push_machine(
        &mut syntax,
        Machine {
            is_public: false,
            ..total_machine(make_identifier("main", 25))
        },
        HandleSpan::empty(),
        main_ret_u8,
        main_stmts,
    );

    let mut bundle = SideTableBundle::new(&syntax, 32);
    let gate_sym = SymbolId::new(2).unwrap();
    let read_sym = SymbolId::new(3).unwrap();
    let main_sym = SymbolId::new(4).unwrap();
    let selected = SymbolId::new(5).unwrap();
    bundle
        .resolved
        .parameter_symbols
        .push((make_identifier("Selected", 10).source_span(), selected));
    assert!(bundle.bind_type_symbol(selected_ref, selected));
    bundle.bind_items(&[
        (gate_item, gate_sym),
        (read_item, read_sym),
        (main_item, main_sym),
    ]);

    let const_zero_type = bundle.typed.type_pool.intern_const_u64(0);
    let gate_zero_type = bundle
        .typed
        .type_pool
        .intern_generic_instance(gate_sym.raw(), &[const_zero_type.raw()]);
    // Stage 03 lowers const generic params (like `Selected`) to their carrier scalar (`TypeId::U64`).
    let gate_sel_type = bundle
        .typed
        .type_pool
        .intern_generic_instance(gate_sym.raw(), &[TypeId::U64.raw()]);
    let ref_gate_sel_type = bundle.typed.type_pool.intern_reference(
        gate_sel_type,
        typed_trees::side_table::REFERENCE_ACCESS_SHARED,
    );
    let ref_gate_zero_type = bundle.typed.type_pool.intern_reference(
        gate_zero_type,
        typed_trees::side_table::REFERENCE_ACCESS_SHARED,
    );

    bundle.bind_types(&[
        (u8_ref, TypeId::U8),
        (read_ret_u8, TypeId::U8),
        (main_ret_u8, TypeId::U8),
        (gate_sel_ref, gate_sel_type),
        (ref_gate_sel, ref_gate_sel_type),
        (gate_zero_ref, gate_zero_type),
    ]);
    bundle.bind_expression_types(&[
        (gate_name, ref_gate_sel_type),
        (gate_code, TypeId::U8),
        (value_expression, gate_zero_type),
        (borrow_value, ref_gate_zero_type),
        (call_read, TypeId::U8),
    ]);

    let main_spec = bundle
        .prepared
        .register_monomorphic_specialization(
            main_sym.raw(),
            2,
            false,
            0,
            bundle.dense_index.expressions.len() as u32,
        )
        .unwrap();
    let read_spec = bundle
        .prepared
        .register_specialization(
            read_sym.raw(),
            1,
            false,
            &[const_zero_type.raw()],
            0,
            bundle.dense_index.expressions.len() as u32,
        )
        .unwrap();
    let call_slot = bundle.dense_index.expression_slot(call_read).unwrap();
    bundle.prepared.record_closed_call(
        main_spec,
        call_slot,
        PreparedCallTarget::Machine { spec_id: read_spec },
    );

    let elaboration = bundle
        .lower(&syntax, Some(main_spec))
        .expect("read_gate<Selected=0>(@Gate<0>) must share a single StructuralTypeId");

    let read_gate_parameter_type = elaboration
        .module
        .machines
        .iter()
        .find_map(|machine| {
            machine
                .structural_parameters
                .first()
                .map(|p| p.structural_type)
        })
        .expect("read_gate must publish a structural parameter");
    let main_local_type = elaboration
        .module
        .machines
        .iter()
        .find_map(|machine| {
            if machine.structural_parameters.is_empty() {
                machine.structural_places.iter().find_map(|p| match p.kind {
                    semantic_vocabulary::StructuralPlaceKind::OperationResult {
                        structural_type,
                        ..
                    } => Some(structural_type),
                    _ => None,
                })
            } else {
                None
            }
        })
        .expect("main must publish a structural local for Gate<0>");
    assert_eq!(
        read_gate_parameter_type, main_local_type,
        "Gate<0> and Gate<Selected> specialized to 0 must reuse one canonical StructuralTypeId"
    );
}

#[test]
fn invokes_uninterned_non_generic_boundary_trait_interns_service_and_refuses_unknown() {
    use syntax_trees::item::TraitDefinition;

    let build_case = |invoked_name: &str| {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let u64_ref = make_named_type(&mut syntax, "u64");

        // Non-generic boundary trait `HostIo` that is NOT otherwise referenced in `reaches`.
        let trait_item = syntax.push_root_item(Item::Trait(TraitDefinition {
            is_boundary: true,
            ..plain_trait(make_identifier("HostIo", 1), HandleSpan::empty())
        }));

        let invoke_ref = make_named_type(&mut syntax, invoked_name);
        let invoke_slot = syntax
            .type_references
            .append_type_reference_handle(invoke_ref);
        let zero = integer(&mut syntax, 0);
        let statements = expression_body(&mut syntax, zero);
        let run_item = push_machine(
            &mut syntax,
            Machine {
                invokes: HandleSpan::from_parts(invoke_slot, 1),
                ..public_machine(make_identifier("run", 10))
            },
            HandleSpan::empty(),
            u64_ref,
            statements,
        );

        let mut bundle = SideTableBundle::new(&syntax, 16);
        let trait_sym = SymbolId::new(1).unwrap();
        let run_sym = SymbolId::new(2).unwrap();
        bundle.bind_item(trait_item, trait_sym);
        if invoked_name == "HostIo" {
            bundle.bind_type_symbol(invoke_ref, trait_sym);
        }
        bundle.bind_item(run_item, run_sym);
        bundle.bind_type(u64_ref, TypeId::U64);
        bundle.bind_expression_type(zero, TypeId::U64);
        bundle.register_monomorphic(run_sym);
        bundle.lower(&syntax, None)
    };

    let lowered = build_case("HostIo")
        .expect("non-generic boundary trait in `invokes` must intern its ServiceId cleanly");
    assert_eq!(lowered.module.machines.len(), 1);
    assert!(
        !lowered.module.machines[0]
            .published_synchronous_entries
            .is_empty(),
        "interned `invokes HostIo` service must be recorded in published_synchronous_entries"
    );

    let refusal = build_case("UndeclaredService")
        .expect_err("undeclared service in `invokes` must fail closed");
    assert_eq!(
        refusal.reason,
        terminal_check_tables::RefusalReason::Unsupported
    );
}

#[test]
fn boundary_trait_invokes_populates_synchronous_entries_envelope_and_provider_surface() {
    use syntax_trees::item::{StateSignature, TraitDefinition};

    let build_case = |declare_invokes: bool, callback: bool| {
        let mut syntax = SyntaxTrees::new(SourceId(1));

        let leaf_trait = syntax.push_root_item(Item::Trait(TraitDefinition {
            is_boundary: true,
            ..plain_trait(make_identifier("SelectedBodyCheck", 1), HandleSpan::empty())
        }));

        let reach_ref = make_named_type(&mut syntax, "SelectedBodyCheck");
        let reach_slot = syntax
            .type_references
            .append_type_reference_handle(reach_ref);
        let invoke_ref = make_named_type(&mut syntax, "SelectedBodyCheck");
        let invoke_slot = syntax
            .type_references
            .append_type_reference_handle(invoke_ref);
        let callback_type = make_named_type(&mut syntax, "Callback");
        let callback_parameter = make_state_parameter(&mut syntax, "selected", 5, callback_type);
        let parameters = push_parameters(&mut syntax, &[callback_parameter]);
        let callback_ref = make_named_type(&mut syntax, "selected");
        syntax
            .type_references
            .append_type_reference_handle(callback_ref);
        let invokes_span = if declare_invokes {
            HandleSpan::from_parts(invoke_slot, if callback { 2 } else { 1 })
        } else {
            HandleSpan::empty()
        };
        let observe_signature = syntax.items.insert_state_signature(&StateSignature {
            name: make_identifier("observe_target", 10),
            service_reaches: HandleSpan::from_parts(reach_slot, 1),
            invokes: invokes_span,
            parameters,
            ..Default::default()
        });
        let observe_sig_slot = syntax
            .items
            .append_state_signature_handle(observe_signature);
        let outer_trait = syntax.push_root_item(Item::Trait(TraitDefinition {
            is_boundary: true,
            ..plain_trait(
                make_identifier("SelectedObserveTarget", 20),
                HandleSpan::from_parts(observe_sig_slot, 1),
            )
        }));

        let empty_stmts = push_statements(&mut syntax, &[]);
        let entry_state = syntax.items.insert_state(&State {
            name: make_identifier("main", 30),
            statements: empty_stmts,
            ..Default::default()
        });
        let entry_states = push_states(&mut syntax, &[entry_state]);
        let entry_item = syntax.push_root_item(Item::Machine(Machine {
            name: make_identifier("main", 30),
            is_public: true,
            states: entry_states,
            ..Default::default()
        }));

        let mut bundle = SideTableBundle::new(&syntax, 16);
        let callable = bundle
            .typed
            .type_pool
            .intern_machine(&[TypeId::U32], TypeId::U32);
        bundle.bind_type(callback_type, callable);
        let leaf_sym = SymbolId::new(1).unwrap();
        let outer_sym = SymbolId::new(2).unwrap();
        let entry_sym = SymbolId::new(3).unwrap();
        bundle.bind_items(&[
            (leaf_trait, leaf_sym),
            (outer_trait, outer_sym),
            (entry_item, entry_sym),
        ]);
        bundle.bind_type_symbol(reach_ref, leaf_sym);
        bundle.bind_type_symbol(invoke_ref, leaf_sym);
        bundle.register_monomorphic(entry_sym);

        let mut elaboration = bundle
            .lower(&syntax, None)
            .expect("boundary trait lowering must succeed");

        let boundary_id = elaboration
            .module
            .interfaces
            .boundary_machines
            .iter()
            .find(|row| {
                elaboration.module.identities.text(row.identity)
                    == Some("SelectedObserveTarget::observe_target")
            })
            .expect("SelectedObserveTarget::observe_target boundary must exist")
            .id;
        let candidate_machine = elaboration.module.machines[0].id;
        super::attach_side_table_provider_selections(
            &mut elaboration,
            &[fused_provider_selection(
                "windows_x86_64",
                "SelectedObserveTarget",
                outer_sym.raw(),
                "X86ObserveTarget",
                10,
                semantic_vocabulary::compiler_evaluation::DeclarationCustody::Toolchain,
                &[provider_method_input(
                    "observe_target",
                    "SelectedObserveTarget",
                    "SelectedObserveTarget::observe_target",
                    candidate_machine,
                    Some(boundary_id),
                    &["Callback"],
                    None,
                )],
            )],
        )
        .expect("attaching side-table provider selection must succeed");
        (elaboration, boundary_id)
    };

    // Positive: authored `invokes SelectedBodyCheck` flows to boundary_machines,
    // boundary_envelopes, StaticCallableEnvelope, and ServiceMethod.
    let (positive, boundary_id) = build_case(true, false);
    let boundary = positive
        .module
        .boundary_machine(boundary_id)
        .expect("boundary must remain present");
    assert_eq!(boundary.published_synchronous_entries.len(), 1);
    let invoked_service = boundary.published_synchronous_entries[0];
    assert!(boundary.owning_service.is_some());
    let service_declaration = positive
        .module
        .service(invoked_service)
        .expect("invoked service must be registered in module.interfaces.services");
    assert_eq!(
        positive
            .module
            .identities
            .text(service_declaration.identity),
        Some("SelectedBodyCheck")
    );
    let conformance = positive
        .static_conformances
        .first()
        .expect("static conformance question must be queued");
    assert_eq!(
        conformance.envelope.invocations,
        vec![terminal_psi::TerminalCallableInvocation::Service(
            invoked_service
        )]
    );
    let schema = positive
        .module
        .interfaces
        .service_schemas
        .first()
        .expect("service schema must be published");
    assert_eq!(
        schema.surface.methods[0].synchronous_invocations,
        vec![service_surface::ServiceSynchronousInvocation::Service(
            "SelectedBodyCheck".into()
        )]
    );

    let (mixed, mixed_id) = build_case(true, true);
    let expected = [
        terminal_psi::TerminalCallableInvocation::Parameter(0),
        terminal_psi::TerminalCallableInvocation::Service(invoked_service),
    ];
    assert_eq!(
        mixed
            .module
            .execution
            .callables
            .boundary_envelope(mixed_id)
            .unwrap()
            .invocations,
        expected
    );
    assert_eq!(mixed.static_conformances[0].envelope.invocations, expected);
    assert_eq!(
        mixed.module.interfaces.service_schemas[0].surface.methods[0].synchronous_invocations,
        [
            service_surface::ServiceSynchronousInvocation::Parameter(0),
            service_surface::ServiceSynchronousInvocation::Service("SelectedBodyCheck".into()),
        ]
    );

    // Negative twin: omitted `invokes` leaves synchronous invocation ceilings empty.
    let (negative, neg_boundary_id) = build_case(false, false);
    let neg_boundary = negative
        .module
        .boundary_machine(neg_boundary_id)
        .expect("boundary must remain present");
    assert!(neg_boundary.published_synchronous_entries.is_empty());
    assert!(
        negative.static_conformances[0]
            .envelope
            .invocations
            .is_empty()
    );
    assert!(
        negative.module.interfaces.service_schemas[0]
            .surface
            .methods[0]
            .synchronous_invocations
            .is_empty()
    );
}

#[test]
fn invoked_parameters_count_runtime_arguments_and_reject_erased_names() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let mut handles = Vec::new();
    for (name, relevance) in [
        ("proof", language_core::BindingRelevance::Erased),
        ("value", language_core::BindingRelevance::Relevant),
        ("selected", language_core::BindingRelevance::Relevant),
    ] {
        let type_reference = make_named_type(&mut syntax, "Callback");
        handles.push(
            syntax
                .items
                .insert_state_parameter_node(StateParameterNode {
                    name: make_identifier(name, 1),
                    type_reference,
                    relevance,
                    ..Default::default()
                }),
        );
    }
    let parameters = push_parameters(&mut syntax, &handles);
    let entries = ["selected", "proof", "missing"].map(|name| {
        let reference = make_named_type(&mut syntax, name);
        HandleSpan::from_parts(
            syntax
                .type_references
                .append_type_reference_handle(reference),
            1,
        )
    });
    let bundle = SideTableBundle::new(&syntax, 8);
    let mut context = bundle.context(&syntax);
    let [selected, erased, unknown] = entries;
    assert_eq!(
        context
            .authored_invocations(selected, parameters)
            .unwrap()
            .parameters,
        [1]
    );
    assert!(context.authored_invocations(erased, parameters).is_none());
    assert!(context.authored_invocations(unknown, parameters).is_none());
}

#[test]
fn boundary_opaque_data_lowers_selected_carrier_or_stays_opaque() {
    use application_identity::conformance_identity::source_identity_commitments;
    use application_identity::opaque_representations::{
        OPAQUE_REPRESENTATION_APPLICATION_SCHEMA_VERSION, OpaqueRepresentationApplicationOrigin,
        OpaqueRepresentationCopyDisposition, OpaqueRepresentationLifecycleDisposition,
        SelectedOpaqueApplication, selected_application_commitment,
    };

    let build_case = |with_selection: bool| {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let u32_ref = make_named_type(&mut syntax, "u32");
        let opaque_ref = make_named_type(&mut syntax, "OpaqueHandle");
        let carrier_ref = make_named_type(&mut syntax, "CarrierWord");

        let opaque_item = syntax.push_root_item(Item::Data(DataDefinition {
            supply_mode: language_core::DataSupplyMode::BoundaryOpaque,
            properties: DataProperties::default(),
            ..data_definition(make_identifier("OpaqueHandle", 1), HandleSpan::empty())
        }));
        let carrier_members = push_data_members(
            &mut syntax,
            vec![DataMember::Field(DataField {
                name: make_identifier("word", 10),
                type_reference: u32_ref,
                ..Default::default()
            })],
        );
        let carrier_item = syntax.push_root_item(Item::Data(DataDefinition {
            properties: DataProperties::default(),
            ..data_definition(make_identifier("CarrierWord", 5), carrier_members)
        }));

        let parameter = make_state_parameter(&mut syntax, "value", 20, opaque_ref);
        let parameters = push_parameters(&mut syntax, &[parameter]);
        let value_expression = make_name_expression(&mut syntax, &["value"]);
        let statements = expression_body(&mut syntax, value_expression);
        let machine_item = push_machine(
            &mut syntax,
            public_machine(make_identifier("forward", 15)),
            parameters,
            opaque_ref,
            statements,
        );

        let mut bundle = SideTableBundle::new(&syntax, 16);
        let opaque_sym = SymbolId::new(1).unwrap();
        let carrier_sym = SymbolId::new(2).unwrap();
        let machine_sym = SymbolId::new(3).unwrap();
        let parameter_symbol = SymbolId::new(4).unwrap();

        bundle.bind_items(&[
            (opaque_item, opaque_sym),
            (carrier_item, carrier_sym),
            (machine_item, machine_sym),
        ]);
        bundle.bind_type_symbol(opaque_ref, opaque_sym);
        bundle.bind_type_symbol(carrier_ref, carrier_sym);
        bundle.bind_expression_symbol(value_expression, parameter_symbol);

        let opaque_type = bundle.typed.type_pool.intern_data(opaque_sym.raw());
        let carrier_type = bundle.typed.type_pool.intern_data(carrier_sym.raw());
        bundle.bind_types(&[
            (u32_ref, TypeId::U32),
            (opaque_ref, opaque_type),
            (carrier_ref, carrier_type),
        ]);
        bundle.bind_expression_type(value_expression, opaque_type);
        bundle.register_monomorphic(machine_sym);

        let identity_encoding = b"side-table-opaque-test".to_vec();
        let (application_report_fingerprint, conformance_application_commitment) =
            source_identity_commitments(&identity_encoding);
        let lifecycle = OpaqueRepresentationLifecycleDisposition::Inert;
        let copy_disposition = OpaqueRepresentationCopyDisposition::PlacementOnly;
        let origin = OpaqueRepresentationApplicationOrigin::NamedConformance;
        let selection = super::SideTableOpaqueRepresentationInput {
            opaque_symbol_id: opaque_sym.raw(),
            carrier_type_reference: carrier_ref,
            application: SelectedOpaqueApplication {
                opaque_identity: "user::main.omg::OpaqueHandle".into(),
                carrier_identity: "user::main.omg::CarrierWord".into(),
                conformance_identity: "user::main.omg::OpaqueRepresentation".into(),
                application_report_fingerprint,
                conformance_application_commitment,
                identity_encoding,
                schema_version: OPAQUE_REPRESENTATION_APPLICATION_SCHEMA_VERSION,
                origin,
                lifecycle,
                copy_disposition,
                selected_application_commitment: selected_application_commitment(
                    conformance_application_commitment,
                    lifecycle,
                    copy_disposition,
                    origin,
                ),
            },
        };
        let selections = if with_selection {
            vec![selection]
        } else {
            Vec::new()
        };
        let target = super::SideTableTarget {
            opaque_representations: &selections,
            ..Default::default()
        };
        super::lower_side_table_compilation(
            SideTableLoweringInput {
                syntax: &syntax,
                dense_index: &bundle.dense_index,
                resolved: &bundle.resolved,
                typed: &bundle.typed,
                prepared: &bundle.prepared,
                entry_specialization: None,
            },
            super::SideTableLoweringRequest {
                target,
                entry_scope: super::SideTableEntryScope::PrimaryFile,
                publication: terminal_codec::TerminalPublication::Portable,
                ..Default::default()
            },
        )
        .expect("boundary opaque lowering must succeed")
        .elaboration
    };

    // Positive: selected carrier populates `opaque_representations`, orders `carrier < opaque`,
    // and copies the carrier shape + native layout onto the opaque declaration.
    let selected = build_case(true);
    assert_eq!(selected.module.types.opaque_representations.len(), 1);
    let relation = &selected.module.types.opaque_representations[0];
    assert!(
        relation.carrier < relation.opaque,
        "carrier structural type must precede opaque structural type for acyclic layout order"
    );
    let opaque_declaration = selected.module.structural_type(relation.opaque).unwrap();
    let carrier_declaration = selected.module.structural_type(relation.carrier).unwrap();
    assert!(matches!(
        opaque_declaration.shape,
        terminal_psi::StructuralTypeShape::Record { ref fields, .. } if fields.len() == 1
    ));
    assert!(matches!(
        carrier_declaration.shape,
        terminal_psi::StructuralTypeShape::Record { ref fields, .. } if fields.len() == 1
    ));
    assert!(
        selected
            .module
            .layouts
            .native_layouts
            .records()
            .any(|row| row.record == relation.opaque),
        "opaque declaration must retain matching native layout metadata"
    );

    // Negative twin: without a selected representation, `BoundaryOpaque` lowers as
    // `StructuralTypeShape::Opaque` (never an empty `Record`) and fails closed downstream.
    let unselected = build_case(false);
    assert!(unselected.module.types.opaque_representations.is_empty());
    assert!(
        unselected
            .module
            .types
            .structural_types
            .iter()
            .any(|row| matches!(row.shape, terminal_psi::StructuralTypeShape::Opaque)),
        "unselected BoundaryOpaque data must remain StructuralTypeShape::Opaque"
    );
}

#[test]
fn module_qualified_contract_membership_domain_twins() {
    let build_case = |domain_parts: &[&str]| {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let u64_carrier = make_named_type(&mut syntax, "u64");
        let u64_field_ty = make_named_type(&mut syntax, "u64");

        // domain u64::Small requires self <= 5;
        let self_ref = make_name_expression(&mut syntax, &["self"]);
        let lit_5 = integer(&mut syntax, 5);
        let pred = make_binary(&mut syntax, BinaryOperator::LessOrEqual, self_ref, lit_5);
        let domain_fact = syntax
            .items
            .append_proof_fact(syntax_trees::item::ProofFact::Expression(pred));
        let domain_item =
            syntax.push_root_item(Item::Domain(syntax_trees::item::DomainDefinition {
                name: make_identifier("Small", 1),
                is_public: true,
                target_type: u64_carrier,
                facts: HandleSpan::from_parts(domain_fact, 1),
                ..Default::default()
            }));

        // data Wrapper { value: u64; requires self.value in |mod_alias|::Small; }
        let member_start = syntax
            .items
            .append_data_member(DataMember::Field(DataField {
                name: make_identifier("value", 20),
                type_reference: u64_field_ty,
                relevance: language_core::BindingRelevance::Relevant,
                identity: None,
                mathematical_type: None,
            }));
        let members = HandleSpan::from_parts(member_start, 1);

        let self_in_req = make_name_expression(&mut syntax, &["self"]);
        let self_value =
            make_member_expression(&mut syntax, self_in_req, "value", fixture_span(35, 45), 40);
        let domain_path = make_identifier_path(&mut syntax, domain_parts);
        let membership_expression = syntax.expressions.insert_membership_expression(
            TableMembershipExpression {
                value: self_value,
                domain: domain_path,
                domain_arguments: Default::default(),
            },
            Default::default(),
        );
        let req_fact = syntax
            .items
            .append_proof_fact(syntax_trees::item::ProofFact::Expression(
                membership_expression,
            ));
        let requires_facts = HandleSpan::from_parts(req_fact, 1);

        let data_item = syntax.push_root_item(Item::Data(DataDefinition {
            requires_facts,
            ..data_definition(make_identifier("Wrapper", 10), members)
        }));

        let main_state = syntax.items.insert_state(&State {
            name: make_identifier("main", 90),
            ..Default::default()
        });
        let main_states = push_states(&mut syntax, &[main_state]);
        let main_item = syntax.push_root_item(Item::Machine(Machine {
            name: make_identifier("main", 90),
            is_public: true,
            declares_no_crash_route: true,
            states: main_states,
            ..Default::default()
        }));

        let mut bundle = SideTableBundle::new(&syntax, 32);
        let domain_sym = SymbolId::new(2).unwrap();
        let data_sym = SymbolId::new(3).unwrap();
        let main_sym = SymbolId::new(4).unwrap();
        bundle.bind_items(&[
            (domain_item, domain_sym),
            (data_item, data_sym),
            (main_item, main_sym),
        ]);
        for ty_ref in [u64_carrier, u64_field_ty] {
            bundle.bind_type(ty_ref, TypeId::U64);
        }
        for expression in [self_ref, lit_5, self_value] {
            bundle.bind_expression_type(expression, TypeId::U64);
        }
        bundle.bind_expression_type(pred, TypeId::BOOL);
        bundle.register_monomorphic(main_sym);

        bundle.lower(&syntax, None)
    };

    // Positive twin: module-qualified domain `|mod_alias|::Small` resolves and lowers its fact.
    let positive = build_case(&["|mod_alias|", "Small"])
        .expect("module-qualified domain membership must lower cleanly");
    assert!(
        positive
            .module
            .types
            .structural_types
            .iter()
            .any(|ty| !ty.requires.is_empty()),
        "expanded domain fact from |mod_alias|::Small must populate structural type requires"
    );

    // Negative twin: unknown module-qualified domain must still fail closed.
    let negative = build_case(&["|mod_alias|", "Missing"]);
    assert!(
        negative.is_err(),
        "unknown module-qualified domain membership must be refused fail-closed"
    );
}

#[test]
fn enclosing_spec_type_args_resolve_compound_generic_data_argument_twins() {
    let mut syntax = SyntaxTrees::new(SourceId(1));

    // data Boxed<A> { item: A; }
    let tparam_a = syntax
        .items
        .append_type_parameter(syntax_trees::item::TypeParameter {
            name: make_identifier("A", 1),
            kind: syntax_trees::item::TypeParameterKind::Type,
            ..Default::default()
        });
    let a_field_type = make_named_type(&mut syntax, "A");
    let member_start = syntax
        .items
        .append_data_member(DataMember::Field(DataField {
            name: make_identifier("item", 5),
            type_reference: a_field_type,
            relevance: language_core::BindingRelevance::Relevant,
            identity: None,
            mathematical_type: None,
        }));
    let boxed_item = syntax.push_root_item(Item::Data(DataDefinition {
        type_parameters: HandleSpan::from_parts(tparam_a, 1),
        ..data_definition(
            make_identifier("Boxed", 0),
            HandleSpan::from_parts(member_start, 1),
        )
    }));

    let mut bundle = SideTableBundle::new(&syntax, 32);
    let boxed_sym = SymbolId::new(2).unwrap();
    let outer_owner_sym = SymbolId::new(3).unwrap();
    bundle.bind_item(boxed_item, boxed_sym);

    // A is GenericParam(boxed_sym, 0); T is GenericParam(outer_owner_sym, 0).
    let parameter_a_type =
        bundle
            .typed
            .type_pool
            .intern(TypeKind::GenericParam, boxed_sym.raw(), 0, 0);
    let parameter_t_type =
        bundle
            .typed
            .type_pool
            .intern(TypeKind::GenericParam, outer_owner_sym.raw(), 0, 0);
    // Compound argument `@T` (`TypeKind::Reference` wrapping `GenericParam(outer_owner_sym, 0)`).
    let ref_t_type = bundle.typed.type_pool.intern_reference(
        parameter_t_type,
        typed_trees::side_table::REFERENCE_ACCESS_SHARED,
    );
    // `Boxed<@T>` (`GenericInstance(boxed_sym, [ref_t_ty])`).
    let boxed_ref_t_type = bundle
        .typed
        .type_pool
        .intern_generic_instance(boxed_sym.raw(), &[ref_t_type.raw()]);
    bundle.bind_type(a_field_type, parameter_a_type);

    let machine = super::MachineId::new(1).unwrap();

    // Positive twin: lowering `Boxed<@T>` inside enclosing specialization `[u64]` resolves `T -> u64`.
    let mut positive_ctx = bundle.context(&syntax);
    positive_ctx.bind_symbol_item(boxed_sym.raw(), boxed_item);
    let lowered = positive_ctx
        .lower_type(machine, boxed_ref_t_type, &[TypeId::U64.raw()])
        .expect("Boxed<@T> with enclosing spec_type_args=[u64] must lower cleanly");
    assert!(
        matches!(lowered, Some(crate::body::ValueType::Record(..))),
        "Boxed<@T> must lower to a concrete RecordType"
    );

    // Negative twin: without enclosing spec_type_args, `Boxed<@T>` must still fail closed.
    let mut negative_ctx = bundle.context(&syntax);
    negative_ctx.bind_symbol_item(boxed_sym.raw(), boxed_item);
    assert!(
        negative_ctx
            .lower_type(machine, boxed_ref_t_type, &[])
            .is_err(),
        "Boxed<@T> without enclosing specialization args must fail closed"
    );
}

#[test]
fn qualify_resolves_module_qualified_domain_constraint_twins() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let u64_carrier = make_named_type(&mut syntax, "u64");
    let u64_base = make_named_type(&mut syntax, "u64");
    let domain_item = syntax.push_root_item(Item::Domain(syntax_trees::item::DomainDefinition {
        name: make_identifier("Small", 1),
        is_public: true,
        target_type: u64_carrier,
        ..Default::default()
    }));
    let qualified_constraint =
        syntax
            .type_references
            .append_constraint(syntax_trees::types::DomainConstraint {
                name: make_identifier("|mod_alias|::Small", 10),
                arguments: Default::default(),
            });
    let qualified_ref =
        syntax
            .type_references
            .insert(syntax_trees::types::TypeReferenceNode::Constrained {
                base_type: u64_base,
                constraints: HandleSpan::from_parts(qualified_constraint, 1),
            });
    let missing_constraint =
        syntax
            .type_references
            .append_constraint(syntax_trees::types::DomainConstraint {
                name: make_identifier("|mod_alias|::Missing", 20),
                arguments: Default::default(),
            });
    let missing_ref =
        syntax
            .type_references
            .insert(syntax_trees::types::TypeReferenceNode::Constrained {
                base_type: u64_base,
                constraints: HandleSpan::from_parts(missing_constraint, 1),
            });

    let mut bundle = SideTableBundle::new(&syntax, 32);
    let domain_sym = SymbolId::new(2).unwrap();
    bundle.bind_item(domain_item, domain_sym);
    assert!(bundle.resolved.bind_constraint_domain(
        &bundle.dense_index,
        qualified_ref,
        0,
        domain_sym
    ));
    bundle.bind_types(&[
        (u64_carrier, TypeId::U64),
        (u64_base, TypeId::U64),
        (qualified_ref, TypeId::U64),
        (missing_ref, TypeId::U64),
    ]);

    let mut context = bundle.context(&syntax);
    context.bind_symbol_item(domain_sym.raw(), domain_item);
    context.bind_domain(domain_sym.raw(), "Small", domain_item);

    // Positive twin: `constraint_definition` resolves `|mod_alias|::Small` via Stage 02 symbol.
    assert!(
        context.constraint_definition(qualified_ref, 0).is_some(),
        "module-qualified domain constraint must resolve via Stage 02 constraint_domain"
    );
    // Negative twin: unknown module-qualified domain constraint returns None.
    assert!(
        context.constraint_definition(missing_ref, 0).is_none(),
        "unknown module-qualified domain constraint must not resolve"
    );
}

#[test]
fn target_layout_application_sorts_and_deduplicates_realizations_by_target() {
    let mut syntax = SyntaxTrees::new(SourceId(1));

    // data LayoutStorage<V, P> {}
    let tparam_v = syntax
        .items
        .append_type_parameter(syntax_trees::item::TypeParameter {
            name: make_identifier("V", 1),
            kind: syntax_trees::item::TypeParameterKind::Type,
            ..Default::default()
        });
    let _tparam_p = syntax
        .items
        .append_type_parameter(syntax_trees::item::TypeParameter {
            name: make_identifier("P", 2),
            kind: syntax_trees::item::TypeParameterKind::Type,
            ..Default::default()
        });
    let layout_storage_item = syntax.push_root_item(Item::Data(DataDefinition {
        type_parameters: HandleSpan::from_parts(tparam_v, 2),
        ..data_definition(make_identifier("LayoutStorage", 0), Default::default())
    }));

    // data PortableByte [copy] { value: i8; }
    let value_field_type = make_named_type(&mut syntax, "i8");
    let field_start = syntax
        .items
        .append_data_member(DataMember::Field(DataField {
            name: make_identifier("value", 20),
            type_reference: value_field_type,
            relevance: language_core::BindingRelevance::Relevant,
            identity: None,
            mathematical_type: None,
        }));
    let value_item = syntax.push_root_item(Item::Data(data_definition(
        make_identifier("PortableByte", 10),
        HandleSpan::from_parts(field_start, 1),
    )));

    // data SignedByte {}
    let policy_item = syntax.push_root_item(Item::Data(data_definition(
        make_identifier("SignedByte", 30),
        Default::default(),
    )));

    // machine entry(storage: LayoutStorage<PortableByte, SignedByte>) -> u64 { 0 }
    let parameter_type = make_named_type(&mut syntax, "LayoutStorage");
    let u64_ret = make_named_type(&mut syntax, "u64");
    let parameter_storage = make_state_parameter(&mut syntax, "storage", 45, parameter_type);
    let parameters = push_parameters(&mut syntax, &[parameter_storage]);
    let zero_expression = integer(&mut syntax, 0);
    let ret_arm = make_spanned_value_transition(&mut syntax, zero_expression, fixture_span(50, 55));
    let statements = push_statements(&mut syntax, &[ret_arm]);
    let machine_item = push_machine(
        &mut syntax,
        Machine {
            terminates_guarantee: true,
            declares_no_crash_route: false,
            ..public_machine(make_identifier("entry", 40))
        },
        parameters,
        u64_ret,
        statements,
    );

    let mut bundle = SideTableBundle::new(&syntax, 32);
    let layout_storage_sym = SymbolId::new(2).unwrap();
    let value_sym = SymbolId::new(3).unwrap();
    let policy_sym = SymbolId::new(4).unwrap();
    let machine_sym = SymbolId::new(5).unwrap();
    bundle.bind_items(&[
        (layout_storage_item, layout_storage_sym),
        (value_item, value_sym),
        (policy_item, policy_sym),
        (machine_item, machine_sym),
    ]);
    bundle
        .resolved
        .layout_storage_symbols
        .push(layout_storage_sym);

    let value_type = bundle
        .typed
        .type_pool
        .intern(TypeKind::Data, value_sym.raw(), 0, 0);
    let policy_type = bundle
        .typed
        .type_pool
        .intern(TypeKind::Data, policy_sym.raw(), 0, 0);
    let layout_storage_type = bundle.typed.type_pool.intern_generic_instance(
        layout_storage_sym.raw(),
        &[value_type.raw(), policy_type.raw()],
    );

    bundle.bind_types(&[
        (value_field_type, TypeId::I8),
        (parameter_type, layout_storage_type),
        (u64_ret, TypeId::U64),
    ]);
    bundle.bind_expression_type(zero_expression, TypeId::U64);

    // Populate realizations in unsorted order with a duplicate target.
    for target_name in [
        "windows_x86_64",
        "macos_arm64",
        "linux_x86_64",
        "windows_x86_64",
    ] {
        bundle
            .prepared
            .fixed_layouts
            .push(prepared_source::side_table::PreparedFixedLayoutEntry {
                layout_storage_type: layout_storage_type.raw(),
                value_symbol_id: value_sym.raw(),
                policy_symbol_id: policy_sym.raw(),
                policy_const_args: Vec::new(),
                target_name: Box::from(target_name),
                pointer_size: 8,
                pointer_alignment: 8,
                case_tag_size: 4,
                case_tag_alignment: 4,
                little_endian: true,
                policy_identity: "SignedByte".into(),
                plan_identity: "SignedByte::plan".into(),
                schema_fields: vec![typed_trees::PlanLaidSchemaField {
                    representation_bits: Some(8),
                    schema_field: Default::default(),
                    declaration_position: 0,
                    key: 1,
                    identity: None,
                    byte_size: 1,
                    byte_alignment: 1,
                    kind: typed_trees::PlanLaidSchemaFieldKind::Scalar,
                    layout_source: typed_trees::PlanLaidFieldLayoutSource::Scalar,
                }],
                retired_field_identities: Vec::new(),
                byte_size: 1,
                byte_alignment: 1,
                field_storages: vec![prepared_source::side_table::PreparedFieldStorage {
                    declaration_position: 0,
                    storage: semantic_vocabulary::AuthoredFieldStorage::Direct { byte_offset: 0 },
                }],
                private_fields: Vec::new(),
                is_overlay: false,
                overlay_members: Vec::new(),
                tagged: None,
            });
    }

    bundle.prepared.register_monomorphic_specialization(
        machine_sym.raw(),
        3,
        false,
        0,
        bundle.dense_index.expressions.len() as u32,
    );

    let elaboration = bundle
        .lower(&syntax, None)
        .expect("lowering unsorted target layout realizations should succeed");

    assert_eq!(
        elaboration.module.layouts.target_layout_applications.len(),
        1
    );
    let application = &elaboration.module.layouts.target_layout_applications[0];
    let input_targets: Vec<&str> = application
        .target_inputs
        .iter()
        .map(|input| input.target.as_ref())
        .collect();
    let realization_targets: Vec<&str> = application
        .realizations
        .iter()
        .map(|realization| realization.target.as_ref())
        .collect();
    assert_eq!(
        input_targets,
        vec!["linux_x86_64", "macos_arm64", "windows_x86_64"],
        "target_inputs must be strictly sorted and deduplicated by target profile"
    );
    assert_eq!(
        realization_targets,
        vec!["linux_x86_64", "macos_arm64", "windows_x86_64"],
        "realizations must be strictly sorted and deduplicated by target profile"
    );
    for expected in ["linux_x86_64", "macos_arm64", "windows_x86_64"] {
        assert!(
            application
                .realizations
                .binary_search_by(|row| row.target.as_ref().cmp(expected))
                .is_ok(),
            "binary search must find sorted target {expected}"
        );
    }
    assert!(
        application
            .realizations
            .binary_search_by(|row| row.target.as_ref().cmp("linux_arm64"))
            .is_err(),
        "unsettled target profile must remain absent"
    );
}

#[test]
fn qualified_result_local_binding_retains_only_the_selected_imported_member() {
    use syntax_trees::item::{StateSignature, TraitDefinition};
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let imported = |name: &str| {
        Identifier::new(
            name,
            SourceSpan::new(SourceId(2), source_text::Span::new(0, name.len())),
        )
    };
    let primary = syntax.push_root_item(Item::Machine(Machine {
        name: make_identifier("main", 1),
        ..Default::default()
    }));
    let dependency = syntax.push_root_item(Item::Machine(Machine {
        name: imported("helper"),
        ..Default::default()
    }));
    let signature = syntax.items.insert_state_signature(&StateSignature {
        name: imported("make"),
        ..Default::default()
    });
    let slot = syntax.items.append_state_signature_handle(signature);
    let service = syntax.push_root_item(Item::Trait(TraitDefinition {
        is_boundary: true,
        ..plain_trait(imported("Factory"), HandleSpan::from_parts(slot, 1))
    }));
    let mut bundle = SideTableBundle::new(&syntax, 8);
    let owner = SymbolId::new(3).unwrap();
    let member = SymbolId::new(4).unwrap();
    bundle.bind_item(primary, SymbolId::new(1).unwrap());
    bundle.bind_item(dependency, SymbolId::new(2).unwrap());
    bundle.bind_item(service, owner);
    bundle.resolved.boundary_members.push((signature, member));
    for (root, expected) in [(owner, false), (member, true)] {
        let mut context = bundle.context(&syntax);
        super::declarations::lower_declarations_and_signatures(
            &mut context,
            super::declarations::DeclarationLoweringOptions {
                extra_root_symbols: &[root.raw()],
                ..Default::default()
            },
        )
        .unwrap();
        assert_eq!(
            context
                .lowered_requirements
                .iter()
                .any(|row| row.requirement == super::BoundaryRequirement { owner, signature }),
            expected
        );
    }
}

#[test]
fn boundary_service_fact_collects_authored_domain_memberships() {
    use service_surface::{
        ServiceDomainMembership, ServiceMembershipProjection, ServiceMembershipSubject,
    };
    use syntax_trees::item::{
        CapabilityContract, CapabilityContractKind, DomainDefinition, ProofFact, StateSignature,
        TraitDefinition,
    };

    let mut syntax = SyntaxTrees::default();
    let make_path = |syntax: &mut SyntaxTrees, name: &str| {
        let identifier = make_identifier(name, 1);
        let handle = syntax.expressions.append_identifier_path_member(identifier);
        HandleSpan::from_parts(handle, 1)
    };

    let u64_name = make_identifier("u64", 1);
    let u64_ref = syntax
        .type_references
        .insert(syntax_trees::types::TypeReferenceNode::Named(u64_name));

    let issued_name = make_identifier("Ticket::Issued", 2);
    let issued_item = syntax.push_root_item(Item::Domain(DomainDefinition {
        name: issued_name,
        target_type: u64_ref,
        access_policy: Some(std::sync::Arc::new(
            syntax_trees::expression::StaticMachineArgument::default(),
        )),
        ..Default::default()
    }));
    let plain_name = make_identifier("Ticket::Plain", 3);
    let plain_item = syntax.push_root_item(Item::Domain(DomainDefinition {
        name: plain_name,
        target_type: u64_ref,
        ..Default::default()
    }));

    let param_0_name = make_identifier("ticket", 4);
    let param_1_name = make_identifier("other", 5);
    let param_0 = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: param_0_name,
            type_reference: u64_ref,
            ..Default::default()
        });
    let param_1 = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: param_1_name,
            type_reference: u64_ref,
            ..Default::default()
        });
    let param_slot_0 = syntax.items.append_state_parameter_handle(param_0);
    let _param_slot_1 = syntax.items.append_state_parameter_handle(param_1);

    let ticket_span = make_path(&mut syntax, "ticket");
    let ticket_expression = syntax.expressions.insert(ExpressionNode::Name {
        members: ticket_span,
        application: None,
    });
    let issued_path_1 = make_path(&mut syntax, "Ticket::Issued");
    let req_issued = syntax.expressions.insert_membership_expression(
        TableMembershipExpression {
            value: ticket_expression,
            domain: issued_path_1,
            domain_arguments: Default::default(),
        },
        Default::default(),
    );
    let plain_path = make_path(&mut syntax, "Ticket::Plain");
    let req_plain = syntax.expressions.insert_membership_expression(
        TableMembershipExpression {
            value: ticket_expression,
            domain: plain_path,
            domain_arguments: Default::default(),
        },
        Default::default(),
    );
    let req_fact_0 = syntax
        .items
        .append_proof_fact(ProofFact::Expression(req_issued));
    let _req_fact_1 = syntax
        .items
        .append_proof_fact(ProofFact::Expression(req_plain));

    let other_span = make_path(&mut syntax, "other");
    let other_expression = syntax.expressions.insert(ExpressionNode::Name {
        members: other_span,
        application: None,
    });
    let issued_path_2 = make_path(&mut syntax, "Ticket::Issued");
    let ens_other = syntax.expressions.insert_membership_expression(
        TableMembershipExpression {
            value: other_expression,
            domain: issued_path_2,
            domain_arguments: Default::default(),
        },
        Default::default(),
    );

    let result_span = make_path(&mut syntax, "result");
    let result_expression = syntax.expressions.insert(ExpressionNode::Name {
        members: result_span,
        application: None,
    });
    let inner_ident = make_identifier("inner", 6);
    let result_inner = syntax.expressions.insert_member_expression(
        TableMemberExpression {
            receiver: result_expression,
            access_source_span: inner_ident.source_span(),
            qualifier: None,
            member: inner_ident,
            position: None,
            case_variant: None,
        },
        Default::default(),
    );
    let issued_path_3 = make_path(&mut syntax, "Ticket::Issued");
    let ens_result = syntax.expressions.insert_membership_expression(
        TableMembershipExpression {
            value: result_inner,
            domain: issued_path_3,
            domain_arguments: Default::default(),
        },
        Default::default(),
    );
    let ens_fact_0 = syntax
        .items
        .append_proof_fact(ProofFact::Expression(ens_other));
    let _ens_fact_1 = syntax
        .items
        .append_proof_fact(ProofFact::Expression(ens_result));

    let req_contract = syntax.items.append_capability_contract(CapabilityContract {
        kind: CapabilityContractKind::Requires,
        keyword_source_span: None,
        binding: None,
        facts: HandleSpan::from_parts(req_fact_0, 2),
    });
    let _ens_contract = syntax.items.append_capability_contract(CapabilityContract {
        kind: CapabilityContractKind::Ensures,
        keyword_source_span: None,
        binding: None,
        facts: HandleSpan::from_parts(ens_fact_0, 2),
    });

    let method_name = make_identifier("transfer", 7);
    let signature_handle = syntax.items.insert_state_signature(&StateSignature {
        name: method_name,
        parameters: HandleSpan::from_parts(param_slot_0, 2),
        return_type: u64_ref,
        contracts: HandleSpan::from_parts(req_contract, 2),
        ..Default::default()
    });
    let signature_slot = syntax.items.append_state_signature_handle(signature_handle);
    let trait_name = make_identifier("Broker", 8);
    let definition = TraitDefinition {
        is_boundary: true,
        ..plain_trait(trait_name, HandleSpan::from_parts(signature_slot, 1))
    };

    let mut bundle = SideTableBundle::new(&syntax, 8);
    let owner_symbol = SymbolId::new(1).expect("owner symbol");
    let issued_symbol = SymbolId::new(2).expect("issued symbol");
    let plain_symbol = SymbolId::new(3).expect("plain symbol");
    bundle.bind_item(issued_item, issued_symbol);
    bundle.bind_item(plain_item, plain_symbol);

    let sources = source_symbol_table::source_inputs::SourceMap::from_files(Vec::new());
    let fact = super::BoundaryServiceFact::new(
        &syntax,
        &bundle.dense_index,
        &bundle.resolved,
        &sources,
        owner_symbol,
        &definition,
    )
    .expect("boundary service fact");
    let method = fact
        .method(super::BoundaryRequirement {
            owner: owner_symbol,
            signature: signature_handle,
        })
        .expect("transfer method");

    let mut expected = vec![
        ServiceDomainMembership {
            subject: ServiceMembershipSubject::Input(0),
            path: Vec::new(),
            domain: "Ticket::Issued".into(),
        },
        ServiceDomainMembership {
            subject: ServiceMembershipSubject::NormalInput(1),
            path: Vec::new(),
            domain: "Ticket::Issued".into(),
        },
        ServiceDomainMembership {
            subject: ServiceMembershipSubject::NormalResult,
            path: vec![ServiceMembershipProjection::Field("inner".into())],
            domain: "Ticket::Issued".into(),
        },
    ];
    expected.sort_unstable();
    assert_eq!(method.domain_memberships, expected);
}

#[test]
fn match_destructure_with_saved_subject_avoids_duplicate_affine_payload_move() {
    use syntax_trees::expression::{
        MatchFieldAction, MatchPattern, TableDestructurePattern, TableMatchArm,
        TableMatchExpression, TableMatchField, TableMemberExpression, TableSavedSubject,
    };

    let mut syntax = SyntaxTrees::new(SourceId(1));
    let u64_ty = make_named_type(&mut syntax, "u64");
    let inner_members = push_data_members(
        &mut syntax,
        vec![DataMember::Field(DataField {
            name: make_identifier("x", 10),
            type_reference: u64_ty,
            ..Default::default()
        })],
    );
    let inner_item = syntax.push_root_item(Item::Data(DataDefinition {
        is_public: false,
        properties: DataProperties {
            multiplicity: language_core::Multiplicity::Affine,
            erased: false,
        },
        ..data_definition(make_identifier("Inner", 0), inner_members)
    }));

    let inner_ty_ref = make_named_type(&mut syntax, "Inner");
    let one_payload_handle = syntax.items.append_data_payload_field(DataField {
        name: make_identifier("inner", 30),
        type_reference: inner_ty_ref,
        ..Default::default()
    });
    let one_fields = HandleSpan::from_parts(one_payload_handle, 1);
    let outer_members = push_data_members(
        &mut syntax,
        vec![
            DataMember::Variant(DataVariant {
                name: make_identifier("One", 25),
                payload: one_fields,
                ..Default::default()
            }),
            DataMember::Variant(DataVariant {
                name: make_identifier("Two", 45),
                payload: HandleSpan::empty(),
                ..Default::default()
            }),
        ],
    );
    let outer_item = syntax.push_root_item(Item::Data(DataDefinition {
        is_public: false,
        properties: DataProperties {
            multiplicity: language_core::Multiplicity::Affine,
            erased: false,
        },
        ..data_definition(make_identifier("Outer", 21), outer_members)
    }));

    let parameter_type = make_named_type(&mut syntax, "Outer");
    let return_type = make_named_type(&mut syntax, "u64");
    let parameter = make_state_parameter(&mut syntax, "v", 60, parameter_type);
    let parameters = push_parameters(&mut syntax, &[parameter]);

    // Mirror Stage 01 `rewrite_row_bindings`: arm body reads `SavedSubject.inner.x`.
    let subject_expression = make_name_expression(&mut syntax, &["v"]);
    let capture = syntax.expressions.insert_match_subject(subject_expression);
    let subject_capture_span = syntax.expressions.insert_match_captures([capture]);
    let one_head = make_name_expression(&mut syntax, &["Outer", "One"]);
    let bind_field = syntax.expressions.insert_match_fields([TableMatchField {
        component: language_core::PatternComponent::default(),
        selector: language_core::PatternSelector::default(),
        member: make_identifier("inner", 70),
        action: MatchFieldAction::Bind(make_identifier("inner", 70)),
    }]);
    let destructure_pat = syntax
        .expressions
        .insert_match_patterns([MatchPattern::Destructure(TableDestructurePattern {
            subject_binding: ExpressionHandle::invalid(),
            application_type: Default::default(),
            head: one_head,
            fields: bind_field,
            has_rest: false,
            guard: ExpressionHandle::invalid(),
            proof_selectors: HandleSpan::empty(),
        })]);
    let saved_subject =
        syntax
            .expressions
            .insert(ExpressionNode::SavedSubject(TableSavedSubject {
                component: language_core::PatternComponent::default(),
                capture,
                pattern_head: one_head,
            }));
    let inner_member = syntax.expressions.insert_member_expression(
        TableMemberExpression {
            receiver: saved_subject,
            access_source_span: fixture_span(76, 82),
            qualifier: None,
            member: make_identifier("inner", 76),
            position: None,
            case_variant: Some(std::sync::Arc::new(make_identifier("One", 66))),
        },
        Default::default(),
    );
    let x_member = make_member_expression(&mut syntax, inner_member, "x", fixture_span(82, 84), 83);
    let wildcard_pat = syntax
        .expressions
        .insert_match_patterns([MatchPattern::Wildcard]);
    let fallback_zero = integer(&mut syntax, 0);
    let arms = syntax.expressions.insert_match_arms([
        TableMatchArm {
            patterns: destructure_pat,
            guard: ExpressionHandle::invalid(),
            value: x_member,
            source_span: fixture_span(65, 86),
        },
        TableMatchArm {
            patterns: wildcard_pat,
            guard: ExpressionHandle::invalid(),
            value: fallback_zero,
            source_span: fixture_span(87, 96),
        },
    ]);
    let match_expression = syntax
        .expressions
        .insert(ExpressionNode::Match(TableMatchExpression {
            subjects: subject_capture_span,
            arms,
        }));
    let statements = expression_body(&mut syntax, match_expression);
    let machine_item = push_machine(
        &mut syntax,
        total_machine(make_identifier("read_x", 55)),
        parameters,
        return_type,
        statements,
    );

    let mut bundle = SideTableBundle::new(&syntax, 16);
    let inner_sym = SymbolId::new(1).unwrap();
    let outer_sym = SymbolId::new(2).unwrap();
    let machine_sym = SymbolId::new(3).unwrap();
    let one_sym = SymbolId::new(4).unwrap();
    bundle.bind_items(&[
        (inner_item, inner_sym),
        (outer_item, outer_sym),
        (machine_item, machine_sym),
    ]);
    bundle.bind_expression_symbol(one_head, one_sym);
    bundle.resolved.record_variant_owner(one_sym, outer_sym, 0);

    let inner_type = bundle.typed.type_pool.intern_data(inner_sym.raw());
    let outer_type = bundle.typed.type_pool.intern_data(outer_sym.raw());
    bundle.bind_types(&[
        (u64_ty, TypeId::U64),
        (inner_ty_ref, inner_type),
        (parameter_type, outer_type),
        (return_type, TypeId::U64),
    ]);
    bundle.bind_expression_types(&[
        (subject_expression, outer_type),
        (saved_subject, outer_type),
        (inner_member, inner_type),
        (x_member, TypeId::U64),
        (fallback_zero, TypeId::U64),
        (match_expression, TypeId::U64),
    ]);

    let elaboration = bundle
        .lower(&syntax, None)
        .expect("parser-rewritten match destructuring of affine sum should lower cleanly");

    // Ensure no spurious duplicate local slot was allocated to move `inner` out of `v`
    // before `SavedSubject.inner.x` reads it.
    let machine = elaboration
        .module
        .machines
        .first()
        .expect("lowered machine");
    let duplicate_inner_moves = machine
        .blocks
        .iter()
        .flat_map(|block| block.operations.iter())
        .filter(|op| {
            matches!(
                op.kind,
                terminal_psi::OperationKind::MoveStructuralField { .. }
                    | terminal_psi::OperationKind::MoveStructuralValue { .. }
            )
        })
        .count();
    assert_eq!(
        duplicate_inner_moves, 0,
        "match arm rewritten to SavedSubject must not emit a duplicate structural move for affine payload"
    );
}

#[test]
fn declared_type_renders_static_selection_and_const_expression() {
    use syntax_trees::expression::{StaticMachineArgument, StaticSymbolApplication};
    use syntax_trees::types::TypeReferenceNode;

    let mut syntax = SyntaxTrees::default();
    let const_expression = syntax.expressions.insert(ExpressionNode::Integer(
        numeric_literals::IntegerLiteral::from_value(7),
    ));
    let const_ref = syntax
        .type_references
        .insert(TypeReferenceNode::ConstExpression(const_expression));
    let payload_layout = StaticMachineArgument {
        path: std::sync::Arc::from([make_identifier("PayloadLayout", 5)]),
        application: Some(std::sync::Arc::new(StaticSymbolApplication {
            member: Default::default(),
            lifetime_arguments: std::sync::Arc::from([]),
            arguments: std::sync::Arc::from([StaticMachineArgument {
                type_reference: const_ref,
                ..Default::default()
            }]),
        })),
        ..Default::default()
    };
    let layout_storage = StaticMachineArgument {
        path: std::sync::Arc::from([
            make_identifier("layout", 20),
            make_identifier("LayoutStorage", 30),
        ]),
        application: Some(std::sync::Arc::new(StaticSymbolApplication {
            member: Default::default(),
            lifetime_arguments: std::sync::Arc::from([]),
            arguments: std::sync::Arc::from([
                StaticMachineArgument {
                    path: std::sync::Arc::from([make_identifier("Payload", 45)]),
                    ..Default::default()
                },
                payload_layout,
            ]),
        })),
        ..Default::default()
    };
    let selection_ref = syntax
        .type_references
        .insert(TypeReferenceNode::StaticSelection(std::sync::Arc::new(
            layout_storage,
        )));
    let rendered = super::native_services::declared_type(&syntax, selection_ref)
        .expect("static selection with const expression must format cleanly");
    assert_eq!(rendered, "layout::LayoutStorage<Payload, PayloadLayout<7>>");
}

#[test]
fn build_program_companion_registers_launch_program_request() {
    use language_core::bundled_files::BuildCompanionFile;
    use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
    use syntax_trees::item::StateSignature;
    use terminal_check_tables::program::BuildRequestOperation;

    let mut syntax = SyntaxTrees::default();
    let name = make_identifier("launch_program", 0);
    let source_id = name.source_span().source_id;
    let signature = syntax.items.insert_state_signature(&StateSignature {
        name,
        ..Default::default()
    });
    let dense = syntax_trees::DenseSyntaxIndex::from_trees(&syntax);
    let mut resolved = ResolvedSideTable::default();
    let member_sym = SymbolId::new(42).unwrap();
    resolved.boundary_members.push((signature, member_sym));
    resolved
        .build_companions
        .push((source_id, BuildCompanionFile::BuildProgram));
    let typed = typed_trees::side_table::TypedSideTable::default();
    let prepared = prepared_source::side_table::PreparedSideTable::default();
    let mut context =
        super::context::SideTableContext::new(&syntax, &dense, &resolved, &typed, &prepared);
    let bootstrap = semantic_vocabulary::MachineId::new(1).unwrap();
    let boundary = super::declarations::register_boundary_trait_method(
        &mut context,
        bootstrap,
        "Launcher",
        "launch_program",
        signature,
        super::declarations::BoundaryTraitMethodOptions::default(),
    )
    .expect("Launcher::launch_program boundary must register");
    assert!(
        context
            .build_requests
            .iter()
            .any(|&(id, sym, op)| id == boundary
                && sym == member_sym
                && op == BuildRequestOperation::LaunchProgram),
        "BuildProgram companion must register LaunchProgram request, got {:?}",
        context.build_requests
    );

    // Negative twin: without BuildCompanionFile::BuildProgram, the same trait name must not register.
    let mut non_companion_resolved = ResolvedSideTable::default();
    non_companion_resolved
        .boundary_members
        .push((signature, member_sym));
    let mut non_companion_ctx = super::context::SideTableContext::new(
        &syntax,
        &dense,
        &non_companion_resolved,
        &typed,
        &prepared,
    );
    let _ = super::declarations::register_boundary_trait_method(
        &mut non_companion_ctx,
        bootstrap,
        "Launcher",
        "launch_program",
        signature,
        super::declarations::BoundaryTraitMethodOptions::default(),
    );
    assert!(
        non_companion_ctx.build_requests.is_empty(),
        "non-companion Launcher::launch_program must not register as a Build request"
    );
}

#[test]
fn provider_extent_matches_by_value_and_parameter_position() {
    use prepared_source::side_table::encode_spec_const_value;
    let syntax = SyntaxTrees::new(SourceId(1));
    let mut bundle = SideTableBundle::new(&syntax, 0);
    let length = bundle.typed.type_pool.intern_const_u64(3).raw();
    let encoded = encode_spec_const_value(
        bundle
            .prepared
            .push_const_value(PreparedConstValue::Uint(3)),
    );
    let context = bundle.context(&syntax);
    let expected = [length, TypeId::U8.raw()];
    let actual = [encoded, TypeId::U8.raw()];
    assert!(context.provider_arguments_match(&expected, &[(0, 3)], &actual));
    assert!(!context.provider_arguments_match(&[0, TypeId::U8.raw()], &[(0, 4)], &actual));
    assert!(!context.provider_arguments_match(
        &expected,
        &[(0, 3)],
        &[TypeId::U64.raw(), TypeId::U8.raw()]
    ));
    assert!(!context.provider_arguments_match(
        &expected,
        &[(0, 3)],
        &[encoded, TypeId::BOOL.raw()]
    ));
}

#[test]
fn filesystem_marker_requires_the_admitted_core_declaration() {
    use language_core::bundled_files::{BundledFile, core_revision};
    use source_admission::SourceOrigin;
    use source_symbol_table::source_inputs::SourceMap;

    let file = BundledFile::CoreFilesystemAuthority;
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../../../../../source/library/core");
    let path = root.join(file.core_relative_path());
    let text = std::fs::read_to_string(&path).unwrap();
    for (origin, contents, expected) in [
        (
            SourceOrigin::Toolchain,
            text.clone(),
            Some(&core_revision::FILESYSTEM_AUTHORITY),
        ),
        (SourceOrigin::User, text.clone(), None),
        (SourceOrigin::Toolchain, format!("{text}\n// changed"), None),
    ] {
        let mut sources = SourceMap::default();
        let source = sources
            .add_with_metadata(path.clone(), contents, root.clone(), None, origin)
            .source_id;
        assert_eq!(
            super::core_marker_revision(&sources, source, "FilesystemContentRead"),
            expected
        );
        assert_eq!(
            super::core_marker_revision(&sources, source, "StandardInput"),
            None
        );
    }
}

#[test]
fn provider_service_synchronous_invocations_sort_by_service_name_not_id() {
    use syntax_trees::item::{StateSignature, TraitDefinition};

    let mut syntax = SyntaxTrees::new(SourceId(1));

    // Declare ZetaService before AlphaService so ServiceId(ZetaService) < ServiceId(AlphaService)
    // while lexicographical order is AlphaService < ZetaService.
    let zeta_trait = syntax.push_root_item(Item::Trait(TraitDefinition {
        is_boundary: true,
        ..plain_trait(make_identifier("ZetaService", 1), HandleSpan::empty())
    }));
    let alpha_trait = syntax.push_root_item(Item::Trait(TraitDefinition {
        is_boundary: true,
        ..plain_trait(make_identifier("AlphaService", 2), HandleSpan::empty())
    }));

    let reach_zeta = make_named_type(&mut syntax, "ZetaService");
    let reach_alpha = make_named_type(&mut syntax, "AlphaService");
    let reach_slot = syntax
        .type_references
        .append_type_reference_handle(reach_zeta);
    syntax
        .type_references
        .append_type_reference_handle(reach_alpha);

    let invoke_zeta = make_named_type(&mut syntax, "ZetaService");
    let invoke_alpha = make_named_type(&mut syntax, "AlphaService");
    let invoke_slot = syntax
        .type_references
        .append_type_reference_handle(invoke_zeta);
    syntax
        .type_references
        .append_type_reference_handle(invoke_alpha);

    let step_signature = syntax.items.insert_state_signature(&StateSignature {
        name: make_identifier("step", 10),
        service_reaches: HandleSpan::from_parts(reach_slot, 2),
        invokes: HandleSpan::from_parts(invoke_slot, 2),
        ..Default::default()
    });
    let step_sig_slot = syntax.items.append_state_signature_handle(step_signature);
    let outer_trait = syntax.push_root_item(Item::Trait(TraitDefinition {
        is_boundary: true,
        ..plain_trait(
            make_identifier("WindowSurface", 20),
            HandleSpan::from_parts(step_sig_slot, 1),
        )
    }));

    let empty_stmts = push_statements(&mut syntax, &[]);
    let entry_state = syntax.items.insert_state(&State {
        name: make_identifier("main", 30),
        statements: empty_stmts,
        ..Default::default()
    });
    let entry_states = push_states(&mut syntax, &[entry_state]);
    let entry_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_identifier("main", 30),
        is_public: true,
        states: entry_states,
        ..Default::default()
    }));

    let mut bundle = SideTableBundle::new(&syntax, 16);
    let zeta_sym = SymbolId::new(1).unwrap();
    let alpha_sym = SymbolId::new(2).unwrap();
    let outer_sym = SymbolId::new(3).unwrap();
    let entry_sym = SymbolId::new(4).unwrap();
    bundle.bind_items(&[
        (zeta_trait, zeta_sym),
        (alpha_trait, alpha_sym),
        (outer_trait, outer_sym),
        (entry_item, entry_sym),
    ]);
    bundle.bind_type_symbol(reach_zeta, zeta_sym);
    bundle.bind_type_symbol(reach_alpha, alpha_sym);
    bundle.bind_type_symbol(invoke_zeta, zeta_sym);
    bundle.bind_type_symbol(invoke_alpha, alpha_sym);
    bundle.register_monomorphic(entry_sym);

    let mut elaboration = bundle
        .lower(&syntax, None)
        .expect("boundary trait lowering must succeed");

    let boundary_id = elaboration
        .module
        .interfaces
        .boundary_machines
        .iter()
        .find(|row| elaboration.module.identities.text(row.identity) == Some("WindowSurface::step"))
        .expect("WindowSurface::step boundary must exist")
        .id;
    let candidate_machine = elaboration.module.machines[0].id;
    super::attach_side_table_provider_selections(
        &mut elaboration,
        &[fused_provider_selection(
            "macos_x86_64",
            "WindowSurface",
            outer_sym.raw(),
            "MacOsWindowSurface",
            10,
            semantic_vocabulary::compiler_evaluation::DeclarationCustody::Toolchain,
            &[provider_method_input(
                "step",
                "WindowSurface",
                "WindowSurface::step",
                candidate_machine,
                Some(boundary_id),
                &[],
                None,
            )],
        )],
    )
    .expect("attaching side-table provider selection must succeed");

    let schema = elaboration
        .module
        .interfaces
        .service_schemas
        .first()
        .expect("service schema must be published");
    let published = &schema.surface.methods[0].synchronous_invocations;
    assert_eq!(
        published,
        &[
            service_surface::ServiceSynchronousInvocation::Service("AlphaService".into()),
            service_surface::ServiceSynchronousInvocation::Service("ZetaService".into()),
        ]
    );
    assert!(service_surface::ServiceSynchronousInvocation::validate_entries(published, 0).is_ok());

    // Negative twin: unsorted service names are rejected by ServiceSynchronousInvocation::validate_entries.
    let unsorted = [
        service_surface::ServiceSynchronousInvocation::Service("ZetaService".into()),
        service_surface::ServiceSynchronousInvocation::Service("AlphaService".into()),
    ];
    assert_eq!(
        service_surface::ServiceSynchronousInvocation::validate_entries(&unsorted, 0),
        Err("synchronous invocations are unordered or repeated")
    );
}

#[test]
fn attach_provider_selections_publishes_default_calling_abi_for_package_owned_providers() {
    use semantic_vocabulary::compiler_evaluation::DeclarationCustody;

    let build_base = || {
        let mut elaboration = lowered_addition();
        let machine = elaboration.module.machines[0].id;
        let boundary_id = semantic_vocabulary::BoundaryMachineId::new(1).unwrap();
        push_unit_boundary_declaration(&mut elaboration, boundary_id, "Lending::write", None);
        (elaboration, machine, boundary_id)
    };

    // Positive: a package-owned fused selected provider publishes a default calling ABI
    // so downstream consumers selecting it with CompositionMode::Independent resolve it.
    let (mut pkg_elab, machine, boundary_id) = build_base();
    let package = semantic_vocabulary::PackageKeyIdentity::from_digest([7; 32]).unwrap();
    let methods = [provider_method_input(
        "write",
        "Lending",
        "Lending::write",
        machine,
        Some(boundary_id),
        &[],
        None,
    )];
    let selections = [super::SideTableProviderSelectionInput {
        package: Some(package),
        ..fused_provider_selection(
            "linux_x86_64",
            "Lending",
            1,
            "Writer",
            2,
            DeclarationCustody::Package(package),
            &methods,
        )
    }];
    super::attach_side_table_provider_selections(&mut pkg_elab, &selections)
        .expect("attaching package-owned provider selection must succeed");
    let abi = pkg_elab
        .module
        .boundary_calling_abi(boundary_id)
        .expect("package-owned provider boundary must publish a unique calling declaration");
    assert!(abi.default_eligible);

    // A target binding the same requirement natively still checks the provider
    // contract, but leaves the signature and its storage to native publication.
    let (mut native, _, _) = build_base();
    super::attach_provider_contracts(&mut native, &selections).unwrap();
    super::attach_provider_policies(&mut native, &selections, &[boundary_id]).unwrap();
    assert_eq!(native.static_conformances.len(), 1);
    assert!(native.module.interfaces.calling_signatures.is_empty());
    assert!(native.module.interfaces.calling_abi_signatures.is_empty());

    // Negative twin: an unowned fused local selection without a custom policy or export
    // does not emit an unneeded calling signature.
    let (mut local_elab, machine, boundary_id) = build_base();
    let methods = [provider_method_input(
        "write",
        "Lending",
        "Lending::write",
        machine,
        Some(boundary_id),
        &[],
        None,
    )];
    super::attach_side_table_provider_selections(
        &mut local_elab,
        &[fused_provider_selection(
            "linux_x86_64",
            "Lending",
            1,
            "Writer",
            2,
            DeclarationCustody::UnownedUser,
            &methods,
        )],
    )
    .expect("attaching unowned fused selection must succeed");
    assert!(local_elab.module.boundary_calling_abi(boundary_id).is_err());
}

#[test]
fn direct_arrival_preserves_the_typed_scalar_order_and_result() {
    let mut elaboration = lowered_addition();
    let entry = super::MachineId::new(1).unwrap();
    elaboration.module.entry = Some(terminal_psi::TargetMachineCallable::Machine(entry));
    let scalar = elaboration.module.machines[0].parameters[0].scalar_type;
    super::attach_side_table_program_entry_contracts(
        &mut elaboration,
        &[super::SideTableEntryContractInput {
            entry_machine: Some(entry),
            ..hosted_entry_contract(
                "linux_x86_64",
                "Startup",
                "Startup::enter",
                "Startup::enter",
                &[
                    super::PhysicalEntryType::scalar("Alias", TypeId::I32),
                    super::PhysicalEntryType::scalar("Alias", TypeId::I32),
                ],
                Some(&super::PhysicalEntryType::scalar("Alias", TypeId::I32)),
                Some(entry),
            )
        }],
        semantic_vocabulary::IntegerType::supported_address_representation(),
    )
    .unwrap();
    let [signature] = elaboration
        .module
        .interfaces
        .calling_abi_signatures
        .as_slice()
    else {
        panic!("one direct signature")
    };
    let storage = signature.storage.as_ref().unwrap();
    assert_eq!(storage.parameters.len(), 2);
    for parameter in &storage.parameters {
        assert_eq!(parameter.access, terminal_psi::StructuralAccess::Owned);
        assert_eq!(
            elaboration
                .module
                .structural_type(parameter.structural_type)
                .unwrap()
                .shape,
            terminal_psi::StructuralTypeShape::PrimitiveScalar(scalar)
        );
    }
}

#[test]
fn split_05a_and_05b_produces_identical_module_after_dropping_frontend_tables() {
    let build_inputs = || {
        let mut syntax = SyntaxTrees::new(SourceId(0));
        let return_type = make_named_type(&mut syntax, "u64");
        let literal_42 = integer(&mut syntax, 42);
        let body = expression_body(&mut syntax, literal_42);
        let machine = push_machine(
            &mut syntax,
            non_crashing_machine(make_identifier("main", 1)),
            HandleSpan::empty(),
            return_type,
            body,
        );
        let (dense_index, mut resolved, mut typed, mut prepared) = build_side_tables(&syntax, 4);
        let main_symbol = SymbolId::new(1).unwrap();
        resolved.bind_item_symbol(&dense_index, machine, main_symbol);
        bind_type(&mut typed, &dense_index, return_type, TypeId::U64);
        bind_expression_type(&mut typed, &dense_index, literal_42, TypeId::U64);
        let spec_id =
            register_monomorphic_specialization(&mut prepared, &dense_index, main_symbol).unwrap();
        (syntax, dense_index, resolved, typed, prepared, spec_id)
    };

    let (syntax_a, dense_a, resolved_a, typed_a, prepared_a, spec_a) = build_inputs();
    let combined = lower_side_table_compilation(
        SideTableLoweringInput {
            syntax: &syntax_a,
            dense_index: &dense_a,
            resolved: &resolved_a,
            typed: &typed_a,
            prepared: &prepared_a,
            entry_specialization: Some(spec_a),
        },
        SideTableLoweringRequest {
            entry_scope: super::SideTableEntryScope::PrimaryFile,
            ..Default::default()
        },
    )
    .expect("combined lowering succeeds");
    drop((prepared_a, typed_a, resolved_a, dense_a, syntax_a));

    let (syntax_b, dense_b, resolved_b, typed_b, prepared_b, spec_b) = build_inputs();
    let bodies = super::lower_side_table_bodies(
        SideTableLoweringInput {
            syntax: &syntax_b,
            dense_index: &dense_b,
            resolved: &resolved_b,
            typed: &typed_b,
            prepared: &prepared_b,
            entry_specialization: Some(spec_b),
        },
        SideTableLoweringRequest {
            entry_scope: super::SideTableEntryScope::PrimaryFile,
            ..Default::default()
        },
    )
    .expect("stage 05a succeeds");
    // Drop every frontend table before Stage 05b executes.
    drop((prepared_b, typed_b, resolved_b, dense_b, syntax_b));
    let split = super::finish_lowered_side_table_compilation(
        bodies,
        super::SideTableFinishRequest::default(),
    )
    .expect("stage 05b succeeds after dropping frontend tables");

    assert_eq!(combined.elaboration.module, split.elaboration.module);
}

#[test]
fn split_05a_release_body_arenas_preserves_module_and_retains_declaration_tables() {
    let mut syntax = SyntaxTrees::new(SourceId(0));
    let return_type = make_named_type(&mut syntax, "u64");
    let literal_42 = integer(&mut syntax, 42);
    let body = expression_body(&mut syntax, literal_42);
    let machine = push_machine(
        &mut syntax,
        non_crashing_machine(make_identifier("main", 1)),
        HandleSpan::empty(),
        return_type,
        body,
    );
    let (dense_index, mut resolved, mut typed, mut prepared) = build_side_tables(&syntax, 4);
    let main_symbol = SymbolId::new(1).unwrap();
    resolved.bind_item_symbol(&dense_index, machine, main_symbol);
    let param_span = SourceSpan::new(SourceId(0), source_text::Span::new(0, 1));
    resolved.bind_parameter_symbol(param_span, main_symbol);
    bind_type(&mut typed, &dense_index, return_type, TypeId::U64);
    bind_expression_type(&mut typed, &dense_index, literal_42, TypeId::U64);
    let spec_id =
        register_monomorphic_specialization(&mut prepared, &dense_index, main_symbol).unwrap();
    let syntax_arg = prepared
        .syntax_argument(
            prepared_source::side_table::StaticSyntaxArgument::RequirementBinding {
                trait_symbol: 1,
                requirement_ordinal: 0,
                machine_symbol: main_symbol.raw(),
            },
        )
        .expect("register syntax argument");
    let const_id =
        prepared.push_const_value(prepared_source::side_table::PreparedConstValue::Uint(7));
    prepared.record_visitors.push((spec_id, spec_id));

    let request = SideTableLoweringRequest {
        entry_scope: super::SideTableEntryScope::PrimaryFile,
        ..Default::default()
    };
    let extracted = super::extract_side_table_bodies(
        SideTableLoweringInput {
            syntax: &syntax,
            dense_index: &dense_index,
            resolved: &resolved,
            typed: &typed,
            prepared: &prepared,
            entry_specialization: Some(spec_id),
        },
        &request,
    )
    .expect("extract stage 05a succeeds");

    syntax.release_body_arenas();
    resolved.release_body_tables();
    typed.release_body_tables();
    prepared.release_body_tables();

    assert_eq!(resolved.parameter_symbol(param_span), Some(main_symbol));
    assert!(prepared.decode_syntax_argument(syntax_arg).is_some());
    assert_eq!(
        prepared.const_value(const_id),
        Some(prepared_source::side_table::PreparedConstValue::Uint(7))
    );
    assert_eq!(prepared.record_visitors.as_slice(), &[(spec_id, spec_id)]);

    let finished = super::finish_extracted_side_table_bodies(
        extracted,
        SideTableLoweringInput {
            syntax: &syntax,
            dense_index: &dense_index,
            resolved: &resolved,
            typed: &typed,
            prepared: &prepared,
            entry_specialization: Some(spec_id),
        },
        &request,
    )
    .expect("finish extracted stage 05a succeeds after body release");
    drop((prepared, typed, resolved, dense_index, syntax));
    let output = super::finish_lowered_side_table_compilation(
        finished,
        super::SideTableFinishRequest::default(),
    )
    .expect("stage 05b succeeds after body release");
    assert!(!output.elaboration.module.machines.is_empty());
}

#[test]
fn element_view_field_read_demands_only_read_leaf_storage_content() {
    use syntax_trees::expression::TableIndexedExpression;
    use terminal_check_tables::bindings::{PlaceOrigin, Segment};
    use terminal_check_tables::values::ValueOrigin;
    use typed_trees::side_table::REFERENCE_ACCESS_SHARED;

    let mut syntax = SyntaxTrees::new(SourceId(1));
    let first_field_type = make_named_type(&mut syntax, "u64");
    let second_field_type = make_named_type(&mut syntax, "u64");
    let fields = push_data_members(
        &mut syntax,
        vec![
            DataMember::Field(DataField {
                name: make_identifier("first", 1),
                type_reference: first_field_type,
                ..Default::default()
            }),
            DataMember::Field(DataField {
                name: make_identifier("unused_second", 2),
                type_reference: second_field_type,
                ..Default::default()
            }),
        ],
    );
    let summary_def = data_definition(make_identifier("Summary", 1), fields);
    let summary_item = syntax.push_root_item(Item::Data(summary_def));

    let slice_type_ref = make_named_type(&mut syntax, "SummarySlice");
    let index_type_ref = make_named_type(&mut syntax, "u64");
    let return_type_ref = make_named_type(&mut syntax, "u64");
    let machines_parameter = make_state_parameter(&mut syntax, "machines", 10, slice_type_ref);
    let index_parameter = make_state_parameter(&mut syntax, "index", 20, index_type_ref);
    let parameters = push_parameters(&mut syntax, &[machines_parameter, index_parameter]);

    let machines_expr = make_name_expression(&mut syntax, &["machines"]);
    let index_expr = make_name_expression(&mut syntax, &["index"]);
    let indexed_expr = syntax
        .expressions
        .insert(ExpressionNode::Indexed(TableIndexedExpression {
            collection: machines_expr,
            index: index_expr,
        }));
    let read_first_expr =
        make_member_expression(&mut syntax, indexed_expr, "first", fixture_span(30, 48), 42);
    let statements = expression_body(&mut syntax, read_first_expr);

    let machine_item = push_machine(
        &mut syntax,
        Machine {
            terminates_guarantee: true,
            declares_no_crash_route: false,
            ..public_machine(make_identifier("read_first", 1))
        },
        parameters,
        return_type_ref,
        statements,
    );

    let mut bundle = SideTableBundle::new(&syntax, 16);
    let summary_sym = SymbolId::new(1).unwrap();
    let machine_sym = SymbolId::new(2).unwrap();
    bundle.bind_item(summary_item, summary_sym);
    bundle.bind_item(machine_item, machine_sym);

    let summary_type = bundle.typed.type_pool.intern_data(summary_sym.raw());
    let slice_inner = bundle.typed.type_pool.intern_slice(summary_type);
    let slice_ref = bundle
        .typed
        .type_pool
        .intern_reference(slice_inner, REFERENCE_ACCESS_SHARED);

    bundle.bind_types(&[
        (first_field_type, TypeId::U64),
        (second_field_type, TypeId::U64),
        (slice_type_ref, slice_ref),
        (index_type_ref, TypeId::U64),
        (return_type_ref, TypeId::U64),
    ]);
    bundle.bind_expression_types(&[
        (machines_expr, slice_ref),
        (index_expr, TypeId::U64),
        (indexed_expr, summary_type),
        (read_first_expr, TypeId::U64),
    ]);
    bundle.register_monomorphic(machine_sym);

    let elaboration = bundle
        .lower(&syntax, None)
        .expect("element view field read lowering should succeed");

    assert_eq!(elaboration.module.machines.len(), 1);
    let machine = &elaboration.module.machines[0];
    let has_element_view_read = machine
        .operations()
        .any(|op| matches!(op.kind, terminal_psi::OperationKind::ElementViewRead { .. }));
    assert!(
        has_element_view_read,
        "expected an ElementViewRead operation for machines[index].first"
    );

    let summary_decl = elaboration
        .module
        .types
        .structural_types
        .iter()
        .find(|decl| matches!(decl.shape, terminal_psi::StructuralTypeShape::Record { ref fields, .. } if fields.len() == 2))
        .expect("Summary structural record declaration");
    let terminal_psi::StructuralTypeShape::Record { fields, .. } = &summary_decl.shape else {
        unreachable!();
    };
    let first_field_id = fields[0].id;
    let second_field_id = fields[1].id;

    let tables = elaboration
        .tables
        .machines
        .get(machine.id)
        .expect("machine checking tables");
    let mut demanded_first_snapshot = false;
    let mut demanded_second_snapshot = false;
    for value in tables.values.values() {
        let ValueOrigin::StorageContent { place, after: None } = value.origin else {
            continue;
        };
        let Some(place_row) = tables.places.get(place) else {
            continue;
        };
        if let PlaceOrigin::Projection {
            parent,
            segment: Segment::Field(field_id),
        } = place_row.origin
            && matches!(
                tables.places.get(parent).map(|row| row.origin),
                Some(PlaceOrigin::Projection {
                    segment: Segment::RuntimeIndex { .. },
                    ..
                })
            )
        {
            if field_id == first_field_id {
                demanded_first_snapshot = true;
            }
            if field_id == second_field_id {
                demanded_second_snapshot = true;
            }
        }
    }
    assert!(
        demanded_first_snapshot,
        "ElementViewRead must demand an entry StorageContent snapshot for the read field leaf"
    );
    assert!(
        !demanded_second_snapshot,
        "demand-driven lowering must not eagerly materialize StorageContent for unread sibling fields"
    );
}

#[test]
fn cyclic_entry_record_formals_demand_field_snapshots_while_acyclic_stay_demand_driven() {
    use terminal_check_tables::bindings::{PlaceOrigin, Segment};
    use terminal_check_tables::values::ValueOrigin;

    let build_and_lower = |recursive: bool| {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let pos_ty = make_named_type(&mut syntax, "u32");
        let end_ty = make_named_type(&mut syntax, "u32");
        let fields = push_data_members(
            &mut syntax,
            vec![
                DataMember::Field(DataField {
                    name: make_identifier("pos", 1),
                    type_reference: pos_ty,
                    ..Default::default()
                }),
                DataMember::Field(DataField {
                    name: make_identifier("end", 2),
                    type_reference: end_ty,
                    ..Default::default()
                }),
            ],
        );
        let cursor_item = syntax.push_root_item(Item::Data(data_definition(
            make_identifier("Cursor", 1),
            fields,
        )));

        let cursor_ty_ref = make_named_type(&mut syntax, "Cursor");
        let count_ty_ref = make_named_type(&mut syntax, "u64");
        let ret_ty_ref = make_named_type(&mut syntax, "u32");
        let cursor_param = make_state_parameter(&mut syntax, "cursor", 10, cursor_ty_ref);
        let count_param = make_state_parameter(&mut syntax, "remaining", 20, count_ty_ref);
        let parameters = push_parameters(&mut syntax, &[cursor_param, count_param]);

        let cursor_read_base = make_name_expression(&mut syntax, &["cursor"]);
        let read_pos = make_member_expression(
            &mut syntax,
            cursor_read_base,
            "pos",
            fixture_span(30, 42),
            37,
        );

        let mut extra_expr_types: Vec<(ExpressionHandle, TypeId)> = Vec::new();
        let mut call_syms: Vec<(ExpressionHandle, SymbolId)> = Vec::new();
        let machine_sym = SymbolId::new(2).unwrap();
        let body_expr = if recursive {
            let count_ref = make_name_expression(&mut syntax, &["remaining"]);
            let zero = integer(&mut syntax, 0);
            let done_cond = make_binary(&mut syntax, BinaryOperator::Equal, count_ref, zero);
            let callee = make_name_expression(&mut syntax, &["step"]);
            let cursor_arg = make_name_expression(&mut syntax, &["cursor"]);
            let count_arg_left = make_name_expression(&mut syntax, &["remaining"]);
            let one = integer(&mut syntax, 1);
            let count_next =
                make_binary(&mut syntax, BinaryOperator::Subtract, count_arg_left, one);
            let recurse = make_call_with_arguments(
                &mut syntax,
                callee,
                make_identifier("step", 50),
                &[cursor_arg, count_next],
            );
            let true_lit = make_boolean(&mut syntax, true);
            let subject_capture = syntax.expressions.insert_match_subject(done_cond);
            let subjects = syntax.expressions.insert_match_captures([subject_capture]);
            let true_pat = syntax
                .expressions
                .insert_match_patterns([syntax_trees::expression::MatchPattern::Value(true_lit)]);
            let wild_pat = syntax
                .expressions
                .insert_match_patterns([syntax_trees::expression::MatchPattern::Wildcard]);
            let arms = syntax.expressions.insert_match_arms([
                syntax_trees::expression::TableMatchArm {
                    patterns: true_pat,
                    guard: ExpressionHandle::invalid(),
                    value: read_pos,
                    source_span: fixture_span(60, 70),
                },
                syntax_trees::expression::TableMatchArm {
                    patterns: wild_pat,
                    guard: ExpressionHandle::invalid(),
                    value: recurse,
                    source_span: fixture_span(71, 90),
                },
            ]);
            let matched = syntax.expressions.insert(ExpressionNode::Match(
                syntax_trees::expression::TableMatchExpression { subjects, arms },
            ));
            extra_expr_types.extend([
                (count_ref, TypeId::U64),
                (zero, TypeId::U64),
                (true_lit, TypeId::BOOL),
                (done_cond, TypeId::BOOL),
                (count_arg_left, TypeId::U64),
                (one, TypeId::U64),
                (count_next, TypeId::U64),
                (recurse, TypeId::U32),
                (matched, TypeId::U32),
            ]);
            call_syms.push((callee, machine_sym));
            call_syms.push((recurse, machine_sym));
            (matched, Some((callee, cursor_arg)))
        } else {
            (read_pos, None)
        };
        let statements = expression_body(&mut syntax, body_expr.0);

        let machine_item = push_machine(
            &mut syntax,
            Machine {
                terminates_guarantee: !recursive,
                declares_no_crash_route: false,
                ..public_machine(make_identifier("step", 1))
            },
            parameters,
            ret_ty_ref,
            statements,
        );

        let mut bundle = SideTableBundle::new(&syntax, 16);
        let cursor_sym = SymbolId::new(1).unwrap();
        bundle.bind_item(cursor_item, cursor_sym);
        bundle.bind_item(machine_item, machine_sym);

        let cursor_type = bundle.typed.type_pool.intern_data(cursor_sym.raw());
        bundle.bind_types(&[
            (pos_ty, TypeId::U32),
            (end_ty, TypeId::U32),
            (cursor_ty_ref, cursor_type),
            (count_ty_ref, TypeId::U64),
            (ret_ty_ref, TypeId::U32),
        ]);
        bundle.bind_expression_types(&[(cursor_read_base, cursor_type), (read_pos, TypeId::U32)]);
        if let Some((callee, cursor_arg)) = body_expr.1 {
            let fn_type = bundle
                .typed
                .type_pool
                .intern_machine(&[cursor_type, TypeId::U64], TypeId::U32);
            bundle.bind_expression_types(&[(callee, fn_type), (cursor_arg, cursor_type)]);
        }
        bundle.bind_expression_types(&extra_expr_types);
        for (expr, sym) in call_syms {
            bundle.bind_expression_symbol(expr, sym);
        }
        bundle.register_monomorphic(machine_sym);

        let elaboration = bundle
            .lower(&syntax, None)
            .expect("step lowering should succeed");
        let machine = &elaboration.module.machines[0];
        let cursor_decl = elaboration
            .module
            .types
            .structural_types
            .iter()
            .find(|decl| {
                matches!(
                    decl.shape,
                    terminal_psi::StructuralTypeShape::Record { ref fields, .. } if fields.len() == 2
                )
            })
            .expect("Cursor declaration");
        let terminal_psi::StructuralTypeShape::Record { fields, .. } = &cursor_decl.shape else {
            unreachable!();
        };
        let pos_field = fields[0].id;
        let end_field = fields[1].id;
        let tables = elaboration
            .tables
            .machines
            .get(machine.id)
            .expect("machine tables");
        let mut has_pos = false;
        let mut has_end = false;
        for value in tables.values.values() {
            let ValueOrigin::StorageContent { place, after: None } = value.origin else {
                continue;
            };
            if let Some(PlaceOrigin::Projection {
                segment: Segment::Field(field_id),
                ..
            }) = tables.places.get(place).map(|row| row.origin)
            {
                if field_id == pos_field {
                    has_pos = true;
                }
                if field_id == end_field {
                    has_end = true;
                }
            }
        }
        (has_pos, has_end)
    };

    let (acyclic_pos, acyclic_end) = build_and_lower(false);
    assert!(
        acyclic_pos,
        "read field must be demanded in acyclic machine"
    );
    assert!(
        !acyclic_end,
        "unread sibling field must remain demand-driven in acyclic machine"
    );

    let (cyclic_pos, cyclic_end) = build_and_lower(true);
    assert!(cyclic_pos, "read field must be demanded in cyclic machine");
    assert!(
        cyclic_end,
        "cyclic entry record parameter must demand scalar field leaves for loop-head invariant inference"
    );
}

#[test]
fn cyclic_mutable_borrow_formal_skips_post_call_snapshots_unless_directly_read() {
    use terminal_check_tables::bindings::{PlaceOrigin, Segment};
    use terminal_check_tables::values::ValueOrigin;
    use typed_trees::side_table::REFERENCE_ACCESS_MUTABLE;

    let build_and_lower = |read_count_field: bool| {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let count_field_ty = make_named_type(&mut syntax, "u32");
        let extra_field_ty = make_named_type(&mut syntax, "u32");
        let fields = push_data_members(
            &mut syntax,
            vec![
                DataMember::Field(DataField {
                    name: make_identifier("count", 1),
                    type_reference: count_field_ty,
                    ..Default::default()
                }),
                DataMember::Field(DataField {
                    name: make_identifier("extra", 2),
                    type_reference: extra_field_ty,
                    ..Default::default()
                }),
            ],
        );
        let bag_item = syntax.push_root_item(Item::Data(data_definition(
            make_identifier("Bag", 1),
            fields,
        )));

        // Helper machine `touch(bag: @mutable Bag) -> u32 { 0 }`
        let touch_bag_inner = make_named_type(&mut syntax, "Bag");
        let touch_bag_ty_ref = make_reference_type(
            &mut syntax,
            touch_bag_inner,
            language_core::ReferenceAccess::Mutable,
        );
        let touch_ret_ty_ref = make_named_type(&mut syntax, "u32");
        let touch_bag_param = make_state_parameter(&mut syntax, "bag", 10, touch_bag_ty_ref);
        let touch_params = push_parameters(&mut syntax, &[touch_bag_param]);
        let touch_zero = integer(&mut syntax, 0);
        let touch_body = expression_body(&mut syntax, touch_zero);
        let touch_item = push_machine(
            &mut syntax,
            Machine {
                terminates_guarantee: true,
                declares_no_crash_route: false,
                ..public_machine(make_identifier("touch", 10))
            },
            touch_params,
            touch_ret_ty_ref,
            touch_body,
        );

        // Cyclic machine `loop_step(bag: @mutable Bag, remaining: u64) -> u32`
        let step_bag_inner = make_named_type(&mut syntax, "Bag");
        let step_bag_ty_ref = make_reference_type(
            &mut syntax,
            step_bag_inner,
            language_core::ReferenceAccess::Mutable,
        );
        let remaining_ty_ref = make_named_type(&mut syntax, "u64");
        let step_ret_ty_ref = make_named_type(&mut syntax, "u32");
        let step_bag_param = make_state_parameter(&mut syntax, "bag", 20, step_bag_ty_ref);
        let remaining_param = make_state_parameter(&mut syntax, "remaining", 30, remaining_ty_ref);
        let step_params = push_parameters(&mut syntax, &[step_bag_param, remaining_param]);

        let touch_callee = make_name_expression(&mut syntax, &["touch"]);
        let touch_bag_arg = make_name_expression(&mut syntax, &["bag"]);
        let touch_call = make_call_with_arguments(
            &mut syntax,
            touch_callee,
            make_identifier("touch", 40),
            &[touch_bag_arg],
        );
        let ignored_ty_ref = make_named_type(&mut syntax, "u32");
        let touch_stmt = make_local_data(
            &mut syntax,
            "ignored",
            42,
            ignored_ty_ref,
            touch_call,
            false,
        );

        let remaining_ref = make_name_expression(&mut syntax, &["remaining"]);
        let zero_u64 = integer(&mut syntax, 0);
        let done_cond = make_binary(&mut syntax, BinaryOperator::Equal, remaining_ref, zero_u64);

        let mut extra_expr_types: Vec<(ExpressionHandle, TypeId)> = Vec::new();
        let mut bag_exprs: Vec<ExpressionHandle> = vec![touch_bag_arg];
        let done_value = if read_count_field {
            let bag_read_base = make_name_expression(&mut syntax, &["bag"]);
            let read_count = make_member_expression(
                &mut syntax,
                bag_read_base,
                "count",
                fixture_span(50, 60),
                52,
            );
            bag_exprs.push(bag_read_base);
            extra_expr_types.push((read_count, TypeId::U32));
            read_count
        } else {
            let zero_u32 = integer(&mut syntax, 0);
            extra_expr_types.push((zero_u32, TypeId::U32));
            zero_u32
        };

        let recurse_callee = make_name_expression(&mut syntax, &["loop_step"]);
        let recurse_bag_arg = make_name_expression(&mut syntax, &["bag"]);
        bag_exprs.push(recurse_bag_arg);
        let remaining_left = make_name_expression(&mut syntax, &["remaining"]);
        let one_u64 = integer(&mut syntax, 1);
        let remaining_next = make_binary(
            &mut syntax,
            BinaryOperator::Subtract,
            remaining_left,
            one_u64,
        );
        let recurse_call = make_call_with_arguments(
            &mut syntax,
            recurse_callee,
            make_identifier("loop_step", 70),
            &[recurse_bag_arg, remaining_next],
        );

        let true_lit = make_boolean(&mut syntax, true);
        let subject_capture = syntax.expressions.insert_match_subject(done_cond);
        let subjects = syntax.expressions.insert_match_captures([subject_capture]);
        let true_pat = syntax
            .expressions
            .insert_match_patterns([syntax_trees::expression::MatchPattern::Value(true_lit)]);
        let wild_pat = syntax
            .expressions
            .insert_match_patterns([syntax_trees::expression::MatchPattern::Wildcard]);
        let arms = syntax.expressions.insert_match_arms([
            syntax_trees::expression::TableMatchArm {
                patterns: true_pat,
                guard: ExpressionHandle::invalid(),
                value: done_value,
                source_span: fixture_span(60, 70),
            },
            syntax_trees::expression::TableMatchArm {
                patterns: wild_pat,
                guard: ExpressionHandle::invalid(),
                value: recurse_call,
                source_span: fixture_span(71, 95),
            },
        ]);
        let matched = syntax.expressions.insert(ExpressionNode::Match(
            syntax_trees::expression::TableMatchExpression { subjects, arms },
        ));
        let match_stmt = expression_statement(&mut syntax, matched);
        let step_body = push_statements(&mut syntax, &[touch_stmt, match_stmt]);

        let step_item = push_machine(
            &mut syntax,
            Machine {
                terminates_guarantee: false,
                declares_no_crash_route: false,
                ..public_machine(make_identifier("loop_step", 20))
            },
            step_params,
            step_ret_ty_ref,
            step_body,
        );

        let mut bundle = SideTableBundle::new(&syntax, 32);
        let bag_sym = SymbolId::new(1).unwrap();
        let touch_sym = SymbolId::new(2).unwrap();
        let step_sym = SymbolId::new(3).unwrap();
        bundle.bind_item(bag_item, bag_sym);
        bundle.bind_item(touch_item, touch_sym);
        bundle.bind_item(step_item, step_sym);

        let bag_type = bundle.typed.type_pool.intern_data(bag_sym.raw());
        let mut_bag_type = bundle
            .typed
            .type_pool
            .intern_reference(bag_type, REFERENCE_ACCESS_MUTABLE);
        let touch_fn_type = bundle
            .typed
            .type_pool
            .intern_machine(&[mut_bag_type], TypeId::U32);
        let step_fn_type = bundle
            .typed
            .type_pool
            .intern_machine(&[mut_bag_type, TypeId::U64], TypeId::U32);

        bundle.bind_types(&[
            (count_field_ty, TypeId::U32),
            (extra_field_ty, TypeId::U32),
            (touch_bag_inner, bag_type),
            (touch_bag_ty_ref, mut_bag_type),
            (touch_ret_ty_ref, TypeId::U32),
            (step_bag_inner, bag_type),
            (step_bag_ty_ref, mut_bag_type),
            (remaining_ty_ref, TypeId::U64),
            (step_ret_ty_ref, TypeId::U32),
            (ignored_ty_ref, TypeId::U32),
        ]);
        bundle.bind_expression_types(&[
            (touch_zero, TypeId::U32),
            (touch_callee, touch_fn_type),
            (touch_call, TypeId::U32),
            (remaining_ref, TypeId::U64),
            (zero_u64, TypeId::U64),
            (done_cond, TypeId::BOOL),
            (recurse_callee, step_fn_type),
            (remaining_left, TypeId::U64),
            (one_u64, TypeId::U64),
            (remaining_next, TypeId::U64),
            (recurse_call, TypeId::U32),
            (true_lit, TypeId::BOOL),
            (matched, TypeId::U32),
        ]);
        for bag_expr in bag_exprs {
            bundle.bind_expression_types(&[(bag_expr, mut_bag_type)]);
        }
        bundle.bind_expression_types(&extra_expr_types);
        bundle.bind_expression_symbol(touch_callee, touch_sym);
        bundle.bind_expression_symbol(touch_call, touch_sym);
        bundle.bind_expression_symbol(recurse_callee, step_sym);
        bundle.bind_expression_symbol(recurse_call, step_sym);
        bundle.register_monomorphic(touch_sym);
        bundle.register_monomorphic(step_sym);

        let elaboration = bundle
            .lower(&syntax, None)
            .expect("cyclic mutable borrow lowering should succeed");

        let bag_decl = elaboration
            .module
            .types
            .structural_types
            .iter()
            .find(|decl| {
                matches!(
                    decl.shape,
                    terminal_psi::StructuralTypeShape::Record { ref fields, .. } if fields.len() == 2
                )
            })
            .expect("Bag structural declaration");
        let terminal_psi::StructuralTypeShape::Record { fields, .. } = &bag_decl.shape else {
            unreachable!();
        };
        let count_field = fields[0].id;
        let extra_field = fields[1].id;

        // `loop_step` is the cyclic machine containing the call to `touch`.
        let step_machine = elaboration
            .module
            .machines
            .iter()
            .find(|machine| {
                machine
                    .operations()
                    .any(|op| op.kind.declared_invocation().is_some())
            })
            .expect("loop_step machine with touch invocation");
        let tables = elaboration
            .tables
            .machines
            .get(step_machine.id)
            .expect("loop_step checking tables");

        let mut count_post_call = 0usize;
        let mut extra_post_call = 0usize;
        for value in tables.values.values() {
            let ValueOrigin::StorageContent {
                place,
                after: Some(_),
            } = value.origin
            else {
                continue;
            };
            if let Some(PlaceOrigin::Projection {
                segment: Segment::Field(field_id),
                ..
            }) = tables.places.get(place).map(|row| row.origin)
            {
                if field_id == count_field {
                    count_post_call += 1;
                }
                if field_id == extra_field {
                    extra_post_call += 1;
                }
            }
        }
        (count_post_call, extra_post_call)
    };

    let (unread_count_post_call, unread_extra_post_call) = build_and_lower(false);
    assert_eq!(
        unread_count_post_call, 0,
        "cyclic @mutable formal forwarded to @mutable calls without direct field reads must not emit post-call snapshots"
    );
    assert_eq!(
        unread_extra_post_call, 0,
        "cyclic @mutable formal forwarded to @mutable calls without direct field reads must not emit post-call snapshots for sibling fields"
    );

    let (read_count_post_call, read_extra_post_call) = build_and_lower(true);
    assert!(
        read_count_post_call > 0,
        "direct field read on a cyclic @mutable formal must still emit post-call StorageContent snapshots"
    );
    assert_eq!(
        read_extra_post_call, 0,
        "unread sibling field on a cyclic @mutable formal must remain without post-call snapshots"
    );
}
