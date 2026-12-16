use super::validate_constant_evaluations;
use crate::compile_time_invocations::{
    EvaluatedValues, InvocationSourceConsent, PreCheckEvaluation, SourceCompletionAccounting,
    ValueDemand, evaluate_demanded_values,
};
use crate::source_state::TypedTrees;
use crate::source_state::data::DataMember;
use crate::source_state::types::{FixedArrayLength, TypeReferenceNode};
use crate::test_support::frontend_fixture;
use prepared_source::{PreparedValue, TargetInputs, ValueInputs};
use source_completion_accounting::{PureEvaluationRecord, PureTerminalEvaluationOutcome};
use source_provenance::DependencyScope;
use std::sync::Arc;
use symbol_resolved_trees_to_typed_trees as typing;
use syntax_trees_to_symbol_resolved_trees as resolution;
use typed_trees_to_prepared_typed_trees::prepare_typed_trees;

fn typed_source(text: &str) -> TypedTrees {
    let package = semantic_vocabulary::PackageKeyIdentity::from_digest([0x52; 32]).unwrap();
    typed_source_in(text, Some(package), DependencyScope::Product)
}

fn typed_source_in(
    text: &str,
    package: Option<semantic_vocabulary::PackageKeyIdentity>,
    purpose: DependencyScope,
) -> TypedTrees {
    let mut sources = crate::source_inputs::SourceMap::default();
    let source = sources
        .add_checked_instance(
            "constants/main.omg".into(),
            text,
            "constants".into(),
            package,
            source_admission::SourceOrigin::User,
            source_admission::SourceResolutionStratum::Base,
            purpose,
        )
        .source_id;
    let tokens = frontend_fixture::Lexer::new(text).tokenize().unwrap();
    let syntax = frontend_fixture::parse_syntax_trees_with_id(source, &tokens).unwrap();
    let mut request = resolution::ResolutionRequest::new(syntax);
    request.sources = Some(Arc::new(sources));
    let resolved = resolution::test_support::resolve_complete(request).unwrap();
    let mut typed = typing::lower_symbol_resolved_trees(&resolved).unwrap();
    PreCheckEvaluation::defer_declared_requests(&mut typed).unwrap();
    typed
}

/// Evaluates everything `compilation` demands of `program`, the way source
/// preparation does, with no deployment and no package authority.
fn evaluate(
    program: &mut TypedTrees,
    compilation: lowered_source_publication::Compilation<'_>,
    source_consent: Option<Arc<dyn InvocationSourceConsent>>,
    accounting: &mut SourceCompletionAccounting,
) -> Result<Vec<ValueInputs>, Vec<diagnostics::Diagnostic>> {
    evaluate_with_reaches(program, compilation, source_consent, accounting)
        .map(|evaluated| evaluated.inputs)
}

/// The same, keeping the reach the receipt join compares.
fn evaluate_with_reaches(
    program: &mut TypedTrees,
    compilation: lowered_source_publication::Compilation<'_>,
    source_consent: Option<Arc<dyn InvocationSourceConsent>>,
    accounting: &mut SourceCompletionAccounting,
) -> Result<EvaluatedValues, Vec<diagnostics::Diagnostic>> {
    evaluate_demanded_values(
        program,
        &ValueDemand {
            deferred_subject_machines: None,
            compilation,
            constant_providers: Default::default(),
            layout_scopes: &[],
            authority: None,
            source_consent,
        },
        accounting,
    )
}

fn request(entries: &[symbols::SymbolHandle]) -> lowered_source_publication::Compilation<'_> {
    lowered_source_publication::Compilation {
        entries,
        subjects: &[],
        purpose: DependencyScope::Product,
        declaration_metadata: &[],
        selected: &[],
        bindings: &[],
        calling: None,
        providers: None,
        supplies: &[],
    }
}

#[test]
fn closed_domain_index_calls_use_their_evaluated_value() {
    let check = |family: &str, parameter: &str, output: &str, body: &str| {
        let text = format!(
            "const KEY: u8 = 4u8; {family} \
             machine identity(value: u8) -> u8 {{ value }} \
             machine main(value: {parameter}) -> u32 in At<{output}> {{ {body} }}"
        );
        let mut program = typed_source(&text);
        let entry = program.realized_machine_named("main").unwrap().symbol;
        let entries = [entry];
        let request = request(&entries);
        let mut accounting = SourceCompletionAccounting::default();
        let values = evaluate(&mut program, request, None, &mut accounting).unwrap();
        assert!(
            values
                .iter()
                .any(|value| matches!(value.value, PreparedValue::StaticArgument { .. })),
            "no evaluation requested the domain index"
        );
        let prepared = prepare_typed_trees(program, &values, &[]).unwrap();
        crate::test_support::judge_terminal_source(
            prepared,
            request,
            terminal_codec::TerminalPublication::Invocation,
        )
    };
    let fixed = "domain<const N: u8> u32::At<N>;";
    let generic = "domain<T, const N: u8> T::At<N>;";
    for (family, parameter, output, body) in [
        (fixed, "u32 in At<(identity(KEY))>", "4", "value"),
        (fixed, "u32 in At<4>", "(identity(KEY))", "value"),
        (
            fixed,
            "u32 in At<(identity(KEY))>",
            "(identity(4u8))",
            "value",
        ),
        (generic, "u32 in At<(identity(KEY))>", "4", "value"),
        (fixed, "u32", "4", "value as +At<(identity(KEY))>"),
    ] {
        if let Err(diagnostics) = check(family, parameter, output, body) {
            panic!("{parameter} to {output} with {body}: {diagnostics:?}");
        }
    }
    let errors = check(fixed, "u32 in At<(identity(KEY))>", "5", "value")
        .expect_err("different index values must refuse");
    assert!(
        diagnostics::join_messages(&errors)
            .contains("a type gains or loses a domain only through a cast"),
        "{errors:?}"
    );
}

#[test]
fn a_const_argument_erased_by_an_alias_evaluates_on_its_source_owner() {
    use crate::source_state::deferred_refusals::DeferredRequest;

    let source = "data Word { bits: u32; } data Plain<const N: u8> = Word;
        machine bound() -> u8 { 2u8 }
        machine bad() -> u8 { crash Trap; }
        machine good(x: Plain<bound()>) {}
        machine trapping(x: Plain<bad()>) {}
        machine restricted(v: u8, x: Plain<bound()>, y: Plain<v + 1u8>) {}";
    for (name, allowed) in [("good", true), ("restricted", false)] {
        let mut program = typed_source(source);
        let entry = program.realized_machine_named(name).unwrap().symbol;
        let entries = [entry];
        let request = request(&entries);
        let mut accounting = SourceCompletionAccounting::default();
        let values = evaluate(&mut program, request, None, &mut accounting).unwrap();
        assert_eq!(evaluations(&program, &accounting), [(name.to_owned(), 2)]);
        assert_eq!(
            program
                .deferred_refusals_of(entry)
                .any(|row| row.request == DeferredRequest::ConstArgumentAdmission),
            !allowed
        );
        let prepared = prepare_typed_trees(program, &values, &[]).unwrap();
        let judged = crate::test_support::judge_terminal_source(
            prepared,
            request,
            terminal_codec::TerminalPublication::Invocation,
        );
        assert_eq!(judged.is_ok(), allowed, "{name}");
    }
    let mut program = typed_source(source);
    let entry = program.realized_machine_named("trapping").unwrap().symbol;
    let mut accounting = SourceCompletionAccounting::default();
    let errors = evaluate(&mut program, request(&[entry]), None, &mut accounting).unwrap_err();
    assert!(
        errors.iter().any(|error| {
            error.refusal_kind
                == Some(diagnostics::RefusalKind::Driver(
                    diagnostics::DriverRefusalKind::ConstArgumentEvaluationFailed,
                ))
        }),
        "{errors:?}"
    );
}

#[test]
fn forward_initializers_share_one_evaluation_of_their_common_input() {
    let mut program = typed_source(
        "machine read() -> u8 { result }
         const result = subtotal + increment;
         const subtotal = increment;
         const increment = 2u8 + 3;",
    );
    let reader = program.realized_machine_named("read").unwrap().symbol;
    let mut accounting = SourceCompletionAccounting::default();
    let inputs = evaluate(&mut program, request(&[reader]), None, &mut accounting).unwrap();
    assert_eq!(inputs.len(), 3);
    assert_eq!(accounting.receipts().len(), 3);
    assert!(matches!(
        accounting.receipts().last(),
        Some(PureEvaluationRecord::Invocation(receipt))
            if matches!(receipt.outcome(), PureTerminalEvaluationOutcome::Materialized {
                value: build_model::values::BuildTimeValue::Int(10),
                ..
            })
    ));
    prepare_typed_trees(program, &inputs, &[]).unwrap();
}

#[test]
fn a_computed_constant_uses_its_source_receipt_only_when_reached() {
    let mut typed = typed_source(
        "const VALUE: u32 = calc(); const UNREAD: u32 = spare();
        machine spare() -> u32 { 99 } machine calc() -> u32 { 17 }
        machine main() -> u32 { VALUE }",
    );
    let entry = typed.realized_machine_named("main").unwrap().symbol;
    let mut accounting = SourceCompletionAccounting::default();
    let evaluated =
        evaluate_with_reaches(&mut typed, request(&[entry]), None, &mut accounting).unwrap();
    let reaches = &evaluated.constant_reaches;
    let [input] = evaluated.inputs.as_slice() else {
        panic!("one demanded constant")
    };
    let PreparedValue::Constant(demanded) = input.value else {
        panic!("named initializer")
    };
    assert!(
        typed
            .const_declaration_by_symbol(demanded)
            .unwrap()
            .evaluated_value
            .is_some()
    );
    validate_constant_evaluations(&typed, &accounting, reaches).unwrap();
    let [PureEvaluationRecord::Invocation(receipt)] = accounting.receipts() else {
        panic!("one actual invocation")
    };
    assert!(matches!(
        receipt.outcome(),
        PureTerminalEvaluationOutcome::Materialized {
            value: build_model::values::BuildTimeValue::Int(17),
            ..
        }
    ));
    assert_eq!(
        validate_constant_evaluations(&typed, &Default::default(), reaches).unwrap_err(),
        "internal compiler error: constant result has no accepted invocation record"
    );
    let original = Arc::downgrade(accounting.constant_input(receipt).unwrap().unwrap());
    let mut retry = SourceCompletionAccounting::default();
    retry.append(accounting.clone());
    accounting.release_constant_inputs();
    accounting.validate_charges().unwrap();
    validate_constant_evaluations(&typed, &retry, reaches).unwrap();
    retry.release_constant_inputs();
    assert_eq!(original.strong_count(), 0);
    retry.validate_charges().unwrap();
}

#[test]
fn a_closed_arithmetic_extent_settles_at_its_original_array() {
    let source = |expression: &str| {
        typed_source(&format!(
            "machine read(bytes: @[u8; {expression}]) -> u8 {{ bytes[3u64] }}"
        ))
    };
    let mut program = source("3u64 + 1u64");
    let reader = program.realized_machine_named("read").unwrap().symbol;
    let mut accounting = SourceCompletionAccounting::default();
    let values = evaluate(&mut program, request(&[reader]), None, &mut accounting).unwrap();
    let [input] = values.as_slice() else {
        panic!("the written addition is one input")
    };
    assert!(matches!(input.value, PreparedValue::StaticArgument { owner, .. } if owner == reader));
    assert_eq!(accounting.receipts().len(), 1);
    assert!(program.deferred_refusal(reader).is_none());
    assert!(
        program
            .type_reference_table
            .type_reference_rows()
            .any(|(_, ty)| matches!(
                ty,
                TypeReferenceNode::FixedArray {
                    length: FixedArrayLength::Literal(4),
                    ..
                }
            ))
    );
    let mut invalid = source("18446744073709551615u64 + 1u64");
    let reader = invalid.realized_machine_named("read").unwrap().symbol;
    let failure = evaluate(
        &mut invalid,
        request(&[reader]),
        None,
        &mut Default::default(),
    )
    .expect_err("an exact addition outside its u64 carrier cannot supply an extent");
    assert_eq!(
        failure[0].refusal_kind,
        Some(diagnostics::RefusalKind::Driver(
            diagnostics::DriverRefusalKind::ConstArgumentEvaluationFailed
        ))
    );
}

#[test]
fn static_arrays_share_one_evaluation_of_their_declared_length() {
    let base = typed_source(
        "machine width() -> u64 { 2u64 }
        machine take<const A: [u64; width()]>() {}
        machine reader() { take::<([3, 4])>(); take::<([5, 6])>(); }
        machine unrelated() {}",
    );
    for (entry, expected) in [("reader", 3), ("unrelated", 0)] {
        let mut program = base.clone();
        let entry = program.realized_machine_named(entry).unwrap().symbol;
        let mut accounting = SourceCompletionAccounting::default();
        let inputs = evaluate(&mut program, request(&[entry]), None, &mut accounting).unwrap();
        assert_eq!(inputs.len(), expected);
        assert_eq!(accounting.receipts().len(), expected);
        if expected > 0 {
            let take = program.realized_machine_named("take").unwrap().symbol;
            assert_eq!(
                inputs
                    .iter()
                    .filter(|input| matches!(
                        input.value, PreparedValue::StaticArgument { owner, .. } if owner == take
                    ))
                    .count(),
                1
            );
            assert!(program.deferred_refusal(entry).is_none());
        }
    }
}

#[test]
fn only_a_reader_of_an_array_requests_its_extent() {
    let base = typed_source(
        "const WIDTH: u64 = 4u64; const UNUSED: u64 = 4u64;
        machine extent() -> u64 { WIDTH } data Packet { bytes: [u8; extent()]; }
        machine reader(packet: @Packet) -> u64 { 0u64 } machine unrelated() -> u64 { 0u64 }",
    );
    for (entry, computes_extent) in [("reader", true), ("unrelated", false)] {
        let mut typed = base.clone();
        let entry = typed.realized_machine_named(entry).unwrap().symbol;
        let mut accounting = SourceCompletionAccounting::default();
        let values = evaluate(&mut typed, request(&[entry]), None, &mut accounting).unwrap();
        let prepared = prepare_typed_trees(typed.clone(), &values, &[]).unwrap();
        // The reader demands the extent and the constant it reads. Nothing
        // demands either for the unrelated machine.
        assert_eq!(prepared.values().len(), values.len());
        assert_eq!(
            values
                .iter()
                .map(|input| match input.value {
                    PreparedValue::StaticArgument { .. } => "extent",
                    PreparedValue::Constant(_) => "constant",
                })
                .collect::<Vec<_>>(),
            if computes_extent {
                vec!["extent", "constant"]
            } else {
                Vec::new()
            }
        );
        assert_eq!(
            prepared
                .constants()
                .map(|constant| typed.symbols.name(constant.symbol))
                .collect::<Vec<_>>(),
            if computes_extent {
                vec!["WIDTH"]
            } else {
                Vec::new()
            }
        );
        if computes_extent {
            assert!(matches!(
                values[0].value,
                PreparedValue::StaticArgument { .. }
            ));
            assert_eq!(values[0].targets, TargetInputs::None);
            let other = typed_source("const WIDTH:u64 = 4u64; machine main() -> u64 { WIDTH }");
            assert_eq!(
                prepare_typed_trees(other, &values, &[]).unwrap_err()[0].refusal_kind,
                Some(diagnostics::RefusalKind::Preparation(
                    diagnostics::PreparationRefusalKind::ForeignPreparedValueInputs
                ))
            );
        }
        assert_eq!(accounting.receipts().len(), usize::from(computes_extent));
        accounting.validate_charges().unwrap();
        let packet = typed.data_definition_by_name_str("Packet").unwrap();
        let Some([DataMember::Field(bytes)]) = typed.data_members(packet).as_array() else {
            panic!("the original array field")
        };
        let array = typed
            .type_reference_table
            .type_reference(bytes.type_reference);
        assert_eq!(
            matches!(
                array,
                TypeReferenceNode::FixedArray {
                    length: FixedArrayLength::Literal(4),
                    ..
                }
            ),
            computes_extent
        );
    }
}

#[test]
fn anonymous_const_argument_requires_the_build_capture_that_owns_the_call() {
    use crate::source_inputs::SourceMap;

    struct Capture(Arc<SourceMap>);
    impl InvocationSourceConsent for Capture {
        fn allows_selection(
            &self,
            sources: &Arc<SourceMap>,
            requester: source_text::SourceSpan,
            selected: source_text::SourceSpan,
            purpose: DependencyScope,
        ) -> bool {
            Arc::ptr_eq(&self.0, sources)
                && purpose == DependencyScope::Build
                && [requester, selected].into_iter().all(|span| {
                    sources.get(span.source_id).is_some_and(|file| {
                        file.package_identity.is_none()
                            && file.dependency_scope == purpose
                            && file.source.get(span.span.start..span.span.end).is_some()
                    })
                })
        }
    }

    let source = "data Buffer<const N: u64> { bytes: [u8; N]; }
        machine size() -> u64 { 4u64 }
        machine build() { let held: Buffer<size()>; }";
    let typed = typed_source_in(source, None, DependencyScope::Build);
    let edited = typed_source_in(
        &source.replace("4u64", "5u64"),
        None,
        DependencyScope::Build,
    );
    let entry = typed.realized_machine_named("build").unwrap().symbol;
    let sources = typed.symbols.source_map().unwrap();
    let captures = [
        (Some(sources), true),
        (edited.symbols.source_map(), false),
        (None, false),
    ];
    for (capture, allowed) in captures {
        let mut candidate = typed.clone();
        let mut accounting = SourceCompletionAccounting::default();
        let result = evaluate(
            &mut candidate,
            lowered_source_publication::Compilation {
                purpose: DependencyScope::Build,
                ..request(&[entry])
            },
            capture.map(|sources| Arc::new(Capture(sources)) as Arc<_>),
            &mut accounting,
        );
        if allowed {
            result.unwrap();
            assert_eq!(accounting.receipts().len(), 1);
        } else {
            let errors = result.unwrap_err();
            assert!(
                errors.iter().any(|error| {
                    error.refusal_kind
                        == Some(diagnostics::RefusalKind::Driver(
                            diagnostics::DriverRefusalKind::ConstArgumentEvaluationFailed,
                        ))
                }),
                "{errors:?}"
            );
            assert!(accounting.receipts().is_empty());
        }
    }
}

#[test]
fn a_supplied_requirement_only_evaluates_its_provider_member() {
    let base = typed_source(
        "boundary trait Available {
            machine get() -> u32 reaches none;
            machine other() -> u32 reaches none;
        }
        Provider satisfies Available {
            machine get() -> u32 { GOOD }
            machine other() -> u32 { CYCLIC }
        }
        const GOOD: u32 = compute();
        machine compute() -> u32 { 17 }
        const CYCLIC: u32 = recurse();
        machine recurse() -> u32 { CYCLIC }
        machine independent_reader() -> u32 { recurse() }",
    );
    let provider = base.conformances()[0].symbol;
    let interface = &base.traits()[0];
    let requirements = base.trait_machine_signatures(interface);
    let requirement = |name: &str| {
        requirements
            .iter()
            .find(|row| row.name.as_str() == name)
            .unwrap()
            .symbol
    };
    // Only the consuming package is checked as a subject. A supply is the
    // only way this request reaches the dependency that defines the provider.
    let consumer = semantic_vocabulary::PackageKeyIdentity::from_digest([0x53; 32]).unwrap();
    let subjects = [Some(consumer)];
    let reader = base
        .realized_machine_named("independent_reader")
        .unwrap()
        .symbol;
    for (slot, entries, succeeds) in [
        (requirement("get"), &[][..], true),
        (requirement("other"), &[][..], false),
        (interface.symbol, &[][..], false),
        (requirement("get"), &[reader][..], false),
        (requirement("get"), &[provider][..], false),
    ] {
        let supplies = [crate::source_state::trait_definition::Supply { slot, provider }];
        let mut typed = base.clone();
        let mut accounting = SourceCompletionAccounting::default();
        let result = evaluate(
            &mut typed,
            lowered_source_publication::Compilation {
                subjects: &subjects,
                supplies: &supplies,
                ..request(entries)
            },
            None,
            &mut accounting,
        );
        if succeeds {
            let demanded = result.unwrap();
            assert_eq!(demanded.len(), 1);
            assert_eq!(
                demanded[0].value,
                PreparedValue::Constant(
                    typed
                        .const_declarations()
                        .iter()
                        .find(|row| typed.symbols.name(row.symbol) == "GOOD")
                        .unwrap()
                        .symbol
                )
            );
            let [PureEvaluationRecord::Invocation(receipt)] = accounting.receipts() else {
                panic!("only the selected member's initializer runs")
            };
            assert!(matches!(
                receipt.outcome(),
                PureTerminalEvaluationOutcome::Materialized {
                    value: build_model::values::BuildTimeValue::Int(17),
                    ..
                }
            ));
        } else {
            let diagnostics = result.unwrap_err();
            assert!(
                diagnostics.iter().any(|error| {
                    error.refusal_kind
                        == Some(diagnostics::RefusalKind::Driver(
                            diagnostics::DriverRefusalKind::CompileTimeEvaluationCycle,
                        ))
                }),
                "{diagnostics:?}"
            );
        }
    }
}

#[test]
fn an_externally_declared_provider_member_requests_its_parameter_layout() {
    let mut typed = typed_source(
        "machine extent() -> u64 { 4u64 }
        data Packet { bytes: [u8; extent()]; }
        boundary trait Available {
            machine get(packet: @Packet) -> u32 reaches none;
        }
        machine read(packet: @Packet) -> u32 satisfies Available::get { 17 }
        Provider satisfies Available { Available::get = read; }",
    );
    let provider = typed.conformances()[0].symbol;
    let slot = typed.trait_machine_signatures(&typed.traits()[0])[0].symbol;
    let supplies = [crate::source_state::trait_definition::Supply { slot, provider }];
    let mut accounting = SourceCompletionAccounting::default();
    evaluate(
        &mut typed,
        lowered_source_publication::Compilation {
            supplies: &supplies,
            ..request(&[])
        },
        None,
        &mut accounting,
    )
    .unwrap();
    let packet = typed.data_definition_by_name_str("Packet").unwrap();
    let Some([DataMember::Field(bytes)]) = typed.data_members(packet).as_array() else {
        panic!("the array parameter's field")
    };
    assert!(matches!(
        typed
            .type_reference_table
            .type_reference(bytes.type_reference),
        TypeReferenceNode::FixedArray {
            length: FixedArrayLength::Literal(4),
            ..
        }
    ));
    assert_eq!(accounting.receipts().len(), 1);
}

#[test]
fn failed_invocations_and_observation_decoding_retain_the_actual_charge() {
    use crate::compile_time_invocations::{InvocationTarget, PreparedBuildMachineProgram};
    use build_model::values::BuildTimeValue;

    let source = typed_source(
        "machine compute(flag: bool) -> u32 { 17 }
         machine fail() crashes Trap { crash Trap; }",
    );
    let symbol = source.realized_machine_named("compute").unwrap().symbol;
    let prepared = PreparedBuildMachineProgram::prepare(&source, None).unwrap();
    let entry = prepared
        .entry(symbol, symbol, &[BuildTimeValue::Bool(true)])
        .unwrap();
    let produced = entry.produce_invocation().unwrap();
    let module = produced.view().module();
    let Some(semantic_vocabulary::TargetMachineCallable::Machine(caller)) = module.entry else {
        panic!("the generated invocation has a machine entry");
    };
    let call = module
        .machine(caller)
        .unwrap()
        .module_invocations()
        .next()
        .unwrap();
    // The interpreter starts the call, then refuses to capture the boolean.
    // Without the observation the same program returns its ordinary integer.
    let observe_flag = [terminal_interpreter::TerminalCallObservation {
        caller,
        site: call.site,
        callee: call.inputs.callee,
        argument: 0,
    }];
    let target = InvocationTarget {
        name: None,
        layout_target: None,
        carrier_layout: None,
        address_model: None,
    };
    let fail = source.realized_machine_named("fail").unwrap().symbol;
    let fail_entry = prepared.entry(fail, fail, &[]).unwrap();
    let other_program = fail_entry.produce_invocation().unwrap();
    assert!(matches!(
        fail_entry.accepted().check_invocation(&entry.source_invocation_inputs().site, &produced),
        Err(reason) if reason == "evaluation receipt has another accepted code owner"
    ));
    let mut before_execution = SourceCompletionAccounting::default();
    let refusal = fail_entry
        .invoke_recorded(target, &mut before_execution)
        .unwrap_err();
    assert!(
        refusal.contains("no crash route can occur before execution"),
        "{refusal}"
    );
    assert!(before_execution.receipts().is_empty());

    for observations in [&[][..], &observe_flag[..]] {
        let mut accounting = SourceCompletionAccounting::default();
        let mut decoded = false;
        let refusal = entry
            .invoke_with_observations(
                Arc::clone(&produced),
                target,
                &mut accounting,
                observations,
                |value, _| {
                    decoded = true;
                    assert_eq!(value, BuildTimeValue::Int(17));
                    Err::<(), _>("test decoder refused the observations".to_owned())
                },
            )
            .unwrap_err();
        assert_eq!(decoded, observations.is_empty(), "{refusal}");
        if decoded {
            assert_eq!(refusal, "test decoder refused the observations");
        } else {
            assert!(
                refusal.contains("source invocation execution")
                    && refusal.contains("compiler call observation requires"),
                "{refusal}"
            );
        }
        let [PureEvaluationRecord::Invocation(receipt)] = accounting.receipts() else {
            panic!("expected the actual invocation receipt: {refusal}");
        };
        receipt
            .require_program(produced.invocation_program())
            .unwrap();

        let wrong_admission =
            "compiler-evaluation admission names a different artifact, target or invocation";
        assert_eq!(
            receipt
                .require_program(other_program.invocation_program())
                .unwrap_err(),
            wrong_admission
        );
        assert_eq!(
            receipt
                .admission()
                .require_invocation(
                    produced.view(),
                    Some("windows_x86_64"),
                    module.entry.unwrap()
                )
                .unwrap_err(),
            wrong_admission
        );

        let mut current = entry.source_invocation_inputs();
        let other_arguments = Arc::from(current.arguments.as_ref());
        current.arguments = &other_arguments;
        assert_eq!(
            receipt.require_site(&current).unwrap_err(),
            "evaluation receipt belongs to another call's inputs"
        );

        let mut current = entry.source_invocation_inputs();
        let other_inputs = Arc::from(current.inputs.as_ref());
        current.inputs = &other_inputs;
        assert_eq!(
            receipt.require_site(&current).unwrap_err(),
            "evaluation receipt belongs to another call's inputs"
        );
        assert!(
            matches!(receipt.outcome(), PureTerminalEvaluationOutcome::Failed { reason } if *reason == refusal)
        );
        assert!(receipt.usage().total_units() > 0);
        accounting.validate_charges().unwrap();
    }
}

#[test]
fn completed_invocations_release_the_generated_caller_and_program() {
    use crate::compile_time_invocations::{InvocationTarget, PreparedBuildMachineProgram};
    use build_model::values::BuildTimeValue;

    let typed = typed_source("machine compute(value: u32) -> u32 { value }");
    let symbol = typed.realized_machine_named("compute").unwrap().symbol;
    let prepared = PreparedBuildMachineProgram::prepare(&typed, None).unwrap();
    let mut accounting = SourceCompletionAccounting::default();
    let mut owners = Vec::new();
    let target = InvocationTarget {
        name: None,
        layout_target: None,
        carrier_layout: None,
        address_model: None,
    };
    for number in 0..16 {
        let value = BuildTimeValue::Int(number);
        let entry = prepared
            .entry(symbol, symbol, std::slice::from_ref(&value))
            .unwrap();
        let program = entry.produce_invocation().unwrap();
        owners.push((
            Arc::downgrade(entry.accepted().source()),
            Arc::downgrade(&program),
        ));
        if let Some(PureEvaluationRecord::Invocation(previous)) = accounting.receipts().last() {
            let refusal = previous
                .require_site(&entry.source_invocation_inputs())
                .unwrap_err();
            assert_eq!(
                refusal,
                "evaluation receipt belongs to another source invocation"
            );
        }
        let returned = entry
            .invoke_with_observations(program, target, &mut accounting, &[], |value, _| Ok(value))
            .unwrap();
        assert_eq!(returned, value);
    }
    assert_eq!(accounting.receipts().len(), owners.len());
    accounting.validate_charges().unwrap();
    let callers = owners
        .iter()
        .filter(|(source, _)| source.strong_count() != 0)
        .count();
    let programs = owners
        .iter()
        .filter(|(_, code)| code.strong_count() != 0)
        .count();
    assert_eq!(
        (callers, programs),
        (0, 0),
        "objects retained after completing 16 calls"
    );
}

/// The requesting declaration and returned integer of every invocation, in
/// the order the invocations ran.
fn evaluations(typed: &TypedTrees, accounting: &SourceCompletionAccounting) -> Vec<(String, i128)> {
    accounting
        .receipts()
        .iter()
        .map(|record| {
            let PureEvaluationRecord::Invocation(receipt) = record else {
                panic!("a source invocation")
            };
            let PureTerminalEvaluationOutcome::Materialized {
                value: build_model::values::BuildTimeValue::Int(value),
                ..
            } = receipt.outcome()
            else {
                panic!("an integer result")
            };
            (
                typed.symbols.name(receipt.requester()).to_owned(),
                i128::from(*value),
            )
        })
        .collect()
}

/// Four values, each needing the next: the extent in `main` calls `outer`,
/// which reads `HELD`; `HELD` is computed through `Buffer<inner()>`; `inner`
/// reads `BASE`. A constant comes before an argument and an argument before
/// a constant, so neither kind can run first as a whole.
const CHAIN: &str = "data Buffer<const Capacity: u64> { slots: [u8; Capacity]; }
    const BASE: u64 = base();
    machine base() -> u64 { 2u64 }
    machine inner() -> u64 { BASE }
    const HELD: u64 = held();
    machine held() -> u64 { let buffer: Buffer<inner()>; inner() }
    machine outer() -> u64 { HELD }
    machine main(values: @[u8; outer()]) -> u64 { 0u64 }";

#[test]
fn each_value_is_evaluated_once_after_the_values_it_reads() {
    let mut typed = typed_source(CHAIN);
    let entry = typed.realized_machine_named("main").unwrap().symbol;
    let mut accounting = SourceCompletionAccounting::default();
    let EvaluatedValues {
        inputs: values,
        constant_reaches,
        ..
    } = evaluate_with_reaches(&mut typed, request(&[entry]), None, &mut accounting).unwrap();
    // One invocation per value, each named by the declaration that asked,
    // and none before a value it reads.
    assert_eq!(
        evaluations(&typed, &accounting),
        [("BASE", 2), ("held", 2), ("HELD", 2), ("main", 2)]
            .map(|(name, value)| (name.to_owned(), value)),
    );
    accounting.validate_charges().unwrap();
    validate_constant_evaluations(&typed, &accounting, &constant_reaches).unwrap();
    // Stage 04 receives the two arguments, then the two constants.
    assert_eq!(
        values
            .iter()
            .map(|input| match input.value {
                PreparedValue::StaticArgument { owner, .. } => typed.symbols.name(owner),
                PreparedValue::Constant(constant) => typed.symbols.name(constant),
            })
            .collect::<Vec<_>>(),
        ["held", "main", "BASE", "HELD"],
    );
    prepare_typed_trees(typed, &values, &[]).unwrap();
}

#[test]
fn a_constant_waits_for_the_constant_that_sizes_a_type_it_reads() {
    // `[u8; LEFT]` names `LEFT` in a type, not in an expression. `right`
    // holds that array, so `RIGHT` has no value before `LEFT` has one.
    let mut typed = typed_source(
        "const RIGHT: u64 = right();
        machine right() -> u64 { let held: [u8; LEFT]; held.length }
        const LEFT: u64 = left();
        machine left() -> u64 { 3u64 }
        machine main() -> u64 { RIGHT }",
    );
    let entry = typed.realized_machine_named("main").unwrap().symbol;
    let mut accounting = SourceCompletionAccounting::default();
    evaluate(&mut typed, request(&[entry]), None, &mut accounting).unwrap();
    assert_eq!(
        evaluations(&typed, &accounting),
        [("LEFT", 3), ("RIGHT", 3)].map(|(name, value)| (name.to_owned(), value)),
    );
}

#[test]
fn values_that_need_each_other_are_refused_by_name() {
    // `TOTAL` is computed through `Buffer<capacity()>`, and `capacity` reads
    // `TOTAL`. `FREE` needs neither, so it is evaluated before the refusal.
    let source = "data Buffer<const Capacity: u64> { slots: [u8; Capacity]; }
        const FREE: u64 = free();
        machine free() -> u64 { 1u64 }
        const TOTAL: u64 = total();
        machine capacity() -> u64 { TOTAL }
        machine total() -> u64 { let buffer: Buffer<capacity()>; 3u64 }
        machine main() -> u64 { TOTAL + FREE }";
    let mut typed = typed_source(source);
    let entry = typed.realized_machine_named("main").unwrap().symbol;
    let mut accounting = SourceCompletionAccounting::default();
    let refusal = evaluate(&mut typed, request(&[entry]), None, &mut accounting).unwrap_err();
    let [error, note] = refusal.as_slice() else {
        panic!("one refusal and one note: {refusal:?}")
    };
    assert_eq!(
        error.refusal_kind,
        Some(diagnostics::RefusalKind::Driver(
            diagnostics::DriverRefusalKind::CompileTimeEvaluationCycle
        ))
    );
    let written = |diagnostic: &diagnostics::Diagnostic| {
        let span = diagnostic.source_span.unwrap().span;
        &source[span.start..span.end]
    };
    assert_eq!(written(error), "capacity()");
    assert_eq!(note.severity, diagnostics::DiagnosticSeverity::Note);
    assert_eq!(written(note), "TOTAL");
    assert_eq!(evaluations(&typed, &accounting), [("FREE".to_owned(), 1)]);

    // The same refusal for one value: `SIDE` is computed by a machine that
    // holds an array sized by `SIDE`.
    let mut typed = typed_source(
        "const SIDE: u64 = side();
        machine side() -> u64 { let held: [u8; SIDE]; 2u64 }
        machine main() -> u64 { SIDE }",
    );
    let entry = typed.realized_machine_named("main").unwrap().symbol;
    let mut accounting = SourceCompletionAccounting::default();
    let refusal = evaluate(&mut typed, request(&[entry]), None, &mut accounting).unwrap_err();
    assert_eq!(
        refusal[0].refusal_kind,
        Some(diagnostics::RefusalKind::Driver(
            diagnostics::DriverRefusalKind::CompileTimeEvaluationCycle
        ))
    );
    assert!(accounting.receipts().is_empty());
}

/// `VALUE` is computed by `calc`, which builds a `Packet`. Nothing it runs
/// names `Spare`.
const READS_PACKET: &str = "data Packet { bytes: u8; }
    data Spare { bytes: u8; }
    const VALUE: u8 = calc();
    machine calc() -> u8 { let packet: Packet = Packet { bytes: 3u8 }; packet.bytes }
    machine spare(held: Spare) -> u8 { held.bytes }
    machine main() -> u8 { VALUE }";

/// Install a later plan at a real written type reference. The application
/// identifies the storage. Its semantic declaration can have other storage.
fn join_after_a_later_layout_of(data: &str, storage: &str) -> Result<(), String> {
    let mut typed = typed_source(READS_PACKET);
    let entry = typed.realized_machine_named("main").unwrap().symbol;
    let mut accounting = SourceCompletionAccounting::default();
    let evaluated =
        evaluate_with_reaches(&mut typed, request(&[entry]), None, &mut accounting).unwrap();
    validate_constant_evaluations(&typed, &accounting, &evaluated.constant_reaches).unwrap();
    let symbol = typed.data_definition_by_name_str(data).unwrap().symbol;
    let storage_symbol = typed.data_definition_by_name_str(storage).unwrap().symbol;
    let occurrences = crate::source_state::references::collect_program_type_occurrences(&typed);
    let written = |owner| {
        occurrences
            .iter()
            .map(|row| row.reference)
            .find(|&reference| typed.type_reference_symbol(reference) == owner)
            .expect("the fixture uses both types")
    };
    let application = written(storage_symbol);
    let semantic_type = written(symbol);
    typed
        .plan_laid_layouts
        .push(crate::source_state::PlanLaidLayout {
            application,
            semantic_type,
            target_inputs: Vec::new(),
            data_name: data.to_owned(),
            data_symbol: symbol,
            field_symbols: Vec::new(),
            schema_symbol: symbol,
            schema_field_symbols: Vec::new(),
            policy_symbol: symbols::SymbolHandle::invalid(),
            policy_plan_machine_symbol: symbols::SymbolHandle::invalid(),
            schema_argument: None,
            realizations: crate::source_state::PlanLaidRealizations::TargetInputs(
                arena::HandleSpan::empty(),
            ),
        });
    validate_constant_evaluations(&typed, &accounting, &evaluated.constant_reaches)
}

#[test]
fn a_later_layout_of_data_the_constant_never_reached_is_accepted() {
    join_after_a_later_layout_of("Spare", "Spare").unwrap();
}

#[test]
fn receipt_storage_inputs_include_a_type_inferred_from_a_call() {
    let typed = typed_source(
        "data Packet { byte: u8; }
         machine make_packet() -> Packet { Packet { byte: 3u8 } }
         machine read_packet() -> u8 { let packet: Packet = make_packet(); packet.byte }",
    );
    let reader = typed.realized_machine_named("read_packet").unwrap().symbol;
    let packet = typed.data_definition_by_name_str("Packet").unwrap().symbol;
    let reads = crate::source_state::references::selected_storage_type_references(
        &typed,
        &super::DeclarationSelection::from_symbols([reader]),
    );
    assert!(
        reads
            .into_iter()
            .any(|reference| typed.type_reference_symbol(reference) == packet)
    );
}

#[test]
fn another_storage_of_the_same_semantic_data_does_not_change_the_constant() {
    join_after_a_later_layout_of("Packet", "Spare").unwrap();
}

#[test]
fn a_later_layout_of_data_the_constant_reached_refuses_its_receipt() {
    assert_eq!(
        join_after_a_later_layout_of("Packet", "Packet").unwrap_err(),
        "constant receipt read a layout that changed after the constant was evaluated"
    );
}

#[test]
fn guarded_crash_route_constant_initializers_admit_only_impossible_routes() {
    for (guard, arg, expected) in [
        ("x == 0", "3u8", Some(3)),
        ("x == 0", "0u8", None),
        ("x == 3", "0u8", Some(0)),
        ("x == 3", "3u8", None),
    ] {
        let source = format!(
            "machine guarded(x: u8) -> u8 reaches none crashes? Trap {guard} {{ x }}
             const VAL: u8 = guarded({arg});
             machine main() -> u8 {{ VAL }}"
        );
        let mut typed = typed_source(&source);
        let entry = typed.realized_machine_named("main").unwrap().symbol;
        let mut accounting = SourceCompletionAccounting::default();
        let outcome = evaluate_with_reaches(&mut typed, request(&[entry]), None, &mut accounting);
        match (expected, outcome) {
            (Some(value), Ok(_)) => {
                let [PureEvaluationRecord::Invocation(receipt)] = accounting.receipts() else {
                    panic!("one actual invocation for guard `{guard}` with `{arg}`")
                };
                assert!(
                    matches!(
                        receipt.outcome(),
                        PureTerminalEvaluationOutcome::Materialized {
                            value: build_model::values::BuildTimeValue::Int(actual),
                            ..
                        } if *actual == value
                    ),
                    "VAL should freeze to {value}: {:?}",
                    receipt.outcome()
                );
            }
            (Some(_), Err(errors)) => {
                panic!("guard `{guard}` with `{arg}` must be admitted: {errors:?}");
            }
            (None, Ok(_)) => {
                panic!("possible guarded crash route must be refused for `{guard}` with `{arg}`");
            }
            (None, Err(errors)) => {
                assert!(
                    errors.iter().any(|error| {
                        error.refusal_kind
                            == Some(diagnostics::RefusalKind::Driver(
                                diagnostics::DriverRefusalKind::CompileTimeInvocationFailed,
                            ))
                    }),
                    "expected Trap crash refusal for guard `{guard}` with `{arg}`, got {errors:?}"
                );
            }
        }
    }

    let skipped = "machine forbidden() -> u64 crashes? Trap { crash Trap; }
        const SKIPPED: u64 = match false { true -> forbidden(), _ -> 7u64 };
        machine main() -> u64 { SKIPPED }";
    let mut typed = typed_source(skipped);
    let entry = typed.realized_machine_named("main").unwrap().symbol;
    let mut accounting = SourceCompletionAccounting::default();
    let Ok(_) = evaluate_with_reaches(&mut typed, request(&[entry]), None, &mut accounting) else {
        panic!("unreachable crashing arm in constant initializer must be admitted");
    };

    let taken = "machine forbidden() -> u64 crashes? Trap { crash Trap; }
        const TAKEN: u64 = match true { true -> forbidden(), _ -> 7u64 };
        machine main() -> u64 { TAKEN }";
    let mut typed = typed_source(taken);
    let entry = typed.realized_machine_named("main").unwrap().symbol;
    let mut accounting = SourceCompletionAccounting::default();
    let Err(errors) = evaluate_with_reaches(&mut typed, request(&[entry]), None, &mut accounting)
    else {
        panic!("reachable crashing arm in constant initializer must be refused");
    };
    assert!(
        errors.iter().any(|error| {
            error
                .message
                .contains("no crash route can occur before execution")
        }),
        "expected build-time crash-admission refusal for reachable arm, got {errors:?}"
    );
}

#[test]
fn guarded_crash_route_array_extents_and_multi_cause_constants_check_each_cause() {
    let valid_extent = "machine guarded(x: u64) -> u64 reaches none crashes? Trap x == 0u64 { x }
        machine main() -> u64 {
            mutable values: [u8; guarded(3u64)];
            values[0u64] = 1u8;
            values.length
        }";
    let mut typed = typed_source(valid_extent);
    let entry = typed.realized_machine_named("main").unwrap().symbol;
    let mut accounting = SourceCompletionAccounting::default();
    evaluate_with_reaches(&mut typed, request(&[entry]), None, &mut accounting)
        .expect("array extent with disproved guarded crash route must be admitted");

    let invalid_extent = "machine guarded(x: u64) -> u64 reaches none crashes? Trap x == 0u64 { x }
        machine main() -> u64 {
            mutable values: [u8; guarded(0u64)];
            values.length
        }";
    let mut typed = typed_source(invalid_extent);
    let entry = typed.realized_machine_named("main").unwrap().symbol;
    let mut accounting = SourceCompletionAccounting::default();
    let Err(errors) = evaluate_with_reaches(&mut typed, request(&[entry]), None, &mut accounting)
    else {
        panic!("array extent with possible guarded crash route must be refused");
    };
    assert!(
        errors.iter().any(|error| {
            error.refusal_kind
                == Some(diagnostics::RefusalKind::Driver(
                    diagnostics::DriverRefusalKind::ConstArgumentEvaluationFailed,
                ))
                && error
                    .message
                    .contains("no crash route can occur before execution")
        }),
        "expected build-time crash-admission refusal for array extent, got {errors:?}"
    );

    let both_impossible = "machine dual(x: u8, y: u8) -> u8 reaches none crashes? Trap x == 0 crashes? Abort y == 0 { x }
        const SAFE: u8 = dual(3u8, 4u8);
        machine main() -> u8 { SAFE }";
    let mut typed = typed_source(both_impossible);
    let entry = typed.realized_machine_named("main").unwrap().symbol;
    let mut accounting = SourceCompletionAccounting::default();
    evaluate_with_reaches(&mut typed, request(&[entry]), None, &mut accounting)
        .expect("constant disproving both Trap and Abort routes must be admitted");

    let abort_possible = "machine dual(x: u8, y: u8) -> u8 reaches none crashes? Trap x == 0 crashes? Abort y == 0 { x }
        const UNSAFE: u8 = dual(3u8, 0u8);
        machine main() -> u8 { UNSAFE }";
    let mut typed = typed_source(abort_possible);
    let entry = typed.realized_machine_named("main").unwrap().symbol;
    let mut accounting = SourceCompletionAccounting::default();
    let Err(errors) = evaluate_with_reaches(&mut typed, request(&[entry]), None, &mut accounting)
    else {
        panic!("constant with possible Abort route must be refused even when Trap is disproved");
    };
    assert!(
        errors.iter().any(|error| {
            error.message.contains("Abort")
                && error
                    .message
                    .contains("no crash route can occur before execution")
        }),
        "expected Abort build-time crash-admission refusal, got {errors:?}"
    );
}

/// Independent calls that one evaluation round can freeze together, and one
/// call (`bump`) whose callee the checker refuses: `value + 1u8` can
/// overflow, and `crashes none` promises it does not.
const SIBLINGS: &str = "machine first() -> u32 { 3u32 }
    machine second() -> u32 { 5u32 }
    machine third(value: u32) -> u32 { value }
    machine bump(value: u8) -> u8 { value + 1u8 }";

fn untargeted() -> crate::compile_time_invocations::InvocationTarget<'static> {
    crate::compile_time_invocations::InvocationTarget {
        name: None,
        layout_target: None,
        carrier_layout: None,
        address_model: None,
    }
}

fn layout_facts(profile: &str, pointer_size: u64) -> layout_plans::LayoutTargetFacts {
    layout_plans::LayoutTargetFacts {
        profile: profile.into(),
        pointer_size,
        pointer_alignment: pointer_size,
        case_tag_size: 4,
        case_tag_alignment: 4,
        little_endian: true,
    }
}

/// The generated caller and charged work units of each invocation, in the
/// order the invocations ran.
fn charges(accounting: &SourceCompletionAccounting) -> Vec<(symbols::SymbolHandle, u64)> {
    accounting
        .receipts()
        .iter()
        .map(|record| {
            let PureEvaluationRecord::Invocation(receipt) = record else {
                panic!("a source invocation")
            };
            (receipt.caller(), receipt.usage().total_units())
        })
        .collect()
}

#[test]
fn calls_frozen_together_are_still_judged_run_and_charged_alone() {
    use crate::compile_time_invocations::PreparedBuildMachineProgram;
    use build_model::values::BuildTimeValue;

    let typed = typed_source(SIBLINGS);
    let machine = |name: &str| typed.realized_machine_named(name).unwrap().symbol;
    let calls = [
        ("first", Vec::new()),
        ("second", Vec::new()),
        ("third", vec![BuildTimeValue::Int(7)]),
    ];
    let alone = PreparedBuildMachineProgram::prepare(&typed, None).unwrap();
    let mut shared = PreparedBuildMachineProgram::prepare(&typed, None).unwrap();
    let plans = calls
        .iter()
        .map(|(name, arguments)| {
            shared
                .plan_entry(machine(name), machine(name), arguments)
                .unwrap()
        })
        .collect::<Vec<_>>();
    shared.share_round_calls(plans.clone());
    assert_eq!(shared.shared_caller_groups(), [(None, 3)]);

    let mut shared_accounting = SourceCompletionAccounting::default();
    let mut alone_accounting = SourceCompletionAccounting::default();
    let mut frozen = Vec::new();
    for (plan, (name, arguments)) in plans.iter().zip(&calls) {
        let entry = shared
            .judge_shared(plan)
            .expect("the round froze this call's caller");
        frozen.push(Arc::clone(entry.accepted().source()));
        let value = entry
            .invoke_recorded(untargeted(), &mut shared_accounting)
            .unwrap();
        let expected = alone
            .prepare_entry(machine(name), machine(name), arguments)
            .unwrap()
            .invoke_recorded(untargeted(), &mut alone_accounting)
            .unwrap();
        assert_eq!(value, expected, "{name}");
    }
    assert!(
        frozen
            .windows(2)
            .all(|pair| Arc::ptr_eq(&pair[0], &pair[1])),
        "the three calls were judged in one frozen copy"
    );
    // A caller serves one value: the same plan asked again finds none.
    assert!(shared.judge_shared(&plans[0]).is_none());

    // Each call kept its own generated caller and receipt, and was charged
    // exactly what it is charged alone.
    let shared_charges = charges(&shared_accounting);
    let mut callers = shared_charges
        .iter()
        .map(|(caller, _)| (caller.arena_index(), caller.generation()))
        .collect::<Vec<_>>();
    callers.sort_unstable();
    callers.dedup();
    assert_eq!(callers.len(), calls.len());
    let units = |charges: &[(symbols::SymbolHandle, u64)]| {
        charges.iter().map(|(_, units)| *units).collect::<Vec<_>>()
    };
    assert_eq!(units(&shared_charges), units(&charges(&alone_accounting)));
    assert!(shared_charges.iter().all(|(_, units)| *units > 0));
    shared_accounting.validate_charges().unwrap();
    alone_accounting.validate_charges().unwrap();
}

#[test]
fn a_refused_call_frozen_with_its_siblings_reports_what_it_reports_alone() {
    use crate::compile_time_invocations::PreparedBuildMachineProgram;
    use build_model::values::BuildTimeValue;

    let typed = typed_source(SIBLINGS);
    let machine = |name: &str| typed.realized_machine_named(name).unwrap().symbol;
    let bump = machine("bump");
    let alone = PreparedBuildMachineProgram::prepare(&typed, None)
        .unwrap()
        .prepare_entry(bump, bump, &[BuildTimeValue::Int(1)])
        .err()
        .expect("the checker refuses `bump` alone");
    let mut shared = PreparedBuildMachineProgram::prepare(&typed, None).unwrap();
    let plans = [
        shared
            .plan_entry(machine("first"), machine("first"), &[])
            .unwrap(),
        shared
            .plan_entry(bump, bump, &[BuildTimeValue::Int(1)])
            .unwrap(),
        shared
            .plan_entry(machine("second"), machine("second"), &[])
            .unwrap(),
    ];
    shared.share_round_calls(plans.to_vec());
    assert_eq!(shared.shared_caller_groups(), [(None, 3)]);
    // In round order: the sibling before the refusal, the refusal, and the
    // sibling after it. The refusal neither hides nor replaces either one.
    let mut accounting = SourceCompletionAccounting::default();
    let before = shared.prepare_planned(&plans[0]).unwrap();
    assert_eq!(
        before.invoke_recorded(untargeted(), &mut accounting),
        Ok(BuildTimeValue::Int(3))
    );
    assert_eq!(shared.prepare_planned(&plans[1]).err(), Some(alone));
    let after = shared.prepare_planned(&plans[2]).unwrap();
    assert_eq!(
        after.invoke_recorded(untargeted(), &mut accounting),
        Ok(BuildTimeValue::Int(5))
    );
    assert!(Arc::ptr_eq(
        before.accepted().source(),
        after.accepted().source()
    ));
    assert_eq!(accounting.receipts().len(), 2);
    accounting.validate_charges().unwrap();
}

#[test]
fn a_refused_constant_in_a_shared_round_keeps_its_own_diagnostics() {
    // All three initializers are ready together. BAD must report its isolated
    // diagnostic after GOOD runs, even if LATER has already finished checking.
    let text = "const GOOD: u32 = good();
        machine good() -> u32 { 3u32 }
        const BAD: u8 = bump(255u8);
        machine bump(value: u8) -> u8 { value + 1u8 }
        const LATER: u32 = good();
        machine main() -> u32 { let held: u8 = BAD; let later: u32 = LATER; GOOD }
        machine only_bad() -> u8 { BAD }";
    let run = |entry: &str| {
        let mut typed = typed_source(text);
        let entry = typed.realized_machine_named(entry).unwrap().symbol;
        let mut accounting = SourceCompletionAccounting::default();
        let diagnostics = evaluate(&mut typed, request(&[entry]), None, &mut accounting)
            .expect_err("the checker refuses `bump`");
        accounting.validate_charges().unwrap();
        (
            diagnostics,
            evaluations(&typed, &accounting),
            charges(&accounting),
        )
    };
    let alone = run("only_bad").0;
    assert_eq!(
        alone[0].refusal_kind,
        Some(diagnostics::RefusalKind::Checking(
            diagnostics::CheckingRefusalKind::UnprovedOperationSafety
        ))
    );
    let serial = run("main");
    assert_eq!(serial.0, alone);
    assert_eq!(serial.1, [("GOOD".to_owned(), 3)]);
    let workers = worker_budget::ExecutionBudget::with_workers(3).unwrap();
    assert_eq!(workers.run(|| run("main")), serial);
}

#[test]
fn calls_for_different_deployments_are_never_frozen_together() {
    use crate::compile_time_invocations::PreparedBuildMachineProgram;

    let typed = typed_source(SIBLINGS);
    let machine = |name: &str| typed.realized_machine_named(name).unwrap().symbol;
    let x86 = layout_facts("linux_x86_64", 8);
    let arm = layout_facts("linux_arm64", 8);
    let mut shared = PreparedBuildMachineProgram::prepare(&typed, None).unwrap();
    let first = shared
        .plan_entry(machine("first"), machine("first"), &[])
        .unwrap();
    let second = shared
        .plan_entry(machine("second"), machine("second"), &[])
        .unwrap();
    shared.share_round_calls(vec![
        first.clone().for_target(&x86),
        first.clone().for_target(&arm),
        second.clone().for_target(&x86),
        second.for_target(&arm),
        // Alone in its partition, so nothing is frozen for it.
        first.clone(),
    ]);
    assert_eq!(
        shared.shared_caller_groups(),
        [
            (Some("linux_x86_64".to_owned()), 2),
            (Some("linux_arm64".to_owned()), 2),
        ]
    );
    // A call takes only a caller frozen for its own deployment's exact
    // facts: not an untargeted one, not another profile's, and not the same
    // profile with other facts.
    assert!(shared.judge_shared(&first).is_none());
    for other in [
        layout_facts("linux_x86_64", 4),
        layout_facts("windows_x86_64", 8),
    ] {
        assert!(
            shared
                .judge_shared(&first.clone().for_target(&other))
                .is_none()
        );
    }
    let on_x86 = shared
        .judge_shared(&first.clone().for_target(&x86))
        .expect("the caller frozen for `first` on x86");
    let on_arm = shared
        .judge_shared(&first.clone().for_target(&arm))
        .expect("the caller frozen for `first` on arm");
    assert!(!Arc::ptr_eq(
        on_x86.accepted().source(),
        on_arm.accepted().source()
    ));
    assert!(shared.judge_shared(&first.for_target(&x86)).is_none());
}

#[test]
fn one_round_freezes_the_callers_of_its_constants_and_its_arguments() {
    // Two constants and two array extents read nothing of each other, so
    // they settle in one round. A call judged alone gets its own copy of
    // the round's program, so two such calls get the same caller handle;
    // callers frozen together in one copy get distinct handles.
    let text = "const LEFT: u64 = left();
        machine left() -> u64 { 2u64 }
        const RIGHT: u64 = right();
        machine right() -> u64 { 3u64 }
        machine width() -> u64 { 4u64 }
        machine depth() -> u64 { 5u64 }
        machine main(wide: @[u8; width()], deep: @[u8; depth()]) -> u64 {
            let left: u64 = LEFT;
            RIGHT
        }";
    let mut typed = typed_source(text);
    let entry = typed.realized_machine_named("main").unwrap().symbol;
    let mut accounting = SourceCompletionAccounting::default();
    let EvaluatedValues {
        inputs: values,
        constant_reaches,
        ..
    } = evaluate_with_reaches(&mut typed, request(&[entry]), None, &mut accounting).unwrap();
    let mut evaluated = evaluations(&typed, &accounting);
    evaluated.sort();
    assert_eq!(
        evaluated,
        [("LEFT", 2), ("RIGHT", 3), ("main", 4), ("main", 5)]
            .map(|(name, value)| (name.to_owned(), value)),
    );
    let callers_of = |requesters: &[&str]| {
        let mut callers = accounting
            .receipts()
            .iter()
            .filter_map(|record| match record {
                PureEvaluationRecord::Invocation(receipt)
                    if requesters.contains(&typed.symbols.name(receipt.requester())) =>
                {
                    Some((
                        receipt.caller().arena_index(),
                        receipt.caller().generation(),
                    ))
                }
                _ => None,
            })
            .collect::<Vec<_>>();
        callers.sort_unstable();
        callers.dedup();
        callers.len()
    };
    assert_eq!(callers_of(&["LEFT", "RIGHT"]), 2);
    assert_eq!(callers_of(&["main"]), 2);
    accounting.validate_charges().unwrap();
    validate_constant_evaluations(&typed, &accounting, &constant_reaches).unwrap();
    prepare_typed_trees(typed, &values, &[]).unwrap();
}

#[test]
fn const_arguments_on_type_applications_support_domains_and_dependent_parameters() {
    let check = |text: &str| -> Result<(), String> {
        let package = semantic_vocabulary::PackageKeyIdentity::from_digest([0x52; 32]).unwrap();
        let mut sources = crate::source_inputs::SourceMap::default();
        let source = sources
            .add_checked_instance(
                "constants/main.omg".into(),
                text,
                "constants".into(),
                Some(package),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                DependencyScope::Product,
            )
            .source_id;
        let tokens = frontend_fixture::Lexer::new(text).tokenize().unwrap();
        let syntax = frontend_fixture::parse_syntax_trees_with_id(source, &tokens).unwrap();
        let mut req_res = resolution::ResolutionRequest::new(syntax);
        req_res.sources = Some(Arc::new(sources));
        let resolved = resolution::test_support::resolve_complete(req_res).unwrap();
        let mut program =
            typing::lower_symbol_resolved_trees(&resolved).map_err(|error| error.message)?;
        PreCheckEvaluation::defer_declared_requests(&mut program)
            .map_err(|errors| diagnostics::join_messages(&errors))?;
        let entry = program.realized_machine_named("main").unwrap().symbol;
        let entries = [entry];
        let req = request(&entries);
        let mut accounting = SourceCompletionAccounting::default();
        let values = evaluate(&mut program, req, None, &mut accounting)
            .map_err(|errors| diagnostics::join_messages(&errors))?;
        let prepared = prepare_typed_trees(program, &values, &[])
            .map_err(|errors| diagnostics::join_messages(&errors))?;
        crate::test_support::judge_terminal_source(
            prepared,
            req,
            terminal_codec::TerminalPublication::Invocation,
        )
        .map(|_| ())
        .map_err(|errors| diagnostics::join_messages(&errors))
    };

    // Domain-qualified const parameter on a generic data type: call, cast, and
    // evaluated constant all pass; predicate failure, missing domain, and bare
    // literal all refuse.
    for (label, source) in [
        (
            "domain_call",
            "domain u8::Positive requires self > 0u8;
             data Box<const N: u8 in Positive> { value: u8; }
             machine cap() -> u8 in Positive { 4u8 as +Positive }
             machine main(x: Box<cap()>) -> u8 { x.value }",
        ),
        (
            "domain_cast",
            "domain u8::Positive requires self > 0u8;
             data Box<const N: u8 in Positive> { value: u8; }
             machine main(x: Box<4u8 as +Positive>) -> u8 { x.value }",
        ),
        (
            "dep_type_param_u8",
            "data Box<T, const N: T> { value: T; }
             machine cap() -> u8 { 4u8 }
             machine main(x: Box<u8, cap()>) -> u8 { x.value }",
        ),
        (
            "dep_type_param_bool",
            "data Box<T, const N: T> { value: T; }
             machine flag() -> bool { true }
             machine main(x: Box<bool, flag()>) -> bool { x.value }",
        ),
        (
            "dep_domain_carrier_param",
            "domain<T, const N: T> T::At<N>;
             machine cap() -> u32 { 4u32 }
             machine main(x: u32 in At<(cap())>) -> u32 in At<4> { x }",
        ),
    ] {
        if let Err(reason) = check(source) {
            panic!("positive case `{label}` should pass, failed with: {reason}");
        }
    }

    for (label, source) in [
        (
            "domain_predicate_false",
            "domain u8::Positive requires self > 0u8;
             data Box<const N: u8 in Positive> { value: u8; }
             machine main(x: Box<0u8 as +Positive>) -> u8 { x.value }",
        ),
        (
            "domain_missing_from_call",
            "domain u8::Positive requires self > 0u8;
             data Box<const N: u8 in Positive> { value: u8; }
             machine plain() -> u8 { 4u8 }
             machine main(x: Box<plain()>) -> u8 { x.value }",
        ),
        (
            "domain_bare_literal",
            "domain u8::Positive requires self > 0u8;
             data Box<const N: u8 in Positive> { value: u8; }
             machine main(x: Box<4u8>) -> u8 { x.value }",
        ),
        (
            "dep_type_param_mismatch",
            "data Box<T, const N: T> { value: T; }
             machine flag() -> bool { true }
             machine main(x: Box<u8, flag()>) -> u8 { x.value }",
        ),
    ] {
        assert!(
            check(source).is_err(),
            "negative case `{label}` must be refused"
        );
    }
}

#[test]
fn const_arguments_on_machine_applications_support_domains_dependencies_and_computed_constants() {
    let check = |text: &str| -> Result<(), String> {
        let mut program = typed_source(text);
        let entry = program.realized_machine_named("main").unwrap().symbol;
        let entries = [entry];
        let req = request(&entries);
        let mut accounting = SourceCompletionAccounting::default();
        let values = evaluate(&mut program, req, None, &mut accounting)
            .map_err(|errors| diagnostics::join_messages(&errors))?;
        let prepared = prepare_typed_trees(program, &values, &[])
            .map_err(|errors| diagnostics::join_messages(&errors))?;
        crate::test_support::judge_terminal_source(
            prepared,
            req,
            terminal_codec::TerminalPublication::Invocation,
        )
        .map(|_| ())
        .map_err(|errors| diagnostics::join_messages(&errors))
    };

    for (label, source) in [
        (
            "call_const_arg",
            "machine cap() -> u8 { 4u8 }
             machine bump<const N: u8>() -> u8 { N }
             machine main() -> u8 { bump::<cap()>() }",
        ),
        (
            "domain_call",
            "domain u8::Positive requires self > 0u8;
             machine cap() -> u8 in Positive { 4u8 as +Positive }
             machine bump<const N: u8 in Positive>() -> u8 in Positive { N }
             machine main() -> u8 in Positive { bump::<cap()>() }",
        ),
        (
            "domain_cast",
            "domain u8::Positive requires self > 0u8;
             machine bump<const N: u8 in Positive>() -> u8 in Positive { N }
             machine main() -> u8 in Positive { bump::<4u8 as +Positive>() }",
        ),
        (
            "dep_type_param_u8",
            "machine cap() -> u8 { 4u8 }
             machine pick<T, const N: T>() -> T { N }
             machine main() -> u8 { pick::<u8, cap()>() }",
        ),
        (
            "dep_type_param_bool",
            "machine flag() -> bool { true }
             machine pick<T, const N: T>() -> T { N }
             machine main() -> bool { pick::<bool, flag()>() }",
        ),
        (
            "const_from_call",
            "machine calc() -> u8 { 4u8 }
             const LIMIT: u8 = calc();
             machine bump<const N: u8>() -> u8 { N }
             machine main() -> u8 { bump::<LIMIT>() }",
        ),
        (
            "const_from_call_in_const",
            "machine calc() -> u8 { 4u8 }
             const LIMIT: u8 = calc();
             machine bump<const N: u8>() -> u8 { N }
             const RESULT: u8 = bump::<LIMIT>();
             machine main() -> u8 { RESULT }",
        ),
        (
            "const_from_call_in_expr",
            "machine calc() -> u8 { 4u8 }
             const LIMIT: u8 = calc();
             machine bump<const N: u8>() -> u8 { N }
             machine main() -> u8 { bump::<LIMIT + 1u8>() }",
        ),
        (
            "domain_const_from_call",
            "domain u8::Positive requires self > 0u8;
             machine cap() -> u8 in Positive { 4u8 as +Positive }
             const LIMIT: u8 in Positive = cap();
             machine bump<const N: u8 in Positive>() -> u8 in Positive { N }
             machine main() -> u8 in Positive { bump::<LIMIT>() }",
        ),
        (
            "dep_const_from_call",
            "machine calc() -> u8 { 4u8 }
             const LIMIT: u8 = calc();
             machine pick<T, const N: T>() -> T { N }
             machine main() -> u8 { pick::<u8, LIMIT>() }",
        ),
    ] {
        if let Err(reason) = check(source) {
            panic!("positive case `{label}` should pass, failed with: {reason}");
        }
    }

    for (label, source) in [
        (
            "domain_predicate_false",
            "domain u8::Positive requires self > 0u8;
             machine bump<const N: u8 in Positive>() -> u8 in Positive { N }
             machine main() -> u8 in Positive { bump::<0u8 as +Positive>() }",
        ),
        (
            "domain_missing_from_call",
            "domain u8::Positive requires self > 0u8;
             machine plain() -> u8 { 4u8 }
             machine bump<const N: u8 in Positive>() -> u8 in Positive { N }
             machine main() -> u8 in Positive { bump::<plain()>() }",
        ),
        (
            "domain_bare_literal",
            "domain u8::Positive requires self > 0u8;
             machine bump<const N: u8 in Positive>() -> u8 in Positive { N }
             machine main() -> u8 in Positive { bump::<4u8>() }",
        ),
        (
            "domain_missing_from_const",
            "domain u8::Positive requires self > 0u8;
             machine calc() -> u8 { 4u8 }
             const PLAIN: u8 = calc();
             machine bump<const N: u8 in Positive>() -> u8 in Positive { N }
             machine main() -> u8 in Positive { bump::<PLAIN>() }",
        ),
        (
            "dep_type_param_mismatch",
            "machine flag() -> bool { true }
             machine pick<T, const N: T>() -> T { N }
             machine main() -> u8 { pick::<u8, flag()>() }",
        ),
        (
            "dep_const_from_call_mismatch",
            "machine flag() -> bool { true }
             const FLAG: bool = flag();
             machine pick<T, const N: T>() -> T { N }
             machine main() -> u8 { pick::<u8, FLAG>() }",
        ),
    ] {
        assert!(
            check(source).is_err(),
            "negative case `{label}` must be refused"
        );
    }
}

#[test]
fn static_argument_canonicalization_uses_checked_evidence_for_predicates_and_preserves_literals() {
    let check = |text: &str| -> Result<(), String> {
        let package = semantic_vocabulary::PackageKeyIdentity::from_digest([0x53; 32]).unwrap();
        let mut sources = crate::source_inputs::SourceMap::default();
        let source = sources
            .add_checked_instance(
                "constants/main.omg".into(),
                text,
                "constants".into(),
                Some(package),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                DependencyScope::Product,
            )
            .source_id;
        let tokens = frontend_fixture::Lexer::new(text)
            .tokenize()
            .map_err(|error| format!("{error:?}"))?;
        let syntax = frontend_fixture::parse_syntax_trees_with_id(source, &tokens)
            .map_err(|error| format!("{error:?}"))?;
        let mut req_res = resolution::ResolutionRequest::new(syntax);
        req_res.sources = Some(Arc::new(sources));
        let resolved = resolution::test_support::resolve_complete(req_res)
            .map_err(|errors| diagnostics::join_messages(&errors))?;
        let mut program =
            typing::lower_symbol_resolved_trees(&resolved).map_err(|error| error.message)?;
        PreCheckEvaluation::defer_declared_requests(&mut program)
            .map_err(|errors| diagnostics::join_messages(&errors))?;
        let entry = program.realized_machine_named("main").unwrap().symbol;
        let entries = [entry];
        let req = request(&entries);
        let mut accounting = SourceCompletionAccounting::default();
        let values = evaluate(&mut program, req, None, &mut accounting)
            .map_err(|errors| diagnostics::join_messages(&errors))?;
        let prepared = prepare_typed_trees(program, &values, &[])
            .map_err(|errors| diagnostics::join_messages(&errors))?;
        crate::test_support::judge_terminal_source(
            prepared,
            req,
            terminal_codec::TerminalPublication::Invocation,
        )
        .map(|_| ())
        .map_err(|errors| diagnostics::join_messages(&errors))
    };

    for (label, source) in [
        (
            "record_requires_literal",
            "data Pair [copy] requires lo < hi { lo: u8; hi: u8; }
             data Holder<const P: Pair> { tag: u8; }
             machine main(h: Holder<(Pair { lo: 1u8, hi: 5u8 })>) -> u8 { h.tag }",
        ),
        (
            "record_requires_named_const",
            "data Pair [copy] requires lo < hi { lo: u8; hi: u8; }
             const GOOD: Pair = Pair { lo: 1u8, hi: 5u8 };
             data Holder<const P: Pair> { tag: u8; }
             machine main(h: Holder<GOOD>) -> u8 { h.tag }",
        ),
        (
            "record_requires_computed_call",
            "data Pair [copy] requires lo < hi { lo: u8; hi: u8; }
             machine make_pair() -> Pair { Pair { lo: 2u8, hi: 9u8 } }
             data Holder<const P: Pair> { tag: u8; }
             machine main(h: Holder<make_pair()>) -> u8 { h.tag }",
        ),
        (
            "record_requires_with_unrelated_operator_spelling",
            "data Other { id: u8; }
             machine cmp_other(a: Other, b: Other) -> bool { a.id < b.id }
             data Pair [copy] requires lo < hi { lo: u8; hi: u8; }
             data Holder<const P: Pair> { tag: u8; }
             machine main(h: Holder<(Pair { lo: 1u8, hi: 5u8 })>) -> u8 { h.tag }",
        ),
        (
            "case_domain_payload_literal",
            "domain u8::Positive requires self > 0u8;
             data Choice [copy] {
                 case Pos(n: u8 in Positive);
                 case Zero;
             }
             data Tag<const C: Choice> { tag: u8; }
             machine main(t: Tag<(Choice::Pos { n: 3u8 as +Positive })>) -> u8 { t.tag }",
        ),
        (
            "nested_domain_field_in_record",
            "domain u8::Positive requires self > 0u8;
             data PosWrap [copy] { value: u8 in Positive; }
             data Wrap<const W: PosWrap> { tag: u8; }
             machine main(w: Wrap<(PosWrap { value: 3u8 as +Positive })>) -> u8 { w.tag }",
        ),
        (
            "array_of_domain_elements",
            "domain u8::Positive requires self > 0u8;
             data ArrWrap<const A: [u8 in Positive; 2]> { tag: u8; }
             machine main(w: ArrWrap<([1u8 as +Positive, 2u8 as +Positive])>) -> u8 { w.tag }",
        ),
        (
            "indexed_domain_arg",
            "domain<const M: u8> u8::Below<M> requires self < M;
             data Hold<const N: u8 in Below<5u8>> { tag: u8; }
             machine main(h: Hold<3u8 as +Below<5u8>>) -> u8 { h.tag }",
        ),
        (
            "substituted_record_carrier",
            "data Pair [copy] requires lo < hi { lo: u8; hi: u8; }
             data SubstHold<T, const V: T> { tag: u8; }
             machine main(h: SubstHold<Pair, (Pair { lo: 1u8, hi: 5u8 })>) -> u8 { h.tag }",
        ),
        (
            "predicate_free_literal_and_primitive_normalization",
            "data Plain [copy] { x: u8; y: u8; }
             const N: u8 = 4u8;
             data Boxed<const K: u8> { tag: u8; }
             data PlainHolder<const P: Plain> { tag: u8; }
             machine main(a: Boxed<1 + 2>, b: Boxed<N>, c: PlainHolder<(Plain { x: 1u8, y: 2u8 })>) -> u8 {
                 a.tag
             }",
        ),
    ] {
        if let Err(reason) = check(source) {
            panic!("positive case `{label}` should pass, failed with: {reason}");
        }
    }

    for (label, source) in [
        (
            "record_requires_false_literal",
            "data Pair [copy] requires lo < hi { lo: u8; hi: u8; }
             data Holder<const P: Pair> { tag: u8; }
             machine main(h: Holder<(Pair { lo: 5u8, hi: 1u8 })>) -> u8 { h.tag }",
        ),
        (
            "record_requires_false_named_const",
            "data Pair [copy] requires lo < hi { lo: u8; hi: u8; }
             const BAD: Pair = Pair { lo: 5u8, hi: 1u8 };
             data Holder<const P: Pair> { tag: u8; }
             machine main(h: Holder<BAD>) -> u8 { h.tag }",
        ),
        (
            "record_requires_false_computed_call",
            "data Pair [copy] requires lo < hi { lo: u8; hi: u8; }
             machine bad_pair() -> Pair { Pair { lo: 9u8, hi: 2u8 } }
             data Holder<const P: Pair> { tag: u8; }
             machine main(h: Holder<bad_pair()>) -> u8 { h.tag }",
        ),
        (
            "case_domain_payload_false_literal",
            "domain u8::Positive requires self > 0u8;
             data Choice [copy] {
                 case Pos(n: u8 in Positive);
                 case Zero;
             }
             data Tag<const C: Choice> { tag: u8; }
             machine main(t: Tag<(Choice::Pos { n: 0u8 as +Positive })>) -> u8 { t.tag }",
        ),
        (
            "nested_domain_field_false",
            "domain u8::Positive requires self > 0u8;
             data PosWrap [copy] { value: u8 in Positive; }
             data Wrap<const W: PosWrap> { tag: u8; }
             machine main(w: Wrap<(PosWrap { value: 0u8 as +Positive })>) -> u8 { w.tag }",
        ),
        (
            "nested_domain_field_missing_cast",
            "domain u8::Positive requires self > 0u8;
             data PosWrap [copy] { value: u8 in Positive; }
             data Wrap<const W: PosWrap> { tag: u8; }
             machine main(w: Wrap<(PosWrap { value: 3u8 })>) -> u8 { w.tag }",
        ),
        (
            "array_of_domain_elements_false",
            "domain u8::Positive requires self > 0u8;
             data ArrWrap<const A: [u8 in Positive; 2]> { tag: u8; }
             machine main(w: ArrWrap<([1u8 as +Positive, 0u8 as +Positive])>) -> u8 { w.tag }",
        ),
        (
            "indexed_domain_false",
            "domain<const M: u8> u8::Below<M> requires self < M;
             data Hold<const N: u8 in Below<5u8>> { tag: u8; }
             machine main(h: Hold<5u8 as +Below<5u8>>) -> u8 { h.tag }",
        ),
        (
            "substituted_record_carrier_false",
            "data Pair [copy] requires lo < hi { lo: u8; hi: u8; }
             data SubstHold<T, const V: T> { tag: u8; }
             machine main(h: SubstHold<Pair, (Pair { lo: 5u8, hi: 1u8 })>) -> u8 { h.tag }",
        ),
        (
            "primitive_overflow_refused",
            "data Boxed<const K: u8> { tag: u8; }
             machine main(b: Boxed<255 + 1>) -> u8 { b.tag }",
        ),
        (
            "primitive_zero_divisor_refused",
            "data Boxed<const K: u8> { tag: u8; }
             machine main(b: Boxed<4 / 0>) -> u8 { b.tag }",
        ),
        (
            "carrier_mismatch_refused",
            "const BIG: u32 = 4u32;
             data Boxed<const K: u8> { tag: u8; }
             machine main(b: Boxed<BIG>) -> u8 { b.tag }",
        ),
    ] {
        assert!(
            check(source).is_err(),
            "negative case `{label}` must be refused"
        );
    }
}

fn typed_source_with_code_layout(text: &str) -> TypedTrees {
    let package = semantic_vocabulary::PackageKeyIdentity::from_digest([0x52; 32]).unwrap();
    let code_layout_path = crate::test_support::fixture_repository::root()
        .join("source/library/core/hardware/code_layout.omg");
    let code_layout_text = std::fs::read_to_string(&code_layout_path).unwrap();
    let mut sources = crate::source_inputs::SourceMap::default();
    let core_source = sources
        .add_checked_instance(
            "core/hardware/code_layout.omg".into(),
            code_layout_text.as_str(),
            "core".into(),
            None,
            source_admission::SourceOrigin::Toolchain,
            source_admission::SourceResolutionStratum::Base,
            DependencyScope::Product,
        )
        .source_id;
    let user_source = sources
        .add_checked_instance(
            "constants/main.omg".into(),
            text,
            "constants".into(),
            Some(package),
            source_admission::SourceOrigin::User,
            source_admission::SourceResolutionStratum::Base,
            DependencyScope::Product,
        )
        .source_id;
    let core_tokens = frontend_fixture::Lexer::new(&code_layout_text)
        .tokenize()
        .unwrap();
    let mut syntax =
        frontend_fixture::parse_syntax_trees_with_id(core_source, &core_tokens).unwrap();
    let user_tokens = frontend_fixture::Lexer::new(text).tokenize().unwrap();
    frontend_fixture::parse(&mut syntax, user_source, &user_tokens).unwrap();
    let mut request = resolution::ResolutionRequest::new(syntax);
    request.sources = Some(Arc::new(sources));
    let resolved = resolution::test_support::resolve_complete(request).unwrap();
    let mut typed = typing::lower_symbol_resolved_trees(&resolved).unwrap();
    PreCheckEvaluation::defer_declared_requests(&mut typed).unwrap();
    typed
}

#[test]
fn transitive_code_layout_in_constants_and_const_arguments_refuses_before_lowering() {
    let run = |source: &str| {
        let mut program = typed_source_with_code_layout(source);
        let entry = program.realized_machine_named("main").unwrap().symbol;
        let entries = [entry];
        let request = request(&entries);
        let mut accounting = SourceCompletionAccounting::default();
        evaluate(&mut program, request, None, &mut accounting)
    };

    for (label, source) in [
        (
            "helper_in_const_initializer",
            "machine selected(v: u64) -> u64 { v }
             machine query() -> u64 { code_layout::<selected>(); 1u64 }
             const OBSERVED: u64 = query();
             machine main() -> u64 { OBSERVED }",
        ),
        (
            "nested_helper_in_const_initializer",
            "machine selected(v: u64) -> u64 { v }
             machine leaf() -> u64 { code_layout::<selected>(); 1u64 }
             machine middle() -> u64 { leaf() }
             const OBSERVED: u64 = middle();
             machine main() -> u64 { OBSERVED }",
        ),
        (
            "helper_in_computed_array_extent",
            "machine selected(v: u64) -> u64 { v }
             machine extent() -> u64 { code_layout::<selected>(); 2u64 }
             data Buffer { bytes: [u8; extent()]; }
             machine main(buf: Buffer) -> u8 { buf.bytes[0] }",
        ),
        (
            "helper_in_const_type_argument",
            "machine selected(v: u64) -> u64 { v }
             machine count() -> u8 { code_layout::<selected>(); 2u8 }
             data Holder<const N: u8> { tag: u8; }
             machine main(h: Holder<count()>) -> u8 { h.tag }",
        ),
    ] {
        let errors = run(source).expect_err(&format!("{label} must be refused"));
        let joined = diagnostics::join_messages(&errors);
        assert!(
            joined.contains(super::LATE_NATIVE_CODE_LAYOUT_ERROR),
            "{label} expected late native code-layout refusal, got: {joined}"
        );
    }

    let positive = "machine selected(v: u64) -> u64 { v }
        const PURE: u64 = 7u64;
        machine main() -> u64 { code_layout::<selected>(); PURE }";
    run(positive).expect("runtime-only code_layout must not block unrelated constants");
}

#[test]
fn failing_constant_preserves_its_own_error_when_unrelated_provider_reads_it() {
    let source = "machine bad_value() -> u8 { 255u8 + 1u8 }
        const OBSERVED: u8 = bad_value();
        boundary trait Witness {
            machine read() -> u8 reaches none;
        }
        CheckedWitness satisfies Witness {
            machine read() -> u8 { OBSERVED }
        }
        machine main() -> u8 { OBSERVED }";
    let mut program = typed_source(source);
    let entry = program.realized_machine_named("main").unwrap().symbol;
    let trait_symbol = program
        .traits()
        .iter()
        .find(|t| program.symbols.name(t.symbol) == "Witness")
        .unwrap()
        .symbol;
    let provider_symbol = program
        .conformances()
        .iter()
        .find(|c| program.symbols.name(c.symbol) == "CheckedWitness")
        .unwrap()
        .symbol;
    let entry_span = program.symbols.symbol_source_span(entry).unwrap();
    let entry_file = program.symbols.source_file(entry_span).unwrap().clone();
    let activation = source_admission::RetainedDeclaration::from_retained_parts(
        entry_file,
        entry_span.span,
        symbols::SymbolKind::Machine,
    )
    .unwrap();
    let origin =
        source_declarations::declaration_selection::BuildSelectionOrigin::from_retained_parts(
            activation.clone(),
            activation,
            entry_span.span,
            None,
        )
        .unwrap();
    let selection = provider_choice_inputs::ProviderSelection {
        target: None,
        subject: provider_choice_inputs::ProviderSelectionSubject::BoundaryTrait(
            provider_choice_inputs::ProviderSelectionIdentity {
                symbol: trait_symbol,
                application: Default::default(),
                applied: false,
                application_identity: None,
                package: None,
                canonical_path: "Witness".into(),
                authored_path: "Witness".into(),
            },
        ),
        provider_type: provider_choice_inputs::ProviderSelectionIdentity {
            symbol: provider_symbol,
            application: Default::default(),
            applied: false,
            application_identity: None,
            package: None,
            canonical_path: "CheckedWitness".into(),
            authored_path: "CheckedWitness".into(),
        },
        record_constants: Vec::new(),
        composition_mode: semantic_vocabulary::source_selections::CompositionMode::Fused,
        origin,
    };
    let entries = [entry];
    let providers = [selection];
    let mut accounting = SourceCompletionAccounting::default();
    let errors = evaluate_demanded_values(
        &mut program,
        &ValueDemand {
            deferred_subject_machines: None,
            compilation: request(&entries),
            constant_providers: crate::compile_time_invocations::ConstantProviderInputs {
                targets: &["windows_x86_64"],
                build: &providers,
                defaults: &[],
                native_bindings: &[],
            },
            layout_scopes: &[],
            authority: None,
            source_consent: None,
        },
        &mut accounting,
    )
    .err()
    .expect("overflowing constant must be refused");
    let joined = diagnostics::join_messages(&errors);
    assert!(
        joined.contains("may overflow `u8`") && !joined.contains("not supported yet"),
        "expected constant overflow refusal without unrelated-provider masking, got: {joined}"
    );
}

fn prepare_side_table_for_test(
    source_text: &str,
) -> (
    typing::TypedSyntaxProgram,
    prepared_source::side_table::PreparedSideTable,
) {
    let package = semantic_vocabulary::PackageKeyIdentity::from_digest([0x52; 32]).unwrap();
    let mut sources = crate::source_inputs::SourceMap::default();
    let source = sources
        .add_checked_instance(
            "constants/main.omg".into(),
            source_text,
            "constants".into(),
            Some(package),
            source_admission::SourceOrigin::User,
            source_admission::SourceResolutionStratum::Base,
            DependencyScope::Product,
        )
        .source_id;
    let tokens = frontend_fixture::Lexer::new(source_text)
        .tokenize()
        .unwrap();
    let syntax = frontend_fixture::parse_syntax_trees_with_id(source, &tokens).unwrap();
    let mut request = resolution::ResolutionRequest::new(syntax);
    request.sources = Some(Arc::new(sources));
    let resolved = resolution::resolve_to_side_table(request);
    assert!(
        resolved.is_ok(),
        "side-table resolution refused: {:?}",
        resolved.side_table.refusals()
    );
    let typed = typing::type_resolved_syntax_program(resolved);
    assert!(
        typed.is_ok(),
        "side-table typing refused: {:?}",
        typed.typed.refusals()
    );
    let prepared = typed_trees_to_prepared_typed_trees::prepare_syntax_side_table(
        &typed.ast,
        &typed.dense_index,
        &typed.resolved,
        &typed.typed,
    );
    assert!(
        prepared.is_ok(),
        "side-table preparation refused: {:?}",
        prepared.refusals()
    );
    (typed, prepared)
}

#[test]
fn constant_shift_left_large_count_succeeds() {
    use crate::compile_time_invocations::constants::side_table::evaluate_constants_from_side_tables;
    use crate::compile_time_invocations::side_table::SideTableContext;
    use prepared_source::side_table::PreparedConstValue;

    let source = "const M: u64 = (1u64 << 15) | (1u64 << 16) | (1u64 << 17);\n\
                  machine main() -> u64 { M }\n";
    let (typed, prepared) = prepare_side_table_for_test(source);
    let context = SideTableContext {
        syntax: &typed.ast,
        dense_index: &typed.dense_index,
        resolved: &typed.resolved,
        typed: &typed.typed,
        prepared: &prepared,
    };
    let evaluated = evaluate_constants_from_side_tables(&context)
        .expect("shift-left bitmask constant must evaluate cleanly via side-tables");
    assert_eq!(evaluated.len(), 1);
    assert_eq!(evaluated[0].name, "M");
    assert_eq!(
        evaluated[0].value,
        PreparedConstValue::Uint((1u64 << 15) | (1u64 << 16) | (1u64 << 17))
    );
}

#[test]
fn side_table_evaluates_forward_and_compound_constants_without_typed_trees() {
    use crate::compile_time_invocations::constants::side_table::evaluate_constants_from_side_tables;
    use crate::compile_time_invocations::side_table::SideTableContext;
    use prepared_source::side_table::PreparedConstValue;

    let source = "data Format [copy] { radix: u32; precision: u32; }
                  const RESULT: u8 = SUBTOTAL + INCREMENT;
                  const SUBTOTAL: u8 = INCREMENT;
                  const INCREMENT: u8 = 2u8 + 3u8;
                  const FMT: Format = Format { radix: 2u32, precision: 24u32 };
                  const RADIX: u32 = FMT.radix;
                  machine main() -> u8 { RESULT }";
    let (typed, prepared) = prepare_side_table_for_test(source);
    let context = SideTableContext {
        syntax: &typed.ast,
        dense_index: &typed.dense_index,
        resolved: &typed.resolved,
        typed: &typed.typed,
        prepared: &prepared,
    };
    let evaluated = evaluate_constants_from_side_tables(&context)
        .expect("forward and compound constants must evaluate via side-tables");
    let by_name = |target: &str| {
        evaluated
            .iter()
            .find(|entry| entry.name == target)
            .unwrap_or_else(|| panic!("missing constant `{target}` in {evaluated:?}"))
            .value
    };
    assert_eq!(by_name("INCREMENT"), PreparedConstValue::Uint(5));
    assert_eq!(by_name("SUBTOTAL"), PreparedConstValue::Uint(5));
    assert_eq!(by_name("RESULT"), PreparedConstValue::Uint(10));
    assert!(matches!(
        by_name("FMT"),
        PreparedConstValue::EvaluatedRef { .. }
    ));
    assert_eq!(by_name("RADIX"), PreparedConstValue::Uint(2));
}

#[test]
fn side_table_settles_pure_const_machines_and_rejects_demand_cycles() {
    use crate::compile_time_invocations::side_table::{
        SideTableExecutionRequest, settle_side_table_demands,
    };
    use build_model::values::BuildTimeValue;
    use prepared_source::side_table::PreparedConstValue;
    use syntax_trees::item::Item;

    let source = "machine base_val() -> i64 { 10 }
                  machine derived_val() -> i64 { 20 }";
    let (typed, mut prepared) = prepare_side_table_for_test(source);
    let machine_spec = |name: &str| {
        let item_handle = typed
            .ast
            .roots
            .items
            .iter()
            .copied()
            .find(|&handle| {
                matches!(
                    typed.ast.items.item(handle),
                    Item::Machine(machine) if machine.name.as_str(&typed.ast) == name
                )
            })
            .unwrap();
        let sym = typed
            .resolved
            .item_symbol(&typed.dense_index, item_handle)
            .unwrap();
        prepared
            .find_monomorphic_specialization(sym.raw())
            .expect("monomorphic specialization")
    };
    let base_spec = machine_spec("base_val");
    let derived_spec = machine_spec("derived_val");

    let settled = settle_side_table_demands(
        &typed.ast,
        &typed.dense_index,
        &typed.resolved,
        &typed.typed,
        &mut prepared,
        &[
            SideTableExecutionRequest::Constant {
                symbol_id: 901,
                entry_specialization: derived_spec,
                scalar_arguments: Vec::new(),
                prerequisites: vec![900],
            },
            SideTableExecutionRequest::Constant {
                symbol_id: 900,
                entry_specialization: base_spec,
                scalar_arguments: Vec::new(),
                prerequisites: Vec::new(),
            },
        ],
    )
    .expect("acyclic two-round side-table constant demand must settle");
    assert_eq!(settled.evaluated_constants.len(), 2);
    assert_eq!(settled.evaluated_constants[0].0, 900);
    assert_eq!(settled.evaluated_constants[0].2, BuildTimeValue::Int(10));
    assert_eq!(settled.evaluated_constants[1].0, 901);
    assert_eq!(settled.evaluated_constants[1].2, BuildTimeValue::Int(20));
    assert_eq!(
        prepared.symbol_const_value(900),
        Some(PreparedConstValue::Int(10))
    );
    assert_eq!(
        prepared.symbol_const_value(901),
        Some(PreparedConstValue::Int(20))
    );

    // Negative twin: mutual cycle must fail closed.
    let cycle_err = settle_side_table_demands(
        &typed.ast,
        &typed.dense_index,
        &typed.resolved,
        &typed.typed,
        &mut prepared,
        &[
            SideTableExecutionRequest::Constant {
                symbol_id: 910,
                entry_specialization: base_spec,
                scalar_arguments: Vec::new(),
                prerequisites: vec![911],
            },
            SideTableExecutionRequest::Constant {
                symbol_id: 911,
                entry_specialization: derived_spec,
                scalar_arguments: Vec::new(),
                prerequisites: vec![910],
            },
        ],
    )
    .expect_err("mutual side-table demand cycle must fail closed");
    assert!(
        cycle_err
            .iter()
            .any(|diag| diag.message.contains("demand cycle")),
        "expected demand cycle diagnostic, got {cycle_err:?}"
    );
}
