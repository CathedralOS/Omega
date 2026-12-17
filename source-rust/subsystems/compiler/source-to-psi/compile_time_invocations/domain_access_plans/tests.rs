//! A plan must retain its schema bytes after construction and transport every
//! initialized array element. These checks supply no normalized access rights.

use crate::compile_time_invocations::{
    BuildTimeValue, InvocationTarget, PreparedBuildMachineProgram, SourceCompletionAccounting,
};
use crate::driver::judge_lowered_source;
use checked_program_to_psi as production;
use typed_trees_to_prepared_typed_trees as preparation;

use crate::test_support::{fixture_repository, schema_customer_source};

const SOURCE: &str = include_str!("access_plan_construction.omg");

fn facts() -> layout_plans::LayoutTargetFacts {
    // The same explicit target-neutral fixture model as the actual VecCell
    // consumer. It is neither native execution nor inferred host authority.
    layout_plans::LayoutTargetFacts {
        profile: "linux_x86_64".into(),
        pointer_size: 8,
        pointer_alignment: 8,
        case_tag_size: 4,
        case_tag_alignment: 4,
        little_endian: true,
    }
}

fn target(facts: &layout_plans::LayoutTargetFacts) -> InvocationTarget<'_> {
    InvocationTarget {
        name: Some(facts.profile.as_str()),
        layout_target: Some(facts),
        address_model: None,
        carrier_layout: Some(semantic_vocabulary::TargetCarrierLayout {
            pointer_byte_size: 8,
            pointer_byte_alignment: 8,
            descriptor_byte_size: 16,
            descriptor_byte_alignment: 8,
            case_tag_byte_size: 4,
            case_tag_byte_alignment: 4,
        }),
    }
}

fn field<'a>(value: &'a BuildTimeValue, name: &str) -> &'a BuildTimeValue {
    let BuildTimeValue::Struct { fields, .. } = value else {
        panic!("actual returned record")
    };
    let mut matching = fields.iter().filter(|(key, _)| key == name);
    let (_, result) = matching.next().expect("complete returned field roster");
    assert!(matching.next().is_none(), "unique returned field");
    result
}

fn array(value: &BuildTimeValue) -> &[BuildTimeValue] {
    let BuildTimeValue::Array(values) = value else {
        panic!("ordinary complete array")
    };
    values
}

fn empty_case<'a>(value: &'a BuildTimeValue, name: &str) -> &'a [(String, BuildTimeValue)] {
    let BuildTimeValue::Case { variant, payload } = value else {
        panic!("ordinary returned case")
    };
    assert_eq!(variant, name);
    payload
}

fn assert_zero_tail(plan: &BuildTimeValue) {
    let fields = array(field(plan, "fields"));
    assert_eq!(fields.len(), 32);
    for entry in fields {
        let description = field(entry, "field");
        for name in [
            "member_identity",
            "case_identity",
            "owner_identity",
            "owner_application",
            "name",
            "qualified_type",
            "source_revision",
        ] {
            assert_eq!(field(description, name), &BuildTimeValue::Text(Vec::new()));
        }
        for name in ["declaration_position", "stable_number"] {
            assert_eq!(field(description, name), &BuildTimeValue::Int(0));
        }
        for name in ["has_stable_number", "is_erased"] {
            assert_eq!(field(description, name), &BuildTimeValue::Bool(false));
        }
        assert!(empty_case(field(entry, "access"), "Inaccessible").is_empty());
    }
    for name in ["readers", "writers"] {
        let rules = array(field(plan, name));
        assert_eq!(rules.len(), 32);
        for rule in rules {
            assert!(array(field(rule, "callers")).is_empty());
            let payload = empty_case(field(rule, "region"), "Subject");
            let [(name, schema)] = payload else {
                panic!("complete zero Subject payload")
            };
            assert_eq!(name, "schema");
            assert_eq!(field(schema, "storage"), &BuildTimeValue::Text(Vec::new()));
        }
    }
    for name in ["field_count", "reader_count", "writer_count"] {
        assert_eq!(field(plan, name), &BuildTimeValue::Int(0));
    }
    let reach = field(plan, "reach");
    assert_eq!(field(reach, "service_count"), &BuildTimeValue::Int(0));
    let services = array(field(reach, "services"));
    assert_eq!(services.len(), 32);
    assert!(
        services
            .iter()
            .all(|value| value == &BuildTimeValue::Int(0))
    );
}

/// Evaluates everything `request` demands of `typed`, the way source
/// preparation does, with no deployment and no package authority.
fn evaluate(
    typed: &mut crate::source_state::TypedTrees,
    request: lowered_source_publication::Compilation<'_>,
    accounting: &mut SourceCompletionAccounting,
) -> Result<(), Vec<diagnostics::Diagnostic>> {
    crate::compile_time_invocations::evaluate_demanded_values(
        typed,
        &crate::compile_time_invocations::ValueDemand {
            deferred_subject_machines: None,
            compilation: request,
            constant_providers: Default::default(),
            layout_scopes: &[],
            authority: None,
            source_consent: None,
        },
        accounting,
    )
    .map(drop)
}

fn typed_source(source: &str) -> crate::source_state::TypedTrees {
    schema_customer_source::actual_library_source(
        &fixture_repository::root().join("source/library"),
        source,
        semantic_vocabulary::PackageKeyIdentity::from_digest([0xA1; 32])
            .expect("retained test package"),
    )
    .expect("type actual candidate core and allocation with matching compiler catalog")
}

#[test]
fn a_shared_specialization_keeps_each_callers_type_argument_regions() {
    let typed = typed_source(
        r"
        data Packet<'s> { byte: @'s u8; }
        machine pick_second<A, B>(left: A, right: B) -> B reaches none { move right }
        machine first<'same>(left: Packet<'same>, right: Packet<'same>) -> Packet<'same>
            reaches none {
            pick_second::<Packet<'same>, Packet<'same>>(move left, move right)
        }
        machine second<'a, 'b>(left: Packet<'a>, right: Packet<'b>) -> Packet<'b>
            reaches none {
            pick_second::<Packet<'a>, Packet<'b>>(move left, move right)
        }
    ",
    );
    let prepared = preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
    let typed = prepared.trees();
    let generated = typed
        .machines()
        .iter()
        .filter(|machine| {
            typed
                .machine_specialization(machine.symbol)
                .is_some_and(|row| typed.symbols.name(row.template) == "pick_second")
        })
        .collect::<Vec<_>>();
    let [machine] = generated.as_slice() else {
        panic!("both callers must use the same executable")
    };
    let (inputs, result) = typed.machine_definition_types(machine).unwrap();
    assert!(inputs[0].contains("region(owner(schema),ordinal(0))"));
    assert!(inputs[1].contains("region(owner(schema),ordinal(1))"));
    assert_eq!(inputs[1], result);
    for (name, expected_slots) in [("first", [0, 0]), ("second", [0, 1])] {
        let (caller, handle) = query_call(typed, name);
        let call = typed.expression_table.call_node(handle).unwrap();
        let bindings = typed
            .specialization_type_argument_regions(machine.symbol, call.authored_machine_application)
            .unwrap();
        assert_eq!(bindings.len(), 2);
        for (slot, (formal, supplied)) in bindings.into_iter().enumerate() {
            assert_eq!(formal.declaration, machine.symbol);
            assert_eq!(formal.ordinal, slot);
            assert_eq!(supplied.declaration, caller);
            assert_eq!(supplied.ordinal, expected_slots[slot]);
        }
    }
}

#[test]
fn an_inferred_field_type_keeps_the_borrow_of_its_local_source() {
    let typed = typed_source(
        r"
        data Number { n: u64; }
        data View<'source> { value: @'source Number; }
        data Boxed<'stored> { stored: View<'stored>; }
        machine identity<T>(value: T) -> T { value }
        machine read_local_field_view() -> u64 {
            let local: Number = Number { n: 91 };
            mutable holder: Boxed = Boxed { stored: View { value: @local } };
            let observed: View = identity(holder.stored);
            observed.value.n
        }
        machine escape_local_field_view<'external>() -> View<'external> {
            let local: Number = Number { n: 91 };
            mutable holder: Boxed = Boxed { stored: View { value: @local } };
            identity(holder.stored)
        }
    ",
    );
    let prepared = PreparedBuildMachineProgram::prepare(&typed, None).unwrap();
    let inspect = typed
        .realized_machine_named("read_local_field_view")
        .unwrap()
        .symbol;
    let value = prepared
        .entry(inspect, inspect, &[])
        .unwrap()
        .invoke_recorded(target(&facts()), &mut SourceCompletionAccounting::default())
        .unwrap();
    assert_eq!(value, BuildTimeValue::Int(91));

    let escape = typed
        .realized_machine_named("escape_local_field_view")
        .unwrap()
        .symbol;
    let error = prepared
        .entry(escape, escape, &[])
        .err()
        .expect("a local borrow cannot escape");
    assert!(
        error.contains("Storage for `local` does not outlive the call"),
        "{error}"
    );
}

#[test]
fn preparing_two_workers_keeps_the_selected_machine_in_each_return_type() {
    let source = r"
        use {omega}/language/core/concurrency/activation.omg;
        use {omega}/language/core/concurrency/task.omg;
        machine read_left(value: u8) -> u8 reaches none { read_right(value) }
        machine read_right(value: u8) -> u8 reaches none { value }
        machine make_left<'storage>(backing: @'storage mutable [u8])
            -> |activation|::ActivationPreparation<'storage, u8,
                |activation|::ReadyActivation<'storage, u8, u8, read_left, |task|::ActivationStorage::Fixed>>
            reaches none {
            |activation|::prepare::<u8, u8, read_left, |task|::ActivationStorage::Fixed>(0u8, backing)
        }
        machine make_right<'storage>(backing: @'storage mutable [u8])
            -> |activation|::ActivationPreparation<'storage, u8,
                |activation|::ReadyActivation<'storage, u8, u8, read_right, |task|::ActivationStorage::Fixed>>
            reaches none {
            |activation|::prepare::<u8, u8, read_right, |task|::ActivationStorage::Fixed>(0u8, backing)
        }
    ";
    let typed = typed_source(source);
    let prepared = preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
    let typed = prepared.trees();
    let mut workers = Vec::new();
    for machine in typed.machines() {
        let Some(specialization) = typed.machine_specialization(machine.symbol) else {
            continue;
        };
        if typed.sealed_callable(specialization.template)
            != Some(
                language_core::sealed_intrinsics::SealedIntrinsic::OwnedActivation(
                    language_core::sealed_intrinsics::ActivationOperation::Prepare,
                ),
            )
        {
            continue;
        }
        let selection = &typed
            .expression_table
            .static_machine_application_arguments(specialization.binding_application)[2];
        let worker = typed
            .machine_by_symbol(selection.symbol)
            .or_else(|| typed.machine_holding_state(selection.symbol))
            .unwrap();
        let result = typed.machine_states(machine)[0].return_type;
        let argument = |ty, position: usize| {
            let application = typed
                .data_application_definition(ty)
                .and_then(|data| data.generic_instance)
                .unwrap_or(ty);
            let crate::source_state::types::TypeReferenceNode::Generic { arguments, .. } =
                typed.type_reference_table.type_reference(application)
            else {
                panic!("prepare returns an applied result containing an applied owner")
            };
            typed
                .type_reference_table
                .type_reference_handles(*arguments)[position]
        };
        let ready = argument(result, 1);
        let entry = argument(ready, 2);
        assert_eq!(
            typed
                .static_operand_from_type_reference(entry)
                .unwrap()
                .symbol,
            worker.symbol
        );
        workers.push(worker.name.as_str());
    }
    workers.sort_unstable();
    assert_eq!(workers, ["read_left", "read_right"]);

    let accepted = judge_activation(source, &["make_left", "make_right"]).unwrap();
    let bytes = terminal_codec::encode_module(accepted.module()).unwrap();
    let mut reopened = terminal_codec::decode_module(&bytes).unwrap();
    assert_eq!(reopened.execution.task_activation_demands.len(), 2);
    let nested = reopened
        .execution
        .task_activation_demands
        .iter_mut()
        .find(|demand| demand.frames.len() == 2)
        .expect("the left worker calls the right worker");
    nested.frames.swap(0, 1);
    let refused = terminal_codec::encode_module(&reopened)
        .and_then(|bytes| terminal_codec::decode_module(&bytes))
        .unwrap_err();
    assert!(
        refused.to_string().contains("task activation frames"),
        "{refused}"
    );
}

#[test]
fn preparing_a_child_names_its_worker_and_returns_the_rejected_backing() {
    let mut typed = typed_source(
        r"
        use {omega}/language/core/concurrency/activation.omg;
        use {omega}/language/core/concurrency/task.omg;
        machine worker(input: u8) -> u8 reaches none { input }
        machine make<'storage>(input: u8, backing: @'storage mutable [u8])
            -> |activation|::ActivationPreparation<'storage, u8,
                |activation|::ReadyActivation<'storage, u8, u8, worker, |task|::ActivationStorage::Fixed>>
            reaches none {
            |activation|::prepare::<u8, u8, worker, |task|::ActivationStorage::Fixed>(input, backing)
        }
    ",
    );
    let (caller, call) = query_call(&typed, "make");
    let call = typed.expression_table.call_node(call).unwrap();
    let declaration = typed
        .machine_by_symbol(call.target_symbol)
        .or_else(|| typed.machine_holding_state(call.target_symbol))
        .unwrap();
    assert_eq!(
        typed.sealed_callable(declaration.symbol),
        Some(
            language_core::sealed_intrinsics::SealedIntrinsic::OwnedActivation(
                language_core::sealed_intrinsics::ActivationOperation::Prepare
            )
        ),
        "the source fixture must use the same bundled core revision as the compiler"
    );
    let parameters = typed.machine_callable_parameters(declaration);
    let plan = parameters.last().unwrap();
    let crate::source_state::data::TypeParameterKind::Const { type_reference } = plan.kind else {
        panic!("the plan is a structural constant, not an extra runtime argument");
    };
    let supplied = typed
        .expression_table
        .static_machine_application_arguments(call.authored_machine_application);
    let key = typed
        .canonical_aggregate_argument(type_reference, supplied.last().unwrap())
        .unwrap()
        .application_identity()
        .unwrap();
    assert_eq!(
        terminal_psi::TerminalActivationStorage::from_core_argument(&key),
        Some(terminal_psi::TerminalActivationStorage::Fixed),
        "{key}"
    );
    let entries = [caller];
    let request = lowered_source_publication::Compilation {
        calling: None,
        providers: None,
        declaration_metadata: &[],
        entries: &entries,
        subjects: &[],
        purpose: source_provenance::DependencyScope::Product,
        selected: &[],
        bindings: &[],
        supplies: &[],
    };
    evaluate(
        &mut typed,
        request,
        &mut SourceCompletionAccounting::default(),
    )
    .unwrap();
    let prepared = preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
    let accepted = judge_lowered_source::judge_terminal_source(
        prepared,
        request,
        terminal_codec::TerminalPublication::Portable,
    )
    .expect("a caller may prepare this selected worker with an exclusive loan of retained backing");
    let bytes = terminal_codec::encode_module(accepted.module()).unwrap();
    let reopened = terminal_codec::decode_module(&bytes).unwrap();
    let [demand] = reopened.execution.task_activation_demands.as_slice() else {
        panic!("the preparation must publish its worker's storage demand");
    };
    let terminal_psi::TerminalActivationOrigin::Caller(entry) = &demand.origin else {
        panic!("preparing a child must not select a scheduler");
    };
    assert_eq!(
        entry.storage,
        terminal_psi::TerminalActivationStorage::Fixed
    );
    assert!(entry.selected_body(&reopened).is_some());
    let mut forged = *entry;
    forged.storage = terminal_psi::TerminalActivationStorage::Split;
    assert!(forged.selected_body(&reopened).is_none());
    // Keep the selected worker and signature intact but understate the
    // storage needed for its input. The receiver has the body to catch it.
    let mut understated = reopened;
    understated.execution.task_activation_demands[0].frames[0].states[0].crossing_arguments[0]
        .clear();
    let refused = terminal_codec::encode_module(&understated)
        .and_then(|bytes| terminal_codec::decode_module(&bytes))
        .unwrap_err();
    assert!(
        refused.to_string().contains("storage demand differs"),
        "{refused}"
    );
}

fn fixture_entry(
    typed: &crate::source_state::TypedTrees,
    package: semantic_vocabulary::PackageKeyIdentity,
    name: &str,
) -> symbols::SymbolHandle {
    let mut matches = typed.machines().iter().filter(|machine| {
        machine.name.as_str() == name
            && typed.symbols.symbol_package_identity(machine.symbol) == Some(package)
    });
    let entry = matches.next().expect("the authored fixture root").symbol;
    assert!(matches.next().is_none(), "ambiguous fixture root {name}");
    entry
}

fn judge_activation(
    source: &str,
    roots: &[&str],
) -> Result<production::AcceptedTerminalSource, Vec<diagnostics::Diagnostic>> {
    let package = semantic_vocabulary::PackageKeyIdentity::from_digest([0xA1; 32]).unwrap();
    let mut typed = schema_customer_source::source_with_core(
        &fixture_repository::root().join("source/library"),
        source,
        package,
        &[],
    )
    .map_err(|detail| vec![diagnostics::Diagnostic::error(detail)])?;
    let entries = roots
        .iter()
        .map(|name| fixture_entry(&typed, package, name))
        .collect::<Vec<_>>();
    let request = lowered_source_publication::Compilation {
        calling: None,
        providers: None,
        declaration_metadata: &[],
        entries: &entries,
        subjects: &[],
        purpose: source_provenance::DependencyScope::Product,
        selected: &[],
        bindings: &[],
        supplies: &[],
    };
    evaluate(
        &mut typed,
        request,
        &mut SourceCompletionAccounting::default(),
    )?;
    let prepared = preparation::prepare_typed_trees(typed, &[], &[])?;
    judge_lowered_source::judge_terminal_source(
        prepared,
        request,
        terminal_codec::TerminalPublication::Portable,
    )
}

#[test]
fn a_static_callback_can_change_a_sibling_of_owned_protected_storage() {
    let source = include_str!("../../tests/fixtures/access/run/isolated_callback/main.omg");
    let separate = "Op::inspect(input.key, input.endpoint);";
    let twice = source.replace(separate, &format!("{separate} {separate}"));
    judge_activation(&twice, &["main"]).expect("both calls can change the independent cell");

    let protected = source.replace(separate, "Op::inspect(input.key, @input.protected.state);");
    let refused = judge_activation(&protected, &["main"])
        .expect_err("the selected writer cannot change the protected cell");
    assert!(
        refused.iter().any(|error| {
            error.message.contains("not allowed to write this value")
                || error
                    .message
                    .contains("a helper's memory accesses are unresolved in machine `relay`")
        }),
        "{refused:?}"
    );
}

#[test]
fn park_requires_the_source_revision_of_its_nominal_reply() {
    use language_core::sealed_intrinsics::ActivationOperation::Park;
    use terminal_psi::{CheckedBoundaryExecution, ClosedReachArgument};
    use terminal_semantics::calls::owned_activation::park_shape;

    let source = r"
        use {omega}/language/core/concurrency/activation.omg;
        use {omega}/language/core/concurrency/generator.omg;
        use {omega}/language/core/concurrency/reply.omg;
        machine await_decision<'slot>(
            request: |reply|::Publication<'slot> in |reply|::Issued<|reply|::RequestRole, |generator|::Decision>
        ) -> |generator|::Decision reaches none suspends? {
            suspends? |activation|::park::<|generator|::Decision>(move request)
        }
    ";
    let accepted = judge_activation(source, &["await_decision"]).expect("a checked nominal reply");
    let bytes = terminal_codec::encode_module(accepted.module()).unwrap();
    let module = terminal_codec::decode_module(&bytes).unwrap();
    let boundary = module
        .interfaces
        .boundary_machines
        .iter()
        .find(|boundary| {
            boundary
                .declaration
                .as_ref()
                .is_some_and(|d| d.execution == CheckedBoundaryExecution::OwnedActivation(Park))
        })
        .unwrap();
    let park = boundary.id;
    let shape = park_shape(&module, boundary).unwrap();
    let domain = boundary.structural_parameters[0].qualifications[0];
    let generator = std::fs::read(
        fixture_repository::root().join("source/library/core/concurrency/generator.omg"),
    )
    .unwrap();
    let digest = source_provenance::toolchain_owned_identity_digest(
        "core",
        vec!["concurrency".into(), "generator.omg".into()],
        &generator,
    )
    .unwrap();
    let revision = digest
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect::<String>();
    let exact = module.identities.text(shape.reply).unwrap();
    assert!(
        exact.contains(&revision),
        "the engine must match the complete reply owner"
    );

    // Preserve the name, shape and role, changing only its source revision.
    for change_binder in [false, true] {
        let mut wrong = module.clone();
        let mut ids = std::mem::take(&mut wrong.identities).into_builder();
        let role = wrong
            .types
            .structural_domains
            .iter_mut()
            .find(|d| d.id == domain)
            .unwrap();
        let issued = ids
            .text(role.identity)
            .unwrap()
            .replace(&revision, &"a".repeat(64));
        role.identity = ids.intern(&issued);
        if change_binder {
            let declaration = wrong
                .interfaces
                .boundary_machines
                .iter_mut()
                .find(|b| b.id == park)
                .unwrap()
                .declaration
                .as_mut()
                .unwrap();
            let substituted = exact.replace(&revision, &"a".repeat(64));
            declaration.method_arguments[0] = ClosedReachArgument::Type(ids.intern(&substituted));
        }
        wrong.identities = ids.build();
        assert!(park_shape(&wrong, wrong.boundary_machine(park).unwrap()).is_err());
        assert!(
            terminal_codec::encode_module(&wrong)
                .and_then(|bytes| terminal_codec::decode_module(&bytes).map(drop))
                .is_err()
        );
    }
}

#[test]
fn fixed_step_and_resume_preserve_the_closed_owner_and_returned_inputs() {
    use language_core::sealed_intrinsics::ActivationOperation;
    use terminal_psi::CheckedBoundaryExecution;
    use terminal_semantics::calls::owned_activation::{preparation_for, resume_shape, step_shape};

    let source = r"
        use {omega}/language/core/concurrency/activation.omg;
        use {omega}/language/core/concurrency/task.omg;
        use {omega}/language/core/concurrency/reply.omg;
        machine worker(value: u8) -> u8 reaches none { value }
        machine make<'storage>(backing: @'storage mutable [u8])
            -> |activation|::ActivationPreparation<'storage, u8,
                |activation|::ReadyActivation<'storage, u8, u8, worker, |task|::ActivationStorage::Fixed>>
            reaches none {
            |activation|::prepare::<u8, u8, worker, |task|::ActivationStorage::Fixed>(7u8, backing)
        }
        machine advance<'storage>(owner: |activation|::ReadyActivation<'storage, u8, u8, worker, |task|::ActivationStorage::Fixed>)
            -> |activation|::ActivationStep<'storage, u8,
                |activation|::SuspendedActivation<'storage, u8, u8, worker, |task|::ActivationStorage::Fixed>>
            blocks? crashes? Trap crashes? Abort terminates? {
            blocks? |activation|::step_fixed::<u8, u8, worker>(move owner)
        }
        machine answer<'storage, 'slot>(
            owner: |activation|::SuspendedActivation<'storage, u8, u8, worker, |task|::ActivationStorage::Fixed>,
            permit: |reply|::Publication<'slot> in |reply|::Issued<|reply|::AnswerRole, u8>, value: u8
        ) -> |activation|::ResumeAttempt<'slot, u8,
            |activation|::ReadyActivation<'storage, u8, u8, worker, |task|::ActivationStorage::Fixed>,
            |activation|::SuspendedActivation<'storage, u8, u8, worker, |task|::ActivationStorage::Fixed>>
            reaches none {
            |activation|::resume::<u8, u8, u8, worker, |task|::ActivationStorage::Fixed>(move owner, move permit, value)
        }
    ";
    let accepted = judge_activation(source, &["make", "advance", "answer"])
        .expect("the three sealed calls preserve their inputs");
    let artifact = terminal_codec::encode_module(accepted.module()).unwrap();
    let reopened = terminal_codec::decode_module(&artifact).unwrap();
    let operation = |op| {
        reopened
            .interfaces
            .boundary_machines
            .iter()
            .find(|boundary| {
                boundary.declaration.as_ref().is_some_and(|checked| {
                    checked.execution == CheckedBoundaryExecution::OwnedActivation(op)
                })
            })
            .unwrap()
    };
    let make = operation(ActivationOperation::Prepare);
    let advance = operation(ActivationOperation::StepFixed);
    let answer = operation(ActivationOperation::Resume);
    assert_eq!(preparation_for(&reopened, advance), Ok(make.id));
    assert_eq!(preparation_for(&reopened, answer), Ok(make.id));
    let step = step_shape(&reopened, advance, make.id).unwrap();
    let resume = resume_shape(&reopened, answer, make.id).unwrap();
    assert_eq!(step.ready_owner, resume.ready_owner);
    assert_eq!(step.suspended_owner, resume.suspended_owner);
    assert_eq!(step.selected, resume.selected);

    let refused = |module: &terminal_psi::TerminalModule| {
        terminal_codec::encode_module(module)
            .and_then(|bytes| terminal_codec::decode_module(&bytes))
            .unwrap_err()
    };
    let permit_domain = answer.structural_parameters[1].qualifications[0];
    let domain_index = reopened
        .types
        .structural_domains
        .iter()
        .position(|domain| domain.id == permit_domain)
        .unwrap();
    let mut missing_issuer = reopened.clone();
    missing_issuer.types.structural_domains[domain_index].access_policy = None;
    assert_eq!(
        resume_shape(&missing_issuer, answer, make.id),
        Err("publication lost its issuance policy")
    );
    refused(&missing_issuer);

    let worker = reopened
        .machine(step.selected.entry_machine)
        .unwrap()
        .declaration
        .as_ref()
        .unwrap();
    let mut wrong_issuer = reopened.clone();
    let policy = wrong_issuer.types.structural_domains[domain_index]
        .access_policy
        .as_mut()
        .unwrap();
    let issuers = policy.issuance.as_mut().unwrap();
    assert!(
        !issuers.is_empty(),
        "expected checked reply issuers on Publication::Issued"
    );
    issuers[0].1 = terminal_psi::StructuralEstablishmentRoute::ExactMachine {
        declaration: worker.machine.clone(),
        machine_identity: worker.callable,
    };
    assert_eq!(
        resume_shape(&wrong_issuer, answer, make.id),
        Err("park request must retain its exact issuer and deny re-targeting the slot")
    );
    refused(&wrong_issuer);

    let mut nominal_refund = reopened.clone();
    let prepared =
        terminal_semantics::calls::owned_activation::prepare_shape(&reopened, make).unwrap();
    let raw_bytes = make.structural_parameters.last().unwrap().structural_type;
    assert_ne!(raw_bytes, prepared.retained_carrier);
    let foreign = reopened
        .structural_type(step.ready_owner)
        .unwrap()
        .declaration_identity;
    let refund = nominal_refund
        .types
        .structural_types
        .iter_mut()
        .find(|row| row.id == prepared.retained_carrier)
        .unwrap();
    assert!(refund.declaration_identity.is_absent());
    // Replacing the common descriptor changes both the prepare refund and the
    // completed step. Agreement between their layouts cannot mint a nominal value.
    refund.declaration_identity = foreign;
    assert_eq!(
        terminal_semantics::calls::owned_activation::prepare_shape(&nominal_refund, make)
            .unwrap_err(),
        "retained backing must return the original exclusive byte slice"
    );
    assert!(step_shape(&nominal_refund, advance, make.id).is_err());
    refused(&nominal_refund);

    let mut missing_demand = reopened.clone();
    missing_demand.execution.task_activation_demands.clear();
    // Lowering replays loans against the closed calls before it computes how
    // many bytes must survive each park. Portable admission needs both.
    assert_eq!(preparation_for(&missing_demand, advance), Ok(make.id));
    assert_eq!(preparation_for(&missing_demand, answer), Ok(make.id));
    assert_eq!(step_shape(&missing_demand, advance, make.id), Ok(step));
    assert_eq!(resume_shape(&missing_demand, answer, make.id), Ok(resume));
    let error = refused(&missing_demand);
    assert!(error.to_string().contains("storage demand"), "{error}");

    let mut wrong_result_owner = reopened.clone();
    let result = wrong_result_owner
        .types
        .structural_types
        .iter_mut()
        .find(|row| row.id == resume.result)
        .unwrap();
    let original = wrong_result_owner.identities.text(result.identity).unwrap();
    // Keep the physical fields and the selected worker. Change only the
    // mismatch owner's type argument from parked to ready.
    let changed = original.replace("SuspendedActivation", "ReadyActivation");
    assert_ne!(original, changed);
    let mut identities = wrong_result_owner.identities.into_builder();
    result.identity = identities.intern(&changed);
    wrong_result_owner.identities = identities.build();
    assert_eq!(
        resume_shape(&wrong_result_owner, answer, make.id),
        Err("resume returned different worker, storage or reply operands")
    );
    refused(&wrong_result_owner);

    let mut wrong_owner = reopened.clone();
    let boundary = wrong_owner
        .interfaces
        .boundary_machines
        .iter_mut()
        .find(|b| b.id == answer.id)
        .unwrap();
    boundary.structural_parameters[0].structural_type = resume.ready_owner;
    refused(&wrong_owner);

    let mut wrong_scope = reopened.clone();
    let owner = wrong_scope
        .types
        .structural_types
        .iter_mut()
        .find(|ty| ty.id == resume.suspended_owner)
        .unwrap();
    owner.shape = terminal_psi::StructuralTypeShape::BorrowingOpaque {
        lifetime_count: std::num::NonZeroU32::new(2).unwrap(),
    };
    refused(&wrong_scope);

    for operation in [make, advance, answer] {
        let mut unrelated_scope = reopened.clone();
        let boundary = unrelated_scope
            .interfaces
            .boundary_machines
            .iter_mut()
            .find(|b| b.id == operation.id)
            .unwrap();
        // An empty general frontier would give the recipient no backing obligation.
        boundary.result_lifetimes = Some(Vec::new());
        let error = refused(&unrelated_scope);
        assert!(
            error.to_string().contains("independent result lifetimes"),
            "{error}"
        );
    }

    let mut wrong_outcome = reopened.clone();
    let boundary = wrong_outcome
        .interfaces
        .boundary_machines
        .iter_mut()
        .find(|b| b.id == answer.id)
        .unwrap();
    let source = &mut boundary.declaration.as_mut().unwrap().source;
    source.result_type = source.parameter_types[0];
    refused(&wrong_outcome);
}

#[test]
fn a_prepared_execution_owner_cannot_escape_its_backing() {
    let source = r"
        use {omega}/language/core/concurrency/activation.omg;
        use {omega}/language/core/concurrency/task.omg;
        machine worker(value: u8) -> u8 reaches none { value }
        data MaybeOwner<'storage> {
            case Kept(owner: |activation|::ReadyActivation<'storage, u8, u8, worker, |task|::ActivationStorage::Fixed>);
            case Empty;
        }
        machine keep<'storage>(backing: @'storage mutable [u8]) -> MaybeOwner<'storage>
        reaches none {
            mutable scratch: [u8; 1] = [0u8];
            match |activation|::prepare::<u8, u8, worker, |task|::ActivationStorage::Fixed>(7u8, BACKING) {
                |activation|::ActivationPreparation::Ready { owner } -> MaybeOwner::Kept { owner: owner },
                |activation|::ActivationPreparation::Rejected { arguments, retained } -> MaybeOwner::Empty,
            }
        }
    ";
    // Only the successful arm returns the opaque owner. The rejected arm
    // deliberately returns no reference that could independently catch the escape.
    for (backing, may_return) in [("backing", true), ("@mutable scratch[..]", false)] {
        let mut typed = typed_source(&source.replace("BACKING", backing));
        let entries = [typed.realized_machine_named("keep").unwrap().symbol];
        let request = lowered_source_publication::Compilation {
            calling: None,
            providers: None,
            declaration_metadata: &[],
            entries: &entries,
            subjects: &[],
            purpose: source_provenance::DependencyScope::Product,
            selected: &[],
            bindings: &[],
            supplies: &[],
        };
        evaluate(
            &mut typed,
            request,
            &mut SourceCompletionAccounting::default(),
        )
        .unwrap();
        let prepared = preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
        let judgment = judge_lowered_source::judge_terminal_source(
            prepared,
            request,
            terminal_codec::TerminalPublication::Portable,
        );
        if may_return {
            judgment.expect("the caller's backing can accompany the returned owner");
        } else {
            let error = judgment.expect_err("a local array cannot accompany the returned owner");
            let detail = format!("{error:?}").to_lowercase();
            assert!(
                detail.contains("lifetime")
                    || detail.contains("local storage")
                    || detail.contains("outlive"),
                "must reject the escaping backing, not preparation itself: {error:?}"
            );
        }
    }
}

#[test]
fn a_helper_can_write_the_storage_returned_by_a_worker() {
    let source = include_str!("../../tests/fixtures/access/run/returned_worker_slice/main.omg");
    judge_activation(source, &["main"])
        .expect("a helper may write the original backing returned by the worker");
}

#[test]
fn stepping_keeps_the_original_backing_live_in_both_outcomes() {
    let source = r"
        use {omega}/language/core/concurrency/activation.omg;
        use {omega}/language/core/concurrency/task.omg;
        machine worker(value: u8) -> u8 reaches none { value }
        data Outcome<'storage> {
            case Completed(bytes: @'storage mutable [u8]);
            case Parked(owner: |activation|::SuspendedActivation<'storage, u8, u8, worker, |task|::ActivationStorage::Fixed>);
            case Rejected;
        }
        machine advance<'storage>(backing: @'storage mutable [u8]) -> Outcome<'storage>
            blocks? crashes? Trap crashes? Abort terminates? {
            mutable scratch: [u8; 1] = [0u8];
            match |activation|::prepare::<u8, u8, worker, |task|::ActivationStorage::Fixed>(7u8, BACKING) {
                |activation|::ActivationPreparation::Ready { owner } ->
                    match blocks? |activation|::step_fixed::<u8, u8, worker>(move owner) {
                        |activation|::ActivationStep::Returned { value, retained } -> Outcome::Completed { bytes: retained },
                        |activation|::ActivationStep::Parked { owner as parked } -> Outcome::Parked { owner: move parked },
                    },
                |activation|::ActivationPreparation::Rejected { arguments, retained } -> Outcome::Rejected,
            }
        }
    ";
    for (backing, may_return) in [("backing", true), ("@mutable scratch[..]", false)] {
        let judgment = judge_activation(&source.replace("BACKING", backing), &["advance"]);
        if may_return {
            let accepted = judgment.expect("caller backing may accompany either step case");
            let encoded = terminal_codec::encode_module(accepted.module()).unwrap();
            terminal_codec::decode_module(&encoded).unwrap();
        } else {
            let error =
                judgment.expect_err("the completed or parked owner cannot export stack backing");
            let detail = format!("{error:?}").to_lowercase();
            assert!(
                detail.contains("lifetime")
                    || detail.contains("local storage")
                    || detail.contains("outlive"),
                "the checked source should identify the escaping backing: {error:?}"
            );
        }
    }
}

#[test]
fn a_stepped_worker_returns_its_input_reference_with_the_original_lifetime() {
    let source = r"
        use {omega}/language/core/concurrency/activation.omg;
        use {omega}/language/core/concurrency/task.omg;
        use {omega}/language/core/types/never.omg;

        data Input<'value> { original: @'value u8; }
        machine worker<'value>(input: Input<'value>) -> @'value u8
            reaches none { input.original }
        machine failed() -> |never|::Never reaches none crashes? Trap { crash Trap; }

        machine borrow_result<'value>(original: @'value u8, backing: @mutable [u8]) -> @'value u8
            blocks? crashes? Trap crashes? Abort terminates? {
            let local: u8 = 7u8;
            let input: Input = Input { original: SOURCE };
            match |activation|::prepare::<Input<'value>, @'value u8, worker, |task|::ActivationStorage::Fixed>(move input, backing) {
                |activation|::ActivationPreparation::Ready { owner } ->
                    match blocks? |activation|::step_fixed::<Input<'value>, @'value u8, worker>(move owner) {
                        |activation|::ActivationStep::Returned { value, retained } -> value,
                        |activation|::ActivationStep::Parked { owner as parked } -> failed(),
                    },
                |activation|::ActivationPreparation::Rejected { arguments, retained } -> failed(),
            }
        }
    ";
    for (input, may_return) in [("original", true), ("@local", false)] {
        let judgment = judge_activation(&source.replace("SOURCE", input), &["borrow_result"]);
        if may_return {
            let accepted =
                judgment.expect("the step may restore the worker's original source loan");
            let encoded = terminal_codec::encode_module(accepted.module()).unwrap();
            terminal_codec::decode_module(&encoded).unwrap();
        } else {
            let error = judgment.expect_err("a wrapper cannot export its local through the worker");
            let detail = format!("{error:?}").to_lowercase();
            assert!(
                detail.contains("lifetime")
                    || detail.contains("local storage")
                    || detail.contains("outlive"),
                "the rejection must identify the worker input's escaping source: {error:?}"
            );
        }
    }
}

#[test]
fn two_ready_owners_need_independent_live_backing() {
    let source = r"
        use {omega}/language/core/concurrency/activation.omg;
        use {omega}/language/core/concurrency/task.omg;
        machine worker(value: u8) -> u8 reaches none { value }
        data MaybeOwner<'storage> {
            case Kept(owner: |activation|::ReadyActivation<'storage, u8, u8, worker, |task|::ActivationStorage::Fixed>);
            case Empty;
        }
        data Owners<'storage> { first: MaybeOwner<'storage>; second: MaybeOwner<'storage>; }
        machine keep<'storage>(backing: @'storage mutable [u8]) -> MaybeOwner<'storage>
            reaches none {
            match |activation|::prepare::<u8, u8, worker, |task|::ActivationStorage::Fixed>(7u8, backing) {
                |activation|::ActivationPreparation::Ready { owner } -> MaybeOwner::Kept { owner: move owner },
                |activation|::ActivationPreparation::Rejected { arguments, retained } -> MaybeOwner::Empty,
            }
        }
        machine pair<'storage>(left: @'storage mutable [u8], right: @'storage mutable [u8])
            -> Owners<'storage> reaches none {
            let first: MaybeOwner<'storage> = keep(@mutable left[..]);
            let second: MaybeOwner<'storage> = keep(@mutable SECOND[..]);
            Owners { first: move first, second: move second }
        }
    ";
    for (second, independent) in [("right", true), ("left", false)] {
        let verdict = judge_activation(&source.replace("SECOND", second), &["pair"]);
        if independent {
            verdict.expect("separate mutable inputs may fund two owners");
        } else {
            let error = verdict.expect_err("two live ready owners cannot hold the same backing");
            let detail = format!("{error:?}").to_lowercase();
            assert!(
                detail.contains("borrow")
                    || detail.contains("alias")
                    || detail.contains("overlap")
                    || detail.contains("conflict"),
                "the shared backing must cause the rejection: {error:?}"
            );
        }
    }
}

#[test]
fn access_plans_can_describe_issuers_that_take_each_others_domains() {
    let source = r#"
use {omega}/language/core/memory/access.omg as access;
use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/types/reflect.omg as reflect;
public data First { number: u32; }
public data Second { number: u32; }
public domain First::Ready access FirstIssuance;
public domain Second::Done access SecondIssuance;
FirstIssuance satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan
    reaches none {
        |access|::new_plan(@schema, |layout|::Issuance::Only { routes: [|reflect|::callable(make_first)] })
    }
}
SecondIssuance satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan
    reaches none {
        |access|::new_plan(@schema, |layout|::Issuance::Only { routes: [|reflect|::callable(make_second)] })
    }
}
public machine make_first(source: Second in Done) -> First in Ready {
    First { number: source.number } as +First::Ready
}
public machine make_second(source: First in Ready) -> Second in Done {
    Second { number: source.number } as +Second::Done
}
machine main() {}
"#;
    let mut typed = schema_customer_source::source_with_core(
        &fixture_repository::root().join("source/library"),
        source,
        semantic_vocabulary::PackageKeyIdentity::from_digest([0xA1; 32]).unwrap(),
        &[],
    )
    .unwrap();
    let entries = [
        typed.realized_machine_named("make_first").unwrap().symbol,
        typed.realized_machine_named("make_second").unwrap().symbol,
    ];
    evaluate(
        &mut typed,
        lowered_source_publication::Compilation {
            calling: None,
            providers: None,
            declaration_metadata: &[],
            entries: &entries,
            subjects: &[],
            purpose: source_provenance::DependencyScope::Product,
            selected: &[],
            bindings: &[],
            supplies: &[],
        },
        &mut SourceCompletionAccounting::default(),
    )
    .expect("both access policies describe the issuers without running them");
}

#[test]
fn only_the_checked_issuer_can_make_a_pair_of_funded_reply_handles() {
    let directory = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(
        "pipeline/03_check/06_lowered-program-to-checked-program/tests/fixtures/owned_activation",
    );
    for (fixture, refusal) in [
        ("positive/issue_pair", None),
        (
            "negative/forge_pair",
            Some("not one of the domain's establishment routes"),
        ),
        ("negative/reissue_live_slot", Some("conflicting loans")),
        (
            "negative/take_from_protected_record",
            Some("component cleanup cannot settle qualifications or independent content custody"),
        ),
    ] {
        let source = std::fs::read_to_string(directory.join(fixture).join("main.omg")).unwrap();
        let mut typed = schema_customer_source::source_with_core(
            &fixture_repository::root().join("source/library"),
            &source,
            semantic_vocabulary::PackageKeyIdentity::from_digest([0xA1; 32]).unwrap(),
            &[],
        )
        .unwrap();
        let mut entries = vec![typed.realized_machine_named("main").unwrap().symbol];
        if refusal.is_none() {
            for name in ["await_reply", "take_permit", "unpack_permit"] {
                entries.push(typed.realized_machine_named(name).unwrap().symbol);
            }
        }
        let request = lowered_source_publication::Compilation {
            calling: None,
            providers: None,
            declaration_metadata: &[],
            entries: &entries,
            subjects: &[],
            purpose: source_provenance::DependencyScope::Product,
            selected: &[],
            bindings: &[],
            supplies: &[],
        };
        evaluate(
            &mut typed,
            request,
            &mut SourceCompletionAccounting::default(),
        )
        .expect("evaluate the actual reply issuance policy");
        let checked_domain = if fixture == "negative/take_from_protected_record" {
            "Received::Sealed"
        } else {
            "Publication::Issued"
        };
        let policy = typed
            .domain_definitions
            .iter()
            .map(|(_, d)| d)
            .find(|d| d.name.as_str() == checked_domain)
            .and_then(|d| d.access_policy.as_ref())
            .unwrap();
        assert!(
            matches!(
                policy.plan,
                crate::source_state::domain::AccessPlanJudgment::Checked(_)
            ),
            "the selected issuer and writer restriction must have been checked: {:?}",
            policy.plan
        );
        let prepared = preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
        let judged = judge_lowered_source::judge_terminal_source(
            prepared,
            request,
            terminal_codec::TerminalPublication::Portable,
        );
        if let Some(reason) = refusal {
            let Err(diagnostics) = judged else {
                panic!("{fixture} must refuse: {reason}");
            };
            assert!(
                diagnostics
                    .iter()
                    .any(|diagnostic| diagnostic.message.contains(reason)),
                "{diagnostics:?}"
            );
        } else {
            let accepted =
                judged.expect("the checked issuer transfers both borrows of the funded slot");
            let bytes = terminal_codec::encode_module(accepted.module()).unwrap();
            let module = terminal_codec::decode_module(&bytes).unwrap();
            let park = module
                .interfaces
                .boundary_machines
                .iter()
                .find(|boundary| {
                    boundary.declaration.as_ref().is_some_and(|d| {
                        matches!(
                            d.execution,
                            terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                                language_core::sealed_intrinsics::ActivationOperation::Park
                            )
                        )
                    })
                })
                .expect("park is a sealed checked call, never a host import");
            let shape = terminal_semantics::calls::owned_activation::park_shape(&module, park)
                .expect("the saved program authenticates the funded request");
            assert!(!shape.reply.is_absent());
            let mut wrong_role = park.clone();
            let formal = &mut wrong_role.structural_parameters[0];
            let other = module
                .types
                .structural_domains
                .iter()
                .find(|domain| {
                    domain.carrier == formal.structural_type
                        && !formal.qualifications.contains(&domain.id)
                })
                .expect("the same publication layout also has a distinct answer role");
            formal.qualifications[0] = other.id;
            wrong_role.requires = terminal_psi::StructuralDomainRequirement::declared_roots(
                &wrong_role.structural_parameters,
            )
            .collect();
            assert!(
                terminal_semantics::calls::owned_activation::park_shape(&module, &wrong_role)
                    .is_err(),
                "changing both the use and its declared prerequisite cannot turn an answer into a request"
            );
        }
    }
}

fn reflected_schema(
    typed: &crate::source_state::TypedTrees,
    prepared: &PreparedBuildMachineProgram,
    requester_name: &str,
    invocation_target: InvocationTarget<'_>,
    accounting: &mut SourceCompletionAccounting,
) -> BuildTimeValue {
    let (requester, expression) = query_call(typed, requester_name);
    let call = typed
        .expression_table
        .call_node(expression)
        .expect("same query call");
    let declaration = typed
        .machine_by_symbol(call.target_symbol)
        .or_else(|| typed.machine_holding_state(call.target_symbol))
        .expect("actual query declaration");
    assert_eq!(
        typed.core_vocabulary(declaration.symbol),
        Some(language_core::core_vocabulary::CoreVocabulary::Reflection(
            language_core::core_vocabulary::ReflectionDeclaration::Schema,
        )),
        "candidate library bytes must match the compiler's exact core catalog",
    );
    let schema = prepared
        .entry_call(requester, expression, &[])
        .expect("same lexical request")
        .invoke_recorded(invocation_target, accounting)
        .expect("genuine complete TypeSchema");
    let BuildTimeValue::Text(bytes) = field(&schema, "storage") else {
        panic!("actual graph bytes")
    };
    assert!(!bytes.is_empty(), "no empty schema approximation");
    schema
}

#[test]
fn actual_access_plan_constructor_keeps_schema_backing_and_complete_zero_tails() {
    let typed = typed_source(SOURCE);
    let prepared = PreparedBuildMachineProgram::prepare(&typed, None).expect("retain source");
    let facts = facts();
    let mut accounting = SourceCompletionAccounting::default();
    let schema = reflected_schema(
        &typed,
        &prepared,
        "describe_cell",
        target(&facts),
        &mut accounting,
    );
    let roundtrip = typed
        .realized_machine_named("return_plan")
        .expect("actual source transport declaration")
        .symbol;
    for (name, case) in [
        ("construct_restricted_plan", "Only"),
        ("construct_unrestricted_plan", "Unrestricted"),
    ] {
        let symbol = typed
            .realized_machine_named(name)
            .expect("actual source constructor")
            .symbol;
        let measured = prepared
            .entry(symbol, symbol, std::slice::from_ref(&schema))
            .expect("actual source entry")
            .invoke_recorded(target(&facts), &mut accounting)
            .expect("the complete AccessPlan is constructed through the checked caller");
        let plan = &measured;
        assert_eq!(
            field(plan, "schema"),
            &schema,
            "borrowed constructor input preserves the complete immutable schema"
        );
        let payload = empty_case(field(plan, "issuance"), case);
        if case == "Only" {
            let [(name, routes)] = payload else {
                panic!("complete Only payload")
            };
            assert_eq!(name, "routes");
            assert!(
                array(routes).is_empty(),
                "explicit deny-all data, not unrestricted"
            );
        } else {
            assert!(payload.is_empty());
        }
        assert_zero_tail(plan);
        let returned = prepared
            .entry(roundtrip, roundtrip, std::slice::from_ref(plan))
            .expect("ordinary checked plan transport")
            .invoke_recorded(target(&facts), &mut accounting)
            .expect("the entire returned plan can be materialized again");
        assert_eq!(&returned, plan);
        let mut truncated = plan.clone();
        let BuildTimeValue::Struct { fields, .. } = &mut truncated else {
            unreachable!()
        };
        let (_, BuildTimeValue::Array(entries)) = fields
            .iter_mut()
            .find(|(name, _)| name == "fields")
            .unwrap()
        else {
            unreachable!()
        };
        entries.pop();
        let error = prepared
            .entry(roundtrip, roundtrip, &[truncated])
            .and_then(|entry| entry.invoke_recorded(target(&facts), &mut accounting))
            .expect_err("zero active count cannot waive an incomplete initialized tail");
        assert!(
            error.contains("extent") || error.contains("length"),
            "{error}"
        );
    }
    assert!(accounting.has_complete_usage());
    accounting
        .validate_charges()
        .expect("same invocation work/result accounting");
}

#[test]
fn a_selected_access_plan_returns_its_declared_route_element_lifetimes() {
    use crate::source_state::domain::DomainIssuance;
    use crate::source_state::reflection::construction::{
        declaration_source_revision, exact_symbol_identity,
    };

    const SOURCE: &str = include_str!("selected_access_plan_family.omg");
    let empty = SOURCE.replace("routes: [|reflect|::callable(stamp)]", "routes: []");
    let facts = facts();
    for (source, route_count) in [(empty.as_str(), 0), (SOURCE, 1)] {
        let typed = typed_source(source);
        let prepared = PreparedBuildMachineProgram::prepare(&typed, None).expect("retain source");
        let mut accounting = SourceCompletionAccounting::default();
        let schema = reflected_schema(
            &typed,
            &prepared,
            "describe_ticket",
            target(&facts),
            &mut accounting,
        );
        let arguments = std::slice::from_ref(&schema);
        let domain = typed
            .domain_definitions
            .iter()
            .map(|(_, row)| row)
            .find(|row| row.name.as_str() == "Ticket::Stamped")
            .expect("the authored governed domain");
        let DomainIssuance::Planned(policy) = domain.issuance() else {
            panic!("the authored domain retains its actual plan selection");
        };
        let conformance = typed
            .conformance_by_symbol(policy.implementation())
            .expect("the selected source policy");
        let [row] = conformance.rows.as_slice() else {
            panic!("one exact plan requirement");
        };
        let plan = prepared
            .plan_selected(
                domain.symbol,
                domain.symbol,
                &policy.selection,
                row.requirement,
                arguments,
            )
            .expect("plan the domain's selected call");
        let selected = prepared
            .prepare_planned(&plan)
            .expect("prepare the domain's selected call")
            .invoke_recorded(target(&facts), &mut accounting)
            .expect("the selected plan publishes and executes with the declared lifetime family");
        let ordinary = typed
            .realized_machine_named("construct_direct_plan")
            .expect("the ordinary constructor control")
            .symbol;
        let direct = prepared
            .entry(ordinary, ordinary, arguments)
            .expect("prepare the ordinary call")
            .invoke_recorded(target(&facts), &mut accounting)
            .expect("the ordinary plan executes");
        assert_eq!(&selected, &direct);
        assert_eq!(field(&selected, "schema"), &schema);
        assert_zero_tail(&selected);

        let [(name, routes)] = empty_case(field(&selected, "issuance"), "Only") else {
            panic!("the selected plan returns the complete Only payload");
        };
        assert_eq!(name, "routes");
        assert_eq!(array(routes).len(), route_count);
        if let [route] = array(routes) {
            let issuer = typed
                .realized_machine_named("stamp")
                .expect("the reflected issuer")
                .symbol;
            let (identity, hermetic) =
                exact_symbol_identity(&typed, issuer).expect("issuer identity");
            assert!(hermetic);
            let revision = declaration_source_revision(&typed, issuer).expect("issuer source");
            let description = empty_case(route, "Machine");
            assert_eq!(description.len(), 3);
            for (name, value) in description {
                let BuildTimeValue::Text(bytes) = value else {
                    panic!("the reflected issuer has immutable identity bytes");
                };
                match name.as_str() {
                    "declaration_identity" => assert_eq!(bytes, identity.as_bytes()),
                    "source_revision" => assert_eq!(bytes, &revision),
                    "callable_identity" => assert!(!bytes.is_empty()),
                    _ => panic!("unexpected reflected issuer field {name}"),
                }
            }
        }
        assert!(accounting.has_complete_usage());
        accounting
            .validate_charges()
            .expect("complete invocation usage");
    }
}

#[test]
fn three_domains_share_policy_code_and_keep_their_own_issuance_receipts() {
    let source = format!(
        "{}\ndomain Ticket::Second access StampAccess;\ndomain Ticket::Third access StampAccess;",
        include_str!("selected_access_plan_family.omg")
    );
    let typed = schema_customer_source::source_with_core(
        &fixture_repository::root().join("source/library"),
        &source,
        semantic_vocabulary::PackageKeyIdentity::from_digest([0xA1; 32]).unwrap(),
        &[],
    )
    .unwrap();
    let issuer = typed.realized_machine_named("stamp").unwrap().symbol;
    let policy = typed
        .domain_definitions
        .iter()
        .find_map(|(_, domain)| {
            let policy = domain.access_policy.as_ref()?;
            let implementation = typed.conformance_by_symbol(policy.implementation())?;
            (typed.symbols.name(implementation.symbol) == "StampAccess")
                .then(|| implementation.rows[0].realization_machine)
        })
        .unwrap();
    let dependencies = crate::source_state::references::ComputationDependencyRows::of(&typed);
    let (edges, described) = dependencies.dependencies_of(&typed, policy).unwrap();
    assert!(edges.contains(&issuer));
    assert!(described.contains(&issuer));
    let mut program = PreparedBuildMachineProgram::prepare(&typed, None).unwrap();
    let calls: Vec<_> = typed
        .domain_definitions
        .iter()
        .filter_map(|(_, domain)| {
            let name = typed.symbols.name(domain.symbol);
            ["Stamped", "Second", "Third"]
                .iter()
                .any(|suffix| name.rsplit("::").next() == Some(*suffix))
                .then(|| {
                    super::domain_call(&typed, &program, domain.symbol)
                        .unwrap()
                        .plan
                })
        })
        .collect();
    assert_eq!(calls.len(), 3);
    program.share_round_calls(calls.clone());
    let mut accounting = SourceCompletionAccounting::default();
    let mut product = None;
    for plan in &calls {
        let caller = program.prepare_planned(plan).unwrap();
        let produced = caller.produce_invocation().unwrap();
        if let Some(first) = &product {
            assert!(std::sync::Arc::ptr_eq(first, &produced));
        } else {
            product = Some(produced);
        }
        caller
            .invoke_recorded(
                InvocationTarget {
                    name: None,
                    layout_target: None,
                    carrier_layout: None,
                    address_model: None,
                },
                &mut accounting,
            )
            .unwrap();
        assert_eq!(
            last_receipt(&accounting).requester(),
            caller.source_invocation_inputs().site.requester
        );
    }
    assert_eq!(accounting.receipts().len(), 3);
}

// The original selected-plan program names its actual issuer and then uses
// the governed value. Its returned description must remain linked to that
// declaration after source-free transport; a different owner cannot replace it.
#[test]
fn actual_policy_callers_keep_their_selected_declaration_after_transport() {
    let mut typed = typed_source(include_str!("selected_access_plan_family.omg"));
    let main = typed.realized_machine_named("main").unwrap().symbol;
    let entries = [main];
    let request = lowered_source_publication::Compilation {
        calling: None,
        providers: None,
        declaration_metadata: &[],
        entries: &entries,
        subjects: &[],
        purpose: source_provenance::DependencyScope::Product,
        selected: &[],
        bindings: &[],
        supplies: &[],
    };
    let mut accounting = SourceCompletionAccounting::default();
    evaluate(&mut typed, request, &mut accounting)
        .expect("evaluate the actual domain's selected policy with normal call accounting");
    let source = preparation::prepare_typed_trees(typed.clone(), &[], &[])
        .expect("ordinary preparation keeps the exact caller description");
    let accepted = judge_lowered_source::judge_terminal_source(
        source,
        request,
        terminal_codec::TerminalPublication::Portable,
    )
    .expect("the original governed program passes normal admission");
    let bytes = terminal_codec::encode_module(accepted.module()).unwrap();
    let restored = terminal_codec::decode_module(&bytes)
        .expect("the same policy links survive independent artifact receiving");
    let domain = restored
        .types
        .structural_domains
        .iter()
        .position(|domain| {
            domain.access_policy.as_ref().is_some_and(|plan| {
                plan.issuance
                    .as_ref()
                    .is_some_and(|routes| routes.len() == 1)
            })
        })
        .expect("one actual retained issuer");
    let route = &restored.types.structural_domains[domain]
        .access_policy
        .as_ref()
        .unwrap()
        .issuance
        .as_ref()
        .unwrap()[0];
    assert!(
        !route.0.0,
        "the actual selected issuer is an ordinary machine"
    );
    assert!(matches!(
        route.1,
        terminal_psi::StructuralEstablishmentRoute::ExactMachine { .. }
    ));
    let stamp = typed.realized_machine_named("stamp").unwrap().symbol;
    let stamp_identity = typed.normalized_hermetic_symbol_identity(stamp).unwrap();
    let stamp = restored
        .machines
        .iter()
        .find(|machine| {
            machine.declaration.as_ref().is_some_and(|declaration| {
                restored.identities.text(declaration.semantic_declaration)
                    == Some(stamp_identity.as_str())
            })
        })
        .expect("the actual issuer's normally checked body")
        .id;
    assert!(
        terminal_semantics::structural_qualifications::caller_matches_machine(
            &restored, stamp, route
        )
        .expect("match the actual declaration, entry and complete application")
    );
    let number = typed.realized_machine_named("number").unwrap().symbol;
    let number_identity = typed.normalized_hermetic_symbol_identity(number).unwrap();
    let other = restored
        .machines
        .iter()
        .filter_map(|machine| machine.declaration.as_ref())
        .find(|declaration| {
            restored.identities.text(declaration.semantic_declaration)
                == Some(number_identity.as_str())
        })
        .expect("the original program's other genuine declaration");
    let number = restored
        .machines
        .iter()
        .find(|machine| machine.declaration.as_ref() == Some(other))
        .unwrap()
        .id;
    assert!(
        !terminal_semantics::structural_qualifications::caller_matches_machine(
            &restored, number, route
        )
        .expect("another genuine machine is not the named caller")
    );
    let mut wrong_entry = restored.clone();
    wrong_entry
        .machines
        .iter_mut()
        .find(|machine| machine.id == stamp)
        .unwrap()
        .declaration
        .as_mut()
        .unwrap()
        .state = other.state.clone();
    assert!(
        !terminal_semantics::structural_qualifications::caller_matches_machine(
            &wrong_entry,
            stamp,
            route
        )
        .expect("a counted entry nominal cannot replace the exact original entry")
    );
    let mut redirected = restored.clone();
    let changed = redirected.types.structural_domains[domain]
        .access_policy
        .as_mut()
        .unwrap()
        .issuance
        .as_mut()
        .unwrap()
        .first_mut()
        .unwrap();
    let terminal_psi::StructuralEstablishmentRoute::ExactMachine {
        declaration,
        machine_identity,
    } = &mut changed.1
    else {
        unreachable!()
    };
    *declaration = other.machine.clone();
    *machine_identity = other.callable;
    let error = terminal_semantics::structural_qualifications::validate(&redirected)
        .expect_err("a valid description cannot name another genuine source declaration");
    assert_eq!(
        error.detail,
        "machine caller describes another source declaration or revision"
    );
    // An incoming program may already hold a qualified value. Its actual
    // field read must obey a received deny-all rule, even without a new cast.
    let reader = restored.machine(number).unwrap();
    assert!(reader.structural_parameters.iter().any(|parameter| {
        parameter
            .qualifications
            .contains(&restored.types.structural_domains[domain].id)
    }));
    assert!(reader.operations().any(|operation| {
        operation
            .kind
            .storage_uses()
            .iter()
            .any(|(_, access)| matches!(access, Some(access_vocabulary::AccessOperation::Read)))
    }));
    let mut denied_read = restored.clone();
    let policy = denied_read.types.structural_domains[domain]
        .access_policy
        .as_mut()
        .unwrap();
    policy
        .readers
        .push(((policy.schema.root(), Some(Vec::new())), Vec::new()));
    terminal_semantics::structural_qualifications::validate_access_policy(
        &denied_read,
        &denied_read.types.structural_domains[domain],
    )
    .expect("the denied whole-subject row still names its genuine declaration");
    let denied_bytes = terminal_codec::encode_module(&denied_read)
        .expect("serialize the actual program with its added deny-all read rule");
    // Inspection keeps canonical structure only; the access judgment runs
    // where the host prepares the received program for execution.
    let received = terminal_codec::decode_module(&denied_bytes)
        .expect("inspection checks canonical structure, not execution judgments");
    let Err(error) = terminal_codec::sealing::prepare_received_execution(&received) else {
        panic!("received program with a deny-all read rule was prepared for execution");
    };
    assert!(matches!(
        error,
        terminal_codec::CodecError::MalformedStructuralFoundation(
            "this function is not allowed to read this value"
        )
    ));
    // This is an ordinary program with an authored Trap ceiling. Execute its
    // accepted product; constant evaluation has a separate no-crash condition.
    let produced = accepted
        .produce(
            Default::default(),
            &mut artifacts::compile_timings::CompileTimings::default(),
        )
        .expect("publish the same accepted ordinary program");
    let program = terminal_interpreter::TerminalProgram::borrow(produced.view()).unwrap();
    let mut instance = program
        .instantiate(terminal_interpreter::TerminalInstantiation::default())
        .expect("the original program needs no external supply");
    let mut meter = terminal_work::WorkMeter::unbounded();
    assert_eq!(
        instance
            .invoke(&mut meter)
            .expect("execute the original main"),
        terminal_interpreter::TerminalExecutionStatus::Complete(
            terminal_interpreter::TerminalExecutionResult::Unit,
        ),
    );
    accounting.validate_charges().unwrap();
}

#[test]
fn a_selected_external_observation_survives_evaluation_before_supply() {
    use crate::source_state::domain::AccessPlanJudgment;
    const ORIGINAL: &str = include_str!("selected_access_plan_family.omg");
    let constructor = r"|access|::new_plan(@schema, |layout|::Issuance::Only { routes: [|reflect|::callable(stamp)] })";
    let plan = format!(
        r#"mutable plan: |layout|::AccessPlan = {constructor};
        |access|::observe(@mutable plan, |reflect|::field(Ticket::number),
            |layout|::FieldAccess::External {{
                read: |layout|::ExternalRead::Read, write: false, exposure: |layout|::Exposure::Exported
            }});
        plan"#
    );
    let source = ORIGINAL.replacen(constructor, &plan, 1);
    let mut typed = typed_source(&source);
    let entries = [typed.realized_machine_named("main").unwrap().symbol];
    let mut accounting = SourceCompletionAccounting::default();
    evaluate(
        &mut typed,
        lowered_source_publication::Compilation {
            calling: None,
            providers: None,
            declaration_metadata: &[],
            entries: &entries,
            subjects: &[],
            purpose: source_provenance::DependencyScope::Product,
            selected: &[],
            bindings: &[],
            supplies: &[],
        },
        &mut accounting,
    )
    .expect("evaluate the actual selected policy without installing any memory");
    let policy = typed
        .domain_definitions
        .iter()
        .find(|(_, domain)| domain.name.as_str() == "Ticket::Stamped")
        .unwrap()
        .1
        .access_policy
        .as_ref()
        .unwrap();
    let AccessPlanJudgment::Checked(checked) = &policy.plan else {
        panic!("the complete semantic plan was lost: {:?}", policy.plan);
    };
    let fields = checked.normalized.schema.governed_fields().unwrap();
    assert_eq!(fields.len(), 1);
    assert_eq!(
        checked.normalized.observations,
        vec![(
            fields[0].0,
            Some((
                access_vocabulary::ObservationDemand::External {
                    read: access_vocabulary::ExternalRead::Read,
                    write: false,
                },
                access_vocabulary::AccessExposure::Exported,
            ))
        )]
    );
    assert_eq!(checked.normalized.issuance.as_ref().unwrap().len(), 1);
    assert!(policy.plan_without_supply().is_err());
    accounting.validate_charges().unwrap();
}

fn with_selected_access_module(
    source: &str,
    entry: &str,
    inspect: impl FnOnce(&terminal_psi::TerminalModule),
) {
    let mut typed = typed_source(source);
    let package = semantic_vocabulary::PackageKeyIdentity::from_digest([0xA1; 32]).unwrap();
    let entries = [fixture_entry(&typed, package, entry)];
    let request = lowered_source_publication::Compilation {
        calling: None,
        providers: None,
        declaration_metadata: &[],
        entries: &entries,
        subjects: &[],
        purpose: source_provenance::DependencyScope::Product,
        selected: &[],
        bindings: &[],
        supplies: &[],
    };
    evaluate(
        &mut typed,
        request,
        &mut SourceCompletionAccounting::default(),
    )
    .unwrap();
    let prepared = preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
    let lowered = prepared_typed_trees_to_lowered_program::lower(
        prepared_typed_trees_to_lowered_program::CompilationLowering {
            owner: prepared,
            compilation: request,
            publication: terminal_codec::TerminalPublication::Invocation,
        },
    )
    .unwrap();
    let terminal_check_tables::TerminalCompilation::Prepared(compilation) = lowered.program()
    else {
        panic!("the selected entry has a concrete implementation")
    };
    let module = &compilation
        .closure
        .as_ref()
        .expect("the selected entry closure")
        .module;
    inspect(module);
}

#[test]
fn a_selected_writer_obeys_the_policy_of_the_referenced_field() {
    let open =
        include_str!("../../tests/fixtures/access/run/retained_reference_field_writer/main.omg");
    let denied = open.replace("cell.open.store", "cell.protected.store");
    for (source, permitted) in [(open, true), (denied.as_str(), false)] {
        with_selected_access_module(source, "send", |module| {
            let check = terminal_semantics::structural_qualifications::validate_shape(module);
            if permitted {
                check.expect("writing the ungoverned sibling of the protected field");
            } else {
                let diagnostic =
                    check.expect_err("the stored reference still points to governed storage");
                assert_eq!(
                    diagnostic.detail,
                    "this function is not allowed to write this value"
                );
            }
        });
    }
}

#[test]
fn a_selected_trait_reader_uses_only_its_authorized_ticket() {
    let original = include_str!("selected_access_plan_family.omg");
    let constructor = "|access|::new_plan(@schema, |layout|::Issuance::Only { routes: [|reflect|::callable(stamp)] })";
    let policy = format!(
        r"mutable plan: |layout|::AccessPlan = {constructor};
        |access|::allow_readers(@mutable plan, |layout|::AccessRegion::Subject {{ schema: schema }}, READERS);
        plan"
    );
    let selected = original.replacen(constructor, &policy, 1).replace(
        "machine number(ticket: Ticket in Stamped) -> i32 { ticket.number }",
        r"trait Inspect { machine field(ticket: @Ticket in Stamped) -> i32 reaches none; }
        TicketReader satisfies Inspect {
            machine field(ticket: @Ticket in Stamped) -> i32 reaches none { ticket.number }
        }
        machine forward<const Ops: Inspect>(ticket: @Ticket in Stamped) -> i32 reaches none {
            Ops::field(ticket)
        }
        machine number(ticket: Ticket in Stamped) -> i32 { forward::<TicketReader>(@ticket) }",
    );
    for reader in ["number", "Inspect::field", "complete"] {
        let source = selected.replace("READERS", &format!("[|reflect|::callable({reader})]"));
        with_selected_access_module(&source, "main", |module| {
            let check = terminal_semantics::structural_qualifications::validate_shape;
            let denial = "this function is not allowed to read this value";
            if reader == "complete" {
                let denied =
                    check(module).expect_err("an unrelated caller cannot read this Ticket");
                assert_eq!(denied.detail, denial);
            } else {
                check(module).expect("the listed caller may delegate its own Ticket");
                if reader == "Inspect::field" {
                    let mut direct = module.clone();
                    let mut calls = direct
                        .machines
                        .iter_mut()
                        .flat_map(|machine| &mut machine.blocks)
                        .flat_map(|block| &mut block.operations)
                        .filter(|op| op.required_contract.is_some());
                    let call = calls.next().expect("the selected public call");
                    assert!(
                        calls.next().is_none(),
                        "this fixture makes one selected call"
                    );
                    call.required_contract = None;
                    let refused = check(&direct)
                        .expect_err("calling the same body directly has no public authority");
                    assert_eq!(refused.detail, denial);
                }
            }
        });
    }
}

// The writer lends its permission only through the actual borrowed subject.
// The helper is deliberately absent from the policy's writer list; ordinary
// checked reborrowing must retain the caller's grant and its exact backing.
#[test]
fn actual_governed_reads_and_delegated_writes_execute_and_refuse_denied_axes() {
    let original = include_str!("selected_access_plan_family.omg");
    // change lends write access for partial field mutation (`ticket.number = 41`).
    // Partial field mutations keep the same issued value and are governed by
    // the domain's writer policy (`allow_writers`), not `Issuance::Only`.
    let plan = r#"mutable plan: |layout|::AccessPlan = |access|::new_plan(@schema,
            |layout|::Issuance::Only { routes: [|reflect|::callable(stamp)] });
        |access|::allow_readers(@mutable plan,
            |layout|::AccessRegion::Subject { schema: schema },
            [|reflect|::callable(number)]);
        |access|::allow_writers(@mutable plan,
            |layout|::AccessRegion::Subject { schema: schema },
            [|reflect|::callable(change)]);
        plan"#;
    let source = original.replacen(
        "|access|::new_plan(@schema, |layout|::Issuance::Only { routes: [|reflect|::callable(stamp)] })",
        plan,
        1,
    ).replace(
        "let observed: i32 = number(stamped(Ticket { number: 4 }));",
        "mutable ticket: Ticket in Stamped = stamped(Ticket { number: 4 });\n    change(@mutable ticket);\n    let observed: i32 = number(ticket);",
    ).replace("observed == 4", "observed == 41") + r#"

machine change(ticket: @mutable Ticket in Stamped) { write_number(ticket); }
machine write_number(ticket: @mutable Ticket in Stamped) { ticket.number = 41; }
"#;
    let denied_read = ("this function is not allowed to read this value", "number");
    let denied_write = (
        "this function is not allowed to write this value",
        "write_number",
    );
    for (source, denied) in [
        (source.clone(), None),
        (
            source.replace("[|reflect|::callable(number)]", "[]"),
            Some(denied_read),
        ),
        (
            source.replace("[|reflect|::callable(change)]", "[]"),
            Some(denied_write),
        ),
        // Returning from the permitted invocation ends its delegation. A
        // later direct helper call cannot reuse that grant on the same value.
        (
            source.replace(
                "change(@mutable ticket);",
                "change(@mutable ticket);\n    write_number(@mutable ticket);",
            ),
            Some(denied_write),
        ),
    ] {
        let mut typed = typed_source(&source);
        let main = typed.realized_machine_named("main").unwrap().symbol;
        let entries = [main];
        let request = lowered_source_publication::Compilation {
            calling: None,
            providers: None,
            declaration_metadata: &[],
            entries: &entries,
            subjects: &[],
            purpose: source_provenance::DependencyScope::Product,
            selected: &[],
            bindings: &[],
            supplies: &[],
        };
        let mut accounting = SourceCompletionAccounting::default();
        evaluate(&mut typed, request, &mut accounting)
            .expect("evaluate the actual complete selected read/write policy");
        let policy = typed
            .domain_definitions
            .iter()
            .map(|(_, domain)| domain)
            .find(|domain| domain.name.as_str() == "Ticket::Stamped")
            .and_then(|domain| domain.access_policy.as_ref())
            .expect("the original governed domain retains its selected policy");
        assert!(
            matches!(
                policy.plan,
                crate::source_state::domain::AccessPlanJudgment::Checked(_)
            ),
            "the original selected policy must be judged before checking its operations: {:?}",
            policy.plan,
        );
        let prepared = preparation::prepare_typed_trees(typed, &[], &[])
            .expect("retain the same selected declarations and checked borrows");
        let judged = judge_lowered_source::judge_terminal_source(
            prepared,
            request,
            terminal_codec::TerminalPublication::Portable,
        );
        if let Some((reason, owner)) = denied {
            let Err(error) = judged else {
                panic!("expected a refusal in {owner}: {reason}");
            };
            let detail = format!("{error:?}");
            assert!(detail.contains(reason), "{detail}");
            assert!(
                detail.contains(&format!("in machine `{owner}`")),
                "{detail}"
            );
            continue;
        }
        let accepted = judged.expect("the listed writer delegates to its ordinary helper");
        terminal_semantics::structural_qualifications::validate_shape(accepted.module())
            .expect("ordinary lowering checks the same permitted operations");
        let bytes = terminal_codec::encode_module(accepted.module()).unwrap();
        terminal_codec::decode_module(&bytes)
            .expect("the received program enforces the same exact caller and borrowed subject");
        // Changing only a saved permission list must be refused by both the
        // ordinary lowered checker and the receiving boundary.
        for axis in ["read", "write"] {
            let mut denied = accepted.module().clone();
            let plan = denied
                .types
                .structural_domains
                .iter_mut()
                .filter_map(|domain| domain.access_policy.as_mut())
                .find(|plan| !plan.readers.is_empty() && !plan.writers.is_empty())
                .expect("the original program retains both rule lists");
            let rules = if axis == "read" {
                &mut plan.readers
            } else {
                &mut plan.writers
            };
            for (_, callers) in rules {
                callers.clear();
            }
            let reason = format!("this function is not allowed to {axis} this value");
            for error in [
                terminal_semantics::structural_qualifications::validate_shape(&denied)
                    .expect_err("lowered checking must enforce the changed rule"),
                terminal_semantics::structural_qualifications::validate(&denied)
                    .expect_err("full checking must enforce the changed rule"),
            ] {
                assert!(error.detail.contains(&reason), "{error:?}");
            }
            let received = terminal_codec::decode_module(
                &terminal_codec::encode_module(&denied)
                    .expect("the changed rule retains the original portable declarations"),
            )
            .expect("inspection checks canonical structure, not execution judgments");
            let error = terminal_codec::sealing::prepare_received_execution(&received)
                .expect_err("saved deny rules cannot bypass the operation check");
            assert!(format!("{error:?}").contains(&reason), "{error:?}");
        }
        // A received program may contain only an observation restriction.
        // Its stored schema identifies the same number field used by main.
        let mut excluded = accepted.module().clone();
        let index = excluded
            .types
            .structural_domains
            .iter()
            .position(|domain| {
                domain
                    .access_policy
                    .as_ref()
                    .is_some_and(|plan| !plan.readers.is_empty())
            })
            .expect("governed Ticket");
        let carrier = excluded.types.structural_domains[index].carrier;
        let field = excluded
            .structural_type(carrier)
            .unwrap()
            .shape
            .fields_with_case()
            .next()
            .expect("Ticket.number")
            .1
            .identity;
        let plan = excluded.types.structural_domains[index]
            .access_policy
            .as_mut()
            .unwrap();
        let fields = plan.schema.governed_fields().unwrap();
        let [(node, _)] = fields.as_slice() else {
            panic!("Ticket has one field")
        };
        let coordinate = (
            *node,
            Some(vec![terminal_psi::StructuralPathSegment::Field(field)]),
        );
        plan.observations = vec![(coordinate, None)];
        plan.readers.clear();
        plan.writers.clear();
        let bytes_with_exclusion = terminal_codec::encode_module(&excluded).unwrap();
        let received_exclusion = terminal_codec::decode_module(&bytes_with_exclusion)
            .expect("inspection checks canonical structure, not execution judgments");
        let error = terminal_codec::sealing::prepare_received_execution(&received_exclusion)
            .expect_err("the received program writes its now-inaccessible field");
        assert!(
            format!("{error:?}").contains("this field is inaccessible"),
            "{error:?}"
        );
        let produced = accepted
            .produce(
                Default::default(),
                &mut artifacts::compile_timings::CompileTimings::default(),
            )
            .expect("produce the same checked read/write program");
        let received = std::sync::Arc::new(
            terminal_codec::CanonicalTerminalArtifact::from_bytes(
                &produced
                    .artifact()
                    .expect("the produced program has a portable artifact")
                    .to_bytes(),
            )
            .expect("decode the actual received program with its access rules"),
        );
        let host = psi_authorization::HostProducerTrust::accept("access plan test host");
        let received = psi_authorization::authorize_terminal_artifact(received, Some(&host))
            .expect("the host trusts this producer");
        for program in [
            terminal_interpreter::TerminalProgram::borrow(produced.view()).unwrap(),
            terminal_interpreter::TerminalProgram::admit(&received),
        ] {
            let mut instance = program
                .instantiate(terminal_interpreter::TerminalInstantiation::default())
                .expect("ordinary owned record needs no external supply");
            let mut meter = terminal_work::WorkMeter::unbounded();
            assert_eq!(
                instance
                    .invoke(&mut meter)
                    .expect("execute the same governed program"),
                terminal_interpreter::TerminalExecutionStatus::Complete(
                    terminal_interpreter::TerminalExecutionResult::Unit,
                )
            );
        }
    }
}

#[test]
fn ordinary_lifetime_invocation_keeps_schema_images_and_refuses_local_escape() {
    let source = r#"
use {omega}/language/core/types/reflect.omg;
        data Cell { value: u32; }
        machine describe() -> |reflect|::TypeSchema { |reflect|::schema::<Cell>() }
        machine carry<'text>(schema: |reflect|::TypeSchema<'text>) -> |reflect|::TypeSchema<'text> { schema }
        machine local_escape<'text>() -> @'text [u8] {
            let bytes: [u8; 1] = [7u8];
            let view: @[u8] = @bytes[..];
            view
        }
    "#;
    let typed = typed_source(source);
    let prepared = PreparedBuildMachineProgram::prepare(&typed, None).unwrap();
    let facts = facts();
    let mut accounting = SourceCompletionAccounting::default();
    let schema = reflected_schema(
        &typed,
        &prepared,
        "describe",
        target(&facts),
        &mut accounting,
    );
    let carry = typed.realized_machine_named("carry").unwrap().symbol;
    let returned = prepared
        .entry(carry, carry, std::slice::from_ref(&schema))
        .unwrap()
        .invoke_recorded(target(&facts), &mut accounting)
        .unwrap();
    assert_eq!(
        &returned, &schema,
        "the real query image survives the ordinary lifetime-bound call"
    );
    let local_escape = typed.realized_machine_named("local_escape").unwrap().symbol;
    let before = accounting.receipts().len();
    let error = prepared
        .entry(local_escape, local_escape, &[])
        .err()
        .expect("a fresh call lifetime cannot retain this callee's local array");
    assert!(error.contains("lifetime"), "{error}");
    assert!(
        !error.contains("not supported yet"),
        "the actual local-storage contract must reject: {error}"
    );
    assert_eq!(
        accounting.receipts().len(),
        before,
        "no evaluation of the escaping local borrow"
    );
    accounting.validate_charges().unwrap();
}

fn last_receipt(
    accounting: &SourceCompletionAccounting,
) -> std::sync::Arc<crate::compile_time_invocations::PureTerminalEvaluationReceipt> {
    let Some(crate::compile_time_invocations::PureEvaluationRecord::Invocation(receipt)) =
        accounting.receipts().last()
    else {
        panic!("the actual checked invocation has its own receipt")
    };
    receipt.clone()
}

fn query_call(
    typed: &crate::source_state::TypedTrees,
    name: &str,
) -> (
    symbols::SymbolHandle,
    crate::source_state::expression::ExpressionHandle,
) {
    let machine = typed
        .machines()
        .iter()
        .find(|machine| {
            machine.name.as_str() == name
                && typed
                    .symbols
                    .symbol_provenance_source_span(machine.symbol)
                    .and_then(|span| typed.symbols.source_file(span))
                    .is_some_and(|file| file.path.ends_with("query.omg"))
        })
        .expect("the query file declares the reflection customer");
    let [state] = typed.machine_states(machine).as_array().unwrap();
    let call = state
        .returned_expression(typed)
        .expect("the fixture returns its reflection query");
    (machine.symbol, call)
}

fn field_mut<'a>(value: &'a mut BuildTimeValue, name: &str) -> &'a mut BuildTimeValue {
    let BuildTimeValue::Struct { fields, .. } = value else {
        panic!("record data")
    };
    &mut fields.iter_mut().find(|(key, _)| key == name).unwrap().1
}

// This is ordinary checked plan construction, not a selected policy call. It
// exercises the semantic decoder with real descriptors before any authority
// consumer exists, and checks that a genuine record type cannot bless bad data.
#[test]
fn actual_access_plan_normalization_preserves_rules_and_authenticates_descriptions() {
    let typed = typed_source(SOURCE);
    let prepared = PreparedBuildMachineProgram::prepare(&typed, None).unwrap();
    let facts = facts();
    let mut accounting = SourceCompletionAccounting::default();
    let (author, expression) = query_call(&typed, "describe_cell_field");
    let description = prepared
        .entry_call(author, expression, &[])
        .unwrap()
        .invoke_recorded(target(&facts), &mut accounting)
        .expect("a visible VecCell carrier exposes its structural fields");
    assert_eq!(
        field(&description, "name"),
        &BuildTimeValue::Text(b"value".to_vec()),
    );
    assert_eq!(
        field(&description, "declaration_position"),
        &BuildTimeValue::Int(0)
    );

    let mut descriptions = Vec::new();
    for name in [
        "describe_rule_cell",
        "describe_machine",
        "describe_requirement",
    ] {
        let (author, expression) = query_call(&typed, name);
        let entry = prepared.entry_call(author, expression, &[]).unwrap();
        let value = entry
            .invoke_recorded(target(&facts), &mut accounting)
            .unwrap_or_else(|error| panic!("actual {name}: {error}"));
        descriptions.push((value, entry, last_receipt(&accounting)));
    }
    let (schema, query_entry, query) = &descriptions[0];
    let builder = typed
        .realized_machine_named("construct_observed_plan")
        .unwrap()
        .symbol;
    let arguments = [
        schema.clone(),
        descriptions[1].0.clone(),
        descriptions[2].0.clone(),
    ];
    let builder = prepared.entry(builder, builder, &arguments).unwrap();
    let produced = builder
        .invoke_recorded(target(&facts), &mut accounting)
        .expect("nonempty plan is constructed and returned through ordinary checked source");
    let result = last_receipt(&accounting);
    let normalized = super::legacy_returned_plan::normalize(query_entry, query, &builder, &result)
        .expect("exact query and result correspondence");
    // Domain snapshots retain this same complete result, including borrowed
    // function descriptions and the schema's original query visibility.
    let encoded = record_storage::encode(&normalized, record_storage::RecordLimits::default())
        .expect("record the actual normalized policy result");
    let retained = record_storage::decode::<access_admission::AccessPlan>(
        &encoded,
        record_storage::RecordLimits::default(),
    )
    .expect("recover the same complete normalized policy result");
    assert_eq!(retained, normalized);
    let mut foreign_region = normalized.clone();
    foreign_region.readers[0].0 = crate::source_state::reflection::SchemaNodeHandle::INVALID;
    let encoded = record_storage::encode(&foreign_region, record_storage::RecordLimits::default())
        .expect("stage the same result with a foreign region handle");
    let error = record_storage::decode::<access_admission::AccessPlan>(
        &encoded,
        record_storage::RecordLimits::default(),
    )
    .expect_err("a restored result cannot name a region outside its schema");
    assert!(
        error
            .to_string()
            .contains("exact semantic subject or field"),
        "{error}"
    );
    let issuers = normalized.issuance.as_ref().expect("explicit Only choice");
    assert_eq!(issuers.len(), 2);
    assert_eq!(
        issuers.iter().filter(|(required, _)| *required).count(),
        1,
        "a public requirement must remain distinct from a concrete machine"
    );
    let fields = normalized.schema.governed_fields().unwrap();
    assert_eq!(
        fields.len(),
        1,
        "the actual source-owned RuleCell value member"
    );
    let member = fields[0].0;
    assert_eq!(
        normalized.readers.len(),
        3,
        "parent and repeated field rows intersect"
    );
    assert!(
        normalized
            .readers
            .iter()
            .any(|(region, callers)| *region == normalized.schema.root() && callers.len() == 2)
    );
    assert!(
        normalized
            .readers
            .iter()
            .any(|(region, callers)| *region == member && callers.len() == 1)
    );
    assert!(
        normalized
            .readers
            .iter()
            .any(|(region, callers)| *region == member && callers.is_empty())
    );
    assert_eq!(
        normalized.writers,
        vec![(member, Vec::new())],
        "explicit empty is denial"
    );
    assert_eq!(normalized.observations.len(), 2);
    assert!(
        normalized.observations.contains(&(member, None)),
        "Inaccessible is an authored row"
    );
    assert!(
        normalized
            .observations
            .iter()
            .any(|(region, demand)| *region == member
                && *demand
                    == Some((
                        access_vocabulary::ObservationDemand::Stable {
                            read: true,
                            take: true,
                            write: false,
                            swap: true,
                        },
                        access_vocabulary::AccessExposure::Exported,
                    )))
    );

    let transport = typed
        .realized_machine_named("transport_observed_plan")
        .unwrap()
        .symbol;
    // Each altered value is still supplied to an ordinary checked call. The
    // receiving decoder must reject its semantic correspondence independently.
    for (component, reason) in [
        ("member_identity", "outside the actual schema subject"),
        (
            "source_revision",
            "another owner, application or source revision",
        ),
    ] {
        let mut altered = produced.clone();
        let BuildTimeValue::Array(entries) = field_mut(&mut altered, "fields") else {
            unreachable!()
        };
        *field_mut(field_mut(&mut entries[0], "field"), component) =
            BuildTimeValue::Text(b"foreign".to_vec());
        let entry = prepared
            .entry(transport, transport, &[schema.clone(), altered])
            .unwrap();
        entry
            .invoke_recorded(target(&facts), &mut accounting)
            .unwrap();
        let error = super::legacy_returned_plan::normalize(
            query_entry,
            query,
            &entry,
            &last_receipt(&accounting),
        )
        .unwrap_err();
        assert!(error.contains(reason), "{error}");
    }
    let mut altered = produced.clone();
    let BuildTimeValue::Case { payload, .. } = field_mut(&mut altered, "issuance") else {
        unreachable!()
    };
    let (_, BuildTimeValue::Array(routes)) = &mut payload[0] else {
        unreachable!()
    };
    let BuildTimeValue::Case { variant, .. } = &mut routes[0] else {
        unreachable!()
    };
    *variant = "Requirement".into();
    let entry = prepared
        .entry(transport, transport, &[schema.clone(), altered])
        .unwrap();
    entry
        .invoke_recorded(target(&facts), &mut accounting)
        .unwrap();
    let error = super::legacy_returned_plan::normalize(
        query_entry,
        query,
        &entry,
        &last_receipt(&accounting),
    )
    .unwrap_err();
    assert!(
        error.contains("callable description is not bound to the actual source"),
        "{error}"
    );

    let lookalike = typed
        .realized_machine_named("construct_lookalike")
        .unwrap()
        .symbol;
    let entry = prepared
        .entry(lookalike, lookalike, std::slice::from_ref(schema))
        .unwrap();
    entry
        .invoke_recorded(target(&facts), &mut accounting)
        .unwrap();
    let error = super::legacy_returned_plan::normalize(
        query_entry,
        query,
        &entry,
        &last_receipt(&accounting),
    )
    .unwrap_err();
    assert!(
        error.contains("not the genuine core AccessPlan declaration"),
        "{error}"
    );
    accounting.validate_charges().unwrap();
}

#[test]
fn access_view_accessor_passes_static_reach_during_stage_05_declaration() {
    let source = r#"
use {omega}/language/core/memory/access.omg;
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg as reflection;

public data Cell { value: u32; }
public domain Cell::Mapped access CellPolicy;
public data CellStorage = |layout|::LayoutStorage<Cell, CellLayout>;
public data CellView = CellStorage in Cell::Mapped;

public CellLayout satisfies |layout|::FixedLayout<Cell> {
    public machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan
    reaches none {
        mutable entries: [|layout|::FieldEntry; 64];
        entries[0] = |layout|::FieldEntry {
            key: schema.fields[0].key,
            representation: |layout|::FieldPlan::At { offset: 0 },
        };
        |layout|::LayoutPlan { entries: entries, entry_count: 1, size_fixed: 4, size_is_dynamic: false, align: 4 }
    }
}

public CellPolicy satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflection|::TypeSchema) -> |layout|::AccessPlan
    reaches none {
        mutable plan: |layout|::AccessPlan = |access|::new_plan(@schema, |layout|::Issuance::Unrestricted);
        |access|::observe(
            @mutable plan,
            |reflection|::field(Cell::value),
            |layout|::FieldAccess::External {
                read: |layout|::ExternalRead::Read,
                write: true,
                exposure: |layout|::Exposure::Exported,
            },
        );
        plan
    }
}

data HookFn = machine(value: u32) -> u32;

machine read_with_callback<const Hook: HookFn>(view: @CellView) -> u32 {
    Hook(view.value)
}

machine passthrough(x: u32) -> u32 { x }

machine main(view: @CellView) -> u32 {
    read_with_callback::<passthrough>(view)
}
"#;
    let mut typed = typed_source(source);
    let entry = typed.realized_machine_named("main").unwrap().symbol;
    let mut accounting = SourceCompletionAccounting::default();
    let request = lowered_source_publication::Compilation {
        calling: None,
        providers: None,
        declaration_metadata: &[],
        entries: &[entry],
        subjects: &[],
        purpose: source_provenance::DependencyScope::Product,
        selected: &[],
        bindings: &[],
        supplies: &[],
    };
    let target_facts = facts();
    let scopes = [crate::compile_time_invocations::FixedLayoutTargetScope {
        checks_subject: false,
        target: target_facts.profile.clone(),
        facts: Some(target_facts),
        entry_declarations: vec![entry],
        provider_declarations: Vec::new(),
    }];
    crate::compile_time_invocations::evaluate_demanded_values(
        &mut typed,
        &crate::compile_time_invocations::ValueDemand {
            deferred_subject_machines: None,
            compilation: request,
            constant_providers: Default::default(),
            layout_scopes: &scopes,
            authority: None,
            source_consent: None,
        },
        &mut accounting,
    )
    .expect("fixed layout and access policy plans evaluate");
    let prepared = preparation::prepare_typed_trees(typed, &[], &[])
        .expect("access view with callback prepares");
    let entry = prepared
        .trees()
        .realized_machine_named("main")
        .unwrap()
        .symbol;
    let lowered = prepared_typed_trees_to_lowered_program::prepare_compilation(
        &prepared,
        lowered_source_publication::Compilation {
            calling: None,
            providers: None,
            declaration_metadata: &[],
            entries: &[entry],
            subjects: &[],
            purpose: source_provenance::DependencyScope::Product,
            selected: &[],
            bindings: &[],
            supplies: &[],
        },
        terminal_codec::TerminalPublication::Portable,
    )
    .expect("generated accessor boundary must pass Stage 05 static reach derivation");
    let verdicts = lowered_program_to_checked_program::judge_compilation(lowered.program);
    assert!(
        verdicts.iter().all(|v| matches!(
            v,
            Ok(lowered_program_to_checked_program::RouteVerdict::Accepted(
                _
            ))
        )),
        "generated accessor boundary inside static-reach caller must accept: {verdicts:?}"
    );
}

fn evaluate_domain_plans(source: &str, entry_name: &str) -> crate::source_state::TypedTrees {
    let mut typed = typed_source(source);
    let entry = typed.realized_machine_named(entry_name).unwrap().symbol;
    let entries = [entry];
    let request = lowered_source_publication::Compilation {
        calling: None,
        providers: None,
        declaration_metadata: &[],
        entries: &entries,
        subjects: &[],
        purpose: source_provenance::DependencyScope::Product,
        selected: &[],
        bindings: &[],
        supplies: &[],
    };
    let mut accounting = SourceCompletionAccounting::default();
    evaluate(&mut typed, request, &mut accounting).expect("evaluate domain access policy");
    typed
}

fn domain_plan<'a>(
    typed: &'a crate::source_state::TypedTrees,
    domain_name: &str,
) -> &'a crate::source_state::domain::AccessPlanJudgment {
    &typed
        .domain_definitions
        .iter()
        .map(|(_, domain)| domain)
        .find(|domain| domain.name.as_str() == domain_name)
        .and_then(|domain| domain.access_policy.as_ref())
        .expect("domain retains its access policy")
        .plan
}

#[test]
fn whole_subject_and_field_collection_overloads_match_named_fields_and_reject_foreign_subjects() {
    let base = r#"
use {omega}/language/core/memory/access.omg;
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg;

public data Account { balance: u32; limit: u32; }
public data Other { value: u32; }

public domain Account::Whole access WholePolicy;
public domain Account::Enumerated access EnumeratedPolicy;
public domain Account::Named access NamedPolicy;
public domain Account::Subset access SubsetPolicy;
public domain Account::ForeignSchema access ForeignSchemaPolicy;
public domain Account::ForeignFields access ForeignFieldsPolicy;
public domain Account::ForeignSlice access ForeignSlicePolicy;

machine read_account(account: @Account) -> u32 { account.balance }
machine write_account(account: @mutable Account) { account.balance = 1; }

WholePolicy satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan {
        mutable plan: |layout|::AccessPlan =
            |access|::new_plan(@schema, |layout|::Issuance::Unrestricted);
        |access|::allow_readers(@mutable plan, schema, [|reflect|::callable(read_account)]);
        |access|::allow_writers(@mutable plan, schema, [|reflect|::callable(write_account)]);
        plan
    }
}

EnumeratedPolicy satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan {
        mutable plan: |layout|::AccessPlan =
            |access|::new_plan(@schema, |layout|::Issuance::Unrestricted);
        |access|::allow_readers(
            @mutable plan,
            |reflect|::fields(Account),
            [|reflect|::callable(read_account)],
        );
        |access|::allow_writers(
            @mutable plan,
            |reflect|::fields_from_schema(@schema),
            [|reflect|::callable(write_account)],
        );
        plan
    }
}

NamedPolicy satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan {
        mutable plan: |layout|::AccessPlan =
            |access|::new_plan(@schema, |layout|::Issuance::Unrestricted);
        |access|::allow_readers(
            @mutable plan,
            |reflect|::field(Account::balance),
            [|reflect|::callable(read_account)],
        );
        |access|::allow_readers(
            @mutable plan,
            |reflect|::field(Account::limit),
            [|reflect|::callable(read_account)],
        );
        |access|::allow_writers(
            @mutable plan,
            |reflect|::field(Account::balance),
            [|reflect|::callable(write_account)],
        );
        |access|::allow_writers(
            @mutable plan,
            |reflect|::field(Account::limit),
            [|reflect|::callable(write_account)],
        );
        plan
    }
}

SubsetPolicy satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan {
        mutable plan: |layout|::AccessPlan =
            |access|::new_plan(@schema, |layout|::Issuance::Unrestricted);
        |access|::allow_readers(
            @mutable plan,
            [|reflect|::field(Account::balance)],
            [|reflect|::callable(read_account)],
        );
        |access|::allow_writers(@mutable plan, [], [|reflect|::callable(write_account)]);
        plan
    }
}

ForeignSchemaPolicy satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan {
        mutable plan: |layout|::AccessPlan =
            |access|::new_plan(@schema, |layout|::Issuance::Unrestricted);
        |access|::allow_writers(
            @mutable plan,
            |reflect|::schema::<Other>(),
            [|reflect|::callable(write_account)],
        );
        plan
    }
}

ForeignFieldsPolicy satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan {
        mutable plan: |layout|::AccessPlan =
            |access|::new_plan(@schema, |layout|::Issuance::Unrestricted);
        |access|::allow_readers(
            @mutable plan,
            |reflect|::fields(Other),
            [|reflect|::callable(read_account)],
        );
        plan
    }
}

ForeignSlicePolicy satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan {
        mutable plan: |layout|::AccessPlan =
            |access|::new_plan(@schema, |layout|::Issuance::Unrestricted);
        |access|::allow_writers(
            @mutable plan,
            [|reflect|::field(Other::value)],
            [|reflect|::callable(write_account)],
        );
        plan
    }
}

machine main(
    _whole: Account in Whole,
    _enumerated: Account in Enumerated,
    _named: Account in Named,
    _subset: Account in Subset,
    _foreign_schema: Account in ForeignSchema,
    _foreign_fields: Account in ForeignFields,
    _foreign_slice: Account in ForeignSlice
) {}
"#;

    let typed = evaluate_domain_plans(base, "main");
    let whole = match domain_plan(&typed, "Account::Whole") {
        crate::source_state::domain::AccessPlanJudgment::Checked(plan) => plan,
        other => panic!("whole-subject policy must evaluate cleanly: {other:?}"),
    };
    assert_eq!(whole.normalized.readers.len(), 1);
    assert_eq!(
        whole.normalized.readers[0].0,
        whole.normalized.schema.root()
    );
    assert_eq!(whole.normalized.writers.len(), 1);
    assert_eq!(
        whole.normalized.writers[0].0,
        whole.normalized.schema.root()
    );

    let named = match domain_plan(&typed, "Account::Named") {
        crate::source_state::domain::AccessPlanJudgment::Checked(plan) => plan,
        other => panic!("named-field policy must evaluate cleanly: {other:?}"),
    };
    let subset = match domain_plan(&typed, "Account::Subset") {
        crate::source_state::domain::AccessPlanJudgment::Checked(plan) => plan,
        other => panic!("subset and empty-slice policy must evaluate cleanly: {other:?}"),
    };
    assert_eq!(subset.normalized.readers.len(), 1);
    assert_eq!(
        subset.normalized.readers[0].0, named.normalized.readers[0].0,
        "subset slice must target only the selected field"
    );
    assert!(
        subset.normalized.writers.is_empty(),
        "empty field slice must add zero writer rules"
    );

    let enumerated = match domain_plan(&typed, "Account::Enumerated") {
        crate::source_state::domain::AccessPlanJudgment::Checked(plan) => plan,
        other => panic!("field-collection policy must evaluate cleanly: {other:?}"),
    };
    assert_eq!(enumerated.normalized.readers.len(), 2);
    assert_eq!(enumerated.normalized.writers.len(), 2);
    assert_eq!(
        enumerated.normalized.readers, named.normalized.readers,
        "enumerated field reader rules must match direct named-field rules"
    );
    assert_eq!(
        enumerated.normalized.writers, named.normalized.writers,
        "enumerated field writer rules must match direct named-field rules"
    );

    for (domain, expected_reason) in [
        (
            "Account::ForeignSchema",
            "whole-subject rule describes another actual schema",
        ),
        (
            "Account::ForeignFields",
            "another owner, application or source revision",
        ),
        (
            "Account::ForeignSlice",
            "another owner, application or source revision",
        ),
    ] {
        let crate::source_state::domain::AccessPlanJudgment::Unjudged(reason) =
            domain_plan(&typed, domain)
        else {
            panic!("{domain} must reject foreign schema or field rules");
        };
        assert!(
            reason.contains(expected_reason),
            "{domain} expected `{expected_reason}`, got `{reason}`"
        );
    }
}

#[test]
fn u32_empty_field_selection_differs_from_whole_subject_restriction() {
    let source = r#"
use {omega}/language/core/memory/access.omg;
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg;

public domain u32::EmptySelection access EmptySelectionPolicy;
public domain u32::WholeScalar access WholeScalarPolicy;

EmptySelectionPolicy satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan {
        mutable plan: |layout|::AccessPlan =
            |access|::new_plan(@schema, |layout|::Issuance::Unrestricted);
        |access|::allow_readers(@mutable plan, |reflect|::fields(u32), []);
        |access|::allow_writers(@mutable plan, |reflect|::fields_from_schema(@schema), []);
        plan
    }
}

WholeScalarPolicy satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan {
        mutable plan: |layout|::AccessPlan =
            |access|::new_plan(@schema, |layout|::Issuance::Unrestricted);
        |access|::allow_readers(@mutable plan, schema, []);
        |access|::allow_writers(@mutable plan, schema, []);
        plan
    }
}

machine main(_empty: u32 in EmptySelection, _whole: u32 in WholeScalar) {}
"#;

    let typed = evaluate_domain_plans(source, "main");
    let empty = match domain_plan(&typed, "u32::EmptySelection") {
        crate::source_state::domain::AccessPlanJudgment::Checked(plan) => plan,
        other => panic!("empty field selection on u32 must evaluate cleanly: {other:?}"),
    };
    assert!(
        empty.normalized.readers.is_empty(),
        "fields(u32) selects zero fields and adds no reader restriction"
    );
    assert!(
        empty.normalized.writers.is_empty(),
        "fields_from_schema(u32) selects zero fields and adds no writer restriction"
    );

    let whole = match domain_plan(&typed, "u32::WholeScalar") {
        crate::source_state::domain::AccessPlanJudgment::Checked(plan) => plan,
        other => panic!("whole-subject restriction on u32 must evaluate cleanly: {other:?}"),
    };
    assert_eq!(
        whole.normalized.readers,
        vec![(whole.normalized.schema.root(), Vec::new())],
        "passing u32's schema restricts reading the whole scalar"
    );
    assert_eq!(
        whole.normalized.writers,
        vec![(whole.normalized.schema.root(), Vec::new())],
        "passing u32's schema restricts writing the whole scalar"
    );
}

#[test]
fn removed_type_schema_root_is_no_longer_resolved() {
    let source = r#"
use {omega}/language/core/types/reflect.omg;
machine main() {
    let schema: |reflect|::TypeSchema = |reflect|::schema::<u32>();
    let _region = |reflect|::TypeSchema::root(@schema);
}
"#;
    let result = schema_customer_source::source_with_core(
        &fixture_repository::root().join("source/library"),
        source,
        semantic_vocabulary::PackageKeyIdentity::from_digest([0xA1; 32]).unwrap(),
        &[],
    );
    assert!(
        result.is_err(),
        "core TypeSchema::root must be removed and refused by resolution"
    );
}

#[test]
fn issued_by_and_issued_by_any_policies_enforce_exact_issuers() {
    let positive = r#"
use {omega}/language/core/memory/access.omg as access;
use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/types/reflect.omg as reflect;

public data Folder { id: u64; }
public domain Folder::Writable
    access |layout|::IssuedBy<|reflect|::callable(choose_folder)>;
public domain Folder::Readable
    access |layout|::IssuedBy<|reflect|::callable(read_folder)>;

public data Handle { fd: u64; }
public domain Handle::Open
    access |layout|::IssuedByAny<2, [|reflect|::callable(open_file), |reflect|::callable(open_dir)]>;

public data Sealed { tag: u64; }
public domain Sealed::Empty
    access |layout|::IssuedByAny<0, []>;

public machine choose_folder() -> Folder in Writable ensures result.id == 1 {
    Folder { id: 1 } as +Writable
}

public machine read_folder() -> Folder in Readable ensures result.id == 2 {
    Folder { id: 2 } as +Readable
}

public machine open_file() -> Handle in Open ensures result.fd == 3 {
    Handle { fd: 3 } as +Open
}

public machine open_dir() -> Handle in Open ensures result.fd == 4 {
    Handle { fd: 4 } as +Open
}

public machine forward_sealed(value: Sealed in Empty) -> Sealed in Empty {
    value
}

public machine main() -> u64 {
    let folder: Folder in Writable = choose_folder();
    let readable: Folder in Readable = read_folder();
    let file: Handle in Open = open_file();
    let dir: Handle in Open = open_dir();
    folder.id + readable.id + file.fd + dir.fd
}
"#;
    let typed = evaluate_domain_plans(positive, "main");
    let writable = match domain_plan(&typed, "Folder::Writable") {
        crate::source_state::domain::AccessPlanJudgment::Checked(plan) => plan,
        other => panic!("IssuedBy plan must evaluate cleanly: {other:?}"),
    };
    let crate::source_state::domain::CheckedIssuance::Only(writable_routes) = &writable.issuance
    else {
        panic!("IssuedBy must produce Issuance::Only");
    };
    assert_eq!(writable_routes.len(), 1);

    let readable = match domain_plan(&typed, "Folder::Readable") {
        crate::source_state::domain::AccessPlanJudgment::Checked(plan) => plan,
        other => panic!("second IssuedBy plan must evaluate cleanly: {other:?}"),
    };
    let crate::source_state::domain::CheckedIssuance::Only(readable_routes) = &readable.issuance
    else {
        panic!("second IssuedBy must produce Issuance::Only");
    };
    assert_eq!(readable_routes.len(), 1);
    assert_ne!(
        writable_routes, readable_routes,
        "distinct IssuedBy static arguments must not collide"
    );

    let open = match domain_plan(&typed, "Handle::Open") {
        crate::source_state::domain::AccessPlanJudgment::Checked(plan) => plan,
        other => panic!("IssuedByAny plan must evaluate cleanly: {other:?}"),
    };
    let crate::source_state::domain::CheckedIssuance::Only(open_routes) = &open.issuance else {
        panic!("IssuedByAny must produce Issuance::Only");
    };
    assert_eq!(open_routes.len(), 2);

    // Negative twin 0: cross-domain issuance between two IssuedBy specializations is rejected.
    let cross_issue = r#"
use {omega}/language/core/memory/access.omg as access;
use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/types/reflect.omg as reflect;

public data Folder { id: u64; }
public domain Folder::Writable
    access |layout|::IssuedBy<|reflect|::callable(choose_folder)>;
public domain Folder::Readable
    access |layout|::IssuedBy<|reflect|::callable(read_folder)>;

public machine choose_folder() -> Folder in Writable { Folder { id: 1 } as +Writable }
public machine read_folder() -> Folder in Writable { Folder { id: 2 } as +Writable }
"#;
    let cross_typed = evaluate_domain_plans(cross_issue, "read_folder");
    let cross_entries = [cross_typed
        .realized_machine_named("read_folder")
        .unwrap()
        .symbol];
    let cross_prepared = preparation::prepare_typed_trees(cross_typed, &[], &[]).unwrap();
    let cross_err = judge_lowered_source::judge_terminal_source(
        cross_prepared,
        lowered_source_publication::Compilation {
            calling: None,
            providers: None,
            declaration_metadata: &[],
            entries: &cross_entries,
            subjects: &[],
            purpose: source_provenance::DependencyScope::Product,
            selected: &[],
            bindings: &[],
            supplies: &[],
        },
        terminal_codec::TerminalPublication::Portable,
    )
    .expect_err("read_folder must not issue Folder::Writable");
    assert!(
        diagnostics::join_messages(&cross_err)
            .contains("not one of the domain's establishment routes")
    );

    let entries = [typed.realized_machine_named("main").unwrap().symbol];
    let prepared = preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
    judge_lowered_source::judge_terminal_source(
        prepared,
        lowered_source_publication::Compilation {
            calling: None,
            providers: None,
            declaration_metadata: &[],
            entries: &entries,
            subjects: &[],
            purpose: source_provenance::DependencyScope::Product,
            selected: &[],
            bindings: &[],
            supplies: &[],
        },
        terminal_codec::TerminalPublication::Portable,
    )
    .expect("authorized issuers under IssuedBy and IssuedByAny must pass checking");

    // Negative twin 1: unauthorized machine cannot issue Folder::Writable.
    let forge_writable = r#"
use {omega}/language/core/memory/access.omg as access;
use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/types/reflect.omg as reflect;

public data Folder { id: u64; }
public domain Folder::Writable
    access |layout|::IssuedBy<|reflect|::callable(choose_folder)>;

public machine choose_folder() -> Folder in Writable {
    Folder { id: 1 } as +Writable
}

public machine forge_folder() -> Folder in Writable {
    Folder { id: 2 } as +Writable
}
"#;
    let typed = evaluate_domain_plans(forge_writable, "forge_folder");
    let entries = [typed.realized_machine_named("forge_folder").unwrap().symbol];
    let prepared = preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
    let error = judge_lowered_source::judge_terminal_source(
        prepared,
        lowered_source_publication::Compilation {
            calling: None,
            providers: None,
            declaration_metadata: &[],
            entries: &entries,
            subjects: &[],
            purpose: source_provenance::DependencyScope::Product,
            selected: &[],
            bindings: &[],
            supplies: &[],
        },
        terminal_codec::TerminalPublication::Portable,
    )
    .expect_err("forger under IssuedBy must be rejected");
    let text = diagnostics::join_messages(&error);
    assert!(
        text.contains("not one of the domain's establishment routes"),
        "{text}"
    );

    // Negative twin 2: unauthorized machine cannot issue Handle::Open under IssuedByAny.
    let forge_open = r#"
use {omega}/language/core/memory/access.omg as access;
use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/types/reflect.omg as reflect;

public data Handle { fd: u64; }
public domain Handle::Open
    access |layout|::IssuedByAny<2, [|reflect|::callable(open_file), |reflect|::callable(open_dir)]>;

public machine open_file() -> Handle in Open { Handle { fd: 3 } as +Open }
public machine open_dir() -> Handle in Open { Handle { fd: 4 } as +Open }
public machine forge_handle() -> Handle in Open { Handle { fd: 9 } as +Open }
"#;
    let typed = evaluate_domain_plans(forge_open, "forge_handle");
    let entries = [typed.realized_machine_named("forge_handle").unwrap().symbol];
    let prepared = preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
    let error = judge_lowered_source::judge_terminal_source(
        prepared,
        lowered_source_publication::Compilation {
            calling: None,
            providers: None,
            declaration_metadata: &[],
            entries: &entries,
            subjects: &[],
            purpose: source_provenance::DependencyScope::Product,
            selected: &[],
            bindings: &[],
            supplies: &[],
        },
        terminal_codec::TerminalPublication::Portable,
    )
    .expect_err("forger under IssuedByAny must be rejected");
    let text = diagnostics::join_messages(&error);
    assert!(
        text.contains("not one of the domain's establishment routes"),
        "{text}"
    );

    // Negative twin 3: IssuedByAny<0, []> admits nobody.
    let forge_empty = r#"
use {omega}/language/core/memory/access.omg as access;
use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/types/reflect.omg as reflect;

public data Sealed { tag: u64; }
public domain Sealed::Empty access |layout|::IssuedByAny<0, []>;
public machine forge_sealed() -> Sealed in Empty { Sealed { tag: 1 } as +Empty }
"#;
    let typed = evaluate_domain_plans(forge_empty, "forge_sealed");
    let entries = [typed.realized_machine_named("forge_sealed").unwrap().symbol];
    let prepared = preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
    let error = judge_lowered_source::judge_terminal_source(
        prepared,
        lowered_source_publication::Compilation {
            calling: None,
            providers: None,
            declaration_metadata: &[],
            entries: &entries,
            subjects: &[],
            purpose: source_provenance::DependencyScope::Product,
            selected: &[],
            bindings: &[],
            supplies: &[],
        },
        terminal_codec::TerminalPublication::Portable,
    )
    .expect_err("IssuedByAny<0, []> must deny every issuer");
    let text = diagnostics::join_messages(&error);
    assert!(
        text.contains("not one of the domain's establishment routes"),
        "{text}"
    );

    // Negative twin 4: IssuedByAny with wrong array length is unjudged and rejected.
    let wrong_length = r#"
use {omega}/language/core/memory/access.omg as access;
use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/types/reflect.omg as reflect;

public data Handle { fd: u64; }
public domain Handle::Bad
    access |layout|::IssuedByAny<2, [|reflect|::callable(open_file)]>;

public machine open_file() -> Handle in Bad { Handle { fd: 3 } as +Bad }
"#;
    let typed = evaluate_domain_plans(wrong_length, "open_file");
    assert!(
        matches!(
            domain_plan(&typed, "Handle::Bad"),
            crate::source_state::domain::AccessPlanJudgment::Unjudged(_)
        ),
        "length mismatch in IssuedByAny must fail plan evaluation"
    );
}

#[test]
fn custom_generic_access_policy_sets_issuance_and_reader_rules() {
    let source = r#"
use {omega}/language/core/memory/access.omg as access;
use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/types/reflect.omg as reflect;

public CustomPolicy<
    const Issuer: |reflect|::CallableInfo,
    const Reader: |reflect|::CallableInfo
> satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan
    reaches none
    {
        mutable plan: |layout|::AccessPlan = |access|::new_plan(
            @schema,
            |layout|::Issuance::Only { routes: [Issuer] }
        );
        |access|::allow_readers(@mutable plan, schema, [Reader]);
        plan
    }
}

public data Secret { code: u64; }
public domain Secret::Vaulted
    access CustomPolicy<|reflect|::callable(seal), |reflect|::callable(audit)>;

public machine seal() -> Secret in Vaulted { Secret { code: 42 } as +Vaulted }
public machine audit(value: Secret in Vaulted) -> u64 { value.code }
public machine main() -> u64 { audit(seal()) }
"#;
    let typed = evaluate_domain_plans(source, "main");
    let plan = match domain_plan(&typed, "Secret::Vaulted") {
        crate::source_state::domain::AccessPlanJudgment::Checked(plan) => plan,
        other => panic!("custom generic policy must evaluate cleanly: {other:?}"),
    };
    let crate::source_state::domain::CheckedIssuance::Only(routes) = &plan.issuance else {
        panic!("custom generic policy must produce Issuance::Only");
    };
    assert_eq!(routes.len(), 1);
    assert_eq!(plan.normalized.readers.len(), 1);
    assert_eq!(plan.normalized.readers[0].1.len(), 1);
}

#[test]
fn domain_casts_settle_on_calls_matches_annotated_locals_and_references_end_to_end() {
    let positive = r#"
use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/types/reflect.omg as reflect;

public data Flag { case A; case B; }
public data Cell { value: u32; }
public domain u32::Positive requires self > 0;
public domain u32::Even requires self % 2 == 0;
public domain Cell::NonZero requires self.value > 0;

public machine produce() -> u32 in Positive ensures (result as -Positive) == 4u32 { 4u32 as +Positive }

public machine exercise(flag: Flag, input: @Cell in NonZero) -> u32 {
    let from_call: u32 = produce() as -Positive;
    let from_match: u32 = match flag {
        Flag::A -> 2u32 as +Positive,
        Flag::B -> 6u32 as +Positive,
    } as -Positive;
    let plain_local: u32 = 8u32 as +Even as -Even;
    let ref_val: @Cell = input as -NonZero;
    match ref_val.value > 0u32 {
        true -> from_call + from_match + plain_local,
        false -> 0u32,
    }
}
"#;
    let typed = evaluate_domain_plans(positive, "exercise");
    let entries = [typed.realized_machine_named("exercise").unwrap().symbol];
    let prepared = preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
    judge_lowered_source::judge_terminal_source(
        prepared,
        lowered_source_publication::Compilation {
            calling: None,
            providers: None,
            declaration_metadata: &[],
            entries: &entries,
            subjects: &[],
            purpose: source_provenance::DependencyScope::Product,
            selected: &[],
            bindings: &[],
            supplies: &[],
        },
        terminal_codec::TerminalPublication::Portable,
    )
    .expect("domain casts on calls, matches, annotated locals and references must check cleanly");
}

#[test]
fn zero_initialized_locals_enforce_issued_by_access_policies() {
    let positive = r#"
use {omega}/language/core/memory/access.omg as access;
use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/types/reflect.omg as reflect;

public data Token { id: u64; }
public domain Token::Issued
    access |layout|::IssuedBy<|reflect|::callable(make_holder)>;
public domain u64::ZeroCount
    requires self == 0
    access |layout|::IssuedBy<|reflect|::callable(make_holder)>;
public data Holder {
    token: Token in Issued;
    count: u64 in ZeroCount;
}

public machine make_holder() -> Holder {
    let h: Holder;
    h
}

public machine main() -> u64 {
    let holder: Holder = make_holder();
    holder.token.id
}
"#;
    let typed = evaluate_domain_plans(positive, "main");
    let entries = [typed.realized_machine_named("main").unwrap().symbol];
    let prepared = preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
    judge_lowered_source::judge_terminal_source(
        prepared,
        lowered_source_publication::Compilation {
            calling: None,
            providers: None,
            declaration_metadata: &[],
            entries: &entries,
            subjects: &[],
            purpose: source_provenance::DependencyScope::Product,
            selected: &[],
            bindings: &[],
            supplies: &[],
        },
        terminal_codec::TerminalPublication::Portable,
    )
    .expect("zero-initialized local with IssuedBy fields must check inside authorized issuer");

    let forge = positive.replace("let holder: Holder = make_holder();", "let holder: Holder;");
    let typed = evaluate_domain_plans(&forge, "main");
    let entries = [typed.realized_machine_named("main").unwrap().symbol];
    let prepared = preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
    let error = judge_lowered_source::judge_terminal_source(
        prepared,
        lowered_source_publication::Compilation {
            calling: None,
            providers: None,
            declaration_metadata: &[],
            entries: &entries,
            subjects: &[],
            purpose: source_provenance::DependencyScope::Product,
            selected: &[],
            bindings: &[],
            supplies: &[],
        },
        terminal_codec::TerminalPublication::Portable,
    )
    .expect_err("unauthorized zero-initialized local with IssuedBy fields must be rejected");
    let text = diagnostics::join_messages(&error);
    assert!(
        text.contains("not one of the domain's establishment routes"),
        "{text}"
    );
}

#[test]
fn whole_subject_reader_and_writer_rules_enforce_records_sums_and_scalars() {
    let judge = |source: &str| {
        let typed = evaluate_domain_plans(source, "main");
        let entries = [typed.realized_machine_named("main").unwrap().symbol];
        let prepared = preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
        judge_lowered_source::judge_terminal_source(
            prepared,
            lowered_source_publication::Compilation {
                calling: None,
                providers: None,
                declaration_metadata: &[],
                entries: &entries,
                subjects: &[],
                purpose: source_provenance::DependencyScope::Product,
                selected: &[],
                bindings: &[],
                supplies: &[],
            },
            terminal_codec::TerminalPublication::Portable,
        )
    };

    // 1. Whole-subject reader & writer rules on a sum (discriminant match + whole replacement)
    //    and on a record (field read/write + whole replacement + delegated helper).
    let sum_and_record = r#"
use {omega}/language/core/memory/access.omg as access;
use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/types/reflect.omg as reflect;

public data Choice {
    case First(value: u32);
    case Second;
}
public domain Choice::WholeChoice access ChoicePolicy;
ChoicePolicy satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan {
        mutable plan: |layout|::AccessPlan =
            |access|::new_plan(@schema, |layout|::Issuance::Unrestricted);
        |access|::allow_readers(@mutable plan, schema, [|reflect|::callable(inspect_choice)]);
        |access|::allow_writers(@mutable plan, schema, [|reflect|::callable(replace_choice)]);
        plan
    }
}

public machine inspect_choice(c: @Choice in WholeChoice) -> u32 {
    match c {
        Choice::First { value } -> value,
        Choice::Second -> 0u32,
    }
}

public machine replace_choice(c: @mutable Choice in WholeChoice, next: Choice in WholeChoice) {
    $c = next;
}

public machine main() -> u32 {
    mutable c: Choice in WholeChoice = Choice::Second as +WholeChoice;
    replace_choice(@mutable c, Choice::First { value: 19u32 } as +WholeChoice);
    inspect_choice(@c)
}
"#;
    let accepted = judge(sum_and_record)
        .expect("whole-subject sum reader and writer rules must accept authorized operations");
    let received =
        terminal_codec::decode_module(&terminal_codec::encode_module(accepted.module()).unwrap())
            .unwrap();
    terminal_codec::sealing::prepare_received_execution(&received)
        .expect("wire round-trip must preserve whole-subject sum access enforcement");

    // Negative twin 1a: unauthorized discriminant match on sum rejects.
    let denied_sum_read = sum_and_record.replace(
        "inspect_choice(@c)",
        "match c { Choice::First { value } -> 1u32, Choice::Second -> 0u32 }",
    );
    let err =
        judge(&denied_sum_read).expect_err("unauthorized sum discriminant match must be rejected");
    let text = diagnostics::join_messages(&err);
    assert!(
        text.contains("this function is not allowed to read this value"),
        "{text}"
    );

    // Negative twin 1b: unauthorized whole replacement of sum rejects.
    let denied_sum_write = sum_and_record.replace(
        "replace_choice(@mutable c, Choice::First { value: 19u32 } as +WholeChoice);",
        "c = Choice::First { value: 19u32 } as +WholeChoice;",
    );
    let err = judge(&denied_sum_write)
        .expect_err("unauthorized whole replacement of governed sum must be rejected");
    let text = diagnostics::join_messages(&err);
    assert!(
        text.contains("this function is not allowed to write this value"),
        "{text}"
    );

    // 2. Whole-subject reader & writer rules on a scalar (`u32 in Protected`):
    //    record field reads/writes, delegated helper, whole-record overwrite,
    //    mutable scalar local overwrite, wire round-trip, and tampering refusal.
    let scalar_whole = r#"
use {omega}/language/core/memory/access.omg as access;
use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/types/reflect.omg as reflect;

public domain u32::Protected access ProtectedPolicy;
ProtectedPolicy satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan {
        mutable plan: |layout|::AccessPlan =
            |access|::new_plan(@schema, |layout|::Issuance::Unrestricted);
        |access|::allow_readers(@mutable plan, schema, [|reflect|::callable(read_vault)]);
        |access|::allow_writers(
            @mutable plan,
            schema,
            [|reflect|::callable(write_vault), |reflect|::callable(replace_local)],
        );
        plan
    }
}

public data Vault { secret: u32 in Protected; }

machine read_helper(v: @Vault) -> u32 in Protected { v.secret }
public machine read_vault(v: @Vault) -> u32 in Protected { read_helper(v) }
machine write_helper(v: @mutable Vault, next: u32 in Protected) { v.secret = next; }
public machine write_vault(v: @mutable Vault, next: u32 in Protected) {
    write_helper(v, next);
}
public machine replace_local(a: u32 in Protected, b: u32 in Protected) {
    mutable x: u32 in Protected = a;
    x = b;
}

public machine main() -> u32 in Protected {
    let first: u32 in Protected = 7u32 as +Protected;
    let second: u32 in Protected = 42u32 as +Protected;
    mutable vault: Vault = Vault { secret: first };
    replace_local(first, second);
    write_vault(@mutable vault, second);
    read_vault(@vault)
}
"#;
    let accepted = judge(scalar_whole).expect(
        "whole-subject scalar access policy must accept authorized reads, writes, and delegation",
    );
    let bytes = terminal_codec::encode_module(accepted.module()).unwrap();
    let decoded = terminal_codec::decode_module(&bytes).unwrap();
    terminal_codec::sealing::prepare_received_execution(&decoded)
        .expect("wire round-trip must preserve scalar access policy rules");

    // Tampering with saved scalar reader or writer lists must be refused on
    // both direct validation and received-execution admission.
    for axis in ["read", "write"] {
        let mut tampered = accepted.module().clone();
        let (semantic_domain, plan) = tampered
            .types
            .scalar_qualifications
            .domains
            .iter_mut()
            .filter_map(|domain| {
                domain
                    .access_policy
                    .as_mut()
                    .map(|plan| (domain.semantic_domain, plan))
            })
            .find(|(_, plan)| !plan.readers.is_empty() && !plan.writers.is_empty())
            .expect("scalar domain retains both whole-subject rule lists");
        let rules = if axis == "read" {
            &mut plan.readers
        } else {
            &mut plan.writers
        };
        for (_, callers) in rules {
            callers.clear();
        }
        // Keep any PrimitiveScalar structural mirror in sync with the tampered
        // scalar policy so the wire correspondence stays intact and the access
        // check itself refuses the unauthorized read/write.
        for mirror in tampered
            .types
            .structural_domains
            .iter_mut()
            .filter(|domain| domain.semantic_domain == semantic_domain)
        {
            if let Some(plan) = mirror.access_policy.as_mut() {
                let rules = if axis == "read" {
                    &mut plan.readers
                } else {
                    &mut plan.writers
                };
                for (_, callers) in rules {
                    callers.clear();
                }
            }
        }
        let expected = format!("this function is not allowed to {axis} this value");
        let err = terminal_semantics::structural_qualifications::validate_shape(&tampered)
            .expect_err("clearing saved scalar callers must reject");
        assert!(err.detail.contains(&expected), "{err:?}");
        let received =
            terminal_codec::decode_module(&terminal_codec::encode_module(&tampered).unwrap())
                .unwrap();
        let err = terminal_codec::sealing::prepare_received_execution(&received)
            .expect_err("received execution must enforce saved scalar access rules");
        assert!(format!("{err:?}").contains(&expected), "{err:?}");
    }

    // Negative twin 2a: unauthorized read of scalar field rejects.
    let denied_scalar_read = scalar_whole.replace("read_vault(@vault)", "vault.secret");
    let err = judge(&denied_scalar_read)
        .expect_err("unauthorized read of governed scalar field must reject");
    let text = diagnostics::join_messages(&err);
    assert!(
        text.contains("this function is not allowed to read this value"),
        "{text}"
    );

    // Negative twin 2b: unauthorized write of scalar field rejects.
    let denied_scalar_write = scalar_whole.replace(
        "write_vault(@mutable vault, second);",
        "vault.secret = second;",
    );
    let err = judge(&denied_scalar_write)
        .expect_err("unauthorized write to governed scalar field must reject");
    let text = diagnostics::join_messages(&err);
    assert!(
        text.contains("this function is not allowed to write this value"),
        "{text}"
    );

    // Negative twin 2c: unauthorized whole-record replacement containing governed scalar rejects.
    let denied_whole_replace = scalar_whole.replace(
        "write_vault(@mutable vault, second);",
        "vault = Vault { secret: second };",
    );
    let err = judge(&denied_whole_replace)
        .expect_err("unauthorized whole-record overwrite of governed scalar field must reject");
    let text = diagnostics::join_messages(&err);
    assert!(
        text.contains("this function is not allowed to write this value"),
        "{text}"
    );

    // Negative twin 2d: unauthorized overwrite of mutable scalar local rejects.
    let denied_local_write = scalar_whole.replace(
        "let second: u32 in Protected = 42u32 as +Protected;",
        "mutable second: u32 in Protected = 42u32 as +Protected;\n    second = first;",
    );
    let err = judge(&denied_local_write)
        .expect_err("unauthorized overwrite of governed scalar local must reject");
    let text = diagnostics::join_messages(&err);
    assert!(
        text.contains("this function is not allowed to write this value"),
        "{text}"
    );
}

fn judge_activation_with_layouts(
    source: &str,
    roots: &[&str],
) -> Result<production::AcceptedTerminalSource, Vec<diagnostics::Diagnostic>> {
    let package = semantic_vocabulary::PackageKeyIdentity::from_digest([0xA1; 32]).unwrap();
    let mut typed = schema_customer_source::source_with_core(
        &fixture_repository::root().join("source/library"),
        source,
        package,
        &[],
    )
    .map_err(|detail| vec![diagnostics::Diagnostic::error(detail)])?;
    let entries = roots
        .iter()
        .map(|name| fixture_entry(&typed, package, name))
        .collect::<Vec<_>>();
    let request = lowered_source_publication::Compilation {
        calling: None,
        providers: None,
        declaration_metadata: &[],
        entries: &entries,
        subjects: &[],
        purpose: source_provenance::DependencyScope::Product,
        selected: &[],
        bindings: &[],
        supplies: &[],
    };
    let scopes = [
        crate::driver::compile_time_invocations::FixedLayoutTargetScope {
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
            entry_declarations: entries.clone(),
            provider_declarations: Vec::new(),
        },
    ];
    let mut accounting = SourceCompletionAccounting::default();
    crate::driver::compile_time_invocations::evaluate_demanded_values(
        &mut typed,
        &crate::driver::compile_time_invocations::ValueDemand {
            deferred_subject_machines: None,
            compilation: request,
            constant_providers: Default::default(),
            layout_scopes: &scopes,
            authority: None,
            source_consent: None,
        },
        &mut accounting,
    )?;
    let prepared = preparation::prepare_typed_trees(typed, &[], &[])?;
    judge_lowered_source::judge_terminal_source(
        prepared,
        request,
        terminal_codec::TerminalPublication::Portable,
    )
}

#[test]
fn fxstate_layout_storage_alignment_and_field_canonical_round_trip() {
    const FX_STORAGE_PRELUDE: &str = r#"use {omega}/language/core/memory/layout.omg;

data FxSaveArea {
    bytes: [u8; 512];
}
data FxSaveStorage = |layout|::LayoutStorage<FxSaveArea, FxSaveAreaLayout>;
FxSaveAreaLayout satisfies |layout|::FixedLayout<FxSaveArea> {
    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan reaches none {
        mutable entries: [|layout|::FieldEntry; 64];
        entries[0] = |layout|::FieldEntry {
            key: schema.fields[0].key,
            representation: |layout|::FieldPlan::At { offset: 0 },
        };
        |layout|::LayoutPlan {
            entries: entries,
            entry_count: 1,
            size_fixed: 512,
            size_is_dynamic: false,
            align: 16,
        }
    }
}
"#;

    // Positive 1: local 16-byte-aligned LayoutStorage round-trip without uncallable requires.
    let local_roundtrip = format!(
        "{FX_STORAGE_PRELUDE}\n\
         machine main() reaches none {{\n\
             mutable saved: FxSaveStorage;\n\
             roundtrip(@mutable saved);\n\
             asm machine roundtrip(saved: @mutable FxSaveStorage) reaches none {{\n\
                 fxsave64 @mutable saved.bytes;\n\
                 fxrstor64 @saved.bytes;\n\
                 ret;\n\
             }}\n\
         }}\n"
    );
    judge_activation_with_layouts(&local_roundtrip, &["main"])
        .expect("local 16-byte-aligned LayoutStorage fxsave64/fxrstor64 round-trip must pass");

    // Positive 2: borrowed LayoutStorage parameter round-trip called from main.
    let borrowed_roundtrip = format!(
        "{FX_STORAGE_PRELUDE}\n\
         asm machine roundtrip(saved: @mutable FxSaveStorage, user: @FxSaveStorage) reaches none {{\n\
             fxsave64 @mutable saved.bytes;\n\
             fxrstor64 @user.bytes;\n\
             fxrstor64 @saved.bytes;\n\
             ret;\n\
         }}\n\
         machine main() reaches none {{\n\
             mutable saved: FxSaveStorage;\n\
             let user: FxSaveStorage;\n\
             roundtrip(@mutable saved, @user);\n\
         }}\n"
    );
    judge_activation_with_layouts(&borrowed_roundtrip, &["main"])
        .expect("borrowed 16-byte-aligned LayoutStorage parameter round-trip must pass");

    // Negative 1: LayoutStorage with align 8 fails 16-byte alignment check.
    let under_aligned = format!(
        "{}\n\
         machine main() reaches none {{\n\
             mutable saved: FxSaveStorage;\n\
             save(@mutable saved);\n\
             asm machine save(saved: @mutable FxSaveStorage) reaches none {{ fxsave64 @mutable saved.bytes; ret; }}\n\
         }}\n",
        FX_STORAGE_PRELUDE.replace("align: 16,", "align: 8,")
    );
    let err = judge_activation_with_layouts(&under_aligned, &["main"])
        .expect_err("LayoutStorage align 8 must be rejected for fxsave64");
    let text = diagnostics::join_messages(&err);
    assert!(
        text.contains("16-byte aligned"),
        "expected FxStateBufferAlignment diagnostic, got: {text}"
    );

    // Negative 2: LayoutStorage align 16 with bytes at offset 8 fails 16-byte alignment check.
    let misaligned_field = r#"use {omega}/language/core/memory/layout.omg;

data MisalignedFxArea {
    pad: u64;
    bytes: [u8; 512];
}
data MisalignedFxStorage = |layout|::LayoutStorage<MisalignedFxArea, MisalignedFxLayout>;
MisalignedFxLayout satisfies |layout|::FixedLayout<MisalignedFxArea> {
    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan reaches none {
        mutable entries: [|layout|::FieldEntry; 64];
        entries[0] = |layout|::FieldEntry {
            key: schema.fields[0].key,
            representation: |layout|::FieldPlan::At { offset: 0 },
        };
        entries[1] = |layout|::FieldEntry {
            key: schema.fields[1].key,
            representation: |layout|::FieldPlan::At { offset: 8 },
        };
        |layout|::LayoutPlan {
            entries: entries,
            entry_count: 2,
            size_fixed: 528,
            size_is_dynamic: false,
            align: 16,
        }
    }
}

machine main() reaches none {
    mutable saved: MisalignedFxStorage;
    save(@mutable saved);
    asm machine save(saved: @mutable MisalignedFxStorage) reaches none { fxsave64 @mutable saved.bytes; ret; }
}
"#;
    let err = judge_activation_with_layouts(misaligned_field, &["main"])
        .expect_err("LayoutStorage field at offset 8 must be rejected for fxsave64");
    let text = diagnostics::join_messages(&err);
    assert!(
        text.contains("16-byte aligned"),
        "expected FxStateBufferAlignment diagnostic, got: {text}"
    );

    // Negative 3: mutating saved.bytes after fxsave64 invalidates its canonical status.
    let mutated_field = format!(
        "{FX_STORAGE_PRELUDE}\n\
         machine main() reaches none {{\n\
             mutable saved: FxSaveStorage;\n\
             let user: FxSaveStorage;\n\
             tamper(@mutable saved, @user);\n\
             asm machine tamper(saved: @mutable FxSaveStorage, user: @FxSaveStorage) reaches none {{\n\
                 fxsave64 @mutable saved.bytes;\n\
                 fxrstor64 @user.bytes;\n\
                 mov saved.bytes[0u64], 0u8;\n\
                 fxrstor64 @saved.bytes;\n\
                 ret;\n\
             }}\n\
         }}\n"
    );
    let err = judge_activation_with_layouts(&mutated_field, &["main"])
        .expect_err("mutating saved.bytes must invalidate canonical FX control status");
    let text = diagnostics::join_messages(&err);
    assert!(
        text.contains("fxrstor64 restored arbitrary FPU/SSE control state"),
        "expected fx_control violation, got: {text}"
    );

    // Negative 4: mutating through a reference alias invalidates canonical status.
    let mutated_alias = format!(
        "{FX_STORAGE_PRELUDE}\n\
         machine main() reaches none {{\n\
             mutable saved: FxSaveStorage;\n\
             let user: FxSaveStorage;\n\
             let alias: @mutable [u8; 512] = @mutable saved.bytes;\n\
             tamper(alias, @user);\n\
             asm machine tamper(alias: @mutable [u8; 512], user: @FxSaveStorage) requires align_of(alias) >= 16u64 reaches none {{\n\
                 fxsave64 @mutable alias;\n\
                 fxrstor64 @user.bytes;\n\
                 mov alias[0u64], 0u8;\n\
                 fxrstor64 @alias;\n\
                 ret;\n\
             }}\n\
         }}\n"
    );
    let err = judge_activation_with_layouts(&mutated_alias, &["main"])
        .expect_err("mutating saved.bytes through a reference alias must invalidate canonical FX control status");
    let text = diagnostics::join_messages(&err);
    assert!(
        text.contains("fxrstor64 restored arbitrary FPU/SSE control state"),
        "expected fx_control violation, got: {text}"
    );
}

#[test]
fn view_extent_mut_preserves_extent_descriptor_facts_on_ready_and_rejected() {
    // Positive: `view_extent_mut` preserves `Extent::Granted` (`no_wrap`) and
    // caller facts on `base`/`length` across both `Ready` and `Rejected`.
    let positive = r#"use {omega}/language/core/memory/extent.omg;
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/memory/access.omg;
use {omega}/language/core/types/reflect.omg as reflect;

public data Region { words: [u64; 8]; }
public data RegionStorage = |layout|::LayoutStorage<Region, RegionLayout>;
public RegionLayout satisfies |layout|::FixedLayout<Region> {
    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan reaches none {
        mutable entries: [|layout|::FieldEntry; 64];
        entries[0] = |layout|::FieldEntry { key: schema.fields[0].key, representation: |layout|::FieldPlan::At { offset: 0 } };
        |layout|::LayoutPlan { entries: entries, entry_count: 1, size_fixed: 64, size_is_dynamic: false, align: 8 }
    }
}

domain Region::Mapped access MappedAccess;
data MappedView = RegionStorage in Mapped;
MappedAccess satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan reaches none {
        mutable plan: |layout|::AccessPlan = |access|::new_plan(@schema, |layout|::Issuance::Unrestricted);
        |access|::observe(@mutable plan, |reflect|::field(Region::words),
            |layout|::FieldAccess::External { read: |layout|::ExternalRead::Read, write: true, exposure: |layout|::Exposure::Exported });
        plan
    }
}

public data MappedMem {}
public boundary trait MappedSupply: |layout|::ResourceProfileSupply<MappedMem> {}
public MappedProfileProvider satisfies MappedSupply {
    machine profile(storage: @|extent|::Extent in |extent|::Extent::Granted) -> |layout|::ResourceProfile {
        let services: [u64; 32];
        mutable transfers: [|layout|::TransferRule; 16];
        transfers[0] = |layout|::TransferRule { width_bits: 64, alignment_bytes: 8 };
        mutable regions: [|layout|::ResourceRegion; 32];
        regions[0] = |layout|::ResourceRegion {
            range: |layout|::RelativeRange { offset: 0, length: storage.length },
            peer: |layout|::PeerWritability::HostileShared,
            stable: |layout|::StableCapability::None,
            external: |layout|::ExternalCapability::Access {
                read: |layout|::ExternalReadBehavior::Repeatable, write: true,
                transfers: |layout|::TransferRules { entries: transfers, rule_count: 1 },
            },
            atomic: |layout|::AtomicCapability::None,
            reach: |layout|::BoundaryReach { services: services, service_count: 0 },
        };
        |layout|::ResourceProfile { regions: regions, region_count: 1 }
    }
}

public machine probe(destination: @mutable |extent|::Extent in |extent|::Extent::Granted) -> bool
requires embed(destination.base) == 4096 && destination.length == 64
ensures embed(destination.base) == 4096 && destination.length == 64
reaches |layout|::ResourceProfileSupply<MappedMem>
{
    transition |access|::view_extent_mut::<MappedView, MappedMem>(destination) {
        |layout|::AccessOutcome::Ready { view } -> touch(view),
        |layout|::AccessOutcome::Rejected { returned, reason } -> false,
    }
    machine touch(view: @mutable MappedView) -> bool {
        view.words[0] = 73;
        view.words[0] == 73
    }
}
"#;
    judge_activation_with_layouts(positive, &["probe"]).expect(
        "view_extent_mut must preserve Extent::Granted and descriptor base/length across Ready and Rejected",
    );

    // Negative twin: returning a mutable reference to `Extent.length` wrapped
    // in a struct can mutate the descriptor and must not preserve stale
    // `destination.length` facts when that loan ends.
    let negative = r#"use {omega}/language/core/memory/extent.omg;

data LengthBorrow<'a> {
    len: @'a mutable u64;
}

machine borrow_length<'a>(destination: @'a mutable |extent|::Extent in |extent|::Extent::Granted) -> LengthBorrow<'a> {
    LengthBorrow { len: @mutable destination.length }
}

public machine probe_mutated(destination: @mutable |extent|::Extent in |extent|::Extent::Granted) -> bool
requires embed(destination.base) == 4096 && destination.length == 64
ensures embed(destination.base) == 4096 && destination.length == 64
{
    let b: LengthBorrow = borrow_length(destination);
    $b.len = 0;
    true
}
"#;
    judge_activation(negative, &["probe_mutated"])
        .expect_err("mutable borrow of Extent.length must invalidate destination.length");
}

#[test]
fn shared_byte_view_elements_cross_a_boundary_under_a_live_run() {
    let source = r#"use {omega}/language/core/memory/run.omg;

public domain<T> T::WorkPlacement;

public data WorkState {
    name: [u8; 4];
}

public boundary trait WorkSink {
    machine run(first: @u8) -> bool reaches none;
}

machine relay(work: @mutable WorkState) -> bool
reaches WorkSink {
    send(@work.name[..])
}

machine send(bytes: @[u8]) -> bool
reaches WorkSink {
    transition bytes.length > 0 {
        true -> WorkSink::run(@bytes[0]),
        false -> false
    }
}

public machine launch(work: @mutable |run|::Run<WorkState in WorkPlacement, WorkState> in |run|::Run::Live<WorkState in WorkPlacement, WorkState>) -> bool
reaches WorkSink {
    let slice: @mutable [WorkState] = |run|::Run::as_mut_slice(work);
    step(slice)
}

machine step(slice: @mutable [WorkState]) -> bool
reaches WorkSink {
    transition slice.length >= 1u64 {
        true -> relay(@mutable slice[0]),
        _ -> false
    }
}
"#;
    judge_activation_with_layouts(source, &["launch"])
        .expect("a read-only call can receive a byte of the run element's inline array");
    let indexed = source
        .replace("send(@work.name[..])", "send(@work.name[..], 2u64)")
        .replace("send(bytes: @[u8])", "send(bytes: @[u8], index: u64)")
        .replace("bytes.length > 0", "index < bytes.length")
        .replace("run(@bytes[0])", "run(@bytes[index])");
    judge_activation_with_layouts(&indexed, &["launch"])
        .expect("a checked runtime index has the same read policy");
    let literal = source.replace("send(@work.name[..])", "send(\"data\")");
    judge_activation_with_layouts(&literal, &["launch"])
        .expect("a read-only call can receive a literal element");

    // The checked cast in the second argument creates a block edge after
    // the first argument is borrowed. The boundary sees the arriving place.
    let capture = |source: &str| {
        format!("use {{omega}}/language/core/memory/unsafe.omg;\n{source}")
            .replace(
                "run(first: @u8) -> bool reaches none;",
                "run(first: @u8, count: i32) -> bool reaches |unsafe|::ForeignCodeExecution;",
            )
            .replace(
                "reaches WorkSink {",
                "reaches WorkSink + |unsafe|::ForeignCodeExecution {",
            )
            .replace(
                "bytes.length > 0",
                "bytes.length > 0 && bytes.length <= 2147483647",
            )
            .replace(
                "WorkSink::run(@bytes[0])",
                "{ let ok: bool = WorkSink::run(@bytes[0], bytes.length as i32); (ok) }",
            )
    };
    let captured = capture(source);
    judge_activation_with_layouts(&captured, &["launch"])
        .expect("a checked cast must preserve the preceding byte borrow");

    let restricted = r#"use {omega}/language/core/memory/access.omg;
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg;

public data WorkState { name: [u8; 4]; }
public domain WorkState::Guarded access ReadPolicy;
public ReadPolicy satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan
    reaches none {
        mutable plan: |layout|::AccessPlan = |access|::new_plan(@schema, |layout|::Issuance::Unrestricted);
        |access|::allow_readers(@mutable plan, schema, [|reflect|::callable(launch)]);
        plan
    }
}
public boundary trait WorkSink {
    machine run(first: @u8) -> bool reaches none;
}

machine send(bytes: @[u8]) -> bool
reaches WorkSink {
    transition bytes.length > 0 {
        true -> WorkSink::run(@bytes[0]),
        false -> false
    }
}

public machine launch() -> bool
reaches WorkSink {
    let work: WorkState in WorkState::Guarded = WorkState { name: [1, 2, 3, 4] } as +WorkState::Guarded;
    send(@work.name[..])
}
"#;
    let unrestricted = restricted.replace("send(@work.name[..])", "send(\"ok\")");
    judge_activation_with_layouts(&unrestricted, &["launch"])
        .expect("the owner restriction does not apply to a literal");
    judge_activation_with_layouts(restricted, &["launch"])
        .expect_err("a shared view must not erase the array owner's read policy");
    judge_activation_with_layouts(&capture(&unrestricted), &["launch"])
        .expect("a literal element can be captured across the checked cast");
    judge_activation_with_layouts(&capture(restricted), &["launch"])
        .expect_err("a captured byte must preserve its array owner's read policy");

    // An effectful provider can receive the whole view without acquiring
    // access to its owner's other fields. Account for the actual bytes.
    let whole_view = |source: &str| {
        source
            .replace(
                "public boundary trait WorkSink",
                "public boundary trait Storage {}\npublic boundary trait WorkSink",
            )
            .replace(
                "run(first: @u8) -> bool reaches none;",
                "run(state: @mutable WorkState, data: @[u8]) -> bool reaches Storage;",
            )
            .replace("reaches WorkSink {", "reaches WorkSink + Storage {")
            .replace(
                "WorkSink::run(@bytes[0])",
                "{ mutable state: WorkState = WorkState { name: [0, 0, 0, 0] }; WorkSink::run(@mutable state, bytes) }",
            )
    };
    judge_activation_with_layouts(&whole_view(source), &["launch"])
        .expect("a provider can read an ungoverned byte slice from a run");
    judge_activation_with_layouts(&whole_view(&unrestricted), &["launch"])
        .expect("a provider can read a literal slice");
    judge_activation_with_layouts(&whole_view(restricted), &["launch"])
        .expect_err("a byte slice must preserve the owner's reader restriction");
}

#[test]
fn ungoverned_run_slice_element_can_cross_boundary_call_but_governed_storage_cannot() {
    // Positive: a caller owns a `Run::Live` (which has `RunLiveAccess`
    // `allow_writers([])`), borrows an element from `Run::as_mut_slice`, and
    // hands that ungoverned `@mutable WorkState` through a helper to a boundary
    // trait while an observation-governed domain also exists in the module.
    let positive = r#"use {omega}/language/core/memory/access.omg;
use {omega}/language/core/memory/extent.omg;
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/memory/run.omg;
use {omega}/language/core/types/reflect.omg;

public domain<T> T::WorkPlacement;

public data WorkState {
    count: u64;
}

public data ObservedCell {
    word: u64;
}
public domain ObservedCell::Observed access ObservedAccess;
public ObservedAccess satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan
    reaches none {
        mutable plan: |layout|::AccessPlan = |access|::new_plan(@schema, |layout|::Issuance::Unrestricted);
        |access|::observe(@mutable plan, |reflect|::field(ObservedCell::word),
            |layout|::FieldAccess::External { read: |layout|::ExternalRead::Read, write: true, exposure: |layout|::Exposure::Exported });
        plan
    }
}

public boundary trait WorkSink {
    machine run(work: @mutable WorkState) -> bool reaches none;
}

machine relay(work: @mutable WorkState) -> bool
reaches WorkSink {
    WorkSink::run(work)
}

public machine launch(storage: |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Vacant) -> bool
reaches WorkSink {
    mutable work_run: |run|::Run<WorkState in WorkPlacement, WorkState> in |run|::Run::Live<WorkState in WorkPlacement, WorkState> =
        |run|::Run::initialize_zeroed::<WorkState in WorkPlacement, WorkState>(move storage);
    let slice: @mutable [WorkState] = |run|::Run::as_mut_slice(@mutable work_run);
    let ok: bool = step(slice);
    let retired: |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Vacant =
        |run|::Run::retire_plain(move work_run);
    let raw: |extent|::Extent = retired as - |extent|::Extent::Granted - |extent|::Extent::Vacant;
    let { base, length } = raw;
    let _b: address = base;
    let _l: u64 = length;
    ok
}

machine step(slice: @mutable [WorkState]) -> bool
reaches WorkSink {
    transition slice.length >= 1u64 {
        true -> relay(@mutable slice[0]),
        _ -> false
    }
}
"#;
    judge_activation_with_layouts(positive, &["launch"])
        .expect("ungoverned Run::as_mut_slice element must be allowed to cross a boundary call");
    let view = positive.replace("work: @mutable WorkState", "work: @mutable [WorkState]");
    for argument in ["slice", "@mutable slice[0..1]"] {
        let forwarded = view.replace("@mutable slice[0]", argument);
        judge_activation_with_layouts(&forwarded, &["launch"])
            .expect("a boundary may write an ungoverned slice of inline elements");
    }

    // Negative twin 1: passing the governed `Run::Live` itself across a
    // boundary call must still be refused because `RunLiveAccess` denies writes.
    let negative_run_live = r#"use {omega}/language/core/memory/extent.omg;
use {omega}/language/core/memory/run.omg;

public domain<T> T::WorkPlacement;
public data WorkState { count: u64; }

public boundary trait RunSink {
    machine take(r: @mutable |run|::Run<WorkState in WorkPlacement, WorkState> in |run|::Run::Live<WorkState in WorkPlacement, WorkState>) -> bool reaches none;
}

machine relay_run(r: @mutable |run|::Run<WorkState in WorkPlacement, WorkState> in |run|::Run::Live<WorkState in WorkPlacement, WorkState>) -> bool
reaches RunSink {
    RunSink::take(r)
}

public machine launch_bad_run(storage: |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Vacant) -> bool
reaches RunSink {
    mutable work_run: |run|::Run<WorkState in WorkPlacement, WorkState> in |run|::Run::Live<WorkState in WorkPlacement, WorkState> =
        |run|::Run::initialize_zeroed::<WorkState in WorkPlacement, WorkState>(move storage);
    let ok: bool = relay_run(@mutable work_run);
    let retired: |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Vacant =
        |run|::Run::retire_plain(move work_run);
    let raw: |extent|::Extent = retired as - |extent|::Extent::Granted - |extent|::Extent::Vacant;
    let { base, length } = raw;
    let _b: address = base;
    let _l: u64 = length;
    ok
}
"#;
    judge_activation_with_layouts(negative_run_live, &["launch_bad_run"])
        .expect_err("passing governed Run::Live across an opaque boundary call must be refused");

    // Negative twin 2: passing a governed struct (whose writer policy only
    // permits `launch_bad_secret`) across an opaque boundary call must be
    // refused even when the caller itself is authorized.
    let negative_secret = r#"use {omega}/language/core/memory/access.omg;
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg;

public data Secret { value: u64; }
public domain Secret::Guarded access SecretAccess;
public SecretAccess satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan
    reaches none {
        mutable plan: |layout|::AccessPlan = |access|::new_plan(@schema, |layout|::Issuance::Unrestricted);
        |access|::allow_writers(@mutable plan, schema, [|reflect|::callable(launch_bad_secret)]);
        plan
    }
}

public boundary trait SecretSink {
    machine take(s: @mutable Secret) -> bool reaches none;
}

machine relay_secret(s: @mutable Secret) -> bool
reaches SecretSink {
    SecretSink::take(s)
}

public machine launch_bad_secret() -> bool
reaches SecretSink {
    mutable s: Secret in Secret::Guarded = Secret { value: 1u64 } as +Secret::Guarded;
    relay_secret(@mutable s)
}
"#;
    judge_activation_with_layouts(negative_secret, &["launch_bad_secret"]).expect_err(
        "passing a write-restricted Secret across an opaque boundary call must be refused",
    );
    let guarded_view = negative_secret
        .replace("value: u64", "value: [u64; 1]")
        .replace("value: 1u64", "value: [1u64]")
        .replace("s: @mutable Secret", "s: @mutable [u64]")
        .replace(
            "relay_secret(@mutable s)",
            "relay_secret(@mutable s.value[..])",
        );
    let unrestricted_view = guarded_view
        .replace("Secret in Secret::Guarded", "Secret")
        .replace(" as +Secret::Guarded", "");
    judge_activation_with_layouts(&unrestricted_view, &["launch_bad_secret"])
        .expect("the mutable field view is legal without a writer restriction");
    judge_activation_with_layouts(&guarded_view, &["launch_bad_secret"])
        .expect_err("a mutable view must preserve its array owner's writer policy");
}

#[test]
fn access_view_field_accessors_work_under_run_live_but_respect_policy() {
    // Positive: a caller holding a `Run::Live` alongside a separate `Extent in
    // Granted` can open an `External` `AccessView` via `view_extent_mut` and
    // invoke a helper that reads a read-only register and writes read-write and
    // write-only (`ExternalRead::None`) registers.
    let positive = r#"use {omega}/language/core/memory/access.omg;
use {omega}/language/core/memory/extent.omg;
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/memory/run.omg;
use {omega}/language/core/types/reflect.omg;

public domain<T> T::WorkPlacement;
public data WorkState { count: u64; }

public data DeviceRegs {
    ident: u32;
    liveness: u32;
    irq_ack: u32;
}
public data DeviceRegsStorage = |layout|::LayoutStorage<DeviceRegs, DeviceRegsLayout>;
public DeviceRegsLayout satisfies |layout|::FixedLayout<DeviceRegs> {
    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan
    reaches none {
        mutable entries: [|layout|::FieldEntry; 64];
        entries[0] = |layout|::FieldEntry { key: schema.fields[0].key, representation: |layout|::FieldPlan::At { offset: 0 } };
        entries[1] = |layout|::FieldEntry { key: schema.fields[1].key, representation: |layout|::FieldPlan::At { offset: 4 } };
        entries[2] = |layout|::FieldEntry { key: schema.fields[2].key, representation: |layout|::FieldPlan::At { offset: 8 } };
        |layout|::LayoutPlan { entries: entries, entry_count: 3, size_fixed: 12, size_is_dynamic: false, align: 4 }
    }
}
public domain DeviceRegs::Mmio access DeviceRegsAccess;
public data DeviceRegsView = DeviceRegsStorage in Mmio;
public DeviceRegsAccess satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan
    reaches none {
        mutable plan: |layout|::AccessPlan = |access|::new_plan(@schema, |layout|::Issuance::Unrestricted);
        |access|::observe(@mutable plan, |reflect|::field(DeviceRegs::ident),
            |layout|::FieldAccess::External { read: |layout|::ExternalRead::Read, write: false, exposure: |layout|::Exposure::Exported });
        |access|::observe(@mutable plan, |reflect|::field(DeviceRegs::liveness),
            |layout|::FieldAccess::External { read: |layout|::ExternalRead::Read, write: true, exposure: |layout|::Exposure::Exported });
        |access|::observe(@mutable plan, |reflect|::field(DeviceRegs::irq_ack),
            |layout|::FieldAccess::External { read: |layout|::ExternalRead::None, write: true, exposure: |layout|::Exposure::Exported });
        plan
    }
}
public data DeviceMmioMemory {}
public DeviceMmioProfile satisfies |layout|::ResourceProfileSupply<DeviceMmioMemory> {
    machine profile(storage: @|extent|::Extent in |extent|::Extent::Granted) -> |layout|::ResourceProfile
    reaches none {
        let services: [u64; 32];
        mutable transfers: [|layout|::TransferRule; 16];
        transfers[0] = |layout|::TransferRule { width_bits: 32, alignment_bytes: 4 };
        mutable regions: [|layout|::ResourceRegion; 32];
        regions[0] = |layout|::ResourceRegion {
            range: |layout|::RelativeRange { offset: 0, length: storage.length },
            peer: |layout|::PeerWritability::HostileShared,
            stable: |layout|::StableCapability::None,
            external: |layout|::ExternalCapability::Access {
                read: |layout|::ExternalReadBehavior::Repeatable,
                write: true,
                transfers: |layout|::TransferRules { entries: transfers, rule_count: 1 }
            },
            atomic: |layout|::AtomicCapability::None,
            reach: |layout|::BoundaryReach { services: services, service_count: 0 }
        };
        |layout|::ResourceProfile { regions: regions, region_count: 1 }
    }
}

machine touch_device(ext: @mutable |extent|::Extent in |extent|::Extent::Granted) -> u32
reaches |layout|::ResourceProfileSupply<DeviceMmioMemory> {
    transition |access|::view_extent_mut::<DeviceRegsView, DeviceMmioMemory>(ext) {
        |layout|::AccessOutcome::Ready { view } -> clear_and_read(view),
        |layout|::AccessOutcome::Rejected { returned, reason } -> 0u32
    }
    machine clear_and_read(regs: @mutable DeviceRegsView) -> u32
    reaches none {
        let id: u32 = regs.ident;
        regs.irq_ack = 1u32;
        regs.liveness = id;
        regs.liveness
    }
}

public machine launch(
    work_storage: |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Vacant,
    mmio_ext: @mutable |extent|::Extent in |extent|::Extent::Granted
) -> u32
reaches |layout|::ResourceProfileSupply<DeviceMmioMemory> {
    mutable work_run: |run|::Run<WorkState in WorkPlacement, WorkState> in |run|::Run::Live<WorkState in WorkPlacement, WorkState> =
        |run|::Run::initialize_zeroed::<WorkState in WorkPlacement, WorkState>(move work_storage);
    let _slice: @mutable [WorkState] = |run|::Run::as_mut_slice(@mutable work_run);
    let v: u32 = touch_device(mmio_ext);
    let retired: |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Vacant =
        |run|::Run::retire_plain(move work_run);
    let raw: |extent|::Extent = retired as - |extent|::Extent::Granted - |extent|::Extent::Vacant;
    let { base, length } = raw;
    let _b: address = base;
    let _l: u64 = length;
    v
}
"#;
    judge_activation_with_layouts(positive, &["launch"])
        .expect("External AccessView read/write accessors must work when reachable from Run::Live");

    // Negative twin 1: writing a read-only External register in the same helper
    // must still be refused.
    let negative_readonly = positive.replace("regs.irq_ack = 1u32;", "regs.ident = 1u32;");
    let refused_ro = judge_activation_with_layouts(&negative_readonly, &["launch"])
        .expect_err("writing a read-only External register must be refused");
    assert!(
        refused_ro.iter().any(|error| error
            .message
            .contains("not writable under its access policy")),
        "{refused_ro:?}"
    );

    // Negative twin 2: writing through a generated AccessView accessor onto a
    // writer-restricted RAM struct must still be refused by operation_permissions.
    let negative_guarded = r#"use {omega}/language/core/memory/access.omg;
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg;

public data GuardedRegs { word: u32; }
public data GuardedRegsStorage = |layout|::LayoutStorage<GuardedRegs, GuardedRegsLayout>;
public GuardedRegsLayout satisfies |layout|::FixedLayout<GuardedRegs> {
    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan
    reaches none {
        mutable entries: [|layout|::FieldEntry; 64];
        entries[0] = |layout|::FieldEntry { key: schema.fields[0].key, representation: |layout|::FieldPlan::At { offset: 0 } };
        |layout|::LayoutPlan { entries: entries, entry_count: 1, size_fixed: 4, size_is_dynamic: false, align: 4 }
    }
}
public domain GuardedRegs::Locked access GuardedRegsAccess;
public data GuardedRegsView = GuardedRegsStorage in Locked;
public GuardedRegsAccess satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan
    reaches none {
        mutable plan: |layout|::AccessPlan = |access|::new_plan(@schema, |layout|::Issuance::Unrestricted);
        |access|::allow_writers(@mutable plan, schema, []);
        |access|::observe(@mutable plan, |reflect|::field(GuardedRegs::word),
            |layout|::FieldAccess::External { read: |layout|::ExternalRead::Read, write: true, exposure: |layout|::Exposure::Exported });
        plan
    }
}

machine write_locked(view: @mutable GuardedRegsView) reaches none {
    view.word = 7u32;
}

public machine main() reaches none {
    mutable r: GuardedRegs = GuardedRegs { word: 1u32 };
    let v: @mutable GuardedRegsView = |access|::view_mut::<GuardedRegs, GuardedRegsView>(@mutable r);
    write_locked(v);
}
"#;
    let refused_guarded = judge_activation_with_layouts(negative_guarded, &["main"])
        .expect_err("writing a writer-restricted AccessView must still be refused");
    assert!(
        refused_guarded.iter().any(|error| {
            error.message.contains("not allowed to write this value")
                || error
                    .message
                    .contains("access policy forbids writing of field")
        }),
        "{refused_guarded:?}"
    );
}

#[test]
fn signature_only_and_unreferenced_supply_domains_stay_unevaluated_while_uses_are_checked() {
    let source = r#"use {omega}/language/core/memory/access.omg;
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg;

public data UsedBox { value: u64; }
public domain UsedBox::Checked access UsedAccess;
public UsedAccess satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan
    reaches none {
        |access|::new_plan(@schema, |layout|::Issuance::Unrestricted)
    }
}

public data PassThroughBox { tag: u64; }
public domain PassThroughBox::SignatureOnly access SigOnlyAccess;
public SigOnlyAccess satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan
    reaches none {
        |access|::new_plan(@schema, |layout|::Issuance::Unrestricted)
    }
}

public data Wrapper { inner: PassThroughBox in PassThroughBox::SignatureOnly; }

public data UnreachedBox { flag: u64; }
public domain UnreachedBox::Unreached access UnreachedAccess;
public UnreachedAccess satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan
    reaches none {
        |access|::new_plan(@schema, |layout|::Issuance::Unrestricted)
    }
}

public boundary trait UnusedService {
    machine touch(x: UnreachedBox in UnreachedBox::Unreached) -> u64 reaches none;
}

public UnusedServiceImpl satisfies UnusedService {
    machine touch(x: UnreachedBox in UnreachedBox::Unreached) -> u64
    satisfies UnusedService::touch reaches none {
        x.flag
    }
}

public machine relay_whole(item: Wrapper) -> Wrapper
reaches none {
    move item
}

public machine main(item: Wrapper) -> Wrapper
reaches none {
    let box_val: UsedBox in UsedBox::Checked = UsedBox { value: 7u64 } as + UsedBox::Checked;
    let _v: u64 = box_val.value;
    relay_whole(move item)
}
"#;
    let mut typed = typed_source(source);
    let main_sym = typed.realized_machine_named("main").unwrap().symbol;
    let request = lowered_source_publication::Compilation {
        calling: None,
        providers: None,
        declaration_metadata: &[],
        entries: &[main_sym],
        subjects: &[],
        purpose: source_provenance::DependencyScope::Product,
        selected: &[],
        bindings: &[],
        supplies: &[],
    };
    evaluate(
        &mut typed,
        request,
        &mut SourceCompletionAccounting::default(),
    )
    .expect("demand-scoped access plan evaluation should succeed");

    let plan_of = |name: &str| {
        typed
            .domain_definitions
            .iter()
            .map(|(_, d)| d)
            .find(|d| d.name.as_str() == name)
            .and_then(|d| d.access_policy.as_ref())
            .map(|p| p.plan.clone())
            .unwrap()
    };
    assert!(
        matches!(
            plan_of("UsedBox::Checked"),
            crate::source_state::domain::AccessPlanJudgment::Checked(_)
        ),
        "reachable `as +` and governed field read must check UsedBox::Checked"
    );
    assert_eq!(
        plan_of("PassThroughBox::SignatureOnly"),
        crate::source_state::domain::AccessPlanJudgment::Unevaluated,
        "whole-value signature transport must not trigger AccessPolicy::plan evaluation"
    );
    assert_eq!(
        plan_of("UnreachedBox::Unreached"),
        crate::source_state::domain::AccessPlanJudgment::Unevaluated,
        "unreferenced provider implementations must not trigger AccessPolicy::plan evaluation"
    );

    let prepared = preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
    judge_lowered_source::judge_terminal_source(
        prepared,
        request,
        terminal_codec::TerminalPublication::Portable,
    )
    .expect("whole-value signature transport with unevaluated plan must still lower and check");

    // Contrast: reading a governed inner field (`item.inner.tag`) must demand
    // `PassThroughBox::SignatureOnly` and preserve refusal if the policy cannot be judged.
    let unjudged_field_read = r#"use {omega}/language/core/memory/access.omg;
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg;

public data PassThroughBox { tag: u64; }
public domain PassThroughBox::SignatureOnly access UnjudgedAccess;
public UnjudgedAccess satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan
    reaches none {
        |access|::new_plan(@schema, |layout|::Issuance::Unrestricted)
    }
}
public data Wrapper { inner: PassThroughBox in PassThroughBox::SignatureOnly; }

public machine read_inner(item: Wrapper) -> u64 reaches none {
    item.inner.tag
}
"#;
    let mut bad_typed = typed_source(unjudged_field_read);
    let read_sym = bad_typed
        .realized_machine_named("read_inner")
        .unwrap()
        .symbol;
    let bad_req = lowered_source_publication::Compilation {
        calling: None,
        providers: None,
        declaration_metadata: &[],
        entries: &[read_sym],
        subjects: &[],
        purpose: source_provenance::DependencyScope::Product,
        selected: &[],
        bindings: &[],
        supplies: &[],
    };
    // Remove AccessPolicy evaluation by leaving plan Unevaluated or evaluating directly:
    // evaluating `bad_req` must demand `PassThroughBox::SignatureOnly` because `item.inner.tag`
    // opens a governed field; without evaluating it, `judge_terminal_source` must refuse.
    let unevaluated_prepared =
        preparation::prepare_typed_trees(bad_typed.clone(), &[], &[]).unwrap();
    judge_lowered_source::judge_terminal_source(
        unevaluated_prepared,
        bad_req,
        terminal_codec::TerminalPublication::Portable,
    )
    .expect_err("governed inner field read with unevaluated plan must still be refused");

    evaluate(
        &mut bad_typed,
        bad_req,
        &mut SourceCompletionAccounting::default(),
    )
    .expect("demand-scoped evaluation should evaluate reached inner-field domain");
    let evaluated_plan = bad_typed
        .domain_definitions
        .iter()
        .map(|(_, d)| d)
        .find(|d| d.name.as_str() == "PassThroughBox::SignatureOnly")
        .and_then(|d| d.access_policy.as_ref())
        .map(|p| p.plan.clone())
        .unwrap();
    assert!(
        matches!(
            evaluated_plan,
            crate::source_state::domain::AccessPlanJudgment::Checked(_)
        ),
        "reading governed inner field `item.inner.tag` must demand PassThroughBox::SignatureOnly"
    );
}

#[test]
fn run_custody_type_argument_domain_is_demanded_and_checked() {
    let source = r#"use {omega}/language/core/memory/access.omg;
use {omega}/language/core/memory/extent.omg;
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/memory/run.omg;
use {omega}/language/core/types/reflect.omg;

public data SlotItem { count: u64; }
public domain SlotItem::ZeroedPlacement access PlacementPolicy;
public PlacementPolicy satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan
    reaches none {
        mutable plan: |layout|::AccessPlan = |access|::new_plan(@schema, |layout|::Issuance::Unrestricted);
        |access|::observe(
            @mutable plan,
            |reflect|::field(SlotItem::count),
            |layout|::FieldAccess::Stable {
                read: true,
                take: true,
                write: true,
                swap: true,
                exposure: |layout|::Exposure::Exported
            }
        );
        plan
    }
}

public machine main(storage: |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Vacant) -> u64
reaches none {
    mutable work: |run|::Run<SlotItem in SlotItem::ZeroedPlacement, SlotItem> in |run|::Run::Live<SlotItem in SlotItem::ZeroedPlacement, SlotItem> =
        |run|::Run::initialize_zeroed::<SlotItem in SlotItem::ZeroedPlacement, SlotItem>(move storage);
    let retired: |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Vacant =
        |run|::Run::retire_plain::<SlotItem in SlotItem::ZeroedPlacement, SlotItem>(move work);
    let raw: |extent|::Extent = retired as - |extent|::Extent::Granted - |extent|::Extent::Vacant;
    let { base, length } = raw;
    let _b: address = base;
    length
}
"#;
    let mut typed = typed_source(source);
    let main_sym = typed.realized_machine_named("main").unwrap().symbol;
    let request = lowered_source_publication::Compilation {
        calling: None,
        providers: None,
        declaration_metadata: &[],
        entries: &[main_sym],
        subjects: &[],
        purpose: source_provenance::DependencyScope::Product,
        selected: &[],
        bindings: &[],
        supplies: &[],
    };
    evaluate(
        &mut typed,
        request,
        &mut SourceCompletionAccounting::default(),
    )
    .expect("Run::initialize_zeroed P type-argument domain must evaluate cleanly");

    let placement_plan = typed
        .domain_definitions
        .iter()
        .map(|(_, d)| d)
        .find(|d| d.name.as_str() == "SlotItem::ZeroedPlacement")
        .and_then(|d| d.access_policy.as_ref())
        .map(|p| p.plan.clone())
        .unwrap();
    assert!(
        matches!(
            placement_plan,
            crate::source_state::domain::AccessPlanJudgment::Checked(_)
        ),
        "Run::initialize_zeroed::<SlotItem in SlotItem::ZeroedPlacement, _> must demand SlotItem::ZeroedPlacement"
    );

    let prepared = preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
    judge_lowered_source::judge_terminal_source(
        prepared,
        request,
        terminal_codec::TerminalPublication::Portable,
    )
    .expect("checked Run custody P placement domain must lower and check");
}

#[test]
fn zero_initialized_nested_record_field_domain_is_demanded_and_checked() {
    let source = r#"use {omega}/language/core/memory/access.omg;
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg;

public data Inner { val: u64; }
public domain Inner::ZeroPolicy access InnerAccess;
public InnerAccess satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan
    reaches none {
        |access|::new_plan(@schema, |layout|::Issuance::Unrestricted)
    }
}
public data Outer { inner: Inner in Inner::ZeroPolicy; }

public machine main() -> u64 reaches none {
    mutable outer: Outer;
    outer.inner.val
}
"#;
    let mut typed = typed_source(source);
    let main_sym = typed.realized_machine_named("main").unwrap().symbol;
    let request = lowered_source_publication::Compilation {
        calling: None,
        providers: None,
        declaration_metadata: &[],
        entries: &[main_sym],
        subjects: &[],
        purpose: source_provenance::DependencyScope::Product,
        selected: &[],
        bindings: &[],
        supplies: &[],
    };
    let unevaluated = preparation::prepare_typed_trees(typed.clone(), &[], &[]).unwrap();
    judge_lowered_source::judge_terminal_source(
        unevaluated,
        request,
        terminal_codec::TerminalPublication::Portable,
    )
    .expect_err("uninitialized mutable outer with unevaluated nested field plan must refuse");

    evaluate(
        &mut typed,
        request,
        &mut SourceCompletionAccounting::default(),
    )
    .expect("nested zero-init record field domain must evaluate cleanly");

    let inner_plan = typed
        .domain_definitions
        .iter()
        .map(|(_, d)| d)
        .find(|d| d.name.as_str() == "Inner::ZeroPolicy")
        .and_then(|d| d.access_policy.as_ref())
        .map(|p| p.plan.clone())
        .unwrap();
    assert!(
        matches!(
            inner_plan,
            crate::source_state::domain::AccessPlanJudgment::Checked(_)
        ),
        "uninitialized `mutable outer: Outer` must recursively demand nested `Inner::ZeroPolicy`"
    );

    let prepared = preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
    judge_lowered_source::judge_terminal_source(
        prepared,
        request,
        terminal_codec::TerminalPublication::Portable,
    )
    .expect("checked nested field domain on zero-initialized outer must lower and check");
}

#[test]
fn match_and_transition_nested_pattern_domains_are_demanded_and_checked() {
    let source = r#"use {omega}/language/core/memory/access.omg;
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg;

public data Inner { tag: u64; }
public domain Inner::PatternPolicy access InnerPatternAccess;
public InnerPatternAccess satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan
    reaches none {
        |access|::new_plan(@schema, |layout|::Issuance::Unrestricted)
    }
}
public data Outer { inner: Inner in Inner::PatternPolicy; }

public machine inspect_nested_pattern(o: Outer, use_transition: bool) -> u64 reaches none {
    transition use_transition {
        true -> check_transition(o),
        false -> check_match(o)
    }
    machine check_transition(o: Outer) -> u64 {
        transition o {
            Outer { inner } -> dispatch_inner(inner)
        }
    }
    machine dispatch_inner(inner: Inner in Inner::PatternPolicy) -> u64 {
        transition inner {
            Inner { tag: 1u64 } -> done(1u64),
            Inner { tag } -> done(tag)
        }
    }
    machine check_match(o: Outer) -> u64 {
        match o {
            Outer { inner } ->
                match inner {
                    Inner { tag: 2u64 } -> 2u64,
                    Inner { tag } -> tag,
                },
        }
    }
    machine done(v: u64) -> u64 { v }
}
"#;
    let mut typed = typed_source(source);
    let inspect_sym = typed
        .realized_machine_named("inspect_nested_pattern")
        .unwrap()
        .symbol;
    let request = lowered_source_publication::Compilation {
        calling: None,
        providers: None,
        declaration_metadata: &[],
        entries: &[inspect_sym],
        subjects: &[],
        purpose: source_provenance::DependencyScope::Product,
        selected: &[],
        bindings: &[],
        supplies: &[],
    };
    let unevaluated = preparation::prepare_typed_trees(typed.clone(), &[], &[]).unwrap();
    assert!(
        judge_lowered_source::judge_terminal_source(
            unevaluated,
            request,
            terminal_codec::TerminalPublication::Portable,
        )
        .is_err(),
        "nested pattern destructuring with unevaluated field plan must refuse"
    );

    evaluate(
        &mut typed,
        request,
        &mut SourceCompletionAccounting::default(),
    )
    .expect("nested pattern field domain must evaluate cleanly");

    let pattern_plan = typed
        .domain_definitions
        .iter()
        .map(|(_, d)| d)
        .find(|d| d.name.as_str() == "Inner::PatternPolicy")
        .and_then(|d| d.access_policy.as_ref())
        .map(|p| p.plan.clone())
        .unwrap();
    assert!(
        matches!(
            pattern_plan,
            crate::source_state::domain::AccessPlanJudgment::Checked(_)
        ),
        "nested pattern destructuring must demand `Inner::PatternPolicy`"
    );

    let prepared = preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
    judge_lowered_source::judge_terminal_source(
        prepared,
        request,
        terminal_codec::TerminalPublication::Portable,
    )
    .expect("checked nested pattern domain must lower and check");
}

#[test]
fn unprojected_boundary_entry_parameters_do_not_demand_extent_granted() {
    let source = r#"use {omega}/language/core/memory/extent.omg;

public boundary trait FakeStorageEntry {
    machine enter(
        image: |extent|::Extent in |extent|::Extent::Granted,
        initial_storage: |extent|::Extent in |extent|::Extent::Granted
    ) -> i64 reaches none;
}

public machine main() -> i64 reaches none {
    0i64
}
"#;
    let mut typed = typed_source(source);
    let main_sym = typed.realized_machine_named("main").unwrap().symbol;
    let trait_def = typed
        .traits()
        .iter()
        .find(|t| t.name.as_str() == "FakeStorageEntry")
        .unwrap();
    let trait_sym = trait_def.symbol;
    let enter_req = typed
        .tables
        .trait_machine_signatures
        .span_or_empty(trait_def.machines)
        .iter()
        .find(|req| req.name.as_str() == "enter")
        .unwrap()
        .symbol;
    let binding = crate::source_state::callable_signature_shapes::BoundCallableShape {
        slot: "test::FakeStorageEntry".to_owned(),
        arrival_description: "hosted `ProgramEntry` exposes no arrival parameters",
        source_span: None,
        implementation: main_sym,
        semantic_schema_symbol: trait_sym,
        requirement_symbol: enter_req,
        semantic_schema: crate::source_symbols::retain_declaration(&typed.symbols, trait_sym)
            .unwrap(),
        requirement: crate::source_symbols::retain_declaration(&typed.symbols, enter_req).unwrap(),
        visible_parameters: Vec::new(),
        address_model: None,
    };
    let bindings = [binding];
    let request = lowered_source_publication::Compilation {
        calling: None,
        providers: None,
        declaration_metadata: &[],
        entries: &[main_sym],
        subjects: &[],
        purpose: source_provenance::DependencyScope::Product,
        selected: &[],
        bindings: &bindings,
        supplies: &[],
    };
    evaluate(
        &mut typed,
        request,
        &mut SourceCompletionAccounting::default(),
    )
    .expect("entry with unprojected Extent::Granted parameters must prepare cleanly");

    let granted_plan = typed
        .domain_definitions
        .iter()
        .map(|(_, d)| d)
        .find(|d| typed.symbols.name(d.symbol).ends_with("Extent::Granted"))
        .and_then(|d| d.access_policy.as_ref())
        .map(|p| p.plan.clone())
        .expect("Extent::Granted must be present in core");
    assert!(
        matches!(
            granted_plan,
            crate::source_state::domain::AccessPlanJudgment::Unevaluated
        ),
        "unprojected boundary entry parameters must leave Extent::Granted unevaluated, got {granted_plan:?}"
    );

    let prepared = preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
    judge_lowered_source::judge_terminal_source(
        prepared,
        request,
        terminal_codec::TerminalPublication::Portable,
    )
    .expect("entry with unprojected Extent::Granted parameters must lower and check");
}

#[test]
fn projected_boundary_entry_parameter_demands_and_checks_domain_policy() {
    let source = r#"use {omega}/language/core/memory/access.omg;
use {omega}/language/core/memory/extent.omg;
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg;

public data Packet { val: i64; }
public domain Packet::EntryPolicy access PacketAccess;
public PacketAccess satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan
    reaches none {
        |access|::new_plan(@schema, |layout|::Issuance::Unrestricted)
    }
}

public boundary trait CustomStorageEntry {
    machine enter(
        packet: Packet in Packet::EntryPolicy,
        unused: |extent|::Extent in |extent|::Extent::Granted
    ) -> i64 reaches none;
}

public machine main(packet: Packet in Packet::EntryPolicy) -> i64 reaches none {
    packet.val
}
"#;
    let mut typed = typed_source(source);
    let main_sym = typed.realized_machine_named("main").unwrap().symbol;
    let trait_def = typed
        .traits()
        .iter()
        .find(|t| t.name.as_str() == "CustomStorageEntry")
        .unwrap();
    let trait_sym = trait_def.symbol;
    let enter_sig = typed
        .tables
        .trait_machine_signatures
        .span_or_empty(trait_def.machines)
        .iter()
        .find(|req| req.name.as_str() == "enter")
        .unwrap();
    let enter_req = enter_sig.symbol;
    let packet_param = typed.state_signature_parameters(enter_sig)[0].symbol;
    let binding = crate::source_state::callable_signature_shapes::BoundCallableShape {
        slot: "test::CustomStorageEntry".to_owned(),
        arrival_description: "the installed entry supplies its declared arrival parameters",
        source_span: None,
        implementation: main_sym,
        semantic_schema_symbol: trait_sym,
        requirement_symbol: enter_req,
        semantic_schema: crate::source_symbols::retain_declaration(&typed.symbols, trait_sym)
            .unwrap(),
        requirement: crate::source_symbols::retain_declaration(&typed.symbols, enter_req).unwrap(),
        visible_parameters: vec![symbols::ParameterOccurrence {
            ordinal: 0,
            symbol: packet_param,
        }],
        address_model: None,
    };
    let bindings = [binding];
    let request = lowered_source_publication::Compilation {
        calling: None,
        providers: None,
        declaration_metadata: &[],
        entries: &[main_sym],
        subjects: &[],
        purpose: source_provenance::DependencyScope::Product,
        selected: &[],
        bindings: &bindings,
        supplies: &[],
    };
    let unevaluated = preparation::prepare_typed_trees(typed.clone(), &[], &[]).unwrap();
    judge_lowered_source::judge_terminal_source(
        unevaluated,
        request,
        terminal_codec::TerminalPublication::Portable,
    )
    .expect_err("projected entry parameter with unevaluated Packet::EntryPolicy must refuse");

    evaluate(
        &mut typed,
        request,
        &mut SourceCompletionAccounting::default(),
    )
    .expect("projected entry parameter domain must evaluate cleanly");

    let packet_plan = typed
        .domain_definitions
        .iter()
        .map(|(_, d)| d)
        .find(|d| d.name.as_str() == "Packet::EntryPolicy")
        .and_then(|d| d.access_policy.as_ref())
        .map(|p| p.plan.clone())
        .unwrap();
    assert!(
        matches!(
            packet_plan,
            crate::source_state::domain::AccessPlanJudgment::Checked(_)
        ),
        "projected parameter domain Packet::EntryPolicy must be Checked(_), got {packet_plan:?}"
    );
    let granted_plan = typed
        .domain_definitions
        .iter()
        .map(|(_, d)| d)
        .find(|d| typed.symbols.name(d.symbol).ends_with("Extent::Granted"))
        .and_then(|d| d.access_policy.as_ref())
        .map(|p| p.plan.clone())
        .unwrap();
    assert!(
        matches!(
            granted_plan,
            crate::source_state::domain::AccessPlanJudgment::Unevaluated
        ),
        "unprojected second parameter must still leave Extent::Granted Unevaluated, got {granted_plan:?}"
    );

    let prepared = preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
    judge_lowered_source::judge_terminal_source(
        prepared,
        request,
        terminal_codec::TerminalPublication::Portable,
    )
    .expect("projected entry parameter with evaluated Packet::EntryPolicy must lower and check");
}

#[test]
fn statement_call_and_named_transition_arguments_use_statement_table_arena() {
    let source = r#"use {omega}/language/core/memory/access.omg;
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg;

public data Tag { val: i64; }
public domain Tag::Stamped access TagAccess;
public TagAccess satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan
    reaches none {
        |access|::new_plan(@schema, |layout|::Issuance::Unrestricted)
    }
}

public data Gate { val: i64; }
public domain Gate::Passed access GateAccess;
public GateAccess satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan
    reaches none {
        |access|::new_plan(@schema, |layout|::Issuance::Unrestricted)
    }
}

machine sink(a: i64, b: i64, c: i64, d: i64) reaches none {}
machine take_tag(tag: Tag in Tag::Stamped) reaches none {}

public machine main(x: i64) -> i64 reaches none {
    // Populate statement_table.expression_handles past expression_table.expression_handles
    // so reading statement argument spans from the wrong arena reliably panics.
    sink(x, x, x, x);
    sink(x, x, x, x);
    sink(x, x, x, x);
    sink(x, x, x, x);
    take_tag(Tag { val: x } as +Tag::Stamped);
    transition { _ -> finish(x, Gate { val: x } as +Gate::Passed) }

    machine finish(a: i64, gate: Gate in Gate::Passed) -> i64 reaches none {
        a
    }
}
"#;
    let mut typed = typed_source(source);
    let main_sym = typed.realized_machine_named("main").unwrap().symbol;
    let request = lowered_source_publication::Compilation {
        calling: None,
        providers: None,
        declaration_metadata: &[],
        entries: &[main_sym],
        subjects: &[],
        purpose: source_provenance::DependencyScope::Product,
        selected: &[],
        bindings: &[],
        supplies: &[],
    };

    evaluate(
        &mut typed,
        request,
        &mut SourceCompletionAccounting::default(),
    )
    .expect("statement call and named transition arguments must scan from statement_table");

    for domain_name in ["Tag::Stamped", "Gate::Passed"] {
        let plan = typed
            .domain_definitions
            .iter()
            .map(|(_, d)| d)
            .find(|d| d.name.as_str() == domain_name)
            .and_then(|d| d.access_policy.as_ref())
            .map(|p| p.plan.clone())
            .unwrap();
        assert!(
            matches!(
                plan,
                crate::source_state::domain::AccessPlanJudgment::Checked(_)
            ),
            "{domain_name} established inside statement arguments must be Checked(_), got {plan:?}"
        );
    }

    let prepared = preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
    judge_lowered_source::judge_terminal_source(
        prepared,
        request,
        terminal_codec::TerminalPublication::Portable,
    )
    .expect("program using statement call and named transition domain casts must check");
}

#[test]
fn superseded_domain_arena_copies_do_not_hide_live_demanded_access_plans() {
    let source = r#"use {omega}/language/core/memory/access.omg;
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg;

public data Packet { val: i64; }
public domain Packet::Alpha access PacketAccess;
public domain Packet::Beta access PacketAccess;
public domain Packet::Gamma access PacketAccess;
public domain Packet::Unused access PacketAccess;
public PacketAccess satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan
    reaches none {
        |access|::new_plan(@schema, |layout|::Issuance::Unrestricted)
    }
}

public machine main(x: i64) -> i64 reaches none {
    let a: Packet in Packet::Alpha = Packet { val: x } as +Packet::Alpha;
    let b: Packet in Packet::Beta = Packet { val: a.val } as +Packet::Beta;
    let c: Packet in Packet::Gamma = Packet { val: b.val } as +Packet::Gamma;
    c.val
}
"#;
    let mut typed = typed_source(source);
    let main_sym = typed.realized_machine_named("main").unwrap().symbol;
    let request = lowered_source_publication::Compilation {
        calling: None,
        providers: None,
        declaration_metadata: &[],
        entries: &[main_sym],
        subjects: &[],
        purpose: source_provenance::DependencyScope::Product,
        selected: &[],
        bindings: &[],
        supplies: &[],
    };

    // Simulate multi-package `RetainedArena` reallocations by relocating
    // `roots.domain_definitions` twice, leaving superseded copies of every
    // domain ahead of the live root span under the same `domain.symbol`.
    for _ in 0..2 {
        let existing: Vec<_> = typed
            .roots
            .domain_definitions
            .handles()
            .map(|h| typed.domain_definitions.get(h).clone())
            .collect();
        let mut relocated = arena::HandleSpan::empty();
        for domain in existing {
            typed
                .tables
                .domain_definitions
                .append_to_span(&mut relocated, domain);
        }
        typed.roots.domain_definitions = relocated;
    }
    assert!(
        typed.domain_definitions.len() >= typed.roots.domain_definitions.count() as usize * 3,
        "test setup must retain superseded arena copies ahead of roots.domain_definitions"
    );

    // Negative twin: before evaluation, checking must still refuse the unevaluated plans.
    let unevaluated = preparation::prepare_typed_trees(typed.clone(), &[], &[]).unwrap();
    judge_lowered_source::judge_terminal_source(
        unevaluated,
        request,
        terminal_codec::TerminalPublication::Portable,
    )
    .expect_err("unevaluated demanded access plans must be refused");

    // Positive: `evaluate` must demand and write `Checked(_)` onto the live
    // `roots.domain_definitions` handles (not superseded arena copies), while
    // leaving `Packet::Unused` unevaluated.
    evaluate(
        &mut typed,
        request,
        &mut SourceCompletionAccounting::default(),
    )
    .expect("demanded access plans must evaluate cleanly with superseded arena copies present");

    for used_name in ["Packet::Alpha", "Packet::Beta", "Packet::Gamma"] {
        let sym = typed
            .roots
            .domain_definitions
            .handles()
            .map(|h| typed.domain_definitions.get(h))
            .find(|d| d.name.as_str() == used_name)
            .unwrap()
            .symbol;
        let live_plan = typed
            .domain_definition(sym)
            .and_then(|d| d.access_policy.as_ref())
            .map(|p| p.plan.clone())
            .unwrap();
        assert!(
            matches!(
                live_plan,
                crate::source_state::domain::AccessPlanJudgment::Checked(_)
            ),
            "live root domain {used_name} must be Checked(_), got {live_plan:?}"
        );
    }
    let unused_sym = typed
        .roots
        .domain_definitions
        .handles()
        .map(|h| typed.domain_definitions.get(h))
        .find(|d| d.name.as_str() == "Packet::Unused")
        .unwrap()
        .symbol;
    let unused_plan = typed
        .domain_definition(unused_sym)
        .and_then(|d| d.access_policy.as_ref())
        .map(|p| p.plan.clone())
        .unwrap();
    assert!(
        matches!(
            unused_plan,
            crate::source_state::domain::AccessPlanJudgment::Unevaluated
        ),
        "unused domain Packet::Unused must remain Unevaluated, got {unused_plan:?}"
    );

    let prepared = preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
    judge_lowered_source::judge_terminal_source(
        prepared,
        request,
        terminal_codec::TerminalPublication::Portable,
    )
    .expect("live evaluated access plans must lower and check cleanly");
}

#[test]
fn run_slice_two_hop_forwarding_with_sibling_field_checks_and_respects_immutability() {
    let positive = r#"use {omega}/language/core/memory/extent.omg;
use {omega}/language/core/memory/run.omg;

domain<T> T::Page;
data Cell { number: u64; }
data State {
    ram: |run|::Run<Cell in Page, Cell> in |run|::Run::Live<Cell in Page, Cell>;
    value: u64;
}
machine set_cell(cell: @mutable Cell, value: u64) -> u64 {
    cell.number = value;
    cell.number
}
machine write_first(cells: @mutable [Cell], n: u64) -> u64 {
    transition cells.length >= 1 {
        true -> set_cell(@mutable cells[0], n),
        false -> 0
    }
}
machine write_both(cells: @mutable [Cell], other: @mutable u64) -> u64 {
    $other = 42;
    write_first(cells, $other)
}
public machine launch(ext: |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Vacant) -> u64 {
    let ram: |run|::Run<Cell in Page, Cell> in |run|::Run::Live<Cell in Page, Cell> =
        |run|::Run::initialize_zeroed::<Cell in Page, Cell>(move ext);
    mutable state: State = State { ram: move ram, value: 0 };
    let cells: @mutable [Cell] = |run|::Run::as_mut_slice(@mutable state.ram);
    let result: u64 = write_both(cells, @mutable state.value);
    let { ram as final_ram, value } = state;
    let retired: |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Vacant =
        |run|::Run::retire_plain(move final_ram);
    let raw: |extent|::Extent = retired as - |extent|::Extent::Granted - |extent|::Extent::Vacant;
    let { base, length } = raw;
    let _b: address = base;
    let _l: u64 = length;
    result +% value
}
"#;
    judge_activation_with_layouts(positive, &["launch"])
        .expect("2-hop Run::as_mut_slice forwarding alongside sibling mutable field must check");

    // Negative twin 1: reading through a shared slice `Run::as_slice` cannot
    // be passed to a mutating 2-hop helper.
    let negative_shared = positive.replace(
        "let cells: @mutable [Cell] = |run|::Run::as_mut_slice(@mutable state.ram);",
        "let cells: @[Cell] = |run|::Run::as_slice(@state.ram);",
    );
    assert!(
        judge_activation_with_layouts(&negative_shared, &["launch"]).is_err(),
        "passing a shared Run::as_slice to a mutable 2-hop helper must be refused"
    );

    // Negative twin 2: a writer-restricted domain on `Cell` must still refuse
    // writes performed via 2-hop forwarding of `Run::as_mut_slice`.
    let negative_policy = r#"use {omega}/language/core/memory/access.omg;
use {omega}/language/core/memory/extent.omg;
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/memory/run.omg;
use {omega}/language/core/types/reflect.omg;

public data Cell { number: u64; }
public domain Cell::Guarded access GuardedAccess;
public GuardedAccess satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan
    reaches none {
        mutable plan: |layout|::AccessPlan = |access|::new_plan(@schema, |layout|::Issuance::Unrestricted);
        |access|::observe(@mutable plan, |reflect|::field(Cell::number),
            |layout|::FieldAccess::External { read: |layout|::ExternalRead::Read, write: false, exposure: |layout|::Exposure::Exported });
        plan
    }
}
data State {
    ram: |run|::Run<Cell in Guarded, Cell in Guarded> in |run|::Run::Live<Cell in Guarded, Cell in Guarded>;
    value: u64;
}
machine set_cell(cell: @mutable Cell in Guarded, value: u64) -> u64 {
    cell.number = value;
    cell.number
}
machine write_first(cells: @mutable [Cell in Guarded], n: u64) -> u64 {
    transition cells.length >= 1 {
        true -> set_cell(@mutable cells[0], n),
        false -> 0
    }
}
machine write_both(cells: @mutable [Cell in Guarded], other: @mutable u64) -> u64 {
    $other = 42;
    write_first(cells, $other)
}
public machine launch(ext: |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Vacant) -> u64 {
    let ram: |run|::Run<Cell in Guarded, Cell in Guarded> in |run|::Run::Live<Cell in Guarded, Cell in Guarded> =
        |run|::Run::initialize_zeroed::<Cell in Guarded, Cell in Guarded>(move ext);
    mutable state: State = State { ram: move ram, value: 0 };
    let cells: @mutable [Cell in Guarded] = |run|::Run::as_mut_slice(@mutable state.ram);
    let result: u64 = write_both(cells, @mutable state.value);
    let { ram as final_ram, value } = state;
    let retired: |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Vacant =
        |run|::Run::retire_plain(move final_ram);
    let raw: |extent|::Extent = retired as - |extent|::Extent::Granted - |extent|::Extent::Vacant;
    let { base, length } = raw;
    let _b: address = base;
    let _l: u64 = length;
    result +% value
}
"#;
    assert!(
        judge_activation_with_layouts(negative_policy, &["launch"]).is_err(),
        "writing a read-only domain-guarded Cell through 2-hop Run::as_mut_slice forwarding must be refused"
    );
}

#[test]
fn contract_expression_field_reads_demand_policy_governed_domains() {
    let source = r#"use {omega}/language/core/memory/access.omg;
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg;

public data Ticket { value: u64; }
public domain Ticket::Guarded access TicketAccess;
public TicketAccess satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan
    reaches none {
        |access|::new_plan(@schema, |layout|::Issuance::Unrestricted)
    }
}

public data Claim { inner: Ticket in Ticket::Guarded; }

public data Untouched { value: u64; }
public domain Untouched::SignatureOnly access UntouchedAccess;
public UntouchedAccess satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan
    reaches none {
        |access|::new_plan(@schema, |layout|::Issuance::Unrestricted)
    }
}

public data UntouchedWrapper { inner: Untouched in Untouched::SignatureOnly; }

public machine relay_with_contract(
    claim: Claim,
    untouched: UntouchedWrapper
) -> Claim
reaches none
requires claim.inner.value > 0u64
ensures result.inner.value == claim.inner.value {
    let _u: UntouchedWrapper = move untouched;
    move claim
}
"#;
    let mut typed = typed_source(source);
    let relay_sym = typed
        .realized_machine_named("relay_with_contract")
        .unwrap()
        .symbol;
    let request = lowered_source_publication::Compilation {
        calling: None,
        providers: None,
        declaration_metadata: &[],
        entries: &[relay_sym],
        subjects: &[],
        purpose: source_provenance::DependencyScope::Product,
        selected: &[],
        bindings: &[],
        supplies: &[],
    };
    evaluate(
        &mut typed,
        request,
        &mut SourceCompletionAccounting::default(),
    )
    .expect("demand-scoped access plan evaluation should succeed");

    let plan_of = |name: &str| {
        typed
            .domain_definitions
            .iter()
            .map(|(_, d)| d)
            .find(|d| d.name.as_str() == name)
            .and_then(|d| d.access_policy.as_ref())
            .map(|p| p.plan.clone())
            .unwrap()
    };
    assert!(
        matches!(
            plan_of("Ticket::Guarded"),
            crate::source_state::domain::AccessPlanJudgment::Checked(_)
        ),
        "field read in requires/ensures contract must evaluate Ticket::Guarded's access plan"
    );
    assert_eq!(
        plan_of("Untouched::SignatureOnly"),
        crate::source_state::domain::AccessPlanJudgment::Unevaluated,
        "wrapped domain never read in contracts or body must remain unevaluated"
    );

    let prepared = preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
    judge_lowered_source::judge_terminal_source(
        prepared,
        request,
        terminal_codec::TerminalPublication::Portable,
    )
    .expect("contract field reads on governed parameter and result must lower and check");
}

#[test]
fn generic_data_invariant_demands_governed_field_domain_for_bare_parameter_signature() {
    let source = r#"
use {omega}/language/core/collections/vec.omg as core_vec;
public data Token [linear] { id: u64; }
machine bad_leak(v: |core_vec|::Vec<Token>) {}
machine main() {}
"#;
    let mut typed = typed_source(source);
    let bad_leak_sym = typed.realized_machine_named("bad_leak").unwrap().symbol;
    let request = lowered_source_publication::Compilation {
        calling: None,
        providers: None,
        declaration_metadata: &[],
        entries: &[bad_leak_sym],
        subjects: &[],
        purpose: source_provenance::DependencyScope::Product,
        selected: &[],
        bindings: &[],
        supplies: &[],
    };
    evaluate(
        &mut typed,
        request,
        &mut SourceCompletionAccounting::default(),
    )
    .expect("demand-scoped access plan evaluation should succeed");

    let live_plan = typed
        .domain_definitions
        .iter()
        .map(|(_, d)| d)
        .find(|d| d.name.as_str() == "Run::Live")
        .and_then(|d| d.access_policy.as_ref())
        .map(|p| p.plan.clone());
    assert!(
        matches!(
            live_plan,
            Some(crate::source_state::domain::AccessPlanJudgment::Checked(_))
        ),
        "bad_leak parameter Vec<Token> requires_facts must evaluate Run::Live's access plan, got {live_plan:?}"
    );
}

#[test]
fn side_table_discovers_and_decodes_domain_access_plan_without_typed_trees() {
    use crate::compile_time_invocations::domain_access_plans::side_table::{
        SideTableIssuanceRule, decode_returned_access_plan_from_side_tables,
        discover_domain_access_plans_from_side_tables,
    };
    use crate::compile_time_invocations::side_table::SideTableContext;
    use source_text::SourceId;
    use symbol_resolved_trees_to_typed_trees::type_resolved_syntax_program;
    use syntax_trees_to_symbol_resolved_trees::{ResolutionRequest, resolve_to_side_table};
    use typed_trees_to_prepared_typed_trees::prepare_syntax_side_table;

    let source = "data Secret { value: u64; }
                  domain Secret::Sealed access SealPolicy;";
    let tokens = crate::test_support::frontend_fixture::Lexer::new(source)
        .tokenize()
        .unwrap();
    let syntax =
        crate::test_support::frontend_fixture::parse_syntax_trees_with_id(SourceId(42), &tokens)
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
    let demands = discover_domain_access_plans_from_side_tables(&context);
    assert_eq!(demands.len(), 1);
    assert_eq!(demands[0].domain_name, "Secret::Sealed");
    assert_eq!(demands[0].policy_name, "SealPolicy");

    let returned = BuildTimeValue::Struct {
        type_name: "AccessPlan".into(),
        fields: vec![
            (
                "issuance".into(),
                BuildTimeValue::Case {
                    variant: "Only".into(),
                    payload: vec![("routes".into(), BuildTimeValue::Array(Vec::new()))],
                },
            ),
            ("allows_direct_read".into(), BuildTimeValue::Bool(true)),
            ("allows_direct_write".into(), BuildTimeValue::Bool(false)),
        ],
    };
    let decoded =
        decode_returned_access_plan_from_side_tables(demands[0].domain_symbol_id, &returned)
            .unwrap();
    assert_eq!(
        decoded.issuance,
        SideTableIssuanceRule::Only { route_count: 0 }
    );
    assert!(decoded.allows_direct_read);
    assert!(!decoded.allows_direct_write);

    // Negative twin: non-AccessPlan return value must fail closed.
    assert!(
        decode_returned_access_plan_from_side_tables(
            demands[0].domain_symbol_id,
            &BuildTimeValue::Int(0),
        )
        .is_err(),
        "malformed domain access plan return value must fail closed"
    );
}
