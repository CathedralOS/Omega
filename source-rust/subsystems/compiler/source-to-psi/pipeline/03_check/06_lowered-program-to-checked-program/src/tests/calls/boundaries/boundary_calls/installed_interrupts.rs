//! Read the source enrollment before an installation gains native admission.
use crate::source_state::expression::ExpressionNode;
use crate::tests::build_purpose::frontier_with_core;
use source_provenance::DependencyScope;

#[test]
fn two_interrupt_installers_keep_their_actual_receiving_registrar_and_callback() {
    macro_rules! core {
        ($file:literal) => {
            (
                $file,
                "",
                include_str!(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/../../../../../../../source/library/core/",
                    $file
                )),
            )
        };
    }
    let core = [
        core!("memory/access.omg"),
        core!("proof/algebra.omg"),
        core!("hardware/assembly.omg"),
        core!("memory/content.omg"),
        core!("types/conversion.omg"),
        core!("hardware/device.omg"),
        core!("memory/extent.omg"),
        core!("hardware/interrupt.omg"),
        core!("memory/layout.omg"),
        core!("math/nat.omg"),
        core!("types/never.omg"),
        core!("types/option.omg"),
        core!("types/reflect.omg"),
        core!("memory/representation.omg"),
        core!("memory/run.omg"),
        core!("hardware/static_interrupt.omg"),
    ];
    let prepare = |source: &str| {
        let program = frontier_with_core(source, "", DependencyScope::Product, &core);
        crate::preparation::prepare_typed_trees(program, &[], &[]).unwrap()
    };
    let source = include_str!("../../boundary_calls/installed_interrupts.omg");
    let prepared = prepare(source);
    let program = prepared.trees();
    let mut rows = Vec::new();
    for (_, expression) in program.expression_table.iter_backing_expressions() {
        let ExpressionNode::Call(call) = expression else {
            continue;
        };
        let Some(request) = &call.installed_interrupt_operation else {
            continue;
        };
        assert!(request.registrar_selection.is_some());
        assert_eq!(program.symbols.name(request.timer_slot.symbol), "TimerSlot");
        let caller = program
            .expression_table
            .static_machine_application(call.authored_machine_application)
            .lexical_owner;
        let registrar = request.prepared.as_deref().unwrap_or_else(|| {
            panic!(
                "installation in {} has no prepared registrar: {:?}",
                program.symbols.name(caller),
                program.deferred_refusal(caller)
            )
        });
        let application = registrar.application;
        assert!(
            program
                .expression_table
                .static_machine_application_is_valid(application)
        );
        let supplied = program
            .expression_table
            .static_machine_application(application);
        assert_eq!(supplied.lexical_owner, caller);
        let selected = program
            .closed_requirement_application(registrar.target)
            .expect("each registrar selects a closed public requirement");
        assert_eq!(supplied.registration_operation, selected.template);
        let receiver = registrar.receiving_scope.scope(program).unwrap();
        assert_eq!(receiver.declaration.symbol, request.registrar_trait);
        let arguments = program
            .expression_table
            .static_machine_application_arguments(application);
        assert_eq!(arguments.len(), 1);
        let callback = program
            .machine_by_own_or_state_symbol(arguments[0].symbol)
            .unwrap();
        assert_eq!(callback.name.as_str(), "tick");
        let Some([satisfaction]) = program.machine_trait_conformances(callback).as_array() else {
            panic!("timer callback must satisfy exactly one requirement")
        };
        let requirement = crate::source_state::machine::resolve_satisfied_declaration(
            program,
            callback,
            satisfaction,
        )
        .unwrap()
        .symbol();
        let (owner, header) = program.trait_machine_signature(requirement).unwrap();
        registrar.timer_slot.validate_identity_encoding().unwrap();
        assert_eq!(
            registrar.timer_slot.requirement_identity,
            program.trait_requirement_callable_identity_text(owner, header)
        );
        rows.push((
            registrar.target,
            receiver.portable_application_identity(program).unwrap(),
            &registrar.timer_slot,
        ));
    }
    assert_eq!(rows.len(), 2);
    assert_ne!(
        rows[0].0, rows[1].0,
        "different Contexts choose different closed registrars"
    );
    assert_ne!(rows[0].1, rows[1].1);
    assert_eq!(
        rows[0].2, rows[1].2,
        "both explicitly cite the same slot declaration"
    );

    // TableLayout is a real named conformance. Only TimerSlot supplies a private
    // callback slot. Replacing one installation must leave the second intact.
    let impostor = source.replace(
        "TimerSlot, InterruptTable, First,",
        "TableLayout, InterruptTable, First,",
    );
    let refused = prepare(&impostor);
    let program = refused.trees();
    let mut states = Vec::new();
    for (_, expression) in program.expression_table.iter_backing_expressions() {
        let ExpressionNode::Call(call) = expression else {
            continue;
        };
        let Some(request) = &call.installed_interrupt_operation else {
            continue;
        };
        let owner = program
            .expression_table
            .static_machine_application(call.authored_machine_application)
            .lexical_owner;
        let machine = program.machine_by_own_or_state_symbol(owner).unwrap();
        let name = machine.name.as_str();
        if name == "install_first" {
            assert!(
                program
                    .deferred_refusals_of(machine.symbol)
                    .any(|row| row.detail.contains("PrivateCallbackSlot implementation"))
            );
        }
        states.push((name, request.prepared.is_some()));
    }
    states.sort_unstable();
    assert_eq!(states, [("install_first", false), ("install_second", true)]);
}

#[test]
fn specialized_generic_installer_prepares_substituted_registrar_and_slot() {
    macro_rules! core {
        ($file:literal) => {
            (
                $file,
                "",
                include_str!(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/../../../../../../../source/library/core/",
                    $file
                )),
            )
        };
    }
    let core = [
        core!("memory/access.omg"),
        core!("proof/algebra.omg"),
        core!("hardware/assembly.omg"),
        core!("memory/content.omg"),
        core!("types/conversion.omg"),
        core!("hardware/device.omg"),
        core!("memory/extent.omg"),
        core!("hardware/interrupt.omg"),
        core!("memory/layout.omg"),
        core!("math/nat.omg"),
        core!("types/never.omg"),
        core!("types/option.omg"),
        core!("types/reflect.omg"),
        core!("memory/representation.omg"),
        core!("memory/run.omg"),
        core!("hardware/static_interrupt.omg"),
    ];
    let source = r#"use {omega}/language/core/hardware/static_interrupt.omg;
use {omega}/language/core/hardware/interrupt.omg;
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg as reflect;

data First { lock: AtomicU32; }
data Second { lock: AtomicU32; }

boundary trait Timer { machine tick() reaches none; }
machine tick_a() satisfies Timer::tick {}
machine tick_b() satisfies Timer::tick {}
boundary trait Registrar<Context> {
    machine register<const Enter: Timer::tick>(table: @mutable InterruptTable) reaches none;
}

data InterruptTable { value: u64; }
TableLayout satisfies |layout|::FixedLayout<InterruptTable> {
    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan
    reaches none
    {
        mutable entries: [|layout|::FieldEntry; 64];
        entries[0] = |layout|::FieldEntry { key: schema.fields[0].key, representation: |layout|::FieldPlan::At { offset: 0 } };
        let base: |layout|::LayoutPlan = |layout|::LayoutPlan {
            entries: entries, entry_count: 1, size_fixed: 16, size_is_dynamic: false, align: 8
        };
        |layout|::layout_plan_place_private::<TimerSlot>(base, 8)
    }
}
TimerSlot satisfies |layout|::PrivateCallbackSlot<InterruptTable, TableLayout, |reflect|::callable(Timer::tick)> {}

machine valid_table(accepted: bool, table: @InterruptTable) -> bool reaches none { accepted }
Validator satisfies |static_interrupt|::StaticInterruptTableValidation<InterruptTable, valid_table> {
    machine validate(table: @InterruptTable) -> bool { valid_table(true, table) }
}
machine spin() -> Never { spin() }
WorkFirst satisfies |static_interrupt|::StaticInterruptWork<First> {
    machine run(context: @First) -> Never { spin() }
}
WorkSecond satisfies |static_interrupt|::StaticInterruptWork<Second> {
    machine run(context: @Second) -> Never { spin() }
}
boundary trait SinkAck {
    machine finish(
        acknowledgement: |interrupt|::InterruptAcknowledgement in |interrupt|::InterruptAcknowledgement::Pending
    )
    reaches none
;
}
Ack satisfies |interrupt|::InterruptAcknowledgementCompletion {
    machine complete(
        acknowledgement: |interrupt|::InterruptAcknowledgement in |interrupt|::InterruptAcknowledgement::Pending
    )
    reaches none
    {
        SinkAck::finish(acknowledgement);
    }
}

machine install<
    Context,
    const Enter: Timer::tick,
    const Work: |static_interrupt|::StaticInterruptWork<Context>::run
>(table: @mutable InterruptTable, gdt: @mutable [u64; 2], task_state: @[u8; 104],
  stacks: @mutable [|static_interrupt|::StaticInterruptStack],
  arrivals: @[|static_interrupt|::StaticInterruptArrival], context: @Context) -> bool
{
    |static_interrupt|::X86StaticInterruptScope::run::<
        Registrar::<Context>::register::<Enter>, TimerSlot, InterruptTable, Context,
        valid_table, Validator::validate, Work, Ack::complete, 2
    >(table, gdt, task_state, stacks, arrivals, context)
}

machine entry(
    table: @mutable InterruptTable,
    gdt: @mutable [u64; 2],
    task_state: @[u8; 104],
    stacks: @mutable [|static_interrupt|::StaticInterruptStack],
    arrivals: @[|static_interrupt|::StaticInterruptArrival],
    first: @First,
    second: @Second
) -> bool {
    let a: bool = install::<First, tick_a, WorkFirst::run>(table, gdt, task_state, stacks, arrivals, first);
    let b: bool = install::<Second, tick_b, WorkSecond::run>(table, gdt, task_state, stacks, arrivals, second);
    a && b
}
"#;
    let prepare = |text: &str| {
        let program = frontier_with_core(text, "", DependencyScope::Product, &core);
        crate::preparation::prepare_typed_trees(program, &[], &[]).unwrap()
    };
    let prepared = prepare(source);
    let program = prepared.trees();
    let mut prepared_rows = Vec::new();
    for (_, expression) in program.expression_table.iter_backing_expressions() {
        let ExpressionNode::Call(call) = expression else {
            continue;
        };
        let Some(request) = &call.installed_interrupt_operation else {
            continue;
        };
        let caller = program
            .expression_table
            .static_machine_application(call.authored_machine_application)
            .lexical_owner;
        let machine = program.machine_by_own_or_state_symbol(caller).unwrap();
        if !machine.name.as_str().starts_with("install$specialized$") {
            continue;
        }
        let registrar = request.prepared.as_deref().unwrap_or_else(|| {
            panic!(
                "specialized installer {} has no prepared registrar: {:?}",
                machine.name.as_str(),
                program.deferred_refusal(caller)
            )
        });
        let args = program
            .expression_table
            .static_machine_application_arguments(registrar.application);
        assert_eq!(args.len(), 1);
        let callback = program
            .machine_by_own_or_state_symbol(args[0].symbol)
            .unwrap()
            .name
            .as_str()
            .to_owned();
        let receiver = registrar
            .receiving_scope
            .scope(program)
            .unwrap()
            .portable_application_identity(program)
            .unwrap();
        prepared_rows.push((callback, registrar.target, receiver));
    }
    prepared_rows.sort_by(|left, right| left.0.cmp(&right.0));
    assert_eq!(prepared_rows.len(), 2);
    assert_eq!(prepared_rows[0].0, "tick_a");
    assert_eq!(prepared_rows[1].0, "tick_b");
    assert_ne!(prepared_rows[0].1, prepared_rows[1].1);
    assert_ne!(prepared_rows[0].2, prepared_rows[1].2);

    // Negative twin: substituting an impostor slot refuses on both specialized copies.
    let impostor = source.replace("TimerSlot, InterruptTable,", "TableLayout, InterruptTable,");
    let refused = prepare(&impostor);
    let program = refused.trees();
    let mut refused_copies = 0;
    for (_, expression) in program.expression_table.iter_backing_expressions() {
        let ExpressionNode::Call(call) = expression else {
            continue;
        };
        let Some(request) = &call.installed_interrupt_operation else {
            continue;
        };
        let caller = program
            .expression_table
            .static_machine_application(call.authored_machine_application)
            .lexical_owner;
        let machine = program.machine_by_own_or_state_symbol(caller).unwrap();
        if !machine.name.as_str().starts_with("install$specialized$") {
            continue;
        }
        assert!(request.prepared.is_none());
        assert!(
            program
                .deferred_refusals_of(machine.symbol)
                .any(|row| row.detail.contains("PrivateCallbackSlot implementation"))
        );
        refused_copies += 1;
    }
    assert_eq!(refused_copies, 2);
}

#[test]
fn static_interrupt_work_allows_masked_and_post_publication_interrupt_control_reach() {
    macro_rules! core {
        ($file:literal) => {
            (
                $file,
                "",
                include_str!(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/../../../../../../../source/library/core/",
                    $file
                )),
            )
        };
    }
    let core = [
        core!("memory/access.omg"),
        core!("proof/algebra.omg"),
        core!("hardware/assembly.omg"),
        core!("memory/content.omg"),
        core!("types/conversion.omg"),
        core!("hardware/device.omg"),
        core!("memory/extent.omg"),
        core!("hardware/interrupt.omg"),
        core!("memory/layout.omg"),
        core!("math/nat.omg"),
        core!("types/never.omg"),
        core!("types/option.omg"),
        core!("types/reflect.omg"),
        core!("memory/representation.omg"),
        core!("memory/run.omg"),
        core!("hardware/static_interrupt.omg"),
    ];
    let source = r#"
use {omega}/language/core/hardware/assembly.omg;
use {omega}/language/core/types/never.omg;
use {omega}/language/core/hardware/static_interrupt.omg;

data Ctx {}
machine spin() -> |never|::Never { spin() }
asm machine enable_via_helper() reaches |assembly|::InterruptControl { sti; ret; }

MaskedWork satisfies |static_interrupt|::StaticInterruptWork<Ctx> {
    machine run(context: @Ctx) -> |never|::Never
    reaches none
    crashes? Trap {
        spin()
    }
}

EnablingWork satisfies |static_interrupt|::StaticInterruptWork<Ctx> {
    machine run(context: @Ctx) -> |never|::Never
    reaches |assembly|::InterruptControl
    crashes? Trap {
        enable_via_helper();
        spin()
    }
}

machine main(ctx: @Ctx) -> |never|::Never
reaches |assembly|::InterruptControl
crashes? Trap {
    EnablingWork::run(ctx)
}
"#;
    let program = frontier_with_core(source, "", DependencyScope::Product, &core);
    let prepared = crate::preparation::prepare_typed_trees(program, &[], &[]).unwrap();
    let trees = prepared.trees();
    for name in ["MaskedWork::run", "EnablingWork::run", "main"] {
        let machine = trees
            .machines()
            .iter()
            .find(|m| m.name.as_str() == name)
            .unwrap_or_else(|| panic!("expected machine {name}"));
        assert!(
            trees.deferred_refusal(machine.symbol).is_none(),
            "{name} must not be refused: {:?}",
            trees.deferred_refusal(machine.symbol)
        );
    }
}

#[test]
fn installed_interrupt_scope_and_helpers_lower_check_and_validate() {
    use crate::RouteVerdict;
    use crate::tests::build_purpose::{package, roster, symbol};
    use terminal_psi::CheckedBoundaryExecution;

    macro_rules! core {
        ($file:literal) => {
            (
                $file,
                "",
                include_str!(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/../../../../../../../source/library/core/",
                    $file
                )),
            )
        };
    }
    let core = [
        core!("memory/access.omg"),
        core!("proof/algebra.omg"),
        core!("hardware/assembly.omg"),
        core!("memory/content.omg"),
        core!("types/conversion.omg"),
        core!("hardware/device.omg"),
        core!("memory/extent.omg"),
        core!("hardware/interrupt.omg"),
        core!("memory/layout.omg"),
        core!("math/nat.omg"),
        core!("types/never.omg"),
        core!("types/option.omg"),
        core!("types/reflect.omg"),
        core!("memory/representation.omg"),
        core!("memory/run.omg"),
        core!("hardware/static_interrupt.omg"),
    ];
    let source = r#"use {omega}/language/core/hardware/assembly.omg;
use {omega}/language/core/hardware/static_interrupt.omg;
use {omega}/language/core/hardware/interrupt.omg;
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/never.omg;
use {omega}/language/core/types/reflect.omg as reflect;

data InterruptContext { ticks: AtomicU32; }

boundary trait FatalVector {
    machine enter() -> |never|::Never reaches none terminates?;
}
boundary trait TimerVector {
    machine enter(
        acknowledgement: |interrupt|::InterruptAcknowledgement in |interrupt|::InterruptAcknowledgement::Pending
    )
    reaches <= |assembly|::MachineControl + |assembly|::PortIo
    crashes? Trap;
}

machine halt_forever() -> |never|::Never reaches none terminates? { halt_forever() }
FatalHandler satisfies FatalVector {
    machine enter() -> |never|::Never reaches none terminates? { halt_forever() }
}

boundary trait SinkAck {
    machine finish(
        acknowledgement: |interrupt|::InterruptAcknowledgement in |interrupt|::InterruptAcknowledgement::Pending
    )
    reaches none
;
}
Ack satisfies |interrupt|::InterruptAcknowledgementCompletion {
    machine complete(
        acknowledgement: |interrupt|::InterruptAcknowledgement in |interrupt|::InterruptAcknowledgement::Pending
    )
    reaches none
    {
        SinkAck::finish(acknowledgement);
    }
}

TimerHandler satisfies TimerVector {
    machine enter(
        acknowledgement: |interrupt|::InterruptAcknowledgement in |interrupt|::InterruptAcknowledgement::Pending
    )
    reaches |assembly|::MachineControl + |assembly|::PortIo
    crashes? Trap
    {
        let ctx: @InterruptContext =
            |static_interrupt|::view_static_interrupt_context::<InterruptContext>(@acknowledgement);
        let ticks: u32 = ctx.ticks.load(Receive);
        ctx.ticks.store(ticks, Publish);
        |static_interrupt|::complete_installed_interrupt::<Ack::complete>(acknowledgement);
    }
}

public data InterruptTable { value: u64; }
TableLayout satisfies |layout|::FixedLayout<InterruptTable> {
    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan
    reaches none
    {
        mutable entries: [|layout|::FieldEntry; 64];
        entries[0] = |layout|::FieldEntry { key: schema.fields[0].key, representation: |layout|::FieldPlan::At { offset: 0 } };
        let base: |layout|::LayoutPlan = |layout|::LayoutPlan {
            entries: entries, entry_count: 1, size_fixed: 24, size_is_dynamic: false, align: 8
        };
        let with_fatal: |layout|::LayoutPlan = |layout|::layout_plan_place_private::<FatalSlot>(base, 8);
        |layout|::layout_plan_place_private::<TimerSlot>(with_fatal, 16)
    }
}
FatalSlot satisfies |layout|::PrivateCallbackSlot<InterruptTable, TableLayout, |reflect|::callable(FatalVector::enter)> {}
TimerSlot satisfies |layout|::PrivateCallbackSlot<InterruptTable, TableLayout, |reflect|::callable(TimerVector::enter)> {}

boundary trait Registrar {
    machine install<
        const Fatal: FatalVector::enter,
        const Timer: TimerVector::enter
    >(table: @mutable InterruptTable)
    reaches none
;
}

public machine valid_table(accepted: bool, table: @InterruptTable) -> bool reaches none {
    !accepted || table.value == 1u64
}
Validator satisfies |static_interrupt|::StaticInterruptTableValidation<InterruptTable, valid_table> {
    machine validate(table: @InterruptTable) -> bool reaches none ensures valid_table(result, table) {
        transition table.value == 1u64 {
            true -> true,
            false -> false
        }
    }
}
Work satisfies |static_interrupt|::StaticInterruptWork<InterruptContext> {
    machine run(context: @InterruptContext) -> |never|::Never
    reaches |assembly|::MachineControl + |assembly|::PortIo
    crashes? Trap
    terminates?
    {
        halt_forever()
    }
}

machine main(
    table: @mutable InterruptTable,
    gdt: @mutable [u64; 2],
    task_state: @[u8; 104],
    stacks: @mutable [|static_interrupt|::StaticInterruptStack],
    arrivals: @[|static_interrupt|::StaticInterruptArrival],
    context: @InterruptContext
) -> bool
reaches |assembly|::MachineControl + |assembly|::PortIo
crashes? Trap
terminates?
{
    |static_interrupt|::X86StaticInterruptScope::run::<
        Registrar::install::<FatalHandler::enter, TimerHandler::enter>,
        TimerSlot,
        InterruptTable,
        InterruptContext,
        valid_table,
        Validator::validate,
        Work::run,
        Ack::complete,
        2
    >(table, gdt, task_state, stacks, arrivals, context)
}
"#;

    let run = |text: &str| {
        let program = frontier_with_core(text, "", DependencyScope::Product, &core);
        let prepared = crate::preparation::prepare_typed_trees(program, &[], &[]).unwrap();
        let entry = symbol(prepared.trees(), "main");
        let lowered = crate::lowering::prepare_compilation(
            &prepared,
            roster(&[entry], &[Some(package())], DependencyScope::Product),
            terminal_codec::TerminalPublication::Portable,
        )
        .expect("fixture must lower to checker input");
        crate::judge_compilation(lowered.program)
    };

    let mut verdicts = run(source);
    let accepted = match verdicts.remove(0) {
        Ok(RouteVerdict::Accepted(accepted)) => accepted,
        other => panic!("positive static interrupt fixture must accept: {other:?}"),
    };
    assert!(
        verdicts
            .iter()
            .all(|v| matches!(v, Ok(RouteVerdict::Accepted(_)))),
        "all compilation forms must accept: {verdicts:?}"
    );
    let module = &accepted.elaboration.module;
    let executions: Vec<_> = module
        .interfaces
        .boundary_machines
        .iter()
        .filter_map(|row| row.declaration.as_ref().map(|decl| decl.execution))
        .collect();
    assert!(executions.contains(&CheckedBoundaryExecution::StaticInterruptInstall));
    assert!(executions.contains(&CheckedBoundaryExecution::StaticInterruptContext));
    assert!(executions.contains(&CheckedBoundaryExecution::StaticInterruptBeginCompletion));
    assert!(executions.contains(&CheckedBoundaryExecution::StaticInterruptFinishCompletion));

    assert_eq!(module.interfaces.installed_interrupt_registrations.len(), 1);
    let registration = &module.interfaces.installed_interrupt_registrations[0];
    assert_eq!(registration.callbacks.len(), 2);
    assert_eq!(registration.callbacks[0].static_machine_ordinal, 0);
    assert_eq!(registration.callbacks[1].static_machine_ordinal, 1);
    assert!(
        registration
            .callbacks
            .iter()
            .all(|cb| cb.entry_admitted && cb.boundary.is_some())
    );

    let scope_ordinals: Vec<u32> = module
        .interfaces
        .callback_applications
        .iter()
        .filter(|cb| {
            cb.registrar_machine == registration.machine && cb.registrar == registration.operation
        })
        .map(|cb| {
            assert!(!cb.entry_admitted);
            assert!(cb.boundary.is_none());
            cb.static_machine_ordinal
        })
        .collect();
    assert_eq!(scope_ordinals, vec![1, 2, 3]);

    let begin_callbacks: Vec<_> = module
        .interfaces
        .callback_applications
        .iter()
        .filter(|cb| {
            !(cb.registrar_machine == registration.machine
                && cb.registrar == registration.operation)
        })
        .collect();
    assert_eq!(begin_callbacks.len(), 1);
    assert_eq!(begin_callbacks[0].static_machine_ordinal, 0);
    assert!(!begin_callbacks[0].entry_admitted);
    assert!(begin_callbacks[0].boundary.is_none());

    let encoded =
        terminal_codec::encode_module(module).expect("static interrupt module must encode");
    let decoded = terminal_codec::decode_module(&encoded)
        .expect("static interrupt module must pass full wire validation");
    assert_eq!(
        decoded.interfaces.installed_interrupt_registrations.len(),
        1
    );

    // Native publication must keep the checked interrupt selections intact.
    // The portable interpreter still cannot dispatch hardware arrivals.
    accepted
        .publish()
        .expect("static interrupt scope must publish");
    assert_eq!(
        terminal_codec::first_unreviewed_publication_row(&decoded, decoded.entry),
        None
    );
    assert_eq!(
        terminal_codec::first_unreviewed_row(&decoded, decoded.entry),
        Some((0, 152))
    );

    let refuse = |change: fn(&mut terminal_psi::TerminalModule)| {
        let mut invalid = decoded.clone();
        change(&mut invalid);
        assert!(terminal_codec::admit_psi_publication(&invalid).is_err());
        assert!(
            terminal_codec::first_unreviewed_publication_row(&invalid, invalid.entry).is_some()
        );
    };
    refuse(|module| module.interfaces.callback_applications[0].entry_admitted = true);
    refuse(|module| module.interfaces.callback_applications[0].static_machine_ordinal = 99);
    refuse(|module| module.interfaces.callback_applications[0].body.contract[0] ^= 1);
    refuse(|module| module.interfaces.callback_applications[0].published_contract[0] ^= 1);
    refuse(|module| {
        module.interfaces.installed_interrupt_registrations[0].callbacks[0].registrar_machine =
            semantic_vocabulary::MachineId::new(999_999).unwrap();
    });
    refuse(|module| {
        module.interfaces.installed_interrupt_registrations[0].callbacks[0].published_contract
            [0] ^= 1;
    });
    refuse(|module| module.interfaces.installed_interrupt_registrations.clear());

    // Negative twin: GdtEntries = 1 violates `requires GdtEntries >= 2 && GdtEntries <= 8192`.
    let bad_gdt = source
        .replace("gdt: @mutable [u64; 2],", "gdt: @mutable [u64; 1],")
        .replace("        2\n    >", "        1\n    >");
    let bad_verdicts = run(&bad_gdt);
    assert!(
        bad_verdicts
            .iter()
            .any(|v| matches!(v, Ok(RouteVerdict::Rejected { .. }) | Err(_))),
        "GdtEntries = 1 must be refused by the lowered-form checker: {bad_verdicts:?}"
    );
}

#[test]
fn assembly_port_write_completes_interrupt_acknowledgement_and_rejects_counterexamples() {
    use crate::RouteVerdict;
    use crate::tests::build_purpose::{package, roster, symbol};

    macro_rules! core {
        ($file:literal) => {
            (
                $file,
                "",
                include_str!(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/../../../../../../../source/library/core/",
                    $file
                )),
            )
        };
    }
    let core = [
        core!("memory/access.omg"),
        core!("proof/algebra.omg"),
        core!("hardware/assembly.omg"),
        core!("hardware/assembly_model.omg"),
        core!("memory/content.omg"),
        core!("types/conversion.omg"),
        core!("hardware/device.omg"),
        core!("memory/extent.omg"),
        core!("hardware/interrupt.omg"),
        core!("memory/layout.omg"),
        core!("math/nat.omg"),
        core!("types/never.omg"),
        core!("types/option.omg"),
        core!("types/reflect.omg"),
        core!("memory/representation.omg"),
        core!("memory/run.omg"),
        core!("hardware/static_interrupt.omg"),
    ];

    let positive = r#"use {omega}/language/core/hardware/assembly.omg;
use {omega}/language/core/hardware/assembly_model.omg;
use {omega}/language/core/hardware/interrupt.omg;
use {omega}/language/core/hardware/static_interrupt.omg;

public PicTimerAcknowledgement satisfies |interrupt|::InterruptAcknowledgementCompletion {
    asm machine complete(
        acknowledgement: |interrupt|::InterruptAcknowledgement in |interrupt|::InterruptAcknowledgement::Pending
    )
    reaches |assembly|::PortIo
    ensures |assembly_model|::port_written(0x20, 0x20)
    {
        out 0x20, 0x20;
        ret;
    }
}

machine main(
    acknowledgement: |interrupt|::InterruptAcknowledgement in |interrupt|::InterruptAcknowledgement::Pending
)
reaches |assembly|::MachineControl + |assembly|::PortIo
crashes? Trap
{
    |static_interrupt|::complete_installed_interrupt::<PicTimerAcknowledgement::complete>(acknowledgement);
}
"#;

    let run = |text: &str| {
        let program = frontier_with_core(text, "", DependencyScope::Product, &core);
        let prepared = crate::preparation::prepare_typed_trees(program, &[], &[]).unwrap();
        let entry = symbol(prepared.trees(), "main");
        let lowered = crate::lowering::prepare_compilation(
            &prepared,
            roster(&[entry], &[Some(package())], DependencyScope::Product),
            terminal_codec::TerminalPublication::Portable,
        );
        match lowered {
            Err(error) => Err(format!("lowering refused: {error:?}")),
            Ok(lowered) => Ok(crate::judge_compilation(lowered.program)),
        }
    };

    let mut verdicts = run(positive).expect("positive PIC EOI provider must lower");
    let accepted = match verdicts.remove(0) {
        Ok(RouteVerdict::Accepted(accepted)) => accepted,
        other => panic!("positive PIC EOI provider must accept: {other:?}"),
    };
    assert!(
        verdicts
            .iter()
            .all(|v| matches!(v, Ok(RouteVerdict::Accepted(_)))),
        "all compilation forms must accept: {verdicts:?}"
    );
    let module = &accepted.elaboration.module;
    assert_eq!(module.proofs.assembly_linear_disposals.len(), 1);
    let completion_machine = module
        .machines
        .iter()
        .find(|machine| {
            machine
                .declaration
                .as_ref()
                .and_then(|decl| module.identities.text(decl.state.identity()))
                .is_some_and(|name| name.contains("PicTimerAcknowledgement::complete"))
        })
        .expect("PicTimerAcknowledgement::complete machine must be lowered");
    assert!(
        completion_machine.contract.crash_routes.is_empty(),
        "InterruptAcknowledgementCompletion::complete must lower without recoverable crash routes so native provider admission accepts it: {:?}",
        completion_machine.contract.crash_routes
    );
    let completion_wrapper = module
        .machines
        .iter()
        .find(|machine| {
            machine
                .declaration
                .as_ref()
                .and_then(|decl| module.identities.text(decl.state.identity()))
                .is_some_and(|name| name.contains("complete_installed_interrupt"))
        })
        .expect("complete_installed_interrupt machine must be lowered");
    assert!(
        completion_wrapper.contract.crash_routes.is_empty(),
        "complete_installed_interrupt must lower without recoverable crash routes: {:?}",
        completion_wrapper.contract.crash_routes
    );
    assert!(
        completion_wrapper.blocks.iter().any(|block| {
            block.module_invocations().any(|invocation| {
                invocation.inputs.callee == completion_machine.id
                    && invocation.inputs.crash_continuations.is_empty()
            })
        }),
        "complete_installed_interrupt must invoke the completion controller without crash continuations"
    );
    let encoded =
        terminal_codec::encode_module(module).expect("PIC EOI module must encode cleanly");
    let decoded = terminal_codec::decode_module(&encoded)
        .expect("PIC EOI module must pass full wire and plain_affine validation");
    assert_eq!(
        decoded.proofs.assembly_linear_disposals,
        module.proofs.assembly_linear_disposals
    );

    // Wire tampering: pointing an assembly linear disposal at a missing machine
    // must be rejected during wire validation.
    let mut tampered = decoded;
    tampered.proofs.assembly_linear_disposals[0].machine =
        semantic_vocabulary::MachineId::new(999_999).unwrap();
    assert!(
        terminal_codec::encode_module(&tampered)
            .and_then(|bytes| terminal_codec::decode_module(&bytes))
            .is_err(),
        "assembly linear disposal referencing an unknown machine must be rejected"
    );

    // Negative twin 1: wrong I/O port fails `port_written(0x20, 0x20)`.
    let wrong_port = positive.replace("out 0x20, 0x20", "out 0x21, 0x20");
    let wrong_port_result = run(&wrong_port);
    assert!(
        matches!(
            &wrong_port_result,
            Ok(verdicts)
                if verdicts
                    .iter()
                    .any(|v| matches!(v, Ok(RouteVerdict::Rejected { .. }) | Err(_)))
        ),
        "wrong I/O port must be rejected by the lowered-form checker: {wrong_port_result:?}"
    );

    // Negative twin 2: wrong byte fails `port_written(0x20, 0x20)`.
    let wrong_byte = positive.replace("out 0x20, 0x20", "out 0x20, 0x21");
    let wrong_byte_result = run(&wrong_byte);
    assert!(
        matches!(
            &wrong_byte_result,
            Ok(verdicts)
                if verdicts
                    .iter()
                    .any(|v| matches!(v, Ok(RouteVerdict::Rejected { .. }) | Err(_)))
        ),
        "wrong EOI byte must be rejected by the lowered-form checker: {wrong_byte_result:?}"
    );

    // Negative twin 3: `nop` without a port or MSR write leaves linear
    // `acknowledgement` unconsumed.
    let nop_only = r#"use {omega}/language/core/hardware/assembly.omg;
use {omega}/language/core/hardware/interrupt.omg;
use {omega}/language/core/hardware/static_interrupt.omg;

public NopAck satisfies |interrupt|::InterruptAcknowledgementCompletion {
    asm machine complete(
        acknowledgement: |interrupt|::InterruptAcknowledgement in |interrupt|::InterruptAcknowledgement::Pending
    )
    reaches |assembly|::PortIo
    {
        nop;
        ret;
    }
}

machine main(
    acknowledgement: |interrupt|::InterruptAcknowledgement in |interrupt|::InterruptAcknowledgement::Pending
)
reaches |assembly|::MachineControl + |assembly|::PortIo
crashes? Trap
{
    |static_interrupt|::complete_installed_interrupt::<NopAck::complete>(acknowledgement);
}
"#;
    let nop_result = run(nop_only);
    assert!(
        nop_result.is_err()
            || nop_result.as_ref().is_ok_and(|verdicts| verdicts
                .iter()
                .any(|v| matches!(v, Ok(RouteVerdict::Rejected { .. }) | Err(_)))),
        "nop-only completion must leave linear acknowledgement unconsumed: {nop_result:?}"
    );

    // Negative twin 4: conditional bypass branch that skips the port write
    // leaves linear `acknowledgement` unconsumed along that path.
    let bypass_branch = r#"use {omega}/language/core/hardware/assembly.omg;
use {omega}/language/core/hardware/interrupt.omg;
use {omega}/language/core/hardware/static_interrupt.omg;

public BypassAck satisfies |interrupt|::InterruptAcknowledgementCompletion {
    machine complete(
        acknowledgement: |interrupt|::InterruptAcknowledgement in |interrupt|::InterruptAcknowledgement::Pending
    )
    reaches |assembly|::PortIo
    {
        let flag: bool = true;
        transition flag {
            true -> do_eoi(acknowledgement),
            false -> skip_eoi(acknowledgement)
        }
        asm machine do_eoi(
            acknowledgement: |interrupt|::InterruptAcknowledgement in |interrupt|::InterruptAcknowledgement::Pending
        )
        reaches |assembly|::PortIo
        {
            out 0x20, 0x20;
            ret;
        }
        asm machine skip_eoi(
            acknowledgement: |interrupt|::InterruptAcknowledgement in |interrupt|::InterruptAcknowledgement::Pending
        )
        reaches |assembly|::PortIo
        {
            nop;
            ret;
        }
    }
}

machine main(
    acknowledgement: |interrupt|::InterruptAcknowledgement in |interrupt|::InterruptAcknowledgement::Pending
)
reaches |assembly|::MachineControl + |assembly|::PortIo
crashes? Trap
{
    |static_interrupt|::complete_installed_interrupt::<BypassAck::complete>(acknowledgement);
}
"#;
    let bypass_result = run(bypass_branch);
    assert!(
        bypass_result.is_err()
            || bypass_result.as_ref().is_ok_and(|verdicts| verdicts
                .iter()
                .any(|v| matches!(v, Ok(RouteVerdict::Rejected { .. }) | Err(_)))),
        "conditional bypass branch must be rejected: {bypass_result:?}"
    );

    // Negative twin 5: an ordinary machine (not implementing
    // `InterruptAcknowledgementCompletion::complete`) cannot dispose linear
    // `InterruptAcknowledgement` by emitting `out 0x20, 0x20`.
    let non_provider = r#"use {omega}/language/core/hardware/assembly.omg;
use {omega}/language/core/hardware/interrupt.omg;

asm machine main(
    acknowledgement: |interrupt|::InterruptAcknowledgement in |interrupt|::InterruptAcknowledgement::Pending
)
reaches |assembly|::PortIo
{
    out 0x20, 0x20;
    ret;
}
"#;
    let non_provider_result = run(non_provider);
    assert!(
        non_provider_result.is_err()
            || non_provider_result.as_ref().is_ok_and(|verdicts| verdicts
                .iter()
                .any(|v| matches!(v, Ok(RouteVerdict::Rejected { .. }) | Err(_)))),
        "ordinary machine must not dispose linear acknowledgement via raw port write: {non_provider_result:?}"
    );

    // Negative twin 6: an InterruptAcknowledgementCompletion conformer that
    // declares `crashes? Trap` exceeds the crash-free trait contract and must
    // be rejected before native provider admission.
    let crashing_ack = r#"use {omega}/language/core/hardware/assembly.omg;
use {omega}/language/core/hardware/interrupt.omg;
use {omega}/language/core/hardware/static_interrupt.omg;

public CrashingAck satisfies |interrupt|::InterruptAcknowledgementCompletion {
    asm machine complete(
        acknowledgement: |interrupt|::InterruptAcknowledgement in |interrupt|::InterruptAcknowledgement::Pending
    )
    reaches |assembly|::PortIo
    crashes? Trap
    {
        out 0x20, 0x20;
        ret;
    }
}

machine main(
    acknowledgement: |interrupt|::InterruptAcknowledgement in |interrupt|::InterruptAcknowledgement::Pending
)
reaches |assembly|::MachineControl + |assembly|::PortIo
crashes? Trap
{
    |static_interrupt|::complete_installed_interrupt::<CrashingAck::complete>(acknowledgement);
}
"#;
    let crashing_result = std::panic::catch_unwind(|| run(crashing_ack));
    assert!(
        match &crashing_result {
            Err(_) => true,
            Ok(Err(_)) => true,
            Ok(Ok(verdicts)) => verdicts.iter().any(|v| {
                matches!(
                    v,
                    Ok(RouteVerdict::Rejected { .. } | RouteVerdict::FallBack(_)) | Err(_)
                )
            }),
        },
        "crashing InterruptAcknowledgementCompletion conformer must be rejected: {crashing_result:?}"
    );
}

#[test]
fn generic_registrar_provider_defers_open_registration_and_checks_nominal_callback_selection() {
    use crate::RouteVerdict;
    use crate::tests::build_purpose::symbol;

    macro_rules! core {
        ($file:literal) => {
            (
                $file,
                "",
                include_str!(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/../../../../../../../source/library/core/",
                    $file
                )),
            )
        };
    }
    let core = [
        core!("memory/access.omg"),
        core!("proof/algebra.omg"),
        core!("hardware/assembly.omg"),
        core!("hardware/assembly_model.omg"),
        core!("memory/content.omg"),
        core!("types/conversion.omg"),
        core!("hardware/device.omg"),
        core!("memory/extent.omg"),
        core!("hardware/interrupt.omg"),
        core!("memory/layout.omg"),
        core!("math/nat.omg"),
        core!("types/never.omg"),
        core!("types/option.omg"),
        core!("types/reflect.omg"),
        core!("memory/representation.omg"),
        core!("memory/run.omg"),
        core!("hardware/static_interrupt.omg"),
    ];
    let fixture = |impl_fatal_trait: &str| {
        format!(
            r#"use {{omega}}/language/core/hardware/assembly.omg;
use {{omega}}/language/core/hardware/interrupt.omg;
use {{omega}}/language/core/memory/layout.omg;
use {{omega}}/language/core/types/never.omg;
use {{omega}}/language/core/hardware/static_interrupt.omg;
use {{omega}}/language/core/types/reflect.omg as reflect;

public data InterruptContext {{ value: u64; }}

public boundary trait FatalVector {{
    machine enter(context: @InterruptContext) reaches none crashes? Abort ensures false;
}}
public boundary trait OtherFatalVector {{
    machine enter(context: @InterruptContext) reaches none crashes? Abort ensures false;
}}
public boundary trait TimerVector {{
    machine enter(
        context: @InterruptContext,
        acknowledgement: |interrupt|::InterruptAcknowledgement in |interrupt|::InterruptAcknowledgement::Pending
    )
    reaches |assembly|::MachineControl + |assembly|::PortIo
    crashes? Trap;
}}

FatalHandler satisfies FatalVector {{
    machine enter(context: @InterruptContext) reaches none crashes? Abort ensures false {{
        crash Abort;
    }}
}}
TimerHandler satisfies TimerVector {{
    machine enter(
        context: @InterruptContext,
        acknowledgement: |interrupt|::InterruptAcknowledgement in |interrupt|::InterruptAcknowledgement::Pending
    )
    reaches |assembly|::MachineControl + |assembly|::PortIo
    crashes? Trap
    {{
        |static_interrupt|::complete_installed_interrupt::<Ack::complete>(acknowledgement);
    }}
}}

Ack satisfies |interrupt|::InterruptAcknowledgementCompletion {{
    asm machine complete(
        acknowledgement: |interrupt|::InterruptAcknowledgement in |interrupt|::InterruptAcknowledgement::Pending
    )
    reaches |assembly|::PortIo
    {{
        out 0x20, 0x20;
        ret;
    }}
}}

public data InterruptTable {{ value: u64; }}
TableLayout satisfies |layout|::FixedLayout<InterruptTable> {{
    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan
    reaches none
    {{
        mutable entries: [|layout|::FieldEntry; 64];
        entries[0] = |layout|::FieldEntry {{ key: schema.fields[0].key, representation: |layout|::FieldPlan::At {{ offset: 0 }} }};
        let base: |layout|::LayoutPlan = |layout|::LayoutPlan {{
            entries: entries, entry_count: 1, size_fixed: 16, size_is_dynamic: false, align: 8
        }};
        |layout|::layout_plan_place_private::<TimerSlot>(base, 8)
    }}
}}
TimerSlot satisfies |layout|::PrivateCallbackSlot<InterruptTable, TableLayout, |reflect|::callable(TimerVector::enter)> {{}}

public machine valid_table(accepted: bool, table: @InterruptTable) -> bool reaches none {{
    !accepted || table.value == 1u64
}}
Validator satisfies |static_interrupt|::StaticInterruptTableValidation<InterruptTable, valid_table> {{
    machine validate(table: @InterruptTable) -> bool reaches none ensures valid_table(result, table) {{
        transition table.value == 1u64 {{
            true -> true,
            false -> false
        }}
    }}
}}
machine halt_forever() -> |never|::Never reaches |assembly|::MachineControl crashes? Trap terminates? {{
    pause();
    halt_forever()
    asm machine pause() reaches |assembly|::MachineControl {{ hlt; ret; }}
}}
Work satisfies |static_interrupt|::StaticInterruptWork<InterruptContext> {{
    machine run(context: @InterruptContext) -> |never|::Never
    reaches |assembly|::MachineControl + |assembly|::PortIo
    crashes? Trap
    terminates?
    {{
        halt_forever()
    }}
}}

public boundary trait Registrar {{
    machine install<
        const Fatal: FatalVector::enter,
        const Timer: TimerVector::enter
    >(
        table: @mutable InterruptTable,
        gdt: @mutable [u64; 2],
        task_state: @[u8; 104],
        stacks: @mutable [|static_interrupt|::StaticInterruptStack],
        arrivals: @[|static_interrupt|::StaticInterruptArrival],
        context: @InterruptContext
    ) -> bool
    reaches |assembly|::MachineControl + |assembly|::PortIo
    invokes |static_interrupt|::StaticInterruptTableValidation<InterruptTable, valid_table>
    invokes |static_interrupt|::StaticInterruptWork<InterruptContext>
    crashes? Trap
    terminates?
    ensures result == false;
}}

public CheckedRegistrar satisfies Registrar {{
    machine install<
        const Fatal: {impl_fatal_trait}::enter,
        const Timer: TimerVector::enter
    >(
        table: @mutable InterruptTable,
        gdt: @mutable [u64; 2],
        task_state: @[u8; 104],
        stacks: @mutable [|static_interrupt|::StaticInterruptStack],
        arrivals: @[|static_interrupt|::StaticInterruptArrival],
        context: @InterruptContext
    ) -> bool
    reaches |assembly|::MachineControl + |assembly|::PortIo
    invokes |static_interrupt|::StaticInterruptTableValidation<InterruptTable, valid_table>
    invokes |static_interrupt|::StaticInterruptWork<InterruptContext>
    crashes? Trap
    terminates?
    ensures result == false
    {{
        |static_interrupt|::X86StaticInterruptScope::run::<
            Registrar::install<Fatal, Timer>,
            TimerSlot,
            InterruptTable,
            InterruptContext,
            valid_table,
            Validator::validate,
            Work::run,
            Ack::complete,
            2
        >(table, gdt, task_state, stacks, arrivals, context)
    }}
}}

machine main(
    table: @mutable InterruptTable,
    gdt: @mutable [u64; 2],
    task_state: @[u8; 104],
    stacks: @mutable [|static_interrupt|::StaticInterruptStack],
    arrivals: @[|static_interrupt|::StaticInterruptArrival],
    context: @InterruptContext
) -> bool
reaches |assembly|::MachineControl + |assembly|::PortIo + Registrar
invokes Registrar
invokes |static_interrupt|::StaticInterruptTableValidation<InterruptTable, valid_table>
invokes |static_interrupt|::StaticInterruptWork<InterruptContext>
crashes? Trap
terminates?
{{
    Registrar::install::<FatalHandler::enter, TimerHandler::enter>(
        table, gdt, task_state, stacks, arrivals, context
    )
}}
"#
        )
    };

    let lower_and_judge =
        |text: &str| -> Result<Vec<Result<RouteVerdict, crate::CompilationRefusal>>, String> {
            let program = frontier_with_core(text, "", DependencyScope::Product, &core);
            let slot = program
                .traits
                .iter()
                .find(|(_, t)| program.symbols.name(t.symbol) == "Registrar")
                .unwrap()
                .1
                .symbol;
            let provider = program
                .conformances
                .iter()
                .find(|(_, c)| program.symbols.name(c.symbol) == "CheckedRegistrar")
                .unwrap()
                .1
                .symbol;
            let prepared = crate::preparation::prepare_typed_trees(
                program,
                &[],
                &[crate::preparation::SelectedDeclaration::Provider(
                    crate::preparation::SelectedProvider {
                        declaration: provider,
                        application: None,
                    },
                )],
            )
            .map_err(|error| format!("prepare: {error:?}"))?;
            let entry = symbol(prepared.trees(), "main");
            let lowered = crate::lowering::prepare_compilation(
                &prepared,
                crate::lowering::Compilation {
                    calling: None,
                    providers: None,
                    declaration_metadata: &[],
                    entries: &[entry],
                    subjects: &[],
                    purpose: DependencyScope::Product,
                    selected: &[],
                    bindings: &[],
                    supplies: &[crate::lowering::Supply { slot, provider }],
                },
                terminal_codec::TerminalPublication::Portable,
            )
            .map_err(|error| format!("lower: {error:?}"))?;
            Ok(crate::judge_compilation(lowered.program))
        };

    let positive = lower_and_judge(&fixture("FatalVector"))
        .expect("generic registrar provider with matching nominal callbacks must lower");
    assert!(
        positive
            .iter()
            .all(|v| matches!(v, Ok(RouteVerdict::Accepted(_)))),
        "generic registrar provider and specialized call must accept: {positive:?}"
    );

    // Negative twin 1: forwarding a mismatched nominal callback trait into
    // `X86StaticInterruptScope::run` is refused during Stage 04 preparation.
    let mismatched_forwarded = lower_and_judge(&fixture("OtherFatalVector"));
    match mismatched_forwarded {
        Err(detail) => assert!(
            detail.contains("forwarded callback `Fatal` has another requirement binding"),
            "mismatched forwarded nominal callback must refuse during preparation, got: {detail}"
        ),
        Ok(verdicts) => {
            panic!("mismatched nominal callback trait must be refused, got verdicts: {verdicts:?}")
        }
    }

    // Negative twin 2: a provider method with a mismatched nominal callback
    // trait checked directly as a generic provider (without a call-site
    // specialization) reaches Stage 05 `provider_methods` and is refused for
    // disagreeing on nominal callback selection.
    let non_forwarding_mismatch = fixture("OtherFatalVector")
        .replace(
            "|static_interrupt|::X86StaticInterruptScope::run::<\n            Registrar::install<Fatal, Timer>,\n            TimerSlot,\n            InterruptTable,\n            InterruptContext,\n            valid_table,\n            Validator::validate,\n            Work::run,\n            Ack::complete,\n            2\n        >(table, gdt, task_state, stacks, arrivals, context)",
            "false",
        )
        .replace(
            "Registrar::install::<FatalHandler::enter, TimerHandler::enter>(\n        table, gdt, task_state, stacks, arrivals, context\n    )",
            "false",
        );
    let mismatched_provider = lower_and_judge(&non_forwarding_mismatch)
        .expect("non-forwarding mismatch reaches Stage 05 generic provider check");
    assert!(
        mismatched_provider.iter().any(|verdict| matches!(
            verdict,
            Ok(RouteVerdict::Rejected { violations, .. })
                if violations.iter().any(|violation| {
                    violation.statement.contains(
                        "the method and its requirement need the same nominal callback selection",
                    )
                })
        )),
        "mismatched nominal callback trait must reject in Stage 05, got: {mismatched_provider:?}"
    );
}

#[test]
fn installation_bound_boundary_callback_contract_is_accepted_on_provider_methods() {
    use crate::RouteVerdict;
    use crate::tests::build_purpose::{frontier_with_core, symbol};
    use source_provenance::DependencyScope;

    macro_rules! core {
        ($path:literal) => {
            (
                $path,
                "",
                include_str!(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/../../../../../../../source/library/core/",
                    $path
                )),
            )
        };
    }

    let core = [
        core!("memory/access.omg"),
        core!("proof/algebra.omg"),
        core!("hardware/assembly.omg"),
        core!("hardware/assembly_model.omg"),
        core!("memory/content.omg"),
        core!("hardware/device.omg"),
        core!("memory/extent.omg"),
        core!("hardware/interrupt.omg"),
        core!("memory/layout.omg"),
        core!("math/nat.omg"),
        core!("types/option.omg"),
        core!("types/reflect.omg"),
        core!("memory/run.omg"),
    ];
    let fixture = |impl_timer_trait: &str| {
        format!(
            r#"use {{omega}}/language/core/hardware/assembly.omg;
use {{omega}}/language/core/hardware/interrupt.omg;

public boundary trait TimerRoot: |interrupt|::InterruptEntry {{}}
public trait OrdinaryTimer {{
    machine enter(
        acknowledgement: |interrupt|::InterruptAcknowledgement in |interrupt|::InterruptAcknowledgement::Pending
    ) reaches none;
}}

public boundary trait Registrar {{
    machine install<const Timer: TimerRoot::enter>() -> bool
    reaches none
;
}}

public CheckedRegistrar satisfies Registrar {{
    machine install<const Timer: {impl_timer_trait}::enter>() -> bool
    reaches none
    {{
        true
    }}
}}

public TimerHandler satisfies TimerRoot {{
    machine enter(
        acknowledgement: |interrupt|::InterruptAcknowledgement in |interrupt|::InterruptAcknowledgement::Pending
    )
    reaches none
    crashes? Trap
    {{
        crash Trap;
    }}
}}

machine main() -> bool
reaches Registrar
invokes Registrar
{{
    Registrar::install::<TimerHandler::enter>()
}}
"#
        )
    };

    let lower_and_judge =
        |text: &str| -> Result<Vec<Result<RouteVerdict, crate::CompilationRefusal>>, String> {
            let program = frontier_with_core(text, "", DependencyScope::Product, &core);
            let slot = program
                .traits
                .iter()
                .find(|(_, t)| program.symbols.name(t.symbol) == "Registrar")
                .unwrap()
                .1
                .symbol;
            let provider = program
                .conformances
                .iter()
                .find(|(_, c)| program.symbols.name(c.symbol) == "CheckedRegistrar")
                .unwrap()
                .1
                .symbol;
            let prepared = crate::preparation::prepare_typed_trees(
                program,
                &[],
                &[crate::preparation::SelectedDeclaration::Provider(
                    crate::preparation::SelectedProvider {
                        declaration: provider,
                        application: None,
                    },
                )],
            )
            .map_err(|error| format!("prepare: {error:?}"))?;
            let entry = symbol(prepared.trees(), "main");
            let lowered = crate::lowering::prepare_compilation(
                &prepared,
                crate::lowering::Compilation {
                    calling: None,
                    providers: None,
                    declaration_metadata: &[],
                    entries: &[entry],
                    subjects: &[],
                    purpose: DependencyScope::Product,
                    selected: &[],
                    bindings: &[],
                    supplies: &[crate::lowering::Supply { slot, provider }],
                },
                terminal_codec::TerminalPublication::Portable,
            )
            .map_err(|error| format!("lower: {error:?}"))?;
            Ok(crate::judge_compilation(lowered.program))
        };

    // Positive: `TimerRoot` inherits `InterruptEntry`, whose `enter` reach is
    // installation-bound; Stage 05 reads both boundary envelopes cleanly.
    let positive = lower_and_judge(&fixture("TimerRoot"))
        .expect("installation-bound boundary callback on provider method must lower");
    assert!(
        positive
            .iter()
            .all(|v| matches!(v, Ok(RouteVerdict::Accepted(_)))),
        "installation-bound boundary callback provider must accept: {positive:?}"
    );

    // Negative twin: replacing the provider's boundary callback contract with
    // an ordinary trait must still be refused by Stage 05 `provider_methods`.
    let mismatched_source =
        fixture("OrdinaryTimer").replace("Registrar::install::<TimerHandler::enter>()", "false");
    let mismatched = lower_and_judge(&mismatched_source)
        .expect("mismatched callback trait reaches Stage 05 provider check");
    assert!(
        mismatched.iter().any(|verdict| matches!(
            verdict,
            Ok(RouteVerdict::Rejected { violations, .. })
                if violations.iter().any(|violation| {
                    violation.statement.contains(
                        "the method and its requirement need the same nominal callback selection",
                    )
                })
        )),
        "ordinary trait replacing boundary callback must reject: {mismatched:?}"
    );
}

#[test]
fn x86_static_interrupt_scope_propagates_work_interrupt_control_reach() {
    use crate::RouteVerdict;
    use crate::tests::build_purpose::symbol;
    use terminal_psi::CheckedBoundaryExecution;

    macro_rules! core {
        ($file:literal) => {
            (
                $file,
                "",
                include_str!(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/../../../../../../../source/library/core/",
                    $file
                )),
            )
        };
    }
    let core = [
        core!("memory/access.omg"),
        core!("proof/algebra.omg"),
        core!("hardware/assembly.omg"),
        core!("hardware/assembly_model.omg"),
        core!("memory/content.omg"),
        core!("types/conversion.omg"),
        core!("hardware/device.omg"),
        core!("memory/extent.omg"),
        core!("hardware/interrupt.omg"),
        core!("memory/layout.omg"),
        core!("math/nat.omg"),
        core!("types/never.omg"),
        core!("types/option.omg"),
        core!("types/reflect.omg"),
        core!("memory/representation.omg"),
        core!("memory/run.omg"),
        core!("hardware/static_interrupt.omg"),
    ];

    let make_source = |work_reach: &str, work_body: &str, caller_reach: &str| {
        format!(
            r#"use {{omega}}/language/core/hardware/assembly.omg;
use {{omega}}/language/core/hardware/interrupt.omg;
use {{omega}}/language/core/memory/layout.omg;
use {{omega}}/language/core/types/never.omg;
use {{omega}}/language/core/hardware/static_interrupt.omg;
use {{omega}}/language/core/types/reflect.omg as reflect;

public data InterruptContext {{ value: u64; }}
public boundary trait FatalVector {{
    machine enter(context: @InterruptContext) reaches none crashes? Abort ensures false;
}}
public boundary trait TimerVector {{
    machine enter(
        acknowledgement: |interrupt|::InterruptAcknowledgement in |interrupt|::InterruptAcknowledgement::Pending
    )
    reaches |assembly|::MachineControl + |assembly|::PortIo
    crashes? Trap;
}}
FatalHandler satisfies FatalVector {{
    machine enter(context: @InterruptContext) reaches none crashes? Abort ensures false {{
        crash Abort;
    }}
}}
TimerHandler satisfies TimerVector {{
    machine enter(
        acknowledgement: |interrupt|::InterruptAcknowledgement in |interrupt|::InterruptAcknowledgement::Pending
    )
    reaches |assembly|::MachineControl + |assembly|::PortIo
    crashes? Trap
    {{
        |static_interrupt|::complete_installed_interrupt::<Ack::complete>(acknowledgement);
    }}
}}
Ack satisfies |interrupt|::InterruptAcknowledgementCompletion {{
    asm machine complete(
        acknowledgement: |interrupt|::InterruptAcknowledgement in |interrupt|::InterruptAcknowledgement::Pending
    )
    reaches |assembly|::PortIo
    {{
        out 0x20, 0x20;
        ret;
    }}
}}
public data InterruptTable {{ value: u64; }}
TableLayout satisfies |layout|::FixedLayout<InterruptTable> {{
    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan
    reaches none
    {{
        mutable entries: [|layout|::FieldEntry; 64];
        entries[0] = |layout|::FieldEntry {{ key: schema.fields[0].key, representation: |layout|::FieldPlan::At {{ offset: 0 }} }};
        let base: |layout|::LayoutPlan = |layout|::LayoutPlan {{
            entries: entries, entry_count: 1, size_fixed: 16, size_is_dynamic: false, align: 8
        }};
        |layout|::layout_plan_place_private::<TimerSlot>(base, 8)
    }}
}}
TimerSlot satisfies |layout|::PrivateCallbackSlot<InterruptTable, TableLayout, |reflect|::callable(TimerVector::enter)> {{}}
public machine valid_table(accepted: bool, table: @InterruptTable) -> bool reaches none {{
    !accepted || table.value == 1u64
}}
Validator satisfies |static_interrupt|::StaticInterruptTableValidation<InterruptTable, valid_table> {{
    machine validate(table: @InterruptTable) -> bool reaches none ensures valid_table(result, table) {{
        transition table.value == 1u64 {{
            true -> true,
            false -> false
        }}
    }}
}}
machine loop_forever() -> |never|::Never {work_reach} crashes? Trap terminates? {{
    pause();
    loop_forever()
    asm machine pause() {work_reach} {{ {work_body} ret; }}
}}
Work satisfies |static_interrupt|::StaticInterruptWork<InterruptContext> {{
    machine run(context: @InterruptContext) -> |never|::Never
    {work_reach}
    crashes? Trap
    terminates?
    {{
        loop_forever()
    }}
}}
public boundary trait Registrar {{
    machine install<
        const Fatal: FatalVector::enter,
        const Timer: TimerVector::enter
    >(
        table: @mutable InterruptTable,
        gdt: @mutable [u64; 2],
        task_state: @[u8; 104],
        stacks: @mutable [|static_interrupt|::StaticInterruptStack],
        arrivals: @[|static_interrupt|::StaticInterruptArrival],
        context: @InterruptContext
    ) -> bool
    {caller_reach}
    invokes |static_interrupt|::StaticInterruptTableValidation<InterruptTable, valid_table>
    invokes |static_interrupt|::StaticInterruptWork<InterruptContext>
    crashes? Trap
    terminates?
    ensures result == false;
}}
public CheckedRegistrar satisfies Registrar {{
    machine install<
        const Fatal: FatalVector::enter,
        const Timer: TimerVector::enter
    >(
        table: @mutable InterruptTable,
        gdt: @mutable [u64; 2],
        task_state: @[u8; 104],
        stacks: @mutable [|static_interrupt|::StaticInterruptStack],
        arrivals: @[|static_interrupt|::StaticInterruptArrival],
        context: @InterruptContext
    ) -> bool
    {caller_reach}
    invokes |static_interrupt|::StaticInterruptTableValidation<InterruptTable, valid_table>
    invokes |static_interrupt|::StaticInterruptWork<InterruptContext>
    crashes? Trap
    terminates?
    ensures result == false
    {{
        |static_interrupt|::X86StaticInterruptScope::run::<
            Registrar::install<Fatal, Timer>,
            TimerSlot,
            InterruptTable,
            InterruptContext,
            valid_table,
            Validator::validate,
            Work::run,
            Ack::complete,
            2
        >(table, gdt, task_state, stacks, arrivals, context)
    }}
}}
machine main(
    table: @mutable InterruptTable,
    gdt: @mutable [u64; 2],
    task_state: @[u8; 104],
    stacks: @mutable [|static_interrupt|::StaticInterruptStack],
    arrivals: @[|static_interrupt|::StaticInterruptArrival],
    context: @InterruptContext
) -> bool
{caller_reach} + Registrar
invokes Registrar
invokes |static_interrupt|::StaticInterruptTableValidation<InterruptTable, valid_table>
invokes |static_interrupt|::StaticInterruptWork<InterruptContext>
crashes? Trap
terminates?
{{
    Registrar::install::<FatalHandler::enter, TimerHandler::enter>(
        table, gdt, task_state, stacks, arrivals, context
    )
}}
"#
        )
    };

    let lower_and_judge = |text: &str| {
        let program = frontier_with_core(text, "", DependencyScope::Product, &core);
        let slot = program
            .traits
            .iter()
            .find(|(_, t)| program.symbols.name(t.symbol) == "Registrar")
            .unwrap()
            .1
            .symbol;
        let provider = program
            .conformances
            .iter()
            .find(|(_, c)| program.symbols.name(c.symbol) == "CheckedRegistrar")
            .unwrap()
            .1
            .symbol;
        let prepared = crate::preparation::prepare_typed_trees(
            program,
            &[],
            &[crate::preparation::SelectedDeclaration::Provider(
                crate::preparation::SelectedProvider {
                    declaration: provider,
                    application: None,
                },
            )],
        )
        .expect("fixture must prepare");
        let entry = symbol(prepared.trees(), "main");
        let lowered = crate::lowering::prepare_compilation(
            &prepared,
            crate::lowering::Compilation {
                calling: None,
                providers: None,
                declaration_metadata: &[],
                entries: &[entry],
                subjects: &[],
                purpose: DependencyScope::Product,
                selected: &[],
                bindings: &[],
                supplies: &[crate::lowering::Supply { slot, provider }],
            },
            terminal_codec::TerminalPublication::Portable,
        )
        .expect("fixture must lower");
        crate::judge_compilation(lowered.program)
    };

    let canonical_ic = terminal_psi::core_marker_service_application("InterruptControl");
    let installer_has_ic =
        |verdicts: &[Result<RouteVerdict, crate::CompilationRefusal>]| -> Option<bool> {
            for verdict in verdicts {
                let Ok(RouteVerdict::Accepted(accepted)) = verdict else {
                    continue;
                };
                let module = &accepted.elaboration().module;
                let Some(installer) = module.interfaces.boundary_machines.iter().find(|b| {
                    b.declaration.as_ref().is_some_and(|d| {
                        d.execution == CheckedBoundaryExecution::StaticInterruptInstall
                    })
                }) else {
                    continue;
                };
                let ic_id = module
                    .interfaces
                    .services
                    .iter()
                    .find(|svc| module.identities.text(svc.identity) == Some(canonical_ic.as_str()))
                    .map(|svc| svc.id);
                return Some(
                    ic_id.is_some_and(|id| installer.published_service_ceiling.contains(&id)),
                );
            }
            None
        };

    // Positive 1: Work reaches InterruptControl -> propagated onto X86StaticInterruptScope::run.
    let unmasking = make_source(
        "reaches |assembly|::MachineControl + |assembly|::PortIo + |assembly|::InterruptControl",
        "sti; hlt;",
        "reaches |assembly|::MachineControl + |assembly|::PortIo + |assembly|::InterruptControl",
    );
    let unmasking_verdicts = lower_and_judge(&unmasking);
    assert!(
        unmasking_verdicts
            .iter()
            .all(|v| matches!(v, Ok(RouteVerdict::Accepted(_)))),
        "unmasking Work with InterruptControl authority must accept: {unmasking_verdicts:?}"
    );
    assert_eq!(
        installer_has_ic(&unmasking_verdicts),
        Some(true),
        "X86StaticInterruptScope::run must receive propagated InterruptControl from Work"
    );

    // Positive 2: Masked Work adds no InterruptControl requirement to X86StaticInterruptScope::run.
    let masked = make_source(
        "reaches |assembly|::MachineControl + |assembly|::PortIo",
        "hlt;",
        "reaches |assembly|::MachineControl + |assembly|::PortIo",
    );
    let masked_verdicts = lower_and_judge(&masked);
    assert!(
        masked_verdicts
            .iter()
            .all(|v| matches!(v, Ok(RouteVerdict::Accepted(_)))),
        "masked Work without InterruptControl must accept: {masked_verdicts:?}"
    );
    assert_eq!(
        installer_has_ic(&masked_verdicts),
        Some(false),
        "masked Work must not add InterruptControl to X86StaticInterruptScope::run"
    );

    // Negative twin: unmasking Work called from an installer lacking InterruptControl
    // must be rejected by Stage 06 reach ceiling checks.
    let missing_caller_ic = make_source(
        "reaches |assembly|::MachineControl + |assembly|::PortIo + |assembly|::InterruptControl",
        "sti; hlt;",
        "reaches |assembly|::MachineControl + |assembly|::PortIo",
    );
    let missing_verdicts = lower_and_judge(&missing_caller_ic);
    assert!(
        missing_verdicts.iter().any(|v| matches!(
            v,
            Ok(RouteVerdict::Rejected { exceeded, .. }) if !exceeded.is_empty()
        )),
        "caller omitting InterruptControl when Work enables interrupts must reject: {missing_verdicts:?}"
    );
}

#[test]
fn arrival_frame_view_and_checked_iretq_require_linear_acknowledgement_discharge() {
    use crate::RouteVerdict;
    use crate::tests::build_purpose::symbol;
    use terminal_psi::CheckedBoundaryExecution;

    macro_rules! core {
        ($file:literal) => {
            (
                $file,
                "",
                include_str!(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/../../../../../../../source/library/core/",
                    $file
                )),
            )
        };
    }
    let core = [
        core!("memory/access.omg"),
        core!("proof/algebra.omg"),
        core!("hardware/assembly.omg"),
        core!("hardware/assembly_model.omg"),
        core!("memory/content.omg"),
        core!("types/conversion.omg"),
        core!("hardware/device.omg"),
        core!("memory/extent.omg"),
        core!("hardware/interrupt.omg"),
        core!("memory/layout.omg"),
        core!("math/nat.omg"),
        core!("types/never.omg"),
        core!("types/option.omg"),
        core!("types/reflect.omg"),
        core!("memory/representation.omg"),
        core!("memory/run.omg"),
        core!("hardware/static_interrupt.omg"),
    ];
    let make_source = |discharge_line: &str| {
        format!(
            r#"use {{omega}}/language/core/hardware/assembly.omg;
use {{omega}}/language/core/hardware/interrupt.omg;
use {{omega}}/language/core/hardware/static_interrupt.omg;

public PicTimerAcknowledgement satisfies |interrupt|::InterruptAcknowledgementCompletion {{
    asm machine complete(
        acknowledgement: |interrupt|::InterruptAcknowledgement in |interrupt|::InterruptAcknowledgement::Pending
    )
    reaches |assembly|::PortIo
    {{
        out 0x20, 0x20;
        ret;
    }}
}}

machine handler(
    acknowledgement: |interrupt|::InterruptAcknowledgement in |interrupt|::InterruptAcknowledgement::Pending
)
reaches |assembly|::MachineControl + |assembly|::PortIo + |assembly|::InterruptControl
{{
    let arrival: @[u64; 21] =
        |static_interrupt|::view_static_interrupt_arrival_frame(@acknowledgement);
    let regs: [u64; 15] = [
        arrival[0], arrival[1], arrival[2], arrival[3], arrival[4],
        arrival[5], arrival[6], arrival[7], arrival[8], arrival[9],
        arrival[10], arrival[11], arrival[12], arrival[13], arrival[14]
    ];
    let rip: u64 = arrival[16];
    let rsp: u64 = arrival[19];
    {discharge_line}
    transition rip <= 140737488355327u64 && rsp <= 140737488355327u64 {{
        true -> resume(rip, rsp, @regs),
        _ -> fallback(@regs)
    }}

    machine resume(rip: u64, rsp: u64, regs: @[u64; 15])
    requires rip <= 140737488355327u64 && rsp <= 140737488355327u64
    reaches |assembly|::MachineControl + |assembly|::InterruptControl
    {{
        restore(rip, rsp, regs);
        asm machine restore(instruction: u64, stack: u64, values: @[u64; 15])
        requires instruction <= 140737488355327u64 && stack <= 140737488355327u64
        reaches |assembly|::MachineControl + |assembly|::InterruptControl
        ensures false {{
            iretq instruction, 27u64, 514u64, stack, 35u64, @values;
        }}
    }}

    machine fallback(regs: @[u64; 15])
    reaches |assembly|::MachineControl + |assembly|::InterruptControl
    {{
        restore(regs);
        asm machine restore(values: @[u64; 15])
        reaches |assembly|::MachineControl + |assembly|::InterruptControl
        ensures false {{
            iretq 4096u64, 27u64, 514u64, 65536u64, 35u64, @values;
        }}
    }}
}}
"#
        )
    };

    let judge = |source: &str| {
        let program = frontier_with_core(source, "", DependencyScope::Product, &core);
        let prepared = crate::preparation::prepare_typed_trees(program, &[], &[])
            .expect("fixture must prepare");
        let entry = symbol(prepared.trees(), "handler");
        let lowered = crate::lowering::prepare_compilation(
            &prepared,
            crate::lowering::Compilation {
                calling: None,
                providers: None,
                declaration_metadata: &[],
                entries: &[entry],
                subjects: &[],
                purpose: DependencyScope::Product,
                selected: &[],
                bindings: &[],
                supplies: &[],
            },
            terminal_codec::TerminalPublication::Portable,
        )
        .expect("fixture must lower");
        crate::judge_compilation(lowered.program)
    };

    // Positive: reads `view_static_interrupt_arrival_frame(@acknowledgement)`,
    // discharges linear `acknowledgement` via `complete_installed_interrupt`,
    // then exits via `iretq`.
    let positive_source = make_source(
        "|static_interrupt|::complete_installed_interrupt::<PicTimerAcknowledgement::complete>(acknowledgement);",
    );
    let positive_verdicts = judge(&positive_source);
    assert!(
        positive_verdicts
            .iter()
            .all(|v| matches!(v, Ok(RouteVerdict::Accepted(_)))),
        "handler reading arrival frame, completing acknowledgement, and exiting via iretq must accept: {positive_verdicts:?}"
    );
    let has_arrival_frame_execution = positive_verdicts.iter().any(|v| {
        let Ok(RouteVerdict::Accepted(accepted)) = v else {
            return false;
        };
        accepted
            .elaboration()
            .module
            .interfaces
            .boundary_machines
            .iter()
            .any(|b| {
                b.declaration.as_ref().is_some_and(|d| {
                    d.execution == CheckedBoundaryExecution::StaticInterruptArrivalFrame
                })
            })
    });
    assert!(
        has_arrival_frame_execution,
        "checked module must retain CheckedBoundaryExecution::StaticInterruptArrivalFrame"
    );

    // Negative twin: skips `complete_installed_interrupt` so linear
    // `InterruptAcknowledgement in Pending` is still live at `iretq`.
    let negative_source = make_source("");
    let negative_verdicts = judge(&negative_source);
    assert!(
        negative_verdicts
            .iter()
            .any(|v| !matches!(v, Ok(RouteVerdict::Accepted(_)))),
        "iretq with live undischarged InterruptAcknowledgement must be rejected: {negative_verdicts:?}"
    );
}

#[test]
fn installed_interrupt_work_with_lifetime_qualified_state_checks_and_rejects_mismatch() {
    use crate::RouteVerdict;
    use crate::tests::build_purpose::symbol;

    macro_rules! core {
        ($file:literal) => {
            (
                $file,
                "",
                include_str!(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/../../../../../../../source/library/core/",
                    $file
                )),
            )
        };
    }

    let core = [
        core!("memory/access.omg"),
        core!("proof/algebra.omg"),
        core!("hardware/assembly.omg"),
        core!("hardware/assembly_model.omg"),
        core!("memory/content.omg"),
        core!("types/conversion.omg"),
        core!("hardware/device.omg"),
        core!("memory/extent.omg"),
        core!("hardware/interrupt.omg"),
        core!("memory/layout.omg"),
        core!("math/nat.omg"),
        core!("types/never.omg"),
        core!("types/option.omg"),
        core!("types/reflect.omg"),
        core!("memory/representation.omg"),
        core!("memory/run.omg"),
        core!("hardware/static_interrupt.omg"),
    ];

    let source = r#"use {omega}/language/core/hardware/assembly.omg;
use {omega}/language/core/hardware/interrupt.omg;
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/never.omg;
use {omega}/language/core/hardware/static_interrupt.omg;
use {omega}/language/core/types/reflect.omg as reflect;

public data InterruptContext { value: u64; }
public data WorkState<'ram> { ram: @'ram mutable u64; }
public boundary trait FatalVector {
    machine enter(context: @InterruptContext) reaches none crashes? Abort ensures false;
}
public boundary trait TimerVector {
    machine enter(
        acknowledgement: |interrupt|::InterruptAcknowledgement in |interrupt|::InterruptAcknowledgement::Pending
    )
    reaches |assembly|::MachineControl + |assembly|::PortIo
    crashes? Trap;
}
FatalHandler satisfies FatalVector {
    machine enter(context: @InterruptContext) reaches none crashes? Abort ensures false {
        crash Abort;
    }
}
TimerHandler satisfies TimerVector {
    machine enter(
        acknowledgement: |interrupt|::InterruptAcknowledgement in |interrupt|::InterruptAcknowledgement::Pending
    )
    reaches |assembly|::MachineControl + |assembly|::PortIo
    crashes? Trap
    {
        |static_interrupt|::complete_installed_interrupt::<Ack::complete>(acknowledgement);
    }
}
Ack satisfies |interrupt|::InterruptAcknowledgementCompletion {
    asm machine complete(
        acknowledgement: |interrupt|::InterruptAcknowledgement in |interrupt|::InterruptAcknowledgement::Pending
    )
    reaches |assembly|::PortIo
    {
        out 0x20, 0x20;
        ret;
    }
}
public data InterruptTable { value: u64; }
TableLayout satisfies |layout|::FixedLayout<InterruptTable> {
    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan
    reaches none
    {
        mutable entries: [|layout|::FieldEntry; 64];
        entries[0] = |layout|::FieldEntry { key: schema.fields[0].key, representation: |layout|::FieldPlan::At { offset: 0 } };
        let base: |layout|::LayoutPlan = |layout|::LayoutPlan {
            entries: entries, entry_count: 1, size_fixed: 16, size_is_dynamic: false, align: 8
        };
        |layout|::layout_plan_place_private::<TimerSlot>(base, 8)
    }
}
TimerSlot satisfies |layout|::PrivateCallbackSlot<InterruptTable, TableLayout, |reflect|::callable(TimerVector::enter)> {}
public machine valid_table(accepted: bool, table: @InterruptTable) -> bool reaches none {
    !accepted || table.value == 1u64
}
Validator satisfies |static_interrupt|::StaticInterruptTableValidation<InterruptTable, valid_table> {
    machine validate(table: @InterruptTable) -> bool reaches none ensures valid_table(result, table) {
        transition table.value == 1u64 {
            true -> true,
            false -> false
        }
    }
}
machine loop_forever<'ram>(state: @mutable WorkState<'ram>) -> |never|::Never reaches none crashes? Trap terminates? {
    $state.ram = $state.ram +% 1u64;
    loop_forever(state)
}
Work<'ram> satisfies |static_interrupt|::StaticInterruptWorkWithState<InterruptContext, WorkState<'ram>> {
    machine run(context: @InterruptContext, state: @mutable WorkState<'ram>) -> |never|::Never
    reaches none
    crashes? Trap
    terminates?
    {
        let _c: u64 = context.value;
        loop_forever(state)
    }
}
public boundary trait Registrar {
    machine install<'ram,
        const Fatal: FatalVector::enter,
        const Timer: TimerVector::enter
    >(
        table: @mutable InterruptTable,
        gdt: @mutable [u64; 2],
        task_state: @[u8; 104],
        stacks: @mutable [|static_interrupt|::StaticInterruptStack],
        arrivals: @[|static_interrupt|::StaticInterruptArrival],
        context: @InterruptContext,
        work_state: @mutable WorkState<'ram>
    ) -> bool
    reaches |assembly|::MachineControl + |assembly|::PortIo
    invokes |static_interrupt|::StaticInterruptTableValidation<InterruptTable, valid_table>
    invokes |static_interrupt|::StaticInterruptWorkWithState<InterruptContext, WorkState<'ram>>
    crashes? Trap
    terminates?
    ensures result == false;
}
public CheckedRegistrar satisfies Registrar {
    machine install<'ram,
        const Fatal: FatalVector::enter,
        const Timer: TimerVector::enter
    >(
        table: @mutable InterruptTable,
        gdt: @mutable [u64; 2],
        task_state: @[u8; 104],
        stacks: @mutable [|static_interrupt|::StaticInterruptStack],
        arrivals: @[|static_interrupt|::StaticInterruptArrival],
        context: @InterruptContext,
        work_state: @mutable WorkState<'ram>
    ) -> bool
    reaches |assembly|::MachineControl + |assembly|::PortIo
    invokes |static_interrupt|::StaticInterruptTableValidation<InterruptTable, valid_table>
    invokes |static_interrupt|::StaticInterruptWorkWithState<InterruptContext, WorkState<'ram>>
    crashes? Trap
    terminates?
    ensures result == false
    {
        |static_interrupt|::X86StaticInterruptScope::run_with_state::<
            Registrar::install<Fatal, Timer>,
            TimerSlot,
            InterruptTable,
            InterruptContext,
            WorkState<'ram>,
            valid_table,
            Validator::validate,
            Work::<'ram>::run,
            Ack::complete,
            2
        >(table, gdt, task_state, stacks, arrivals, context, work_state)
    }
}
machine main<'ram>(
    table: @mutable InterruptTable,
    gdt: @mutable [u64; 2],
    task_state: @[u8; 104],
    stacks: @mutable [|static_interrupt|::StaticInterruptStack],
    arrivals: @[|static_interrupt|::StaticInterruptArrival],
    context: @InterruptContext,
    work_state: @mutable WorkState<'ram>
) -> bool
reaches |assembly|::MachineControl + |assembly|::PortIo + Registrar
invokes Registrar
invokes |static_interrupt|::StaticInterruptTableValidation<InterruptTable, valid_table>
invokes |static_interrupt|::StaticInterruptWorkWithState<InterruptContext, WorkState<'ram>>
crashes? Trap
terminates?
{
    Registrar::install::<FatalHandler::enter, TimerHandler::enter>(
        table, gdt, task_state, stacks, arrivals, context, work_state
    )
}
"#;

    let program = frontier_with_core(source, "", DependencyScope::Product, &core);
    let slot = program
        .traits
        .iter()
        .find(|(_, t)| program.symbols.name(t.symbol) == "Registrar")
        .unwrap()
        .1
        .symbol;
    let provider = program
        .conformances
        .iter()
        .find(|(_, c)| program.symbols.name(c.symbol) == "CheckedRegistrar")
        .unwrap()
        .1
        .symbol;
    let prepared = crate::preparation::prepare_typed_trees(
        program,
        &[],
        &[crate::preparation::SelectedDeclaration::Provider(
            crate::preparation::SelectedProvider {
                declaration: provider,
                application: None,
            },
        )],
    )
    .expect("lifetime-qualified static interrupt fixture must prepare");
    let entry = symbol(prepared.trees(), "main");
    let lowered = crate::lowering::prepare_compilation(
        &prepared,
        crate::lowering::Compilation {
            calling: None,
            providers: None,
            declaration_metadata: &[],
            entries: &[entry],
            subjects: &[],
            purpose: DependencyScope::Product,
            selected: &[],
            bindings: &[],
            supplies: &[crate::lowering::Supply { slot, provider }],
        },
        terminal_codec::TerminalPublication::Portable,
    )
    .expect("lifetime-qualified static interrupt fixture must lower");
    let verdicts = crate::judge_compilation(lowered.program);
    assert!(
        verdicts
            .iter()
            .all(|v| matches!(v, Ok(RouteVerdict::Accepted(_)))),
        "installed interrupt with lifetime-qualified WorkState<'ram> and Work::<'ram>::run must accept: {verdicts:?}"
    );

    // Negative twin: supplying Work::<'other>::run for WorkState<'ram> must be refused.
    let mismatch = source
        .replace("machine install<'ram,", "machine install<'ram, 'other,")
        .replace("Work::<'ram>::run", "Work::<'other>::run");
    let bad_program = frontier_with_core(&mismatch, "", DependencyScope::Product, &core);
    let bad_provider = bad_program
        .conformances
        .iter()
        .find(|(_, c)| bad_program.symbols.name(c.symbol) == "CheckedRegistrar")
        .unwrap()
        .1
        .symbol;
    assert!(
        crate::preparation::prepare_typed_trees(
            bad_program,
            &[],
            &[crate::preparation::SelectedDeclaration::Provider(
                crate::preparation::SelectedProvider {
                    declaration: bad_provider,
                    application: None,
                },
            )],
        )
        .is_err(),
        "mismatched callback lifetime on X86StaticInterruptScope::run_with_state must be refused"
    );

    // Negative twin: canonicalizing captured lifetimes must not conflate
    // distinct lifetime-bearing state types in `invokes` ceilings.
    let wrong_service_state = source
        .replacen(
            "public data WorkState<'ram> {",
            "public data OtherState<'ram> {\n    counter: @'ram mutable u64;\n}\n\npublic data WorkState<'ram> {",
            1,
        )
        .replace(
            "invokes |static_interrupt|::StaticInterruptWorkWithState<InterruptContext, WorkState<'ram>>\ncrashes? Trap\nterminates?\n{",
            "invokes |static_interrupt|::StaticInterruptWorkWithState<InterruptContext, OtherState<'ram>>\ncrashes? Trap\nterminates?\n{",
        );
    let wrong_program =
        frontier_with_core(&wrong_service_state, "", DependencyScope::Product, &core);
    let wrong_slot = wrong_program
        .traits
        .iter()
        .find(|(_, t)| wrong_program.symbols.name(t.symbol) == "Registrar")
        .unwrap()
        .1
        .symbol;
    let wrong_provider = wrong_program
        .conformances
        .iter()
        .find(|(_, c)| wrong_program.symbols.name(c.symbol) == "CheckedRegistrar")
        .unwrap()
        .1
        .symbol;
    let wrong_entry = wrong_program
        .machines
        .iter()
        .find(|(_, m)| wrong_program.symbols.name(m.symbol) == "main")
        .unwrap()
        .1
        .symbol;
    let wrong_prepared = crate::preparation::prepare_typed_trees(
        wrong_program,
        &[],
        &[crate::preparation::SelectedDeclaration::Provider(
            crate::preparation::SelectedProvider {
                declaration: wrong_provider,
                application: None,
            },
        )],
    )
    .expect("wrong-service-state twin must prepare");
    let wrong_lowered = crate::lowering::prepare_compilation(
        &wrong_prepared,
        crate::lowering::Compilation {
            calling: None,
            providers: None,
            declaration_metadata: &[],
            entries: &[wrong_entry],
            subjects: &[],
            purpose: DependencyScope::Product,
            selected: &[],
            bindings: &[],
            supplies: &[crate::lowering::Supply {
                slot: wrong_slot,
                provider: wrong_provider,
            }],
        },
        terminal_codec::TerminalPublication::Portable,
    )
    .expect("wrong-service-state twin must lower");
    let wrong_verdicts = crate::judge_compilation(wrong_lowered.program);
    assert!(
        wrong_verdicts.iter().any(|verdict| matches!(
            verdict,
            Ok(RouteVerdict::Rejected { exceeded, .. })
                if exceeded
                    .iter()
                    .any(|item| item.axis == crate::effects::ceilings::Axis::Entries)
        )),
        "distinct lifetime-bearing service state type must still be rejected by invokes ceiling: {wrong_verdicts:?}"
    );
}
