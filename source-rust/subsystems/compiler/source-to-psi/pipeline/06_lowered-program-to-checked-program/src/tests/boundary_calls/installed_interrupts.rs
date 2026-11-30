//! Read the source enrollment before an installation gains native admission.
use super::super::build_purpose::frontier_with_core;
use crate::source_state::expression::ExpressionNode;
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
                    "/../../../../../../source/library/core/",
                    $file
                )),
            )
        };
    }
    let core = [
        core!("access/access.omg"),
        core!("algebra.omg"),
        core!("assembly.omg"),
        core!("content.omg"),
        core!("conversion.omg"),
        core!("device.omg"),
        core!("extent.omg"),
        core!("interrupt.omg"),
        core!("layout.omg"),
        core!("nat.omg"),
        core!("never.omg"),
        core!("option.omg"),
        core!("reflect/reflect.omg"),
        core!("representation.omg"),
        core!("run.omg"),
        core!("static_interrupt.omg"),
    ];
    let prepare = |source: &str| {
        let program = frontier_with_core(source, "", DependencyScope::Product, &core);
        crate::preparation::prepare_typed_trees(program, &[], &[]).unwrap()
    };
    let source = include_str!("installed_interrupts.omg");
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
                    "/../../../../../../source/library/core/",
                    $file
                )),
            )
        };
    }
    let core = [
        core!("access/access.omg"),
        core!("algebra.omg"),
        core!("assembly.omg"),
        core!("content.omg"),
        core!("conversion.omg"),
        core!("device.omg"),
        core!("extent.omg"),
        core!("interrupt.omg"),
        core!("layout.omg"),
        core!("nat.omg"),
        core!("never.omg"),
        core!("option.omg"),
        core!("reflect/reflect.omg"),
        core!("representation.omg"),
        core!("run.omg"),
        core!("static_interrupt.omg"),
    ];
    let source = r#"use {omega}/language/core/static_interrupt.omg;
use {omega}/language/core/interrupt.omg;
use {omega}/language/core/layout.omg;

data First { lock: AtomicU32; }
data Second { lock: AtomicU32; }

boundary trait Timer { machine tick() reaches none crashes none; }
machine tick_a() satisfies Timer::tick {}
machine tick_b() satisfies Timer::tick {}
boundary trait Registrar<Context> {
    machine register<const Enter: Timer::tick>(table: @mutable InterruptTable) reaches none crashes none;
}

data InterruptTable { value: u64; }
TableLayout satisfies |layout|::FixedLayout<InterruptTable> {
    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan
    reaches none terminates
    {
        let mutable entries: [|layout|::FieldEntry; 64];
        entries[0] = |layout|::FieldEntry { key: schema.fields[0].key, representation: |layout|::FieldPlan::At { offset: 0 } };
        let base: |layout|::LayoutPlan = |layout|::LayoutPlan {
            entries: entries, entry_count: 1, size_fixed: 16, size_is_dynamic: false, align: 8
        };
        |layout|::layout_plan_place_private::<TimerSlot>(base, 8)
    }
}
TimerSlot satisfies |layout|::PrivateCallbackSlot<InterruptTable, TableLayout, Timer::tick> {}

machine valid_table(accepted: bool, table: @InterruptTable) -> bool reaches none terminates { accepted }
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
Ack satisfies |interrupt|::InterruptAcknowledgementCompletion {
    machine complete() {}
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
                    "/../../../../../../source/library/core/",
                    $file
                )),
            )
        };
    }
    let core = [
        core!("access/access.omg"),
        core!("algebra.omg"),
        core!("assembly.omg"),
        core!("content.omg"),
        core!("conversion.omg"),
        core!("device.omg"),
        core!("extent.omg"),
        core!("interrupt.omg"),
        core!("layout.omg"),
        core!("nat.omg"),
        core!("never.omg"),
        core!("option.omg"),
        core!("reflect/reflect.omg"),
        core!("representation.omg"),
        core!("run.omg"),
        core!("static_interrupt.omg"),
    ];
    let source = r#"
use {omega}/language/core/assembly.omg;
use {omega}/language/core/never.omg;
use {omega}/language/core/static_interrupt.omg;

data Ctx {}
machine spin() -> |never|::Never { spin() }
machine enable_via_helper() reaches |assembly|::InterruptControl { asm { sti; } }

MaskedWork satisfies |static_interrupt|::StaticInterruptWork<Ctx> {
    machine run(context: @Ctx) -> |never|::Never
    reaches none
    crashes Trap {
        spin()
    }
}

EnablingWork satisfies |static_interrupt|::StaticInterruptWork<Ctx> {
    machine run(context: @Ctx) -> |never|::Never
    reaches |assembly|::InterruptControl
    crashes Trap {
        enable_via_helper();
        spin()
    }
}

machine main(ctx: @Ctx) -> |never|::Never
reaches |assembly|::InterruptControl
crashes Trap {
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
