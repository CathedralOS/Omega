//! Stage 05 must read a field from the record the source names, through the
//! exact path written, and must dispose of an owned receiver only after the
//! read, with the cleanup its type selects. When a `match` chooses the
//! record, the read must take the record the chosen arm hands the join. The
//! tests write small programs, read the operations and edges stage 05
//! produced, and change one input at a time.
//!
//! The spec rules: a field read names its receiver and field
//! (`wiki/spec/language/expressions.md`); a value-position `match` has the
//! one type of its arms and evaluates only the arm that matches
//! (`expressions.md`, "Evaluation schedule"); a record `dropped by` a
//! machine is disposed of by that machine (`wiki/spec/language/ownership.md`).

#[path = "../../../../03_check/06_lowered-program-to-checked-program/tests/support/source_handoff.rs"]
mod program;

use program::{Lowered, Program, returned, scalar};
use semantic_vocabulary::PlaceId;
use terminal_psi::{
    Operation, OperationKind, StructuralPathSegment, TerminalAffineCleanupAction,
    TerminalIdentityIndex, TerminalMachine, Terminator,
};

#[test]
fn nested_byte_reads_measure_the_outer_view_before_the_byte_descriptor() {
    let source = r"
        data Receiver<'a> { arguments: @'a[@'a[u8]]; }
        machine first(receiver: @Receiver) -> bool {
            receiver.arguments.length > 0 &&
            receiver.arguments[0].length > 0 &&
            receiver.arguments[0][0] == 45u8
        }";
    Program::of(source).judged(|_| {}).accepted();

    // Measuring a descriptor does not prove that an element exists.
    for guard in [
        "receiver.arguments.length > 0 &&",
        "receiver.arguments[0].length > 0 &&",
    ] {
        let unguarded = source.replace(guard, "");
        Program::of(&unguarded).judged(|_| {}).rejected();
    }
}

#[test]
fn byte_equality_measures_the_selected_element_of_each_view() {
    Program::of(
        "machine equal(args: @[@[u8]], index: u64) -> bool {
            index < args.length && args[index] == args[0]
        }",
    )
    .judged(|_| {})
    .accepted();
}

/// The read `machine` returns, as `(place, path)`.
fn returned_read(machine: &TerminalMachine) -> (PlaceId, Vec<StructuralPathSegment>) {
    let value = returned(machine);
    let read = machine
        .operations()
        .find(|operation| operation.result.scalar_ref().map(|result| result.id) == Some(value))
        .expect("the returned value is computed");
    let OperationKind::PrimitiveScalarRead { source, path } = &read.kind else {
        panic!("the machine returns a field read: {read:?}")
    };
    (*source, path.clone())
}

/// The identity of the field a path segment names, by its declared name.
fn field_named(lowered: &Lowered<'_>, name: &str) -> TerminalIdentityIndex {
    let module = &lowered.elaboration.module;
    let found: Vec<_> = module
        .types
        .structural_types
        .iter()
        .flat_map(|declared| match &declared.shape {
            terminal_psi::StructuralTypeShape::Record { fields, .. } => fields.clone(),
            _ => Vec::new(),
        })
        .filter(|field| module.identities.text(field.identity) == Some(name))
        .map(|field| field.identity)
        .collect();
    let [field] = found[..] else {
        panic!("one field `{name}`: {found:?}")
    };
    field
}

fn return_cleanup(machine: &TerminalMachine) -> &[TerminalAffineCleanupAction] {
    let found: Vec<_> = machine
        .blocks
        .iter()
        .filter_map(|block| match &block.terminator {
            Terminator::Return {
                cleanup_actions, ..
            } => Some(cleanup_actions.as_slice()),
            _ => None,
        })
        .collect();
    let [cleanup] = found[..] else {
        panic!("one return")
    };
    cleanup
}

#[test]
fn a_closed_package_keeps_its_hidden_argument_in_a_nested_uniform_field() {
    let program = Program::of(
        "data Claim<T> [linear] { provider: u64; }
         data Returned<some S> [linear] { custody: Claim<S>; }
         machine handoff(value: Returned) -> Returned { move value }",
    );
    let lowered = program.lower();
    let module = &lowered.elaboration.module;
    let parameter = &lowered.machine("handoff").contract.structural_parameters[0];
    let package = module.structural_type(parameter.structural_type).unwrap();
    let custody = package.shape.fields().next().unwrap();
    assert_eq!(module.identities.text(custody.identity), Some("custody"));
    let carrier = module
        .structural_type(custody.field_type.as_structural().unwrap())
        .unwrap();
    let provider = carrier.shape.fields().next().unwrap();
    assert_eq!(module.identities.text(provider.identity), Some("provider"));
    let u64_type =
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
            .unwrap();
    assert_eq!(
        provider
            .field_type
            .as_scalar()
            .and_then(|field| field.as_integer()),
        Some(u64_type)
    );
}

#[test]
fn a_package_stores_two_references_to_each_chosen_witness() {
    let source = r"
data File { byte: u8; }
data Socket { port: u64; byte: u8; }
data Pair<'a, some S> { slots: [@'a S; 2]; }
machine main() {
    let file: File = File { byte: 17u8 };
    let socket: Socket = Socket { port: 80u64, byte: 42u8 };
    let file_slots: [@File; 2] = [@file, @file];
    let socket_slots: [@Socket; 2] = [@socket, @socket];
    let first: Pair = Pair { slots: file_slots };
    let second: Pair = Pair { slots: socket_slots };
}";
    let program = Program::of(source);
    let module = &program.elaboration().module;
    let mut choices = Vec::new();
    for site in &module.execution.packages.sites {
        if let terminal_psi::TerminalPackageEvent::Construct { witnesses } = &site.event {
            let [witness] = witnesses.as_slice() else {
                panic!("each constructor chooses one type")
            };
            choices.push(*witness);
        }
    }
    assert_eq!(choices.len(), 2);
    assert_ne!(choices[0], choices[1]);
}

#[test]
fn returning_a_complete_package_retains_the_input_behind_each_hidden_reference() {
    let source = r"
data File { byte: u8; }
data Pair<'a, some S> { slots: [@'a S; 2]; }
machine pair<'a>(first: @'a File, second: @'a File) -> Pair<'a> {
    let slots: [@'a File; 2] = [first, second];
    Pair { slots: slots }
}
machine main() {
    let left: File = File { byte: 17u8 };
    let right: File = File { byte: 42u8 };
    let result: Pair = pair(@left, @right);
}";
    let program = Program::of(source);
    let machine = program.machine("pair");
    let result = machine.result.structural().unwrap();
    assert_eq!(result.reference_sources.len(), 2);
    for (index, reference) in result.reference_sources.iter().enumerate() {
        assert_eq!(
            reference.path.last(),
            Some(&StructuralPathSegment::FixedIndex(index as u64))
        );
        let [source] = reference.sources.as_slice() else {
            panic!("each slot has one lender")
        };
        assert_eq!(
            source.parameter().unwrap().place,
            machine.structural_parameters[index].place
        );
    }
    program.judged(|_| {}).accepted();
    let crossed = program.judged_in("pair", |machine| {
        let other = machine.structural_parameters[1].place;
        let terminal_psi::TerminalMachineResult::Structural(result) = &mut machine.contract.result
        else {
            unreachable!()
        };
        let terminal_psi::StructuralReferenceOrigin::Parameter(source) =
            &mut result.reference_sources[0].sources[0]
        else {
            unreachable!()
        };
        source.place = other;
    });
    match crossed {
        program::Verdict::Refused(refusal) | program::Verdict::Unserved(refusal) => assert!(
            refusal.detail.contains("actual returned backing")
                || refusal
                    .detail
                    .contains("returned reference header differs from its actual body origins"),
            "{refusal:?}",
        ),
        other => panic!("the changed header must identify the actual lender: {other:?}"),
    }

    let local = source
        .replace(
            "let slots:",
            "let local: File = File { byte: 99u8 }; let slots:",
        )
        .replace("[first, second]", "[@local, second]");
    let refusal = Program::try_of(&[("product/main.omg", &local)])
        .err()
        .expect("a helper cannot return its own local");
    assert!(refusal.message.contains("local") || refusal.message.contains("temporary"));
}

#[test]
fn forwarding_a_complete_package_substitutes_each_callee_lender_at_the_call() {
    let program = Program::of(
        r"
data File { byte: u8; }
data Pair<'a, some S> { slots: [@'a S; 2]; }
machine pair<'a>(first: @'a File, second: @'a File) -> Pair<'a> {
    let slots: [@'a File; 2] = [first, second];
    Pair { slots: slots }
}
machine relay<'a>(right: @'a File, left: @'a File) -> Pair<'a> { pair(left, right) }
machine main() {
    let left: File = File { byte: 17u8 };
    let right: File = File { byte: 42u8 };
    let result: Pair = relay(@right, @left);
}",
    );
    let relay = program.machine("relay");
    let fields = &relay.result.structural().unwrap().reference_sources;
    assert_eq!(fields.len(), 2);
    for (field, parameter) in fields.iter().zip(relay.structural_parameters.iter().rev()) {
        let [source] = field.sources.as_slice() else {
            panic!("one forwarded lender per slot")
        };
        assert_eq!(source.parameter().unwrap().place, parameter.place);
    }
    program.judged(|_| {}).accepted();
}

#[test]
fn forwarding_a_call_result_keeps_every_alternative_lender() {
    let program = Program::of(
        r"
data File { byte: u8; }
data Socket { port: u64; }
data Pair<'a, some S> { state: @'a S; }
machine choose<'a>(flag: bool, file: @'a File, socket: @'a Socket) -> Pair<'a> {
    match flag { true -> Pair { state: file }, false -> Pair { state: socket }, }
}
machine relay<'a>(socket: @'a Socket, file: @'a File, flag: bool) -> Pair<'a> {
    choose(flag, file, socket)
}
machine main() {
    let file: File = File { byte: 17u8 };
    let socket: Socket = Socket { port: 42u64 };
    let p: Pair = relay(@socket, @file, false);
}",
    );
    program.judged(|_| {}).accepted();
    let relay = program.machine("relay");
    let sources = &relay.result.structural().unwrap().reference_sources[0].sources;
    assert_eq!(sources.len(), 2);
    for parameter in &relay.structural_parameters {
        assert!(
            sources
                .iter()
                .any(|source| source.parameter().unwrap().place == parameter.place)
        );
    }

    let incomplete = program.judged_in("relay", |machine| {
        let terminal_psi::TerminalMachineResult::Structural(result) = &mut machine.contract.result
        else {
            unreachable!()
        };
        result.reference_sources[0].sources.pop().unwrap();
    });
    match incomplete {
        program::Verdict::Refused(refusal) | program::Verdict::Unserved(refusal) => {
            assert!(refusal.detail.contains("returned reference"), "{refusal:?}");
        }
        other => panic!("a forwarded result must retain both possible inputs: {other:?}"),
    }
}

#[test]
fn packing_a_borrowed_record_preserves_the_outer_lifetime() {
    let source = r"
data File { byte: u8; }
data Socket<'a> { file: @'a File; }
data Reader<'a, some S> { state: @'a S; tag: u8; }
machine pack<'a, T>(value: @'a T, tag: u8) -> Reader<'a> {
    Reader { state: value, tag: tag }
}
machine inspect<'outer, 'inside>(socket: @'outer Socket<'inside>) -> u8 {
    let packed: Reader<'outer> = pack::<Socket<'inside>>(socket, 42u8);
    packed.tag
}
machine main() crashes? Trap {
    let file: File = File { byte: 17u8 };
    let socket: Socket = Socket { file: @file };
    transition inspect(@socket) == 42u8 { true -> done(), false -> wrong() }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}";
    Program::of(source).judged(|_| {}).accepted();
    let wrong = source.replace("let packed: Reader<'outer>", "let packed: Reader<'inside>");
    let refusal = Program::try_of(&[("product/main.omg", &wrong)])
        .err()
        .expect("packing cannot lengthen a borrowed input's outer lifetime");
    assert!(
        refusal.message.contains("lifetime") || refusal.message.contains("region"),
        "{refusal:?}"
    );
}

#[test]
fn arrays_of_borrowed_witnesses_keep_each_dimension_and_the_outer_lifetime() {
    let source = r"
data File { byte: u8; }
data Socket<'a> { file: @'a File; }
data Reader<'a, some S> { state: [[@'a S; 2]; 2]; tag: u8; }
machine inspect<'outer, 'inside>(socket: @'outer Socket<'inside>) -> u8 {
    let held: [@'outer Socket<'inside>; 2] = [socket, socket];
    let packed: Reader<'outer> = Reader { state: [held, held], tag: 42u8 };
    packed.tag
}
machine main() crashes? Trap {
    let file: File = File { byte: 17u8 };
    let socket: Socket = Socket { file: @file };
    transition inspect(@socket) == 42u8 { true -> done(), false -> wrong() }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}";
    Program::of(source).judged(|_| {}).accepted();
    for (from, to, reason) in [
        ("[[@'a S; 2]; 2]", "[[@'a S; 3]; 2]", "array"),
        (
            "let packed: Reader<'outer>",
            "let packed: Reader<'inside>",
            "lifetime",
        ),
    ] {
        let changed = source.replace(from, to);
        let refusal = Program::try_of(&[("product/main.omg", &changed)])
            .err()
            .expect("a different array extent or unrelated lifetime must be refused");
        assert!(refusal.message.contains(reason), "{refusal:?}");
    }
}

/// A borrowed callback argument reads the member of the stored Link, even
/// though the source expression has the fresh type of this Reader's opening.
#[test]
fn an_opened_nominal_record_lends_the_field_at_its_stored_coordinate() {
    let source = r"
data File { byte: u8; }
data Link<'a, T> { target: @'a T; }
data Read<T> = machine(input: @T) -> u8 reaches none;
data Reader<'a, some S> { link: Link<'a, S>; read: Read<S>; }
machine get(f: @File) -> u8 { f.byte }
machine apply(reader: @Reader) -> u8 { (reader.read)(reader.link.target) }
machine inspect<'a>(file: @'a File) -> u8 {
    let link: Link<'a, File> = Link { target: file };
    let reader: Reader<'a> = Reader { link: link, read: get };
    apply(@reader)
}";
    let program = Program::of(source);
    let module = &program.elaboration().module;
    let call = program
        .machine("apply")
        .operations()
        .find_map(|operation| match &operation.kind {
            OperationKind::CallMachine {
                structural_arguments,
                ..
            } => Some(structural_arguments),
            _ => None,
        })
        .expect("apply invokes the stored callback");
    let [input] = call.as_slice() else {
        panic!("a single borrowed input: {call:?}")
    };
    let [
        StructuralPathSegment::Field(link),
        StructuralPathSegment::Field(target),
        StructuralPathSegment::Referent,
    ] = input.path.as_slice()
    else {
        panic!("callback takes the stored target: {input:?}")
    };
    assert_eq!(module.identities.text(*link), Some("link"));
    assert_eq!(module.identities.text(*target), Some("target"));
    program.judged(|_| {}).accepted();

    let crossed = source
        .replace(
            "apply(reader: @Reader)",
            "apply(reader: @Reader, other: @Reader)",
        )
        .replace("(reader.link.target)", "(other.link.target)")
        .replace("apply(@reader)", "apply(@reader, @reader)");
    let refusal = Program::try_of(&[("product/main.omg", &crossed)])
        .err()
        .expect("separately opened witness");
    assert!(refusal.message.contains("argument types"), "{refusal:?}");
}

#[test]
fn a_branch_reads_plain_array_metadata_without_opening_the_witness() {
    let program = Program::of(
        r"
data File { byte: u8; }
data Pair<'a, some S> { state: @'a S; tag: [u8; 2]; }
machine main() crashes? Trap {
    let file: File = File { byte: 17u8 };
    let p: Pair = Pair { state: @file, tag: [11u8, 42u8] };
    transition p.tag[1] == 42u8 { true -> done(), false -> wrong() }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}",
    );
    assert!(
        program
            .elaboration()
            .module
            .execution
            .packages
            .openings
            .is_empty()
    );
    program.judged(|_| {}).accepted();
}

#[test]
fn two_hidden_types_can_be_repacked_only_with_their_own_corresponding_fields() {
    let source = r"
data File { marker: u8; }
data Socket { port: u64; marker: u8; }
data Pair<'a, some A, some B> {
    left: @'a A; spare_left: @'a A;
    right: @'a B; spare_right: @'a B; tag: u8;
}
machine keep<'a>(p: @Pair<'a>, other: @Pair<'a>) -> Pair<'a> {
    Pair { left: p.left, spare_left: p.spare_left,
           right: p.right, spare_right: p.spare_right, tag: p.tag }
}
machine main() crashes? Trap {
    let file: File = File { marker: 17u8 };
    let socket: Socket = Socket { port: 80u64, marker: 42u8 };
    let left: Pair = Pair { left: @file, spare_left: @file, right: @socket, spare_right: @socket, tag: 17u8 };
    let right: Pair = Pair { left: @socket, spare_left: @socket, right: @file, spare_right: @file, tag: 42u8 };
    let a: Pair = keep(@left, @right);
    let b: Pair = keep(@right, @left);
    transition a.tag == 17u8 && b.tag == 42u8 { true -> done(), false -> wrong() }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}";
    Program::of(source).judged(|_| {}).accepted();

    let crossed = source.replace(
        "spare_right: p.spare_right",
        "spare_right: other.spare_right",
    );
    let refusal = Program::try_of(&[("product/main.omg", &crossed)])
        .err()
        .expect("the second witness comes from another subject");
    assert_eq!(refusal.stage, "typing");
    assert!(refusal.message.contains("conflicting generic arguments"));
    assert_eq!(refusal.at, "spare_right");
}

/// `p.right.w` reads through `right` and then `w` from the formal `p`; the
/// twin `p.left.w` changes only the first step.
#[test]
fn a_nested_read_keeps_the_whole_path_from_its_record() {
    for (outer, inner) in [("right", "w"), ("left", "w"), ("left", "v")] {
        let program = Program::of(&format!(
            "data Cell [copy] {{ v: u8; w: u8; }} data Pair [copy] {{ left: Cell; right: Cell; }} \
             machine read(p: Pair) -> u8 {{ p.{outer}.{inner} }}"
        ));
        let lowered = program.lower();
        let machine = lowered.machine("read");
        let (place, path) = returned_read(machine);
        assert_eq!(place, machine.contract.structural_parameters[0].place);
        assert_eq!(
            path,
            [
                StructuralPathSegment::Field(field_named(&lowered, outer)),
                StructuralPathSegment::Field(field_named(&lowered, inner)),
            ],
            "p.{outer}.{inner}"
        );
    }
}

/// An owned receiver, whether a formal, a call's result or a record built
/// in place, is read first and disposed of on the return edge after the
/// read. `make(last, first)` passes its operands in that order, so the read
/// returns `first`.
#[test]
fn an_owned_receiver_is_disposed_of_after_its_field_is_read() {
    let cell = "data Cell { v: u8; w: u8; }";
    for (body, formal) in [
        ("machine read(cell: Cell) -> u8 { cell.w }", true),
        (
            "machine make(v: u8, w: u8) -> Cell { Cell { v: v, w: w } } \
             machine read(first: u8, last: u8) -> u8 { make(last, first).w }",
            false,
        ),
        (
            "machine read(first: u8, last: u8) -> u8 { (Cell { v: last, w: first }).w }",
            false,
        ),
    ] {
        let program = Program::of(&format!("{cell} {body}"));
        let lowered = program.lower();
        let machine = lowered.machine("read");
        let (place, path) = returned_read(machine);
        assert_eq!(
            path,
            [StructuralPathSegment::Field(field_named(&lowered, "w"))],
            "{body}"
        );
        if formal {
            assert_eq!(place, machine.contract.structural_parameters[0].place);
        } else {
            let built = machine
                .operations()
                .find(|operation| {
                    operation
                        .result
                        .as_structural()
                        .is_some_and(|result| result.place == place)
                })
                .expect("the receiver is built in the machine");
            let first = machine.contract.parameters[0].id;
            let last = machine.contract.parameters[1].id;
            match &built.kind {
                OperationKind::CallStructuralWithScalarArguments { arguments, .. } => {
                    assert_eq!(arguments.as_slice(), [last, first]);
                }
                OperationKind::EstablishRecord { .. } => {}
                other => panic!("{other:?}"),
            }
        }
        assert_eq!(
            return_cleanup(machine),
            [TerminalAffineCleanupAction::DiscardRoot(place)],
            "{body}"
        );
        program.judged(|_| {}).accepted();
    }
}

fn hooked(hook: &str) -> Program {
    Program::of(&format!(
        "data Cell dropped by {hook} {{ mark: u8; }} \
         machine finish(x: Cell) {{ let Cell {{ mark as _ }} = x; }} \
         machine release(x: Cell) {{ let Cell {{ mark as _ }} = x; }} \
         machine keep(n: u8) -> u8 {{ n }} \
         machine read(n: u8) -> u8 {{ keep((Cell {{ mark: n }}).mark) }}"
    ))
}

/// The field of a temporary record is passed to `keep`, and the temporary
/// is then disposed of by the machine its type names: `release`, or in the
/// twin `finish`.
#[test]
fn a_temporary_receiver_is_disposed_of_by_its_own_cleanup_after_the_call() {
    for hook in ["release", "finish"] {
        let program = hooked(hook);
        let lowered = program.lower();
        let machine = lowered.machine("read");
        let operations: Vec<&Operation> = machine.operations().collect();
        let [built, read, call] = operations[..] else {
            panic!("construction, read and call: {operations:?}")
        };
        assert!(matches!(built.kind, OperationKind::EstablishRecord { .. }));
        assert!(matches!(
            &call.kind,
            OperationKind::Call { callee, arguments, .. }
                if *callee == lowered.machine_id("keep") && arguments.as_slice() == [scalar(read)]
        ));
        let [TerminalAffineCleanupAction::InvokeOwned(cleanup)] = return_cleanup(machine) else {
            panic!("{:?}", return_cleanup(machine))
        };
        assert_eq!(
            cleanup.subject.place,
            built.result.as_structural().unwrap().place
        );
        assert_eq!(cleanup.cleanup_machine, lowered.machine_id(hook), "{hook}");
        program.judged(|_| {}).accepted();
    }
}

fn joined(selection: &str) -> Program {
    Program::of(&format!(
        "data Cell [copy] {{ v: u8; w: u8; }} \
         machine read(flag: bool, left: Cell, right: Cell) -> u8 {{ {selection} }}"
    ))
}

/// A field read of a `match` result reads the record the join receives,
/// whether the result is bound to a local without a type or read in place.
/// The arm taken when `flag` is true hands the join the formal it names, so
/// exchanging the arms exchanges the formals.
#[test]
fn a_field_of_a_joined_record_reads_the_record_the_chosen_arm_hands_over() {
    for (selection, on_true) in [
        (
            "let chosen: Cell = match flag { true -> left, false -> right, }; chosen.w",
            1,
        ),
        (
            "let chosen: Cell = match flag { true -> right, false -> left, }; chosen.w",
            2,
        ),
        ("(match flag { true -> left, false -> right, }).w", 1),
        ("(match flag { true -> right, false -> left, }).w", 2),
    ] {
        let program = joined(selection);
        let lowered = program.lower();
        let machine = lowered.machine("read");
        let (place, path) = returned_read(machine);
        assert_eq!(
            path,
            [StructuralPathSegment::Field(field_named(&lowered, "w"))],
            "{selection}"
        );
        let join = machine
            .blocks
            .iter()
            .find(|block| {
                block
                    .structural_parameters
                    .iter()
                    .any(|joined| joined.place == place)
            })
            .unwrap_or_else(|| panic!("the read takes a joined record: {selection}"))
            .id;
        let Terminator::Conditional { when_true, .. } = &machine.blocks[0].terminator else {
            panic!("the match branches on `flag`")
        };
        let true_arm = machine
            .blocks
            .iter()
            .find(|block| block.id == when_true.target)
            .unwrap();
        let Terminator::Jump {
            target,
            structural_arguments,
            ..
        } = &true_arm.terminator
        else {
            panic!("the arm jumps to the join")
        };
        assert_eq!(*target, join);
        let [handed] = structural_arguments.as_slice() else {
            panic!("the arm hands over one record")
        };
        let copied = true_arm
            .operations
            .iter()
            .find(|operation| {
                operation
                    .result
                    .as_structural()
                    .is_some_and(|result| result.place == handed.place)
            })
            .unwrap();
        let formal = machine.contract.structural_parameters[on_true - 1].place;
        assert!(
            matches!(copied.kind, OperationKind::StructuralLeafCopy { source, .. } if source == formal),
            "{selection}: {copied:?}"
        );
        program.judged(|_| {}).accepted();
    }
}

/// A field read still observes the element's declared bound at its actual
/// index. Unread neighbors add no storage snapshots, regardless of capacity.
#[test]
fn a_readers_snapshots_depend_on_its_reads_not_on_the_array_capacity() {
    let [small, large] = [32, 65_536].map(|length| {
        let program = Program::of(&format!(
            "data Cell requires value <= 31, {{ value: u64; }}
             data Table {{ rows: [Cell; {length}]; }}
             machine read(table: @Table) -> u64 {{ 31 -! table.rows[3].value }}"
        ));
        let lowered = program.lower();
        let machine = lowered.machine("read");
        let tables = lowered.elaboration.tables.machines.get(machine.id).unwrap();
        (tables.places.len(), tables.values.len())
    });
    assert!(small.0 > 0);
    assert_eq!(small, large, "an unread index acquired a snapshot");
}

/// The callee may mutate the entire field it receives. Its caller keeps the
/// sibling array, including every element's default. The outer call returns the whole table
/// under a fixed contract. Neither caller needs names for the unseen array.
#[test]
fn passing_one_field_keeps_the_sibling_arrays_out_of_the_call_snapshot() {
    let [small, large] = [32, 4096].map(|length| {
        let program = Program::of(&format!(
            "data Cell requires value <= 31, {{ value: u64; }}
             data Counter {{ count: u64; }}
             data Table requires stamp <= 9, {{ stamp: u64; active: Counter; rows: [Cell; {length}]; }}
             machine touch(counter: @mutable Counter) {{ counter.count = 7; }}
             machine projected(table: @mutable Table) {{ touch(@mutable table.active); }}
             machine whole(table: @mutable Table) {{ projected(table); }}"
        ));
        let lowered = program.lower();
        ["projected", "whole"].map(|name| {
            let machine = lowered.machine(name);
            let tables = lowered.elaboration.tables.machines.get(machine.id).unwrap();
            (tables.places.len(), tables.values.len())
        })
    });
    assert_eq!(small, large, "neither caller reads the sibling array");
}

/// Both fields of the enclosing record matter when its own invariant relates
/// them. The selected write must satisfy that predicate on return.
#[test]
fn a_field_handoff_still_checks_the_sibling_named_by_its_owner() {
    let program = |stored| {
        Program::of(&format!(
            "data Cell requires value <= 31, {{ value: u64; }}
             data Counter {{ count: u64; }}
             data Table requires active.count <= rows[7].value, {{ active: Counter; rows: [Cell; 8]; }}
             machine touch(counter: @mutable Counter) ensures counter.count == {stored} {{ counter.count = {stored}; }}
             machine projected(table: @mutable Table) {{ touch(@mutable table.active); }}"
        ))
    };
    program(0).judged(|_| {}).accepted();
    assert!(matches!(
        program(32).judged(|_| {}),
        program::Verdict::Rejected(_)
    ));
}

/// Each member sees the same borrowed record at a different block parameter.
/// A field first inspected after two transfers still carries its declared bound.
#[test]
fn a_cycle_materializes_the_fields_its_members_expose() {
    let source = |length: usize, action: &str| {
        format!(
            "data Cell requires value <= 31, {{ value: u64; }}
             data Counter {{ count: u64; }}
             data Table {{ active: Counter; rows: [Cell; {length}]; }}
             machine touch(counter: @mutable Counter) {{ counter.count = 7; }}
             machine first(table: @mutable Table, done: bool) terminates? {{
                 touch(@mutable table.active);
                 transition done {{ true -> finish(), _ -> second(table, done) }}
             }}
             machine second(table: @mutable Table, done: bool) terminates? {{
                 transition done {{ true -> finish(), _ -> third(table, done) }}
             }}
             machine third(table: @mutable Table, done: bool) terminates? {{
                 {action}
                 transition done {{ true -> finish(), _ -> first(table, done) }}
             }}
             machine finish() {{}}"
        )
    };
    let [small, large] = [3, 128].map(|length| {
        let program = Program::of(&source(length, ""));
        let lowered = program.lower();
        ["first", "second", "third"].map(|name| {
            let machine = lowered.machine(name);
            let tables = lowered.elaboration.tables.machines.get(machine.id).unwrap();
            (tables.places.len(), tables.values.len())
        })
    });
    assert_eq!(small, large);
    let write = |value| Program::of(&source(3, &format!("table.rows[1].value = {value}u64;")));
    write(31).judged(|_| {}).accepted();
    assert!(matches!(
        write(32).judged(|_| {}),
        program::Verdict::Rejected(_)
    ));
}

/// A fixed input promise consumes the complete loan. The callee restores its
/// domains on return; only fields the caller itself observes need local names.
#[test]
fn a_fixed_whole_borrow_preserves_defaults_without_naming_its_unused_elements() {
    let [small, large] = [4, 4096].map(|length| {
        let program = Program::of(&format!(
            "data Cell requires value <= 31, {{ value: u64; }}
             data Table {{ count: u64; rows: [Cell; {length}]; }}
             machine service(table: @mutable Table) requires true {{ table.count = 7; }}
             machine process(table: @mutable Table) -> u64 {{ service(table); table.count }}"
        ));
        let lowered = program.lower();
        let machine = lowered.machine("process");
        let tables = lowered.elaboration.tables.machines.get(machine.id).unwrap();
        (tables.places.len(), tables.values.len())
    });
    assert_eq!(small, large);

    let program = |written| {
        Program::of(&format!(
            "data Cell requires value <= 31, {{ value: u64; }}
         data Table {{ rows: [Cell; 4]; }}
         machine service(table: @mutable Table) requires true {{ table.rows[1].value = {written}; }}
         machine process(table: @mutable Table) -> u64 ensures result <= 31 {{
             service(table);
             table.rows[1].value
         }}"
        ))
    };
    program(31).judged(|_| {}).accepted();
    assert!(matches!(
        program(32).judged(|_| {}),
        program::Verdict::Rejected(_)
    ));

    let overwritten = Program::of(
        "data Cell requires value <= 31, { value: u64; }
         data Table { rows: [Cell; 4]; }
         machine service(table: @mutable Table) requires true { table.rows[1].value = 2; }
         machine process(table: @mutable Table) -> u64
         requires table.rows[1].value == 1
         ensures result == 1 {
             service(table);
             table.rows[1].value
         }",
    );
    assert!(matches!(
        overwritten.judged(|_| {}),
        program::Verdict::Rejected(_)
    ));
}

/// A captured selector can overwrite either literal slot. A disjoint
/// literal write preserves both payloads.
#[test]
fn mutable_sum_array_snapshots_preserve_overlapping_writes() {
    let program = |length: usize, selector: &str, read: usize| {
        Program::of(&format!(
        "domain u64::Small requires self <= 31;
         data Slot [copy] {{ case Empty; case Full(value: u64 in Small); }}
         machine observe(slots: @mutable [Slot; {length}], index: u64) -> u64
         requires index < {length}
         ensures result == 7 {{
             slots[2] = Slot::Full {{ value: 7u64 as + Small }};
             slots[3] = Slot::Full {{ value: 7u64 as + Small }};
             slots[{selector}] = Slot::Full {{ value: 9u64 as + Small }};
             transition slots[{read}] {{ Slot::Full {{ value }} -> (value as - Small), Slot::Empty -> 0 }}
         }}"
    ))
    };
    let [small, large] = [8, 4096].map(|length| {
        let program = program(length, "index", 2);
        let lowered = program.lower();
        let machine = lowered.machine("observe");
        let tables = lowered.elaboration.tables.machines.get(machine.id).unwrap();
        use terminal_check_tables::bindings::{PlaceOrigin, Segment};
        let projections: Vec<_> = tables
            .places
            .values()
            .filter_map(|row| match row.origin {
                PlaceOrigin::Projection { segment, .. } => Some(segment),
                PlaceOrigin::Root(_) => None,
            })
            .collect();
        assert!(projections.contains(&Segment::FixedIndex(2)));
        assert!(projections.contains(&Segment::FixedIndex(3)));
        assert!(
            projections
                .iter()
                .any(|s| matches!(s, Segment::RuntimeIndex { .. }))
        );
        (tables.values.len(), tables.places.len())
    });
    assert_eq!(small, large);
    for read in [2, 3] {
        program(8, "1", read).judged(|_| {}).accepted();
        let rejection = program(8, "index", read).judged(|_| {}).rejected();
        assert!(
            rejection
                .unproved
                .iter()
                .any(|kind| kind.starts_with("NormalGuarantee")),
            "{rejection:?}"
        );
    }
}
