//! Machines generic over a lifetime, `machine keep<'a>(..)`. A lifetime
//! parameter selects no type, layout or monomorphized copy, so the machine
//! is read and lowered once; what it says is a relation between the regions
//! of its inputs and its result, which each call instantiates with the
//! caller's regions. lifetimes.md: "Lifetime arguments are erased regions,
//! separate from runtime generic arity, layout and monomorphization. Erasure
//! does not remove semantic lifetime relations or loan obligations."
//!
//! The accepted programs are the shapes of the toolchain's own Build
//! helpers (`dependency::from_source<'storage>` and
//! `dependency::with_alias<'storage>`); each twin breaks the relation one
//! way. Read from source, as a Build program.

use crate::tests::build_purpose::judge_build;
use crate::tests::*;

fn accepted(build: &str) {
    match judge_build(build).unwrap() {
        RouteVerdict::Accepted(accepted) => {
            accepted.publish_invocation().unwrap();
        }
        other => panic!("{other:?}"),
    }
}

fn refusal(build: &str) -> String {
    match judge_build(build) {
        Err(crate::CompilationRefusal::Elaboration(refusal))
        | Ok(RouteVerdict::FallBack(refusal)) => refusal.detail,
        // A program the compiler rejects reads as its one violation.
        Ok(RouteVerdict::Rejected { violations, .. }) if violations.len() == 1 => {
            violations[0].statement.clone()
        }
        other => panic!("{other:?}"),
    }
}

const HOLDER: &str = "data Holder<'storage> { ready: bool; name: @'storage [u8]; }\n";

#[test]
fn a_shared_type_specialization_uses_each_callers_borrowed_arguments() {
    accepted(
        "data Packet<'storage> { byte: @'storage u8; }
         data Pair<A, B> { first: A; second: B; }
         machine pair<A, B>(first: A, second: B) -> Pair<A, B> {
             Pair { first: move first, second: move second }
         }
         machine left_first<'left, 'right>(left: Packet<'left>, right: Packet<'right>) -> Pair<Packet<'left>, Packet<'right>> {
             pair::<Packet<'left>, Packet<'right>>(move left, move right)
         }
         machine right_first<'left, 'right>(left: Packet<'left>, right: Packet<'right>) -> Pair<Packet<'right>, Packet<'left>> {
             pair::<Packet<'right>, Packet<'left>>(move right, move left)
         }
         machine build_entry<'left, 'right>(left: Packet<'left>, right: Packet<'right>) -> Pair<Packet<'right>, Packet<'left>> {
             let ordered: Pair<Packet<'left>, Packet<'right>> = left_first(move left, move right);
             right_first(move ordered.first, move ordered.second)
         }",
    );
}

#[test]
fn an_explicit_borrowed_type_argument_constrains_a_single_runtime_operand() {
    let reason = refusal(
        "data Packet<'storage> { byte: @'storage u8; }
         machine discard<T>(packet: T) {}
         machine wrong<'left, 'right>(left: @'left u8, right: Packet<'right>) {
             discard::<Packet<'left>>(move right);
         }
         machine build_entry() {}",
    );
    assert!(
        reason.contains("nothing relates two lifetimes of one machine"),
        "{reason}"
    );
}

#[test]
fn a_borrowed_type_argument_cannot_return_a_local_as_a_caller_region() {
    let reason = refusal(
        "data Packet<'storage> { byte: @'storage u8; }
         machine keep_second<T>(left: T, right: T) -> T { move right }
         machine wrong<'outside>(outside: @'outside u8) -> Packet<'outside> {
             let scratch: u8 = 17u8;
             let first: Packet<'outside> = Packet { byte: outside };
             keep_second::<Packet<'outside>>(move first, Packet { byte: @scratch })
         }
         machine build_entry() {}",
    );
    assert!(
        reason.contains("local storage cannot establish that promise"),
        "{reason}"
    );
}

/// A machine stores a view of its own lifetime into a holder applied at it,
/// and another builds a holder at the lifetime of the one it is given. The
/// caller's holder is at the region its local is decided as, the literal
/// lands in that region, and each call instantiates `'storage` with it.
#[test]
fn a_call_instantiates_a_machine_lifetime_with_the_caller_region() {
    accepted(&format!(
        "{HOLDER}
machine named<'storage>(holder: @mutable Holder<'storage>, name: @'storage [u8]) {{
    holder.name = name;
    holder.ready = true;
}}
machine copied<'storage>(holder: @Holder<'storage>) -> Holder<'storage> {{
    Holder {{ ready: holder.ready, name: holder.name }}
}}
machine build_entry(source: @Holder) {{
    mutable made: Holder = copied(source);
    named(@mutable made, \"made\");
}}
"
    ));
}

const CHOOSE: &str = "
machine choose<'both>(left: @'both [u8], right: @'both [u8]) -> @'both [u8] {
    transition left.length > right.length { true -> left, _ -> right }
}
";

#[test]
fn a_call_uses_the_overlap_of_independent_shared_inputs() {
    let source = format!(
        "{CHOOSE}
        machine size<'left, 'right>(left: @'left [u8], right: @'right [u8]) -> u64 {{
            let chosen: @[u8] = choose(left, right);
            chosen.length
        }}
        machine build_entry() crashes? Trap {{
            let a: [u8; 1] = [1u8];
            let b: [u8; 2] = [2u8, 3u8];
            transition size(@a[..], @b[..]) == 2u64 {{ true -> ok(), _ -> bad() }}
            machine ok() {{}}
            machine bad() crashes Trap {{ crash Trap; }}
        }}"
    );
    crate::tests::build_purpose::execute_unit(&source);
    crate::tests::build_purpose::execute_unit(
        &source.replace("choose(left, right)", "choose(right, left)"),
    );
}

#[test]
fn a_shared_call_result_cannot_escape_either_input() {
    for lifetime in ["left", "right"] {
        let source = format!("{CHOOSE}
            machine escape<'left, 'right>(left: @'left [u8], right: @'right [u8]) -> @'{lifetime} [u8] {{
                let chosen: @[u8] = choose(left, right);
                chosen
            }}
            machine build_entry() {{}}
        ");
        let reason = refusal(&source);
        assert!(
            reason.contains("lifetime") && !reason.contains("not supported"),
            "{reason}"
        );
    }
}

#[test]
fn a_shared_call_result_keeps_each_input_loan_active() {
    let source = format!(
        "{CHOOSE}
        machine build_entry() {{
            mutable first: [u8; 2] = [1u8, 2u8];
            mutable second: [u8; 2] = [3u8, 4u8];
            let chosen: @[u8] = choose(@first[..], @second[..]);
            let size: u64 = chosen.length;
        }}"
    );
    accepted(&source);
    for backing in ["first", "second"] {
        let write = format!("{backing}[0u64] = 5u8;");
        let changed = source.replace("let size:", &format!("{write} let size:"));
        let start = changed.find(&write).unwrap();
        let verdict = judge_build(&changed);
        assert!(
            matches!(&verdict, Ok(RouteVerdict::Rejected { conflicts, .. })
            if conflicts.iter().any(|row| row.conflict == crate::LoanConflict::ChangeWhileBorrowed
                && row.site.span().is_some_and(|site| start <= site.span.start
                    && site.span.end <= start + write.len()))),
            "writing {backing} with the result live: {verdict:?}"
        );
    }
}

/// The two holders `adopt` takes must be at one region. Two formals whose
/// lifetimes the caller elided are two regions, so the call is refused
/// rather than letting one holder keep a view that may outlive its backing.
#[test]
fn a_call_that_gives_one_lifetime_two_regions_is_refused() {
    let verdict = judge_build(&format!(
        "{HOLDER}
machine adopt<'storage>(holder: @mutable Holder<'storage>, other: @Holder<'storage>) {{
    holder.name = other.name;
}}
machine build_entry(holder: @mutable Holder, other: @Holder) {{
    adopt(holder, other);
}}
"
    ));
    assert!(
        matches!(verdict, Ok(RouteVerdict::Rejected { ref violations, .. })
        if violations.iter().any(|v| v.statement.contains("distinct input lifetimes"))),
        "{verdict:?}"
    );
}

/// Writing through the first argument can install the second argument's
/// view in caller storage. Its inner lifetime is therefore fixed even if
/// the actual destination is borrowed only for the duration of the call.
#[test]
fn a_writable_holder_fixes_the_lifetime_of_an_adopted_view() {
    let source = format!(
        "{HOLDER}
         machine adopt<'storage>(holder: @mutable Holder<'storage>, other: @Holder<'storage>) {{
             holder.name = other.name;
         }}
         machine forward<'slot, 'input>(holder: @mutable Holder<'slot>, other: @Holder<'input>) {{
             adopt(holder, other);
         }}
         machine build_entry() crashes? Trap {{
             mutable destination: Holder = Holder {{ ready: true, name: \"\" }};
             let source: Holder = Holder {{ ready: true, name: \"read\" }};
             forward(@mutable destination, @source);
             transition destination.name.length == 4u64 {{
                 true -> done(), false -> wrong()
             }}
             machine done() {{}}
             machine wrong() crashes Trap {{ crash Trap; }}
         }}"
    );
    crate::tests::build_purpose::execute_unit(
        &source.replace("other: @Holder<'input>", "other: @Holder<'slot>"),
    );
    let verdict = judge_build(&source);
    let Ok(RouteVerdict::Rejected { violations, .. }) = &verdict else {
        panic!("the call cannot establish the destination lifetime: {verdict:?}");
    };
    let [violation] = violations.as_slice() else {
        panic!("expected one lifetime violation: {violations:?}");
    };
    let span = violation.site.expect("source operand span").span;
    assert_eq!(source.get(span.start..span.end), Some("other"));
    assert!(
        violation.statement.contains("distinct lifetimes")
            && violation.statement.contains("'slot")
            && violation.statement.contains("'input"),
        "{violation:?}"
    );
}

#[test]
fn a_later_writable_argument_keeps_earlier_shared_inputs_exact() {
    let source = format!("{HOLDER}
        machine store<'a>(first: @'a [u8], second: @'a [u8], destination: @mutable Holder<'a>) {{
            destination.name = first;
        }}
        machine forward<'left, 'right>(left: @'left [u8], right: @'right [u8], slot: @mutable Holder<'left>) {{
            store(left, right, slot);
        }}
        machine build_entry() {{}}
    ");
    accepted(&source.replace("store(left, right, slot)", "store(left, left, slot)"));
    let reason = refusal(&source);
    assert!(reason.contains("lifetime"), "{reason}");
}

/// A record result at a lifetime no input names: the caller chooses it
/// (lifetimes.md, "Caller-chosen result lifetimes"), and here uses the
/// result where no place decides the choice. The body builds its view from
/// a quoted literal, which is valid at every choice.
#[test]
fn a_record_result_at_a_lifetime_no_input_supplies_is_chosen_by_the_caller() {
    let verdict = judge_build(&format!(
        "{HOLDER}
machine fresh<'storage>(ready: bool) -> Holder<'storage> {{
    Holder {{ ready: ready, name: \"\" }}
}}
machine build_entry() {{
    let ready: bool = fresh(true).ready;
}}
"
    ));
    assert!(
        matches!(verdict, Ok(RouteVerdict::Accepted(_))),
        "the literal is valid at every choice: {verdict:?}"
    );
}

/// Inside the machine its two lifetimes are two regions: a view of one is
/// not a value of a holder at the other.
#[test]
fn a_view_of_one_machine_lifetime_is_not_stored_at_another() {
    assert_eq!(
        refusal(&format!(
            "{HOLDER}
machine named<'storage, 'other>(holder: @mutable Holder<'storage>, name: @'other [u8]) {{
    holder.name = name;
}}
machine build_entry() {{ }}
"
        )),
        "this view is of the region of another lifetime of the machine than the place it is assigned to names: nothing relates two lifetimes of one machine while reading the body of `named`"
    );
}

/// A record value's type carries the regions it is applied at, so a view
/// stored in one record moves only into a record of the same region. Two
/// holders at `'long` and `'short`, or at two elided input lifetimes, are
/// two types; at one lifetime the exchange is accepted. Judged at the
/// declaration, with no call.
#[test]
fn a_view_moves_between_records_only_at_one_region() {
    for signature in [
        "<'long, 'short>(long: @mutable Holder<'long>, short: @Holder<'short>)",
        "(long: @mutable Holder, short: @Holder)",
    ] {
        assert_eq!(
            refusal(&format!(
                "{HOLDER}machine build_entry() {{ }}\n\
                 machine exchange{signature} {{ long.name = short.name; }}\n"
            )),
            "this view is of the region of another lifetime of the machine than the place it is assigned to names: nothing relates two lifetimes of one machine while reading the body of `exchange`",
            "{signature}"
        );
    }
    accepted(&format!(
        "{HOLDER}machine build_entry() {{ }}\n\
         machine exchange<'one>(long: @mutable Holder<'one>, short: @Holder<'one>) {{ long.name = short.name; }}\n"
    ));
}

/// A literal passed where a lifetime-generic call stands for an argument of
/// another call: the inner call takes its region from what the outer call
/// expects, and the literal is a value of that region, not of the lifetime
/// spelled in the inner callee's signature. This is `Build::dependency(..,
/// dependency::from_source(Source::Path { .. }))`.
#[test]
fn a_literal_inside_a_nested_generic_call_takes_the_expected_region() {
    accepted(&format!(
        "{HOLDER}
machine wrapped<'storage>(holder: Holder<'storage>) -> Holder<'storage> {{
    holder
}}
machine ready(holder: Holder) -> bool {{
    holder.ready
}}
machine build_entry() {{
    let made: bool = ready(wrapped(Holder {{ ready: true, name: \"made\" }}));
}}
"
    ));
}

/// An implementation refines a requirement whose formal elides a lifetime.
/// Each declaration's elided lifetime is a parameter of its own, so the two
/// signatures are the same only once the implementation's is instantiated
/// with the requirement's regions, which is what the refinement witness's
/// call does.
#[test]
fn an_implementation_refines_a_requirement_with_an_elided_lifetime() {
    let verdicts = crate::tests::build_purpose::judge_build_all(&format!(
        "{HOLDER}
trait Readies {{
    machine ready(holder: Holder) -> bool;
}}
Plain satisfies Readies {{
    machine ready(holder: Holder) -> bool {{
        holder.ready
    }}
}}
machine build_entry() {{ }}
"
    ));
    assert!(verdicts.len() > 1, "the witness is judged: {verdicts:?}");
    for verdict in verdicts {
        assert!(
            matches!(verdict, Ok(RouteVerdict::Accepted(_))),
            "{verdict:?}"
        );
    }
}

/// A boundary requirement with its own lifetime, as system's
/// `WindowsFilesystemRemovalIo::open<'scope>`. A trait's schema cannot state
/// the requirement's own regions, so the requirement is a template: its
/// contract is checked once in its own form, and the program checks each call
/// at its actual arguments and regions (generics.md, "Publication and
/// assumptions"). The closure comes first, then that form.
fn lifetime_requirement(contract: &str) -> Vec<Result<RouteVerdict, crate::CompilationRefusal>> {
    let typed = crate::preparation::prepare_typed_trees(
        crate::tests::boundary_calls::typed(&format!(
            "data Holder {{ value: u32; }}
boundary trait Source {{
    machine take<'scope>(holder: @'scope Holder, used: u32) -> u32
    reaches none
    {contract}
;
}}
machine entry() -> u32 {{ let holder: Holder = Holder {{ value: 3 }}; Source::take(@holder, 1) }}"
        )),
        &[],
        &[],
    )
    .unwrap();
    let entry = crate::tests::boundary_calls::entry(typed.trees());
    crate::judge_compilation(
        crate::lowering::prepare_compilation(
            &typed,
            crate::tests::build_purpose::roster(
                &[entry],
                &[None],
                source_provenance::DependencyScope::Product,
            ),
            terminal_codec::TerminalPublication::Invocation,
        )
        .expect("fixture must lower to checker input")
        .program,
    )
}

#[test]
fn a_call_owes_a_lifetime_requirement_at_its_actual_arguments() {
    // The holder the call lends has value 3.
    let verdicts = lifetime_requirement("requires used > 0 && holder.value == 3");
    assert_eq!(verdicts.len(), 2, "{verdicts:?}");
    let Ok(RouteVerdict::Accepted(closure)) = &verdicts[0] else {
        panic!("the call establishes the requirement: {verdicts:?}")
    };
    closure.publish_invocation().unwrap();
    assert!(
        matches!(verdicts[1], Ok(RouteVerdict::Accepted(_))),
        "{verdicts:?}"
    );

    let verdicts = lifetime_requirement("requires used > 0 && holder.value == 4");
    assert!(
        matches!(verdicts[0], Ok(RouteVerdict::Rejected { .. })),
        "{verdicts:?}"
    );
}

#[test]
fn a_lifetime_requirement_is_checked_once_for_every_argument() {
    // `used - 1` underflows at 0. The declaration's contract is formed for
    // every `used`, both where the program reads the boundary and in the
    // requirement's own form; the call passing 1 does not make it total.
    let verdicts = lifetime_requirement("requires used - 1 < 10");
    assert_eq!(verdicts.len(), 2, "{verdicts:?}");
    assert!(
        verdicts
            .iter()
            .all(|verdict| matches!(verdict, Ok(RouteVerdict::Rejected { .. }))),
        "{verdicts:?}"
    );

    let verdicts = lifetime_requirement("requires used > 0 && used - 1 < 10");
    assert!(
        verdicts
            .iter()
            .all(|verdict| matches!(verdict, Ok(RouteVerdict::Accepted(_)))),
        "{verdicts:?}"
    );
}

#[test]
fn selected_generic_helpers_keep_their_ordinary_lifetime_obligations() {
    let source = r#"
data Action = machine() reaches none;
machine make<'storage>(action: Action, bytes: @'storage [u8]) -> u64 { bytes.length }
data MakeFn<'storage> = machine(action: Action, bytes: @'storage [u8]) -> u64 reaches none;
machine relay<'storage, Kind, const Make: MakeFn<'storage>>(action: Action, bytes: @'storage [u8], other: @'storage [u8], count: @mutable u64) -> u64
{ let length: u64 = Make(action, bytes); $count = length; length }
machine entry(action: Action, left: @[u8], right: @[u8], count: @mutable u64) {
    let selected: u64 = relay::<u32, make>(action, left, left, count);
}
"#;
    let judged = |text: &str| {
        let typed = crate::tests::boundary_calls::typed(text);
        let template_symbol = typed
            .machines()
            .iter()
            .find(|machine| {
                machine.name.as_str() == "relay"
                    && typed
                        .machine_instantiation(machine.symbol)
                        .unwrap()
                        .is_none()
            })
            .expect("the authored helper has its own source declaration")
            .symbol;
        let application = typed
            .expression_table
            .iter_expressions()
            .find_map(|(handle, node)| {
                let crate::source_state::expression::ExpressionNode::Call(call) = node else {
                    return None;
                };
                let call =
                    crate::source_state::references::StaticArgumentCall::Expression(handle, call);
                let selected = call.registration_operation(&typed);
                (selected == template_symbol
                    || typed
                        .unique_machine_by_entry_state_symbol(selected)
                        .is_some_and(|(machine, _)| machine.symbol == template_symbol))
                .then_some(call.application())
            })
            .expect("the caller retains its exact authored helper application");
        assert_eq!(
            typed
                .expression_table
                .static_machine_application(application)
                .arguments
                .count(),
            2,
            "the helper supplies both its type and callable arguments"
        );
        let prepared = crate::preparation::prepare_typed_trees(typed, &[], &[])
            .expect("ordinary preparation must retain the selected helper");
        let trees = prepared.trees();
        let template = trees
            .machines()
            .iter()
            .find(|machine| machine.symbol == template_symbol)
            .unwrap();
        assert!(!template.lifetime_parameters.is_empty());
        let callback = trees
            .machine_type_parameters(template)
            .iter()
            .find_map(|parameter| trees.retained_static_machine_contract(parameter.symbol))
            .expect("the callback keeps its actual declared contract");
        let crate::source_state::data::MachineParameterContractView::Structural(callback) =
            callback
        else {
            panic!("the callback is an actual structural requirement");
        };
        assert_eq!(
            callback.contract_axes,
            language_core::CallableContractAxes::CLOSED_NONE
        );
        assert!(
            prepared
                .trees()
                .authored_service_reach_rows_for(callback.symbol)
                .next()
                .is_some(),
            "the pure callback has an authored reach bound"
        );
        assert_eq!(
            prepared
                .trees()
                .expression_table
                .static_machine_application(application)
                .arguments
                .count(),
            2,
            "preparation keeps the exact application even when its callable has open lifetimes"
        );
        crate::tests::boundary_calls::compilation_results_for_subjects(&prepared, &[])
    };
    let accepted = judged(source);
    assert!(
        accepted.len() > 1,
        "the selected application and its declaration are both judged: {accepted:?}"
    );
    for (position, verdict) in accepted.iter().enumerate() {
        assert!(
            matches!(verdict, Ok(RouteVerdict::Accepted(_))),
            "form {position}: {verdict:?}"
        );
    }
    let mut checked_envelopes = 0;
    let typed = crate::tests::boundary_calls::typed(source);
    let prepared = crate::prepare_fixture(typed);
    let entry = crate::tests::boundary_calls::entry(prepared.trees());
    let fresh_forms = crate::lowering::prepare_compilation(
        &prepared,
        crate::lowering::Compilation {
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
        terminal_codec::TerminalPublication::Invocation,
    )
    .expect("fixture must lower to checker input")
    .program;
    let terminal_check_tables::compilation::TerminalCompilation::Prepared(fresh) = fresh_forms
    else {
        panic!("expected prepared compilation for envelope forgery check");
    };
    for form in fresh.closure.into_iter().chain(
        fresh
            .forms
            .into_iter()
            .flat_map(|generic| generic.forms.into_iter().flatten()),
    ) {
        let Some((requirement, _)) = form
            .requirement_ceilings
            .iter()
            .find(|(_, ceiling)| ceiling.envelope.is_some())
        else {
            continue;
        };
        let mut forged = form;
        let envelope = forged
            .requirement_ceilings
            .get_mut(requirement)
            .unwrap()
            .envelope
            .as_mut()
            .unwrap();
        envelope.blocks = !envelope.blocks;
        let refused = crate::judge(Ok(forged));
        assert!(
            matches!(refused, Err(Refusal { reason: RefusalReason::ForeignIdentity, ref detail, .. })
            if detail.starts_with("abstract envelope differs from its complete source declaration")),
            "the abstract bound must keep its actual header: {refused:?}"
        );
        checked_envelopes += 1;
    }
    assert!(
        checked_envelopes > 0,
        "the actual callback requirement must retain its operational bound"
    );
    let entering = source.replace(
        "-> u64 reaches none;",
        "-> u64 reaches none invokes action;",
    );
    let outside = format!(
        "boundary trait Foreign {{}}\n{}",
        entering.replace(
            "-> u64 { bytes.length }",
            "-> u64 invokes Foreign { bytes.length }"
        )
    );
    let refused = judged(&outside);
    assert!(
        refused.iter().any(|verdict| matches!(
            verdict,
            Err(crate::CompilationRefusal::Elaboration(refusal))
                if refusal.reason == RefusalReason::Conflict
                    && refusal.detail == "selected machine exceeds the callable invocation ceiling"
        )),
        "the selected callback's unrelated entry exceeds the published binder: {refused:?}"
    );
    let erased = entering
        .replace(
            "(action: Action, bytes: @'storage [u8])",
            "(prior [erased]: u32, action: Action, bytes: @'storage [u8])",
        )
        .replace("Make(action, bytes)", "Make(0u32, action, bytes)");
    for (text, erased_formal) in [(&entering, false), (&erased, true)] {
        let mut checked_parameter = false;
        let entering = judged(text);
        for verdict in &entering {
            let Ok(RouteVerdict::Accepted(accepted)) = verdict else {
                panic!("the actual parameter-entry bound must remain valid: {verdict:?}");
            };
            let Some((requirement, _)) =
                accepted
                    .elaboration
                    .requirement_ceilings
                    .iter()
                    .find(|(_, row)| {
                        row.envelope.as_ref().is_some_and(|envelope| {
                            envelope.invocations.iter().any(|entry| {
                                matches!(
                                    entry,
                                    terminal_psi::TerminalCallableInvocation::Parameter(_)
                                )
                            })
                        })
                    })
            else {
                continue;
            };
            let source = accepted
                .elaboration
                .static_schemas
                .iter()
                .flat_map(|schema| &schema.requirements)
                .find(|source| {
                    source
                        .instance
                        .as_ref()
                        .is_some_and(|instance| instance.machine == requirement)
                })
                .expect("the runtime row has its exact source declaration");
            assert_eq!(
                source
                    .signature
                    .as_ref()
                    .expect("the actual requirement instance has a source signature")
                    .erased
                    .as_slice(),
                if erased_formal { &[0][..] } else { &[][..] }
            );
            assert_eq!(
                source.envelope.invocations,
                vec![terminal_psi::TerminalCallableInvocation::Parameter(0)]
            );
            let mut forged = accepted.elaboration.clone();
            forged
                .requirement_ceilings
                .get_mut(requirement)
                .unwrap()
                .envelope
                .as_mut()
                .unwrap()
                .invocations
                .retain(|entry| {
                    !matches!(
                        entry,
                        terminal_psi::TerminalCallableInvocation::Parameter(_)
                    )
                });
            let refused = crate::ceilings::judge(&forged).unwrap_err();
            assert_eq!(
                refused.reason,
                RefusalReason::ForeignIdentity,
                "{refused:?}"
            );
            assert_eq!(
                refused.detail,
                "abstract envelope differs from its complete source declaration"
            );
            checked_parameter = true;
        }
        assert!(
            checked_parameter,
            "the source schema must retain its exact parameter-entry permission"
        );
    }
    let refused = judged(&source.replace(
        "(action, left, left, count)",
        "(action, left, right, count)",
    ));
    assert!(
        refused.iter().any(|verdict| match verdict {
            Ok(RouteVerdict::Rejected { violations, .. }) => violations.iter().any(|violation| {
                violation.statement.contains("distinct") && violation.statement.contains("lifetime")
            }),
            Err(crate::CompilationRefusal::Elaboration(refusal)) => {
                refusal.reason == RefusalReason::Violation
                    && refusal.detail.contains("distinct")
                    && refusal.detail.contains("lifetime")
            }
            _ => false,
        }),
        "{refused:?}"
    );
}
