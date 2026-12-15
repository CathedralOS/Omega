// A generic body over an opaque type parameter, checked once with values of
// `T` rigid and carried into the machines generated for two types.
//
//     machine forward<T>(item: T, limit: u32) -> u32
//         requires limit <= 10 ensures result <= 10 { limit }
//     machine relay<T>(item: T, limit: u32) -> u32
//         requires limit <= 10 ensures result <= 11
//     { forward<T>(item, limit) + 1 }
//
// In the generic check form `item` is a value of a rigid type: it has an
// identity, the call passes it, and no proposition may name it. `forward<T>`
// is there as its contract with no body. A specialization has a concrete
// type where the body named `T` and calls the machine generated from
// `forward` for it.

use crate::ProofSearchActivity;
use crate::reverify_specialization;
use crate::tests::*;
use terminal_check_tables::values::RigidType;

fn rigid() -> ValueType {
    ValueType::Rigid(RigidType(0))
}

fn parameter_form(text: &str) -> crate::lowering::Elaboration {
    let source = crate::tests::boundary_calls::typed(text);
    crate::lowering::elaborate_generic(&source, crate::tests::boundary_calls::entry(&source))
        .expect("the generic body must retain its declared storage carrier")
}

// An unbounded `T` is affine (ownership.md, multiplicity table): its generic
// body may discard a value of it. A `[linear]` argument still carries its
// obligation into the closed program, which must account for it.
#[test]
fn an_unused_owned_parameter_is_discarded_only_where_its_argument_allows() {
    let source = crate::tests::boundary_calls::typed("machine entry<T>(value: T) {}");
    let form =
        crate::lowering::elaborate_generic(&source, crate::tests::boundary_calls::entry(&source));
    let verdict = judge(form).unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");

    let closed = |argument: &str| {
        crate::tests::build_purpose::judge_build(&format!(
            r#"
            data Ticket [linear] {{ number: u64; }}
            data Stub {{ number: u64; }}
            machine discard<T>(value: T) {{}}
            machine build_entry() {{ discard::<{argument}>({argument} {{ number: 7u64 }}); }}
        "#
        ))
    };
    let affine = closed("Stub");
    assert!(
        matches!(affine, Ok(RouteVerdict::Accepted(_))),
        "{affine:?}"
    );
    let linear = closed("Ticket");
    assert!(
        matches!(linear, Ok(RouteVerdict::Rejected { ref violations, .. })
            if violations.iter().any(|violation| violation.statement.contains("a linear value is still held"))),
        "a linear argument must not be dropped by an unbounded binder: {linear:?}"
    );
}

#[test]
fn a_borrowed_parameter_retains_unknown_contents_without_owning_them() {
    let form = parameter_form("machine entry<T>(value: @T) {}");
    assert_eq!(form.generic_storage.len(), 1);
    let storage = form.generic_storage[0].storage;
    let claims =
        terminal_semantics::owned_structure::ClaimTypes::new(&form.module.types.structural_types)
            .unwrap();
    assert_eq!(
        terminal_semantics::owned_structure::claim_catalogue(&claims, storage, 1).unwrap(),
        vec![Vec::new()]
    );
    let verdict = judge(Ok(form)).unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
}

#[test]
fn parameter_storage_cannot_drop_or_change_its_source_bound() {
    for change in 0..3 {
        let mut form = parameter_form("machine entry<T>(value: @T) {}");
        let storage = form.generic_storage[0].storage;
        match change {
            0 => form.generic_storage.clear(),
            1 => {
                form.module
                    .types
                    .structural_types
                    .iter_mut()
                    .find(|row| row.id == storage)
                    .unwrap()
                    .multiplicity = terminal_psi::StructuralMultiplicity::Unrestricted
            }
            2 => {
                form.module
                    .types
                    .structural_types
                    .iter_mut()
                    .find(|row| row.id == storage)
                    .unwrap()
                    .shape = terminal_psi::StructuralTypeShape::Opaque
            }
            _ => unreachable!(),
        }
        let refusal = judge(Ok(form)).unwrap_err();
        assert_eq!(
            refusal.reason,
            RefusalReason::ForeignIdentity,
            "{refusal:?}"
        );
    }
}

#[test]
fn generic_borrowed_callbacks_keep_their_carrier_and_access() {
    for (reference, result, body) in [
        ("@T", " -> u32", "let first: u32 = Next(value); Next(value)"),
        ("@mutable T", "", "Next(value); Next(value);"),
    ] {
        let form = parameter_form(&format!(
            r#"
            data NextFn<T> = machine(value: {reference}){result} reaches none;
            machine entry<T, const Next: NextFn<T>>(value: {reference}){result}
            reaches none
            {{ {body} }}
        "#
        ));
        let verdict = judge(Ok(form)).unwrap();
        assert!(
            matches!(verdict, RouteVerdict::Accepted(_)),
            "{reference}: {verdict:?}"
        );
    }
}

#[test]
fn an_unknown_payload_write_preserves_unexposed_local_storage() {
    let form = parameter_form(
        r#"
        data Local [copy] { value: u32; }
        data NextFn<T> = machine(value: @mutable T) reaches none;
        machine entry<T, const Next: NextFn<T>>(value: @mutable T) -> u32
        ensures result == 9u32
        reaches none
        {
            let local: Local = Local { value: 9u32 };
            Next(value);
            local.value
        }
    "#,
    );
    let verdict = judge(Ok(form)).unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
}

#[test]
fn an_optional_view_keeps_its_ordinary_borrowed_result_account() {
    let verdict = crate::tests::build_purpose::judge_build(
        r#"
        data Choice<'a> {
            case Missing;
            case Present(value: @'a [u8]);
        }
        machine choose<'a>(bytes: @'a [u8], take: bool) -> Choice<'a> {
            transition take {
                true -> Choice::Present { value: bytes },
                false -> Choice::Missing
            }
        }
        machine build_entry() {
            let first: Choice = choose("x", true);
            let second: Choice = choose("y", false);
        }
    "#,
    )
    .unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
}

#[test]
fn a_generic_value_moves_with_its_unknown_contents() {
    for bound in ["", " [linear]"] {
        let form = parameter_form(&format!(
            "machine entry<T{bound}>(value: T) -> T {{ value }}"
        ));
        let verdict = judge(Ok(form)).unwrap();
        assert!(
            matches!(verdict, RouteVerdict::Accepted(_)),
            "{bound}: {verdict:?}"
        );
    }
}

#[test]
fn a_generic_call_transfers_the_same_unknown_contents_packet() {
    let form = parameter_form(
        r#"
        machine keep<U>(value: U) -> U { value }
        machine entry<T>(value: T) -> T { keep::<T>(value) }
    "#,
    );
    let verdict = judge(Ok(form)).unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
}

#[test]
fn unknown_contents_keep_their_exact_declared_binder() {
    let mut form = parameter_form("machine entry<T, U>(left: @T, right: @U) {}");
    assert_eq!(form.generic_storage.len(), 2);
    form.generic_storage[0].parameter = form.generic_storage[1].parameter;
    let refusal = judge(Ok(form)).unwrap_err();
    assert_eq!(refusal.reason, RefusalReason::ForeignIdentity);
    assert_eq!(
        refusal.detail,
        "symbolic storage changed its exact source binder"
    );
}

/// generics.md, "Static type equality": "Unspecialized bodies check every
/// admitted alternative; one caller never rescues an invalid generic body."
/// With no type equation on `T`, a concrete value where the template
/// requires `T` (or `@T`) is wrong for every instantiation, so the generic
/// check form rejects it instead of calling the comparison unsupported. Each
/// rejected body differs from the accepted one in the one value it supplies.
#[test]
fn a_concrete_value_is_rejected_where_the_template_requires_its_parameter() {
    let detail = |text: &str| {
        let source = crate::tests::boundary_calls::typed(text);
        match crate::lowering::elaborate_generic(
            &source,
            crate::tests::boundary_calls::entry(&source),
        ) {
            Err(refusal) => Some((refusal.reason, refusal.detail)),
            Ok(form) => match judge(Ok(form)).unwrap() {
                RouteVerdict::FallBack(refusal) => Some((refusal.reason, refusal.detail)),
                _ => None,
            },
        }
    };
    assert_eq!(detail("machine entry<T>(value: T) -> T { value }"), None);
    assert_eq!(
        detail(
            "machine entry<T>(value: @T, label: u64) { take::<T>(value); }
             machine take<T>(item: @T) {}"
        ),
        None
    );
    for (text, wanted) in [
        (
            "machine entry<T>(value: T) -> T { true }",
            "this value has type `bool` but the machine's result requires the type parameter `T`",
        ),
        (
            "machine entry<T>(value: @T, label: u64) { take::<T>(@label); }
             machine take<T>(item: @T) {}",
            "this value has type `u64` but the parameter it is passed for requires the type \
             parameter `T`",
        ),
    ] {
        let (reason, detail) = detail(text).expect(text);
        assert_eq!(reason, RefusalReason::Violation, "{text}: {detail}");
        assert!(detail.contains(wanted), "{text}: {detail}");
    }
}

#[test]
fn an_unknown_carrier_cannot_upgrade_a_shared_argument() {
    let source = crate::tests::boundary_calls::typed(
        r#"
        data NextFn<T> = machine(value: @mutable T) reaches none;
        machine entry<T, const Next: NextFn<T>>(value: @T)
        reaches none
        { Next(value); }
    "#,
    );
    let verdict = judge(crate::lowering::elaborate_generic(
        &source,
        crate::tests::boundary_calls::entry(&source),
    ))
    .unwrap();
    assert!(
        matches!(verdict, RouteVerdict::Rejected { ref violations, .. }
        if violations.iter().any(|violation| violation.statement.contains("the caller lends only immutable access"))),
        "{verdict:?}"
    );
}

#[test]
fn a_copy_bound_keeps_unknown_loans_and_may_be_discarded() {
    let form = parameter_form("machine entry<T [copy]>(value: @T) {}");
    let storage = form.generic_storage[0].storage;
    let row = form.module.structural_type(storage).unwrap();
    assert!(row.is_copyable());
    assert!(!row.no_code_affine_cleanup && !row.descriptor_cleanup);
    assert!(!terminal_semantics::owned_structure::unknown_owned_claims(
        row
    ));
    let inventory = terminal_semantics::descriptor_results::DescriptorSlotKind::References
        .owned_inventory(
            &form.module.types.structural_types,
            form.module.machines[0].structural_parameters[0].place,
            storage,
        )
        .unwrap();
    assert_eq!(inventory.unknown_contents.len(), 1);
    let verdict = judge(Ok(form)).unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
    // A `[copy]` binder permits discarding its value (ownership.md: "Copy
    // and discard"); each specialization still checks its concrete type.
    let source = crate::tests::boundary_calls::typed("machine entry<T [copy]>(value: T) {}");
    let verdict = judge(crate::lowering::elaborate_generic(
        &source,
        crate::tests::boundary_calls::entry(&source),
    ))
    .unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
}

fn u32_value() -> ValueType {
    ValueType::plain(u32_type())
}

#[test]
fn a_copy_bound_permits_replacing_a_field_with_a_borrowed_copy() {
    let source = crate::tests::boundary_calls::typed(
        "data Slot<T [copy]> { value: T; }
         machine entry<T [copy]>(slot: @mutable Slot<T>, fresh: @T) {
             slot.value = $fresh;
         }",
    );
    let verdict = judge(crate::lowering::elaborate_generic(
        &source,
        crate::tests::boundary_calls::entry(&source),
    ))
    .unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
}

#[test]
fn a_copy_bound_permits_replacing_the_selected_array_element() {
    let source = crate::tests::boundary_calls::typed(
        "data Buffer<T [copy]> { items: [T; 2]; }
         machine entry<T [copy]>(buffer: @mutable Buffer<T>, index: u64, fresh: @T)
         requires index < 2 {
             buffer.items[index] = $fresh;
         }",
    );
    let verdict = judge(crate::lowering::elaborate_generic(
        &source,
        crate::tests::boundary_calls::entry(&source),
    ))
    .unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
}

#[test]
fn symbolic_copy_array_writes_require_a_live_index() {
    // A formal index can travel to the caller. A field read may be local
    // to the callee and must retain every potentially affected loan.
    for selector in ["index", "buffer.next"] {
        let source = format!(
            "data Buffer<Value [copy], const Count: u64> {{
                rows: [Value; Count];
                next: u64;
            }}
            machine entry<Value [copy], const Count: u64>(
                buffer: @mutable Buffer<Value, Count>, index: u64, value: Value
            ) reaches none requires {selector} < buffer.rows.length {{
                buffer.rows[{selector}] = value;
            }}"
        );
        let valid = judge(Ok(parameter_form(&source))).unwrap();
        assert!(matches!(valid, RouteVerdict::Accepted(_)), "{valid:?}");
        let invalid = source.replace(&format!("rows[{selector}]"), "rows[Count]");
        let rejected = judge(Ok(parameter_form(&invalid))).unwrap();
        assert!(
            matches!(rejected, RouteVerdict::Rejected { .. }),
            "{rejected:?}"
        );
    }
}

#[test]
fn symbolic_copy_array_writes_preserve_borrowed_rows() {
    let source = r#"
        data File { byte: u8; }
        data Reader<'a> [copy] { state: @'a File; }
        machine replace<Value [copy], const Count: u64>(
            rows: @mutable [Value; Count], index: u64
        ) reaches none requires index < rows.length {
            rows[index] = rows[0];
        }
        machine build_entry() -> u8 {
            mutable old: File = File { byte: 1u8 };
            mutable fresh: File = File { byte: 2u8 };
            let original: Reader = Reader { state: @old };
            let replacement: Reader = Reader { state: @fresh };
            mutable rows: [Reader; 3] = [original, replacement, replacement];
            replace(@mutable rows, 1u64);
            rows[1].state.byte
        }
    "#;
    let valid = crate::tests::build_purpose::judge_build(source).unwrap();
    assert!(matches!(valid, RouteVerdict::Accepted(_)), "{valid:?}");
    for (owner, index) in [("old", 1), ("fresh", 2)] {
        let conflicting = source.replace(
            "rows[1].state.byte",
            &format!("{owner}.byte = 3u8; rows[{index}].state.byte"),
        );
        let rejected = crate::tests::build_purpose::judge_build(&conflicting).unwrap();
        assert!(
            matches!(&rejected, RouteVerdict::Rejected { conflicts, .. }
                if conflicts.iter().any(|row| row.conflict == crate::LoanConflict::ChangeWhileBorrowed)),
            "{rejected:?}"
        );
    }
}

/// One machine with a `u32` result: its formals, contract and statements.
struct Shape {
    parameters: Vec<ValueType>,
    requires: Vec<Proposition>,
    ensures: Vec<Proposition>,
    statements: Vec<Statement>,
}

/// Lowers `machines`; each machine listed in `contracts` is a contract with
/// no body, an application of a generic machine at the entry's type
/// parameters.
fn lowered(machines: Vec<Shape>, contracts: &[u64]) -> crate::lowering::Elaboration {
    let mut bodies: IdTable<MachineId, Body> = IdTable::default();
    let mut signatures: IdTable<MachineId, Signature> = IdTable::default();
    for machine in machines {
        bodies.push(Body {
            assembly_target_requirement: Default::default(),
            slots: machine.parameters.clone(),
            statements: machine.statements,
        });
        signatures.push(Signature {
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            termination_premises: Vec::new(),
            content_ensures: Vec::new(),
            operational: Default::default(),
            parameters: machine.parameters,
            erased: Vec::new(),
            borrowed: Vec::new(),
            result: Some(u32_value()),
            requires: machine.requires,
            ensures: machine.ensures,
            reaches: crate::lowering::Ceiling::Inferred,
            invokes: crate::lowering::Ceiling::Inferred,
            crashes: CrashCeiling::DeclaredNone,
            termination: crate::lowering::Termination::Silent,
            ranking: None,
        });
    }
    let contracts: Vec<MachineId> = contracts.iter().map(|raw| id(*raw)).collect();
    let mut elaboration = crate::lowering::lower_generic(
        id(1),
        &bodies,
        &signatures,
        &IdTable::default(),
        &contracts,
    )
    .unwrap();
    elaboration.applications = contracts;
    elaboration
}

fn item(item_type: ValueType) -> Expression {
    Expression {
        call_context: None,
        kind: ExpressionKind::Slot(0),
        result: Some(item_type),
        source: nowhere(),
    }
}

/// `forward` over an item of `item_type`: `limit` is value 2, the result 3.
fn forward(item_type: ValueType, statements: Vec<Statement>) -> Shape {
    Shape {
        parameters: vec![item_type, u32_value()],
        requires: vec![at_most(2, 10)],
        ensures: vec![at_most(3, 10)],
        statements,
    }
}

/// `relay` over an item of `item_type`, promising `result <= bound`.
fn relay(item_type: ValueType, bound: u128) -> Shape {
    Shape {
        parameters: vec![item_type, u32_value()],
        requires: vec![at_most(2, 10)],
        ensures: vec![at_most(3, bound)],
        statements: vec![returns(strict(
            Strict::Add,
            Expression {
                call_context: None,
                kind: ExpressionKind::Call {
                    required_contract: None,
                    static_reach_binding: None,
                    forwarded_binders: Vec::new(),
                    static_reach_arguments: Vec::new(),
                    proof_arguments: Vec::new(),
                    callee: id::<MachineId>(2).into(),
                    arguments: vec![item(item_type), slot(1, u32_type())],
                    designated: None,
                },
                result: Some(u32_value()),
                source: nowhere(),
            },
            unsigned(1),
        ))],
    }
}

fn checked_once(bound: u128) -> (crate::lowering::Elaboration, Discharge) {
    let mut form = lowered(
        vec![relay(rigid(), bound), forward(rigid(), Vec::new())],
        &[2],
    );
    let found = discharge(&mut form, &mut Default::default()).unwrap();
    (form, found)
}

/// `relay` and `forward` as stage 04 generates them for `item_type`.
fn specialized(item_type: ValueType, bound: u128) -> crate::lowering::Elaboration {
    lowered(
        vec![
            relay(item_type, bound),
            forward(item_type, vec![returns(slot(1, u32_type()))]),
        ],
        &[],
    )
}

#[test]
fn a_body_over_a_type_parameter_is_checked_once_and_carried_to_two_types() {
    // Shows: `relay`'s call requirement, its add and its guarantee are
    // proved once with `item` rigid, from `forward`'s contract alone. The
    // same three proofs are accepted by the kernel in `relay<i32>` and in
    // `relay<bool>`, with no prover started. No proof names `item`.
    let (mut form, found) = checked_once(11);
    let tables = form.tables.machines.get(id(1)).unwrap();
    assert_eq!(
        tables.values.get(id(1)).unwrap().rigid,
        Some(RigidType(0)),
        "the item is a value of the type parameter"
    );
    let proved = verdicts(&form, &found, 1, |kind| !published(kind));
    assert_eq!(proved.len(), 3);
    for (obligation, verdict) in proved {
        assert_kernel_checked(&form, 1, obligation, proof_evidence(verdict));
    }
    for item_type in [ValueType::plain(i32_type()), ValueType::plain(bool_type())] {
        let mut consumer = specialized(item_type, 11);
        let mut activity = ProofSearchActivity::default();
        let generic = crate::prepare_contract_checking(&mut form, &mut activity).unwrap();
        let mut checking = crate::prepare_contract_checking(&mut consumer, &mut activity).unwrap();
        let started = activity.started();
        let verdicts = reverify_specialization(
            &generic,
            &found,
            id(1),
            &mut checking,
            id(1),
            &[],
            &mut activity,
        )
        .unwrap();
        assert_eq!(
            activity.started(),
            started,
            "carrying a proof started a prover"
        );
        assert_eq!(verdicts.len(), 3);
        for (obligation, verdict) in &verdicts {
            assert_kernel_checked(&consumer, 1, *obligation, verdict.as_ref().unwrap());
        }
    }
}

#[test]
fn a_bound_the_callee_does_not_give_is_refused_for_every_type() {
    // Shows the negative twin: `relay` promising `result <= 10` is refused
    // as a generic body, since `forward` gives `result <= 10` before the
    // add. The specialization then has no proof of its guarantee to take,
    // and nothing searches for one.
    let (mut form, found) = checked_once(10);
    let (_, refused) = verdicts(&form, &found, 1, guarantee)[0];
    assert!(matches!(
        refused.as_ref().unwrap_err().reason,
        RefusalReason::Unproved(_)
    ));
    let mut consumer = specialized(ValueType::plain(i32_type()), 10);
    let mut activity = ProofSearchActivity::default();
    let generic = crate::prepare_contract_checking(&mut form, &mut activity).unwrap();
    let mut checking = crate::prepare_contract_checking(&mut consumer, &mut activity).unwrap();
    let started = activity.started();
    let verdicts = reverify_specialization(
        &generic,
        &found,
        id(1),
        &mut checking,
        id(1),
        &[],
        &mut activity,
    )
    .unwrap();
    assert_eq!(activity.started(), started);
    let refusals: Vec<_> = verdicts
        .iter()
        .filter_map(|(_, verdict)| verdict.as_ref().err())
        .collect();
    assert_eq!(refusals.len(), 1);
    assert_eq!(
        refusals[0].reason,
        RefusalReason::Unproved(UnprovedCause::NoDerivation)
    );
}

#[test]
fn nothing_is_proved_from_the_type_a_rigid_value_is_declared_with() {
    // Shows: the lowered form declares a rigid value with a stand-in type,
    // Boolean. A clause written over the item at that type (`item ==
    // false`) is not a fact about a `T`: every obligation that would take
    // it as a hypothesis is refused as outside the route, never proved
    // from it, and so is a goal that names the item.
    let item_is_false = Proposition::Equal(formal(1, bool_type()), ScalarTerm::Boolean(false));
    let assumes = Shape {
        requires: vec![at_most(2, 10), item_is_false.clone()],
        ..relay(rigid(), 11)
    };
    let mut form = lowered(vec![assumes, forward(rigid(), Vec::new())], &[2]);
    let found = discharge(&mut form, &mut Default::default()).unwrap();
    let decided = verdicts(&form, &found, 1, |kind| !published(kind));
    assert_eq!(decided.len(), 3);
    for (_, verdict) in decided {
        assert_eq!(
            verdict.as_ref().unwrap_err().reason,
            RefusalReason::Unsupported
        );
    }
    let promises = Shape {
        ensures: vec![item_is_false],
        ..relay(rigid(), 11)
    };
    let mut form = lowered(vec![promises, forward(rigid(), Vec::new())], &[2]);
    let found = discharge(&mut form, &mut Default::default()).unwrap();
    let (_, verdict) = verdicts(&form, &found, 1, guarantee)[0];
    assert_eq!(
        verdict.as_ref().unwrap_err().reason,
        RefusalReason::Unsupported
    );
}

#[test]
fn one_type_parameter_is_one_type_in_a_specialization() {
    // Shows: `both<T>(left: T, right: T, limit: u32)` is not the body of a
    // machine whose two items have different types, so nothing is carried
    // into one.
    let both = |left: ValueType, right: ValueType| Shape {
        parameters: vec![left, right, u32_value()],
        requires: vec![at_most(3, 10)],
        ensures: vec![at_most(4, 10)],
        statements: vec![returns(slot(2, u32_type()))],
    };
    let mut form = lowered(vec![both(rigid(), rigid())], &[]);
    let found = discharge(&mut form, &mut Default::default()).unwrap();
    let mut carry = |left, right| {
        let mut consumer = lowered(vec![both(left, right)], &[]);
        let mut activity = crate::ProofSearchActivity::default();
        let generic = crate::prepare_contract_checking(&mut form, &mut activity).unwrap();
        let mut checking = crate::prepare_contract_checking(&mut consumer, &mut activity).unwrap();
        reverify_specialization(
            &generic,
            &found,
            id(1),
            &mut checking,
            id(1),
            &[],
            &mut activity,
        )
    };
    let (int, boolean) = (ValueType::plain(i32_type()), ValueType::plain(bool_type()));
    assert_eq!(carry(int, int).unwrap().len(), 1);
    assert_eq!(
        carry(int, boolean).unwrap_err().reason,
        RefusalReason::Unsupported
    );
}

#[test]
fn an_applied_contract_is_left_to_its_own_check_form_only_when_one_is_judged() {
    use crate::verdict::{AppliedContracts, judge_owing};
    // Shows: `relay<T>` relies on `forward<T>`'s `ensures`, which is in
    // `relay`'s form as a row of a machine with no body. Judged alone, the
    // form is undecided, because nothing in it proves that row. Judged in a
    // compilation that also judges `forward`'s own check form, `relay`'s
    // form is accepted on its own three proofs.
    let form = || {
        Ok(lowered(
            vec![relay(rigid(), 11), forward(rigid(), Vec::new())],
            &[2],
        ))
    };
    assert!(matches!(judge(form()).unwrap(), RouteVerdict::FallBack(_)));
    assert!(matches!(
        judge_owing(form(), AppliedContracts::OwnCheckForms).unwrap(),
        RouteVerdict::Accepted(_)
    ));
    // The negative twin: the bound `forward` does not give is still a
    // rejection of `relay`, named at `relay`'s own guarantee.
    let RouteVerdict::Rejected { unproved, .. } = judge_owing(
        Ok(lowered(
            vec![relay(rigid(), 10), forward(rigid(), Vec::new())],
            &[2],
        )),
        AppliedContracts::OwnCheckForms,
    )
    .unwrap() else {
        panic!("a bound the callee does not give must reject the form");
    };
    assert!(unproved.iter().all(|entry| entry.machine == id(1)));
    assert!(!unproved.is_empty());
}

fn rigid_result_transport(
    result: RigidType,
    declared: RigidType,
    promises_placeholder: bool,
) -> terminal_check_tables::Checked<crate::lowering::Elaboration> {
    let input_type = ValueType::Rigid(declared);
    let result_type = ValueType::Rigid(result);
    let mut bodies = IdTable::default();
    let call = Expression {
        call_context: None,
        kind: ExpressionKind::Call {
            callee: id::<MachineId>(2).into(),
            required_contract: None,
            static_reach_binding: None,
            forwarded_binders: Vec::new(),
            static_reach_arguments: Vec::new(),
            proof_arguments: Vec::new(),
            arguments: vec![item(input_type)],
            designated: None,
        },
        result: Some(result_type),
        source: nowhere(),
    };
    for returned in [call, item(input_type)] {
        bodies.push(Body {
            assembly_target_requirement: Default::default(),
            slots: vec![input_type],
            statements: vec![returns(returned)],
        });
    }
    let mut signatures = IdTable::default();
    for (position, output) in [result_type, input_type].into_iter().enumerate() {
        signatures.push(Signature {
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            termination_premises: Vec::new(),
            content_ensures: Vec::new(),
            operational: Default::default(),
            parameters: vec![input_type],
            erased: Vec::new(),
            borrowed: Vec::new(),
            result: Some(output),
            requires: Vec::new(),
            ensures: if position == 0 && promises_placeholder {
                vec![Proposition::Equal(
                    formal(2, bool_type()),
                    ScalarTerm::Boolean(false),
                )]
            } else {
                Vec::new()
            },
            reaches: crate::lowering::Ceiling::Inferred,
            invokes: crate::lowering::Ceiling::Inferred,
            crashes: CrashCeiling::DeclaredNone,
            termination: crate::lowering::Termination::Silent,
            ranking: None,
        });
    }
    crate::lowering::lower_generic(id(1), &bodies, &signatures, &IdTable::default(), &[])
}

#[test]
fn a_call_result_keeps_its_rigid_identity_without_placeholder_facts() {
    let mut form = rigid_result_transport(RigidType(0), RigidType(0), true).unwrap();
    let values = &form.tables.machines.get(id(1)).unwrap().values;
    let result = values
        .iter()
        .find(|(_, row)| {
            matches!(
                row.origin,
                terminal_check_tables::values::ValueOrigin::Operation(_)
            )
        })
        .unwrap()
        .1;
    assert_eq!(result.rigid, Some(RigidType(0)));
    let found = discharge(&mut form, &mut crate::ProofSearchActivity::default()).unwrap();
    let (_, verdict) = verdicts(&form, &found, 1, guarantee)[0];
    assert_eq!(
        verdict.as_ref().unwrap_err().reason,
        RefusalReason::Unsupported
    );
}

#[test]
fn a_call_cannot_relabel_one_rigid_result_as_another() {
    let refusal = rigid_result_transport(RigidType(0), RigidType(1), false).unwrap_err();
    assert!(
        refusal
            .detail
            .contains("changed its declared rigid result type"),
        "{refusal:?}"
    );
}

#[test]
fn a_const_only_generic_form_cannot_publish_its_extra_formal() {
    let source = crate::tests::boundary_calls::typed("machine entry<const N: u64>() -> u64 { N }");
    let form =
        crate::lowering::elaborate_generic(&source, crate::tests::boundary_calls::entry(&source))
            .unwrap();
    assert_eq!(form.value_parameters.get(id(1)), Some(&1));
    let RouteVerdict::Accepted(accepted) = judge(Ok(form)).unwrap() else {
        panic!("the actual const form must be judged before publication")
    };
    assert!(matches!(
        accepted.publish(),
        Err(crate::PublicationError::GenericCheckForm(_))
    ));
    assert!(matches!(
        accepted.publish_invocation(),
        Err(crate::PublicationError::GenericCheckForm(_))
    ));
}

#[test]
fn an_unused_type_binder_still_prevents_generic_form_publication() {
    let source = crate::tests::boundary_calls::typed("machine entry<T>() -> u32 { 7 }");
    let entry = crate::tests::boundary_calls::entry(&source);
    let actual = source.machine_type_parameters(source.machine_by_symbol(entry).unwrap());
    let form = crate::lowering::elaborate_generic(&source, entry).unwrap();
    assert_eq!(
        form.generic_binders,
        actual
            .iter()
            .map(|parameter| parameter.symbol)
            .collect::<Vec<_>>()
    );
    assert_eq!(form.value_parameters.get(id(1)), Some(&0));
    assert!(form.requirements.is_empty());
    assert!(form.tables.machines.iter().all(|(_, machine)| {
        machine
            .values
            .iter()
            .all(|(_, value)| value.rigid.is_none())
    }));
    let RouteVerdict::Accepted(accepted) = judge(Ok(form)).unwrap() else {
        panic!("the actual unused-binder body must first be judged")
    };
    assert!(matches!(
        accepted.publish(),
        Err(crate::PublicationError::GenericCheckForm(_))
    ));
    assert!(matches!(
        accepted.publish_invocation(),
        Err(crate::PublicationError::GenericCheckForm(_))
    ));
}

#[test]
fn an_empty_generic_schema_retains_its_real_binder_without_an_entry() {
    let source = crate::tests::boundary_calls::typed("trait Empty<T> {} machine entry() {} ");
    let declared = source
        .traits()
        .iter()
        .find(|declared| source.symbols.name(declared.symbol) == "Empty")
        .unwrap();
    let mut forms = crate::lowering::elaborate_generic_forms(&source, &[declared.symbol]).unwrap();
    let form = forms.remove(0);
    assert!(form.module.entry.is_none());
    assert!(form.module.machines.is_empty());
    assert_eq!(
        form.generic_binders,
        source
            .trait_type_parameters(declared)
            .iter()
            .map(|parameter| parameter.symbol)
            .collect::<Vec<_>>()
    );
    let RouteVerdict::Accepted(accepted) = judge(Ok(form)).unwrap() else {
        panic!("an empty schema has no body obligation")
    };
    assert!(matches!(
        accepted.publish(),
        Err(crate::PublicationError::GenericCheckForm(_))
    ));
    assert!(matches!(
        accepted.publish_invocation(),
        Err(crate::PublicationError::GenericCheckForm(_))
    ));
}

/// Applied source bodies infer their effects while retaining their public
/// contracts. Their scalar and owned-record results have no borrowed frontier;
/// the byte-view input nevertheless retains its exact backing.
#[test]
fn generic_calls_without_borrowed_results_keep_their_public_storage_contract() {
    let source = crate::tests::boundary_calls::typed(
        r#"
        data Choice [copy] { selected: bool; }
        machine length<T>(bytes: @[u8]) -> u64 { bytes.length }
        machine choose<T>() -> Choice { Choice { selected: true } }
        machine entry<T>(bytes: @[u8]) -> u64 {
            let choice: Choice = choose::<T>();
            length::<T>(bytes)
        }
    "#,
    );
    let form =
        crate::lowering::elaborate_generic(&source, crate::tests::boundary_calls::entry(&source))
            .unwrap();
    for applied in &form.applications {
        assert!(!form.requirements.contains(applied));
        assert!(
            form.module
                .machine(*applied)
                .is_some_and(|body| !body.blocks.is_empty())
        );
    }
    let verdict = judge(Ok(form)).unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
}

#[test]
fn type_applied_recursion_reuses_its_exact_instance_and_refuses_changing_types() {
    let program = r#"
        machine entry<T>(remaining: u64) -> u64
        requires remaining > 0u64
        terminates by remaining
        {
            transition remaining > 1u64 {
                true -> entry::<T>(remaining - 1u64),
                false -> 0u64
            }
        }
    "#;
    let source = crate::tests::boundary_calls::typed(program);
    let form =
        crate::lowering::elaborate_generic(&source, crate::tests::boundary_calls::entry(&source))
            .unwrap();
    assert_eq!(
        form.module.machines.len(),
        1,
        "the recursive tuple reuses its root"
    );
    let verdict = judge(Ok(form)).unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");

    let changing = program.replace(
        "entry::<T>(remaining - 1u64)",
        "entry::<u32>(remaining - 1u64)",
    );
    let source = crate::tests::boundary_calls::typed(&changing);
    let refused =
        crate::lowering::elaborate_generic(&source, crate::tests::boundary_calls::entry(&source))
            .unwrap_err();
    assert!(
        refused
            .detail
            .contains("recursive generic type application changes its arguments"),
        "{refused:?}"
    );

    let mutually_recursive = r#"
machine first<T>(remaining: u64) -> u64
requires remaining > 0u64
terminates by remaining
{
    transition remaining > 1u64 {
        true -> second::<T>(remaining - 1u64),
        false -> 0u64
    }
}
machine second<T>(remaining: u64) -> u64
requires remaining > 0u64
terminates by remaining
{ transition { _ -> first::<T>(remaining) } }
machine entry() -> u64 { first::<u32>(3u64) }
"#;
    let prepare = |text: &str| {
        let typed = crate::preparation::prepare_typed_trees(
            crate::tests::boundary_calls::typed(text),
            &[],
            &[],
        )
        .unwrap();
        let entry = crate::tests::boundary_calls::entry(typed.trees());
        crate::lowering::prepare_compilation(
            &typed,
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
        .expect("fixture must lower to Psi")
        .program
    };
    let verdicts = crate::judge_compilation(prepare(mutually_recursive));
    assert!(
        verdicts
            .iter()
            .all(|verdict| matches!(verdict, Ok(RouteVerdict::Accepted(_)))),
        "{verdicts:?}"
    );
    let stalled =
        mutually_recursive.replace("second::<T>(remaining - 1u64)", "second::<T>(remaining)");
    let refused = crate::judge_compilation(prepare(&stalled));
    assert!(
        refused.iter().any(|verdict| match verdict {
            Ok(RouteVerdict::Rejected { unproved, .. }) => unproved.iter().any(|failure| matches!(
                failure.kind,
                ObligationKind::WellFoundedness { .. } | ObligationKind::RankComparison { .. }
            )),
            _ => false,
        }),
        "the actual non-descending cycle must reject: {refused:?}"
    );
    for missing in [true, false] {
        let mut input = prepare(mutually_recursive);
        let terminal_check_tables::compilation::TerminalCompilation::Prepared(prepared) =
            &mut input
        else {
            panic!("the recursive source must prepare");
        };
        let count = prepared.forms.len();
        let form = prepared
            .forms
            .first_mut()
            .expect("the source retains its generic check forms");
        form.applies = if missing { None } else { Some(vec![count]) };
        let refused = crate::judge_compilation(input);
        assert!(
            refused.iter().any(|verdict| matches!(verdict,
            Err(crate::CompilationRefusal::Elaboration(Refusal {
                reason: RefusalReason::ForeignIdentity, detail, ..
            })) if detail.contains("incomplete dependency roster"))),
            "{refused:?}"
        );
    }
}

#[test]
fn a_real_helper_cannot_supply_an_unresolved_requirements_service_reach() {
    let call = |callee| {
        returns(Expression {
            call_context: None,
            kind: ExpressionKind::Call {
                required_contract: None,
                static_reach_binding: None,
                forwarded_binders: Vec::new(),
                static_reach_arguments: Vec::new(),
                proof_arguments: Vec::new(),
                callee: id::<MachineId>(callee).into(),
                arguments: Vec::new(),
                designated: None,
            },
            result: Some(u32_value()),
            source: nowhere(),
        })
    };
    let mut bodies = IdTable::default();
    let mut signatures = IdTable::default();
    for position in 1..=3 {
        bodies.push(Body {
            assembly_target_requirement: Default::default(),
            slots: Vec::new(),
            statements: match position {
                1 => vec![call(2)],
                2 => vec![call(3)],
                _ => Vec::new(),
            },
        });
        signatures.push(Signature {
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            termination_premises: Vec::new(),
            content_ensures: Vec::new(),
            operational: Default::default(),
            parameters: Vec::new(),
            erased: Vec::new(),
            borrowed: Vec::new(),
            result: Some(u32_value()),
            requires: Vec::new(),
            ensures: Vec::new(),
            reaches: if position == 1 {
                crate::lowering::Ceiling::Authored(Vec::new())
            } else {
                crate::lowering::Ceiling::Inferred
            },
            invokes: crate::lowering::Ceiling::Authored(Vec::new()),
            crashes: CrashCeiling::DeclaredNone,
            termination: crate::lowering::Termination::Silent,
            ranking: None,
        });
    }
    let form =
        crate::lowering::lower_generic(id(1), &bodies, &signatures, &IdTable::default(), &[id(3)])
            .unwrap();
    let verdict = judge(Ok(form)).unwrap();
    let RouteVerdict::Rejected { exceeded, .. } = verdict else {
        panic!("{verdict:?}");
    };
    assert_eq!(exceeded.len(), 1, "{exceeded:?}");
    assert_eq!(exceeded[0].machine, id(1));
    assert_eq!(exceeded[0].axis, crate::ceilings::Axis::Reach);
    assert_eq!(
        exceeded[0].statement,
        "open abstract service reach cannot establish a finite caller reach limit"
    );
}

/// A call with mutable access still writes. Its caller may
/// prove the published postcondition, but cannot retain the old scalar fact.
#[test]
fn a_generic_call_does_not_preserve_a_mutable_inputs_old_value() {
    for promised in [1, 0] {
        let source = crate::tests::boundary_calls::typed(&format!(
            r#"
            machine update<T>(value: @mutable u32) ensures $value == 1u32 {{ $value = 1u32; }}
            machine entry<T>(value: @mutable u32) requires $value == 0u32
                ensures $value == {promised}u32 {{ update::<T>(value); }}
        "#
        ));
        let mut form = crate::lowering::elaborate_generic(
            &source,
            crate::tests::boundary_calls::entry(&source),
        )
        .unwrap();
        // The callee's guarantee is proved with its own implementation, not
        // as the caller's obligation. Inspect this body's proofs independently.
        let mut activity = crate::ProofSearchActivity::default();
        let found = discharge(&mut form, &mut activity).unwrap();
        let root = found.machines.get(id(1)).unwrap();
        assert!(root.conflicts.is_empty(), "{:?}", root.conflicts);
        let (_, guarantee) = verdicts(&form, &found, 1, guarantee)[0];
        if promised == 1 {
            assert!(
                root.verdicts.values().all(Result::is_ok),
                "{:?}",
                root.verdicts
            );
            assert!(root.unestablished().next().is_none());
            assert!(guarantee.is_ok(), "{guarantee:?}");
        } else {
            assert!(
                matches!(
                    guarantee.as_ref().unwrap_err().reason,
                    RefusalReason::Unproved(_)
                ),
                "{guarantee:?}"
            );
        }
    }
}

#[test]
fn mixed_type_and_const_calls_keep_the_complete_tuple_and_contract() {
    for count in [0, 3] {
        let text = format!(
            r#"
            machine keep<T, const Count: u64>(value: @T) -> u64
            requires Count > 0u64
            ensures result == Count
            {{ Count }}
            machine entry<T>(value: @T) -> u64 {{ keep::<T, {count}u64>(value) }}
        "#
        );
        let form = parameter_form(&text);
        let verdict = judge(Ok(form));
        if count == 3 {
            assert!(
                matches!(verdict, Ok(RouteVerdict::Accepted(_))),
                "{verdict:?}"
            );
        } else {
            assert!(
                matches!(&verdict, Ok(RouteVerdict::Rejected {
                    formations, violations, unproved, unestablished, conflicts, exceeded,
                }) if formations.is_empty()
                    && violations.is_empty()
                    && unestablished.is_empty()
                    && conflicts.is_empty()
                    && exceeded.is_empty()
                    && unproved.len() == 1
                    && matches!(unproved[0].kind, ObligationKind::CallRequirement { clause: 0, .. })
                    && unproved[0].statement.contains("cannot prove requires contract for call keep from entry")),
                "the const requirement remains owed: {verdict:?}"
            );
        }
    }
}

#[test]
fn a_guard_after_a_callback_proves_the_call_until_storage_changes() {
    let source = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../../../../../tests/fixtures/calls/run/lifetime_callback_contracts/main.omg"
    ));
    let judge = |source: &str| {
        let typed = crate::preparation::prepare_typed_trees(
            crate::tests::boundary_calls::typed(source),
            &[],
            &[],
        )
        .unwrap();
        let entry = crate::tests::build_purpose::symbol(typed.trees(), "main");
        let prepared = crate::lowering::prepare_compilation(
            &typed,
            crate::tests::build_purpose::roster(
                &[entry],
                &[None],
                source_provenance::DependencyScope::Product,
            ),
            terminal_codec::TerminalPublication::Invocation,
        )
        .expect("fixture must lower to checker input");
        crate::judge_compilation(prepared.program)
    };
    let accepted = judge(source);
    assert!(
        !accepted.is_empty()
            && accepted
                .iter()
                .all(|verdict| matches!(verdict, Ok(RouteVerdict::Accepted(_)))),
        "{accepted:?}"
    );

    // The extra operand writes count after the guard observes it.
    let invalid = source.replace(
        "transition context.valid && context.count <= context.storage.length {",
        "transition context.valid && context.count <= context.storage.length && overwrite(@mutable context) {",
    );
    assert_ne!(source, invalid);
    let rejected = judge(&format!(
        "{invalid}\nmachine overwrite<'input>(context: @mutable Context<'input>) -> bool {{ context.count = 4u64; true }}"
    ));
    assert!(rejected.iter().any(|verdict| matches!(
        verdict,
        Ok(RouteVerdict::Rejected { unproved, .. })
            if unproved.iter().any(|failure| matches!(failure.kind, ObligationKind::CallRequirement { .. })
                && failure.statement.contains("cannot prove requires contract for call checked_remaining from forward"))
    )), "{rejected:?}");
}

#[test]
fn specialized_calls_keep_independent_input_and_result_lifetimes() {
    for arguments in ["value, other", "other, value"] {
        let source = format!(
            r#"
            machine choose<'source, 'other, const Count: u64>(
                value: @'source [u8], other: @'other [u8], spare: @[u8]
            ) -> @'source [u8]
            requires Count > 0u64
            {{ value }}
            machine entry<'left, 'right, 'spare>(
                value: @'left [u8], other: @'right [u8], spare: @'spare [u8]
            ) -> @'left [u8] {{ choose::<3u64>({arguments}, spare) }}
        "#
        );
        let typed = crate::preparation::prepare_typed_trees(
            crate::tests::boundary_calls::typed(&source),
            &[],
            &[],
        )
        .unwrap();
        let entry = crate::tests::boundary_calls::entry(typed.trees());
        let prepared = crate::lowering::prepare_compilation(
            &typed,
            crate::tests::build_purpose::roster(
                &[entry],
                &[None],
                source_provenance::DependencyScope::Product,
            ),
            terminal_codec::TerminalPublication::Invocation,
        )
        .expect("fixture must lower to checker input");
        let verdicts = crate::judge_compilation(prepared.program);
        if arguments == "value, other" {
            assert!(
                !verdicts.is_empty()
                    && verdicts
                        .iter()
                        .all(|verdict| matches!(verdict, Ok(RouteVerdict::Accepted(_)))),
                "{verdicts:?}"
            );
        } else {
            assert!(
                verdicts.iter().any(|verdict| matches!(
                    verdict,
                    Ok(RouteVerdict::Rejected { violations, .. })
                        if violations.iter().any(|v| v.statement.contains("distinct lifetimes")
                            && v.statement.contains("'left") && v.statement.contains("'right"))
                )),
                "the call's result cannot borrow the other input: {verdicts:?}"
            );
        }
    }
}

#[test]
fn generic_callback_applications_keep_the_selected_contract() {
    for reference in ["@T", "@mutable T"] {
        let text = format!(
            r#"
            machine measure<T>(value: {reference}) -> u64 {{ 41u64 }}
            data Measure<T> = machine(value: @T) -> u64;
            machine invoke<T, const Step: Measure<T>>(value: @T) -> u64 {{ Step(value) }}
            machine entry<T>(value: @T) -> u64 {{ invoke::<T, measure<T>>(value) }}
        "#
        );
        let form = callback_form(&text);
        if reference == "@T" {
            let prepared = form.as_ref().expect("the callback call must lower");
            assert!(
                prepared.undeclared.is_empty(),
                "the generic callback contract must be publishable: {:?}",
                prepared
                    .undeclared
                    .iter()
                    .map(|(id, reason)| (
                        *id,
                        prepared.names.get(*id).map(|names| names.machine.as_str()),
                        *reason,
                    ))
                    .collect::<Vec<_>>()
            );
        }
        let verdict = judge(form);
        if reference == "@T" {
            assert!(
                matches!(verdict, Ok(RouteVerdict::Accepted(_))),
                "{verdict:?}"
            );
        } else {
            assert!(
                matches!(&verdict, Err(refusal)
                    if refusal.reason == RefusalReason::ForeignIdentity
                        && refusal.detail == "refinement structural formal has another carrier, access or identity"),
                "a selected callable requiring exclusive access cannot satisfy a shared-input contract: {verdict:?}"
            );
        }
    }
}

#[test]
fn an_open_record_header_retains_its_actual_field_binder() {
    let form = parameter_form(
        r#"
        data Envelope<T> { value: T; }
        machine entry<T>(value: @Envelope<T>) {}
    "#,
    );
    assert_eq!(form.generic_storage.len(), 1);
    let verdict = judge(Ok(form)).unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
}

#[test]
fn a_forwarded_open_record_uses_the_callers_actual_type() {
    let form = parameter_form(
        r#"
        data Envelope<T> { value: T; }
        machine keep<U>(value: @Envelope<U>) {}
        machine entry<T>(value: @Envelope<T>) { keep::<T>(value); }
    "#,
    );
    assert_eq!(form.generic_storage.len(), 1);
    let verdict = judge(Ok(form)).unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
}

#[test]
fn an_open_record_discards_its_affine_unknown_field() {
    let source = crate::tests::boundary_calls::typed(
        r#"
        data Envelope<T> { value: T; }
        machine entry<T>(value: Envelope<T>) {}
    "#,
    );
    let form =
        crate::lowering::elaborate_generic(&source, crate::tests::boundary_calls::entry(&source));
    let verdict = judge(form).unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
}

#[test]
fn forwarded_open_records_cannot_change_their_argument() {
    let source = crate::tests::boundary_calls::typed(
        r#"
        data Envelope<T> { value: T; }
        machine keep<U>(value: @Envelope<U>) {}
        machine entry<T, U>(left: @Envelope<T>, right: @Envelope<U>) { keep::<T>(right); }
    "#,
    );
    let form =
        crate::lowering::elaborate_generic(&source, crate::tests::boundary_calls::entry(&source));
    let verdict = judge(form).unwrap();
    assert!(
        matches!(verdict, RouteVerdict::FallBack(ref refusal)
            if refusal.reason == RefusalReason::Unsupported && refusal.detail.contains("argument types")),
        "the receiving record must retain its actual argument: {verdict:?}"
    );
}

#[test]
fn an_open_record_literal_transfers_its_unknown_field() {
    let form = parameter_form(
        r#"
        data Envelope<T> { before: u32; item: T; after: u32; }
        machine entry<T>(value: T) -> Envelope<T> {
            Envelope { before: 19u32, item: move value, after: 23u32 }
        }
    "#,
    );
    let verdict = judge(Ok(form)).unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
}

#[test]
fn an_open_record_call_requires_its_actual_source_owner() {
    let mut source = crate::tests::boundary_calls::typed(
        r#"
        data Envelope<T> { value: T; }
        machine keep<U>(value: @Envelope<U>) {}
        machine entry<T>(value: @Envelope<T>) { keep::<T>(value); }
    "#,
    );
    let entry = crate::tests::boundary_calls::entry(&source);
    let callee = source
        .machines()
        .iter()
        .find(|machine| machine.name.as_str() == "keep")
        .unwrap()
        .symbol;
    let application = source
        .expression_table
        .static_machine_applications()
        .find(|(_, application)| {
            source
                .machine_by_symbol(application.lexical_owner)
                .or_else(|| source.machine_holding_state(application.lexical_owner))
                .is_some_and(|owner| owner.symbol == entry)
        })
        .expect("the call retains its actual source owner")
        .0;
    source
        .expression_table
        .static_machine_application_mut(application)
        .lexical_owner = callee;
    let refusal = crate::lowering::elaborate_generic(&source, entry).unwrap_err();
    assert_eq!(refusal.reason, RefusalReason::ForeignIdentity);
    assert!(
        refusal
            .detail
            .contains("generic application has another source owner or declaration"),
        "{refusal:?}"
    );
    let caller_span = source.symbols.symbol_provenance_source_span(entry).unwrap();
    assert_eq!(refusal.source_span, Some(caller_span));
}

#[test]
fn closed_callback_applications_prove_the_full_termination_contract() {
    let source = r#"
        data Ticket [linear] { value: u32; }
        machine finish(value: Ticket) -> u32 reaches none {
            let { value as number } = move value;
            number
        }
        data Finish<T> = machine(value: T) -> u32 reaches none;
        machine invoke<T, const Step: Finish<T>>(value: T) -> u32
        reaches none terminates? { Step(move value) }
        machine copy(value: u32) -> u32 reaches none { value }
        machine entry() -> u32 reaches none terminates? {
            let ticket: u32 = invoke::<Ticket, finish>(Ticket { value: 41u32 });
            let scalar: u32 = invoke::<u32, copy>(23u32);
            match ticket == 41u32 && scalar == 23u32 { true -> 0u32, false -> 1u32 }
        }
    "#;
    let negative = source.replace(
        "machine finish(value: Ticket) -> u32 reaches none {\n            let { value as number } = move value;\n            number\n        }",
        "machine finish(value: Ticket) -> u32 reaches none terminates? { finish(move value) }",
    );
    assert_ne!(
        negative, source,
        "the twin must remove actual callback progress"
    );
    let results = [source, negative.as_str()].map(|text| {
        let typed = crate::tests::boundary_calls::typed(text);
        let typed = crate::preparation::prepare_typed_trees(typed, &[], &[])
            .expect("the closed application must retain its required contract");
        let entry = crate::tests::boundary_calls::entry(typed.trees());
        let compilation = crate::lowering::prepare_compilation(
            &typed,
            crate::lowering::Compilation {
                calling: None,
                providers: None,
                declaration_metadata: &[],
                entries: &[entry],
                subjects: &[None],
                purpose: source_provenance::DependencyScope::Product,
                selected: &[],
                bindings: &[],
                supplies: &[],
            },
            terminal_codec::TerminalPublication::Portable,
        )
        .expect("fixture must lower to Psi");
        let verdicts = crate::judge_compilation(compilation.program);
        for (position, verdict) in verdicts.iter().enumerate() {
            match verdict {
                Ok(RouteVerdict::Accepted(_)) => eprintln!("judgment {position}: accepted"),
                refused => eprintln!("judgment {position}: {refused:?}"),
            }
        }
        crate::tests::entryless::whole_subject_result(verdicts)
    });
    for (name, result) in ["terminating callback", "unranked callback"]
        .into_iter()
        .zip(&results)
    {
        match result {
            Ok(RouteVerdict::Accepted(_)) => eprintln!("{name}: accepted"),
            refusal => eprintln!("{name}: {refusal:?}"),
        }
    }
    let Ok(RouteVerdict::Accepted(accepted)) = &results[0] else {
        panic!("{:?}", results[0]);
    };
    accepted
        .publish()
        .expect("a closed callback application must publish executable Terminal Psi");
    assert!(
        matches!(
            &results[1],
            Err(crate::CompilationRefusal::Elaboration(refusal))
                if refusal.reason == RefusalReason::Conflict
                    && refusal.detail == "selected machine has no published callable termination guarantee"
        ) || matches!(
            &results[1],
            Ok(RouteVerdict::Rejected { violations, .. })
                if violations.iter().any(|row| row.statement.contains(
                    "omits `terminates`, and its binder promises termination"
                ))
        ),
        "the selected callback must prove the binder's progress promise: {:?}",
        results[1]
    );
}

#[test]
fn an_unused_closed_callback_still_proves_its_type_requirement() {
    let source = r#"
        machine selected<T>(value: T) -> T requires T == u8 { move value }
        data Transform<T> = machine(value: T) -> T;
        machine consume<T, const Step: Transform<T>>(value: T) -> T {
            move value
        }
        machine entry() -> u8 { consume::<u8, selected<u8>>(7u8) }
    "#;
    let negative = source.replace("requires T == u8", "requires T == bool");
    assert_ne!(source, negative, "the twin changes only the required type");
    let results = [source, negative.as_str()].map(|text| {
        let typed = crate::tests::boundary_calls::typed(text);
        let typed = crate::preparation::prepare_typed_trees(typed, &[], &[])
            .expect("preparation retains the callback for contract checking");
        let entry = crate::tests::boundary_calls::entry(typed.trees());
        let compilation = crate::lowering::prepare_compilation(
            &typed,
            crate::lowering::Compilation {
                calling: None,
                providers: None,
                declaration_metadata: &[],
                entries: &[entry],
                subjects: &[None],
                purpose: source_provenance::DependencyScope::Product,
                selected: &[],
                bindings: &[],
                supplies: &[],
            },
            terminal_codec::TerminalPublication::Portable,
        )
        .expect("fixture must lower to Psi");
        crate::tests::entryless::whole_subject_result(crate::judge_compilation(compilation.program))
    });
    for (name, result) in ["matching callback type", "false callback type requirement"]
        .into_iter()
        .zip(&results)
    {
        match result {
            Ok(RouteVerdict::Accepted(_)) => eprintln!("{name}: accepted"),
            refusal => eprintln!("{name}: {refusal:?}"),
        }
    }
    let Ok(RouteVerdict::Accepted(accepted)) = &results[0] else {
        panic!("{:?}", results[0]);
    };
    accepted
        .publish()
        .expect("the valid closed callback can publish executable Terminal Psi");
    // The consumer never calls Step, so no concrete call can substitute for
    // proving that its selection admits every input the binder permits.
    let Ok(RouteVerdict::Rejected { violations, .. }) = &results[1] else {
        panic!(
            "the false callback type requirement must reject its selection: {:?}",
            results[1]
        );
    };
    let [violation] = violations.as_slice() else {
        panic!("the callback's type requirement must be the one failed rule: {violations:?}");
    };
    assert!(violation.statement.starts_with(
        "the type arguments of this application do not meet its requirement `type == type`:"
    ));
    assert!(
        violation
            .statement
            .contains("while reading the signature of `selected$specialized$")
    );
    let requirement = negative.find("T == bool").unwrap();
    assert_eq!(
        violation
            .site
            .expect("the failed requirement has its source location")
            .span,
        source_text::Span::new(requirement + 2, requirement + 4),
    );
}

fn callback_form(text: &str) -> Checked<crate::lowering::Elaboration> {
    let source = crate::tests::boundary_calls::typed(text);
    let source = crate::preparation::prepare_typed_trees(source, &[], &[])
        .expect("the real preparation stage retains the callback application");
    crate::lowering::elaborate_generic(
        source.trees(),
        crate::tests::boundary_calls::entry(source.trees()),
    )
}

const CALLBACK_REACH: &str = r#"
    boundary trait Output {}
    machine measure<T>(value: @T) -> u64 { 41u64 }
    data Measure<T> = machine(value: @T) -> u64;
    machine invoke<T, const Step: Measure<T>>(value: @T) -> u64 { Step(value) }
    machine relay<T>(value: @T) -> u64 { invoke::<T, measure<T>>(value) }
    machine entry<T>(value: @T) -> u64 reaches none { relay::<T>(value) }
"#;

#[test]
fn an_unused_selected_callback_must_fit_its_authored_service_ceiling() {
    let source = r#"
        boundary trait Console {}
        boundary trait Extra {}
        data Transform = machine(value: u64) -> u64 reaches Console;
        machine selected(value: u64) -> u64 reaches Console { value }
        machine invoke<const F: Transform>(value: u64) -> u64 { value }
        machine main() -> u64 { invoke::<selected>(7u64) }
    "#;
    let accepted = crate::tests::entryless::whole_subject_result(judge_prepared_source(source));
    assert!(
        matches!(accepted, Ok(RouteVerdict::Accepted(_))),
        "{accepted:?}"
    );

    let negative = source.replace("reaches Console { value }", "reaches Extra { value }");
    let rejected = crate::tests::entryless::whole_subject_result(judge_prepared_source(&negative));
    assert!(
        matches!(&rejected, Ok(RouteVerdict::Rejected { violations, .. })
            if violations.iter().any(|row| row.statement ==
                "a selected static callback exceeds its authored reach bound: it reaches `Extra` but the requirement permits `Console`")),
        "{rejected:?}"
    );
}

#[test]
fn a_static_callback_uses_its_published_reach_at_the_call() {
    for reaches_output in [false, true] {
        let text = if reaches_output {
            CALLBACK_REACH.replace(
                "machine measure<T>(value: @T) -> u64",
                "machine measure<T>(value: @T) -> u64 reaches Output",
            )
        } else {
            CALLBACK_REACH.to_owned()
        };
        let form = callback_form(&text).expect("the callback must lower");
        assert!(form.undeclared.is_empty(), "{:?}", form.undeclared);
        let verdict = judge(Ok(form)).unwrap();
        if reaches_output {
            assert!(
                matches!(&verdict, RouteVerdict::Rejected { exceeded, .. }
                if exceeded.iter().any(|row| row.axis == crate::ceilings::Axis::Reach)),
                "a pure body cannot narrow its published Output promise: {verdict:?}"
            );
        } else {
            let RouteVerdict::Accepted(accepted) = verdict else {
                panic!("{verdict:?}")
            };
            assert!(matches!(
                accepted.publish(),
                Err(crate::PublicationError::GenericCheckForm(_))
            ));
        }
    }
}

#[test]
fn a_nested_generic_callback_uses_its_selected_reach_for_refinement() {
    let text = r#"
        boundary trait Output {}
        machine measure<Element>(items: @[Element]) -> u64 { 41u64 }
        data PickFn<Element> = machine(items: @[Element]) -> u64;
        machine layer<const Pick: PickFn<Element>, Element>(items: @[Element]) -> u64
        { Pick(items) }
        data ReadFn<Payload> = machine(value: @Payload) -> u64 reaches none;
        machine invoke<const Read: ReadFn<Payload>, Payload>(value: @Payload) -> u64
        { Read(value) }
        public machine entry<Element>(items: @[Element]) -> u64 {
            invoke::<layer<measure<Element>,Element>>(items)
        }
        machine main() {
            let bytes: [u8; 2] = [7u8, 31u8];
            let measured: u64 = entry::<u8>(@bytes[..]);
        }
    "#;
    let form = callback_form(text).unwrap();
    assert!(
        form.static_reach_applications
            .iter()
            .flat_map(|row| &row.arguments)
            .any(|argument| !argument.arguments.is_empty())
    );
    let mut wrong = form.clone();
    let argument = wrong
        .static_reach_applications
        .iter_mut()
        .flat_map(|row| &mut row.arguments)
        .find(|argument| !argument.arguments.is_empty())
        .unwrap();
    argument.arguments[0].conformance = argument.conformance;
    assert!(
        judge(Ok(wrong)).is_err(),
        "a different checked application cannot close the callback"
    );
    let verdict = judge(Ok(form)).unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");

    let effectful = text.replace(
        "machine measure<Element>(items: @[Element]) -> u64",
        "machine measure<Element>(items: @[Element]) -> u64 reaches Output",
    );
    // An applied template cannot prove a crash-free promise from its fixed
    // routes when the actual selected callback can trap. Lower with explicit
    // `crashes? Trap`, then open the inner requirement and close the outer
    // receiving contract after lowering to exercise `check_deferred_callback_crashes`.
    let crash = text
        .replace("u64 { 41u64 }", "u64 crashes Trap { crash Trap; }")
        .replace(
            "data PickFn<Element> = machine(items: @[Element]) -> u64;",
            "data PickFn<Element> = machine(items: @[Element]) -> u64 crashes? Trap;",
        )
        .replace(
            "machine layer<const Pick: PickFn<Element>, Element>(items: @[Element]) -> u64",
            "machine layer<const Pick: PickFn<Element>, Element>(items: @[Element]) -> u64 crashes? Trap",
        )
        .replace(
            "data ReadFn<Payload> = machine(value: @Payload) -> u64 reaches none;",
            "data ReadFn<Payload> = machine(value: @Payload) -> u64 reaches none crashes? Trap;",
        )
        .replace(
            "machine invoke<const Read: ReadFn<Payload>, Payload>(value: @Payload) -> u64",
            "machine invoke<const Read: ReadFn<Payload>, Payload>(value: @Payload) -> u64 crashes? Trap",
        )
        .replace(
            "public machine entry<Element>(items: @[Element]) -> u64 {",
            "public machine entry<Element>(items: @[Element]) -> u64 crashes? Trap {",
        )
        .replace("machine main() {", "machine main() crashes? Trap {");
    let mut crash = callback_form(&crash).expect("matching crash routes permit lowering");
    let outer = crash
        .static_reach_applications
        .iter()
        .flat_map(|row| &row.arguments)
        .find(|argument| !argument.arguments.is_empty())
        .unwrap()
        .clone();
    let inner_requirement = outer.arguments[0].requirement;
    crash
        .module
        .machines
        .iter_mut()
        .find(|machine| machine.id == inner_requirement)
        .unwrap()
        .contract
        .declared_crash_routes = None;
    let outer_required = &mut crash.static_conformances[outer.conformance as usize].required;
    outer_required.crash_policy = semantic_vocabulary::CallableCrashPolicy::Closed;
    outer_required.proof.crash_routes.clear();
    let refusal = crate::static_contracts::admit(&crash).unwrap_err();
    assert_eq!(
        refusal.detail,
        "the nested callback's crash routes need coverage at its invocation"
    );

    // Lower with an upper bound that genuinely permits Output. Tighten the
    // exact outer question after lowering to exercise this checker directly.
    let allowed = effectful.replace("u64 reaches none;", "u64 reaches Output;");
    let mut effectful = callback_form(&allowed).expect("the nested callback may reach Output");
    let selected = effectful
        .static_reach_applications
        .iter()
        .flat_map(|row| &row.arguments)
        .find(|argument| !argument.arguments.is_empty())
        .unwrap()
        .conformance;
    effectful.static_conformances[selected as usize]
        .envelope
        .service_reach = terminal_check_tables::contracts::StaticServiceCeiling::Closed(Vec::new());
    let refusal = crate::static_contracts::admit(&effectful).unwrap_err();
    assert_eq!(refusal.reason, RefusalReason::Conflict, "{refusal:?}");
    assert_eq!(
        refusal.detail,
        "implementation exceeds the static requirement's authored service ceiling"
    );
}

#[test]
fn an_unselected_callback_cannot_prove_an_empty_reach_ceiling() {
    let verdict = judge(callback_form(
        r#"
        data Measure<T> = machine(value: @T) -> u64;
        machine entry<T, const Step: Measure<T>>(value: @T) -> u64
        reaches none { Step(value) }
    "#,
    ))
    .unwrap();
    let RouteVerdict::Rejected { exceeded, .. } = verdict else {
        panic!("{verdict:?}")
    };
    assert_eq!(exceeded.len(), 1, "{exceeded:?}");
    assert_eq!(exceeded[0].axis, crate::ceilings::Axis::Reach);
    assert!(
        exceeded[0]
            .statement
            .contains("open abstract service reach cannot establish a finite caller reach limit"),
        "{exceeded:?}"
    );
}

#[test]
fn forwarding_an_open_callback_keeps_the_callers_exact_projection() {
    use terminal_check_tables::contracts::StaticImplementation;
    let source = "data Read = machine() -> i32;
        machine inner<const G: Read>() -> i32 { G() }
        machine entry<const F: Read>() -> i32 { inner::<F>() }";
    let form = callback_form(source).expect("the uninstantiated wrapper must lower");
    let verdict = judge(Ok(form.clone())).unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");

    // `Read` omits `reaches`, so the forwarded callback has open service reach.
    // A receiving requirement closed after lowering cannot bound its reach.
    let mut closed = form.clone();
    closed
        .static_conformances
        .iter_mut()
        .find(|question| matches!(question.implementation, StaticImplementation::Parameter(_)))
        .unwrap()
        .envelope
        .service_reach = terminal_check_tables::contracts::StaticServiceCeiling::Closed(Vec::new());
    assert!(
        judge(Ok(closed)).is_err(),
        "an open forwarded callback cannot meet a closed reach requirement"
    );

    let mut changed = form;
    let question = changed
        .static_conformances
        .iter_mut()
        .find_map(|question| {
            if let StaticImplementation::Parameter(parameter) = &mut question.implementation {
                Some(parameter)
            } else {
                None
            }
        })
        .expect("the wrapper forwards the open parameter supplied by its caller");
    question.parameter += 1;
    let refusal = judge(Ok(changed)).unwrap_err();
    assert_eq!(
        refusal.reason,
        RefusalReason::ForeignIdentity,
        "{refusal:?}"
    );
}

#[test]
fn static_callback_dependencies_cannot_change_their_source_or_selection() {
    for mutation in 0..6 {
        let mut form = callback_form(CALLBACK_REACH).expect("the callback must lower");
        match mutation {
            0 => form.static_reach_applications[0].arguments[0].conformance = u32::MAX,
            1 => {
                form.static_reach_applications[0].arguments[0].selected =
                    form.static_reach_applications[0].caller
            }
            2 => form
                .static_reach_summaries
                .iter_mut()
                .find(|row| !row.term.parameters.is_empty())
                .unwrap()
                .term
                .parameters
                .clear(),
            3 => {
                form.generic_callable_declarations
                    .iter_mut()
                    .find(|row| !row.projections.is_empty())
                    .unwrap()
                    .projections[0]
                    .parameter += 1
            }
            4 => form.generic_callable_declarations.clear(),
            5 => form.generic_callable_declarations[0]
                .envelope
                .invocations
                .push(terminal_psi::TerminalCallableInvocation::Parameter(99)),
            _ => unreachable!(),
        }
        let refusal = judge(Ok(form)).unwrap_err();
        assert_eq!(
            refusal.reason,
            RefusalReason::ForeignIdentity,
            "mutation {mutation}: {refusal:?}"
        );
    }
}

#[test]
fn a_runtime_callback_remains_finite_beside_an_open_static_requirement() {
    let text = r#"
        data Observe = machine(value: u64) -> u64 reaches none;
        data PrepareFn = machine();
        machine entry<const Prepare: PrepareFn>(f: Observe) -> u64
        { Prepare(); f(47u64) }
    "#;
    let form = callback_form(text).expect("the runtime callback has an explicit finite contract");
    assert_eq!(form.module.execution.callables.contracts.len(), 1);
    assert!(
        form.module.execution.callables.contracts[0]
            .envelope
            .service_reach
            .is_empty()
    );
    let generic = form
        .generic_callable_declarations
        .iter()
        .find(|row| !row.reach.parameters.is_empty())
        .expect("the static requirement contributes open callback reach");
    let scope = &form.module.scalars.scalar_applications.proof_scope;
    let callable = terminal_psi::TargetMachineCallable::Machine(generic.machine);
    assert!(
        scope.callable_declaration(callable).is_none(),
        "checking the generic body must not publish an executable callable"
    );
    let verdict = judge(Ok(form)).unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");

    let finite = text.replace(" -> u64\n        {", " -> u64 reaches none\n        {");
    let verdict = judge(callback_form(&finite)).unwrap();
    assert!(
        matches!(&verdict, RouteVerdict::Rejected { exceeded, .. }
        if exceeded.iter().any(|entry| entry.axis == crate::ceilings::Axis::Reach
            && entry.statement.contains("open abstract service reach cannot establish a finite caller reach limit"))),
        "the static callback still has open reach: {verdict:?}"
    );
    let omitted = text.replace("u64 reaches none;", "u64;");
    let refusal = callback_form(&omitted).unwrap_err();
    assert!(
        refusal.detail.contains("open service ceiling"),
        "{refusal:?}"
    );
}

#[test]
fn open_callback_reach_keeps_known_invocation_limits() {
    let text = CALLBACK_REACH
        .replace(
            "boundary trait Output {}",
            "boundary trait Output {} boundary trait Other {}",
        )
        .replace(
            "machine measure<T>",
            "machine fixed() reaches Output invokes Output {} machine measure<T>",
        )
        .replace("{ Step(value) }", "{ fixed(); Step(value) }")
        .replace(
            "reaches none { relay",
            "reaches Output invokes Output { relay",
        );
    for permits_entry in [true, false] {
        let source = if permits_entry {
            text.clone()
        } else {
            text.replace(
                "reaches Output invokes Output { relay",
                "reaches Output invokes Other { relay",
            )
        };
        let form = callback_form(&source).expect("the invocation contracts must lower");
        if permits_entry {
            let mut foreign_ordinal = form.clone();
            let declaration = foreign_ordinal
                .generic_callable_declarations
                .iter_mut()
                .find(|row| !row.envelope.invocations.is_empty())
                .unwrap();
            declaration.envelope.invocations.push(
                terminal_psi::TerminalCallableInvocation::Parameter(u32::MAX),
            );
            declaration.envelope.invocations.sort();
            let refusal = judge(Ok(foreign_ordinal)).unwrap_err();
            assert_eq!(refusal.reason, RefusalReason::ForeignIdentity);
            assert_eq!(
                refusal.detail,
                "generic callable contract does not commit its complete reach dependency"
            );
            let mut changed = form.clone();
            changed
                .generic_callable_declarations
                .iter_mut()
                .find(|row| !row.envelope.invocations.is_empty())
                .unwrap()
                .envelope
                .invocations
                .clear();
            let refusal = judge(Ok(changed)).unwrap_err();
            assert_eq!(refusal.reason, RefusalReason::ForeignIdentity);
            assert!(
                refusal
                    .detail
                    .contains("generic checking header changes its published invocation row"),
                "{refusal:?}"
            );
        }
        let verdict = judge(Ok(form)).unwrap();
        if permits_entry {
            assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
        } else {
            assert!(
                matches!(&verdict, RouteVerdict::Rejected { exceeded, .. }
                if exceeded.iter().any(|row| row.axis == crate::ceilings::Axis::Entries)),
                "the fixed helper's published entry remains owed: {verdict:?}"
            );
        }
    }
}

#[test]
fn a_generic_case_constructor_transfers_its_unknown_payload() {
    let form = parameter_form(
        r#"
        data Outcome<T> { case Missing; case Present(item: T); }
        machine entry<T>(value: T) -> Outcome<T> { Outcome::Present { item: move value } }
    "#,
    );
    let verdict = judge(Ok(form)).unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
}

#[test]
fn a_generic_empty_case_has_no_live_payload_contents() {
    let form = parameter_form(
        r#"
        data Outcome<T> { case Missing; case Present(item: T); }
        machine entry<T>() -> Outcome<T> { Outcome::Missing }
    "#,
    );
    let verdict = judge(Ok(form.clone())).unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
    let machine = &form.module.machines[0];
    let result = machine.result.structural().unwrap();
    let graph = terminal_semantics::descriptor_results::terminal_borrowed_storage_graph_from(
        &form.module,
        [machine.id],
        &[],
    )
    .unwrap();
    let mut analysis =
        terminal_semantics::descriptor_results::DescriptorAnalysis::with_reference_slots(
            &form.module.types.structural_types,
            &graph,
        );
    let contents = analysis.result_contents(&form.module, machine.id).unwrap();
    assert!(
        terminal_semantics::reference_result_contents(
            &form.module.types.structural_types,
            &machine.structural_parameters,
            result,
            &contents,
        )
        .is_ok()
    );
    let mut types = form.module.types.structural_types.clone();
    let mut foreign = types
        .iter()
        .find(|row| row.id == result.structural_type)
        .unwrap()
        .clone();
    foreign.id = semantic_vocabulary::StructuralTypeId::new(
        types.iter().map(|row| row.id.get()).max().unwrap() + 1,
    )
    .unwrap();
    let mut wrong = result.clone();
    wrong.structural_type = foreign.id;
    types.push(foreign);
    assert_eq!(
        terminal_semantics::reference_result_contents(
            &types,
            &machine.structural_parameters,
            &wrong,
            &contents,
        ),
        Err("unknown result contents repeat or omit their origins")
    );
}

#[test]
fn an_empty_result_case_discards_an_affine_unknown_argument() {
    let source = crate::tests::boundary_calls::typed(
        r#"
        data Outcome<T> { case Missing; case Present(item: T); }
        machine entry<T>(value: T) -> Outcome<T> { Outcome::Missing }
    "#,
    );
    let form =
        crate::lowering::elaborate_generic(&source, crate::tests::boundary_calls::entry(&source));
    let verdict = judge(form).unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
}

#[test]
fn generic_case_reconstruction_preserves_both_empty_and_live_payloads() {
    let form = parameter_form(
        r#"
        data Outcome<T> { case Missing; case Present(item: T); }
        machine entry<T>(value: Outcome<T>) -> Outcome<T> {
            transition value {
                Outcome::Missing -> Outcome::Missing,
                Outcome::Present { item } -> Outcome::Present { item: move item }
            }
        }
    "#,
    );
    let verdict = judge(Ok(form)).unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
}

#[test]
fn a_nested_generic_constructor_keeps_its_argument_contents() {
    let source = crate::tests::boundary_calls::typed(
        r#"
        data Outcome<T> { case Missing; case Present(item: T); }
        machine entry<T>(value: T) -> Outcome<T> {
            commit(move value)
            machine commit(value: T) -> Outcome<T> {
                Outcome::Present { item: move value }
            }
        }
    "#,
    );
    let source = crate::preparation::prepare_typed_trees(source, &[], &[]).unwrap();
    let form = crate::lowering::elaborate_generic(
        source.trees(),
        crate::tests::boundary_calls::entry(source.trees()),
    );
    let verdict = judge(form).unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
}

#[test]
fn a_closed_sum_keeps_its_case_for_conditional_payload_disposal() {
    let source = crate::tests::boundary_calls::typed(
        r#"
        data Ticket [linear] { number: u64; }
        data Outcome<T> { case Missing; case Present(item: T); }
        machine entry(value: Outcome<Ticket>) -> u64 {
            transition value {
                Outcome::Missing -> 0u64,
                Outcome::Present { item } -> consume(move item)
            }
        }
        machine consume(item: Ticket) -> u64 { let { number } = move item; number }
    "#,
    );
    let source = crate::preparation::prepare_typed_trees(source, &[], &[]).unwrap();
    let form = crate::lowering::elaborate_closure(
        source.trees(),
        crate::tests::boundary_calls::entry(source.trees()),
    );
    let verdict = judge(form).unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
}

#[test]
fn a_known_empty_case_keeps_its_cleanup_membership() {
    let source = crate::tests::boundary_calls::typed(
        r#"
        data Ticket [linear] { number: u64; }
        data Outcome<T> { case Missing; case Present(item: T); }
        machine entry() -> u64 {
            let value: Outcome<Ticket> = Outcome::Missing;
            transition value {
                Outcome::Missing -> 0u64,
                Outcome::Present { item } -> consume(move item)
            }
        }
        machine consume(item: Ticket) -> u64 { let { number } = move item; number }
    "#,
    );
    let source = crate::preparation::prepare_typed_trees(source, &[], &[]).unwrap();
    let form = crate::lowering::elaborate_closure(
        source.trees(),
        crate::tests::boundary_calls::entry(source.trees()),
    );
    let verdict = judge(form).unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
}

#[test]
fn sibling_helpers_keep_the_same_static_binders_and_entry_contract() {
    for requires in ["requires Count > 0u64", ""] {
        let text = format!(
            r#"
            public machine entry<const Count: u64>(pick: bool) -> u64
            {requires}
            {{
                first(pick)
                machine first(pick: bool) -> u64
                requires Count > 0u64
                {{
                    transition pick {{ true -> second(), false -> 0u64 }}
                }}
                machine second() -> u64
                requires Count > 0u64
                {{ Count }}
            }}
            "#
        );
        let verdict = judge(Ok(parameter_form(&text)));
        if requires.is_empty() {
            assert!(
                matches!(&verdict, Ok(RouteVerdict::Rejected { unproved, .. })
                    if unproved.iter().any(|obligation|
                        matches!(obligation.kind, ObligationKind::CallRequirement { .. }))),
                "the sibling's contract remains owed: {verdict:?}"
            );
        } else {
            assert!(
                matches!(verdict, Ok(RouteVerdict::Accepted(_))),
                "{verdict:?}"
            );
        }
    }
}

#[test]
fn a_nominal_const_extent_keeps_its_checking_input() {
    let form = parameter_form(
        r#"
        data Buffer<const Count: u64> { bytes: [u8; Count]; }
        machine entry<const N: u64>(value: @Buffer<N>) -> u64 { N }
    "#,
    );
    let verdict = judge(Ok(form)).unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
}

#[test]
fn a_finite_family_keeps_the_runtime_conjunct_of_its_requirement() {
    let program = r#"
        machine entry<Element>(items: @[Element], limit: u64) -> u64
        requires limit <= 10u64 && (Element == u32 || Element == bool)
        ensures result <= 10u64
        {
            limit
        }
    "#;
    for (program, accepts) in [
        (program.to_owned(), true),
        (program.replace("limit <= 10u64 && ", ""), false),
    ] {
        let source = crate::tests::boundary_calls::typed(&program);
        let forms = crate::lowering::elaborate_generic_forms(
            &source,
            &[crate::tests::boundary_calls::entry(&source)],
        )
        .expect("the full requirement contains a complete finite family");
        assert_eq!(forms.len(), 2);
        for form in forms {
            let verdict = judge(Ok(form)).unwrap();
            if accepts {
                assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
            } else {
                let RouteVerdict::Rejected { unproved, .. } = verdict else {
                    panic!("the missing runtime bound must reject: {verdict:?}");
                };
                assert!(
                    unproved.iter().any(|failure| matches!(
                        failure.kind,
                        ObligationKind::NormalGuarantee { .. }
                    )),
                    "{unproved:?}"
                );
            }
        }
    }
}

#[test]
fn lexical_siblings_keep_captured_types_and_callee_requirements() {
    let program = r#"
        machine entry<Kind>(limit: u32) -> u32
        requires limit <= 10u32
        ensures result <= 10u32
        {
            first(limit)
            machine first(limit: u32) -> u32
            requires limit <= 10u32
            ensures result <= 10u32
            {
                second(limit)
            }
            machine second(limit: u32) -> u32
            requires limit <= 10u32
            ensures result <= 10u32
            {
                limit
            }
        }
    "#;
    for (program, accepts) in [
        (program.to_owned(), true),
        (
            program.replace(
                "machine second(limit: u32) -> u32\n            requires limit <= 10u32",
                "machine second(limit: u32) -> u32\n            requires limit <= 9u32",
            ),
            false,
        ),
    ] {
        let source = crate::tests::boundary_calls::typed(&program);
        let form = crate::lowering::elaborate_generic(
            &source,
            crate::tests::boundary_calls::entry(&source),
        )
        .expect("the sibling's complete captured type tuple is available");
        let verdict = judge(Ok(form)).unwrap();
        if accepts {
            assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
        } else {
            let RouteVerdict::Rejected { unproved, .. } = verdict else {
                panic!("the stronger callee requirement must reject: {verdict:?}");
            };
            assert!(
                unproved
                    .iter()
                    .any(|failure| matches!(failure.kind, ObligationKind::CallRequirement { .. })),
                "{unproved:?}"
            );
        }
    }
}

/// Renaming and permuting binders across calls does not hide a complete
/// classifier. Nominal applications retain every source type argument.

#[test]
fn a_forwarded_classifier_partitions_its_callers_exact_type_binder() {
    let source = crate::tests::boundary_calls::typed(
        r#"
        data Choice [copy] { selected: bool; }
        data Marker { value: u32; }
        data Tag<T> { value: u32; }
        machine classify<First, Second>() -> Choice {
            transition {
                Second == u32 || Second == i32 || Second == bool -> Choice { selected: true },
                Second == Marker -> Choice { selected: false },
                Second == Tag<u32> -> Choice { selected: true },
                Second == Tag<u64> -> Choice { selected: false },
                _ -> Choice { selected: false }
            }
        }
        machine relay<Left, Right>() -> Choice { classify::<Right, Left>() }
        machine entry<Unused, Item>() -> Choice { relay::<Item, Unused>() }
    "#,
    );
    let forms = crate::lowering::elaborate_generic_forms(
        &source,
        &[crate::tests::boundary_calls::entry(&source)],
    )
    .expect("the callee's source partition follows its exact forwarded binder");
    assert_eq!(
        forms.len(),
        7,
        "six distinct closed types and the opaque remainder"
    );
    for form in forms {
        assert_eq!(form.applications.len(), 2);
        let verdict = judge(Ok(form)).unwrap();
        assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
    }
}

#[test]
fn a_forwarded_partition_does_not_invert_type_constructors_or_mix_binders() {
    for (program, expected) in [
        (
            r#"
            data Wrapped<T> { value: u32; }
            machine classify<Kind>() -> bool {
                transition { Kind == u32 -> true, _ -> false }
            }
            machine entry<T>() -> bool { classify::<Wrapped<T>>() }
            "#,
            "static partition cannot invert a constructed type argument",
        ),
        (
            r#"
            machine classify<Left, Right>() -> bool {
                transition { Left == u32 -> true, Right == bool -> true, _ -> false }
            }
            machine entry<T, U>() -> bool { classify::<U, T>() }
            "#,
            "static partition over independent type binders",
        ),
    ] {
        let source = crate::tests::boundary_calls::typed(program);
        let refused = crate::lowering::elaborate_alternatives(
            &source,
            crate::tests::boundary_calls::entry(&source),
        )
        .unwrap_err();
        assert_eq!(refused.reason, RefusalReason::Unsupported);
        assert!(refused.detail.contains(expected), "{refused:?}");
    }
}

#[test]
fn a_forwarded_partition_refuses_another_calls_source_application() {
    let mut source = crate::tests::boundary_calls::typed(
        r#"
        machine classify<Kind>() -> bool {
            transition { Kind == u32 -> true, _ -> false }
        }
        machine entry<T>() -> bool { classify::<T>() }
    "#,
    );
    let entry = crate::tests::boundary_calls::entry(&source);
    let callee = source
        .machines()
        .iter()
        .find(|machine| machine.name.as_str() == "classify")
        .unwrap()
        .symbol;
    let application = source
        .expression_table
        .static_machine_applications()
        .find(|(_, application)| {
            source
                .machine_by_symbol(application.lexical_owner)
                .or_else(|| source.machine_holding_state(application.lexical_owner))
                .is_some_and(|owner| owner.symbol == entry)
        })
        .expect("the ordinary call has a retained supplying owner")
        .0;
    source
        .expression_table
        .static_machine_application_mut(application)
        .lexical_owner = callee;
    let refused = crate::lowering::elaborate_alternatives(&source, entry).unwrap_err();
    assert_eq!(refused.reason, RefusalReason::ForeignIdentity);
    assert!(
        refused
            .detail
            .contains("generic application has another source owner or declaration"),
        "{refused:?}"
    );
}

/// Discovery uses the same finite expansion boundary as actual body reading.
/// A recursive permutation cannot enumerate every possible binder mapping.

#[test]
fn forwarded_partition_discovery_refuses_changing_recursive_mappings() {
    for program in [
        r#"
        machine entry<T, U>() -> bool {
            let next: bool = entry::<U, T>();
            next
        }
        "#,
        r#"
        machine relay<X, Y, Z>() -> bool {
            let next: bool = entry::<X, Y, Z>();
            next
        }
        machine entry<T, U, V>() -> bool {
            let next: bool = relay::<U, V, T>();
            next
        }
        "#,
    ] {
        let source = crate::tests::boundary_calls::typed(program);
        let refused = crate::lowering::elaborate_alternatives(
            &source,
            crate::tests::boundary_calls::entry(&source),
        )
        .unwrap_err();
        assert_eq!(refused.reason, RefusalReason::Unsupported);
        assert!(
            refused
                .detail
                .contains("recursive static partition forwarding changes its arguments"),
            "{refused:?}"
        );
    }
}

/// A lexical helper uses the outer type and callback selections themselves.
/// It still proves its own written guarantee, independently of its callers.

#[test]
fn nested_helpers_keep_mixed_inherited_static_parameters() {
    for result in ["value", "8u32"] {
        let source = crate::tests::boundary_calls::typed(&format!(
            r#"
            data NextFn = machine() reaches none;
            machine entry<T, const Next: NextFn>(value: u32) -> u32
            requires value == 7u32
            ensures result == 7u32
            {{
                helper(value)
                machine helper(value: u32) -> u32
                requires value == 7u32
                ensures result == 7u32
                {{ Next(); {result} }}
            }}
        "#
        ));
        let form = crate::lowering::elaborate_generic(
            &source,
            crate::tests::boundary_calls::entry(&source),
        )
        .expect("a lexical helper retains the actual outer static parameters");
        let root = source
            .machine_by_symbol(crate::tests::boundary_calls::entry(&source))
            .unwrap();
        assert!(
            source
                .machine_type_parameters(root)
                .iter()
                .all(|parameter| form.generic_binders.contains(&parameter.symbol)),
            "the unused type and callback keep their exact declaration identities"
        );
        let verdict = judge(Ok(form)).unwrap();
        if result == "value" {
            assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
        } else {
            assert!(
                matches!(verdict, RouteVerdict::Rejected { ref unproved, .. }
                if unproved.iter().any(|row| guarantee(&row.kind))),
                "{verdict:?}"
            );
        }
    }
}

fn judge_prepared_source(source: &str) -> Vec<Result<RouteVerdict, crate::CompilationRefusal>> {
    let typed = crate::preparation::prepare_typed_trees(
        crate::tests::boundary_calls::typed(source),
        &[],
        &[],
    )
    .unwrap();
    let entry = crate::tests::build_purpose::symbol(typed.trees(), "main");
    let prepared = crate::lowering::prepare_compilation(
        &typed,
        crate::tests::build_purpose::roster(
            &[entry],
            &[None],
            source_provenance::DependencyScope::Product,
        ),
        terminal_codec::TerminalPublication::Invocation,
    )
    .expect("fixture must lower to Psi");
    crate::judge_compilation(prepared.program)
}

#[test]
fn a_callback_retains_its_supplied_slice_type_and_access() {
    let summarize = |verdicts: &[Result<RouteVerdict, crate::CompilationRefusal>]| {
        verdicts
            .iter()
            .filter_map(|verdict| match verdict {
                Ok(RouteVerdict::Accepted(_)) => None,
                Ok(RouteVerdict::FallBack(refusal))
                | Err(crate::CompilationRefusal::Elaboration(refusal)) => {
                    Some(refusal.detail.clone())
                }
                Err(refusal) => Some(format!("{refusal:?}")),
                Ok(_) => Some("a compilation form was rejected".to_owned()),
            })
            .collect::<Vec<_>>()
    };
    let source = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/calls/run/constructed_slice_callback/main.omg"
    ));
    let accepted = judge_prepared_source(source);
    assert!(
        !accepted.is_empty()
            && accepted
                .iter()
                .all(|verdict| matches!(verdict, Ok(RouteVerdict::Accepted(_)))),
        "{:?}",
        summarize(&accepted)
    );
    let invalid = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/calls/fail/constructed_slice_callback/main.omg"
    ));
    let errors = crate::preparation::prepare_typed_trees(
        crate::tests::boundary_calls::typed(invalid),
        &[],
        &[],
    )
    .expect_err("a callback cannot require mutable access to a shared input");
    assert!(
        errors.iter().any(|error| {
            error
                .message
                .contains("does not satisfy the callback binder of `apply::Read`")
                && error.message.contains("passing mode")
                && error.source_span.is_some_and(|site| {
                    invalid
                        .get(site.span.start..site.span.end)
                        .is_some_and(|text| text.contains("apply"))
                })
                && !error.message.contains("no product route")
        }),
        "{errors:?}"
    );
}

#[test]
fn a_callable_alias_checks_its_clauses_and_closes_at_a_storage_use() {
    for (clauses, missing) in [("", "reaches none"), ("crashes? Trap", "reaches none")] {
        let alias = format!("data Callback = machine(value: u32) -> u32 {clauses};");
        let standalone = format!("{alias} machine main() {{}}");
        let formed = judge_prepared_source(&standalone);
        assert!(
            !formed.is_empty()
                && formed
                    .iter()
                    .all(|v| matches!(v, Ok(RouteVerdict::Accepted(_))))
        );

        let storage = format!("{alias} data Slot {{ callback: Callback; }} machine main() {{}}");
        let verdicts = judge_prepared_source(&storage);
        assert!(
            verdicts.iter().any(
                |v| matches!(v, Ok(RouteVerdict::Rejected { violations, .. })
            if violations.iter().any(|row| row.statement.contains(missing)))
            ),
            "storage must reject the missing clause"
        );
    }
    for signature in [
        "data Callback = machine(value: u32) -> u32 requires value;",
        "data Callback<T> = machine(value: u32, item: T) -> u32 requires value;",
    ] {
        let invalid = judge_prepared_source(&format!("{signature} machine main() {{}}"));
        assert!(invalid.iter().any(|v| matches!(v, Ok(RouteVerdict::Rejected { violations, .. })
            if violations.iter().any(|row| row.statement.contains("a contract predicate must have type bool")
                && row.statement.contains("the alias expansion of `Callback`") && row.site.is_some()))),
            "the unused alias must reject its own ill-formed predicate: {invalid:?}");
    }
}

#[test]
fn a_selected_callback_keeps_its_exact_applied_record_result() {
    let source = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/calls/run/closed_result_callback/main.omg"
    ));
    let accepted = judge_prepared_source(source);
    assert!(
        !accepted.is_empty()
            && accepted
                .iter()
                .all(|verdict| matches!(verdict, Ok(RouteVerdict::Accepted(_)))),
        "the callback's applied result must keep its data view: {accepted:?}"
    );
    let invalid = source.replace("invoke::<make>", "invoke::<other>");
    assert_ne!(source, invalid);
    let rejected = match crate::preparation::prepare_typed_trees(
        crate::tests::boundary_calls::typed(&invalid),
        &[],
        &[],
    ) {
        Err(rejected) => rejected,
        Ok(_) => panic!("a different callback result type must be refused"),
    };
    assert!(
        format!("{rejected:?}").contains("its result type is not the binder's"),
        "the same-shaped Other record cannot replace Payload: {rejected:?}"
    );
}

/// A declared invariant belongs to each actual record application. The
/// borrowed reader must use that fact; construction and formation still owe it.
#[test]
fn generic_record_predicates_are_formed_and_proved_at_their_actual_values() {
    let positive = r#"// Expected exit: 0
// The generic record's count bound justifies the borrowed subtraction.
data Ticket [linear] { id: u32; }
data Bounded<T> [linear]
requires self.count <= self.limit
{
    payload: T;
    count: u32;
    limit: u32;
}
machine remaining(value: @Bounded<Ticket>) -> u32 requires true { value.limit - value.count }
machine entry() -> u32 {
    let packet: Bounded<Ticket> = Bounded {
        payload: Ticket { id: 41u32 }, count: 3u32, limit: 7u32,
    };
    let distance: u32 = remaining(@packet);
    let { payload, count as _, limit as _ } = move packet;
    let { id as number } = move payload;
    match number == 41u32 && distance == 4u32 { true -> 0u32, false -> 1u32 }
}
"#;
    let negative = positive.replace("count: 3u32, limit: 7u32", "count: 8u32, limit: 7u32");
    assert_ne!(positive, negative);
    let unformed = r#"
        data Unused<T> requires self.count - 1u32 <= self.limit {
            payload: T; count: u32; limit: u32;
        }
        machine entry() -> u32 { 0u32 }
    "#;
    let observed = [positive, negative.as_str(), unformed].map(|text| {
        let source = crate::tests::boundary_calls::typed(text);
        let source = crate::preparation::prepare_typed_trees(source, &[], &[])
            .expect("the actual generic application must be prepared");
        let entry = crate::tests::boundary_calls::entry(source.trees());
        let compilation = crate::lowering::prepare_compilation(
            &source,
            crate::lowering::Compilation {
                calling: None,
                providers: None,
                declaration_metadata: &[],
                entries: &[entry],
                subjects: &[None],
                purpose: source_provenance::DependencyScope::Product,
                selected: &[],
                bindings: &[],
                supplies: &[],
            },
            terminal_codec::TerminalPublication::Portable,
        )
        .expect("fixture must lower to Psi");
        let judgments = crate::judge_compilation(compilation.program);
        for (position, judgment) in judgments.iter().enumerate() {
            match judgment {
                Ok(RouteVerdict::Accepted(_)) => eprintln!("form {position}: accepted"),
                refused => eprintln!("form {position}: {refused:?}"),
            }
        }
        crate::tests::entryless::whole_subject_result(judgments)
    });
    for (name, verdict) in ["valid bound", "invalid value", "unformed invariant"]
        .into_iter()
        .zip(&observed)
    {
        match verdict {
            Ok(RouteVerdict::Accepted(_)) => eprintln!("{name}: accepted"),
            refusal => eprintln!("{name}: {refusal:?}"),
        }
    }
    let Ok(RouteVerdict::Accepted(accepted)) = &observed[0] else {
        panic!(
            "the actual invariant must justify the borrowed subtraction: {:?}",
            observed[0]
        );
    };
    accepted
        .publish()
        .expect("the closed application must publish");
    assert!(
        matches!(&observed[1], Ok(RouteVerdict::Rejected { unproved, .. })
            if unproved.iter().any(|row| matches!(row.kind, ObligationKind::DataDomain { .. }))),
        "the changed count must fail its construction invariant: {:?}",
        observed[1]
    );
    assert!(
        matches!(&observed[2], Ok(RouteVerdict::Rejected { violations, .. })
        if violations.iter().any(|violation| violation.statement.contains(
            "data domain: contract arithmetic is not proved total before its condition"
        ))),
        "an unused generic predicate must prove its arithmetic is defined: {:?}",
        observed[2]
    );
}

#[test]
fn generic_fields_form_their_qualifications_without_assuming_the_predicate() {
    let positive = r#"// Expected exit: 0
// A generic record retains the predicate on its qualified field.
domain u32::Small requires self <= 10;
data Envelope<T> { payload: T; count: u32 in Small; }
machine remaining(value: @Envelope<u32>) -> u32 requires true {
    10u32 - (value.count as -Small)
}
machine main() crashes? Trap {
    let packet: Envelope<u32> = Envelope { payload: 41u32, count: 7u32 as +Small };
    transition remaining(@packet) == 3u32 && packet.payload == 41u32 {
        true -> done(),
        false -> bad()
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    let negative = positive.replace("count: 7u32 as +Small", "count: 11u32 as +Small");
    assert_ne!(positive, negative);
    let unknown_domain = r#"
        data Unused<T> { payload: T; count: u32 in Nowhere; }
        machine entry() {}
    "#;
    let observed = [positive, negative.as_str(), unknown_domain].map(|text| {
        let source = crate::tests::boundary_calls::typed(text);
        let source = crate::preparation::prepare_typed_trees(source, &[], &[])
            .expect("the qualified field must retain its applied source type");
        crate::tests::entryless::judged_typed_result(source.trees(), false)
    });
    for (name, result) in [
        "qualified field",
        "false predicate",
        "unused unknown domain",
    ]
    .into_iter()
    .zip(&observed)
    {
        match result {
            Ok(RouteVerdict::Accepted(_)) => eprintln!("{name}: accepted"),
            refused => eprintln!("{name}: {refused:?}"),
        }
    }
    assert!(
        matches!(&observed[0], Ok(RouteVerdict::Accepted(_))),
        "the field predicate must justify subtraction after the explicit domain cast: {:?}",
        observed[0]
    );
    assert!(
        matches!(&observed[1], Ok(RouteVerdict::Rejected { unproved, .. })
            if unproved.iter().any(|row| matches!(row.kind, ObligationKind::ArrivalInvariant { .. })
                && row.statement.contains("the value of this cast is in the domain it adds"))),
        "changing only the field value must fail its domain predicate: {:?}",
        observed[1]
    );
    assert!(
        matches!(&observed[2], Ok(RouteVerdict::Rejected { violations, .. })
        if violations.iter().any(|violation| violation.statement.contains(
            "this type names the domain `Nowhere`, but no domain of that name is visible here"
        ))),
        "an unused generic field must still resolve the domain it names: {:?}",
        observed[2]
    );
}

#[test]
fn a_const_generic_call_keeps_the_guard_on_its_actual_record_fields() {
    let source = r#"// Expected exit: 0. A guarded field fact survives a const-generic borrowed call.
data Buffer<Element, const N: u64> { before: u64; items: [Element; N]; length: u64; after: u64; }
machine inspect<Element, const N: u64>(value: @Buffer<Element, N>) -> u64
requires Element == u8 || Element == u16
{
    transition value.length <= value.items.length {
        true -> live(value),
        false -> 0u64
    }
    machine live(value: @Buffer<Element, N>) -> u64
    requires (Element == u8 || Element == u16) && value.length <= value.items.length
    { value.length }
}
machine main() crashes? Trap {
    let live: Buffer<u8, 4> = Buffer { before: 17u64, items: [1u8, 2u8, 3u8, 4u8], length: 2u64, after: 91u64 };
    let invalid: Buffer<u8, 4> = Buffer { before: 19u64, items: [5u8, 6u8, 7u8, 8u8], length: 5u64, after: 93u64 };
    let a: u64 = inspect::<u8, 4>(@live);
    let b: u64 = inspect::<u8, 4>(@invalid);
    transition a == 2u64 && b == 0u64
        && live.before == 17u64 && live.after == 91u64 && invalid.before == 19u64 && invalid.after == 93u64 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}
"#;
    let accepted = judge_prepared_source(source);
    assert!(
        !accepted.is_empty()
            && accepted
                .iter()
                .all(|verdict| matches!(verdict, Ok(RouteVerdict::Accepted(_)))),
        "the guarded record must keep its exact field facts in every check form: {accepted:?}"
    );
    let invalid = source.replace(
        "transition value.length <= value.items.length {",
        "transition value.length >= 0u64 {",
    );
    assert_ne!(source, invalid);
    let rejected = judge_prepared_source(&invalid);
    assert!(rejected.iter().any(|verdict| matches!(
        verdict,
        Ok(RouteVerdict::Rejected { unproved, .. })
            if unproved.iter().any(|failure| matches!(failure.kind, ObligationKind::CallRequirement { .. })
                && failure.statement.contains("cannot prove requires contract for call live from inspect"))
    )), "removing only the length guard must refuse the helper contract: {rejected:?}");
}

#[test]
fn a_prepared_record_pattern_and_its_scalar_read_select_the_same_specialized_field() {
    // The pattern spells the fields in the opposite order to their declaration.
    // Both carry u32, so type equality cannot establish which field is returned.
    let source = r#"
data Pair<T> [linear] { first: T; second: T; }
machine entry(pair: Pair<u32>) -> u32 {
    let { second as chosen, first as _ } = move pair;
    chosen
}
"#;
    let prepared = crate::preparation::prepare_typed_trees(
        crate::tests::boundary_calls::typed(source),
        &[],
        &[],
    )
    .unwrap();
    fn read_prepared(prepared: &prepared_source::PreparedTypedTrees) {
        let trees = prepared.trees();
        let entry = trees
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == "entry")
            .unwrap();
        let state = &trees.machine_states(entry)[0];
        let reference = trees.state_parameters(state)[0].type_reference;
        let record = trees.closed_data_definition(reference).expect("Pair<u32>");
        assert!(record.generic_instance.is_some());
        let fields: Vec<_> = trees
            .data_member_fields(trees.data_members(record))
            .collect();
        let marker = state
            .statement_nodes
            .handles()
            .filter_map(|handle| trees.statement_table.statement(handle).as_local_data())
            .find(|local| local.role == language_core::LocalBindingRole::RecordPattern)
            .unwrap();
        assert_eq!(marker.pattern_subject, record.symbol);
        let selected = trees.expression_table.match_fields(marker.pattern_fields);
        assert_eq!(
            [selected[0].field_symbol, selected[1].field_symbol],
            [fields[1].symbol, fields[0].symbol]
        );
        assert_ne!(fields[0].symbol, fields[1].symbol);
    }
    read_prepared(&prepared);
    let entry = crate::tests::boundary_calls::entry(prepared.trees());
    let lowered = crate::lowering::elaborate_for(
        prepared.trees(),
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
    .unwrap();
    fn read_psi(module: &terminal_psi::TerminalModule) {
        let machine = &module.machines[0];
        let parameter = &machine.structural_parameters[0];
        let record = module.structural_type(parameter.structural_type).unwrap();
        let field = record.shape.fields().nth(1).unwrap();
        let returned = machine
            .blocks
            .iter()
            .find_map(|block| match block.terminator {
                terminal_psi::Terminator::Return { value, .. } => Some(value),
                _ => None,
            })
            .unwrap();
        let producer = machine
            .operations()
            .find(|op| {
                op.result
                    .scalar_ref()
                    .is_some_and(|result| result.id == returned)
            })
            .unwrap();
        assert!(
            matches!(&producer.kind, terminal_psi::OperationKind::PrimitiveScalarRead { source, path }
            if *source == parameter.place && path.as_slice() == [terminal_psi::StructuralPathSegment::Field(field.identity)]),
            "{:?}",
            producer.kind
        );
    }
    read_psi(&lowered.module);
}

#[test]
fn open_callable_contracts_distinguish_open_and_empty_identities() {
    let source = r#"
        data OpenReach = machine(value: u32) -> u32;
        data OpenReachCrashing = machine(value: u32) -> u32 crashes? Trap;
        data ClosedEmpty = machine(value: u32) -> u32 reaches none;
        data ClosedCrashing = machine(value: u32) -> u32 reaches none crashes? Trap;
        machine main() {}
    "#;
    let typed = crate::tests::boundary_calls::typed(source);
    let identity_of = |alias_name: &str| {
        let alias = typed
            .type_aliases()
            .iter()
            .find(|alias| alias.name.as_str() == alias_name)
            .unwrap();
        let crate::source_state::types::TypeReferenceNode::Callable { contract } =
            typed.type_reference_table.type_reference(alias.expansion)
        else {
            panic!("expected callable alias {alias_name}");
        };
        typed
            .runtime_callable_contract_identity(*contract, &[])
            .unwrap()
    };
    let open_reach = identity_of("OpenReach");
    let open_reach_crashing = identity_of("OpenReachCrashing");
    let closed_empty = identity_of("ClosedEmpty");
    let closed_crashing = identity_of("ClosedCrashing");

    assert_ne!(
        open_reach, closed_empty,
        "open reach must not alias reaches none"
    );
    assert_ne!(
        closed_empty, closed_crashing,
        "omitted crashes must not alias crashes? Trap"
    );
    assert_ne!(open_reach, open_reach_crashing);
    assert_ne!(open_reach_crashing, closed_crashing);
    assert!(open_reach.contains("ceiling"), "{open_reach}");
    assert!(open_reach.contains("open"), "{open_reach}");
    assert!(closed_empty.contains("finite"), "{closed_empty}");
}

#[test]
fn open_callable_contracts_reject_every_runtime_position() {
    let positions = [
        ("concrete field", "data Slot { cb: Callback; }"),
        (
            "generic field",
            "data GenericSlot<T> { cb: Callback; item: T; }",
        ),
        ("runtime parameter", "machine take(cb: Callback) {}"),
        (
            "runtime result",
            "machine give(cb: Callback) -> Callback { cb }",
        ),
        (
            "fixed array element",
            "data ArrSlot { cbs: [Callback; 2]; }",
        ),
        ("slice element", "machine take_slice(cbs: @[Callback]) {}"),
        (
            "transparent alias chain",
            "data Wrapper = Callback; data Slot { cb: Wrapper; }",
        ),
        (
            "nested runtime parameter inside closed callable",
            "data Outer = machine(cb: Callback) reaches none;",
        ),
    ];

    for (clauses, expected_suggestion) in [("", "reaches none"), ("crashes? Trap", "reaches none")]
    {
        let alias = format!("data Callback = machine(value: u32) -> u32 {clauses};");
        for (label, position) in positions {
            let source = format!("{alias}\n{position}\nmachine main() {{}}");
            let verdicts = judge_prepared_source(&source);
            assert!(
                verdicts.iter().any(|v| matches!(
                    v,
                    Ok(RouteVerdict::Rejected { violations, .. })
                        if violations.iter().any(|row| row.statement.contains(expected_suggestion))
                )),
                "{label} with `{clauses}` must reject suggesting `{expected_suggestion}`, got {verdicts:?}"
            );
        }
    }

    // Positive twin: closing `reaches` accepts every runtime position (omitting
    // `crashes?` already promises no crash routes).
    let closed_alias = "data Callback = machine(value: u32) -> u32 reaches none;";
    for (label, position) in positions {
        let source = format!("{closed_alias}\n{position}\nmachine main() {{}}");
        let verdicts = judge_prepared_source(&source);
        assert!(
            !verdicts.is_empty()
                && verdicts
                    .iter()
                    .all(|v| matches!(v, Ok(RouteVerdict::Accepted(_)))),
            "closed callable at {label} must accept, got {verdicts:?}"
        );
    }
}

#[test]
fn closed_runtime_callable_admits_pure_and_rejects_reaching_or_crashing() {
    let base = r#"
        boundary trait Feed { machine ping() reaches Feed; }
        data PureOp = machine(value: u32) -> u32 reaches none;
        machine pure_fn(value: u32) -> u32 reaches none { value }
        machine reaching_fn(value: u32) -> u32 reaches Feed { Feed::ping(); value }
        machine crashing_fn(value: u32) -> u32 reaches none crashes Trap { crash Trap; }
        machine call_op(op: PureOp, value: u32) -> u32 reaches none { op(value) }
    "#;

    let ok_source = format!("{base}\nmachine main() -> u32 {{ call_op(pure_fn, 7u32) }}");
    let ok_verdicts = judge_prepared_source(&ok_source);
    assert!(
        !ok_verdicts.is_empty()
            && ok_verdicts
                .iter()
                .all(|v| matches!(v, Ok(RouteVerdict::Accepted(_)))),
        "pure machine must satisfy closed runtime callable: {ok_verdicts:?}"
    );

    let reaches_source = format!("{base}\nmachine main() -> u32 {{ call_op(reaching_fn, 7u32) }}");
    let reaches_verdicts = judge_prepared_source(&reaches_source);
    assert!(
        reaches_verdicts.iter().any(|v| matches!(
            v,
            Ok(RouteVerdict::Rejected { .. })
                | Err(crate::CompilationRefusal::Elaboration(Refusal {
                    reason: RefusalReason::Conflict,
                    ..
                }))
        )),
        "service-reaching machine must be rejected by `reaches none`: {reaches_verdicts:?}"
    );

    let crashes_source = format!("{base}\nmachine main() -> u32 {{ call_op(crashing_fn, 7u32) }}");
    let crashes_verdicts = judge_prepared_source(&crashes_source);
    assert!(
        crashes_verdicts.iter().any(|v| matches!(
            v,
            Ok(RouteVerdict::Rejected { .. })
                | Err(crate::CompilationRefusal::Elaboration(Refusal {
                    reason: RefusalReason::Conflict | RefusalReason::Unproved(_),
                    ..
                }))
        )),
        "crashing machine must be rejected by default no-crash contract: {crashes_verdicts:?}"
    );
}

#[test]
fn open_static_requirement_accepts_both_kinds_and_publishes_reach_and_crashes() {
    let base = r#"
        boundary trait Feed { machine ping() reaches Feed; }
        data OpenOp = machine(value: u32) -> u32;
        data OpenCrashingOp = machine(value: u32) -> u32 crashes? Trap;
        machine pure_fn(value: u32) -> u32 reaches none { value }
        machine reaching_fn(value: u32) -> u32 reaches Feed { Feed::ping(); value }
        machine crashing_fn(value: u32) -> u32 reaches none crashes Trap { crash Trap; }
        machine run<const F: OpenOp>(value: u32) -> u32 { F(value) }
        machine run_crashing<const F: OpenCrashingOp>(value: u32) -> u32 crashes? Trap { F(value) }
    "#;

    for (label, caller) in [
        (
            "pure selection in pure caller",
            "public machine main() -> u32 reaches none { run::<pure_fn>(1u32) }",
        ),
        (
            "reaching selection in matching-reach caller",
            "public machine main() -> u32 reaches Feed { run::<reaching_fn>(1u32) }",
        ),
        (
            "crashing selection in matching-crash caller",
            "public machine main() -> u32 reaches none crashes? Trap { run_crashing::<crashing_fn>(1u32) }",
        ),
    ] {
        let verdicts = judge_prepared_source(&format!("{base}\n{caller}"));
        assert!(
            !verdicts.is_empty()
                && verdicts
                    .iter()
                    .all(|v| matches!(v, Ok(RouteVerdict::Accepted(_)))),
            "{label} must accept: {verdicts:?}"
        );
    }

    for (label, caller) in [
        (
            "reaching selection rejected by `reaches none` caller",
            "public machine main() -> u32 reaches none { run::<reaching_fn>(1u32) }",
        ),
        (
            "crashing selection rejected by no-crash caller",
            "public machine main() -> u32 reaches none { run_crashing::<crashing_fn>(1u32) }",
        ),
    ] {
        let verdicts = judge_prepared_source(&format!("{base}\n{caller}"));
        assert!(
            verdicts
                .iter()
                .any(|v| matches!(v, Ok(RouteVerdict::Rejected { .. }))),
            "{label} must reject: {verdicts:?}"
        );
    }
}

#[test]
fn boundary_trait_inheriting_open_ordinary_requirement_rejects_with_missing_clause() {
    for (clauses, expected) in [("", "reaches none"), ("crashes? Trap", "reaches none")] {
        let source = format!(
            "trait Base {{ machine op() -> u64 {clauses}; }}\n\
             boundary trait Slot: Base {{}}\n\
             machine main() {{}}"
        );
        let err = crate::tests::boundary_calls::try_typed(&source).expect_err(&format!(
            "inherited boundary requirement with `{clauses}` must reject"
        ));
        assert!(
            err.message.contains(expected),
            "inherited boundary requirement with `{clauses}` must suggest `{expected}`, got: {}",
            err.message
        );
    }

    let closed = r#"
        trait Base { machine op() -> u64 reaches none; }
        boundary trait Slot: Base {}
        machine main() {}
    "#;
    let verdicts = judge_prepared_source(closed);
    assert!(
        !verdicts.is_empty()
            && verdicts
                .iter()
                .all(|v| matches!(v, Ok(RouteVerdict::Accepted(_)))),
        "closed inherited boundary requirement must accept: {verdicts:?}"
    );
}

#[test]
fn open_callable_alias_admits_machine_shaped_logical_hypothesis() {
    let source = r#"
        data NonzeroIsPositive = machine(n: u8) requires n != 0u8 ensures n > 0u8;
        machine witness(n: u8) requires n != 0u8 ensures n > 0u8 {}
        machine use_step<Step: NonzeroIsPositive>(n: u8) -> u8 requires n != 0u8 ensures result > 0u8 {
            Step(n);
            n
        }
        machine main() -> u8 { use_step::<witness>(1u8) }
    "#;
    let verdicts = judge_prepared_source(source);
    assert!(
        !verdicts.is_empty()
            && verdicts
                .iter()
                .all(|v| matches!(v, Ok(RouteVerdict::Accepted(_)))),
        "machine-shaped logical hypothesis with omitted reaches/crashes must accept: {verdicts:?}"
    );
}

fn try_typed_or_message(text: &str) -> Result<crate::source_state::TypedTrees, String> {
    let package = semantic_vocabulary::PackageKeyIdentity::from_digest([0xbc; 32])
        .expect("nonempty fixture package identity");
    let mut sources = crate::source_inputs::SourceMap::default();
    let source = sources
        .add_checked_instance(
            "typed_static_parameters/source.omg".into(),
            text,
            "typed_static_parameters".into(),
            Some(package),
            source_admission::SourceOrigin::User,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Product,
        )
        .source_id;
    let tokens = crate::frontend_fixture::Lexer::new(text)
        .tokenize()
        .map_err(|err| format!("{err:?}"))?;
    let syntax = crate::frontend_fixture::parse_syntax_trees_with_id(source, &tokens)
        .map_err(|err| format!("{err:?}"))?;
    let resolved =
        crate::resolution::test_support::resolve_complete(crate::resolution::ResolutionRequest {
            syntax,
            sources: Some(std::sync::Arc::new(sources)),
            top_level_bindings: Vec::new(),
            retained_base: None,
        })
        .map_err(|errs| {
            errs.into_iter()
                .map(|d| d.message)
                .collect::<Vec<_>>()
                .join("\n")
        })?;
    crate::typing::lower_symbol_resolved_trees(&resolved).map_err(|err| err.message)
}

fn source_rejects(source: &str) -> bool {
    let Ok(typed) = try_typed_or_message(source) else {
        return true;
    };
    let Ok(prepared_trees) = crate::preparation::prepare_typed_trees(typed, &[], &[]) else {
        return true;
    };
    let entry = crate::tests::build_purpose::symbol(prepared_trees.trees(), "main");
    let Ok(prepared) = crate::lowering::prepare_compilation(
        &prepared_trees,
        crate::tests::build_purpose::roster(
            &[entry],
            &[None],
            source_provenance::DependencyScope::Product,
        ),
        terminal_codec::TerminalPublication::Invocation,
    ) else {
        return true;
    };
    let verdicts = crate::judge_compilation(prepared.program);
    verdicts
        .iter()
        .any(|v| !matches!(v, Ok(RouteVerdict::Accepted(_))))
}

#[test]
fn explicit_requirement_binding_accepts_bound_selections_and_rejects_unbound_or_wrong_route() {
    let base = r#"
        trait A { machine clear(x: @mutable u64) reaches none; }
        trait B { machine clear(x: @mutable u64) reaches none; }
        machine clear(x: @mutable u64) reaches none { $x = 0u64; }
        const clear_a = (clear satisfies A::clear);
        const clear_b = (clear satisfies B::clear);
        data Slot { op: A::clear; }
        machine run<const F: A::clear>(x: @mutable u64) reaches none {
            F(@mutable $x);
        }
    "#;

    // Positive: const alias, inline binding expression, direct call, record field, runtime local.
    let positive = format!(
        "{base}\n\
         machine main() -> u64 {{\n\
             mutable x: u64 = 7u64;\n\
             run::<clear_a>(@mutable x);\n\
             x = 9u64;\n\
             run::<(clear satisfies A::clear)>(@mutable x);\n\
             x = 5u64;\n\
             clear_a(@mutable x);\n\
             let slot: Slot = Slot {{ op: clear_a }};\n\
             let inline_slot: Slot = Slot {{ op: (clear satisfies A::clear) }};\n\
             let f: A::clear = clear_a;\n\
             x = 3u64;\n\
             (slot.op)(@mutable x);\n\
             (inline_slot.op)(@mutable x);\n\
             f(@mutable x);\n\
             x\n\
         }}"
    );
    let verdicts = judge_prepared_source(&positive);
    assert!(
        !verdicts.is_empty()
            && verdicts
                .iter()
                .all(|v| matches!(v, Ok(RouteVerdict::Accepted(_)))),
        "explicit requirement binding positive program must accept: {verdicts:?}"
    );

    // Negative twins: unbound machine and wrong requirement route must reject everywhere.
    let negatives = [
        (
            "unbound static argument",
            "machine main() { mutable x: u64 = 1u64; run::<clear>(@mutable x); }",
        ),
        (
            "wrong const bound static argument",
            "machine main() { mutable x: u64 = 1u64; run::<clear_b>(@mutable x); }",
        ),
        (
            "wrong inline bound static argument",
            "machine main() { mutable x: u64 = 1u64; run::<(clear satisfies B::clear)>(@mutable x); }",
        ),
        (
            "unbound record field",
            "machine main() { let _: Slot = Slot { op: clear }; }",
        ),
        (
            "wrong bound record field",
            "machine main() { let _: Slot = Slot { op: clear_b }; }",
        ),
        (
            "unbound local initializer",
            "machine main() { let _: A::clear = clear; }",
        ),
        (
            "wrong bound local initializer",
            "machine main() { let _: A::clear = clear_b; }",
        ),
    ];
    for (label, body) in negatives {
        let source = format!("{base}\n{body}");
        assert!(source_rejects(&source), "{label} must reject");
    }
}

#[test]
fn bound_selection_preserves_route_identity_through_structural_widening() {
    let source = r#"
        trait A { machine clear(x: @mutable u64) reaches none; }
        data ClearFn = machine(x: @mutable u64) reaches none;
        machine clear(x: @mutable u64) reaches none { $x = 0u64; }
        const clear_a = (clear satisfies A::clear);
        machine widen<const F: ClearFn>() -> ClearFn reaches none { F }
        machine main() -> u64 {
            mutable x: u64 = 4u64;
            let f: ClearFn = widen::<clear_a>();
            let g: ClearFn = clear_a;
            f(@mutable x);
            g(@mutable x);
            x
        }
    "#;
    let typed = crate::preparation::prepare_typed_trees(
        crate::tests::boundary_calls::typed(source),
        &[],
        &[],
    )
    .unwrap();
    let entry = crate::tests::build_purpose::symbol(typed.trees(), "main");
    let prepared = crate::lowering::prepare_compilation(
        &typed,
        crate::tests::build_purpose::roster(
            &[entry],
            &[None],
            source_provenance::DependencyScope::Product,
        ),
        terminal_codec::TerminalPublication::Invocation,
    )
    .expect("widened bound selection must lower to Psi");
    let terminal_check_tables::compilation::TerminalCompilation::Prepared(ref compilation) =
        prepared.program
    else {
        panic!("expected prepared compilation");
    };
    let closure = compilation
        .closure
        .as_ref()
        .expect("widened bound selection closure must elaborate");
    let descriptors = &closure.module.execution.callables.descriptors;
    assert!(
        !descriptors.is_empty(),
        "expected lowered descriptors for widened bound selection"
    );
    assert!(
        descriptors
            .iter()
            .all(|descriptor| descriptor.origin.requirement.is_some()),
        "widening a bound selection to a structural callable type must keep its requirement route: {descriptors:?}"
    );
    let verdicts = crate::judge_compilation(prepared.program);
    assert!(
        matches!(verdicts.first(), Some(Ok(RouteVerdict::Accepted(_)))),
        "widened bound selection closure must pass checking: {verdicts:?}"
    );

    // Direct widening via local, parameter, and record field must pass all verdicts
    // (closure and conformance witness) with zero fallbacks.
    let direct_source = r#"
        trait A { machine clear(x: @mutable u64) reaches none; }
        data ClearFn = machine(x: @mutable u64) reaches none;
        data Holder { op: ClearFn; }
        machine clear(x: @mutable u64) reaches none { $x = 0u64; }
        const clear_a = (clear satisfies A::clear);
        machine invoke(f: ClearFn, x: @mutable u64) reaches none { f(@mutable $x); }
        machine main() -> u64 {
            mutable x: u64 = 4u64;
            let f: ClearFn = clear_a;
            let h: Holder = Holder { op: (clear satisfies A::clear) };
            invoke(f, @mutable x);
            invoke(h.op, @mutable x);
            x
        }
    "#;
    let direct_verdicts = judge_prepared_source(direct_source);
    assert!(
        !direct_verdicts.is_empty()
            && direct_verdicts
                .iter()
                .all(|v| matches!(v, Ok(RouteVerdict::Accepted(_)))),
        "direct widened bound selection must pass all verdicts: {direct_verdicts:?}"
    );
}

#[test]
fn binding_expression_rejects_non_plain_operands_and_refinement_failures() {
    let base = r#"
        trait A {
            machine step(x: u64) -> u64
                ensures result > x
                reaches none;
        }
        trait B {
            machine step(x: u64) -> u64
                reaches none;
        }
        machine ok_step(x: u64) -> u64 requires x < 100u64 ensures result == x + 1u64 reaches none { x + 1u64 }
        machine bad_step(x: u64) -> u64 reaches none { x }
        machine declared(x: u64) -> u64 satisfies B::step reaches none { x }
        data StepFn = machine(x: u64) -> u64 reaches none;
        data Holder { f: StepFn; }
    "#;

    let rejected_cases = [
        (
            "binding a declared conformer to its own requirement",
            "const bad = (declared satisfies B::step); machine main() {}",
        ),
        (
            "binding a declared conformer to another requirement",
            "const bad = (declared satisfies A::step); machine main() {}",
        ),
        (
            "binding a const bound selection again",
            "const first = (bad_step satisfies B::step); const second = (first satisfies B::step); machine main() {}",
        ),
        (
            "binding a parameter",
            "machine wrap(f: StepFn) { let _: B::step = (f satisfies B::step); } machine main() {}",
        ),
        (
            "binding a record field",
            "machine wrap(h: Holder) { let _: B::step = (h.f satisfies B::step); } machine main() {}",
        ),
        (
            "binding a machine that violates requirement contract",
            "const bad = (bad_step satisfies A::step); machine main() { let _: u64 = bad(1u64); }",
        ),
        (
            "declared conformer named in reflect::callable",
            "machine main() { let _: |reflect|::CallableInfo = |reflect|::callable(declared); }",
        ),
    ];

    for (label, suffix) in rejected_cases {
        let source = format!("{base}\n{suffix}");
        assert!(source_rejects(&source), "{label} must reject");
    }
}

#[test]
fn forwarded_callable_inference_combines_structural_and_rejects_conflicting_nominal_naming_both() {
    // 1. Conflicting nominal requirements must reject and name BOTH requirements.
    let conflicting_nominal = r#"
        trait A { machine clear(x: @mutable u64) reaches none; }
        trait B { machine clear(x: @mutable u64) reaches none; }
        machine run_a<const F: A::clear>(x: @mutable u64) reaches none { F(@mutable $x); }
        machine run_b<const F: B::clear>(x: @mutable u64) reaches none { F(@mutable $x); }
        machine both<const F: machine>(x: @mutable u64) reaches none {
            run_a::<F>(@mutable $x);
            run_b::<F>(@mutable $x);
        }
        machine main() {}
    "#;
    let err = try_typed_or_message(conflicting_nominal)
        .expect_err("forwarding to two different nominal requirements must reject");
    assert!(
        err.contains("A::clear") && err.contains("B::clear"),
        "conflicting nominal inference error must name both requirements, got: {err}"
    );

    // 2. Combining two distinct structural callable constraints accepts a machine satisfying both
    //    and rejects one violating either axis.
    let combined_structural_base = r#"
        data ReachClosed = machine(n: u64) -> u64 reaches none crashes? Trap;
        data CrashClosed = machine(n: u64) -> u64;
        machine need_reach<const F: ReachClosed>(n: u64) -> u64 crashes? Trap { F(n) }
        machine need_crash<const F: CrashClosed>(n: u64) -> u64 { F(n) }
        machine forward_both<const F: machine>(n: u64) -> u64 crashes? Trap {
            let a: u64 = need_reach::<F>(n);
            need_crash::<F>(a)
        }
        boundary trait Feed { machine ping() reaches Feed; }
        machine pure_id(n: u64) -> u64 reaches none { n }
        machine reaching_id(n: u64) -> u64 reaches Feed { Feed::ping(); n }
        machine crashing_id(n: u64) -> u64 reaches none crashes? Trap { crash Trap; }
    "#;

    let ok_source = format!(
        "{combined_structural_base}\n\
         machine main() -> u64 reaches none crashes? Trap {{ forward_both::<pure_id>(5u64) }}"
    );
    let ok_verdicts = judge_prepared_source(&ok_source);
    assert!(
        !ok_verdicts.is_empty()
            && ok_verdicts
                .iter()
                .all(|v| matches!(v, Ok(RouteVerdict::Accepted(_)))),
        "machine satisfying both combined structural constraints must accept: {ok_verdicts:?}"
    );

    for (label, callee) in [
        ("violates reach ceiling", "reaching_id"),
        ("violates crash ceiling", "crashing_id"),
    ] {
        let bad_source = format!(
            "{combined_structural_base}\n\
             machine main() -> u64 crashes? Trap {{ forward_both::<{callee}>(5u64) }}"
        );
        assert!(
            source_rejects(&bad_source),
            "combined structural inference {label} must reject"
        );
    }

    // 3. Incompatible structural shapes reject.
    let incompatible_shapes = r#"
        data Unary = machine(n: u64) -> u64 reaches none;
        data Binary = machine(a: u64, b: u64) -> u64 reaches none;
        machine call_u<const F: Unary>(n: u64) -> u64 reaches none { F(n) }
        machine call_b<const F: Binary>(n: u64) -> u64 reaches none { F(n, n) }
        machine bad_wrap<const F: machine>(n: u64) -> u64 reaches none {
            let _: u64 = call_u::<F>(n);
            call_b::<F>(n)
        }
        machine main() {}
    "#;
    assert!(
        try_typed_or_message(incompatible_shapes).is_err(),
        "incompatible structural shapes during inference must reject"
    );
}

#[test]
fn full_package_checks_generic_data_with_lifetimes_bounds_cleanup_and_computed_extents() {
    let source = r#"
        trait Tag {}
        Alpha satisfies Tag {}
        data Borrowed<'a, T> { item: @'a T; }
        data Tagged<const Impl: Tag> { value: u32; }
        data TaggedAlias<const Impl: Tag> = Tagged<Impl>;
        data Padded<const N: u64> { bytes: [u8; N + 1]; }
        data Handle<T> dropped by close<T> { mark: u8; }
        machine close<T>(h: Handle<T>) { let { mark as _ } = move h; }
        machine main() -> u32 {
            let tagged: Tagged<Alpha> = Tagged::<Alpha> { value: 7u32 };
            tagged.value
        }
    "#;
    let verdicts = judge_prepared_source(source);
    assert!(
        !verdicts.is_empty()
            && verdicts
                .iter()
                .all(|v| matches!(v, Ok(RouteVerdict::Accepted(_)))),
        "full-package check of generic declarations with lifetimes, bounds, cleanup, and computed extents must accept: {verdicts:?}"
    );
}

#[test]
fn full_package_generic_data_rejects_invalid_bounds_and_computed_extents() {
    let wrong_bound = r#"
        trait Tag {}
        trait Other {}
        Beta satisfies Other {}
        data Tagged<const Impl: Tag> { value: u32; }
        machine main() -> u32 {
            let tagged: Tagged<Beta> = Tagged::<Beta> { value: 7u32 };
            tagged.value
        }
    "#;
    let err = crate::tests::boundary_calls::try_typed(wrong_bound);
    match err {
        Err(_) => {}
        Ok(typed) => {
            let prepared = crate::prepare_fixture(typed);
            let entry = crate::tests::boundary_calls::entry(prepared.trees());
            let compilation = crate::lowering::prepare_compilation(
                &prepared,
                crate::lowering::Compilation {
                    declaration_metadata: &[],
                    entries: &[entry],
                    subjects: &[None],
                    purpose: source_provenance::DependencyScope::Product,
                    selected: &[],
                    calling: None,
                    providers: None,
                    bindings: &[],
                    supplies: &[],
                },
                terminal_codec::TerminalPublication::Invocation,
            )
            .unwrap();
            let verdicts = crate::judge_compilation(compilation.program);
            assert!(
                verdicts
                    .iter()
                    .any(|v| matches!(v, Ok(RouteVerdict::Rejected { .. }))),
                "mismatched conformance bound on generic data must reject: {verdicts:?}"
            );
        }
    }

    let bad_extent = r#"
        data BadExtent<const Flag: bool> { bytes: [u8; Flag]; }
        machine main() {}
    "#;
    match crate::tests::boundary_calls::try_typed(bad_extent) {
        Err(_) => {}
        Ok(typed) => {
            let prepared = crate::prepare_fixture(typed);
            let entry = crate::tests::boundary_calls::entry(prepared.trees());
            let compilation = crate::lowering::prepare_compilation(
                &prepared,
                crate::lowering::Compilation {
                    declaration_metadata: &[],
                    entries: &[entry],
                    subjects: &[None],
                    purpose: source_provenance::DependencyScope::Product,
                    selected: &[],
                    calling: None,
                    providers: None,
                    bindings: &[],
                    supplies: &[],
                },
                terminal_codec::TerminalPublication::Invocation,
            )
            .unwrap();
            let verdicts = crate::judge_compilation(compilation.program);
            assert!(
                verdicts.iter().any(|v| matches!(
                    v,
                    Ok(RouteVerdict::Rejected { .. } | RouteVerdict::FallBack(_))
                )),
                "non-integer computed extent on generic data must refuse: {verdicts:?}"
            );
        }
    }
}

#[test]
fn unsupported_generic_data_preserves_owning_declaration_in_diagnostic() {
    let source = r#"
        data UnsupportedCarrier<const N: f64> { value: u32; }
        machine main() {}
    "#;
    let verdicts = judge_prepared_source(source);
    let fallback = verdicts.iter().find_map(|v| match v {
        Ok(RouteVerdict::FallBack(refusal)) => Some(refusal),
        _ => None,
    });
    let refusal = fallback.unwrap_or_else(|| {
        panic!("unsupported generic data must produce a FallBack refusal: {verdicts:?}")
    });
    assert!(
        refusal.detail.contains("UnsupportedCarrier"),
        "unsupported refusal must name its owning generic data declaration: {refusal:?}"
    );
    assert!(
        refusal.source_span.is_some(),
        "unsupported refusal must retain its owning declaration source span: {refusal:?}"
    );
}

#[test]
fn typed_static_parameters_behavior_changes_and_authority_boundaries() {
    // 1. Record literal and local assignment given an unbound machine where a requirement type
    //    is expected must reject, while explicit `(clear satisfies A::clear)` is accepted.
    let record_literal_accepted = r#"
        trait A { machine clear(x: @mutable u64) reaches none; }
        data Ops { op: A::clear; }
        machine clear(x: @mutable u64) reaches none { $x = 0u64; }
        machine main() -> u64 {
            let ops: Ops = Ops { op: (clear satisfies A::clear) };
            mutable v: u64 = 7u64;
            let f: A::clear = (clear satisfies A::clear);
            f(@mutable v);
            (ops.op)(@mutable v);
            v
        }
    "#;
    let verdicts = judge_prepared_source(record_literal_accepted);
    assert!(
        !verdicts.is_empty()
            && verdicts
                .iter()
                .all(|v| matches!(v, Ok(RouteVerdict::Accepted(_)))),
        "explicitly bound selection in record literal and local binding must accept: {verdicts:?}"
    );

    let record_literal_unbound = r#"
        trait A { machine clear(x: @mutable u64) reaches none; }
        data Ops { op: A::clear; }
        machine clear(x: @mutable u64) reaches none { $x = 0u64; }
        machine main() {
            let _ops: Ops = Ops { op: clear };
        }
    "#;
    assert!(
        source_rejects(record_literal_unbound),
        "record literal given an unbound machine for a requirement-typed field must reject"
    );

    let local_assignment_unbound = r#"
        trait A { machine clear(x: @mutable u64) reaches none; }
        machine clear(x: @mutable u64) reaches none { $x = 0u64; }
        machine main() {
            let _f: A::clear = clear;
        }
    "#;
    assert!(
        source_rejects(local_assignment_unbound),
        "local binding given an unbound machine for a requirement type must reject"
    );

    // 2. A declared conformer more visible than its requirement must reject.
    let more_visible_conformer = r#"
        trait PrivateReq { machine step(x: u64) -> u64 reaches none; }
        public machine exposed(x: u64) -> u64 satisfies PrivateReq::step reaches none { x }
        machine main() -> u64 { exposed(1u64) }
    "#;
    let vis_err = try_typed_or_message(more_visible_conformer)
        .expect_err("declared conformer more visible than its requirement must reject");
    assert!(
        vis_err.contains("cannot declare `satisfies PrivateReq` because `PrivateReq` is private"),
        "declared conformer more visible than its requirement must reject with visibility refusal: {vis_err}"
    );

    // 3. A declared conformer named as an exact-machine authority route must reject.
    let conformer_as_exact_route = r#"
        use {omega}/language/core/memory/layout.omg;
        use {omega}/language/core/types/reflect.omg as reflect;
        trait Issuer { machine make(x: u64) -> u64 in u64::Tagged reaches none; }
        domain u64::Tagged
            access |layout|::IssuedByAny<2, [|reflect|::callable(Issuer::make), |reflect|::callable(mint)]>;
        machine mint(x: u64) -> u64 in u64::Tagged satisfies Issuer::make reaches none {
            x as +u64::Tagged
        }
        machine main() -> u64 { mint(1u64) as -u64::Tagged }
    "#;
    let route_err = crate::tests::boundary_calls::try_typed(conformer_as_exact_route)
        .expect_err("declared conformer named as an exact-machine authority route must reject");
    assert!(
        route_err.message.contains("declared conformer"),
        "expected declared-conformer reflection refusal, got: {route_err:?}"
    );

    // 4. A row or binding expression applied to a plain machine whose body needs the
    //    requirement's authority must reject at the machine.
    let plain_machine_needs_authority_expr = r#"
        use {omega}/language/core/memory/layout.omg;
        use {omega}/language/core/types/reflect.omg as reflect;
        trait Issuer { machine make(x: u64) -> u64 in u64::Tagged reaches none; }
        domain u64::Tagged
            access |layout|::IssuedBy<|reflect|::callable(Issuer::make)>;
        machine plain_make(x: u64) -> u64 in u64::Tagged reaches none {
            x as +u64::Tagged
        }
        machine run<const F: Issuer::make>(x: u64) -> u64 reaches none {
            F(x) as -u64::Tagged
        }
        machine main() -> u64 { run::<(plain_make satisfies Issuer::make)>(1u64) }
    "#;
    let expr_typed = crate::tests::boundary_calls::try_typed(plain_machine_needs_authority_expr)
        .expect("plain_machine_needs_authority_expr parses and types");
    let expr_prepared = crate::preparation::prepare_typed_trees(expr_typed, &[], &[])
        .expect("plain_machine_needs_authority_expr prepares");
    let expr_entry = crate::tests::build_purpose::symbol(expr_prepared.trees(), "main");
    let expr_ok = crate::lowering::prepare_compilation(
        &expr_prepared,
        crate::tests::build_purpose::roster(
            &[expr_entry],
            &[None],
            source_provenance::DependencyScope::Product,
        ),
        terminal_codec::TerminalPublication::Invocation,
    )
    .is_ok_and(|compiled| {
        crate::judge_compilation(compiled.program)
            .iter()
            .all(|v| matches!(v, Ok(RouteVerdict::Accepted(_))))
    });
    assert!(
        !expr_ok,
        "binding expression cannot grant requirement establishment authority to a plain machine"
    );

    let plain_machine_needs_authority_row = r#"
        use {omega}/language/core/memory/layout.omg;
        use {omega}/language/core/types/reflect.omg as reflect;
        trait Issuer { machine make(x: u64) -> u64 in u64::Tagged reaches none; }
        domain u64::Tagged
            access |layout|::IssuedBy<|reflect|::callable(Issuer::make)>;
        machine plain_make(x: u64) -> u64 in u64::Tagged reaches none {
            x as +u64::Tagged
        }
        Selected satisfies Issuer {
            Issuer::make = plain_make;
        }
        machine main() -> u64 { Selected::make(1u64) as -u64::Tagged }
    "#;
    let row_typed = crate::tests::boundary_calls::try_typed(plain_machine_needs_authority_row)
        .expect("plain_machine_needs_authority_row parses and types");
    let row_prepared = crate::preparation::prepare_typed_trees(row_typed, &[], &[])
        .expect("plain_machine_needs_authority_row prepares");
    let row_entry = crate::tests::build_purpose::symbol(row_prepared.trees(), "main");
    let row_ok = crate::lowering::prepare_compilation(
        &row_prepared,
        crate::tests::build_purpose::roster(
            &[row_entry],
            &[None],
            source_provenance::DependencyScope::Product,
        ),
        terminal_codec::TerminalPublication::Invocation,
    )
    .is_ok_and(|compiled| {
        crate::judge_compilation(compiled.program)
            .iter()
            .all(|v| matches!(v, Ok(RouteVerdict::Accepted(_))))
    });
    assert!(
        !row_ok,
        "selection row cannot grant requirement establishment authority to a plain machine"
    );
}

#[test]
fn const_conformance_parameter_mismatch_rejects_with_selected_implementations() {
    let base = r#"
        trait Tag<T> {}
        First<T> satisfies Tag<T> {}
        Second satisfies Tag<u32> {}
        data Boxed<T, const Policy: Tag<T>> [copy] { value: T; }
        machine accept(item: Boxed<u32, First<u32>>) -> u32 { item.value }
        machine entry() -> u32 {
            let item: Boxed<u32, First<u32>> = Boxed::<u32, First<u32>> { value: 7u32 };
            let copied: Boxed<u32, First<u32>> = item;
            accept(copied)
        }
    "#;
    let typed = crate::tests::boundary_calls::typed(base);
    let form =
        crate::lowering::elaborate_generic(&typed, crate::tests::boundary_calls::entry(&typed))
            .expect("positive twin lowers");
    let verdict = judge(Ok(form)).expect("positive twin judges");
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");

    let mismatched_local = base.replace(
        "let copied: Boxed<u32, First<u32>> = item;",
        "let copied: Boxed<u32, Second> = item;",
    );
    let typed = crate::tests::boundary_calls::typed(&mismatched_local);
    let refusal =
        crate::lowering::elaborate_generic(&typed, crate::tests::boundary_calls::entry(&typed))
            .expect_err("mismatched const conformance local must reject");
    assert_eq!(
        refusal.reason,
        RefusalReason::Violation,
        "must reject as a type mismatch rather than unsupported: {refusal:?}"
    );
    assert!(
        refusal.detail.contains("Boxed<u32, Second>")
            && refusal.detail.contains("Boxed<u32, First<u32>>")
            && refusal
                .detail
                .contains("these types select different implementations"),
        "{refusal:?}"
    );

    let mismatched_param = base.replace(
        "machine accept(item: Boxed<u32, First<u32>>) -> u32 { item.value }",
        "machine accept(item: Boxed<u32, Second>) -> u32 { item.value }",
    );
    let typed = crate::tests::boundary_calls::typed(&mismatched_param);
    let refusal =
        crate::lowering::elaborate_generic(&typed, crate::tests::boundary_calls::entry(&typed))
            .expect_err("mismatched const conformance argument must reject");
    assert_eq!(
        refusal.reason,
        RefusalReason::Violation,
        "must reject as a type mismatch rather than unsupported: {refusal:?}"
    );
    assert!(
        refusal.detail.contains("Boxed<u32, Second>")
            && refusal.detail.contains("Boxed<u32, First<u32>>")
            && refusal
                .detail
                .contains("these types select different implementations"),
        "{refusal:?}"
    );
}

#[test]
fn an_explicit_instance_fills_a_callback_binder_sized_by_its_owners_const() {
    // `CountedCallback<Count>` sizes the binder by `apply`'s own `Count`. The
    // binder header resolves that argument, the explicit `measure::<FOUR>`
    // matches it, and `apply`'s generic body reads it as the form's input.
    let source = r#"
const FOUR: u64 = 4;
const TWO: u64 = 2;
machine measure<'borrow, const Length: u64>(value: @'borrow [u8; Length]) -> u64 { Length }
data CountedCallback<const Count: u64> = machine(value: @[u8; Count]) -> u64;
machine apply<const Count: u64, const Callback: CountedCallback<Count>>(value: @[u8; Count]) -> u64
{ Callback(value) }
machine main() -> bool {
    let four: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    let two: [u8; 2] = [5u8, 6u8];
    let first: u64 = apply::<FOUR, measure::<FOUR>>(@four);
    let second: u64 = apply::<TWO, measure::<TWO>>(@two);
    first == second
}
"#;
    let verdicts = judge_prepared_source(source);
    assert!(
        !verdicts.is_empty()
            && verdicts
                .iter()
                .all(|verdict| matches!(verdict, Ok(RouteVerdict::Accepted(_)))),
        "{verdicts:?}"
    );
    let unapplied = source
        .replace("measure::<FOUR>>", "measure>")
        .replace("measure::<TWO>>", "measure>");
    let errors = crate::preparation::prepare_typed_trees(
        crate::tests::boundary_calls::typed(&unapplied),
        &[],
        &[],
    )
    .expect_err("a generic machine does not fill a non-generic binder unapplied");
    assert!(
        errors
            .iter()
            .any(|error| error.message.contains("its static parameters do not match")),
        "{errors:?}"
    );
}

#[test]
fn declared_type_equations_and_singletons_coexist_with_a_finite_family_partition() {
    // A structural type equation (`Kind == Boxed<Element, N>`) defines `Kind`
    // in every alternative while `Element == u8 || Element == i32` partitions
    // `Element` into its finite family.
    let positive = r#"
data Boxed<T, const N: u64> {
    items: [T; N];
    length: u64;
}
machine inner<Kind, Element, const N: u64>(value: @Boxed<Element, N>) -> u64
requires Kind == Boxed<Element, N> && (Element == u8 || Element == i32)
{
    value.length
}
machine caller<Kind>(value: @Kind) -> u64
requires Kind == u32 || Kind == Boxed<i32, 4>
{
    transition {
        Kind == Boxed<i32, 4> -> inner::<Kind, i32, 4>(value),
        _ -> 0u64
    }
}
machine main() -> u64 {
    mutable b: Boxed<i32, 4>;
    caller::<Boxed<i32, 4>>(@b)
}
"#;
    let verdicts = judge_prepared_source(positive);
    assert!(
        !verdicts.is_empty()
            && verdicts
                .iter()
                .all(|verdict| matches!(verdict, Ok(RouteVerdict::Accepted(_)))),
        "positive declared-equation + finite-family program must pass: {verdicts:?}"
    );

    // Negative twin: a contract failure inside the template body must reject
    // rather than being bypassed by the partition.
    let bad_body = positive.replace(
        "requires Kind == Boxed<Element, N> && (Element == u8 || Element == i32)",
        "requires Kind == Boxed<Element, N> && (Element == u8 || Element == i32)\nensures result <= N",
    );
    assert_ne!(bad_body, positive);
    let rejected = judge_prepared_source(&bad_body);
    assert!(
        rejected.iter().any(|verdict| matches!(
            verdict,
            Ok(RouteVerdict::Rejected { unproved, .. }) if !unproved.is_empty()
        )),
        "unproved postcondition in partitioned template must reject: {rejected:?}"
    );

    // Negative twin: calling with an element outside the finite family rejects
    // at structural-equation resolution.
    let bad_element = r#"
data Boxed<T, const N: u64> {
    items: [T; N];
    length: u64;
}
machine inner<Kind, Element, const N: u64>(value: @Boxed<Element, N>) -> u64
requires Kind == Boxed<Element, N> && (Element == u8 || Element == i32)
{
    value.length
}
machine main() -> u64 {
    mutable b: Boxed<bool, 4>;
    inner::<Boxed<bool, 4>, bool, 4>(@b)
}
"#;
    let mut sources = crate::source_inputs::SourceMap::default();
    let source_id = sources
        .add_checked_instance(
            "bad_element/source.omg".into(),
            bad_element,
            "bad_element".into(),
            None,
            source_admission::SourceOrigin::User,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Product,
        )
        .source_id;
    let tokens = crate::frontend_fixture::Lexer::new(bad_element)
        .tokenize()
        .unwrap();
    let syntax = crate::frontend_fixture::parse_syntax_trees_with_id(source_id, &tokens).unwrap();
    let resolution_errors =
        crate::resolution::test_support::resolve_complete(crate::resolution::ResolutionRequest {
            syntax,
            sources: Some(std::sync::Arc::new(sources)),
            top_level_bindings: Vec::new(),
            retained_base: None,
        })
        .expect_err("unlisted Element = bool must reject");
    assert!(
        resolution_errors.iter().any(|error| error
            .message
            .contains("requires type predicate does not hold")),
        "unlisted Element = bool must fail the requires type predicate: {resolution_errors:?}"
    );

    // Closed singleton equality (`Kind == Boxed<u8, 4>`) also combines cleanly
    // with a finite-family partition on another binder without creating a
    // Cartesian product.
    let singleton_and_family = r#"
data Boxed<T, const N: u64> {
    items: [T; N];
    length: u64;
}
machine inner<Kind, Element>(value: @Boxed<u8, 4>) -> u64
requires Kind == Boxed<u8, 4>
requires Element == u8 || Element == i32
{
    value.length
}
machine main() -> u64 {
    mutable b: Boxed<u8, 4>;
    inner::<Boxed<u8, 4>, i32>(@b)
}
"#;
    let verdicts = judge_prepared_source(singleton_and_family);
    assert!(
        !verdicts.is_empty()
            && verdicts
                .iter()
                .all(|verdict| matches!(verdict, Ok(RouteVerdict::Accepted(_)))),
        "singleton + finite family must pass: {verdicts:?}"
    );

    // Two independent multi-way finite families remain refused rather than
    // silently forming a Cartesian product.
    let two_families = r#"
machine entry<Left, Right>()
requires Left == u8 || Left == u16
requires Right == i32 || Right == i64
{}
"#;
    let typed = crate::tests::boundary_calls::typed(two_families);
    let forms = crate::lowering::elaborate_generic_forms(
        &typed,
        &[crate::tests::boundary_calls::entry(&typed)],
    );
    assert!(
        matches!(
            forms,
            Err(ref refusal) if refusal.reason == RefusalReason::Unsupported
        ),
        "two independent multi-way families must stay refused: {forms:?}"
    );
}

#[test]
fn open_const_generic_call_expressions_judge_arithmetic_bitwise_shifts_and_comparisons() {
    use terminal_interpreter::{
        TerminalExecutionResult, TerminalExecutionStatus, TerminalProgram, TerminalScalarValue,
    };

    let assert_runs_to = |source: &str, expected: u128| {
        let verdicts = judge_prepared_source(source);
        assert!(
            !verdicts.is_empty()
                && verdicts
                    .iter()
                    .all(|v| matches!(v, Ok(RouteVerdict::Accepted(_)))),
            "all forms (generic and closed) must pass: {verdicts:?}"
        );
        let Ok(RouteVerdict::Accepted(accepted)) = &verdicts[0] else {
            unreachable!();
        };
        let publication = accepted.publish_invocation().unwrap();
        let program = TerminalProgram::borrow(publication.artifact.view()).unwrap();
        let mut instance = program.instantiate(Default::default()).unwrap();
        let actual = instance
            .invoke(&mut terminal_work::WorkMeter::with_budget(1_000))
            .unwrap();
        assert!(
            matches!(
                actual,
                TerminalExecutionStatus::Complete(TerminalExecutionResult::Scalar(
                    TerminalScalarValue::Integer {
                        value: semantic_vocabulary::IntegerValue::Unsigned(value),
                        ..
                    }
                )) if value == expected
            ),
            "expected unsigned {expected}, got {actual:?}"
        );
    };

    let positive_div = r#"
machine leaf<const K: u64>() -> u64 ensures result == K { K }
machine div_const<const N: u64, const D: u64>() -> u64
requires D > 0u64
ensures result == N / D
{
    leaf::<N / D>()
}
machine main() -> u64 { div_const::<14u64, 3u64>() }
"#;
    assert_runs_to(positive_div, 4);

    // Negative twin: without `requires D > 0u64`, the body's `leaf::<N / D>()`
    // argument must fail exact-division proof checking.
    let negative_div = r#"
machine leaf<const K: u64>() -> u64 ensures result == K { K }
machine div_const<const N: u64, const D: u64>() -> u64 {
    leaf::<N / D>()
}
machine main() -> u64 { div_const::<14u64, 3u64>() }
"#;
    let div_verdicts = judge_prepared_source(negative_div);
    assert!(
        div_verdicts.iter().any(
            |v| matches!(v, Ok(RouteVerdict::Rejected { unproved, .. }) if !unproved.is_empty())
        ),
        "open const division without nonzero divisor guard must fail proof checking: {div_verdicts:?}"
    );

    let positive_rem = r#"
machine leaf<const K: u64>() -> u64 ensures result == K { K }
machine rem_const<const N: u64, const D: u64>() -> u64
requires D > 0u64
ensures result == N % D
{
    leaf::<N % D>()
}
machine main() -> u64 { rem_const::<14u64, 3u64>() }
"#;
    assert_runs_to(positive_rem, 2);

    let negative_rem = r#"
machine leaf<const K: u64>() -> u64 ensures result == K { K }
machine rem_const<const N: u64, const D: u64>() -> u64 {
    leaf::<N % D>()
}
machine main() -> u64 { rem_const::<14u64, 3u64>() }
"#;
    let rem_verdicts = judge_prepared_source(negative_rem);
    assert!(
        rem_verdicts.iter().any(
            |v| matches!(v, Ok(RouteVerdict::Rejected { unproved, .. }) if !unproved.is_empty())
        ),
        "open const remainder without nonzero divisor guard must fail proof checking: {rem_verdicts:?}"
    );

    let positive_shift = r#"
machine leaf<const K: u64>() -> u64 ensures result == K { K }
machine shr_const<const N: u64, const S: u64>() -> u64
requires S < 64u64
ensures result == (N >> S)
{
    leaf::<(N >> S)>()
}
machine main() -> u64 { shr_const::<20u64, 2u64>() }
"#;
    assert_runs_to(positive_shift, 5);

    let negative_shift = r#"
machine leaf<const K: u64>() -> u64 ensures result == K { K }
machine shr_const<const N: u64, const S: u64>() -> u64 {
    leaf::<(N >> S)>()
}
machine main() -> u64 { shr_const::<20u64, 2u64>() }
"#;
    let shift_verdicts = judge_prepared_source(negative_shift);
    assert!(
        shift_verdicts.iter().any(
            |v| matches!(v, Ok(RouteVerdict::Rejected { unproved, .. }) if !unproved.is_empty())
        ),
        "open const shift without shift-count bound must fail proof checking: {shift_verdicts:?}"
    );

    let positive_bitwise_and_bool = r#"
machine leaf<const K: u64>() -> u64 ensures result == K { K }
machine leaf_flag<const Flag: bool>() -> u64
ensures result <= 1u64
{
    transition { Flag -> 1u64, _ -> 0u64 }
}
machine require_flag<const Flag: bool>() -> u64
requires Flag
ensures result == 1u64
{
    1u64
}
machine combine<const N: u64, const M: u64, const B: bool>() -> u64
requires N < M
{
    let masked: u64 = leaf::<(N & 15u64) | 2u64>();
    let inverted: u64 = leaf::<(~N) & 15u64>();
    let cmp: u64 = require_flag::<(N < M)>();
    let flipped: u64 = leaf_flag::<!B>();
    masked + inverted + cmp + flipped
}
machine main() -> u64 { combine::<21u64, 30u64, false>() }
"#;
    // (21 & 15) | 2 = 7; (~21) & 15 = 10; (21 < 30) = 1; !false = 1 => 19.
    assert_runs_to(positive_bitwise_and_bool, 19);

    let negative_comparison =
        positive_bitwise_and_bool.replace("requires N < M", "requires N <= M");
    let comparison_verdicts = judge_prepared_source(&negative_comparison);
    assert!(
        comparison_verdicts.iter().any(
            |v| matches!(v, Ok(RouteVerdict::Rejected { unproved, .. }) if !unproved.is_empty())
        ),
        "open const comparison without strict ordering guard must fail proof checking: {comparison_verdicts:?}"
    );
}

fn assert_prepared_runs_to(source: &str, expected: u128) {
    use terminal_interpreter::{
        TerminalExecutionResult, TerminalExecutionStatus, TerminalProgram, TerminalScalarValue,
    };

    let verdicts = judge_prepared_source(source);
    assert!(
        !verdicts.is_empty()
            && verdicts
                .iter()
                .all(|v| matches!(v, Ok(RouteVerdict::Accepted(_)))),
        "all forms (generic and closed) must pass: {verdicts:?}"
    );
    let Ok(RouteVerdict::Accepted(accepted)) = &verdicts[0] else {
        unreachable!();
    };
    let publication = accepted.publish_invocation().unwrap();
    let program = TerminalProgram::borrow(publication.artifact.view()).unwrap();
    let mut instance = program.instantiate(Default::default()).unwrap();
    let actual = instance
        .invoke(&mut terminal_work::WorkMeter::with_budget(1_000))
        .unwrap();
    assert!(
        matches!(
            actual,
            TerminalExecutionStatus::Complete(TerminalExecutionResult::Scalar(
                TerminalScalarValue::Integer {
                    value: semantic_vocabulary::IntegerValue::Unsigned(value),
                    ..
                }
            )) if value == expected
        ),
        "expected unsigned {expected}, got {actual:?}"
    );
}

#[test]
fn match_returns_rigid_type_parameter_and_specializes() {
    let generic_pick = r#"
machine entry<T>(flag: bool, a: T, b: T) -> T {
    match flag {
        true -> a,
        false -> b,
    }
}
"#;
    let verdict = judge(Ok(parameter_form(generic_pick))).expect("rigid match elaborates");
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");

    let specialized = r#"
data Pair { left: u64; right: u64; }
machine pick<T>(flag: bool, a: T, b: T) -> T {
    match flag {
        true -> a,
        false -> b,
    }
}
machine main() -> u64 {
    let x: u64 = pick::<u64>(true, 10u64, 20u64);
    let y: u64 = pick::<u64>(false, 10u64, 20u64);
    let p: Pair = pick::<Pair>(
        false,
        Pair { left: 1u64, right: 2u64 },
        Pair { left: 3u64, right: 4u64 },
    );
    x +% y +% p.right
}
"#;
    assert_prepared_runs_to(specialized, 34);

    let mismatched_arms = r#"
machine entry<T, U>(flag: bool, a: T, b: U) -> T {
    match flag {
        true -> a,
        false -> b,
    }
}
"#;
    let typed = crate::tests::boundary_calls::typed(mismatched_arms);
    let entry = crate::tests::boundary_calls::entry(&typed);
    let refusal = crate::lowering::elaborate_generic(&typed, entry)
        .expect_err("mismatched rigid arm types must reject");
    assert_eq!(refusal.reason, RefusalReason::Violation, "{refusal:?}");
}

#[test]
fn match_on_float_subject_lowers_checks_and_runs_ieee_equality() {
    let positive = r#"
machine classify64(x: f64) -> u64 ensures result <= 3u64 {
    match x {
        0.0 -> 1u64,
        1.5 -> 2u64,
        _ -> 3u64,
    }
}
machine classify32(x: f32) -> u64 ensures result <= 7u64 {
    match x {
        2.5 -> 7u64,
        _ -> 4u64,
    }
}
machine guarded64(x: f64, flag: bool) -> u64 ensures result <= 10u64 {
    match x {
        0.0 if flag -> 10u64,
        0.0 -> 5u64,
        _ -> 1u64,
    }
}
machine main() -> u64 {
    classify64(0.0f64)
        +% classify64(-0.0f64)
        +% classify64(1.5f64)
        +% classify64(9.0f64)
        +% classify32(2.5f32)
        +% classify32(-0.0f32)
        +% guarded64(-0.0f64, true)
        +% guarded64(-0.0f64, false)
}
"#;
    // 1 + 1 + 2 + 3 + 7 + 4 + 10 + 5 = 33.
    assert_prepared_runs_to(positive, 33);

    let missing_wildcard = r#"
machine main(x: f64) -> u64 {
    match x {
        0.0 -> 1u64,
        1.5 -> 2u64,
    }
}
"#;
    let typed = crate::tests::boundary_calls::try_typed(missing_wildcard);
    match typed {
        Err(diagnostic) => assert!(!diagnostic.message.is_empty()),
        Ok(typed) => {
            let entry = crate::tests::build_purpose::symbol(&typed, "main");
            let verdict = judge(crate::lowering::elaborate_closure(&typed, entry))
                .expect("elaborates for coverage rejection");
            assert!(
                matches!(verdict, RouteVerdict::Rejected { .. }),
                "float match without wildcard must reject: {verdict:?}"
            );
        }
    }

    let wrong_pattern_type = r#"
machine main(x: f64) -> u64 {
    match x {
        0u64 -> 1u64,
        _ -> 2u64,
    }
}
"#;
    let typed = crate::tests::boundary_calls::try_typed(wrong_pattern_type);
    match typed {
        Err(diagnostic) => assert!(!diagnostic.message.is_empty()),
        Ok(typed) => {
            let entry = crate::tests::build_purpose::symbol(&typed, "main");
            let refusal = crate::lowering::elaborate_closure(&typed, entry)
                .expect_err("mismatched u64 pattern on f64 subject must reject");
            assert_eq!(refusal.reason, RefusalReason::Violation, "{refusal:?}");
        }
    }
}
