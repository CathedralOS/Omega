//! A condition cannot make its own arithmetic safe. These tests enter the
//! declaration phase directly, including declarations with no executable body.

use crate::tests::*;

fn number(value: u128) -> ScalarTerm {
    ScalarTerm::integer(
        integer_type(IntegerSign::Unsigned),
        IntegerValue::Unsigned(value),
    )
    .unwrap()
}

fn subtract(left: ScalarTerm, right: ScalarTerm) -> ScalarTerm {
    ScalarTerm::exact_integer_subtract(integer_type(IntegerSign::Unsigned), left, right).unwrap()
}

fn nonnegative(term: ScalarTerm) -> Proposition {
    Proposition::LessOrEqual(number(0), term)
}

fn form(clauses: Vec<Proposition>) -> Checked<()> {
    let elaboration = lower(vec![Machine {
        requires: clauses,
        ..machine(vec![u32_type(), u32_type()], vec![returns(unsigned(0))])
    }])?;
    let mut activity = crate::ProofSearchActivity::default();
    crate::formation::module(&elaboration.module, &[], &mut activity)
}

#[test]
fn carrier_bounds_form_maximum_subtraction_without_using_its_clause() {
    form(vec![nonnegative(subtract(
        number(u32::MAX.into()),
        formal(1, u32_type()),
    ))])
    .unwrap();
}

#[test]
fn a_clause_cannot_use_its_own_consequence_to_form_subtraction() {
    let error = form(vec![nonnegative(subtract(
        formal(1, u32_type()),
        number(1),
    ))])
    .unwrap_err();
    assert_eq!(error.reason, RefusalReason::Violation);
}

#[test]
fn independent_bounds_form_terms_in_either_authored_order() {
    let guarded = nonnegative(subtract(formal(1, u32_type()), number(1)));
    let independent = Proposition::LessOrEqual(number(1), formal(1, u32_type()));
    form(vec![guarded.clone(), independent.clone()]).unwrap();
    form(vec![independent, guarded]).unwrap();
}

#[test]
fn mutually_pending_clauses_supply_no_premises() {
    let first = Proposition::LessOrEqual(number(1), subtract(formal(1, u32_type()), number(1)));
    let second = Proposition::LessOrEqual(number(1), subtract(formal(2, u32_type()), number(1)));
    assert_eq!(
        form(vec![first, second]).unwrap_err().reason,
        RefusalReason::Violation
    );
}

#[test]
fn nested_children_form_before_their_results_supply_carrier_bounds() {
    let maximum = number(u32::MAX.into());
    let child = subtract(maximum.clone(), formal(1, u32_type()));
    form(vec![nonnegative(subtract(maximum, child))]).unwrap();
    let bad_child = subtract(formal(1, u32_type()), number(1));
    assert!(
        form(vec![nonnegative(subtract(
            number(u32::MAX.into()),
            bad_child
        ))])
        .is_err()
    );
}

#[test]
fn a_decided_disjunction_does_not_erase_an_unformed_occurrence() {
    let hidden = nonnegative(subtract(formal(1, u32_type()), number(1)));
    assert!(
        form(vec![Proposition::Disjunction(vec![
            Proposition::Truth,
            hidden
        ])])
        .is_err()
    );
}

#[test]
fn a_bodyless_contract_is_not_exempt_from_formation() {
    let mut elaboration =
        lower(vec![machine(vec![u32_type()], vec![returns(unsigned(0))])]).unwrap();
    let mut declared = elaboration.module.machines[0].contract.clone();
    declared.requires = vec![nonnegative(subtract(formal(1, u32_type()), number(1)))];
    elaboration
        .module
        .execution
        .declaration_contracts
        .push(declared);
    let mut activity = crate::ProofSearchActivity::default();
    assert_eq!(
        crate::prepare_contract_checking(&mut elaboration, &mut activity)
            .err()
            .unwrap()
            .reason,
        RefusalReason::Violation
    );
}

#[test]
fn predicate_definitions_form_without_assuming_their_bodies() {
    let mut module = terminal_psi::TerminalModule::declarations();
    let mut identities = module.identities.into_builder();
    let declaration = identities.intern("test-predicate");
    module.identities = identities.build();
    let input = formal(1, u32_type());
    module
        .scalars
        .scalar_predicate_definitions
        .push(terminal_psi::ScalarPredicateDefinition {
            declaration,
            parameters: vec![terminal_psi::ValueDeclaration {
                id: id(1),
                scalar_type: ScalarType::Integer(integer_type(IntegerSign::Unsigned)),
                qualifications: semantic_vocabulary::ScalarQualificationSetId::ZERO,
            }],
            type_parameters: vec![],
            body: terminal_psi::MathematicalPredicateBody::Proposition(Proposition::Conjunction(
                vec![
                    Proposition::LessOrEqual(number(1), input.clone()),
                    nonnegative(subtract(input.clone(), number(1))),
                ],
            )),
        });
    let mut activity = crate::ProofSearchActivity::default();
    let error = crate::formation::module(&module, &[], &mut activity).unwrap_err();
    assert_eq!(error.reason, RefusalReason::Violation);
    assert!(
        error
            .detail
            .contains("mathematical definition: contract arithmetic is not proved total")
    );
    module.scalars.scalar_predicate_definitions[0].body =
        terminal_psi::MathematicalPredicateBody::Proposition(nonnegative(subtract(
            number(u32::MAX.into()),
            input,
        )));
    crate::formation::module(&module, &[], &mut activity).unwrap();
}

#[test]
fn received_alignment_contracts_require_readable_root_storage_and_a_live_case() {
    use semantic_vocabulary::{CanonicalStructuralPathSegment, ScalarReadProjection};
    use terminal_psi::{StructuralAccess, StructuralTypeShape};

    let accepted = accepted_source(
        "data Cell { word: u64; }
         data Slot { case Full(word: u64); case Empty; }
         machine inspect(cell: @Cell, slot: @Slot) -> bool { true }
         machine build_entry() {
             let cell: Cell = Cell { word: 7u64 };
             let slot: Slot = Slot::Empty;
             let checked: bool = inspect(@cell, @slot);
         }",
    );
    let original = &accepted.elaboration.module;
    let machine = original
        .machines
        .iter()
        .find(|machine| machine.contract.structural_parameters.len() == 2)
        .expect("inspect has a structural input");
    let formal = &machine.contract.structural_parameters[0];
    let StructuralTypeShape::Record { fields, .. } = &original
        .structural_type(formal.structural_type)
        .unwrap()
        .shape
    else {
        panic!("expected the Cell input");
    };
    let field = ScalarReadProjection::from(CanonicalStructuralPathSegment::Field(fields[0].id));
    let sum = &machine.contract.structural_parameters[1];
    let StructuralTypeShape::Sum { cases } =
        &original.structural_type(sum.structural_type).unwrap().shape
    else {
        panic!("expected the Slot input");
    };
    let full = cases.iter().find(|case| !case.fields.is_empty()).unwrap();
    let payload = vec![
        CanonicalStructuralPathSegment::Case(full.id).into(),
        CanonicalStructuralPathSegment::Field(full.fields[0].id).into(),
    ];
    let ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    for (input, mut path, access, detail) in [
        (
            formal,
            vec![],
            StructuralAccess::WriteOnlyBorrow,
            "readable storage root",
        ),
        (
            formal,
            vec![field],
            StructuralAccess::WriteOnlyBorrow,
            "readable storage root",
        ),
        (sum, payload, StructuralAccess::SharedBorrow, "active case"),
    ] {
        path.push(ScalarReadProjection::Alignment);
        let measured = ScalarTerm::structural_read(input.place, path, ty).unwrap();
        let requirement = Proposition::LessOrEqual(
            ScalarTerm::integer(ty.as_integer().unwrap(), IntegerValue::Unsigned(1)).unwrap(),
            measured,
        );
        let mut module = original.clone();
        let mut bodyless = machine.contract.clone();
        bodyless.requires = vec![requirement];
        bodyless.structural_parameters[input.position as usize].access = access;
        module.execution.declaration_contracts.push(bodyless);
        let refusal = crate::formation::module(&module, &[], &mut Default::default())
            .expect_err("a declaration must establish the subject of its observation");
        assert!(refusal.detail.contains(detail), "{refusal:?}");
    }
}

#[test]
fn byte_predicate_contracts_reject_nonbyte_inputs_under_a_false_precondition() {
    const SOURCE: &str = r#"
machine observes<'input>(value: @'input u32) -> bool
ensures result == true
{ true }
machine build_entry() {
    let number: u32 = 37;
    let verdict: bool = observes(@number);
}
"#;
    let accepted = accepted_source(SOURCE);
    let original = &accepted.elaboration.module;
    let machine = original
        .machines
        .iter()
        .find(|machine| machine.contract.structural_parameters.len() == 1)
        .expect("the ordinary helper retains its actual borrowed input");
    let input = &machine.contract.structural_parameters[0];
    assert_eq!(input.access, terminal_psi::StructuralAccess::SharedBorrow);
    assert_eq!(
        machine.structural_parameters,
        machine.contract.structural_parameters
    );
    assert!(
        matches!(original.structural_type(input.structural_type).unwrap().shape,
        terminal_psi::StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(integer))
            if integer == integer_type(IntegerSign::Unsigned))
    );
    let contract_id = machine.contract.id;
    let predicate = Proposition::Equal(
        ScalarTerm::byte_sequence_predicate(
            semantic_vocabulary::ByteSequencePredicate::AsciiOnly,
            input.place,
            Vec::new(),
        ),
        ScalarTerm::Boolean(true),
    );
    // A false precondition cannot erase a malformed input observation from
    // either side of the ordinary callable contract. Keep the actual input
    // and existing guarantee obligation while changing only its proposition.
    for completion in [false, true] {
        let mut module = original.clone();
        let change = |contract: &mut terminal_psi::MachineContract| {
            contract.requires = vec![Proposition::Falsehood];
            if completion {
                assert_eq!(contract.ensures.len(), 1);
                contract.ensures[0].proposition = predicate.clone();
            } else {
                contract.requires.push(predicate.clone());
            }
            contract.source_checked_requires = contract.requires.clone();
        };
        for machine in &mut module.machines {
            if machine.contract.id == contract_id {
                change(&mut machine.contract);
            }
        }
        for contract in &mut module.execution.declaration_contracts {
            if contract.id == contract_id {
                change(contract);
            }
        }
        let mut activity = crate::ProofSearchActivity::default();
        let refusal = crate::formation::module(&module, &[], &mut activity)
            .expect_err("a byte predicate cannot observe the helper's genuine u32 input");
        assert!(
            refusal.detail.contains("byte predicate"),
            "the wrong byte carrier must be the refusal: {refusal:?}"
        );
    }
}

#[test]
fn guarantees_cannot_form_an_input_precondition() {
    let mut elaboration =
        lower(vec![machine(vec![u32_type()], vec![returns(unsigned(0))])]).unwrap();
    let contract = &mut elaboration.module.machines[0].contract;
    contract.requires = vec![nonnegative(subtract(formal(1, u32_type()), number(1)))];
    contract.ensures.push(terminal_psi::ContractClause {
        obligation: id(1),
        proposition: Proposition::LessOrEqual(number(1), formal(1, u32_type())),
    });
    let mut activity = crate::ProofSearchActivity::default();
    assert!(crate::formation::module(&elaboration.module, &[], &mut activity).is_err());
}

#[test]
fn replay_formation_is_an_explicit_searching_entrance() {
    let mut elaboration = lower(vec![Machine {
        requires: vec![nonnegative(subtract(
            number(u32::MAX.into()),
            formal(1, u32_type()),
        ))],
        ..machine(vec![u32_type()], vec![returns(unsigned(0))])
    }])
    .unwrap();
    let mut activity = crate::ProofSearchActivity::default();
    let before = activity.started();
    let _scope = crate::prepare_contract_checking(&mut elaboration, &mut activity).unwrap();
    assert!(activity.started() > before);
}

fn source_result(text: &str) -> RouteVerdict {
    crate::tests::build_purpose::judge_build(text).unwrap()
}

fn accepted_source(text: &str) -> Box<crate::AcceptedClosure> {
    let verdict = source_result(text);
    let RouteVerdict::Accepted(accepted) = verdict else {
        panic!("{verdict:?}");
    };
    accepted
}

fn executed_source(text: &str) {
    // A formed contract must still survive publication and execution of the
    // same body. A bodyless boundary is checked separately without a provider.
    let publication = accepted_source(text).publish_invocation().unwrap();
    let program =
        terminal_interpreter::TerminalProgram::borrow(publication.artifact.view()).unwrap();
    let mut instance = program.instantiate(Default::default()).unwrap();
    let status = instance
        .invoke(&mut terminal_work::WorkMeter::with_budget(10_000))
        .unwrap();
    assert_eq!(
        status,
        terminal_interpreter::TerminalExecutionStatus::Complete(
            terminal_interpreter::TerminalExecutionResult::Unit
        )
    );
}

fn rejected_source(text: &str) {
    let verdict = source_result(text);
    match verdict {
        RouteVerdict::Rejected { .. } => {}
        RouteVerdict::Accepted(_) => panic!("invalid contract arithmetic was accepted"),
        other => panic!("invalid contract arithmetic was not rejected: {other:?}"),
    }
}

#[test]
fn source_contract_integer_casts_form_before_their_clauses() {
    const SOURCE: &str = r#"
machine widen(value: u32) -> u64
ensures result == (value as u64)
{ value as u64 }
machine narrow(value: u64) -> u32
requires value <= 4294967295
ensures result == (value as u32)
{ value as u32 }
machine build_entry() { let roundtrip: u32 = narrow(widen(37)); }
"#;
    executed_source(SOURCE);

    let unbounded = SOURCE.replace("requires value <= 4294967295", "");
    let RouteVerdict::Rejected { violations, .. } = source_result(&unbounded) else {
        panic!("the narrowing clause must be rejected at formation");
    };
    assert!(
        violations.iter().any(|row| row
            .statement
            .contains("contract arithmetic is not proved total before its condition")),
        "{violations:?}",
    );
}

#[test]
fn source_contract_alternatives_keep_both_inputs_and_refuse_a_third() {
    const SOURCE: &str = r#"
machine choose(flags: u32) -> u32
requires flags == 34603008 || flags == 36700160
ensures result == flags && result <= 36700160
{ flags }
machine build_entry() {
    let first: u32 = choose(34603008);
    let second: u32 = choose(36700160);
}
"#;
    let pruned = SOURCE.replace(
        "requires flags == 34603008",
        "requires (u16 == u8 && flags == 0) || flags == 34603008",
    );
    for positive in [SOURCE, pruned.as_str()] {
        executed_source(positive);
        let invalid = positive.replace("choose(34603008)", "choose(0)");
        let verdict = source_result(&invalid);
        assert!(
            matches!(verdict, RouteVerdict::Rejected { ref unproved, .. }
                if unproved.iter().any(|row| matches!(row.kind, ObligationKind::CallRequirement { .. }))),
            "{verdict:?}",
        );
    }
}

#[test]
fn source_true_alternative_does_not_erase_unformed_subtraction() {
    let verdict = source_result(
        r#"
machine choose(flags: u32) -> u32
requires true || flags - 1 <= 4294967295u32
{ flags }
machine build_entry() { let selected: u32 = choose(0); }
"#,
    );
    let RouteVerdict::Rejected { violations, .. } = verdict else {
        panic!("the alternative cannot form its own subtraction: {verdict:?}");
    };
    assert!(
        violations.iter().any(|row| row
            .statement
            .contains("contract arithmetic is not proved total before its condition")),
        "{violations:?}",
    );
}

#[test]
fn source_maximum_subtraction_forms_but_the_caller_still_owes_the_bound() {
    const SOURCE: &str = r#"
machine append(offset: u64, size: u64) -> u64
requires size <= 18446744073709551615u64 - offset
{ offset + size }
machine build_entry() { let end: u64 = append(17, 23); }
"#;
    executed_source(SOURCE);
    rejected_source(&SOURCE.replace("append(17, 23)", "append(18446744073709551615u64, 1)"));
}

#[test]
fn source_packed_comparison_forms_each_exact_operation_from_independent_bounds() {
    const SOURCE: &str = r#"
machine packed(rest: u8, count: u8) -> u8
requires rest <= 9, count <= 9, rest + count * 10 <= 99
{ rest }
machine build_entry() { let value: u8 = packed(9, 9); }
"#;
    executed_source(SOURCE);

    // 26 * 10 can overflow the child before the sum is formed. With the
    // child bounded to 90, 166 + 90 can still overflow the sum.
    for invalid in [
        SOURCE.replace("count <= 9", "count <= 26"),
        SOURCE.replace("rest <= 9", "rest <= 166"),
    ] {
        let verdict = source_result(&invalid);
        let RouteVerdict::Rejected { violations, .. } = verdict else {
            panic!("an operation can overflow before its comparison forms: {verdict:?}");
        };
        let [violation] = violations.as_slice() else {
            panic!("expected a single formation violation: {violations:?}");
        };
        assert!(
            violation
                .statement
                .contains("contract arithmetic is not proved total before its condition"),
            "{violation:?}"
        );
    }
}

#[test]
fn a_record_domain_uses_its_carrier_default_but_not_another_named_domain() {
    const SOURCE: &str = r#"
data Reading requires number >= 1 { number: u32; }
domain Reading::First requires self.number >= 1, self.number - 1 <= 4294967295u32;
domain Reading::Second requires self.number - 1 <= 4294967295u32;
machine build_entry() { let reading: Reading = Reading { number: 1 }; }
"#;
    executed_source(SOURCE);

    let verdict = source_result(&SOURCE.replace(" requires number >= 1", ""));
    let RouteVerdict::Rejected { violations, .. } = verdict else {
        panic!("an unrelated named domain supplied the lower bound: {verdict:?}");
    };
    let [violation] = violations.as_slice() else {
        panic!("expected a single formation violation: {violations:?}");
    };
    assert!(
        violation
            .statement
            .contains("data domain: contract arithmetic is not proved total before its condition"),
        "{violation:?}"
    );
}

#[test]
fn a_record_domains_subject_uses_the_same_carrier_observations() {
    let mut accepted = accepted_source(
        r#"
data Reading requires number >= 1 { number: u32; }
domain Reading::Nonzero requires self.number - 1 <= 4294967295u32;
machine build_entry() {}
"#,
    );
    let module = &mut accepted.elaboration.module;
    let predicate = module.types.structural_domains[0]
        .predicate
        .as_mut()
        .unwrap();
    let number_field = ScalarTerm::integer_field_path(
        id(7),
        vec![CanonicalStructuralPathSegment::Field(id(1))],
        integer_type(IntegerSign::Unsigned),
    );
    predicate.subject = id(7);
    predicate.proposition =
        Proposition::LessOrEqual(subtract(number_field, number(1)), number(u32::MAX.into()));
    let mut activity = crate::ProofSearchActivity::default();
    crate::formation::module(module, &[], &mut activity).unwrap();

    module.types.structural_domains[0]
        .predicate
        .as_mut()
        .unwrap()
        .subject = id(8);
    let refusal = crate::formation::module(module, &[], &mut activity).unwrap_err();
    assert_eq!(refusal.reason, RefusalReason::ForeignIdentity);
    assert!(
        refusal
            .detail
            .contains("contract field has no declared root")
    );
}

#[test]
fn a_projected_domain_uses_its_field_carriers_default() {
    const SOURCE: &str = r#"
data Reading requires number >= 1 { number: u32; }
domain Reading::Nonzero requires self.number - 1 <= 4294967295u32;
data Carry { item: Reading in Nonzero; }
machine build_entry() {}
"#;
    executed_source(SOURCE);
}

#[test]
fn deeply_projected_defaults_form_before_their_enclosing_defaults() {
    let source = r#"
data Reading requires number >= 1 { number: u32; }
data Envelope requires reading.number - 1 <= 4294967295u32 { reading: Reading; }
domain Envelope::Checked requires self.reading.number - 1 <= 4294967294u32;
data Carry { item: Envelope in Checked; }
machine build_entry() {}
"#;
    executed_source(source);
}

#[test]
fn a_field_carriers_default_cannot_form_arithmetic_on_its_sibling_or_root() {
    const SOURCE: &str = r#"
data Reading requires number >= 1 { number: u32; }
domain Reading::Nonzero requires self.number - 1 <= 4294967295u32;
data Bare { number: u32; }
data Carry requires item.number - 1 <= 4294967294u32 {
    item: Reading in Nonzero;
    backup: Bare;
    number: u32;
}
machine build_entry() {}
"#;
    executed_source(SOURCE);

    for path in ["backup.number", "number"] {
        let verdict = source_result(&SOURCE.replace("item.number - 1", &format!("{path} - 1")));
        let RouteVerdict::Rejected { violations, .. } = verdict else {
            panic!("the bound on item.number escaped its projection: {verdict:?}");
        };
        let [violation] = violations.as_slice() else {
            panic!("expected a single formation violation: {violations:?}");
        };
        assert!(
            violation.statement.contains(
                "data domain: contract arithmetic is not proved total before its condition"
            ),
            "{violation:?}"
        );
    }
}

#[test]
fn a_bound_on_one_field_does_not_form_its_neighbors_subtraction() {
    const SOURCE: &str = r#"
data Pair [copy] { first: u32; second: u32; }
machine consume(value: @Pair)
requires value.first >= 1, value.first - 1 <= 4294967295u32
{ }
machine build_entry() { let value: Pair = Pair { first: 7, second: 0 }; consume(@value); }
"#;
    executed_source(SOURCE);
    rejected_source(&SOURCE.replace("value.first - 1", "value.second - 1"));
}

#[test]
fn completion_storage_does_not_inherit_the_inputs_nonzero_bound() {
    const SOURCE: &str = r#"
data Cell { value: u32; }
machine retain(value: @mutable Cell)
requires value.value >= 1
ensures old(value.value) - 1 <= 4294967295u32
{ value.value = 0; }
machine build_entry() { mutable value: Cell = Cell { value: 7 }; retain(@mutable value); }
"#;
    executed_source(SOURCE);
    rejected_source(&SOURCE.replace("old(value.value) - 1", "value.value - 1"));
}

#[test]
fn independent_result_guarantees_can_form_a_later_guarantee() {
    const SOURCE: &str = r#"
machine positive() -> u32
ensures result >= 1, result - 1 == 0
{ 1 }
machine build_entry() { let value: u32 = positive(); }
"#;
    executed_source(SOURCE);
    rejected_source(&SOURCE.replace("result >= 1, ", ""));
}

#[test]
fn scalar_domains_must_form_before_membership_can_supply_their_predicate() {
    const SOURCE: &str = r#"
domain u32::Nonzero requires self >= 1, self - 1 <= 4294967295u32;
machine build_entry() { let value: u32 in Nonzero = 7 as +Nonzero; }
"#;
    executed_source(SOURCE);
    rejected_source(&SOURCE.replace("self >= 1, ", ""));
}

#[test]
fn data_requirements_keep_each_partial_field_occurrence() {
    const SOURCE: &str = r#"
data Count [copy] requires value >= 1, value - 1 <= 4294967295u32 { value: u32; }
machine build_entry() { let value: Count = Count { value: 7 }; }
"#;
    executed_source(SOURCE);
    rejected_source(&SOURCE.replace("value >= 1, ", ""));
}

#[test]
fn bodyless_crash_guards_need_their_own_formed_input_context() {
    const SOURCE: &str = r#"
boundary trait Device {
    machine read(value: u32) -> u32
    reaches none
    requires value >= 1
    crashes? Trap value - 1 == 0;
}
machine build_entry() { let value: u32 = Device::read(2); }
"#;
    accepted_source(SOURCE);
    rejected_source(&SOURCE.replace("requires value >= 1", "requires true"));
}

#[test]
fn overflow_policies_do_not_remove_contract_divisor_obligations() {
    for policy in ["%", "|"] {
        let source = format!(
            r#"
machine divide(left: u32, right: u32) -> u32
requires right > 0
ensures result == left /{policy} right
{{ left /{policy} right }}
machine build_entry() {{ let value: u32 = divide(31, 3); }}
"#
        );
        executed_source(&source);
        rejected_source(&source.replace("requires right > 0", "requires true"));
    }
}

/// Nested computations retain their policy and every inner formation question,
/// including when an outer multiplication cannot change the final value.
#[test]
fn nested_summary_arithmetic_keeps_each_inner_formation_obligation() {
    let source = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../../../../../tests/fixtures/calls/run/scalar_contract_route_exit/main.omg"
    ))
    .replace("machine main()", "machine build_entry()");
    executed_source(&source);

    let guarded = r#"
machine nested(value: u8) -> u8
requires value <= 254
ensures result == (value + 1u8) * 0u8
{ 0u8 }
machine build_entry() { let value: u8 = nested(0u8); }
"#;
    executed_source(guarded);
    rejected_source(&guarded.replace("requires value <= 254", "requires true"));
}

#[test]
fn mathematical_domain_predicates_follow_construction_and_replacement_values() {
    const SOURCE: &str = r#"
domain u32::Small requires embed(self) + 1 <= 8;
data Reading { number: u32; }
domain Reading::Limited requires embed(self.number) + 1 <= 8;
data Cell { before: u32; value: u32 in Small; reading: Reading in Limited; after: u32; }
machine keep(value: u32 in Small) -> u32 in Small { value }
machine tag(value: Reading) -> Reading in Limited
requires embed(value.number) + 1 <= 8
{ value as +Limited }
machine build_entry() crashes? Trap {
    let first: u32 in Small = 3u32 as +Small;
    mutable cell: Cell = Cell {
        before: 41u32, value: first,
        reading: tag(Reading { number: 3u32 }), after: 73u32
    };
    cell.value = keep(6u32 as +Small);
    cell.reading.number = 6u32;
    let plain: Reading = cell.reading as -Limited;
    let saved: u32 in Small = keep(cell.value);
    transition cell.before == 41u32 && cell.after == 73u32
        && plain.number == 6u32 && (saved as -Small) == 6u32 {
        true -> done(),
        false -> failed()
    }
    machine done() {}
    machine failed() crashes Trap { crash Trap; }
}
"#;
    executed_source(SOURCE);

    // The earlier valid record contents cannot justify its domain after
    // this plain scalar write: the owner must prove the new field's bound.
    let invalid = SOURCE.replace("cell.reading.number = 6u32", "cell.reading.number = 8u32");
    let verdict = source_result(&invalid);
    assert!(
        matches!(&verdict, RouteVerdict::Rejected { unproved, .. }
            if unproved.iter().any(|row| matches!(row.kind, ObligationKind::DataDomain { .. }))),
        "the replacement must fail its stored domain requirement: {verdict:?}"
    );
}

#[test]
fn a_mathematical_domain_cannot_form_its_own_embedded_partial_operand() {
    let verdict = source_result(
        r#"
domain u32::Impossible requires embed(self - 1u32) >= 0;
machine build_entry() {}
"#,
    );
    let RouteVerdict::Rejected { violations, .. } = verdict else {
        panic!("a mathematical comparison cannot authorize its embedded subtraction: {verdict:?}");
    };
    assert!(
        violations.iter().any(|row| row.statement.contains(
            "scalar domain: contract arithmetic is not proved total before its condition"
        )),
        "{violations:?}",
    );
}

#[test]
fn mathematical_domains_retain_scalar_record_and_nested_field_subjects() {
    const SOURCE: &str = r#"
data Reading [copy] requires embed(value) <= 8 { value: u32; }
domain Reading::Small requires embed(self.value) <= 4;
domain u32::Small requires embed(self) <= 4;
data Envelope { reading: Reading in Small; scalar: u32 in Small; neighbor: u32; }
machine observe(value: @Envelope)
requires embed(value.reading.value) <= 4, embed(value.scalar) <= 4, embed(value.neighbor) == 7
{ }
machine build_entry() {
    let reading: Reading = Reading { value: 3 };
    let checked: Reading in Small = reading as +Small;
    let scalar: u32 in Small = 4 as +Small;
    let value: Envelope = Envelope { reading: checked, scalar: scalar, neighbor: 7 };
    observe(@value);
}
"#;
    let accepted = accepted_source(SOURCE);
    let module = &accepted.elaboration.module;
    let [record_domain] = module.types.structural_domains.as_slice() else {
        panic!("the exact named record domain must remain in the catalog");
    };
    let predicate = record_domain.predicate.as_ref().unwrap();
    let reading = module
        .types
        .structural_types
        .iter()
        .find(|row| row.id == record_domain.carrier)
        .unwrap();
    let [field] = reading.shape.record_fields().unwrap() else {
        panic!("Reading has one exact declared field");
    };
    let embedded_field = |root| {
        semantic_vocabulary::IntegerMathTerm::embed(ScalarTerm::integer_field_path(
            root,
            vec![CanonicalStructuralPathSegment::Field(field.id)],
            integer_type(IntegerSign::Unsigned),
        ))
        .unwrap()
    };
    let limit =
        |value| semantic_vocabulary::IntegerMathTerm::literal(IntegerValue::Unsigned(value));
    assert_eq!(
        predicate.proposition,
        Proposition::IntegerMathLessOrEqual(embedded_field(predicate.subject), limit(4)),
    );
    assert_eq!(
        reading.requires,
        [Proposition::IntegerMathLessOrEqual(
            embedded_field(id(1)),
            limit(8)
        )],
    );
    let [scalar_domain] = module.types.scalar_qualifications.domains.as_slice() else {
        panic!("the exact named scalar domain must remain in the catalog");
    };
    let predicate = scalar_domain.predicate.as_ref().unwrap();
    assert_eq!(
        predicate.proposition,
        Proposition::IntegerMathLessOrEqual(
            semantic_vocabulary::IntegerMathTerm::embed(ScalarTerm::Value {
                id: predicate.subject,
                scalar_type: scalar_domain.carrier,
            })
            .unwrap(),
            limit(4),
        ),
    );
    let publication = accepted.publish_invocation().unwrap();
    let program =
        terminal_interpreter::TerminalProgram::borrow(publication.artifact.view()).unwrap();
    let mut instance = program.instantiate(Default::default()).unwrap();
    assert_eq!(
        instance
            .invoke(&mut terminal_work::WorkMeter::with_budget(10_000))
            .unwrap(),
        terminal_interpreter::TerminalExecutionStatus::Complete(
            terminal_interpreter::TerminalExecutionResult::Unit,
        ),
    );
    // Each changes one value so an establishment or call requirement fails.
    // Missing predicates, wrong field substitution and ignored casts remain observable.
    rejected_source(&SOURCE.replace(
        "let scalar: u32 in Small = 4",
        "let scalar: u32 in Small = 5",
    ));
    rejected_source(&SOURCE.replace("Reading { value: 3 }", "Reading { value: 5 }"));
    rejected_source(&SOURCE.replace("neighbor: 7 }", "neighbor: 6 }"));
}

#[test]
fn mathematical_domain_and_data_predicates_form_their_embedded_partial_operands() {
    const SCALAR: &str = r#"
domain u32::Nonzero requires self >= 1, embed(self - 1) <= 4294967295;
machine build_entry() { let value: u32 in Nonzero = 7 as +Nonzero; }
"#;
    const RECORD: &str = r#"
data Count [copy] requires value >= 1, embed(value - 1) <= 4294967295 { value: u32; }
machine build_entry() { let value: Count = Count { value: 7 }; }
"#;
    executed_source(SCALAR);
    executed_source(RECORD);
    // The actual value 7 and the outer unbounded arithmetic cannot justify
    // partial subtraction for an arbitrary declaration input.
    rejected_source(&SCALAR.replace("self >= 1, ", ""));
    rejected_source(&RECORD.replace("value >= 1, ", ""));
}

#[test]
fn unused_helper_arguments_keep_their_formation_obligations() {
    for predicate in [
        "always(1u64 / self)",
        "zero(1u64 / self) == 0u64",
        "always(zero(1u64 / self))",
        "always(identity(1u64 / self))",
        "identity(1u64 / self) == 1u64 / self",
        "always(identity(zero(1u64 / self)))",
    ] {
        let source = format!(
            r#"
machine always(input: u64) -> bool {{ true }}
machine zero(input: u64) -> u64 {{ 0u64 }}
machine identity(input: u64) -> u64 {{ input }}
domain u64::Safe requires self >= 1u64, {predicate};
machine build_entry() {{ let value: u64 in Safe = 7u64 as +Safe; }}
"#
        );
        executed_source(&source);
        let invalid = source.replace("self >= 1u64, ", "");
        let verdict = source_result(&invalid);
        let RouteVerdict::Rejected { violations, .. } = verdict else {
            panic!(
                "an ignored division still needs its independent nonzero bound: {predicate}: {verdict:?}"
            );
        };
        assert!(
            violations.iter().any(|row| row.statement.contains(
                "scalar domain: contract arithmetic is not proved total before its condition"
            )),
            "{predicate}: {violations:?}"
        );
    }
}

#[test]
fn a_false_helper_result_does_not_hide_unformed_arguments() {
    for predicate in ["never(1u64 / self)", "!always(1u64 / self)"] {
        let source = format!(
            r#"
machine never(input: u64) -> bool {{ false }}
machine always(input: u64) -> bool {{ true }}
domain u64::Never requires self >= 1u64, {predicate};
machine build_entry() {{ let value: u64 in Never = 7u64 as +Never; }}
"#
        );
        // The guarded declaration forms, but no actual may establish its false
        // predicate. The twin must fail earlier, when forming the division.
        let guarded = source_result(&source);
        let RouteVerdict::Rejected {
            violations,
            unproved,
            ..
        } = guarded
        else {
            panic!("a false helper cannot establish the selected cast: {predicate}");
        };
        assert!(violations.is_empty(), "{predicate}: {violations:?}");
        assert!(
            !unproved.is_empty(),
            "the formed false predicate still has an unpaid cast obligation: {predicate}"
        );
        let verdict = source_result(&source.replace("self >= 1u64, ", ""));
        let RouteVerdict::Rejected { violations, .. } = verdict else {
            panic!("a false result does not excuse argument formation: {predicate}");
        };
        assert!(
            violations.iter().any(|row| row.statement.contains(
                "scalar domain: contract arithmetic is not proved total before its condition"
            )),
            "{predicate}: {violations:?}"
        );
    }
}

#[test]
fn helper_argument_formation_keeps_already_formed_float_inputs() {
    executed_source(
        r#"
machine ignore(value: f64) -> bool { true }
machine checked(value: f64) -> bool ensures ignore(value) { true }
machine build_entry() { let result: bool = checked(0.0f64); }
"#,
    );
}

#[test]
fn membership_arguments_keep_unfolded_scalar_argument_formation() {
    const SOURCE: &str = r#"
machine zero(input: u64) -> u64 { 0u64 }
domain u64::Zero requires self == 0u64;
machine need(input: u64)
requires input >= 1u64, zero(1u64 / input) in Zero
{ }
machine build_entry() { need(7u64); }
"#;
    executed_source(SOURCE);
    let verdict = source_result(&SOURCE.replace("input >= 1u64, ", ""));
    let RouteVerdict::Rejected { violations, .. } = verdict else {
        panic!("membership cannot discard its value's argument formation: {verdict:?}");
    };
    assert!(
        violations.iter().any(|row| row
            .statement
            .contains("contract arithmetic is not proved total before its condition")),
        "{violations:?}"
    );
}

#[test]
fn helper_argument_formation_keeps_decided_alternatives() {
    const SOURCE: &str = r#"
machine always(input: u64) -> bool { true }
machine need(input: u64)
requires input >= 1u64, always(1u64 / input) || true
{ }
machine build_entry() { need(7u64); }
"#;
    executed_source(SOURCE);
    executed_source(
        r#"
machine always(input: u64) -> bool { true }
domain u64::Safe requires self >= 1u64 && always(1u64 / self);
machine build_entry() { let value: u64 in Safe = 7u64 as +Safe; }
"#,
    );
    executed_source(
        r#"
machine always(input: u64) -> bool { true }
machine bounded(input: u64) -> bool { input >= 1u64 && always(1u64 / input) }
domain u64::Safe requires bounded(self);
machine build_entry() { let value: u64 in Safe = 7u64 as +Safe; }
"#,
    );
    let verdict = source_result(&SOURCE.replace("input >= 1u64, ", ""));
    let RouteVerdict::Rejected { violations, .. } = verdict else {
        panic!("a decided alternative still forms the eager argument: {verdict:?}");
    };
    assert!(
        violations.iter().any(|row| row
            .statement
            .contains("contract arithmetic is not proved total before its condition")),
        "{violations:?}"
    );
}

#[test]
fn content_projection_form_checks_endpoint_order_on_the_actual_subject_fields() {
    use semantic_vocabulary::{
        ContentAlgebra, ContentAlgebraKind, ContentDomainId, ContentProjectionExpression,
        ContentProjectionIdentity, ContentProjectionScalar as Scalar,
    };
    let mut accepted = accepted_source(
        r#"
data Region { base: u64; length: u64; }
domain Region::Owned;
machine retain(value: Region in Owned) -> Region in Owned { value }
machine build_entry() {}
"#,
    );
    let module = &mut accepted.elaboration.module;
    let algebra = ContentAlgebra {
        kind: ContentAlgebraKind::IntervalSet,
        parameter: "Space".into(),
    };
    let base = Scalar::RuntimeScalarEmbedding(vec!["base".into()]);
    let length = Scalar::RuntimeScalarEmbedding(vec!["length".into()]);
    let end = Scalar::Add(Box::new(base.clone()), Box::new(length.clone()));
    let mut form = |lower, upper| {
        let domain = &mut module.types.structural_domains[0];
        let expression = ContentProjectionExpression::IntervalSet(vec![(lower, upper)]);
        domain.content_projection = Some(terminal_psi::StructuralContentProjection {
            identity: ContentProjectionIdentity {
                domain: ContentDomainId::new(domain.semantic_domain.get()).unwrap(),
                projection_report_fingerprint: expression.report_fingerprint(&algebra),
            },
            algebra: algebra.clone(),
            expression,
        });
        crate::formation::module(module, &[], &mut Default::default())
    };
    form(base.clone(), end.clone()).expect("the mathematical sum may exceed the address carrier");
    let reversed = form(end, base.clone()).expect_err("a nonnegative length may be positive");
    assert!(
        reversed.detail.contains("content projection"),
        "{reversed:?}"
    );
    let unrelated =
        form(base, length).expect_err("different subject fields have no relative bound");
    assert!(
        unrelated.detail.contains("content projection"),
        "{unrelated:?}"
    );
}

#[test]
fn structural_default_domain_invariants_establish_contract_clause_totality() {
    const OWNED_AND_NESTED: &str = r#"
data Operands requires 0 <= left && left <= 50 && 0 <= right && right <= 50 {
    left: i32;
    right: i32;
}
data Wrapper { inner: Operands; }
machine sum(operands: Operands) -> i32
ensures result == operands.left + operands.right
{ operands.left + operands.right }
machine sum_nested(wrapper: Wrapper) -> i32
ensures result == wrapper.inner.left + wrapper.inner.right
{ wrapper.inner.left + wrapper.inner.right }
machine sum_ref(operands: @Operands) -> i32
ensures result == operands.left + operands.right
{ operands.left + operands.right }
machine make_operands() -> Operands
ensures result.left + result.right == 42
{ Operands { left: 20, right: 22 } }
machine build_entry() {
    let operands: Operands = make_operands();
    let _a: i32 = sum_ref(@operands);
    let _b: i32 = sum(operands);
    let _c: i32 = sum_nested(Wrapper { inner: Operands { left: 10, right: 20 } });
}
"#;
    executed_source(OWNED_AND_NESTED);

    // Negative twin: omitting the upper bound on `right` leaves `operands.left + operands.right`
    // unproved total in `ensures`, and must be rejected.
    const UNBOUNDED_RIGHT: &str = r#"
data Operands requires 0 <= left && left <= 50 && 0 <= right {
    left: i32;
    right: i32;
}
machine sum(operands: Operands) -> i32
ensures result == operands.left + operands.right
{ 0 }
machine build_entry() {
    let _a: i32 = sum(Operands { left: 20, right: 22 });
}
"#;
    let verdict = source_result(UNBOUNDED_RIGHT);
    let RouteVerdict::Rejected { violations, .. } = verdict else {
        panic!("unbounded record field addition in ensures must be rejected: {verdict:?}");
    };
    assert!(
        violations.iter().any(|row| row
            .statement
            .contains("contract arithmetic is not proved total before its condition")),
        "{violations:?}"
    );
}

/// A data clause may state its bound through a one-expression machine. A
/// reader of the field must learn the machine's body, not only an
/// implication whose premise is the field compared with itself.
#[test]
fn a_data_clause_that_calls_a_predicate_machine_bounds_its_readers() {
    let source = r#"
public machine bounded(value: i32) -> bool { value <= 60 }
public data Counter [copy] requires bounded(self.value) { value: i32; }
public machine compute(counter: @Counter) -> i32 { 70 + counter.value }
"#;
    let positive = crate::tests::entryless::judged(source, false);
    assert!(
        matches!(positive, crate::RouteVerdict::Accepted(_)),
        "{positive:?}"
    );

    let overflowing = source.replace("70 + counter.value", "2147483600 + counter.value");
    let negative = crate::tests::entryless::judged(&overflowing, false);
    assert!(
        matches!(negative, crate::RouteVerdict::Rejected { .. }),
        "{negative:?}"
    );
}

#[test]
fn contract_blocks_and_nonboolean_clauses_are_judged_and_executed() {
    const POSITIVE: &str = r#"
domain u32::Small requires self <= 100;
data Pair [copy] requires lo <= hi {
    lo: u32;
    hi: u32;
}
data Maybe [copy] {
    case Some(value: u32);
    case None;
}
data Wrap [copy] {
    item: u32 in Small;
}
machine is_bounded(m: Maybe) -> bool {
    match m {
        Maybe::Some { value } -> {
            let cap: u32 = 49;
            value <= cap
        },
        Maybe::None -> { true }
    }
}
machine is_narrow(p: Pair) -> bool {
    match p {
        Pair { lo, hi } -> {
            let span: u32 = hi - lo;
            span <= 20
        }
    }
}
machine is_small_wrap(w: Wrap) -> bool {
    match w {
        Wrap { item } -> {
            let kept: u32 in Small = item;
            (kept as -Small) <= 20
        }
    }
}
machine extract_bounded(m: Maybe) -> u32
requires is_bounded(m)
ensures result <= 50
{
    transition m {
        Maybe::Some { value } -> { value + 1 },
        Maybe::None -> 0
    }
}
machine measure_narrow(p: Pair) -> u32
requires is_narrow(p)
ensures result <= 20
{ p.hi - p.lo }
machine use_qualified_block(w: Wrap) -> u32
requires is_small_wrap(w)
ensures result <= 20
{ w.item as -Small }
machine build_entry() -> u32
ensures result <= 140
{
    let a: u32 = extract_bounded(Maybe::Some { value: 10 });
    let b: u32 = extract_bounded(Maybe::None);
    let c: u32 = use_qualified_block(Wrap { item: 14 as +Small });
    let d: u32 = measure_narrow(Pair { lo: 3, hi: 8 });
    a + b + c + d
}
"#;
    let publication = accepted_source(POSITIVE).publish_invocation().unwrap();
    let program =
        terminal_interpreter::TerminalProgram::borrow(publication.artifact.view()).unwrap();
    let mut instance = program.instantiate(Default::default()).unwrap();
    let status = instance
        .invoke(&mut terminal_work::WorkMeter::with_budget(10_000))
        .unwrap();
    assert!(matches!(
        status,
        terminal_interpreter::TerminalExecutionStatus::Complete(
            terminal_interpreter::TerminalExecutionResult::Scalar(
                terminal_interpreter::TerminalScalarValue::Integer {
                    value: IntegerValue::Unsigned(30),
                    ..
                }
            )
        )
    ));

    // Negative twin 1: caller violates the block-local predicate `value <= 49`.
    let violated_block = POSITIVE.replace("Maybe::Some { value: 10 }", "Maybe::Some { value: 60 }");
    let verdict = source_result(&violated_block);
    assert!(
        matches!(verdict, RouteVerdict::Rejected { .. }),
        "violated contract block precondition must reject: {verdict:?}"
    );

    // Negative twin 1b: caller violates `is_narrow(p)` (`hi - lo <= 20`).
    let violated_narrow = POSITIVE.replace("Pair { lo: 3, hi: 8 }", "Pair { lo: 3, hi: 30 }");
    let narrow_verdict = source_result(&violated_narrow);
    assert!(
        matches!(narrow_verdict, RouteVerdict::Rejected { .. }),
        "violated arithmetic block precondition must reject: {narrow_verdict:?}"
    );

    // Negative twin 2: an unused local initializer with unproved division inside
    // a block arm of a called predicate machine must still fail well-formedness.
    const UNSAFE_LOCAL: &str = r#"
data Maybe [copy] {
    case Some(value: u32);
    case None;
}
machine unsafe_pred(m: Maybe) -> bool {
    match m {
        Maybe::Some { value } -> {
            let q: u32 = 100 / value;
            true
        },
        Maybe::None -> true
    }
}
machine unsafe_block(m: Maybe) -> u32
requires unsafe_pred(m)
{ 0 }
machine build_entry() -> u32 {
    unsafe_block(Maybe::Some { value: 5 })
}
"#;
    let unsafe_verdict = source_result(UNSAFE_LOCAL);
    assert!(
        matches!(unsafe_verdict, RouteVerdict::Rejected { .. }),
        "unsafe local initializer in a contract block must reject: {unsafe_verdict:?}"
    );

    // Negative twin 3: mutable local inside a block arm of a called predicate
    // machine is a Violation, not Unsupported.
    const MUTABLE_LOCAL: &str = r#"
data Maybe [copy] {
    case Some(value: u32);
    case None;
}
machine bad_mut_pred(m: Maybe) -> bool {
    match m {
        Maybe::Some { value } -> {
            mutable y: u32 = value;
            y <= 10
        },
        Maybe::None -> true
    }
}
machine bad_mut(m: Maybe) -> u32
requires bad_mut_pred(m)
{ 0 }
machine build_entry() -> u32 {
    bad_mut(Maybe::Some { value: 5 })
}
"#;
    let RouteVerdict::Rejected { violations, .. } = source_result(MUTABLE_LOCAL) else {
        panic!("mutable local in a contract block must reject as a violation");
    };
    assert!(
        violations
            .iter()
            .any(|row| row.statement.contains("mutable local in a contract block")),
        "{violations:?}"
    );

    // Negative twin 4: non-boolean bitwise-not unary (`~x`) clause rejects as a
    // Violation ("a contract predicate must have type bool"), not Unsupported.
    const NON_BOOL_UNARY: &str = r#"
machine bad_clause(x: u32) -> u32
requires ~x
{ x }
machine build_entry() -> u32 {
    bad_clause(1)
}
"#;
    let RouteVerdict::Rejected { violations, .. } = source_result(NON_BOOL_UNARY) else {
        panic!("non-boolean clause `~x` must reject as a violation");
    };
    assert!(
        violations.iter().any(|row| row
            .statement
            .contains("a contract predicate must have type bool")),
        "`~x` violations: {violations:?}"
    );
}

#[test]
fn contract_block_value_terms_are_judged_and_executed() {
    const POSITIVE: &str = r#"
data Pair [copy] {
    first: u32;
    second: u32;
}
data Maybe [copy] {
    case Some(value: u32);
    case None;
}
machine make_step_pair(x: u32) -> Pair
requires x <= 100
{
    match x {
        v -> {
            let next: u32 = v + 1;
            Pair { first: v, second: next }
        }
    }
}
machine step_twice(x: u32) -> u32
requires x <= 100
{
    match x {
        v -> {
            let step: u32 = v + 1;
            let twice: u32 = step + step;
            twice
        }
    }
}
machine sum_pair(p: Pair) -> u32
requires p.first <= 100, p.second <= 101
{
    match p {
        Pair { first, second } -> {
            let total: u32 = first + second;
            total
        }
    }
}
machine nested_scalar_block(x: u32) -> u32
requires x <= 100
ensures result == step_twice(x) + 1
ensures embed(result) == embed(step_twice(x)) + 1
{
    let step: u32 = x + 1;
    step + step + 1
}
machine guarded_check(m: Maybe, r: u32) -> bool
requires match m {
    Maybe::Some { value } -> value > 0,
    Maybe::None -> true
}
{
    match m {
        Maybe::Some { value } -> {
            let q: u32 = 100 / value;
            r == q +% 1
        },
        Maybe::None -> { r == 0 }
    }
}
machine guarded_arm_block(m: Maybe) -> u32
requires match m {
    Maybe::Some { value } -> value > 0,
    Maybe::None -> true
}
ensures guarded_check(m, result)
{
    transition m {
        Maybe::Some { value } -> {
            let q: u32 = 100 / value;
            q +% 1
        },
        Maybe::None -> 0
    }
}
machine pair_second(x: u32) -> u32
requires x <= 100
ensures result == make_step_pair(x).second
{ x + 1 }
machine pair_sum(p: Pair) -> u32
requires p.first <= 100, p.second <= 101
ensures result == sum_pair(p) + 1
{ p.first + p.second + 1 }
machine build_entry() -> u32
ensures result == 53
{
    let a: u32 = nested_scalar_block(5);
    let b: u32 = guarded_arm_block(Maybe::Some { value: 5 });
    let c: u32 = guarded_arm_block(Maybe::None);
    let d: u32 = pair_second(8);
    let e: u32 = pair_sum(Pair { first: 4, second: 5 });
    a + b + c + d + e
}
"#;
    let publication = accepted_source(POSITIVE).publish_invocation().unwrap();
    let program =
        terminal_interpreter::TerminalProgram::borrow(publication.artifact.view()).unwrap();
    let mut instance = program.instantiate(Default::default()).unwrap();
    let status = instance
        .invoke(&mut terminal_work::WorkMeter::with_budget(10_000))
        .unwrap();
    assert!(matches!(
        status,
        terminal_interpreter::TerminalExecutionStatus::Complete(
            terminal_interpreter::TerminalExecutionResult::Scalar(
                terminal_interpreter::TerminalScalarValue::Integer {
                    value: IntegerValue::Unsigned(53),
                    ..
                }
            )
        )
    ));

    // Negative twin 1: wrong arithmetic result against nested scalar block helper postcondition.
    let wrong_scalar = POSITIVE.replace("step + step + 1", "step + step + 2");
    let verdict = source_result(&wrong_scalar);
    assert!(
        matches!(verdict, RouteVerdict::Rejected { .. }),
        "violated nested scalar block postcondition must reject: {verdict:?}"
    );

    // Negative twin 2: wrong record field result against constructed-record block helper.
    let wrong_pair = POSITIVE.replace(
        "ensures result == make_step_pair(x).second\n{ x + 1 }",
        "ensures result == make_step_pair(x).second\n{ x + 2 }",
    );
    let pair_verdict = source_result(&wrong_pair);
    assert!(
        matches!(pair_verdict, RouteVerdict::Rejected { .. }),
        "violated constructed-record block postcondition must reject: {pair_verdict:?}"
    );

    // Negative twin 3: wrong result against record-destructuring block helper.
    let wrong_sum = POSITIVE.replace(
        "ensures result == sum_pair(p) + 1\n{ p.first + p.second + 1 }",
        "ensures result == sum_pair(p) + 1\n{ p.first + p.second + 2 }",
    );
    let sum_verdict = source_result(&wrong_sum);
    assert!(
        matches!(sum_verdict, RouteVerdict::Rejected { .. }),
        "violated record-destructuring block postcondition must reject: {sum_verdict:?}"
    );

    // Negative twin 4: dropping the positive divisor guard in `guarded_check` must reject.
    let unguarded_arm = POSITIVE.replace(
        "Maybe::Some { value } -> value > 0,",
        "Maybe::Some { value } -> true,",
    );
    let unguarded_verdict = source_result(&unguarded_arm);
    assert!(
        matches!(unguarded_verdict, RouteVerdict::Rejected { .. }),
        "unguarded division in match-arm block must reject: {unguarded_verdict:?}"
    );

    // Negative twin 5: unproved division in an unused local inside a value-returning
    // block arm must still fail well-formedness.
    const UNSAFE_NESTED_BLOCK: &str = r#"
machine bad_div_helper(x: u32, d: u32) -> u32
requires x <= 100
{
    match x {
        v -> {
            let unused: u32 = 100 / d;
            v + 1
        }
    }
}
machine bad_div(x: u32, d: u32) -> u32
requires x <= 100
ensures result == bad_div_helper(x, d) + 1
{ x + 2 }
machine build_entry() -> u32 {
    bad_div(5, 2)
}
"#;
    let div_verdict = source_result(UNSAFE_NESTED_BLOCK);
    assert!(
        matches!(div_verdict, RouteVerdict::Rejected { .. }),
        "unproved division in unused local of a value block must reject: {div_verdict:?}"
    );

    // Negative twin 6: mutable local inside a value-returning contract block rejects as Violation.
    const MUTABLE_VALUE_BLOCK: &str = r#"
machine bad_mut_helper(x: u32) -> u32
requires x <= 100
{
    match x {
        v -> {
            mutable y: u32 = v;
            y
        }
    }
}
machine bad_mut_value(x: u32) -> u32
requires x <= 100
ensures result == bad_mut_helper(x) + 1
{ x + 1 }
machine build_entry() -> u32 {
    bad_mut_value(5)
}
"#;
    let RouteVerdict::Rejected { violations, .. } = source_result(MUTABLE_VALUE_BLOCK) else {
        panic!("mutable local in a value contract block must reject as Violation");
    };
    assert!(
        violations
            .iter()
            .any(|row| row.statement.contains("mutable local in a contract block")),
        "{violations:?}"
    );
}
