//! Layout observations use the same physical type in proof and execution.

use super::*;

#[test]
fn storage_address_exposes_the_referent_of_an_ordinary_reference() {
    let program = "data Cell { word: u64; }
        machine main(cell: @mutable Cell) -> bool {
            let first: address = address_of(@mutable cell.word);
            cell.word = 11u64;
            let alias: @u64 = @cell.word;
            address_of(alias) == first
        }";
    let typed = super::boundary_calls::typed(program);
    let verdict = super::entryless::judged_typed_result(&typed, false).unwrap();
    let RouteVerdict::Accepted(accepted) = verdict else {
        panic!("both references denote the same live field: {verdict:?}");
    };
    let addresses = accepted
        .elaboration
        .module
        .machines
        .iter()
        .flat_map(|machine| machine.operations())
        .filter(|operation| {
            matches!(
                operation.kind,
                terminal_psi::OperationKind::StorageAddress { .. }
            )
        })
        .count();
    assert_eq!(addresses, 2);
    accepted.publish_invocation().unwrap();

    let typed =
        super::boundary_calls::typed("machine main(value: u64) -> address { address_of(value) }");
    let verdict = super::entryless::judged_typed_result(&typed, false).unwrap();
    let RouteVerdict::Rejected { violations, .. } = verdict else {
        panic!("an owned scalar cannot expose a referent: {verdict:?}");
    };
    assert!(violations.iter().any(|rule| {
        rule.statement
            .contains("address_of needs an ordinary reference")
    }));
}

#[test]
fn alignment_contracts_use_the_borrowed_location_across_a_call() {
    let program = "machine measured(cell: @u64) -> u64
            ensures result == align_of(cell) { align_of(cell) }
        machine forward(first: @u64, second: @u64) -> u64
            ensures result == align_of(first) { measured(SUBJECT) }";
    for (subject, same) in [("first", true), ("second", false)] {
        let verdict = super::entryless::judged(&program.replace("SUBJECT", subject), false);
        match verdict {
            RouteVerdict::Accepted(_) if same => {}
            RouteVerdict::Rejected { unproved, .. } if !same => assert!(
                unproved.iter().any(|obligation| matches!(
                    obligation.kind,
                    ObligationKind::NormalGuarantee { .. }
                )),
                "distinct inputs need their own alignment proof: {unproved:?}",
            ),
            other => panic!("returning the alignment of {subject}: {other:?}"),
        }
    }
}

#[test]
fn slice_alignment_contracts_require_a_live_first_element() {
    let program = "machine measured(cells: @[u64]) -> u64
        GUARD
        ensures result == align_of(cells) { align_of(cells) }
        machine main() {
            let words: [u64; 2] = [41u64, 42u64];
            let window: @[u64] = @words[..];
            let observed: u64 = measured(window);
        }";
    let guarded = super::entryless::judged(
        &program.replace("GUARD", "requires cells.length > 0u64"),
        false,
    );
    assert!(matches!(guarded, RouteVerdict::Accepted(_)), "{guarded:?}");
    let unguarded = super::entryless::judged(&program.replace("GUARD", ""), false);
    assert!(
        matches!(&unguarded, RouteVerdict::Rejected { violations, .. }
            if violations.iter().any(|row| row.statement.contains("contract index is not proved within its collection extent"))),
        "{unguarded:?}"
    );
}

#[test]
fn a_lent_view_keeps_the_alignment_of_its_unchanged_backing() {
    let program = "machine needs(values: @[u64])
        requires values.length > 0u64, align_of(values) >= 8u64 {}
        machine forward(values: VIEW_TYPE)
        requires values.length > 0u64, align_of(values) >= 8u64 {
            needs(values);
        }";
    for view_type in ["@[u64]", "@mutable [u64]"] {
        let verdict = super::entryless::judged(&program.replace("VIEW_TYPE", view_type), false);
        assert!(
            matches!(verdict, RouteVerdict::Accepted(_)),
            "{view_type}: {verdict:?}"
        );
    }
}

#[test]
fn a_fresh_local_can_meet_an_alignment_requirement_without_a_runtime_query() {
    let program = "machine needs(cell: @u64) requires align_of(cell) >= REQUIRED {}
        machine main() { let cell: u64 = 7u64; needs(@cell); }";
    for (bound, accepted) in [("8u64", true), ("16u64", false)] {
        let verdict = super::entryless::judged(&program.replace("REQUIRED", bound), false);
        match verdict {
            RouteVerdict::Accepted(_) if accepted => {}
            RouteVerdict::Rejected { unproved, .. } if !accepted => {
                assert!(!unproved.is_empty(), "the call needs a larger alignment");
            }
            other => panic!("fresh u64 storage with required alignment {bound}: {other:?}"),
        }
    }
}

#[test]
fn alignment_floors_are_replayed_from_the_consumers_formed_observations() {
    let source = "machine need(value: @u64) requires align_of(value) >= 1u64 {}
        public machine forward(first: @u64, second: @u64) requires true {
            need(first); need(second);
        }
        public machine main() {
            let a: u64 = 7u64;
            let b: u64 = 9u64;
            forward(@a, @b);
        }";
    let program = super::calling_policies::prepared(
        super::build_purpose::frontier_of(source, "machine unused_build() {}"),
        &["main"],
        terminal_codec::TerminalPublication::Portable,
    );
    let Ok(RouteVerdict::Accepted(mut accepted)) = crate::judge_compilation(program).remove(0)
    else {
        panic!("every live alignment is positive without an executable query");
    };
    let machine = accepted
        .elaboration
        .module
        .machines
        .iter()
        .find(|machine| machine.structural_parameters.len() == 2)
        .expect("forward has both structural inputs")
        .id;
    let tables = accepted.elaboration.tables.machines.get(machine).unwrap();
    let verdicts = &accepted.discharge.machines.get(machine).unwrap().verdicts;
    let calls: Vec<_> = tables
        .obligations
        .iter()
        .filter(|(_, row)| matches!(row.kind, ObligationKind::CallRequirement { .. }))
        .map(|(id, _)| {
            let Ok(Discharged::Certificate(evidence)) = verdicts.get(id).unwrap() else {
                panic!("the borrowed floor requires replayable evidence");
            };
            (id, evidence.certificate.clone())
        })
        .collect();
    let [(first, first_proof), (second, second_proof)] = calls.as_slice() else {
        panic!("expected the two calls of need");
    };
    // Receive the machine and its two location names afresh. The saved
    // certificate supplies no assumptions or facts about either input.
    let publication = accepted.publish().unwrap();
    accepted.elaboration.module =
        terminal_codec::decode_module(publication.artifact.semantic_bytes()).unwrap();
    for (_, tables) in accepted.elaboration.tables.machines.iter_mut() {
        tables.knowledge = Default::default();
    }
    let mut activity = crate::ProofSearchActivity::default();
    let mut consumer = crate::prepare_replay(&mut accepted.elaboration, &mut activity).unwrap();
    crate::reverify(&mut consumer, machine, *first, first_proof, &mut activity).unwrap();
    crate::reverify(&mut consumer, machine, *second, second_proof, &mut activity).unwrap();
    let mut wrong = second_proof.clone();
    wrong.proof = first_proof.proof.clone();
    assert!(crate::reverify(&mut consumer, machine, *second, &wrong, &mut activity).is_err());
    let mut unrelated = second_proof.clone();
    unrelated.proof.rule = proof_admission::ProofRule::SemanticAxiom { index: usize::MAX };
    assert!(crate::reverify(&mut consumer, machine, *second, &unrelated, &mut activity).is_err());
}

#[test]
fn only_the_location_alignment_has_an_intrinsic_positive_bound() {
    let source = "machine need(value: @u64) requires align_of(value) >= FLOOR {}
        public machine forward(value: @u64) requires true { need(value); }";
    let strict = super::entryless::judged(
        &source.replace("align_of(value) >= FLOOR", "0u64 < align_of(value)"),
        false,
    );
    assert!(matches!(strict, RouteVerdict::Accepted(_)), "{strict:?}");
    let stronger = super::entryless::judged(&source.replace("FLOOR", "2u64"), false);
    assert!(matches!(stronger, RouteVerdict::Rejected { unproved, .. }
        if unproved.iter().any(|row| matches!(row.kind, ObligationKind::CallRequirement { .. }))));

    let field_value = super::entryless::judged(
        "public data Cell { word: u64; }
         machine need(cell: @Cell) requires cell.word >= 1u64 {}
         public machine forward(cell: @Cell) requires true { need(cell); }",
        false,
    );
    assert!(
        matches!(field_value, RouteVerdict::Rejected { unproved, .. }
        if unproved.iter().any(|row| matches!(row.kind, ObligationKind::CallRequirement { .. })))
    );
}

#[test]
fn contract_arithmetic_uses_the_floor_of_a_formed_alignment() {
    let program = "public machine limited(value: @u64)
        requires align_of(value) - DECREMENT <= 64u64 {}";
    let valid = super::entryless::judged(&program.replace("DECREMENT", "1u64"), false);
    assert!(matches!(valid, RouteVerdict::Accepted(_)), "{valid:?}");
    let underflow = super::entryless::judged(&program.replace("DECREMENT", "2u64"), false);
    assert!(
        matches!(underflow, RouteVerdict::Rejected { violations, .. }
        if violations.iter().any(|row| row.statement.contains("contract arithmetic is not proved total before its condition")))
    );
}

#[test]
fn writing_the_field_contents_preserves_its_alignment() {
    let program = "data Cell { word: u64; }
        machine measured(word: @u64) -> u64
        ensures result == align_of(word) { align_of(word) }
        machine change(cell: @mutable Cell) -> u64
        ensures result == align_of(cell.word) {
            let before: u64 = measured(@cell.word);
            cell.word = 27u64;
            before
        }";
    let verdict = super::entryless::judged(program, false);
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
}

#[test]
fn replacing_a_reference_cannot_transfer_the_previous_alignment() {
    let program = "data Cell { word: u64; }
        data Borrowed<'storage> { cell: @'storage Cell; }
        machine choose<'storage>(left: @'storage Cell, right: @'storage Cell) -> u64
        ensures result == align_of(right) {
            let mutable selected: Borrowed = Borrowed { cell: left };
            let before: u64 = align_of(selected.cell);
            selected.cell = right;
            before
        }";
    let verdict = super::entryless::judged(program, false);
    let RouteVerdict::Rejected { unproved, .. } = verdict else {
        panic!("replacing the descriptor cannot change an earlier observation: {verdict:?}");
    };
    assert!(
        unproved
            .iter()
            .any(|row| matches!(row.kind, ObligationKind::NormalGuarantee { .. })),
        "{unproved:?}"
    );
}

#[test]
fn a_live_field_only_proves_the_alignment_its_allocation_preserves() {
    let program = "data Slots { tag: u8; value: u64; }
        machine main() -> u64 {
            let slots: Slots = Slots { tag: 1u8, value: 9u64 };
            align_of(slots.FIELD) - 8u64
        }";
    for (field, accepted) in [("value", true), ("tag", false)] {
        let typed = super::boundary_calls::typed(&program.replace("FIELD", field));
        let prepared = crate::preparation::prepare_typed_trees(typed, &[], &[])
            .expect("both fields denote accessible storage");
        let result = super::entryless::judged_typed_result(prepared.trees(), false)
            .expect("both observations lower");
        match result {
            RouteVerdict::Accepted(_) if accepted => {}
            RouteVerdict::Rejected { unproved, .. } if !accepted => {
                assert!(
                    !unproved.is_empty(),
                    "the subtraction needs its own lower bound"
                );
            }
            other => panic!("alignment of {field}: {other:?}"),
        }
    }
}

#[test]
fn primitive_layout_queries_keep_their_carrier_and_contract_obligations() {
    let positive = r#"// Expected exit: 0
// A layout observation keeps the same physical type in contracts and execution.
domain u32::Empty requires self > 0 && self < 0;
data Wrapped { value: u32; }
domain Wrapped::Tagged;
machine difference() -> u64
requires size_of::<u32>() == 4, align_of::<u32>() == 4
{ size_of::<u32>() - 4 }
machine main() crashes? Trap {
    transition size_of::<u32>() == 4 && align_of::<u32>() == 4 &&
        size_of::<f64>() == 8 && align_of::<f64>() == 8 &&
        size_of::<address>() == 8 && align_of::<address>() == 8 &&
        size_of::<u32 in Empty>() == 4 &&
        size_of::<Wrapped in Tagged>() == 4 && align_of::<Wrapped in Tagged>() == 4 {
        true -> finish(difference()),
        false -> bad()
    }
    machine finish(value: u64) crashes? Trap {
        transition value == 0 { true -> done(), false -> bad() }
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    let negative = positive.replace(
        "requires size_of::<u32>() == 4",
        "requires size_of::<u32>() == 8",
    );
    assert_ne!(positive, negative);
    let reversed = positive.replace(
        "requires size_of::<u32>() == 4",
        "requires 4 == size_of::<u32>()",
    );
    let observed = [positive, negative.as_str(), reversed.as_str()].map(|text| {
        let source = super::boundary_calls::typed(text);
        let source = crate::preparation::prepare_typed_trees(source, &[], &[])
            .expect("the query keeps its actual type operand");
        super::entryless::judged_typed_result(source.trees(), false)
    });
    for (name, result) in [
        "matching layout",
        "changed required size",
        "reversed equality",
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
        "{:?}",
        observed[0]
    );
    let Ok(RouteVerdict::Accepted(negative)) = &observed[1] else {
        panic!(
            "the portable call must retain its target prerequisite: {:?}",
            observed[1]
        );
    };
    assert_deferred_wrong_size(negative);
    assert!(
        matches!(&observed[2], Ok(RouteVerdict::Accepted(_))),
        "equality orientation must retain the same query fact: {:?}",
        observed[2]
    );
}

// Portable acceptance keeps this target prerequisite pending. The CLI twin
// must refuse it after selecting the actual layout; no early certificate
// may replace that check.
fn assert_deferred_wrong_size(closure: &crate::AcceptedClosure) {
    use numerics::scalar_predicates::ScalarValue;
    use terminal_psi::{
        LayoutMeasurement, ScalarApplication, ScalarRangeObservation, StructuralTypeShape,
    };
    let module = &closure.elaboration.module;
    let u32_carrier = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
    let observe = |observation, size| {
        let ScalarRangeObservation::Application(application) = observation else {
            return None;
        };
        let ScalarApplication::LayoutObservation {
            subject,
            measurement,
            ..
        } = module
            .scalars
            .scalar_applications
            .declaration(application)?
        else {
            return None;
        };
        // The call is guarded by the complete source transition. Supply the
        // other observations in that transition for this 64-bit test target.
        let shape = &module.structural_type(*subject)?.shape;
        let (bytes, alignment) = match shape {
            StructuralTypeShape::PrimitiveScalar(carrier) if *carrier == u32_carrier => (size, 4),
            StructuralTypeShape::PrimitiveScalar(ScalarType::IeeeFloat(
                semantic_vocabulary::IeeeFloatFormat::Binary64,
            )) => (8, 8),
            StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(integer))
                if integer.is_address() =>
            {
                (8, 8)
            }
            StructuralTypeShape::Record { fields, .. }
                if fields.len() == 1
                    && fields[0].field_type
                        == terminal_psi::StructuralFieldType::Scalar(u32_carrier) =>
            {
                (size, 4)
            }
            _ => panic!("unexpected layout observation in the source transition: {shape:?}"),
        };
        let bytes = match measurement {
            LayoutMeasurement::Size => bytes,
            LayoutMeasurement::Alignment => alignment,
        };
        Some(ScalarValue::Integer(bignum::BigInt::from_u64(bytes)))
    };
    let mut pending = 0;
    let mut false_at_four = 0;
    for machine in &module.machines {
        for (obligation, condition) in
            terminal_semantics::layout_call_conditions(module, machine).unwrap()
        {
            let verdict = closure
                .discharge
                .machines
                .get(machine.id)
                .unwrap()
                .verdicts
                .get(obligation)
                .unwrap();
            let Ok(Discharged::TargetCondition(retained)) = verdict else {
                panic!("a target prerequisite was replaced by another discharge: {verdict:?}");
            };
            let crate::TargetCondition::Predicate(retained) = retained.as_ref() else {
                panic!("a call predicate was replaced by another target condition");
            };
            assert_eq!(retained, &condition);
            assert!(
                module
                    .scalars
                    .scalar_applications
                    .conditions
                    .predicates()
                    .contains(retained)
            );
            assert_eq!(
                retained.role,
                semantic_vocabulary::ScalarConditionRole::Prerequisite
            );
            assert_eq!(
                condition.evaluate(&mut |value| observe(value, 8)),
                Some(ScalarValue::Boolean(true))
            );
            false_at_four += usize::from(
                condition.evaluate(&mut |value| observe(value, 4))
                    == Some(ScalarValue::Boolean(false)),
            );
            assert_eq!(condition.evaluate(&mut |_| None), None);
            pending += 1;
        }
    }
    assert_eq!(pending, 2, "both authored layout requirements stay pending");
    assert_eq!(
        false_at_four, 1,
        "the changed size-8 requirement refuses the size-4 observation"
    );
}

#[test]
fn layout_call_requirements_apply_only_on_their_incoming_path() {
    use numerics::scalar_predicates::ScalarValue;
    use terminal_psi::ScalarRangeObservation;

    let source = r#"
machine use_layout() requires size_of::<u32>() == 8u64 {}
machine main() {
    transition SELECT {
        true -> done(),
        false -> use_layout()
    }
    machine done() requires true {}
}
"#;
    for (guard, permitted) in [
        ("size_of::<u32>() == 4u64", [true, true, false, false]),
        (
            "size_of::<u32>() <= 16u64 && size_of::<u32>() != 16u64",
            [true, true, false, false],
        ),
        (
            "size_of::<u32>() == 4u64 || size_of::<u32>() == 16u64",
            [true, true, true, false],
        ),
    ] {
        let typed = super::boundary_calls::typed(&source.replace("SELECT", guard));
        let prepared = crate::preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
        let Ok(RouteVerdict::Accepted(closure)) =
            super::entryless::judged_typed_result(prepared.trees(), false)
        else {
            panic!("the portable call must preserve its deployment prerequisite");
        };
        let module = &closure.elaboration.module;
        let conditions = module
            .machines
            .iter()
            .flat_map(|machine| {
                terminal_semantics::layout_call_conditions(module, machine).unwrap()
            })
            .map(|(_, condition)| condition)
            .collect::<Vec<_>>();
        assert_eq!(
            conditions.len(),
            1,
            "the called machine has one target prerequisite"
        );
        for (size, permitted) in [4, 8, 16, 32].into_iter().zip(permitted) {
            let checked = conditions[0].evaluate(&mut |value| {
                matches!(value, ScalarRangeObservation::Application(_))
                    .then(|| ScalarValue::Integer(bignum::BigInt::from_u64(size)))
            });
            assert_eq!(
                checked,
                Some(ScalarValue::Boolean(permitted)),
                "{guard} at size {size}"
            );
        }
    }
}

#[test]
fn exact_arithmetic_keeps_the_selected_layout_as_a_target_prerequisite() {
    let source = "data Row { tag: u8; count: u64; }
        machine extent() -> u64 { size_of::<Row>() + align_of::<Row>() }";
    let typed = super::boundary_calls::typed(source);
    let typed = crate::preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
    let verdict = super::entryless::judged_typed_result(typed.trees(), false).unwrap();
    let RouteVerdict::Accepted(closure) = verdict else {
        panic!("portable arithmetic should retain a range for the selected layout: {verdict:?}");
    };
    let conditions = &closure
        .elaboration
        .module
        .scalars
        .scalar_applications
        .conditions;
    let [range] = conditions.ranges() else {
        panic!("expected a single pending arithmetic condition");
    };
    use numerics::integer_bounds::IntegerBoundStep::{Add, Observation};
    use terminal_psi::ScalarRangeObservation::Application;
    assert!(matches!(conditions.steps(range).unwrap(),
        [Observation(Application(size)), Observation(Application(align)), Add] if size != align));
}

#[test]
fn record_geometry_carries_layout_values_through_copies_calls_and_arrivals() {
    let source =
        include_str!("../../../../../../../../samples/spec/layouts/record_geometry/main.omg");
    let typed = super::boundary_calls::typed(source);
    let typed = crate::preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
    let result = super::entryless::judged_typed_result(typed.trees(), false).unwrap();
    assert!(matches!(result, RouteVerdict::Accepted(_)), "{result:?}");
}

/// The guard bounds `bytes`, a read the layout application defines, and the
/// callee's inferred input cites that bound. A supplied `bytes == size_of`
/// beside the read's own definition must not stop the guard's sum from
/// being restated over the values the bound search follows.
#[test]
fn a_guard_over_a_layout_read_bounds_it_at_the_call_the_guard_selects() {
    let sample =
        include_str!("../../../../../../../../samples/spec/layouts/record_geometry/main.omg");
    let start = sample.find("    transition extent == 24").unwrap();
    let end = start + sample[start..].find(" {\n        true -> finish").unwrap();
    let source = format!(
        "{}    transition extent == 24{}",
        &sample[..start],
        &sample[end..]
    );
    let typed = super::boundary_calls::typed(&source);
    let typed = crate::preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
    let result = super::entryless::judged_typed_result(typed.trees(), false).unwrap();
    assert!(matches!(result, RouteVerdict::Accepted(_)), "{result:?}");
}

#[test]
fn conditional_target_arithmetic_owes_the_range_on_its_own_branch() {
    use bignum::BigInt;
    use terminal_psi::ScalarRangeObservation;

    for (guard, expected) in [("==", 0u128), (">", u128::from(u64::MAX) + 16)] {
        let source = format!(
            "data Row {{ tag: u8; count: u64; }}
            machine guarded() -> u64 {{
                let bytes: u64 = size_of::<Row>();
                match bytes {guard} 0u64 {{
                    true -> bytes + 18446744073709551615u64, _ -> 0u64
                }}
            }}"
        );
        let typed = super::boundary_calls::typed(&source);
        let typed = crate::preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
        let verdict = super::entryless::judged_typed_result(typed.trees(), false).unwrap();
        let RouteVerdict::Accepted(closure) = verdict else {
            panic!("expected a portable conditional arithmetic check: {verdict:?}");
        };
        let conditions = &closure
            .elaboration
            .module
            .scalars
            .scalar_applications
            .conditions;
        let [range] = conditions.ranges() else {
            panic!("expected a single arithmetic range")
        };
        let actual = numerics::integer_bounds::evaluate(
            conditions.steps(range).unwrap(),
            &mut |observation| match observation {
                ScalarRangeObservation::Literal(value) => Ok(value.clone()),
                ScalarRangeObservation::Application(_) => Ok(BigInt::from_u64(16)),
                _ => Err("unknown observation in a closed layout condition".to_owned()),
            },
        )
        .unwrap();
        assert_eq!(
            actual,
            (BigInt::from_u128(expected), BigInt::from_u128(expected)),
            "{guard}"
        );
    }
}

#[test]
fn unspecialized_generic_layout_queries_require_generic_proof_and_never_defer_symbolics() {
    // Positive: align_of::<T>() >= 1 proves nonzero division and subtraction by 1 for every T.
    let valid_generic = r#"
        public machine mask<T>() -> u64 { align_of::<T>() - 1u64 }
        public machine slots<T>(x: u64) -> u64 { x / align_of::<T>() }
        public machine rem<T>(x: u64) -> u64 { x % align_of::<T>() }
        public machine bounded<T>() -> u64
            requires size_of::<T>() <= 1024u64, align_of::<T>() <= 64u64
        { size_of::<T>() + align_of::<T>() }
    "#;
    let typed = super::boundary_calls::typed(valid_generic);
    let prepared = crate::preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
    let verdict = super::entryless::judged_typed_result(prepared.trees(), false).unwrap();
    let RouteVerdict::Accepted(closure) = verdict else {
        panic!("generic alignment floor and bounded generic sum must be proved: {verdict:?}");
    };
    assert!(
        closure
            .elaboration
            .module
            .scalars
            .scalar_applications
            .conditions
            .is_empty(),
        "unspecialized generic machines must not defer symbolic layout conditions"
    );

    // Negative twins: unproved overflow, ZST underflow, and alignment underflow must reject.
    for (name, invalid) in [
        (
            "generic size overflow",
            "public machine broken<T>() -> u64 { size_of::<T>() + 18446744073709551615u64 }",
        ),
        (
            "generic size underflow",
            "public machine zst<T>() -> u64 { size_of::<T>() - 1u64 }",
        ),
        (
            "generic alignment underflow",
            "public machine under<T>() -> u64 { align_of::<T>() - 2u64 }",
        ),
        (
            "generic division by size_of",
            "public machine div_size<T>(x: u64) -> u64 { x / size_of::<T>() }",
        ),
    ] {
        let typed = super::boundary_calls::typed(invalid);
        let prepared = crate::preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
        let verdict = super::entryless::judged_typed_result(prepared.trees(), false).unwrap();
        assert!(
            matches!(&verdict, RouteVerdict::Rejected { unproved, .. } if !unproved.is_empty()),
            "{name} must reject unproved: {verdict:?}"
        );
    }
}

#[test]
fn layout_bounds_carry_through_division_casts_and_bounded_runtime_arithmetic() {
    use bignum::BigInt;
    use terminal_psi::ScalarRangeObservation;

    let source = r#"
        data Row { tag: u8; count: u64; }
        machine bytes(count: u64) -> u64 requires count <= 100u64 {
            count * size_of::<Row>()
        }
        machine align_up(x: u64) -> u64 requires x <= 1000u64 {
            let a: u64 = align_of::<Row>();
            ((x + (a - 1u64)) / a) * a
        }
        machine narrow() -> u32 { size_of::<Row>() as u32 }
        machine div_size(x: u64) -> u64 { x / size_of::<Row>() }
    "#;
    let typed = super::boundary_calls::typed(source);
    let prepared = crate::preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
    let verdict = super::entryless::judged_typed_result(prepared.trees(), false).unwrap();
    let RouteVerdict::Accepted(closure) = verdict else {
        panic!("bounded layout arithmetic must produce installation ranges: {verdict:?}");
    };
    let conditions = &closure
        .elaboration
        .module
        .scalars
        .scalar_applications
        .conditions;
    assert!(!conditions.ranges().is_empty());
    // Every retained range passes when Row is (size = 16, align = 8).
    let module = &closure.elaboration.module;
    for range in conditions.ranges() {
        let terminal_psi::ScalarRangeCondition::Range {
            requirement: terminal_psi::ScalarRangeRequirement::Fixed { minimum, maximum },
            ..
        } = range
        else {
            panic!("expected fixed requirement");
        };
        let (low, high) = numerics::integer_bounds::evaluate(
            conditions.steps(range).unwrap(),
            &mut |observation| match observation {
                ScalarRangeObservation::Literal(value) => Ok(value.clone()),
                ScalarRangeObservation::Application(app) => {
                    let Some(terminal_psi::ScalarApplication::LayoutObservation {
                        measurement,
                        ..
                    }) = module.scalars.scalar_applications.declaration(*app)
                    else {
                        return Err("unexpected application".into());
                    };
                    Ok(BigInt::from_u64(match measurement {
                        terminal_psi::LayoutMeasurement::Size => 16,
                        terminal_psi::LayoutMeasurement::Alignment => 8,
                    }))
                }
                _ => Err("unexpected observation".into()),
            },
        )
        .unwrap();
        assert!(
            low >= *minimum && high <= *maximum,
            "bounds [{low}, {high}] outside [{minimum}, {maximum}]"
        );
    }
}

#[test]
fn view_location_alignment_bounds_support_arithmetic_and_fresh_slice_views() {
    let valid = r#"
        machine bump(view: @[u64]) -> u64 requires view.length > 0u64 {
            let a: u64 = align_of(view);
            (a + 1u64) + (a - 1u64) + (16u64 / a)
        }
        machine fresh_slice() -> u64 {
            let arr: [u64; 2] = [1u64, 2u64];
            let view: @[u64] = @arr[..];
            align_of(view) - 8u64
        }
    "#;
    let typed = super::boundary_calls::typed(valid);
    let prepared = crate::preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
    let verdict = super::entryless::judged_typed_result(prepared.trees(), false).unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");

    // Negative: unproved underflow below 1 or overflow above u64::MAX must still reject.
    for (name, invalid) in [
        (
            "borrowed view alignment minus 2",
            "machine bad(view: @[u64]) -> u64 requires view.length > 0u64 { align_of(view) - 2u64 }",
        ),
        (
            "borrowed view alignment overflow",
            "machine bad(view: @[u64]) -> u64 requires view.length > 0u64 { align_of(view) + 18446744073709551615u64 }",
        ),
        (
            "fresh u32 slice alignment minus 8",
            "machine bad() -> u64 { let arr: [u32; 2] = [1u32, 2u32]; let view: @[u32] = @arr[..]; align_of(view) - 8u64 }",
        ),
    ] {
        let typed = super::boundary_calls::typed(invalid);
        let prepared = crate::preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
        let verdict = super::entryless::judged_typed_result(prepared.trees(), false).unwrap();
        assert!(
            matches!(&verdict, RouteVerdict::Rejected { unproved, .. } if !unproved.is_empty()),
            "{name} must reject: {verdict:?}"
        );
    }
}

#[test]
fn layout_arithmetic_summaries_carry_through_private_calls_and_states() {
    use bignum::BigInt;
    use terminal_psi::{LayoutMeasurement, ScalarApplication, ScalarRangeObservation};

    let source = r#"
        data Row { tag: u8; word: u64; }
        machine produce() -> u64 {
            let s: u64 = size_of::<Row>();
            let a: u64 = align_of::<Row>();
            s + a
        }
        machine caller() -> u64 {
            let total: u64 = produce();
            transition true {
                true -> step(total),
                _ -> step(total)
            }
            machine step(forwarded: u64) -> u64 {
                forwarded - 24u64
            }
        }
    "#;
    let typed = super::boundary_calls::typed(source);
    let prepared = crate::preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
    let verdict = super::entryless::judged_typed_result(prepared.trees(), false).unwrap();
    let RouteVerdict::Accepted(closure) = verdict else {
        panic!("expected portable acceptance with target range prerequisites: {verdict:?}");
    };
    let module = &closure.elaboration.module;
    let conditions = &module.scalars.scalar_applications.conditions;
    assert!(
        !conditions.ranges().is_empty(),
        "expected retained target range prerequisites for layout arithmetic across call and state boundaries"
    );
    let eval_with = |row_size: u64| -> Vec<(BigInt, BigInt)> {
        conditions
            .ranges()
            .iter()
            .map(|range| {
                numerics::integer_bounds::evaluate(
                    conditions.steps(range).unwrap(),
                    &mut |observation| match observation {
                        ScalarRangeObservation::Literal(value) => Ok(value.clone()),
                        ScalarRangeObservation::Application(app) => {
                            let Some(ScalarApplication::LayoutObservation { measurement, .. }) =
                                module.scalars.scalar_applications.declaration(*app)
                            else {
                                return Err("unexpected application".to_owned());
                            };
                            let val = match measurement {
                                LayoutMeasurement::Size => row_size,
                                LayoutMeasurement::Alignment => 8,
                            };
                            Ok(BigInt::from_u64(val))
                        }
                        _ => Err("unexpected observation".to_owned()),
                    },
                )
                .unwrap()
            })
            .collect()
    };
    // Positive twin: Row size 16 + align 8 = 24, so forwarded - 24 evaluates to [0, 0].
    let positive_bounds = eval_with(16);
    assert!(
        positive_bounds
            .iter()
            .any(|(lo, hi)| *lo == BigInt::from_u64(0) && *hi == BigInt::from_u64(0)),
        "expected exact 0 subtraction bound under size 16, got {positive_bounds:?}"
    );
    // Negative twin: Row size 8 + align 8 = 16, so forwarded - 24 underflows to [-8, -8].
    let negative_bounds = eval_with(8);
    assert!(
        negative_bounds
            .iter()
            .any(|(lo, hi)| *lo == BigInt::from_i64(-8) && *hi == BigInt::from_i64(-8)),
        "expected [-8, -8] underflow bound under size 8, got {negative_bounds:?}"
    );
}

#[test]
fn private_borrowed_alignment_summaries_carry_through_calls_and_parameters() {
    let valid_call_result = r#"
        machine observe(value: @u64) -> u64 {
            align_of(value)
        }
        machine caller() -> u64 {
            let cell: u64 = 41u64;
            let alignment: u64 = observe(@cell);
            alignment - 8u64
        }
    "#;
    let valid_parameter = r#"
        machine slack_of(value: @u64) -> u64 {
            let alignment: u64 = align_of(value);
            alignment - 8u64
        }
        machine caller() -> u64 {
            let cell: u64 = 41u64;
            slack_of(@cell)
        }
    "#;
    for (name, source) in [
        ("private call result alignment", valid_call_result),
        ("private parameter alignment", valid_parameter),
    ] {
        let typed = super::boundary_calls::typed(source);
        let prepared = crate::preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
        let verdict = super::entryless::judged_typed_result(prepared.trees(), false).unwrap();
        assert!(
            matches!(verdict, RouteVerdict::Accepted(_)),
            "{name} should accept: {verdict:?}"
        );
    }

    let invalid_call_result = valid_call_result
        .replace("@u64", "@u32")
        .replace("cell: u64 = 41u64", "cell: u32 = 41u32");
    let invalid_parameter = valid_parameter
        .replace("@u64", "@u32")
        .replace("cell: u64 = 41u64", "cell: u32 = 41u32");
    for (name, source) in [
        ("invalid call result alignment", invalid_call_result),
        ("invalid parameter alignment", invalid_parameter),
    ] {
        let typed = super::boundary_calls::typed(&source);
        let prepared = crate::preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
        let verdict = super::entryless::judged_typed_result(prepared.trees(), false).unwrap();
        assert!(
            matches!(&verdict, RouteVerdict::Rejected { unproved, .. } if !unproved.is_empty()),
            "{name} must reject: {verdict:?}"
        );
    }
}

#[test]
fn a_supplier_still_owes_both_bounds_on_the_layout_value_it_returns() {
    use bignum::BigInt;
    use numerics::scalar_predicates::ScalarValue;
    use terminal_psi::ScalarRangeObservation;

    let source = "data Payload { byte: u8; }
        machine observed() -> u64 ensures result >= 5u64, result <= 9u64 {
            size_of::<Payload>()
        }";
    let typed = super::boundary_calls::typed(source);
    let prepared = crate::preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
    let verdict = super::entryless::judged_typed_result(prepared.trees(), false).unwrap();
    let RouteVerdict::Accepted(closure) = verdict else {
        panic!("the selected layout must decide both supplier bounds: {verdict:?}");
    };
    let conditions = &closure
        .elaboration
        .module
        .scalars
        .scalar_applications
        .conditions;
    let returns: Vec<_> = conditions
        .predicates()
        .iter()
        .filter(|predicate| {
            predicate
                .description
                .starts_with("layout-dependent ensures clause ")
        })
        .collect();
    assert_eq!(returns.len(), 2);
    for (returned, expected) in [
        (4, [false, true]),
        (5, [true, true]),
        (9, [true, true]),
        (10, [true, false]),
    ] {
        for (condition, expected) in returns.iter().zip(expected) {
            assert_eq!(
                condition.evaluate(&mut |observation| match observation {
                    ScalarRangeObservation::Application(_) =>
                        Some(ScalarValue::Integer(BigInt::from_u64(returned))),
                    _ => None,
                }),
                Some(ScalarValue::Boolean(expected)),
                "returned {returned}: {}",
                condition.description
            );
        }
    }
}

#[test]
fn only_the_public_boundary_contract_supplies_a_layout_value_to_its_caller() {
    use bignum::BigInt;
    use terminal_psi::ScalarRangeObservation;

    let guarantee = "ensures result == size_of::<Payload>()";
    for public in [true, false] {
        let published = if public { guarantee } else { "" };
        let source = format!(
            "data Payload {{ byte: u8; }}
            boundary trait Measurement {{
                machine observed() -> u64 reaches none {published};
            }}
            Native satisfies Measurement {{
                machine observed() -> u64 {guarantee} {{ size_of::<Payload>() }}
            }}
            machine remaining() -> u64 {{ Measurement::observed() - 5u64 }}"
        );
        let typed = super::boundary_calls::typed(&source);
        let prepared = crate::preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
        let verdict = super::entryless::judged_typed_result(prepared.trees(), false).unwrap();
        match verdict {
            RouteVerdict::Rejected { unproved, .. } if !public => {
                assert!(
                    unproved
                        .iter()
                        .any(|row| matches!(row.kind, ObligationKind::OperationSafety { .. })),
                    "{unproved:?}"
                );
            }
            RouteVerdict::Accepted(closure) if public => {
                let conditions = &closure
                    .elaboration
                    .module
                    .scalars
                    .scalar_applications
                    .conditions;
                let [subtraction] = conditions.ranges() else {
                    panic!("expected just the caller's subtraction")
                };
                let actual = numerics::integer_bounds::evaluate(
                    conditions.steps(subtraction).unwrap(),
                    &mut |observation| match observation {
                        ScalarRangeObservation::Literal(value) => Ok(value.clone()),
                        ScalarRangeObservation::Application(_) => Ok(BigInt::from_u64(4)),
                        _ => Err("unexpected operand in the caller's subtraction".to_owned()),
                    },
                )
                .unwrap();
                let underflow = BigInt::from_u64(1).negate();
                assert_eq!(actual, (underflow.clone(), underflow));
            }
            other => panic!("published={public}: {other:?}"),
        }
    }
}

#[test]
fn a_dominating_guard_proves_boundary_subtraction_before_target_selection() {
    let typed = super::boundary_calls::typed(
        "data Payload { byte: u8; }
         boundary trait Measurement {
             machine observed() -> u64 reaches none ensures result == size_of::<Payload>();
         }
         Native satisfies Measurement {
             machine observed() -> u64 ensures result == size_of::<Payload>() {
                 size_of::<Payload>()
             }
         }
         machine remaining() -> u64 {
             let observed: u64 = Measurement::observed();
             match observed >= 5u64 { true -> observed - 5u64, _ -> 0u64 }
         }",
    );
    let prepared = crate::preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
    let verdict = super::entryless::judged_typed_result(prepared.trees(), false).unwrap();
    let RouteVerdict::Accepted(closure) = verdict else {
        panic!("the caller's guard establishes the subtraction: {verdict:?}")
    };
    assert!(
        closure
            .elaboration
            .module
            .scalars
            .scalar_applications
            .conditions
            .ranges()
            .is_empty(),
        "the guarded subtraction needs no pending target range"
    );
}
