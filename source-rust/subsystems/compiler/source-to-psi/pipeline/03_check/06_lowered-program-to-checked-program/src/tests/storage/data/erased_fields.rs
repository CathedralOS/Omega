//! An `[erased]` field of ordinary data. contracts.md, "Explicit erased
//! bindings": the binding "remains in checking and semantic identity but
//! contributes no runtime field, address, read, or cleanup". Stage 05 keeps
//! it out of the record's storage and gives it a Terminal Psi row with
//! erased relevance; the checker finds no leaf for it.

use crate::tests::build_purpose::judge_build;
use crate::tests::*;

const PASS: &str =
    include_str!("../../../../tests/fixtures/erased_field/pass/record_field/main.omg");
const FAIL: &str =
    include_str!("../../../../tests/fixtures/erased_field/fail/runtime_read/main.omg");

/// The fixture judged as the Build's entry: `accepted`, or the refusal.
pub(super) fn verdict(fixture: &str) -> String {
    let source = fixture.replace("machine main()", "machine build_entry()");
    match judge_build(&source) {
        Err(crate::CompilationRefusal::Elaboration(refusal))
        | Ok(RouteVerdict::FallBack(refusal)) => refusal.detail,
        Ok(RouteVerdict::Rejected {
            formations,
            violations,
            unproved,
            unestablished,
            conflicts,
            exceeded,
        }) => {
            if let Some(violation) = violations.first() {
                format!("violation: {}", violation.statement)
            } else if let Some(obligation) = unproved.first() {
                format!("unproved: {}", obligation.statement)
            } else {
                format!("rejected: {unestablished:?} {conflicts:?} {formations:?} {exceeded:?}")
            }
        }
        Ok(RouteVerdict::Accepted(accepted)) => {
            accepted.publish_invocation().unwrap();
            "accepted".to_owned()
        }
        other => panic!("{other:?}"),
    }
}

/// A direct loan and a named reference supply the same checked prestate.
#[test]
fn erased_shared_reference_names_the_scalar_at_the_call() {
    let source = "
        machine keep(value: i32, witness [erased]: @i32) -> i32
        requires $witness == 7 { value }
        machine main() {
            let scalar: i32 = 7;
            let reference: @i32 = @scalar;
            let direct: i32 = keep(1, @scalar);
            let aliased: i32 = keep(2, reference);
        }";
    for (variant, source) in [
        (
            "direct",
            source.replace("let aliased: i32 = keep(2, reference);", ""),
        ),
        (
            "named",
            source.replace("let direct: i32 = keep(1, @scalar);", ""),
        ),
        ("both", source.to_owned()),
    ] {
        assert_eq!(verdict(&source), "accepted", "{variant}");
    }
    let wrong = source.replace("scalar: i32 = 7", "scalar: i32 = 8");
    let rejected = verdict(&wrong);
    assert!(rejected.contains("requires"), "{rejected}");
    let runtime = source.replace("{ value }", "{ $witness }");
    let rejected = verdict(&runtime);
    assert!(rejected.contains("erased"), "{rejected}");
}

/// A record proof keeps fields of the same carrier distinct. Passing a
/// record and a scalar by erased reference adds no executable call lanes.
#[test]
fn erased_shared_reference_fields_keep_their_identity_and_have_no_executable_lanes() {
    let source = "
        data Pair { left: i32; right: i32; }
        machine keep(proof [erased]: @Pair, runtime: i32, tag [erased]: @i32) -> i32
        requires proof.left == 3
        requires proof.right == 7
        requires $tag == 9 { runtime }
        machine build_entry() {
            let pair: Pair = Pair { left: 3, right: 7 };
            let tag: i32 = 9;
            _ = keep(@pair, 41, @tag);
        }";
    let verdict = judge_build(source).unwrap();
    let RouteVerdict::Accepted(accepted) = verdict else {
        panic!("{verdict:?}");
    };
    let publication = accepted.publish_invocation().unwrap();
    let module = publication.artifact.view().module();
    let keep = module
        .machines
        .iter()
        .find(|machine| machine.erased_scalar_formals.len() == 3)
        .unwrap();
    assert_eq!(keep.parameters.len(), 1);
    assert_eq!(keep.parameter_order.len(), 1);
    assert!(keep.structural_parameters.is_empty());
    assert!(keep.operations().next().is_none());
    assert!(keep.blocks.iter().all(|block| matches!(&block.terminator,
        terminal_psi::Terminator::Return { cleanup_actions, .. } if cleanup_actions.is_empty())));
    let calls = module
        .machines
        .iter()
        .flat_map(|machine| machine.operations())
        .filter_map(|op| match &op.kind {
            terminal_psi::OperationKind::Call {
                callee,
                arguments,
                erased_arguments,
                ..
            } if *callee == keep.id => Some((arguments.len(), erased_arguments.len())),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(calls, vec![(1, 3)]);

    // Removing the proof inputs must preserve the actual executable paths
    // in the caller and callee, including homes, loans and edge cleanup.
    let ordinary = source
        .replace("proof [erased]: @Pair, ", "")
        .replace(", tag [erased]: @i32", "")
        .replace("requires proof.left == 3", "")
        .replace("requires proof.right == 7", "")
        .replace("requires $tag == 9", "")
        .replace("@pair, 41, @tag", "41");
    let RouteVerdict::Accepted(ordinary) = judge_build(&ordinary).unwrap() else {
        panic!("the control with the same executable locals and call must check");
    };
    let control = ordinary.publish_invocation().unwrap();
    let control = control.artifact.view().module();
    assert_eq!(module.machines.len(), control.machines.len());
    for (machine, ordinary) in module.machines.iter().zip(&control.machines) {
        assert_eq!(machine.structural_places, ordinary.structural_places);
        assert_eq!(machine.loan_completions, ordinary.loan_completions);
        assert_eq!(machine.blocks.len(), ordinary.blocks.len());
        for (block, ordinary) in machine.blocks.iter().zip(&ordinary.blocks) {
            assert!(
                block
                    .operations
                    .iter()
                    .map(|op| std::mem::discriminant(&op.kind))
                    .eq(ordinary
                        .operations
                        .iter()
                        .map(|op| std::mem::discriminant(&op.kind)))
            );
            assert!(
                block
                    .terminator
                    .cleanup_rosters()
                    .eq(ordinary.terminator.cleanup_rosters())
            );
        }
    }

    for (from, to) in [
        ("left: 3,", "left: 8,"),
        ("right: 7 }", "right: 8 }"),
        ("tag: i32 = 9", "tag: i32 = 8"),
    ] {
        let rejected = self::verdict(&source.replace(from, to));
        assert!(rejected.starts_with("unproved:"), "{from}: {rejected}");
    }
    let runtime = source.replace("{ runtime }", "{ proof.right }");
    let rejected = self::verdict(&runtime);
    assert!(rejected.contains("runtime use of an erased"), "{rejected}");
}

/// A callee can pass its erased references on by using the same proof values
/// that appear in its own preconditions.
#[test]
fn erased_shared_formals_forward_without_reading_runtime_storage() {
    let source = "
        data Proof { field: i32; }
        machine keep(scalar [erased]: @i32, proof [erased]: @Proof)
        requires $scalar == 3 requires proof.field == 7 {}
        machine forward(scalar [erased]: @i32, proof [erased]: @Proof)
        requires $scalar == 3 requires proof.field == 7 { keep(scalar, proof); }
        machine main() {
            let scalar: i32 = 3;
            let proof: Proof = Proof { field: 7 };
            forward(@scalar, @proof);
        }";
    assert_eq!(verdict(source), "accepted");
    let wrong = source.replace("Proof { field: 7 }", "Proof { field: 8 }");
    let refusal = verdict(&wrong);
    assert!(
        refusal.contains("cannot prove requires contract for call"),
        "{refusal}"
    );
}

/// Even an unused proof-only shared reference must be formed from storage
/// whose owner still has it. Giving the record away invalidates the supply.
#[test]
fn erased_shared_reference_cannot_reborrow_a_consumed_record() {
    let source = "
        data Pair { value: i32; }
        machine consume(pair: Pair) {}
        machine keep(pair [erased]: @Pair) {}
        machine build_entry() {
            let pair: Pair = Pair { value: 7 };
            consume(pair); keep(@pair);
        }";
    let named = source.replace(
        "consume(pair); keep(@pair);",
        "let witness: @Pair = @pair; consume(pair); keep(witness);",
    );
    for source in [source, &named] {
        let verdict = judge_build(source).unwrap();
        let RouteVerdict::Rejected { unestablished, .. } = verdict else {
            panic!("expected the consumed owner to be unavailable: {verdict:?}");
        };
        assert!(
            unestablished.iter().any(|fault| fault
                .detail
                .contains("owned storage is used after its value was transferred or consumed")),
            "{unestablished:?}"
        );
    }
}

/// The record's erased field is declared and supplied but has no storage,
/// so a machine reading its relevant field is judged like any other.
#[test]
fn data_with_an_erased_field_is_stored_without_it() {
    assert_eq!(verdict(PASS), "accepted");
}

/// The twin reads the erased field at runtime, one input apart, and is
/// rejected as a semantic violation rather than as unsupported.
#[test]
fn a_runtime_read_of_an_erased_field_is_refused() {
    assert_eq!(
        FAIL.lines().skip(3).collect::<Vec<_>>(),
        PASS.lines()
            .skip(3)
            .map(|line| line.replace("{ tagged.tail }", "{ tagged.ghost }"))
            .collect::<Vec<_>>()
    );
    let source = FAIL.replace("machine main()", "machine build_entry()");
    let Ok(RouteVerdict::Rejected { violations, .. }) = judge_build(&source) else {
        panic!("expected violation rejection for runtime read of an erased field");
    };
    assert_eq!(violations.len(), 1);
    assert_eq!(
        violations[0].statement,
        "runtime use of an erased binding while reading the body of `pick`"
    );
}

/// An erased scalar field supplies its literal's term to clauses and data
/// `requires`, and mints a checker-named value for formals, while zeroing
/// still refuses because zeroed storage supplies no erased term.
#[test]
fn an_erased_scalar_field_works_in_clauses_and_data_requires() {
    let tagged = "data Tagged [copy] { value: u64; ghost [erased]: u64; }\n";
    assert_eq!(
        verdict(&format!(
            "{tagged}machine pick(tagged: Tagged) -> u64 requires tagged.ghost == 7 {{ tagged.value }}
machine main() {{ let tagged: Tagged = Tagged {{ value: 3, ghost: 7 }}; _ = pick(tagged); }}"
        )),
        "accepted"
    );
    let wrong_ghost = verdict(&format!(
        "{tagged}machine pick(tagged: Tagged) -> u64 requires tagged.ghost == 7 {{ tagged.value }}
machine main() {{ let tagged: Tagged = Tagged {{ value: 3, ghost: 8 }}; _ = pick(tagged); }}"
    ));
    assert!(
        wrong_ghost.starts_with("unproved:"),
        "wrong erased field literal must be unproved, got: {wrong_ghost}"
    );

    let capped = "data Capped [copy] requires value <= cap { value: u64; cap [erased]: u64; }\n";
    assert_eq!(
        verdict(&format!(
            "{capped}machine read_value(c: Capped) -> u64 ensures result <= c.cap {{ c.value }}
machine main() {{ let c: Capped = Capped {{ value: 3, cap: 5 }}; _ = read_value(c); }}"
        )),
        "accepted"
    );
    let violated_cap = verdict(&format!(
        "{capped}machine main() {{ let c: Capped = Capped {{ value: 6, cap: 5 }}; }}"
    ));
    assert!(
        violated_cap.starts_with("unproved:"),
        "violated data requires over erased field must be unproved, got: {violated_cap}"
    );
    let unproved_strict = verdict(&format!(
        "{capped}machine read_value(c: Capped) -> u64 ensures result < c.cap {{ c.value }}
machine main() {{ let c: Capped = Capped {{ value: 3, cap: 5 }}; _ = read_value(c); }}"
    ));
    assert!(
        unproved_strict.starts_with("unproved:"),
        "unproved strict bound over erased field must be unproved, got: {unproved_strict}"
    );

    assert_eq!(
        verdict(&format!("{tagged}machine main() {{ let tagged: Tagged; }}")),
        "statement zero value of data with an erased field while reading the local binding of \
         `build_entry::entry::tagged` while reading the body of `build_entry`"
    );
    assert_eq!(
        verdict(&format!(
            "{tagged}machine main() {{ let tagged: Tagged = Tagged {{ value: 3, .. }}; }}"
        )),
        "violation: record literal that leaves an erased field to `..` while reading the local \
         binding of `build_entry::entry::tagged` while reading the body of `build_entry`"
    );
}

/// Copying a record preserves its erased scalar field's term for clauses.
#[test]
fn copying_a_record_preserves_its_erased_scalar_field_term() {
    let source = "
data Capped [copy] requires value <= cap { value: u64; cap [erased]: u64; }
machine check(c: Capped) -> u64 requires c.cap == 10 ensures result <= 10 { c.value }
machine main() {
    let first: Capped = Capped { value: 4, cap: 10 };
    let second: Capped = first;
    _ = check(second);
}
";
    assert_eq!(verdict(source), "accepted");
    let wrong = source.replace("cap: 10", "cap: 9");
    let result = verdict(&wrong);
    assert!(
        result.starts_with("unproved:"),
        "wrong copied erased field must be unproved, got: {result}"
    );
}

/// An erased field of data whose type has exactly one constructor, taking
/// no fields, needs no term: contracts.md, "Construction supplies the erased
/// term unless a visible accessible nullary constructor determines it
/// structurally". The literal may also name that constructor, and a
/// pattern waives the field.
#[test]
fn an_erased_field_of_data_is_supplied_by_its_only_nullary_constructor() {
    let certified = "data Evidence { case Only; }
data Certified { case Pending; case Proven(value: i32, proof [erased]: Evidence); }
machine value_of(certified: Certified) -> i32 {
    match certified {
        Certified::Proven { value, proof as _ } -> value,
        Certified::Pending -> 0
    }
}\n";
    assert_eq!(
        verdict(&format!(
            "{certified}machine main() {{ _ = value_of(Certified::Proven {{ value: 5 }}); }}"
        )),
        "accepted"
    );
    assert_eq!(
        verdict(&format!(
            "{certified}machine main() {{
    _ = value_of(Certified::Proven {{ value: 5, proof: Evidence::Only }});
}}"
        )),
        "accepted"
    );
    let sealed = "data Evidence { case Only; }
data Sealed [copy] { value: u64; proof [erased]: Evidence; }
machine read(sealed: Sealed) -> u64 { sealed.value }\n";
    for literal in [
        "Sealed { value: 3 }",
        "Sealed { value: 3, .. }",
        "Sealed { .. }",
    ] {
        assert_eq!(
            verdict(&format!(
                "{sealed}machine main() {{ let sealed: Sealed = {literal}; _ = read(sealed); }}"
            )),
            "accepted",
            "{literal}"
        );
    }
    // Zeroed storage is not a literal: it still supplies no erased term.
    assert_eq!(
        verdict(&format!("{sealed}machine main() {{ let sealed: Sealed; }}")),
        "statement zero value of data with an erased field while reading the local binding of \
         `build_entry::entry::sealed` while reading the body of `build_entry`"
    );
}

/// The twins differ in the evidence type alone. Two constructors determine
/// no term, a constructor with a field is no nullary one, and a literal
/// cannot pass another type's case as the term.
#[test]
fn an_erased_field_of_data_without_one_nullary_constructor_needs_its_term() {
    let holder = "data Sealed [copy] { value: u64; proof [erased]: Evidence; }\n";
    let omitted = "this literal omits an erased field: a literal supplies every field, no zero \
                   value stands in for an erased term, and only a type with exactly one \
                   constructor, taking no fields, supplies its own";
    for evidence in [
        "data Evidence { case Left; case Right; }",
        "data Evidence { case Only(weight: u64); }",
        "data Evidence [copy] { weight: u64; }",
    ] {
        let refused = verdict(&format!(
            "{evidence}\n{holder}machine main() {{ let sealed: Sealed = Sealed {{ value: 3 }}; }}"
        ));
        assert!(
            refused.starts_with(&format!("violation: {omitted}")),
            "{evidence}: {refused}"
        );
    }
    assert_eq!(
        verdict(&format!(
            "data Evidence {{ case Left; case Right; }}\n{holder}machine main() {{
    let sealed: Sealed = Sealed {{ value: 3, proof: Evidence::Right }};
}}"
        )),
        "accepted"
    );
    let foreign = verdict(&format!(
        "data Evidence {{ case Only; }}\ndata Other {{ case Only; }}\n{holder}machine main() {{
    let sealed: Sealed = Sealed {{ value: 3, proof: Other::Only }};
}}"
    ));
    assert!(
        foreign.starts_with(
            "violation: this erased field's term is a case of another type than the field's"
        ),
        "{foreign}"
    );
}

#[test]
fn erased_record_proofs_bind_the_array_length_field_and_forwarded_type() {
    use semantic_vocabulary::ProofTerm;
    use terminal_semantics::aggregate_proof_matches;
    let source = "
        data Evidence { tag: i32; values: [i32; 2]; }
        machine keep(e [erased]: Evidence, value: i32) -> i32 { value }
        machine build_entry() { _ = keep(Evidence { values: [1, 2], tag: 3 }, 7); }";
    let verdict = judge_build(source).unwrap();
    let RouteVerdict::Accepted(accepted) = verdict else {
        panic!("{verdict:?}");
    };
    let publication = accepted.publish_invocation().unwrap();
    let module = publication.artifact.view().module();
    let (caller, target, term) = module
        .machines
        .iter()
        .find_map(|caller| {
            caller
                .operations()
                .find_map(|operation| match &operation.kind {
                    terminal_psi::OperationKind::Call {
                        callee,
                        arguments,
                        erased_proof_arguments,
                        ..
                    } if erased_proof_arguments.len() == 1 => {
                        assert_eq!(arguments.len(), 1);
                        Some((
                            caller,
                            module.machine(*callee).unwrap(),
                            &erased_proof_arguments[0],
                        ))
                    }
                    _ => None,
                })
        })
        .unwrap();
    assert_eq!(target.parameter_order.len(), 1);
    assert!(target.structural_parameters.is_empty());
    let formal = &target.contract.erased_proof_formals[0];
    let check = |actual| aggregate_proof_matches(module, caller.id, formal, actual);
    assert!(check(term));
    let mut shortened = term.clone();
    let ProofTerm::Construction { fields, .. } = &mut shortened else {
        panic!("record proof");
    };
    let ProofTerm::Array { elements, .. } = &mut fields[1].term else {
        panic!("array proof");
    };
    elements.pop();
    assert!(!check(&shortened));
    let mut renamed = term.clone();
    let ProofTerm::Construction { fields, .. } = &mut renamed else {
        panic!("record proof");
    };
    fields[1].field_identity = fields[0].field_identity.clone();
    assert!(!check(&renamed));
    assert!(!check(&ProofTerm::InvocationFormal { position: 0 }));
}
