//! Identity of two records that have storage, from the identities of their
//! fields.
//!
//! A record whose fields all have a kernel carrier is the product of those
//! carriers, and an immutable input of it is the tuple of what its fields
//! held at entry. `a = b` at `Point` is proved field by field from the entry
//! requirements `a.x = b.x` and `a.y = b.y`; the kernel converts each tuple
//! back into its record. When one field identity is missing, the refusal
//! names that field ([record identity](wiki/spec/proofs/contracts.md#record-identity-from-field-identities)).

use crate::tests::*;

const FROM_FIELDS: &str =
    include_str!("../../../../tests/fixtures/record_identity/pass/point_from_fields/main.omg");
const MISSING_Y: &str =
    include_str!("../../../../tests/fixtures/record_identity/fail/point_missing_y/main.omg");

fn judgments(source: &str) -> Vec<RouteVerdict> {
    let typed = crate::tests::build_purpose::frontier_with_core(
        source,
        "machine build_entry() {}",
        source_provenance::DependencyScope::Product,
        &[],
    );
    let prepared = crate::prepare_fixture(typed);
    let scope = source_provenance::DependencyScope::Product;
    let compilation = crate::lowering::prepare_compilation(
        &prepared,
        crate::tests::build_purpose::roster(
            &[],
            &[Some(crate::tests::build_purpose::package())],
            scope,
        ),
        terminal_codec::TerminalPublication::Invocation,
    )
    .unwrap();
    crate::judge_compilation(compilation.program)
        .into_iter()
        .map(Result::unwrap)
        .collect()
}

fn judged(source: &str) -> RouteVerdict {
    let [only]: [RouteVerdict; 1] = judgments(source).try_into().expect("one judged part");
    only
}

#[test]
fn a_finite_sum_field_replays_identity_at_its_declared_inductive_type() {
    let program = |premises: &str| {
        format!(
            "use {{omega}}/language/core/proof/foundation.omg as proof;
data Side {{ case Heads; case Tails; }}
data Coin {{ side: Side; }}
machine same(a: Coin, b: Coin) requires {premises}
ensures |proof|::Identity::<Coin>(a, b) {{}}"
        )
    };
    for premise in [
        "a.side == b.side",
        "a.side in Side::Heads, b.side in Side::Heads",
        "a.side in Side::Tails, b.side in Side::Tails",
    ] {
        let verdict = judged(&program(premise));
        let RouteVerdict::Accepted(closure) = verdict else {
            panic!("{verdict:?}")
        };
        let guarantees = verdicts(closure.elaboration(), closure.discharge(), 1, guarantee);
        let [(_, Ok(Discharged::Identity(judgment)))] = guarantees.as_slice() else {
            panic!("{guarantees:?}")
        };
        let mut decoded =
            terminal_codec::decode_mathematical_proof_evidence(&judgment.proof_evidence).unwrap();
        assert!(
            decoded
                .proof_evidence
                .signature
                .iter()
                .any(|entry| matches!(
                    entry.kind,
                    proof_admission::DeclarationKind::Inductive {
                        num_constructors: 2,
                        ..
                    }
                ))
        );
        proof_admission::verify_mathematical_proof_evidence(
            &mut decoded.arena,
            &decoded.proof_evidence,
            &mut Default::default(),
        )
        .unwrap();
        // Removing the supplied tag information must invalidate the transmitted proof.
        let yes = decoded.arena.insert(proof_admission::Term::TwoZero);
        let two = decoded.arena.insert(proof_admission::Term::Two);
        let trivial = decoded.arena.insert(proof_admission::Term::Id {
            ty: two,
            left: yes,
            right: yes,
        });
        decoded.proof_evidence.context.fill(trivial);
        assert!(
            proof_admission::verify_mathematical_proof_evidence(
                &mut decoded.arena,
                &decoded.proof_evidence,
                &mut Default::default()
            )
            .is_err()
        );
    }
    let different = judged(&program("a.side in Side::Heads, b.side in Side::Tails"));
    assert!(
        matches!(different, RouteVerdict::Rejected { ref unproved, .. } if !unproved.is_empty()),
        "{different:?}"
    );
    let payload = program("a.side in Side::Heads, b.side in Side::Heads")
        .replace("case Heads;", "case Heads(value: u8);");
    let verdict = judged(&payload);
    assert!(
        matches!(verdict, RouteVerdict::Rejected { ref unproved, .. } if !unproved.is_empty()),
        "{verdict:?}"
    );
}

/// Rewriting the selected call to a constructor computes its tag even when
/// the payload is an unknown input. The opposite tag has no such proof.
#[test]
fn a_payload_constructor_identity_determines_the_tag_of_a_selected_call() {
    let source = r#"use {omega}/language/core/proof/foundation.omg as proof;
data Answer [copy] { case Ok(value: u8); case Err; }
trait Map { machine apply(byte: u8) -> Answer reaches none; }
machine establish<const Selected: Map>(byte: u8) reaches none
requires |proof|::Identity::<Answer>(Selected::apply(byte), Answer::Ok { value: byte })
ensures Selected::apply(byte) in Answer::Ok
{}"#;
    let parts = judgments(source);
    assert!(
        !parts.is_empty()
            && parts
                .iter()
                .all(|part| matches!(part, RouteVerdict::Accepted(_))),
        "{parts:?}"
    );
    let wrong = source.replace("in Answer::Ok", "in Answer::Err");
    let parts = judgments(&wrong);
    let refusals: Vec<_> = parts
        .iter()
        .filter(|part| !matches!(part, RouteVerdict::Accepted(_)))
        .collect();
    assert!(
        matches!(refusals.as_slice(), [RouteVerdict::Rejected { unproved, .. }] if unproved.len() == 1),
        "{parts:?}"
    );
}

/// A record literal on one side of an Identity states the record as its
/// fields rebuilt, so the Identity is the identity of each field with the
/// literal's operand for it. `rebuilt` holds by reflexivity at each field,
/// and `same` proves record identity by citing it for both records. The twin
/// writes `last: value.first`, whose field identity nothing proves.
#[test]
fn a_record_is_identical_to_its_fields_rebuilt_and_not_to_other_fields() {
    let program = |last: &str| {
        format!(
            "use {{omega}}/language/core/proof/foundation.omg as proof;
data Pair [copy] {{ first: u8; last: u8; }}
machine rebuilt<'value>(value: @'value Pair) reaches none
ensures |proof|::Identity::<Pair>(value, Pair {{ first: value.first, last: {last} }}) {{ }}
machine same<'left, 'right>(left: @'left Pair, right: @'right Pair) reaches none
requires left.first == right.first
requires left.last == right.last
ensures |proof|::Identity::<Pair>(left, right) {{ rebuilt(left); rebuilt(right); }}"
        )
    };
    let verdict = judged(&program("value.last"));
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
    let verdict = judged(&program("value.first"));
    assert!(
        matches!(verdict, RouteVerdict::Rejected { ref unproved, .. } if !unproved.is_empty()),
        "{verdict:?}"
    );
}

#[test]
fn a_record_is_identical_when_every_field_is() {
    let verdict = judged(FROM_FIELDS);
    let RouteVerdict::Accepted(closure) = verdict else {
        panic!("the record identity must be proved: {verdict:?}")
    };
    let guarantees = verdicts(closure.elaboration(), closure.discharge(), 1, guarantee);
    let [(_, Ok(Discharged::Identity(judgment)))] = guarantees.as_slice() else {
        panic!("expected one judged Identity, got {guarantees:?}")
    };
    // Both entry requirements are cited, and nothing else.
    assert_eq!(judgment.citations.len(), 2);
    let MathematicalCoreDecision::Judged(receipt) = judgment.decision;
    // The two requirements are the proof's hypotheses; it assumes only the
    // `i32` carrier and the four values the fields held at entry.
    assert_eq!((receipt.context_depth, receipt.assumption_closure), (2, 5));
    let mut checked =
        terminal_codec::decode_mathematical_proof_evidence(&judgment.proof_evidence).unwrap();
    proof_admission::verify_mathematical_proof_evidence(
        &mut checked.arena,
        &checked.proof_evidence,
        &mut Default::default(),
    )
    .unwrap();
    // The statement is kernel Id at the record, and the record is declared
    // as the product of its two `i32` fields.
    use proof_admission::Term;
    let Term::Id { ty, .. } = checked.arena.get(checked.proof_evidence.expected) else {
        panic!("the contract must denote kernel Id")
    };
    let Term::Constant { declaration, .. } = checked.arena.get(ty) else {
        panic!("the record is a declared constant")
    };
    let Some(Term::Sigma { domain, codomain }) = checked.proof_evidence.signature
        [declaration as usize]
        .body
        .map(|body| checked.arena.get(body))
    else {
        panic!("the record is the product of its fields")
    };
    assert!(checked.arena.structurally_equal(domain, codomain));
}

#[test]
fn a_record_whose_second_field_is_unproved_is_refused_at_that_field() {
    assert_eq!(
        MISSING_Y,
        FROM_FIELDS.replace("requires\n    |proof|::Identity::<i32>(a.y, b.y)\n", ""),
        "the twins differ only in the `y` requirement"
    );
    let verdict = judged(MISSING_Y);
    let RouteVerdict::Rejected {
        unproved,
        unestablished,
        ..
    } = verdict
    else {
        panic!("the record identity must be refused: {verdict:?}")
    };
    assert!(unestablished.is_empty(), "{unestablished:?}");
    let [refused] = unproved.as_slice() else {
        panic!("one unproved obligation: {unproved:?}")
    };
    assert_eq!(refused.cause, UnprovedCause::NoDerivation);
    assert_eq!(
        refused.statement,
        "cannot prove ensures contract for exit from same_point at statement 0: \
         |proof|::Identity::<Point>(a, b)"
    );
    assert_eq!(
        refused.detail,
        "no available equality proves the stated Identity: \
         nothing proves the identity of field `y`"
    );
}

/// The same pair with `x` a record of its own: a requirement over the whole
/// field supplies it, and without one the refusal names the scalar inside.
fn nested(source: &str) -> String {
    format!(
        "data Coordinate {{\n    value: i32;\n}}\n\n{}",
        source.replace("    x: i32;", "    x: Coordinate;").replace(
            "Identity::<i32>(a.x, b.x)",
            "Identity::<Coordinate>(a.x, b.x)"
        )
    )
}

#[test]
fn a_record_field_of_a_record_is_identical_by_its_own_fields() {
    let verdict = judged(&nested(FROM_FIELDS));
    let RouteVerdict::Accepted(closure) = verdict else {
        panic!("the nested record identity must be proved: {verdict:?}")
    };
    let guarantees = verdicts(closure.elaboration(), closure.discharge(), 1, guarantee);
    let [(_, Ok(Discharged::Identity(judgment)))] = guarantees.as_slice() else {
        panic!("expected one judged Identity, got {guarantees:?}")
    };
    assert_eq!(judgment.citations.len(), 2);

    let without_x = nested(FROM_FIELDS).replace(
        "requires\n    |proof|::Identity::<Coordinate>(a.x, b.x)\n",
        "",
    );
    let RouteVerdict::Rejected { unproved, .. } = judged(&without_x) else {
        panic!("the nested record identity must be refused without `x`")
    };
    let [refused] = unproved.as_slice() else {
        panic!("one unproved obligation: {unproved:?}")
    };
    assert_eq!(refused.cause, UnprovedCause::NoDerivation);
    assert_eq!(
        refused.detail,
        "no available equality proves the stated Identity: \
         nothing proves the identity of field `x.value`"
    );
}

#[test]
fn a_citation_supplies_a_missing_scalar_or_record_field_identity() {
    let scalar_citation = "
use {omega}/language/core/proof/foundation.omg as proof;

        data Point {
            x: i32;
            y: i32;
        }
        boundary trait YProof {
            machine same_y(a: @Point, b: @Point)
            reaches none
            requires |proof|::Identity::<i32>(a.x, b.x)
            ensures |proof|::Identity::<i32>(a.y, b.y);
        }
        machine same_point(a: @Point, b: @Point)
        invokes YProof
        requires |proof|::Identity::<i32>(a.x, b.x)
        ensures |proof|::Identity::<Point>($a, $b)
        {
            YProof::same_y(a, b);
        }
    ";
    let verdict = judged(scalar_citation);
    let RouteVerdict::Accepted(closure) = verdict else {
        panic!("a cited scalar field identity must prove the record identity: {verdict:?}");
    };
    let guarantees = verdicts(closure.elaboration(), closure.discharge(), 1, guarantee);
    assert!(matches!(
        guarantees.as_slice(),
        [(_, Ok(Discharged::Identity(_)))]
    ));

    let record_citation = "
use {omega}/language/core/proof/foundation.omg as proof;

        data Coordinate {
            value: i32;
        }
        data Point {
            x: Coordinate;
            y: i32;
        }
        boundary trait XProof {
            machine same_x(a: @Point, b: @Point)
            reaches none
            requires |proof|::Identity::<i32>(a.y, b.y)
            ensures |proof|::Identity::<Coordinate>(a.x, b.x);
        }
        machine same_point(a: @Point, b: @Point)
        invokes XProof
        requires |proof|::Identity::<i32>(a.y, b.y)
        ensures |proof|::Identity::<Point>($a, $b)
        {
            XProof::same_x(a, b);
        }
    ";
    let verdict = judged(record_citation);
    let RouteVerdict::Accepted(closure) = verdict else {
        panic!(
            "a cited record field identity must prove the enclosing record identity: {verdict:?}"
        );
    };
    let guarantees = verdicts(closure.elaboration(), closure.discharge(), 1, guarantee);
    assert!(matches!(
        guarantees.as_slice(),
        [(_, Ok(Discharged::Identity(_)))]
    ));
}

#[test]
fn records_with_bounded_sum_and_array_fields_prove_when_all_fields_hold_and_name_unproved_fields() {
    let cases = [
        (
            "bounded",
            "use {omega}/language/core/proof/foundation.omg as proof;

domain u8::Small requires self < 10;
             data Pair { x: i32; y: u8 in Small; }
             machine same(a: Pair, b: Pair)
             requires |proof|::Identity::<i32>(a.x, b.x)
             EXTRA
             ensures |proof|::Identity::<Pair>(a, b) {}",
            "requires (a.y as -Small) == (b.y as -Small)",
            "y",
        ),
        (
            "sum",
            "use {omega}/language/core/proof/foundation.omg as proof;

data Tag { case Left; case Right; }
             data Tagged { x: i32; tag: Tag; }
             machine same(a: Tagged, b: Tagged)
             requires |proof|::Identity::<i32>(a.x, b.x)
             EXTRA
             ensures |proof|::Identity::<Tagged>(a, b) {}",
            "requires |proof|::Identity::<Tag>(a.tag, b.tag)",
            "tag",
        ),
        (
            "array",
            "use {omega}/language/core/proof/foundation.omg as proof;

data Bucket { x: i32; items: [u8; 2]; }
             machine same(a: Bucket, b: Bucket)
             requires |proof|::Identity::<i32>(a.x, b.x)
             EXTRA
             ensures |proof|::Identity::<Bucket>(a, b) {}",
            "requires |proof|::Identity::<Bucket>(a, b)",
            "items",
        ),
    ];
    for (name, template, extra, missing_field) in cases {
        let positive = template.replace("EXTRA", extra);
        let verdict = judged(&positive);
        assert!(
            matches!(verdict, RouteVerdict::Accepted(_)),
            "{name}: supplying every field identity must accept: {verdict:?}"
        );
        let negative = template.replace("EXTRA", "");
        let verdict = judged(&negative);
        let RouteVerdict::Rejected { unproved, .. } = verdict else {
            panic!("{name}: omitting `{missing_field}` must be refused: {verdict:?}");
        };
        let [refused] = unproved.as_slice() else {
            panic!("{name}: expected one unproved obligation, got {unproved:?}");
        };
        assert_eq!(refused.cause, UnprovedCause::NoDerivation);
        assert_eq!(
            refused.detail,
            format!(
                "no available equality proves the stated Identity: \
                 nothing proves the identity of field `{missing_field}`"
            ),
            "{name}"
        );
    }
}

#[test]
fn records_with_reference_view_atomic_or_erased_fields_refuse_at_the_unproved_field() {
    // Records containing reference, element-view, atomic, or erased fields stay
    // decomposed into their fields rather than collapsing to one opaque type:
    // with `x` proved identical and the second field unproved, refusal names
    // the unproved field specifically.
    use terminal_psi::{StructuralAccess, StructuralFieldType, StructuralTypeShape};
    let typed = crate::tests::build_purpose::frontier_with_core(
        MISSING_Y,
        "machine build_entry() {}",
        source_provenance::DependencyScope::Product,
        &[],
    );
    let prepared = crate::prepare_fixture(typed);
    let scope = source_provenance::DependencyScope::Product;
    let compilation = crate::lowering::prepare_compilation(
        &prepared,
        crate::tests::build_purpose::roster(
            &[],
            &[Some(crate::tests::build_purpose::package())],
            scope,
        ),
        terminal_codec::TerminalPublication::Invocation,
    )
    .unwrap();
    let terminal_check_tables::TerminalCompilation::Prepared(prepared_comp) = compilation.program
    else {
        panic!("expected prepared compilation");
    };
    let base_elaboration = prepared_comp.closure.unwrap();
    let i32_scalar = semantic_vocabulary::ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Signed, 32)
            .unwrap(),
    );
    let template_decl = base_elaboration.module.types.structural_types[0].clone();

    for kind in ["reference", "view", "atomic", "erased"] {
        let mut elaboration = base_elaboration.clone();
        let mut identities = std::mem::take(&mut elaboration.module.identities).into_builder();
        let extra_identity = identities.intern(kind);
        let erased_ty_identity = identities.intern("core::u64");
        let extra_type_id = semantic_vocabulary::StructuralTypeId::new(
            elaboration.module.types.structural_types.len() as u64 + 1,
        )
        .unwrap();
        let field_type = match kind {
            "reference" => {
                let referent =
                    semantic_vocabulary::StructuralTypeId::new(extra_type_id.get() + 1).unwrap();
                let mut ref_decl = template_decl.clone();
                ref_decl.id = extra_type_id;
                ref_decl.identity = identities.intern("RefField");
                ref_decl.shape = StructuralTypeShape::Reference {
                    referent,
                    access: StructuralAccess::SharedBorrow,
                };
                let mut target_decl = template_decl.clone();
                target_decl.id = referent;
                target_decl.identity = identities.intern("RefTarget");
                target_decl.shape = StructuralTypeShape::PrimitiveScalar(i32_scalar);
                elaboration.module.types.structural_types.push(ref_decl);
                elaboration.module.types.structural_types.push(target_decl);
                StructuralFieldType::Structural(extra_type_id)
            }
            "view" => {
                let elem =
                    semantic_vocabulary::StructuralTypeId::new(extra_type_id.get() + 1).unwrap();
                let mut view_decl = template_decl.clone();
                view_decl.id = extra_type_id;
                view_decl.identity = identities.intern("ViewField");
                view_decl.shape = StructuralTypeShape::ElementView {
                    element: elem,
                    access: Some(StructuralAccess::SharedBorrow),
                };
                let mut elem_decl = template_decl.clone();
                elem_decl.id = elem;
                elem_decl.identity = identities.intern("ViewElem");
                elem_decl.shape = StructuralTypeShape::PrimitiveScalar(i32_scalar);
                elaboration.module.types.structural_types.push(view_decl);
                elaboration.module.types.structural_types.push(elem_decl);
                StructuralFieldType::Structural(extra_type_id)
            }
            "atomic" => StructuralFieldType::Atomic(i32_scalar),
            "erased" => StructuralFieldType::Erased {
                type_identity: erased_ty_identity,
                scalar: None,
            },
            _ => unreachable!(),
        };
        elaboration.module.identities = identities.build();
        let point = elaboration
            .module
            .types
            .structural_types
            .iter_mut()
            .find(|decl| {
                matches!(
                    &decl.shape,
                    StructuralTypeShape::Record { fields, .. } if fields.len() == 2
                )
            })
            .expect("Point record declaration");
        let StructuralTypeShape::Record { fields, .. } = &mut point.shape else {
            unreachable!();
        };
        fields[1].identity = extra_identity;
        fields[1].field_type = field_type;

        let machine_id = elaboration.module.machines[0].id;
        let tables = elaboration.tables.machines.get_mut(machine_id).unwrap();
        let lowered = &elaboration.module.machines[0];
        let formed = crate::formation::FormedModule::new(
            &elaboration.module,
            &elaboration.nominal_calls,
            &elaboration.static_schemas,
        );
        let prepared_machine = crate::prepare(formed, machine_id, tables).unwrap();
        let mut references =
            prepared_machine.references(&elaboration.module.types.structural_types);
        let type_index = terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
            &elaboration.module.types.structural_types,
        );
        let storage = crate::places::Storage::new(
            machine_id,
            lowered,
            &elaboration.module,
            &[],
            &prepared_machine.branch_inputs.graph,
            tables,
            &prepared_machine.types,
            &type_index,
            &mut references,
        )
        .unwrap();
        let (obligation, row) = tables
            .obligations
            .iter()
            .find(|(_, row)| matches!(row.kind, ObligationKind::NormalGuarantee { .. }))
            .expect("NormalGuarantee obligation");
        let goal_prop = {
            let mut goal_ctx = crate::discharge::GoalBuildContext {
                module: &elaboration.module,
                lowered,
                storage: &storage,
                references: &mut references,
                id: machine_id,
                tables,
                types: &prepared_machine.types,
                ranking_bindings: &prepared_machine.ranking_bindings,
                join_predicates: None,
            };
            crate::goal(&mut goal_ctx, obligation, &row.kind).unwrap()
        };
        let Proposition::DeclarationIdentity(goal) = &goal_prop else {
            panic!("expected DeclarationIdentity goal");
        };
        let Err(refused) = crate::equality::discharge(
            &elaboration.module,
            lowered,
            tables,
            &prepared_machine.branch_inputs.graph,
            &storage,
            row.created_at,
            obligation,
            goal,
            &[],
            None,
            None,
            &mut storage.at_entry(&mut references, tables),
        ) else {
            panic!("{kind}: missing opaque field identity must be refused");
        };
        assert_eq!(
            refused.detail,
            format!(
                "no available equality proves the stated Identity: \
                 nothing proves the identity of field `{kind}`"
            ),
            "{kind}"
        );
    }
}

#[test]
fn equal_addresses_stale_observation_and_user_comparison_do_not_prove_record_identity() {
    // 1. Equal addresses do not substitute for a missing field identity.
    let equal_addresses = "
use {omega}/language/core/proof/foundation.omg as proof;

        data Point { x: i32; y: i32; }
        machine same_point(a: Point, b: Point, addr_a: address, addr_b: address)
        requires |proof|::Identity::<i32>(a.x, b.x)
        requires addr_a == addr_b
        ensures |proof|::Identity::<Point>(a, b)
        {}
    ";
    let RouteVerdict::Rejected { unproved, .. } = judged(equal_addresses) else {
        panic!("equal addresses must not prove record identity");
    };
    let [refused] = unproved.as_slice() else {
        panic!("expected one unproved obligation: {unproved:?}");
    };
    assert_eq!(
        refused.detail,
        "no available equality proves the stated Identity: \
         nothing proves the identity of field `y`"
    );

    // 2. A stale observation (mutating `a.y` after entry) does not prove
    //    record identity at exit. A `@mutable` formal's referent at entry is
    //    not a value a clause can keep, so the clause itself is refused.
    let stale_observation = "
use {omega}/language/core/proof/foundation.omg as proof;

        data Point { x: i32; y: i32; }
        machine mutate_y(a: @mutable Point, b: @Point)
        requires |proof|::Identity::<i32>(a.x, b.x)
        requires |proof|::Identity::<i32>(a.y, b.y)
        ensures |proof|::Identity::<Point>($a, $b)
        {
            a.y = a.y +% 1;
        }
    ";
    let verdict = judged(stale_observation);
    let RouteVerdict::FallBack(refused) = verdict else {
        panic!("a mutable loan's entry referent must not stand in a clause: {verdict:?}");
    };
    assert!(
        refused
            .detail
            .contains("contract Identity operand has no exact input observation"),
        "{refused:?}"
    );

    // 3. A true user-defined comparison does not substitute for a missing
    //    field identity without an identity bridge.
    let user_comparison = "
use {omega}/language/core/proof/foundation.omg as proof;

        data Point { x: i32; y: i32; }
        boundary trait UserCompare {
            machine eq(left: i32, right: i32) -> bool
            reaches none
            ensures result == true;
        }
        machine same_point(a: Point, b: Point)
        invokes UserCompare
        requires |proof|::Identity::<i32>(a.x, b.x)
        ensures |proof|::Identity::<Point>(a, b)
        {
            let _: bool = UserCompare::eq(a.y, b.y);
        }
    ";
    let RouteVerdict::Rejected { unproved, .. } = judged(user_comparison) else {
        panic!("a true user-defined comparison must not prove field identity");
    };
    let [refused] = unproved.as_slice() else {
        panic!("expected one unproved obligation: {unproved:?}");
    };
    assert_eq!(
        refused.detail,
        "no available equality proves the stated Identity: \
         nothing proves the identity of field `y`"
    );
}

#[test]
fn structural_result_identity_postconditions_and_twins() {
    // Direct return of `outer.inner`, caller restatement through `pick(outer)`,
    // and passing the unmodified call result to a helper whose `requires`
    // states `Identity::<Inner>(got, outer.inner)` all prove.
    let positive = "
use {omega}/language/core/proof/foundation.omg as proof;

        data Inner [copy] { value: i32; }
        data Outer [copy] { inner: Inner; other: Inner; }

        machine pick(outer: Outer) -> Inner
        ensures |proof|::Identity::<Inner>(result, outer.inner)
        {
            outer.inner
        }

        machine check_same(got: Inner, outer: Outer) -> Inner
        requires |proof|::Identity::<Inner>(got, outer.inner)
        ensures |proof|::Identity::<Inner>(result, outer.inner)
        {
            got
        }

        machine direct_restatement(outer: Outer) -> Inner
        ensures |proof|::Identity::<Inner>(result, outer.inner)
        {
            let got: Inner = pick(outer);
            got
        }

        machine forward(outer: Outer) -> Inner
        ensures |proof|::Identity::<Inner>(result, outer.inner)
        {
            let got: Inner = pick(outer);
            check_same(got, outer)
        }
    ";
    let verdict = judged(positive);
    assert!(
        matches!(verdict, RouteVerdict::Accepted(_)),
        "expected structural result Identity postconditions to prove: {verdict:?}"
    );

    // Negative twin 1: mutating the local call result invalidates the imported
    // Identity guarantee from `pick(outer)`.
    let mutated_after_call = "
use {omega}/language/core/proof/foundation.omg as proof;

        data Inner [copy] { value: i32; }
        data Outer [copy] { inner: Inner; other: Inner; }

        machine pick(outer: Outer) -> Inner
        ensures |proof|::Identity::<Inner>(result, outer.inner)
        {
            outer.inner
        }

        machine forward(outer: Outer) -> Inner
        ensures |proof|::Identity::<Inner>(result, outer.inner)
        {
            mutable got: Inner = pick(outer);
            got.value = got.value +% 1;
            got
        }
    ";
    let verdict = judged(mutated_after_call);
    assert!(
        matches!(verdict, RouteVerdict::Rejected { .. }),
        "mutating a call result must invalidate its Identity guarantee: {verdict:?}"
    );

    // Negative twin 2: returning a different field does not prove
    // `Identity::<Inner>(result, outer.inner)`.
    let wrong_field = "
use {omega}/language/core/proof/foundation.omg as proof;

        data Inner [copy] { value: i32; }
        data Outer [copy] { inner: Inner; other: Inner; }

        machine pick(outer: Outer) -> Inner
        ensures |proof|::Identity::<Inner>(result, outer.inner)
        {
            outer.other
        }
    ";
    let verdict = judged(wrong_field);
    assert!(
        matches!(verdict, RouteVerdict::Rejected { .. }),
        "returning another field must be refused: {verdict:?}"
    );
}

fn check_implementation(source: &str) -> RouteVerdict {
    let typed = crate::tests::build_purpose::frontier_with_core(
        source,
        "machine build_entry() {}",
        source_provenance::DependencyScope::Product,
        &[],
    );
    crate::tests::entryless::judged_typed(&typed, false)
}

#[test]
fn a_generic_requirement_keeps_the_carrier_selected_by_its_implementation() {
    let program = "use {omega}/language/core/proof/foundation.omg as proof;
trait Law<T> {
    machine check(a: T, b: T) ensures |proof|::Identity::<T>(a, a);
}
BoolLaw satisfies Law<bool> { machine check(a: bool, b: bool) {} }";
    let verdict = check_implementation(program);
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
    let false_law = program.replace("::<T>(a, a)", "::<T>(a, b)");
    let verdict = check_implementation(&false_law);
    assert!(
        matches!(verdict, RouteVerdict::Rejected { ref unproved, .. } if !unproved.is_empty()),
        "{verdict:?}"
    );
}

#[test]
fn selected_operations_return_their_value_at_the_actual_scalar_inputs() {
    for carrier in ["bool", "u32"] {
        let source = format!(
            "use {{omega}}/language/core/proof/foundation.omg as proof;
trait Choice<T> {{
    machine pick(a: T, b: T) -> T reaches none;
    machine law(a: @T, b: @T) ensures |proof|::Identity::<T>(pick($a, $b), $a);
}}
First satisfies Choice<{carrier}> {{
    machine pick(a: {carrier}, b: {carrier}) -> {carrier}
    ensures |proof|::Identity::<{carrier}>(result, a) reaches none {{ a }}
    machine law(a: @{carrier}, b: @{carrier}) {{ let chosen: {carrier} = First::pick($a, $b); }}
}}"
        );
        let accepted = check_implementation(&source);
        assert!(
            matches!(accepted, RouteVerdict::Accepted(_)),
            "{accepted:?}"
        );
        let contrary = source.replace(
            "ensures |proof|::Identity::<T>",
            "ensures !|proof|::Identity::<T>",
        );
        let refused = check_implementation(&contrary);
        assert!(
            matches!(refused, RouteVerdict::Rejected { ref unproved, .. } if !unproved.is_empty()),
            "{refused:?}"
        );
    }
}

#[test]
fn selected_operations_use_the_value_of_a_literal_argument() {
    for (carrier, literal, other) in [("bool", "true", "false"), ("u32", "7u32", "8u32")] {
        let source = format!(
            "use {{omega}}/language/core/proof/foundation.omg as proof;
trait Choice<T> {{
    machine pick(a: T, b: {carrier}) -> {carrier} reaches none;
    machine law(a: @T) ensures |proof|::Identity::<{carrier}>(pick($a, {literal}), {literal});
}}
Second satisfies Choice<{carrier}> {{
    machine pick(a: {carrier}, b: {carrier}) -> {carrier}
    ensures |proof|::Identity::<{carrier}>(result, b) reaches none {{ b }}
    machine law(a: @{carrier}) {{ let chosen: {carrier} = Second::pick($a, {literal}); }}
}}"
        );
        let accepted = check_implementation(&source);
        assert!(
            matches!(accepted, RouteVerdict::Accepted(_)),
            "{accepted:?}"
        );
        let wrong = source.replace(&format!("), {literal});"), &format!("), {other});"));
        let refused = check_implementation(&wrong);
        let obligations = match refused {
            RouteVerdict::Rejected { unproved, .. } | RouteVerdict::Incomplete(unproved) => {
                unproved
            }
            other => panic!("expected a refusal of the false identity: {other:?}"),
        };
        assert!(obligations.iter().any(|obligation| {
            obligation.statement.contains("Second::law")
                && obligation
                    .statement
                    .contains(&format!(", {})", other.trim_end_matches("u32")))
        }));
    }
}

#[test]
fn a_guarded_identity_needs_the_guard_that_excludes_the_other_alternative() {
    let program = "use {omega}/language/core/proof/foundation.omg as proof;
public machine law(a: bool, b: bool, guard: bool)
requires (guard || |proof|::Identity::<bool>(a,b)), !guard
ensures |proof|::Identity::<bool>(a,b) {}";
    let accepted = check_implementation(program);
    assert!(
        matches!(accepted, RouteVerdict::Accepted(_)),
        "{accepted:?}"
    );
    let opposite_guard = program.replace(", !guard", ", guard");
    let refused = check_implementation(&opposite_guard);
    assert!(
        matches!(refused, RouteVerdict::Rejected { ref unproved, .. } if !unproved.is_empty()),
        "{refused:?}"
    );

    let overwritten = "use {omega}/language/core/proof/foundation.omg as proof;
public machine law(a: @mutable bool, b: bool, guard: bool)
requires (guard || |proof|::Identity::<bool>($a,b)), !guard
ensures |proof|::Identity::<bool>($a,b)
{ $a = !b; }";
    let refused = check_implementation(overwritten);
    assert!(
        matches!(refused, RouteVerdict::Rejected { ref unproved, .. } if !unproved.is_empty()),
        "{refused:?}"
    );
}

#[test]
fn identity_transfer_preserves_pure_fields_and_extents_without_view_contents() {
    let base = r#"use {omega}/language/core/proof/foundation.omg as proof;

data Pair [copy] {
    first: u8;
    last: u8;
}

data Request<'buffer> {
    value: Pair;
    output: @'buffer mutable [u8];
}

data Delivered<'buffer> {
    marker: u64;
    inner: Request<'buffer>;
}

boundary trait Delivery {
    machine carry<'buffer>(incoming: Request<'buffer>) -> Delivered<'buffer> reaches none
    ensures |proof|::Identity::<Request<'buffer>>(result.inner, incoming);
}

machine forward<'buffer>(
    request: Request<'buffer>,
    expected: Pair
) -> bool
reaches Delivery
requires |proof|::Identity::<Pair>(request.value, expected)
requires request.output.length >= 3u64
{
    request.output[0u64] = 165u8;
    let delivered: Delivered<'buffer> = Delivery::carry(request);
    consume(delivered.inner, expected)
    machine consume(restored: Request<'buffer>, expected: Pair) -> bool
    requires |proof|::Identity::<Pair>(restored.value, expected)
    requires restored.output.length >= 3u64
    {
        restored.output[0u64] = 166u8;
        restored.value.first == expected.first && restored.value.last == expected.last
    }
}
"#;
    let accepted = check_implementation(base);
    assert!(
        matches!(accepted, RouteVerdict::Accepted(_)),
        "Identity ensures on a boundary result must transfer pure fields and descriptor extents: {accepted:?}"
    );

    // Negative twin (wiki/spec/proofs/contracts.md): descriptor identity alone
    // proves nothing about the contents of referenced storage. Requiring
    // `restored.output[0u64] == 165u8` across `Delivery::carry` must be refused.
    let requires_contents = base.replace(
        "    requires restored.output.length >= 3u64\n    {",
        "    requires restored.output.length >= 3u64\n    requires restored.output[0u64] == 165u8\n    {",
    );
    assert_ne!(requires_contents, base);
    let refused = check_implementation(&requires_contents);
    assert!(
        matches!(refused, RouteVerdict::Rejected { ref unproved, .. } if !unproved.is_empty()),
        "Identity ensures must never transfer referenced byte-view contents: {refused:?}"
    );

    // Negative twin 2: dropping the boundary Identity ensures refuses both
    // pure-value identity and descriptor extent transfer.
    let without_identity = base.replace(
        "    ensures |proof|::Identity::<Request<'buffer>>(result.inner, incoming);",
        "    ;",
    );
    assert_ne!(without_identity, base);
    let refused = check_implementation(&without_identity);
    assert!(
        matches!(refused, RouteVerdict::Rejected { ref unproved, .. } if !unproved.is_empty()),
        "without Identity ensures, forwarded requirements must fail: {refused:?}"
    );
}
