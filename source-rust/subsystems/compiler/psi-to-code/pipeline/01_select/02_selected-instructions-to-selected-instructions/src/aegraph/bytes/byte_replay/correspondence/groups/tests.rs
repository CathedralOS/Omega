// Unit tests for shared-literal group correspondence, placement rules, and target pricing.
use super::super::{Premises, verify};

const ARM: &str = "RegisterUnitId(97)";
const SELECT: &str = concat!(
    "0![RegisterUnitId(97)]!1=1,2=0,3=1,!",
    "11~SelectI64{condition:Equal}~1.0.Use,2.0.Use,4.0.Def,~1~4~[RegisterUnitId(97)]~[]~[]~;",
    "12~ZeroExtendU8~3.0.Use,5.0.Def,~1~4~[]~[]~[]~7,v1,;",
    "13~CopyI64~5.0.Use,6.0.Def,~1~4~[]~[]~[]~;",
    "14~CopyI64~4.0.Use,7.0.Def,~1~4~[]~[]~[]~;!1,3,2,!",
    "14~SelectI64{condition:Equal}~3.0.Use,2.0.Use,7.0.Def,~0~4~[RegisterUnitId(97)]~[]~[]~7,v1,;",
    "13~MaterializeI64{value:Unsigned(1)}~6.0.Def,~0~4~[]~[]~[]~;"
);
const SELECT_PLAN: &str = concat!(
    "rewrite 16 8 1,0,1/,0,0,0 0,1 Const(1)~1@4;input~0@0;input~0@0|",
    "Select{transform:None,cond:Equal,true_val:_,false_val:_}~1@4,0,2|Const(0)~1@4;input~0@0"
);

#[test]
fn tied_extension_source_has_one_permitted_realization() {
    let mut premises = Premises {
        flags: Some(ARM),
        literals: vec![(1, 1, 1), (2, 0, 2), (3, 1, 3)],
        ..Default::default()
    };
    let check = |text: &str, plan: &str| verify(text, 4, plan, &premises, false);
    assert_eq!(check(SELECT, SELECT_PLAN), Ok([0; 4]));
    for mutation in [
        SELECT.replace("!1,3,2,!", "!3,1,2,!"),
        SELECT.replace("~3.0.Use,2.0.Use", "~1.0.Use,2.0.Use"),
        SELECT.replace("Unsigned(1)", "Unsigned(0)"),
        SELECT.replace(
            "14~SelectI64{condition:Equal}",
            "14~SelectI64{condition:NotEqual}",
        ),
        SELECT.replace("~7,v1,;13~Materialize", "~7,;13~Materialize"),
        SELECT.replace("~0~4~[RegisterUnitId(97)]", "~0~4~[]"),
    ] {
        assert_ne!(mutation, SELECT);
        assert!(check(&mutation, SELECT_PLAN).is_err());
    }
    for mutation in [
        SELECT_PLAN.replace("1,0,1/", "2,0,1/"),
        SELECT_PLAN.replace("0,0,0 ", "0,1,0 "),
        SELECT_PLAN.replace(" 0,1 Const", " 1,0 Const"),
        SELECT_PLAN.replace("@4,0,2", "@4,2,0"),
        SELECT_PLAN.replace("~1@4,0,2", "~1@5,0,2"),
        SELECT_PLAN.replace("Const(1)~1@4;", ""),
    ] {
        assert_ne!(mutation, SELECT_PLAN);
        assert!(check(SELECT, &mutation).is_err());
    }
    premises.literals.pop();
    premises.entries.push((3, 1, 1));
    assert!(verify(SELECT, 4, SELECT_PLAN, &premises, false).is_err());
    assert!(verify(SELECT, 4, SELECT_PLAN, &premises, true).is_err());
}

#[test]
fn copy_roots_require_the_last_live_input_and_first_output() {
    let witness = concat!(
        "0![]!3=1,!",
        "1~MaterializeI64{value:Unsigned(1)}~3.0.Def,~2~5~[]~[]~[]~;",
        "2~CopyI64~1.0.Use,4.0.Def,~1~3~[]~[]~[]~;",
        "3~CopyI64~2.0.Use,5.0.Def,~1~3~[]~[]~[]~;!1,2,!",
        "1~CopyI64~2.0.Use,3.0.Def,~0~3~[]~[]~[]~;",
        "2~CopyI64~3.0.Use,4.0.Def,~0~3~[]~[]~[]~;",
        "3~CopyI64~3.0.Use,5.0.Def,~0~3~[]~[]~[]~;"
    );
    let plan = "rewrite 11 9 1/,1,2 0,0,0 Const(1)~1@5;input~0@0;input~0@0";
    let premises = Premises {
        flags: Some("RegisterUnitId(160)"),
        literals: vec![(1, 1, 11), (2, 1, 22)],
        ..Default::default()
    };
    let check = |text: &str, plan: &str| verify(text, 3, plan, &premises, false);
    assert_eq!(check(witness, plan), Ok([0; 4]));
    assert!(
        check(
            &witness.replace("!1,2,!", "!2,1,!"),
            &plan.replace("/,1,2", "/,2,1")
        )
        .is_err()
    );
    assert!(check(&witness.replace("~2.0.Use,3.", "~1.0.Use,3."), plan).is_err());
    assert!(check(&witness.replace("~3.0.Use,5.", "~4.0.Use,5."), plan).is_err());
    assert!(
        check(
            &witness.replace("~0~3~", "~0~2~"),
            &plan.replace("11 9", "11 6")
        )
        .is_err()
    );
}

#[test]
fn kept_exact_result_preserves_token_counts_and_every_action() {
    let witness = concat!(
        "0![]!!",
        "1~ExactSubtractI64Immediate{immediate:Unsigned(1),obligation:ObligationId(3),",
        "accepted_fact:AcceptedObligationFactIdentity([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,",
        "16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])}~1.0.Use,4.0.Def,~1~4~[]~[]~[]~;",
        "2~CopyI64~2.0.Use,5.0.Def,~1~4~[]~[]~[]~;",
        "3~CopyI64~3.0.Use,6.0.Def,~1~4~[]~[]~[]~;!2,3,1,!="
    );
    let plan = concat!(
        "keep 12 12 2,1,0/,1,2,0 0,1,1 AddImm(_,-1)~1@4,2;Sub(_,_)~1@4,2,1;SubImm(_,1)~1@4,2|",
        "Const(1)~1@4;input~0@0;input~0@0|input~0@0"
    );
    let premises = Premises {
        flags: Some(ARM),
        literals: vec![(2, 1, 10), (3, 1, 11)],
        ..Default::default()
    };
    let check = |text: &str, plan: &str| verify(text, 3, plan, &premises, false);
    assert_eq!(check(witness, plan), Ok([1, 1, 0, 0]));
    assert!(
        check(
            witness,
            &plan
                .replace("Sub(_,_)~1@4,2,1;", "")
                .replace("2,1,0/", "1,1,0/")
        )
        .is_err()
    );
    assert!(check(witness, &plan.replace("AddImm(_,-1)", "AddImm(_,1)")).is_err());
    assert!(check(witness, &plan.replace("SubImm(_,1)~1@4", "SubImm(_,1)~1@5")).is_err());
    assert!(
        check(
            &witness.replace("!2,3,1,!", "!3,2,1,!"),
            &plan.replace("/,1,2,0", "/,2,1,0")
        )
        .is_err()
    );
}

// Two derived zeros and a directly known zero. The directly known
// leaf joins the class after its first input but before its second.
#[test]
fn masked_select_checks_every_zero_leaf_and_output() {
    let witness = concat!(
        "0![RegisterUnitId(97)]!3=0,3=0,!",
        "1~SelectI64{condition:NotEqual}~1.0.Use,2.0.Use,4.0.Def,~1~4~[RegisterUnitId(97)]~[]~[]~;",
        "2~BitwiseAndI64Mask{width:52}~3.0.Use,5.0.Def,~1~4~[]~[]~[]~;",
        "3~BitwiseAndI64Mask{width:23}~3.0.Use,6.0.Def,~1~4~[]~[]~[]~;",
        "4~SelectI64{condition:NotEqual}~5.0.Use,6.0.Use,7.0.Def,~1~4~[RegisterUnitId(97)]~[]~[]~;!1,3,2,!",
        "1~CopyI64~3.0.Use,4.0.Def,~0~4~[]~[]~[]~;",
        "4~CopyI64~4.0.Use,7.0.Def,~0~4~[]~[]~[]~;"
    );
    let plan = "rewrite 16 8 1/,0,1,0 0,0 Const(0)~1@4;input~0@0;input~0@0;input~0@0";
    let mut premises = Premises {
        flags: Some(ARM),
        literals: vec![(1, 0, 1), (2, 0, 2), (3, 0, 3)],
        ..Default::default()
    };
    let check = |text: &str, plan: &str| verify(text, 4, plan, &premises, false);
    assert_eq!(check(witness, plan), Ok([0; 4]));
    assert!(
        check(
            &witness.replace("!1,3,2,!", "!1,2,3,!"),
            &plan.replace("/,0,1,0", "/,0,0,1")
        )
        .is_err()
    );
    assert!(check(&witness.replace("~3.0.Use,4.", "~2.0.Use,4."), plan).is_err());
    assert!(check(&witness.replace("~4.0.Use,7.", "~1.0.Use,7."), plan).is_err());
    assert!(check(&witness.replace("width:52", "width:64"), plan).is_err());
    premises.literals[0].1 = 1;
    assert!(verify(witness, 4, plan, &premises, false).is_err());
}

#[test]
fn live_flags_cannot_cross_a_subtraction_on_either_side_of_a_select() {
    let flags = "RegisterUnitId(160)";
    let live = "[RegisterUnitId(160)]";
    let subtract = "1~ExactSubtractI64{obligation:ObligationId(1),accepted_fact:AcceptedObligationFactIdentity([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])}~1.0.Use,2.0.Use,3.0.Def,~1~6~[]~[]~[RegisterUnitId(160)]~;";
    let select =
        "2~SelectI64{condition:Equal}~1.0.Use,2.0.Use,4.0.Def,~1~7~[RegisterUnitId(160)]~[]~[]~;";
    let parse =
        |text: &'static str, units: &str| super::rows(text, "0", units, Some(flags)).is_ok();
    assert!(parse(subtract, "[]"));
    assert!(parse(select, live));
    assert!(!parse(select, "[]"));
    for sequence in [format!("{subtract}{select}"), format!("{select}{subtract}")] {
        assert!(super::rows(&sequence, "0", live, Some(flags)).is_err());
        // Removing the clobber from the observation cannot make the
        // byte-priced operation flag-neutral.
        let forged = sequence.replace("~[]~[]~[RegisterUnitId(160)]~", "~[]~[]~[]~");
        let rows = super::rows(&forged, "0", live, Some(flags)).unwrap();
        let inputs = vec![(1, super::Word::Input(1)), (2, super::Word::Input(2))];
        assert!(
            super::Terms::default()
                .evaluate(super::Target { x86: true }, &inputs, &rows, &forged)
                .is_err()
        );
    }
}

#[test]
fn sign_extended_literal_requires_seven_bytes_in_both_prices() {
    let witness = concat!(
        "0![]!3=18446744073709551615,!",
        "1~MaterializeI64{value:Unsigned(18446744073709551615)}~3.0.Def,~1~7~[]~[]~[]~;",
        "2~CopyI64~1.0.Use,4.0.Def,~1~3~[]~[]~[]~;",
        "3~CopyI64~2.0.Use,5.0.Def,~1~3~[]~[]~[]~;!1,2,!",
        "1~CopyI64~2.0.Use,3.0.Def,~0~3~[]~[]~[]~;",
        "2~CopyI64~3.0.Use,4.0.Def,~0~3~[]~[]~[]~;",
        "3~CopyI64~3.0.Use,5.0.Def,~0~3~[]~[]~[]~;"
    );
    let plan = "rewrite 13 9 1/,1,2 0,0,0 Const(18446744073709551615)~1@7;input~0@0;input~0@0";
    let premises = Premises {
        flags: Some("RegisterUnitId(160)"),
        literals: vec![(1, u64::MAX, 11), (2, u64::MAX, 22)],
        ..Default::default()
    };
    let check = |text: &str, plan: &str| verify(text, 3, plan, &premises, false);
    assert_eq!(check(witness, plan), Ok([0; 4]));
    assert!(check(witness, &plan.replace("@7", "@10")).is_err());
    assert!(
        check(
            &witness.replace("~7~", "~10~"),
            &plan.replace("13 9", "16 9").replace("@7", "@10")
        )
        .is_err()
    );
}

#[test]
fn unselected_register_add_requires_the_distinct_low_register_lea_price() {
    let witness = concat!(
        "0![]!!",
        "1~ExactAddI64Immediate{immediate:Unsigned(1),obligation:ObligationId(3),",
        "accepted_fact:AcceptedObligationFactIdentity([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,",
        "16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])}~1.0.Use,4.0.Def,~1~4~[]~[]~[]~;",
        "2~CopyI64~2.0.Use,5.0.Def,~1~3~[]~[]~[]~;",
        "3~CopyI64~3.0.Use,6.0.Def,~1~3~[]~[]~[]~;!2,3,1,!="
    );
    let plan = concat!(
        "keep 10 10 1,1,0/,1,2,0 0,1,1 Add(_,_)~1@4,2,1;AddImm(_,1)~1@4,2|",
        "Const(1)~1@5;input~0@0;input~0@0|input~0@0"
    );
    let premises = Premises {
        flags: Some("RegisterUnitId(160)"),
        literals: vec![(2, 1, 10), (3, 1, 11)],
        ..Default::default()
    };
    // LEA RDX,[RAX+RCX] encodes as 48 8D 14 08 (REX.W, opcode, ModRM, SIB).
    let check = |plan: &str| verify(witness, 3, plan, &premises, false);
    assert_eq!(check(plan), Ok([1, 1, 0, 0]));
    assert!(check(&plan.replace("Add(_,_)~1@4", "Add(_,_)~1@3")).is_err());
    assert!(
        check(
            &plan
                .replace("Add(_,_)~1@4,2,1;", "")
                .replace("1,1,0/", "0,1,0/")
        )
        .is_err()
    );
}
