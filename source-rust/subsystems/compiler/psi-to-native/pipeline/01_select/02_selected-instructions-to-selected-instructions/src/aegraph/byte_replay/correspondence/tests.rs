use super::{Failure::Invalid, check};
use crate::aegraph::byte_site_replay::Coverage;

const ZERO: &str = "3![]!!0~MaterializeI64{value:Unsigned(0)}~7.3.Def,~1~5~[]~[]~[]~;!!=";
const KEEP: &str = "keep 5 5 0/ 0 Const(0)~1@5";
const SUBTRACT: &str = "3![]!!0~WrappingSubtractI64~1.3.Use,2.3.Use,7.3.Def,~1~6~[]~[]~[]~;!1,2,!=";
const GRAPH: &str = "keep 6 6 0,0,0/,0,0 0 Sub(_,_)~1@6,1,2|input~0@0|input~0@0";

#[test]
fn logical_shift_clears_high_bits_but_preserves_the_low_sign_bit() {
    let mut algebra = super::Algebra::default();
    let input = algebra.input(1);
    let shifted = algebra.apply("ShrUImm(_,32)", &[input]).unwrap();
    let extend = |algebra: &mut super::Algebra, name| {
        algebra.apply(name, std::slice::from_ref(&shifted)).unwrap()
    };
    assert_eq!(shifted, extend(&mut algebra, "Zext(_,32)"));
    assert_ne!(shifted, extend(&mut algebra, "Sext(_,32)"));
    assert_ne!(shifted, extend(&mut algebra, "Zext(_,16)"));
}

#[test]
fn known_equal_external_literals_do_not_authorize_substitution() {
    let premises = super::Premises {
        literals: vec![(1, 7), (2, 7)],
        ..Default::default()
    };
    let witness = SUBTRACT.replace("!!", "!1=7,2=7,!");
    let verify = |witness: &str, graph: &str| super::verify(witness, 1, graph, &premises, false);
    assert!(verify(&witness, GRAPH).is_ok());
    assert!(verify(&witness.replace("!1,2,!", "!2,1,!"), GRAPH).is_err());
    let changed = witness.replace(
        "!=",
        "!0~WrappingSubtractI64~2.3.Use,2.3.Use,7.3.Def,~0~6~[]~[]~[]~;",
    );
    assert!(verify(&changed, &GRAPH.replace("keep", "rewrite")).is_err());
}

#[test]
fn a_shift_needs_a_proved_entry_range_to_remove_an_extension() {
    let witness = "3![]!!1~ShiftLeftI64Immediate{shift:8}~0.3.Use,1.3.Def,~1~7~[]~[]~[]~;2~ZeroExtendU16~1.3.Use,2.3.Def,~1~3~[]~[]~[]~;!0,!2~ShiftLeftI64Immediate{shift:8}~0.3.Use,2.3.Def,~0~7~[]~[]~[]~;";
    let graph = "rewrite 10 7 0,0/,0 0 ShlImm(_,8)~1@7,1|input~0@0";
    let mut premises = super::Premises::default();
    premises.entries.push((0, 0, 255));
    assert!(super::verify(witness, 2, graph, &premises, false).is_err());
    assert!(super::verify(witness, 2, graph, &premises, true).is_ok());
    premises.entries[0].2 = 256;
    assert!(super::verify(witness, 2, graph, &premises, true).is_err());
}

#[test]
fn compare_the_flags_predicate_and_both_select_inputs() {
    let witness = "3![RegisterUnitId(96)]!!1~SelectI64{condition:Equal}~0.3.Use,1.3.Use,2.3.Def,~1~7~[RegisterUnitId(96)]~[]~[]~;!0,1,!=";
    let graph = "keep 7 7 0,0,0/,0,0 0 Select{transform:None,cond:Equal,true_val:_,false_val:_}~2@7,1,2|input~0@0|input~0@0";
    let premises = super::Premises {
        flags: Some("RegisterUnitId(96)"),
        ..Default::default()
    };
    let verify = |witness: &str, graph: &str| super::verify(witness, 1, graph, &premises, false);
    assert!(verify(witness, graph).is_ok());
    assert!(verify(&witness.replace("96", "97"), graph).is_err());
    assert!(verify(witness, &graph.replace("Equal", "NotEqual")).is_err());
    assert!(verify(witness, &graph.replace("@7,1,2", "@7,2,1")).is_err());
}

#[test]
fn exact_proofs_require_the_same_token_and_subjects() {
    let digest = [7u8; 32].map(|byte| byte.to_string()).join(",");
    let name = format!(
        "ExactAddI64{{obligation:ObligationId(1),accepted_fact:AcceptedObligationFactIdentity([{digest}])}}"
    );
    let row = format!("0~{name}~1.3.Use,2.3.Use,7.3.Def,~1~6~[]~[]~[]~o1,;");
    let graph = GRAPH.replace("keep", "rewrite").replace("Sub", "Add");
    let verify =
        |retained: &str| super::check_evidence(&format!("3![]!!{row}!1,2,!{retained}"), 1, &graph);
    assert_eq!(verify(&row), Ok([1, 1, 0]));
    assert_eq!(
        verify(&row.replace("1.3.Use,2.3.Use", "2.3.Use,1.3.Use")),
        Ok([1, 1, 1])
    );
    for altered in [
        row.replacen("[7", "[8", 1),
        row.replace("2.3.Use", "1.3.Use"),
    ] {
        assert_eq!(
            verify(&altered),
            Err(Invalid("proof token or subjects differ"))
        );
    }
    assert_eq!(verify(&row.replace(&name, "WrappingAddI64")), Ok([1, 0, 0]));
}

#[test]
fn inventory_rejects_a_wrong_operand_operation_use_or_scratch_destination() {
    let registers = "0~3~u64~ActivationOwner~None~None~;1~3~u64~ActivationOwner~None~None~;2~3~u64~ActivationOwner~None~None~;";
    let witness = "3![]!!1~CopyI64~0.3.Use,1.3.Def,~1~3~[]~[]~[]~9,;!0,!1~CopyI64~0.3.Use,1.3.Def,~0~3~[]~[]~[]~9,;";
    let read = |witness: &str| {
        let mut coverage = Coverage::default();
        coverage.read(&format!(
            "DAGPASS2 1 X86_64 7 p1.9,t2, {registers}!CopyI64~0,~1,~;~~~;!u1,"
        ));
        coverage.read(&format!(
            "DAGBYTES4 X86_64 1 0 0 1 {witness} rewrite 3 3 0/,0 0 input~0@0"
        ));
        assert_eq!(coverage.correspondence, [1, 0]);
    };
    read(witness);
    for changed in [
        witness.replace("0.3.Use", "2.3.Use"),
        witness.replace("~9,", "~8,"),
        witness.replace("~0~3~[]~[]~[]~9,", "~0~3~[]~[]~[]~10,"),
        witness.replace("~1~3", "~0~3"),
        witness
            .replace(
                "!1~Copy",
                "!3~CopyI64~0.3.Use,2.3.Def,~0~3~[]~[]~[]~;1~Copy",
            )
            .replace("~0~3~[]~[]~[]~;", "~0~0~[]~[]~[]~;"),
    ] {
        assert!(std::panic::catch_unwind(|| read(&changed)).is_err());
    }
}

#[test]
fn same_five_bytes_different_constant() {
    assert_eq!(check(ZERO, 1, KEEP), Ok(()));
    assert_eq!(
        check(ZERO, 1, &KEEP.replace("Const(0)", "Const(1)")),
        Err(Invalid("graph output differs"))
    );
    let changed = ZERO.replace(
        '=',
        "1~MaterializeI64{value:Signed(1)}~7.3.Def,~0~5~[]~[]~[]~;",
    );
    assert_eq!(
        check(&changed, 1, &KEEP.replace("keep", "rewrite")),
        Err(Invalid("retained output differs"))
    );
}

#[test]
#[should_panic(expected = "graph output differs")]
fn second_occurrence_of_same_graph_has_wrong_input() {
    let mut coverage = Coverage::default();
    for (serial, bits) in [(4, 0), (5, 1)] {
        coverage.read(&format!("DAGPASS2 {serial} X86_64 7 t1,t2,p0,t3, 0~3~u64~ActivationOwner~None~None;!~~~;~~~;MaterializeI64{{value:Unsigned({bits})}}~~0,~;~0,~~;!"));
        let original = ZERO
            .replace("7.3.Def", "0.3.Def")
            .replace("Unsigned(0)", &format!("Unsigned({bits})"));
        coverage.read(&format!(
            "DAGBYTES4 X86_64 {serial} 2 0 1 {original} {KEEP}"
        ));
    }
}

#[test]
fn semantically_equal_virtual_copies_can_destroy_a_live_physical_input() {
    let first = "1~CopyI64~0.3.Use,7.3.Def,~1~3~[]~[]~[]~;";
    let second = "2~CopyI64~1.3.Use,8.3.Def,~1~3~[]~[]~[]~;";
    let graph = "rewrite 6 6 0,0/,0,1 0,1 input~0@0|input~0@0";
    let witness = format!("3![]!!{first}{second}!0,1,!");
    assert_eq!(
        check(&format!("{witness}{first}{second}"), 2, graph),
        Ok(())
    );
    assert_eq!(
        check(&format!("{witness}{second}{first}"), 2, graph),
        Err(Invalid("overlapping output precedes last input read"))
    );
}

#[test]
fn ordered_operands_lifetimes_and_retained_cost_are_independent() {
    assert_eq!(check(SUBTRACT, 1, GRAPH), Ok(()));
    for (from, to) in [
        ("@6,1,2", "@6,2,1"),
        ("@6,1,2", "@6,1,1"),
        ("Sub", "Add"),
        ("0/,0,0", "0/,1,0"),
        ("keep 6 6", "keep 7 7"),
        ("@6,1,2", "@6,1,2;Add(_,_)~1@6,1,2"),
    ] {
        assert!(
            matches!(
                check(SUBTRACT, 1, &GRAPH.replace(from, to)),
                Err(Invalid(_))
            ),
            "{from} -> {to}"
        );
    }
    for leaves in ["1,1,", "2,1,", "1,3,", "1,", "1,2,2,"] {
        assert!(matches!(
            check(&SUBTRACT.replace("1,2,", leaves), 1, GRAPH),
            Err(Invalid(_))
        ));
    }
}

#[test]
fn output_positions_and_copy_aliases_survive_folding() {
    let witness = "3![]!!0~CopyI64~1.3.Use,7.3.Def,~2~3~[]~[]~[]~;1~CopyI64~7.3.Use,8.3.Def,~1~3~[]~[]~[]~;2~CopyI64~2.3.Use,9.3.Def,~1~3~[]~[]~[]~;!1,2,!=";
    let graph = "keep 9 9 0,0/,0,2 0,0,1 input~0@0|input~0@0";
    assert_eq!(check(witness, 3, graph), Ok(()));
    assert_eq!(
        check(witness, 3, &graph.replace("0,0,1", "1,0,0")),
        Err(Invalid("graph output differs"))
    );
    let dead = ZERO.replace("~1~", "~0~").replace('=', "");
    assert_eq!(check(&dead, 1, "rewrite 5 0 empty/ empty"), Ok(()));
}

#[test]
fn rewritten_wrapping_product_matches_shift_for_every_word() {
    let witness = "3![]!!0~WrappingMultiplyI64Immediate{immediate:8}~1.3.Use,7.3.Def,~1~7~[]~[]~[]~;!1,!1~ShiftLeftI64Immediate{shift:3}~1.3.Use,7.3.Def,~0~7~[]~[]~[]~;";
    let graph = "rewrite 7 7 0,0/,0 0 ShlImm(_,3)~1@7,1;MulImm(_,8)~3@7,1|input~0@0";
    assert_eq!(check(witness, 1, graph), Ok(()));
    assert_eq!(
        check(witness, 1, &graph.replace("_,8", "_,9")),
        Err(Invalid("alternative differs"))
    );
}
