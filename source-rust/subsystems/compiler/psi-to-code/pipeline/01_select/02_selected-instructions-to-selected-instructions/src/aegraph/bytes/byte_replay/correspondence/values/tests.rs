// Unit tests for `values::Algebra` interval bounds, shift-to-zero thresholds, and select masks.
use super::super::{Failure::Invalid, Premises, verify};
use super::{Algebra, Value};

// Minimized from two x86-64 visits. The register, immediate, obligation
// and token are retained, while the masked shift feeding the add disappears.
#[test]
fn zero_shift_preserves_the_exact_subject_only_under_a_sufficient_bound() {
    let digest = ["1"; 32].join(",");
    let addition = format!(
        "ExactAddI64Immediate{{immediate:Unsigned(48),obligation:ObligationId(1),accepted_fact:AcceptedObligationFactIdentity([{digest}])}}"
    );
    let before = format!(
        "0![]!!23~ShiftRightU64Immediate{{shift:12}}~11.0.Use,47.0.Def,~1~7~[]~[]~[RegisterUnitId(160)]~9,;\
         24~BitwiseAndI64Mask{{width:4}}~47.0.Use,48.0.Def,~2~5~[]~[]~[RegisterUnitId(160)]~9,;\
         25~{addition}~48.0.Use,64.0.Def,~1~4~[]~[]~[]~9,;!11,!"
    );
    let after = format!(
        "24~MaterializeI64{{value:Unsigned(0)}}~48.0.Def,~0~5~[]~[]~[]~9,;\
         25~{addition}~48.0.Use,64.0.Def,~0~4~[]~[]~[]~9,;"
    );
    let graph = "rewrite 16 9 0,0,-/,0 0,1 Const(0)~1@5;ShrUImm(_,12)~1@7,2|AddImm(_,48)~1@4,0;Const(48)~1@5|input~0@0";
    let check = |low, high, use_bound, placed: &str, payload| {
        let premises = Premises {
            exact_origins: vec![0],
            entries: vec![(11, low, high)],
            flags: Some("RegisterUnitId(160)"),
            ..Default::default()
        };
        verify(
            &format!("{before}{placed}"),
            3,
            payload,
            &premises,
            use_bound,
        )
    };
    assert_eq!(check(0, 4095, true, &after, graph), Ok([1, 1, 0, 0]));
    for (low, high, use_bound) in [(0, 4095, false), (0, 4096, true), (-1, 4095, true)] {
        assert_eq!(
            check(low, high, use_bound, &after, graph),
            Err(Invalid("proof origin or subjects differ"))
        );
    }
    for changed in [
        after.replace("Unsigned(0)", "Unsigned(1)"),
        after.replace("Unsigned(48)", "Unsigned(49)"),
        after.replace("ObligationId(1)", "ObligationId(2)"),
        after.replace("Identity([1,", "Identity([2,"),
    ] {
        assert!(check(0, 4095, true, &changed, graph).is_err());
    }
    assert!(check(0, 4095, true, &after, &graph.replace("_,12)", "_,11)")).is_err());
}

#[test]
fn logical_shift_zero_threshold_is_exact_for_all_legal_counts() {
    for count in 1..64 {
        let limit = 1i128 << count;
        let mut algebra = Algebra::default();
        let input = algebra.input(7);
        algebra.range(7, 0, limit - 1);
        assert_eq!(
            algebra.unary("logical", count, &input),
            Ok(Value::literal(0))
        );
        let larger = algebra.input(8);
        algebra.range(8, 0, limit);
        assert_ne!(
            algebra.unary("logical", count, &larger),
            Ok(Value::literal(0))
        );
    }
}

#[test]
fn xor_complements_only_with_all_bits_set() {
    let mut algebra = Algebra::default();
    let input = algebra.input(3);
    let complement = algebra
        .apply("Not(_)", std::slice::from_ref(&input))
        .unwrap();
    let ones = Value::literal(u64::MAX);
    let offset = algebra
        .apply("AddImm(_,1)", std::slice::from_ref(&input))
        .unwrap();
    let inverted = algebra
        .apply("Not(_)", std::slice::from_ref(&offset))
        .unwrap();
    assert_eq!(
        algebra.apply("Xor(_,_)", &[offset, ones.clone()]),
        Ok(inverted)
    );
    for arguments in [[input.clone(), ones.clone()], [ones, input.clone()]] {
        assert_eq!(
            algebra.apply("Xor(_,_)", &arguments),
            Ok(complement.clone())
        );
    }
    for bit in 0..64 {
        let changed = Value::literal(u64::MAX ^ (1 << bit));
        assert_ne!(
            algebra.apply("Xor(_,_)", &[changed, input.clone()]),
            Ok(complement.clone())
        );
    }
}

#[test]
fn bounded_shift_with_an_offset_proves_only_redundant_masks() {
    // ((input + 12) >> 2) fits in 26 bits exactly up to input = 2^28 - 13.
    let limit = 1i128 << 28;
    for (low, high, redundant) in [
        (0, limit - 13, true),
        (0, limit - 12, false),
        (-13, limit - 13, false),
        (0, i128::from(u64::MAX), false),
    ] {
        let mut algebra = Algebra::default();
        let input = algebra.input(7);
        algebra.range(7, low, high);
        let sum = algebra.apply("AddImm(_,12)", &[input]).unwrap();
        let shifted = algebra.unary("logical", 2, &sum).unwrap();
        let masked = algebra.unary("mask", 26, &shifted).unwrap();
        assert_eq!(shifted == masked, redundant);
    }
}

#[test]
fn both_select_arms_must_fit_the_unsigned_result() {
    for width in [8, 16, 32] {
        let limit = 1i128 << width;
        for (low, high, fits) in [(0, limit - 1, true), (0, limit, false), (-1, 1, false)] {
            let mut algebra = Algebra::default();
            let input = algebra.input(1);
            algebra.range(1, low, high);
            for arms in [
                [input.clone(), Value::literal(1)],
                [Value::literal(1), input.clone()],
            ] {
                let selected = algebra.apply("SelectI64{condition:Equal}", &arms).unwrap();
                assert_eq!(
                    algebra.unary("mask", width, &selected).unwrap() == selected,
                    fits
                );
            }
        }
    }
}

#[test]
fn removing_a_select_extension_preserves_flags_condition_and_arm_order() {
    let premises = Premises {
        literals: vec![(1, 0, 1), (2, 1, 2)],
        flags: Some("RegisterUnitId(97)"),
        ..Default::default()
    };
    let witness = concat!(
        "0![RegisterUnitId(97)]!1=0,2=1,!",
        "0~SelectI64{condition:NotEqual}~1.0.Use,2.0.Use,3.0.Def,~1~4~[RegisterUnitId(97)]~[]~[]~;",
        "1~ZeroExtendU32~3.0.Use,4.0.Def,~1~4~[]~[]~[]~;!1,2,!",
        "1~SelectI64{condition:NotEqual}~1.0.Use,2.0.Use,4.0.Def,~0~4~[RegisterUnitId(97)]~[]~[]~;"
    );
    let graph = "rewrite 8 4 0,1,1/,0,0 0 Select{transform:None,cond:NotEqual,true_val:_,false_val:_}~1@4,1,2|Const(0)~1@4;input~0@0|Const(1)~1@4;input~0@0";
    let replay = |text: &str, proposal: &str| verify(text, 2, proposal, &premises, false);
    assert_eq!(replay(witness, graph), Ok([0; 4]));
    for changed in [
        witness.replace(
            "1~SelectI64{condition:NotEqual}",
            "1~SelectI64{condition:Equal}",
        ),
        witness.replace("1.0.Use,2.0.Use,4.", "2.0.Use,1.0.Use,4."),
        witness.replace("~0~4~[RegisterUnitId(97)]", "~0~4~[]"),
    ] {
        assert!(replay(&changed, graph).is_err());
    }
    assert!(replay(witness, &graph.replace("~1@4,1,2", "~1@4,2,1")).is_err());
    assert!(replay(witness, &graph.replace("Const(1)", "Const(0)")).is_err());
}
