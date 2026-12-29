// Unit tests covering scalar and packed correspondence, exact proof token tracking,
// carrier-bound narrowing, and transfer/select verification in `correspondence`.
use super::{Failure::Invalid, check};
use crate::aegraph::byte_site_replay::Coverage;

const ZERO: &str = "3![]!!0~MaterializeI64{value:Unsigned(0)}~7.3.Def,~1~5~[]~[]~[]~;!!=";
const KEEP: &str = "keep 5 5 0/ 0 Const(0)~1@5";
const SUBTRACT: &str =
    "3![]!!0~WrappingSubtractI64~1.3.Use,2.3.Use,7.3.Def,~1~6~[]~[]~[RegisterUnitId(160)]~;!1,2,!=";
const GRAPH: &str = "keep 6 6 0,0,0/,0,0 0 Sub(_,_)~1@6,1,2|input~0@0|input~0@0";

#[test]
fn right_shift_equivalence_needs_a_clear_carrier_sign_bit() {
    let limit = i128::from(i64::MAX);
    for (bounds, equivalent) in [
        (None, false),
        (Some((0, limit)), true),
        (Some((0, limit + 1)), false),
        (Some((-1, limit)), false),
        (Some((0, (1 << 31) - 1)), true),
    ] {
        for count in 1..64 {
            let mut algebra = super::Algebra::default();
            let input = algebra.input(138);
            if let Some((low, high)) = bounds {
                algebra.range(138, low, high);
            }
            let arguments = std::slice::from_ref(&input);
            let signed = algebra
                .apply(
                    &format!("ShiftRightI64Immediate{{shift:{count}}}"),
                    arguments,
                )
                .unwrap();
            let logical = algebra
                .apply(&format!("ShrUImm(_,{count})"), arguments)
                .unwrap();
            assert_eq!(signed == logical, equivalent, "{bounds:?} >> {count}");
        }
    }
}

#[test]
fn extension_proofs_respect_both_endpoints_and_opaque_carriers() {
    let mut algebra = super::Algebra::default();
    let input = algebra.input(1);
    let unary = |algebra: &mut super::Algebra, name: &str, value: &super::Value| {
        algebra.apply(name, std::slice::from_ref(value)).unwrap()
    };
    let masked = unary(&mut algebra, "AndMask(_,3)", &input);
    for offset in [-1, 0, 2, 8, 9, 24, 25] {
        let sum = unary(&mut algebra, &format!("AddImm(_,{offset})"), &masked);
        for width in 3..=6 {
            let narrow = unary(&mut algebra, &format!("AndMask(_,{width})"), &sum);
            assert_eq!(narrow == sum, offset >= 0 && offset + 7 < 1 << width);
        }
    }
    let byte = unary(&mut algebra, "Zext(_,8)", &input);
    for scale in [256, 257, 258] {
        let product = unary(&mut algebra, &format!("MulImm(_,{scale})"), &byte);
        assert_eq!(
            unary(&mut algebra, "Zext(_,16)", &product) == product,
            scale <= 257
        );
    }
    for count in [55, 56, 63] {
        let signed = unary(&mut algebra, &format!("ShrSImm(_,{count})"), &input);
        assert_eq!(
            unary(&mut algebra, "Sext(_,8)", &signed) == signed,
            count >= 56
        );
        assert_ne!(unary(&mut algebra, "Zext(_,8)", &signed), signed);
    }
    let shifted = unary(&mut algebra, "ShrUImm(_,24)", &input);
    assert_ne!(unary(&mut algebra, "Zext(_,8)", &shifted), shifted);
    algebra.range(1, 0, i128::from(u32::MAX));
    assert_eq!(unary(&mut algebra, "Zext(_,8)", &shifted), shifted);
}

#[test]
fn a_unique_mask_producer_bounds_the_carrier_across_regions() {
    let registers = (0..3)
        .map(|index| format!("{index}~3~u64~ActivationOwner~None~None~;"))
        .collect::<String>();
    let read = |producer: &str, edges: &str| {
        let mut coverage = Coverage::default();
        coverage.read(&format!(
            "DAGPASS2 1 X86_64 7 b0,p1,t2, {registers}!{producer}~0,~1,~;BitwiseAndI64Mask{{width:8}}~1,~2,~;~~~;!u2,{edges}"
        ));
        coverage.read(
            "DAGBYTES5 X86_64 1 0 1 1 - 3![]!!1~BitwiseAndI64Mask{width:8}~1.3.Use,2.3.Def,~1~5~[]~[]~[]~;!1,!= keep 5 5 0/,0 0 input~0@0",
        );
        assert_eq!(coverage.correspondence, [1, 0]);
    };
    read("BitwiseAndI64Mask{width:2}", "");
    read("ZeroExtendU8", "");
    for (producer, edges) in [
        ("BitwiseAndI64Mask{width:9}", ""),
        ("BitwiseAndI64Mask{width:0}", ""),
        ("BitwiseAndI64Mask{width:64}", ""),
        ("ZeroExtendU8", "d1,"),
        ("SignExtendI8", ""),
        ("CopyI64", ""),
    ] {
        assert!(std::panic::catch_unwind(|| read(producer, edges)).is_err());
    }
}

#[test]
fn an_explicit_mask_needs_no_bound_on_its_parent() {
    let registers = (0..5)
        .map(|index| format!("{index}~3~u64~ActivationOwner~None~None~;"))
        .collect::<String>();
    let read = |producer: &str, combine: &str, sources: &str, edges: &str| {
        let mut coverage = Coverage::default();
        coverage.read(&format!(
            "DAGPASS2 1 X86_64 7 b0,b1,p2,t3,b4,t5, {registers}!{producer}~0,~1,~;{combine}~{sources}~2,~;BitwiseAndI64Mask{{width:8}}~2,~3,~;~~~;CopyI64~4,~0,~;~~~;!u3,{edges}"
        ));
        coverage.read(
            "DAGBYTES5 X86_64 1 0 2 1 - 3![]!!2~BitwiseAndI64Mask{width:8}~2.3.Use,3.3.Def,~1~5~[]~[]~[]~;!2,!= keep 5 5 0/,0 0 input~0@0",
        );
        assert_eq!(coverage.correspondence, [1, 0]);
    };
    read("ZeroExtendU8", "CopyI64", "1,", "");
    read("BitwiseAndI64Mask{width:8}", "BitwiseAndI64", "1,0,", "");
    read("ZeroExtendU8", "BitwiseAndI64", "0,1,", "");
    for (producer, combine, sources, edges) in [
        ("ZeroExtendU16", "BitwiseAndI64", "1,0,", ""),
        ("SignExtendI8", "BitwiseAndI64", "0,1,", ""),
        ("ZeroExtendU8", "BitwiseOrI64", "1,0,", ""),
        ("ZeroExtendU8", "BitwiseAndI64", "1,0,", "d1,"),
        ("ZeroExtendU8", "BitwiseAndI64", "1,0,", "d2,"),
        ("ZeroExtendU8", "BitwiseAndI64", "1,", ""),
    ] {
        assert!(std::panic::catch_unwind(|| read(producer, combine, sources, edges)).is_err());
    }
}

#[test]
fn a_failed_interval_proof_keeps_the_extension() {
    let mut algebra = super::Algebra::default();
    let input = algebra.input(1);
    algebra.range(1, -1, 255);
    let shifted = algebra
        .apply("ShrUImm(_,8)", std::slice::from_ref(&input))
        .unwrap();
    let narrowed = |algebra: &mut super::Algebra, value: &super::Value| {
        algebra
            .apply("Zext(_,8)", std::slice::from_ref(value))
            .unwrap()
    };
    assert_ne!(shifted, narrowed(&mut algebra, &shifted));
    let wide = algebra.input(2);
    algebra.range(2, 0, i128::from(u64::MAX));
    let product = algebra
        .apply("Mul(_,_)", &[wide.clone(), wide.clone()])
        .unwrap();
    assert_ne!(product, narrowed(&mut algebra, &product));
    let selected = algebra
        .apply("SelectI64{condition:Equal}", &[wide, input])
        .unwrap();
    assert_ne!(selected, narrowed(&mut algebra, &selected));
    let negative = super::Value::literal(u64::MAX);
    assert_eq!(
        super::Value::literal(255),
        narrowed(&mut algebra, &negative)
    );
}

#[test]
fn exact_masks_shifts_and_disjoint_lane_additions() {
    let mut algebra = super::Algebra::default();
    let input = algebra.input(1);
    let other = algebra.input(2);
    let unary = |algebra: &mut super::Algebra, name: &str, value: &super::Value| {
        algebra.apply(name, std::slice::from_ref(value)).unwrap()
    };
    let shifted = unary(&mut algebra, "ShrUImm(_,32)", &input);
    let high = unary(&mut algebra, "ShrUImm(_,24)", &shifted);
    assert_eq!(high, unary(&mut algebra, "ShrUImm(_,56)", &input));
    assert_ne!(high, unary(&mut algebra, "ShrUImm(_,55)", &input));
    assert_eq!(
        unary(&mut algebra, "ShrUImm(_,32)", &shifted),
        super::Value::literal(0)
    );
    let low = unary(&mut algebra, "Zext(_,8)", &input);
    for bits in [254, 255, 256, 511, u64::MAX] {
        let masked = algebra
            .apply("And(_,_)", &[input.clone(), super::Value::literal(bits)])
            .unwrap();
        assert_eq!(masked == low, bits == 255);
    }
    let carried = algebra
        .apply("Add(_,_)", &[low.clone(), low.clone()])
        .unwrap();
    for count in 2..64 {
        let upper = unary(&mut algebra, &format!("ShlImm(_,{count})"), &other);
        for (lower, width) in [(&low, 8), (&high, 8), (&carried, 9)] {
            let arguments = [lower.clone(), upper.clone()];
            let sum = algebra.apply("Add(_,_)", &arguments).unwrap();
            for name in ["Or(_,_)", "Xor(_,_)"] {
                assert_eq!(
                    algebra.apply(name, &arguments).unwrap() == sum,
                    count >= width
                );
            }
        }
    }
}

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
fn kept_zero_union_requires_original_identity_order_and_cutoffs() {
    let literal = "MaterializeI64{value:Unsigned(0)}";
    let observation = "DAGBYTES5 X86_64 1 0 2 2 - 0![]!0=0,1=0,!2~CopyI64~0.0.Use,2.0.Def,~1~3~[]~[]~[]~;3~CopyI64~1.0.Use,3.0.Def,~1~3~[]~[]~[]~;!0,1,!= keep 6 6 1/,0,1 0,0 Const(0)~1@5;input~0@0;input~0@0";
    let run = |second: &str, edges: &str, observed: &str| {
        let mut coverage = Coverage::default();
        let registers = (0..4)
            .map(|id| format!("{id}~0~u64~Scratch~None~None~;"))
            .collect::<String>();
        coverage.read(&format!(
            "DAGPASS2 1 X86_64 7 b0,b1,p2,p3,t4, {registers}!{literal}~~0,~;{second}~1,~;CopyI64~0,~2,~;CopyI64~1,~3,~;~~~;!u2,u3,{edges}"
        ));
        coverage.read(observed);
        assert_eq!(coverage.correspondence, [1, 0]);
    };
    let direct = format!("{literal}~");
    run(&direct, "", observation);
    let shifted = observation.replace("0=0,1=0,", "0=0,");
    run("ShiftRightU64Immediate{shift:1}~0,", "", &shifted);
    for changed in [
        observation.replace("!0,1,!", "!1,0,!").replace("/,0,1", "/,1,0"),
        observation.replace("!0,1,!", "!0,0,!"),
        observation.replace("/,0,1", "/,1,0"),
        observation.replace("Const(0)", "Const(1)"),
        observation.replace("3~CopyI64~1.", "3~CopyI64~0."),
        observation.replace("!= keep", "!2~CopyI64~1.0.Use,2.0.Def,~0~3~[]~[]~[]~;3~CopyI64~2.0.Use,3.0.Def,~0~3~[]~[]~[]~; rewrite"),
        observation.replace("!= keep", "!2~CopyI64~0.0.Use,2.0.Def,~0~3~[]~[]~[]~;3~CopyI64~0.0.Use,3.0.Def,~0~3~[]~[]~[]~; rewrite"),
    ] {
        assert!(std::panic::catch_unwind(|| run(&direct, "", &changed)).is_err());
    }
    for (operation, edges) in [
        ("ShiftRightU64Immediate{shift:1}~0,", "d1,"),
        ("ShiftRightU64Immediate{shift:64}~0,", ""),
        ("ShiftRightU64Immediate{shift:1}~1,", ""),
    ] {
        assert!(std::panic::catch_unwind(|| run(operation, edges, &shifted)).is_err());
    }
}

#[test]
fn known_equal_external_literals_do_not_authorize_substitution() {
    let premises = super::Premises {
        literals: vec![(1, 7, 1), (2, 7, 2)],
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
fn singleton_range_does_not_identify_an_unrelated_input() {
    for premises in [
        super::Premises {
            entries: vec![(1, -1, -1), (2, u64::MAX.into(), u64::MAX.into())],
            ..Default::default()
        },
        super::Premises {
            literals: vec![(1, u64::MAX, 1)],
            entries: vec![(2, -1, -1)],
            ..Default::default()
        },
    ] {
        let verify = |row| super::verify(row, 1, GRAPH, &premises, true);
        assert!(verify(SUBTRACT).is_ok());
        assert!(verify(&SUBTRACT.replace("!1,2,!", "!2,1,!")).is_err());
    }
}

#[test]
fn independently_check_small_literal_costs_and_effects() {
    let premises = super::Premises {
        flags: Some("RegisterUnitId(160)"),
        ..Default::default()
    };
    let witness = "0![RegisterUnitId(162)]!!77~MaterializeI64{value:Unsigned(0)}~67.0.Def,~1~5~[]~[]~[]~197,v182,;!!=";
    let check = |text: &str, plan: &str| super::verify(text, 1, plan, &premises, false);
    check(witness, KEEP).unwrap();
    assert!(
        check(
            &witness.replace("~[]~197,", "~[RegisterUnitId(160)]~197,"),
            KEEP
        )
        .is_err()
    );
    assert!(check(&witness.replace("~1~5~", "~1~6~"), &KEEP.replace('5', "6")).is_err());
    assert!(check(witness, &KEEP.replace("@5", "@99")).is_err());
    assert!(check(witness, &KEEP.replace("~1@", "~42@")).is_err());
}

#[test]
fn a_common_literal_cannot_erase_a_reachable_operand() {
    let premises = super::Premises {
        literals: vec![(1, 7, 0), (2, 7, 0)],
        flags: Some("RegisterUnitId(160)"),
        ..Default::default()
    };
    let graph = "keep 6 6 0,1/,0,0 0 Sub(_,_)~1@6,1,1|Const(7)~1@5;input~0@0;input~0@0";
    let check = |text: &str, plan: &str| super::verify(text, 1, plan, &premises, false);
    check(SUBTRACT, graph).unwrap();
    let shorter = "keep 6 6 0,1/,0 0 Sub(_,_)~1@6,1,1|Const(7)~1@5;input~0@0";
    assert!(check(&SUBTRACT.replace("!1,2,!", "!1,!"), shorter).is_err());
    assert!(check(&SUBTRACT.replace("!1,2,!", "!2,1,!"), graph).is_err());
    assert!(
        check(
            SUBTRACT,
            &graph.replace("1/,", "0/,").replace("Const(7)~1@5;", "")
        )
        .is_err()
    );
    assert!(check(SUBTRACT, &graph.replace("@5", "@99")).is_err());
    assert!(check(SUBTRACT, &graph.replace("input~0", "input~99")).is_err());
}

#[test]
fn copies_need_a_common_unique_literal_producer() {
    let registers = (0..=7)
        .map(|index| format!("{index}~3~u64~ActivationOwner~None~None~;"))
        .collect::<String>();
    let literal = "MaterializeI64{value:Unsigned(7)}";
    let read = |parent: usize, edges: &str, witness: &str| {
        let mut coverage = Coverage::default();
        coverage.read(&format!(
            "DAGPASS2 1 X86_64 7 b0,b1,b2,b3,p4,t5, {registers}!{literal}~~0,~;{literal}~~3,~;CopyI64~0,~1,~;CopyI64~{parent},~2,~;WrappingSubtractI64~1,2,~7,~;~~~;!u7,{edges}"
        ));
        coverage.read(&format!(
            "DAGBYTES5 X86_64 1 0 4 1 - {witness} keep 6 6 0,0/,0,0 0 Sub(_,_)~1@6,1,1|Const(7)~1@5;input~0@0;input~0@0"
        ));
        assert_eq!(coverage.correspondence, [1, 0]);
    };
    let witness = SUBTRACT.replacen("0~", "4~", 1);
    read(0, "", &witness);
    for (parent, edges, changed) in [
        (3, "", witness.clone()),
        (0, "d0,", witness.clone()),
        (0, "d2,", witness.clone()),
        (0, "", witness.replace("!1,2,!", "!1,1,!")),
        (0, "", witness.replace("1.3.Use", "2.3.Use")),
    ] {
        assert!(std::panic::catch_unwind(|| read(parent, edges, &changed)).is_err());
    }
}

#[test]
fn singleton_extensions_need_the_same_independent_operation() {
    let registers = (0..=7)
        .map(|index| format!("{index}~3~u64~ActivationOwner~None~None~;"))
        .collect::<String>();
    let check = |bits: u64, expected: u32, extension: &str, second: usize, edges: &str| {
        let mut coverage = Coverage::default();
        coverage.read(&format!(
            "DAGPASS2 1 X86_64 7 b0,b1,b2,b3,b4,b5,p6,t7, {registers}!MaterializeI64{{value:Unsigned({bits})}}~~0,~;CopyI64~0,~3,~;{extension}~3,~4,~;{extension}~3,~5,~;CopyI64~4,~1,~;CopyI64~{second},~2,~;WrappingSubtractI64~1,2,~7,~;~~~;!u7,{edges}"
        ));
        let witness = SUBTRACT.replacen("0~", "6~", 1);
        coverage.read(&format!(
            "DAGBYTES5 X86_64 1 0 6 1 - {witness} keep 6 6 0,0/,0,0 0 Sub(_,_)~1@6,1,1|Const({expected})~1@5;input~0@0;input~0@0"
        ));
        assert_eq!(coverage.correspondence, [1, 0]);
    };
    check(992, 992, "ZeroExtendU32", 4, "");
    check(u64::MAX, u32::MAX, "ZeroExtendU32", 4, "");
    check(1u64 << 32, 0, "ZeroExtendU32", 4, "");
    check(0x1_03e0, 992, "ZeroExtendU16", 4, "");
    check(0x100, 0, "ZeroExtendU8", 4, "");
    check(0x1_03e0, 992, "BitwiseAndI64Mask{width:16}", 4, "");
    for (bits, instruction, second, edges) in [
        (993, "ZeroExtendU32", 4, ""),
        (0x1_03e1, "ZeroExtendU16", 4, ""),
        (0x1_03e0, "ZeroExtendU32", 4, ""),
        (0x1_03e0, "ZeroExtendU16", 5, ""),
        (0x1_03e0, "ZeroExtendU16", 4, "d0,"),
        (0x1_03e0, "ZeroExtendU16", 4, "d4,"),
        (992, "ZeroExtendU8", 4, ""),
        (992, "ZeroExtendU32", 5, ""),
        (992, "ZeroExtendU32", 4, "d3,"),
        (992, "ZeroExtendU32", 4, "d4,"),
    ] {
        assert!(std::panic::catch_unwind(|| check(bits, 992, instruction, second, edges)).is_err());
    }
}

#[test]
fn a_shift_needs_a_proved_entry_range_to_remove_an_extension() {
    let witness = "3![]!!1~ShiftLeftI64Immediate{shift:8}~0.3.Use,1.3.Def,~1~7~[]~[]~[RegisterUnitId(160)]~;2~ZeroExtendU16~1.3.Use,2.3.Def,~1~3~[]~[]~[]~;!0,!2~ShiftLeftI64Immediate{shift:8}~0.3.Use,2.3.Def,~0~7~[]~[]~[RegisterUnitId(160)]~;";
    let graph = "rewrite 10 7 0,0/,0 0 ShlImm(_,8)~1@7,1|input~0@0";
    let mut premises = super::Premises {
        flags: Some("RegisterUnitId(160)"),
        ..Default::default()
    };
    premises.entries.push((0, 0, 255));
    assert!(super::verify(witness, 2, graph, &premises, false).is_err());
    assert!(super::verify(witness, 2, graph, &premises, true).is_ok());
    premises.entries[0].2 = 256;
    assert!(super::verify(witness, 2, graph, &premises, true).is_err());
}

#[test]
fn compare_the_flags_predicate_and_both_select_inputs() {
    let witness = "3![RegisterUnitId(160)]!!1~SelectI64{condition:Equal}~0.3.Use,1.3.Use,2.3.Def,~1~7~[RegisterUnitId(160)]~[]~[]~;!0,1,!=";
    let graph = "keep 7 7 0,0,0/,0,0 0 Select{transform:None,cond:Equal,true_val:_,false_val:_}~2@7,1,2|input~0@0|input~0@0";
    let premises = super::Premises {
        flags: Some("RegisterUnitId(160)"),
        ..Default::default()
    };
    let verify = |witness: &str, graph: &str| super::verify(witness, 1, graph, &premises, false);
    assert!(verify(witness, graph).is_ok());
    for condition in [
        "U64GreaterOrEqual",
        "U64LessThan",
        "I64GreaterOrEqual",
        "I64LessThan",
    ] {
        let selected = witness.replace("Equal", condition);
        let proposal = graph.replace("Equal", condition);
        assert!(verify(&selected, &proposal).is_ok());
        assert_eq!(
            verify(&selected, graph),
            Err(Invalid("graph output differs"))
        );
        assert!(verify(&selected, &proposal.replace("@7,1,2", "@7,2,1")).is_err());
    }
    assert!(verify(&witness.replace("160", "97"), graph).is_err());
    assert!(verify(witness, &graph.replace("Equal", "NotEqual")).is_err());
    assert!(verify(witness, &graph.replace("@7,1,2", "@7,2,1")).is_err());
}

#[test]
fn unsigned_extraction_checks_shift_width_and_alternatives() {
    let check = |text: &str, width, plan: &str| {
        super::verify(
            text,
            width,
            plan,
            &super::Premises {
                flags: Some("RegisterUnitId(97)"),
                ..Default::default()
            },
            false,
        )
        .map(|_| ())
    };
    let witness = "0![]!!0~ShiftRightU64Immediate{shift:8}~3.0.Use,8.0.Def,~1~4~[]~[]~[]~;1~ZeroExtendU8~8.0.Use,9.0.Def,~1~4~[]~[]~[]~;!3,!1~ExtractBitsU64{shift:8,width:8}~3.0.Use,9.0.Def,~0~4~[]~[]~[]~;";
    let graph = "rewrite 8 4 0,0,-/,0 0 ExtractBits(_,8,8)~1@4,1;Zext(_,8)~1@4,2|input~0@0|ShrUImm(_,8)~1@4,1";
    assert_eq!(check(witness, 2, graph), Ok(()));
    for field in ["7,8", "8,7", "8,9"] {
        assert_eq!(
            check(witness, 2, &graph.replace("8,8", field)),
            Err(Invalid("alternative differs"))
        );
    }
    assert_eq!(
        check(&witness.replace("width:8", "width:9"), 2, graph),
        Err(Invalid("retained output differs"))
    );
    assert_eq!(
        check(witness, 2, &graph.replace("8,8", "57,8")),
        Err(Invalid("field exceeds carrier"))
    );
}

#[test]
fn erased_exact_identities_require_a_universal_no_overflow_proof() {
    let digest = [17u8; 32].map(|byte| byte.to_string()).join(",");
    let mut algebra = super::Algebra::default();
    let input = algebra.input(4);
    let other = algebra.input(5);
    let zero = super::Value::literal(0);
    let one = super::Value::literal(1);
    let check = |kind, left: &super::Value, right: &super::Value, discharged| {
        let name = format!(
            "Exact{kind}I64{{obligation:ObligationId(3),accepted_fact:AcceptedObligationFactIdentity([{digest}])}}"
        );
        let fact = || super::facts::decode(&name, vec![left.clone(), right.clone()]).unwrap();
        assert_eq!(
            super::facts::compare_indexed(vec![fact(), fact()], vec![fact()], &[0], &algebra, &[]),
            Ok([2, 1, 0, discharged])
        );
        assert!(
            super::facts::compare_indexed(
                vec![fact()],
                vec![fact(), fact()],
                &[0, 0],
                &algebra,
                &[]
            )
            .is_err()
        );
    };
    check("Add", &zero, &input, 1);
    check("Add", &input, &zero, 1);
    check("Add", &input, &one, 0);
    check("Subtract", &input, &zero, 1);
    check("Subtract", &zero, &input, 0);
    check("Subtract", &input, &input, 1);
    check("Subtract", &input, &other, 0);
    check("Multiply", &zero, &input, 1);
    check("Multiply", &input, &one, 1);
    check("Multiply", &input, &super::Value::literal(2), 0);
    check("Multiply", &input, &super::Value::literal(u64::MAX), 0);
}

#[test]
fn subtraction_by_zero_can_be_erased_only_with_the_right_result() {
    let digest = [19u8; 32].map(|byte| byte.to_string()).join(",");
    let witness = format!(
        "0![]!!0~ExactSubtractI64Immediate{{immediate:Unsigned(0),obligation:ObligationId(6),accepted_fact:AcceptedObligationFactIdentity([{digest}])}}~1.0.Use,2.0.Def,~1~7~[]~[]~[]~o6,;!1,!0~CopyI64~1.0.Use,2.0.Def,~0~3~[]~[]~[]~o6,;"
    );
    let graph = "rewrite 7 3 0/,0 0 input~0@0";
    assert_eq!(super::check_evidence(&witness, 1, graph), Ok([1, 0, 0, 1]));
    for changed in [
        witness.replace("Unsigned(0)", "Unsigned(1)"),
        witness.replace("CopyI64~1", "CopyI64~3"),
    ] {
        assert!(super::check_evidence(&changed, 1, graph).is_err());
    }
}

#[test]
fn exact_proofs_require_the_same_token_and_subjects() {
    let digest = [7u8; 32].map(|byte| byte.to_string()).join(",");
    let name = format!(
        "ExactAddI64{{obligation:ObligationId(1),accepted_fact:AcceptedObligationFactIdentity([{digest}])}}"
    );
    let row = format!("0~{name}~1.3.Use,2.3.Use,7.3.Def,~1~6~[]~[]~[]~o1,;");
    let graph = GRAPH.replace("keep", "rewrite").replace("Sub", "Add");
    let verify = |retained: &str| {
        super::verify(
            &format!("3![]!!{row}!1,2,!{retained}"),
            1,
            &graph,
            &super::Premises {
                exact_origins: if retained.contains("Exact") {
                    vec![0]
                } else {
                    vec![]
                },
                ..Default::default()
            },
            false,
        )
    };
    assert_eq!(verify(&row), Ok([1, 1, 0, 0]));
    assert_eq!(
        verify(&row.replace("1.3.Use,2.3.Use", "2.3.Use,1.3.Use")),
        Ok([1, 1, 1, 0])
    );
    for altered in [
        row.replacen("[7", "[8", 1),
        row.replace("2.3.Use", "1.3.Use"),
    ] {
        assert_eq!(
            verify(&altered),
            Err(Invalid("proof origin or subjects differ"))
        );
    }
    assert_eq!(
        verify(&row.replace(&name, "WrappingAddI64")),
        Ok([1, 0, 0, 0])
    );
}

#[test]
fn equal_addends_do_not_authorize_discarding_a_second_proof() {
    // The three Omega windows share an immediate, a copied literal, and
    // two demanded sums. Check both the arithmetic and the proof inventory.
    let evidence = |obligation, seed: u8| {
        let digest = [seed; 32].map(|byte| byte.to_string()).join(",");
        format!(
            "obligation:ObligationId({obligation}),accepted_fact:AcceptedObligationFactIdentity([{digest}])"
        )
    };
    let first = evidence(1, 53);
    let second = evidence(2, 110);
    let separate = "rewrite 11 8 0,0,0,1/,1,1 0,1 Add(_,_)~1@4,2,3;AddImm(_,65536)~1@7,2|Add(_,_)~1@4,2,3|input~0@0|Const(65536)~1@5;input~0@0";
    let shared = "rewrite 11 7 0,0,1/,1,1 0,0 Add(_,_)~1@4,1,2;AddImm(_,65536)~1@7,1|input~0@0|Const(65536)~1@5;input~0@0";
    for (producer, copied, base) in [(55, 119, 121), (17, 60, 62), (43, 102, 104)] {
        let left = base + 1;
        let right = base + 2;
        let original = format!(
            "0~ExactAddI64Immediate{{immediate:Unsigned(65536),{first}}}~{base}.0.Use,{left}.0.Def,~1~7~[]~[]~[]~;\
             1~ExactAddI64{{{second}}}~{copied}.0.Use,{base}.0.Use,{right}.0.Def,~1~4~[]~[]~[]~;"
        );
        let addition = |id, token: &str, output| {
            format!(
                "{id}~ExactAddI64{{{token}}}~{base}.0.Use,{copied}.0.Use,{output}.0.Def,~0~4~[]~[]~[]~;"
            )
        };
        let sum = addition(0, &first, left);
        let pair = format!("{sum}{}", addition(1, &second, right));
        let copied_sum = format!("{sum}1~CopyI64~{left}.0.Use,{right}.0.Def,~0~3~[]~[]~[]~;");
        let indexed = |rows: &str, graph, bits, origins: &[usize]| {
            super::verify(
                &format!("0![]!!{original}!{base},{copied},!{rows}"),
                2,
                graph,
                &super::Premises {
                    literals: vec![(copied, bits, producer)],
                    exact_origins: origins.to_vec(),
                    ..Default::default()
                },
                false,
            )
        };
        assert_eq!(indexed(&pair, separate, 65536, &[0, 1]), Ok([2, 2, 1, 0]));
        assert_eq!(indexed(&copied_sum, shared, 65536, &[0]), Ok([2, 1, 0, 0]));
        for invalid in [&[0, 0][..], &[1, 0], &[0, 2], &[0], &[], &[0, 1, 2]] {
            assert!(indexed(&pair, separate, 65536, invalid).is_err());
        }
        assert!(indexed(&pair.replace(&second, &first), separate, 65536, &[0, 0]).is_err());
        assert!(indexed(&pair.replace(&second, &first), separate, 65536, &[0, 1]).is_err());
        for changed in [
            pair.replace(&second, &first),
            pair.replace(&second, &evidence(2, 53)),
            pair.replace(&second, &evidence(1, 110)),
            pair.replace(&format!("{right}.0.Def"), &format!("{left}.0.Def")),
        ] {
            assert!(indexed(&changed, separate, 65536, &[0, 1]).is_err());
        }
        assert!(indexed(&pair, separate, 65535, &[0, 1]).is_err());
        assert!(indexed(&copied_sum, shared, 65535, &[0]).is_err());
        let wrong_copy = copied_sum.replace(&format!("{left}.0.Use"), &format!("{base}.0.Use"));
        assert!(indexed(&wrong_copy, shared, 65536, &[0]).is_err());
    }
}

#[test]
fn equally_priced_negative_add_loses_the_subtraction_evidence() {
    // The pressure frontier picked the first of two seven-byte spellings
    // in thirteen Omega windows. Only the subtraction carries its proof.
    let digest = [19u8; 32].map(|byte| byte.to_string()).join(",");
    let token = format!(
        "obligation:ObligationId(6),accepted_fact:AcceptedObligationFactIdentity([{digest}])"
    );
    let exact = format!("ExactSubtractI64Immediate{{immediate:Unsigned(1023),{token}}}");
    let row = |kind: &str| format!("0~{kind}~1.0.Use,2.0.Def,~1~7~[]~[]~[]~;");
    let graph = "rewrite 7 7 0,0/,0 0 AddImm(_,-1023)~1@7,1;SubImm(_,1023)~1@7,1|input~0@0";
    let verify = |kind: &str| {
        super::verify(
            &format!("0![]!!{}!1,!{}", row(&exact), row(kind)),
            1,
            graph,
            &super::Premises {
                exact_origins: if kind.starts_with("Exact") {
                    vec![0]
                } else {
                    vec![]
                },
                ..Default::default()
            },
            false,
        )
    };
    assert_eq!(verify(&exact), Ok([1, 1, 0, 0]));
    assert_eq!(
        verify("WrappingAddI64Immediate{offset:-1023}"),
        Ok([1, 0, 0, 0])
    );
    // Transplanting the same digest onto an addition does not authorize
    // the new mathematical subject, even if the low word agrees.
    let forged = format!("ExactAddI64Immediate{{immediate:Signed(-1023),{token}}}");
    assert_eq!(
        verify(&forged),
        Err(Invalid("proof origin or subjects differ"))
    );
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
            "DAGBYTES5 X86_64 1 0 0 1 - {witness} rewrite 3 3 0/,0 0 input~0@0"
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
            "DAGBYTES5 X86_64 {serial} 2 0 1 - {original} {KEEP}"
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
    let check = |text: &str, width, plan: &str| {
        super::verify(
            text,
            width,
            plan,
            &super::Premises {
                flags: Some("RegisterUnitId(160)"),
                ..Default::default()
            },
            false,
        )
        .map(|_| ())
    };
    let witness = "3![]!!0~WrappingMultiplyI64Immediate{immediate:8}~1.3.Use,7.3.Def,~1~7~[]~[]~[RegisterUnitId(160)]~;!1,!1~ShiftLeftI64Immediate{shift:3}~1.3.Use,7.3.Def,~0~7~[]~[]~[RegisterUnitId(160)]~;";
    let graph = "rewrite 7 7 0,0/,0 0 ShlImm(_,3)~1@7,1;MulImm(_,8)~3@7,1|input~0@0";
    assert_eq!(check(witness, 1, graph), Ok(()));
    assert_eq!(
        check(witness, 1, &graph.replace("_,8", "_,9")),
        Err(Invalid("alternative differs"))
    );
}

#[test]
fn packed_inputs_require_vector_types_order_and_independent_operations() {
    let observation = "DAGBYTES5 X86_64 1 0 0 1 - 0![]!!0~PackedBitXorU64x2Reg~0.5.Use,1.5.Use,2.5.Def,~1~4~[]~[]~[]~;!0,1,!= keep 4 4 0,0,0/,0,0 0 VecXorU64x2(_,_)~2@4,1,2|vector~0@0|vector~0@0";
    let replay = |bits: u32, observation: &str| {
        let mut coverage = Coverage::default();
        let registers = (0..3).map(|index|format!("{index}~5~Integer(IntegerType{{kind:Fixed(Bits({bits})),sign:Unsigned}})~Scratch~None~None~;")).collect::<String>();
        coverage.read(&format!(
            "DAGPASS2 1 X86_64 7 p0,t1, {registers}!PackedBitXorU64x2Reg~0,1,~2,~;~~~;!u2,"
        ));
        coverage.read(observation);
        (coverage.packed, coverage.correspondence)
    };
    assert_eq!(replay(128, observation), (1, [1, 0]));
    assert_eq!(replay(64, observation), (0, [0, 1]));
    for changed in [
        observation.replace("!0,1,!", "!1,0,!"),
        observation.replace("2.5.Def", "3.5.Def"),
        observation.replace("VecXorU64x2", "VecOrU64x2"),
        observation.replace("@4,1,2", "@4,1,1"),
        observation.replace("~[]~;", "~[RegisterUnitId(162)]~;"),
    ] {
        assert!(std::panic::catch_unwind(|| replay(128, &changed)).is_err());
    }
}

#[test]
fn packed_copies_and_zero_require_the_observed_result() {
    let verify = |row: &str, graph: &str| super::packed::verify(5, row, 1, graph);
    let copy = "0![]!!0~PackedCopy128Reg~1.5.Use,2.5.Def,~1~4~[]~[]~[]~;!1,!0~PackedCopy128Reg~1.5.Use,2.5.Def,~0~4~[]~[]~[]~;";
    let leaf = "rewrite 4 4 0/,0 0 vector~0@0";
    let zero = "0![]!!0~PackedMaterializeZero~2.5.Def,~1~4~[]~[]~[]~;!!=";
    assert!(verify(copy, leaf).is_ok());
    let repeated = copy.replacen(
        "PackedCopy128Reg~1.5.Use,",
        "PackedBitOrU32x4Reg~1.5.Use,1.5.Use,",
        1,
    );
    assert!(verify(&repeated, leaf).is_ok());
    let doubled = "0![]!!0~PackedAddI16x8Reg~1.5.Use,1.5.Use,2.5.Def,~1~4~[]~[]~[]~;!1,!=";
    let graph = "keep 4 4 0,0/,0 0 VecAddI16x8(_,_)~2@4,1,1|vector~0@0";
    assert!(verify(doubled, graph).is_ok());
    assert!(verify(doubled, &graph.replace("1,1|", "1,0|")).is_err());
    assert!(
        verify(
            &copy.replace("!1,!0~PackedCopy128Reg~1.", "!1,!0~PackedCopy128Reg~2."),
            leaf
        )
        .is_err()
    );
    assert!(verify(zero, "keep 4 4 0/ 0 VecZero~1@4").is_ok());
    assert!(verify(zero, "keep 4 4 0/ 0 Const(0)~1@4").is_err());
}

#[test]
fn only_disjoint_fields_can_share_a_mask_proof() {
    let mut algebra = super::Algebra::default();
    let input = algebra.input(0);
    let byte = algebra.apply("Zext(_,8)", &[input]).unwrap();
    let high = algebra
        .apply("ShlImm(_,16)", std::slice::from_ref(&byte))
        .unwrap();
    let fields = algebra.apply("Add(_,_)", &[byte.clone(), high]).unwrap();
    for (mask, expected_zero) in [(0xff00ff00, true), (0xff01ff00, false), (0xff00ff01, false)] {
        let selected = algebra
            .apply("And(_,_)", &[fields.clone(), super::Value::literal(mask)])
            .unwrap();
        assert_eq!(selected == super::Value::literal(0), expected_zero);
    }
    let carried = algebra.apply("Add(_,_)", &[fields, byte]).unwrap();
    let selected = algebra
        .apply("And(_,_)", &[carried, super::Value::literal(256)])
        .unwrap();
    assert_ne!(selected, super::Value::literal(0));
}

#[test]
fn factored_products_respect_the_first_underflow_and_overflow() {
    let mut algebra = super::Algebra::default();
    let first = algebra.input(0);
    let second = algebra.input(1);
    let byte = algebra.apply("Zext(_,8)", &[first]).unwrap();
    let other = algebra.apply("Zext(_,8)", &[second]).unwrap();
    for (limit, fits) in [(254, false), (255, true), (257, true), (258, false)] {
        let complement = algebra
            .apply("Sub(_,_)", &[super::Value::literal(limit), other.clone()])
            .unwrap();
        let product = algebra
            .apply("Mul(_,_)", &[byte.clone(), complement])
            .unwrap();
        let narrow = algebra
            .apply("Zext(_,16)", std::slice::from_ref(&product))
            .unwrap();
        assert_eq!(narrow == product, fits);
    }
}

#[test]
fn replay_tracks_unique_extension_and_shift_producers() {
    let read = |producer: &str, shift: &str, edges: &str| {
        let mut coverage = Coverage::default();
        let registers = (0..4)
            .map(|index| format!("{index}~0~i64~Scratch~None~None~;"))
            .collect::<String>();
        coverage.read(&format!(
            "DAGPASS2 1 X86_64 7 b0,b1,p2,t3, {registers}!{producer}~0,~1,~;{shift}~1,~2,~;SignExtendI32~2,~3,~;~~~;!u3,{edges}"
        ));
        coverage.read("DAGBYTES5 X86_64 1 0 2 1 - 0![]!!2~SignExtendI32~2.0.Use,3.0.Def,~1~3~[]~[]~[]~;!2,!2~CopyI64~2.0.Use,3.0.Def,~0~3~[]~[]~[]~; rewrite 3 3 0/,0 0 input~0@0");
        assert_eq!(coverage.correspondence, [1, 0]);
    };
    read("SignExtendI32", "CopyI64", "");
    read("SignExtendI32", "ShiftRightI64Immediate{shift:16}", "");
    read("CopyI64", "ShiftRightU64Immediate{shift:33}", "");
    for (producer, shift, edges) in [
        ("ZeroExtendU32", "CopyI64", ""),
        ("", "CopyI64", ""),
        ("SignExtendI32", "CopyI64", "d1,"),
        ("CopyI64", "ShiftRightU64Immediate{shift:32}", ""),
        ("CopyI64", "ShiftRightI64Immediate{shift:31}", ""),
    ] {
        assert!(std::panic::catch_unwind(|| read(producer, shift, edges)).is_err());
    }
}

#[test]
fn both_select_sequences_read_the_unchanged_flag_input() {
    let premises = super::Premises {
        flags: Some("RegisterUnitId(160)"),
        ..Default::default()
    };
    let rows = "0~SelectI64{condition:U64LessOrEqual}~1.0.Use,2.0.Use,3.0.Def,~1~7~[RegisterUnitId(160)]~[]~[]~;1~CopyI64~3.0.Use,4.0.Def,~1~3~[]~[]~[]~;";
    let graph = "rewrite 10 10 0,0,0/,0,0 0 Select{transform:None,cond:U64LessOrEqual,true_val:_,false_val:_}~2@7,1,2|input~0@0|input~0@0";
    let verify = |retained: &str| {
        super::verify(
            &format!("0![RegisterUnitId(160)]!!{rows}!1,2,!{retained}"),
            2,
            graph,
            &premises,
            false,
        )
    };
    assert!(verify(rows).is_ok());
    for changed in [
        rows.replace("U64LessOrEqual", "I64LessOrEqual"),
        rows.replace("RegisterUnitId(160)", "RegisterUnitId(97)"),
        rows.replace("~[]~[]~[]~;", "~[]~[]~[RegisterUnitId(160)]~;"),
        rows.replace("1.0.Use,2.0.Use", "2.0.Use,1.0.Use"),
    ] {
        assert!(verify(&changed).is_err());
    }
}

#[test]
fn sign_fill_begins_immediately_above_the_extracted_field() {
    let mut algebra = super::Algebra::default();
    let input = algebra.input(0);
    for shift in 1..64 {
        let signed = algebra
            .apply(&format!("ShrSImm(_,{shift})"), std::slice::from_ref(&input))
            .unwrap();
        let width = 64 - shift;
        let field = algebra
            .apply(
                &format!("AndMask(_,{width})"),
                std::slice::from_ref(&signed),
            )
            .unwrap();
        let extract = algebra
            .apply(
                &format!("ExtractBits(_,{shift},{width})"),
                std::slice::from_ref(&input),
            )
            .unwrap();
        assert_eq!(field, extract);
        if width < 63 {
            let wider = algebra
                .apply(&format!("AndMask(_,{})", width + 1), &[signed])
                .unwrap();
            assert_ne!(wider, extract);
        }
    }
}

#[test]
fn carries_do_not_propagate_downward() {
    for left in 0..=255u64 {
        for right in 0..=255u64 {
            let support = super::Algebra::sum_support(left, right);
            assert_eq!((left + right) & !support, 0);
        }
    }
    let mut algebra = super::Algebra::default();
    let input = algebra.input(0);
    let shifted = algebra.apply("ShlImm(_,2)", &[input]).unwrap();
    let base = algebra.apply("AddImm(_,5)", &[shifted]).unwrap();
    for bit in [1, 2, 4, 8] {
        let args = [base.clone(), super::Value::literal(bit)];
        let sum = algebra.apply("Add(_,_)", &args).unwrap();
        let union = algebra.apply("Or(_,_)", &args).unwrap();
        assert_eq!(sum == union, bit == 2);
    }
}

#[test]
fn cost_payload_survives_a_failed_witness_without_passing_it() {
    let mut coverage = Coverage::default();
    coverage.read("DAGPASS2 1 X86_64 7 p0,t1, 0~0~u64~Scratch~None~None~;!MaterializeI64{value:Unsigned(0)}~~0,~;~~~;!u0,");
    let bad = "DAGBYTES5 X86_64 1 0 0 1 - 0![]!!0~MaterializeI64{value:Unsigned(0)}~0.0.Def,~1~5~[]~[]~[]~;!!= keep 5 5 0/ 0 Const(1)~1@5";
    let (arch, payload, verdict) = coverage.audit(bad).unwrap();
    assert_eq!(arch, "X86_64");
    assert_eq!(payload, "keep 5 5 0/ 0 Const(1)~1@5");
    assert!(verdict.unwrap_err().contains("graph output differs"));
    assert_eq!(coverage.correspondence, [0, 0]);
    assert_eq!(coverage.proof_tokens, [0, 0, 0, 0]);
}

#[test]
fn equal_arms_allow_a_copy_but_not_an_unrelated_source() {
    let premises = super::Premises {
        flags: Some("RegisterUnitId(97)"),
        ..Default::default()
    };
    let original = "0![RegisterUnitId(97)]!!0~SelectI64{condition:NotEqual}~1.0.Use,1.0.Use,3.0.Def,~1~4~[RegisterUnitId(97)]~[]~[]~;!1,!0~CopyI64~1.0.Use,3.0.Def,~0~4~[]~[]~[]~;";
    let verify =
        |row: &str| super::verify(row, 1, "rewrite 4 4 0/,0 0 input~0@0", &premises, false);
    assert!(verify(original).is_ok());
    assert!(verify(&original.replace("1.0.Use,1.", "1.0.Use,2.")).is_err());
    assert!(verify(&original.replace("CopyI64~1.", "CopyI64~2.")).is_err());
    assert!(verify(&original.replace("97", "160")).is_err());
}

#[test]
fn equal_select_keeps_both_leaves_and_copies_only_the_first() {
    let premises = super::Premises {
        literals: vec![(7, 1, 7), (5, 1, 5)],
        flags: Some("RegisterUnitId(160)"),
        ..Default::default()
    };
    let witness = "0![RegisterUnitId(160)]!7=1,5=1,!0~SelectI64{condition:NotEqual}~7.0.Use,5.0.Use,9.0.Def,~1~7~[RegisterUnitId(160)]~[]~[]~;!7,5,!0~CopyI64~7.0.Use,9.0.Def,~0~3~[]~[]~[]~;";
    let graph = "rewrite 7 3 1/,0,0 0 Const(1)~1@5;input~0@0;input~0@0";
    let check = |text: &str, proposal: &str| super::transfers::verify(text, 1, proposal, &premises);
    check(witness, graph).unwrap();
    for changed in [
        witness.replace("!7,5,!", "!5,7,!"),
        witness.replace("CopyI64~7", "CopyI64~5"),
        witness.replace("![Register", "![xRegister"),
        witness.replace("~[RegisterUnitId(160)]", "~[]"),
        witness.replace("CopyI64", "SignExtendI32"),
    ] {
        assert!(check(&changed, graph).is_err());
    }
    assert!(check(witness, &graph.replace("Const(1)", "Const(0)")).is_err());
    assert!(check(witness, &graph.replace("1/", "2/")).is_err());
}

#[test]
fn transferred_literal_groups_do_not_inherit_dead_sources_or_neighbor_values() {
    let premises = super::Premises {
        literals: vec![(1, 1, 1), (2, 1, 2), (3, 6, 3)],
        flags: Some("RegisterUnitId(97)"),
        ..Default::default()
    };
    let original = concat!(
        "0![]!1=1,2=1,3=6,!",
        "0~CopyI64~4.0.Use,5.0.Def,~0~4~[]~[]~[]~;",
        "1~CopyI64~1.0.Use,6.0.Def,~1~4~[]~[]~[]~;",
        "2~CopyI64~2.0.Use,7.0.Def,~1~4~[]~[]~[]~;",
        "3~CopyI64~3.0.Use,8.0.Def,~1~4~[]~[]~[]~;!1,2,3,!"
    );
    let placed = concat!(
        "1~CopyI64~2.0.Use,6.0.Def,~0~4~[]~[]~[]~;",
        "2~CopyI64~6.0.Use,7.0.Def,~0~4~[]~[]~[]~;",
        "3~CopyI64~3.0.Use,8.0.Def,~0~4~[]~[]~[]~;"
    );
    let graph =
        "rewrite 16 12 1,1/,0,1,2 0,0,1 Const(1)~1@4;input~0@0;input~0@0|Const(6)~1@4;input~0@0";
    let check = |source: &str, output: &str, plan: &str| {
        super::transfers::verify(&format!("{source}{output}"), 4, plan, &premises)
    };
    check(original, placed, graph).unwrap();
    for changed in [
        graph.replace("Const(1)", "Const(6)"),
        graph.replace("1,1/", "2,1/"),
        graph.replace("Const(6)", "Const(0)"),
        graph.replace("@4", "@5"),
    ] {
        assert!(check(original, placed, &changed).is_err());
    }
    for changed in [
        placed.replace("~2.0.Use", "~1.0.Use"),
        placed.replace("~2.0.Use", "~4.0.Use"),
        placed.replace("~3.0.Use", "~6.0.Use"),
    ] {
        assert!(check(original, &changed, graph).is_err());
    }
    assert!(check(&original.replace("5.0.Def,~0", "5.0.Def,~1"), placed, graph).is_err());
}

#[test]
fn a_copied_zero_proves_and_only_with_an_intact_path() {
    let registers = (0..6)
        .map(|index| format!("{index}~0~u64~Scratch~None~None~;"))
        .collect::<String>();
    let input = format!(
        "DAGPASS2 1 X86_64 7 b0,b1,b2,b3,p4,t5, {registers}!MaterializeI64{{value:Unsigned(0)}}~~0,~;CopyI64~0,~5,~;BitwiseAndI64Mask{{width:23}}~5,~1,~;BitwiseAndI64~5,3,~2,~;SelectI64{{condition:Equal}}~2,1,~4,~;~~~;!u4,"
    );
    let result = "DAGBYTES5 X86_64 1 0 4 1 - 0![RegisterUnitId(160)]!!4~SelectI64{condition:Equal}~2.0.Use,1.0.Use,4.0.Def,~1~7~[RegisterUnitId(160)]~[]~[]~;!2,1,!4~CopyI64~2.0.Use,4.0.Def,~0~3~[]~[]~[]~; rewrite 7 3 1/,0,0 0 Const(0)~1@5;input~0@0;input~0@0";
    let check = |prefix: &str, region: &str| {
        let mut coverage = Coverage::default();
        coverage.read(prefix);
        coverage.read(region);
        assert_eq!(coverage.correspondence, [1, 0]);
    };
    check(&input, result);
    for changed in [
        input.replace("Unsigned(0)", "Unsigned(1)"),
        input.replace("CopyI64", "Opaque"),
        input.replace("u4,", "u4,d0,"),
        input.replace("u4,", "u4,d5,"),
        input.replace("CopyI64~0,", "CopyI64~5,"),
        input.replace("5~0~u64", "5~1~u64"),
    ] {
        assert!(std::panic::catch_unwind(|| check(&changed, result)).is_err());
    }
    for changed in [
        result.replace("!2,1,!", "!1,2,!"),
        result.replace("CopyI64~2.", "CopyI64~1."),
    ] {
        assert!(std::panic::catch_unwind(|| check(&input, &changed)).is_err());
    }
}

#[test]
fn a_local_zero_has_no_raw_leaf_in_a_separate_copy_group() {
    let premises = super::Premises {
        literals: vec![(396, 1, 81), (397, 1, 390)],
        flags: Some("RegisterUnitId(160)"),
        ..Default::default()
    };
    let witness = concat!(
        "0![]!399=0,!",
        "682~MaterializeI64{value:Unsigned(0)}~399.0.Def,~1~5~[]~[]~[]~51,;",
        "683~CopyI64~395.0.Use,400.0.Def,~1~3~[]~[]~[]~51,;",
        "684~CopyI64~399.0.Use,401.0.Def,~1~3~[]~[]~[]~51,;",
        "685~CopyI64~396.0.Use,402.0.Def,~1~3~[]~[]~[]~51,;",
        "686~CopyI64~397.0.Use,403.0.Def,~1~3~[]~[]~[]~51,;!395,396,397,!",
        "683~CopyI64~395.0.Use,400.0.Def,~0~3~[]~[]~[]~51,;",
        "684~MaterializeI64{value:Unsigned(0)}~401.0.Def,~0~5~[]~[]~[]~51,;",
        "685~CopyI64~397.0.Use,402.0.Def,~0~3~[]~[]~[]~51,;",
        "686~CopyI64~402.0.Use,403.0.Def,~0~3~[]~[]~[]~51,;"
    );
    let graph = "rewrite 17 14 0,0,1/,0,2,3 0,1,2,2 input~0@0|Const(0)~1@5|Const(1)~1@5;input~0@0;input~0@0";
    let check = |text: &str, plan: &str| super::transfers::verify(text, 5, plan, &premises);
    check(witness, graph).unwrap();
    for changed in [
        witness.replace(
            "684~MaterializeI64{value:Unsigned(0)",
            "684~MaterializeI64{value:Unsigned(1)",
        ),
        witness.replace("684~Materialize", "682~Materialize"),
        witness.replace("395,396,397,", "395,397,"),
        witness.replace("685~CopyI64~397.", "685~CopyI64~396."),
    ] {
        assert!(check(&changed, graph).is_err());
    }
    assert!(check(witness, &graph.replace("0,0,1/", "0,1,1/")).is_err());
}

#[test]
fn a_zero_operand_bounds_and_but_not_or() {
    let registers = (0..5)
        .map(|index| format!("{index}~0~u64~Scratch~None~None~;"))
        .collect::<String>();
    let run = |bits: u64, kind: &str, edges: &str| {
        let mut coverage = Coverage::default();
        coverage.read(&format!("DAGPASS2 1 X86_64 7 b0,b1,b2,p3,t4, {registers}!MaterializeI64{{value:Unsigned({bits})}}~~0,~;BitwiseAndI64Mask{{width:23}}~0,~1,~;{kind}~0,3,~2,~;SelectI64{{condition:Equal}}~2,1,~4,~;~~~;!u4,{edges}"));
        coverage.read("DAGBYTES5 X86_64 1 0 3 1 - 0![RegisterUnitId(160)]!!3~SelectI64{condition:Equal}~2.0.Use,1.0.Use,4.0.Def,~1~7~[RegisterUnitId(160)]~[]~[]~;!2,1,!3~CopyI64~2.0.Use,4.0.Def,~0~3~[]~[]~[]~; rewrite 7 3 1/,0,0 0 Const(0)~1@5;input~0@0;input~0@0");
        assert_eq!(coverage.correspondence, [1, 0]);
    };
    run(0, "BitwiseAndI64", "");
    for (bits, kind, edges) in [
        (1, "BitwiseAndI64", ""),
        (0, "BitwiseOrI64", ""),
        (0, "BitwiseAndI64", "d0,"),
    ] {
        assert!(std::panic::catch_unwind(|| run(bits, kind, edges)).is_err());
    }
}

#[test]
fn tied_zero_arms_preserve_the_first_input_and_each_result() {
    let premises = super::Premises {
        literals: vec![(7, 0, 7), (5, 0, 5)],
        flags: Some("RegisterUnitId(160)"),
        ..Default::default()
    };
    let witness = concat!(
        "0![RegisterUnitId(160)]!!",
        "0~SelectI64{condition:NotEqual}~7.0.Use,5.0.Use,9.0.Def,~1~7~[RegisterUnitId(160)]~[]~[]~;",
        "1~MaterializeI64{value:Unsigned(0)}~10.0.Def,~1~5~[]~[]~[]~;!7,5,!",
        "0~CopyI64~7.0.Use,9.0.Def,~0~3~[]~[]~[]~;",
        "1~CopyI64~9.0.Use,10.0.Def,~0~3~[]~[]~[]~;"
    );
    let graph = "rewrite 12 6 1/,0,0 0,0 Const(0)~1@5;input~0@0;input~0@0";
    let check = |text: &str| super::transfers::verify(text, 2, graph, &premises);
    check(witness).unwrap();
    for changed in [
        witness.replace("!7,5,!", "!5,7,!"),
        witness.replace("CopyI64~7", "CopyI64~5"),
        witness.replace("CopyI64~9", "CopyI64~7"),
        witness.replace("Unsigned(0)", "Unsigned(1)"),
        witness.replace("7.0.Use,5.0.Use", "5.0.Use,7.0.Use"),
        witness.replace("~[RegisterUnitId(160)]", "~[]"),
    ] {
        assert!(check(&changed).is_err());
    }
}

#[test]
fn aarch64_select_can_be_replaced_at_equal_byte_cost_only_with_proved_arms() {
    let mut premises = super::Premises {
        literals: vec![(7, 3, 7), (5, 3, 5)],
        flags: Some("RegisterUnitId(97)"),
        ..Default::default()
    };
    let witness = "0![RegisterUnitId(97)]!5=3,!0~SelectI64{condition:Equal}~7.0.Use,5.0.Use,9.0.Def,~1~4~[RegisterUnitId(97)]~[]~[]~;!7,5,!0~CopyI64~7.0.Use,9.0.Def,~0~4~[]~[]~[]~;";
    let graph = "rewrite 4 4 1/,0,0 0 Const(3)~1@4;input~0@0;input~0@0";
    super::transfers::verify(witness, 1, graph, &premises).unwrap();
    for changed in [
        graph.replace("@4", "@5"),
        graph.replace("4 4", "7 4"),
        graph.replace("1/", "2/"),
    ] {
        assert!(super::transfers::verify(witness, 1, &changed, &premises).is_err());
    }
    assert!(
        super::transfers::verify(
            &witness.replace("CopyI64~7", "CopyI64~5"),
            1,
            graph,
            &premises
        )
        .is_err()
    );
    premises.literals[0].1 = 2;
    assert!(super::transfers::verify(witness, 1, graph, &premises).is_err());
}

#[test]
fn kept_copy_chains_follow_demands_and_the_order_of_proved_literals() {
    let premises = super::Premises {
        literals: vec![(1, 0, 1), (2, 0, 8), (3, 0, 3)],
        flags: Some("RegisterUnitId(160)"),
        ..Default::default()
    };
    let witness = concat!(
        "0![]!1=0,3=0,!",
        "0~CopyI64~1.0.Use,4.0.Def,~2~3~[]~[]~[]~;",
        "1~CopyI64~2.0.Use,5.0.Def,~1~3~[]~[]~[]~;",
        "2~CopyI64~3.0.Use,6.0.Def,~1~3~[]~[]~[]~;",
        "3~CopyI64~4.0.Use,7.0.Def,~1~3~[]~[]~[]~;",
        "4~MaterializeI64{value:Unsigned(1)}~9.0.Def,~1~5~[]~[]~[]~;!1,3,2,!="
    );
    let graph =
        "keep 17 17 1,0/,0,2,1 0,0,0,0,1 Const(0)~1@5;input~0@0;input~0@0;input~0@0|Const(1)~1@5";
    let check = |text: &str, proposal: &str| super::verify(text, 5, proposal, &premises, false);
    check(witness, graph).unwrap();
    for changed in [
        graph.replace("1,0/", "2,0/"),
        graph.replace("Const(0)~1@5;input~0@0", "input~0@0;Const(0)~1@5"),
        graph.replace("Const(0)~1@5", "Const(0)~1@4"),
    ] {
        assert!(check(witness, &changed).is_err());
    }
    assert!(
        check(
            &witness.replace("!1,3,2,!", "!1,2,3,!"),
            &graph.replace("/,0,2,1", "/,0,1,2")
        )
        .is_err()
    );
    assert!(check(&witness.replace("Unsigned(1)", "Unsigned(0)"), graph).is_err());
    assert!(check(&witness.replace("4.0.Def,~2", "4.0.Def,~1"), graph).is_err());
    assert!(check(witness, &graph.replace("0,0,0,0,1 ", "0,0,0,1,0 ")).is_err());
}

#[test]
fn a_closed_zero_group_can_eliminate_xor_but_never_change_its_other_input() {
    let premises = super::Premises {
        literals: vec![(1, 0, 1), (2, 0, 2)],
        flags: Some("RegisterUnitId(160)"),
        ..Default::default()
    };
    let witness = concat!(
        "0![]!1=0,1=0,2=0,!",
        "0~BitwiseXorI64~0.0.Use,1.0.Use,3.0.Def,~1~6~[]~[]~[RegisterUnitId(160)]~1,;",
        "1~MaterializeI64{value:Unsigned(0)}~4.0.Def,~1~5~[]~[]~[]~1,;",
        "2~CopyI64~1.0.Use,5.0.Def,~1~3~[]~[]~[]~1,;",
        "3~CopyI64~2.0.Use,6.0.Def,~1~3~[]~[]~[]~1,;!0,1,2,!",
        "0~CopyI64~0.0.Use,3.0.Def,~0~3~[]~[]~[]~1,;",
        "1~CopyI64~2.0.Use,4.0.Def,~0~3~[]~[]~[]~1,;",
        "2~CopyI64~4.0.Use,5.0.Def,~0~3~[]~[]~[]~1,;",
        "3~CopyI64~4.0.Use,6.0.Def,~0~3~[]~[]~[]~1,;"
    );
    let proposal = "rewrite 17 12 0,1/,0,2,3 0,1,1,1 input~0@0|Const(0)~1@5;input~0@0;input~0@0";
    let check = |text: &str, graph: &str| super::transfers::verify(text, 4, graph, &premises);
    check(witness, proposal).unwrap();
    let expanded = witness.replace("3.0.Def,~1", "3.0.Def,~2").replace(
        "!0,1,2,!",
        "4~CopyI64~3.0.Use,7.0.Def,~0~3~[]~[]~[]~;!0,1,2,!",
    );
    for id in ["bogus", "00", "5"] {
        let changed = format!("{expanded}{id}~CopyI64~3.0.Use,1000.0.Def,~0~3~[]~[]~[]~;");
        assert!(
            super::transfers::verify(
                &changed,
                5,
                &proposal.replace("17 12 ", "20 15 "),
                &premises
            )
            .is_err()
        );
    }
    for changed in [
        witness.replace("0~CopyI64~0.", "0~CopyI64~1."),
        witness.replace("1~CopyI64~2.", "1~CopyI64~1."),
        witness.replace("3~CopyI64~4.", "3~CopyI64~5."),
        witness.replace("BitwiseXorI64", "BitwiseAndI64"),
        witness.replace("[RegisterUnitId(160)]", "[]"),
        witness.replace("!0,1,2,!", "!0,2,1,!"),
        witness.replace("Unsigned(0)", "Unsigned(1)"),
        witness.replace("1~CopyI64~2.", "3~CopyI64~2."),
    ] {
        assert!(check(&changed, proposal).is_err());
    }
    for altered in [
        proposal.replace("Const(0)", "Const(1)"),
        proposal.replace("0,1/,", "0,2/,"),
        proposal.replace("2,3 ", "3,2 "),
        proposal.replace(";input~0@0", ""),
    ] {
        assert!(check(witness, &altered).is_err());
    }
}

#[test]
fn shared_zero_requires_a_unique_survivor_and_exact_placed_dependencies() {
    let premises = super::Premises {
        literals: vec![(5, 0, 5), (6, 0, 6)],
        flags: Some("RegisterUnitId(160)"),
        ..Default::default()
    };
    let original = concat!(
        "0![]!5=0,6=0,!",
        "0~WrappingSubtractI64~5.0.Use,3.0.Use,7.0.Def,~1~6~[]~[]~[RegisterUnitId(160)]~;",
        "1~CopyI64~7.0.Use,8.0.Def,~1~3~[]~[]~[]~;",
        "2~CopyI64~3.0.Use,9.0.Def,~1~3~[]~[]~[]~;",
        "3~CopyI64~6.0.Use,10.0.Def,~1~3~[]~[]~[]~;!3,5,6,!"
    );
    let placed = concat!(
        "2~CopyI64~3.0.Use,9.0.Def,~0~3~[]~[]~[]~;",
        "3~CopyI64~6.0.Use,10.0.Def,~0~3~[]~[]~[]~;",
        "1~WrappingSubtractI64~10.0.Use,9.0.Use,8.0.Def,~0~6~[]~[]~[RegisterUnitId(160)]~;"
    );
    let proposal = "rewrite 15 12 0,0,1/,1,0,2 0,1,2 Sub(_,_)~1@6,2,1|input~0@0|Const(0)~1@5;input~0@0;input~0@0";
    let check = |incoming: &str, rows: &str, graph: &str| {
        super::transfers::verify(&format!("{incoming}{rows}"), 4, graph, &premises)
    };
    check(original, placed, proposal).unwrap();
    let named = original
        .replace("~[]~;2~", "~[]~v1,;2~")
        .replace("~[]~;3~", "~[]~v2,;3~");
    let annotated = placed
        .replace("~[]~;3~", "~[]~v2,v1,;3~")
        .replace("(160)]~;", "(160)]~v1,;");
    check(&named, &annotated, proposal).unwrap();
    for changed in [
        annotated.replace("v2,v1,", "v2,v1,v1,"),
        annotated.replace("]~v1,", "]~v2,"),
        annotated.replace("]~v1,", "]~v1,v1,"),
    ] {
        assert!(check(&named, &changed, proposal).is_err());
    }
    for changed in [
        placed.replace("~6.0.Use", "~5.0.Use"),
        placed.replace("~10.0.Use", "~6.0.Use"),
        placed.replace("10.0.Use,9.0.Use", "9.0.Use,10.0.Use"),
        placed.replace("WrappingSubtract", "WrappingAdd"),
        placed.replace("[RegisterUnitId(160)]", "[]"),
        placed.replace("3~Copy", "1~Copy"),
        placed.replace("~0~3~", "~0~4~"),
        placed.replace("~0~3~", "~999~3~"),
    ] {
        assert!(check(original, &changed, proposal).is_err());
    }
    for changed in [
        proposal.replace("Const(0)", "Const(1)"),
        proposal.replace("1/,", "2/,"),
        proposal.replace("@6,2,1", "@6,1,2"),
        proposal.replace(";input~0@0", ""),
        proposal.replace("@5", "@4"),
        proposal.replace(",0,2 ", ",2,0 "),
    ] {
        assert!(check(original, placed, &changed).is_err());
    }
    assert!(check(&original.replace("3,5,6,", "3,6,5,"), placed, proposal).is_err());
}

#[test]
fn a_saved_input_precedes_the_combined_references() {
    let premises = super::Premises {
        literals: vec![(4, 0, 4), (5, 0, 5)],
        flags: Some("RegisterUnitId(97)"),
        ..Default::default()
    };
    let incoming = concat!(
        "0![]!4=0,5=0,10=6,11=0,!",
        "133~CopyI64~8.0.Use,9.0.Def,~1~4~[]~[]~[]~v6,;",
        "134~MaterializeI64{value:Unsigned(6)}~10.0.Def,~1~4~[]~[]~[]~7,v7,;",
        "135~MaterializeI64{value:Unsigned(0)}~11.0.Def,~1~4~[]~[]~[]~8,v8,;",
        "136~CopyI64~1.0.Use,92.0.Def,~4~4~[]~[]~[]~9,;",
        "137~CopyI64~4.0.Use,93.0.Def,~1~4~[]~[]~[]~9,;",
        "138~CopyI64~5.0.Use,94.0.Def,~1~4~[]~[]~[]~9,;",
        "139~CopyI64~9.0.Use,95.0.Def,~1~4~[]~[]~[]~9,;",
        "140~CopyI64~10.0.Use,96.0.Def,~1~4~[]~[]~[]~9,;",
        "141~CopyI64~11.0.Use,97.0.Def,~1~4~[]~[]~[]~9,;!1,4,5,8,!"
    );
    let placed = concat!(
        "213~CopyI64~8.0.Use,152.0.Def,~0~4~[]~[]~[]~;",
        "136~CopyI64~1.0.Use,92.0.Def,~0~4~[]~[]~[]~9,7,8,v6,v7,v8,;",
        "137~CopyI64~5.0.Use,93.0.Def,~0~4~[]~[]~[]~9,;",
        "140~MaterializeI64{value:Unsigned(6)}~96.0.Def,~0~4~[]~[]~[]~9,;",
        "138~CopyI64~93.0.Use,94.0.Def,~0~4~[]~[]~[]~9,;",
        "139~CopyI64~152.0.Use,95.0.Def,~0~4~[]~[]~[]~9,;",
        "141~CopyI64~93.0.Use,97.0.Def,~0~4~[]~[]~[]~9,;"
    );
    let graph = "rewrite 36 28 0,1,0,0/,0,1,2,0 0,1,1,2,3,1 input~0@0|Const(0)~1@4;input~0@0;input~0@0|input~0@0|Const(6)~1@4";
    let check =
        |text: &str| super::transfers::verify(&format!("{incoming}{text}"), 9, graph, &premises);
    check(placed).unwrap();
    for changed in [
        placed.replace("213~", "133~"),
        placed.replace("213~", "139~"),
        placed.replace("152.", "4."),
        placed.replace("8.0.Use", "1.0.Use"),
        placed.replace("152.0.Use", "8.0.Use"),
        placed.replace("~;136~", "~v6,;136~"),
        placed.replace("v6,", ""),
        placed.replace("v6,", "v6,v6,"),
        placed.replace("Unsigned(6)", "Unsigned(7)"),
        placed.replace("~;136~", "~9,7,8,v6,v7,v8,;136~").replace(
            "92.0.Def,~0~4~[]~[]~[]~9,7,8,v6,v7,v8,;",
            "92.0.Def,~0~4~[]~[]~[]~9,;",
        ),
    ] {
        assert!(check(&changed).is_err(), "{changed}");
    }
}

#[test]
fn folded_zero_must_feed_repeated_outputs_from_the_first_copy() {
    let premises = super::Premises {
        literals: vec![(5, 0, 5), (6, 0, 6)],
        flags: Some("RegisterUnitId(97)"),
        ..Default::default()
    };
    let row = concat!(
        "0![]!5=0,6=0,7=0,!",
        "0~MaterializeI64{value:Unsigned(0)}~7.0.Def,~1~4~[]~[]~[]~;",
        "1~CopyI64~5.0.Use,8.0.Def,~1~4~[]~[]~[]~;",
        "2~CopyI64~6.0.Use,9.0.Def,~1~4~[]~[]~[]~;",
        "3~CopyI64~7.0.Use,10.0.Def,~1~4~[]~[]~[]~;!5,6,!",
        "1~CopyI64~6.0.Use,8.0.Def,~0~4~[]~[]~[]~;",
        "2~CopyI64~8.0.Use,9.0.Def,~0~4~[]~[]~[]~;",
        "3~CopyI64~8.0.Use,10.0.Def,~0~4~[]~[]~[]~;"
    );
    let graph = "rewrite 16 12 1/,0,1 0,0,0 Const(0)~1@4;input~0@0;input~0@0";
    let check = |witness: &str| super::transfers::verify(witness, 4, graph, &premises);
    check(row).unwrap();
    assert!(check(&row.replace("Unsigned(0)", "Unsigned(1)")).is_err());
    assert!(check(&row.replace("3~CopyI64~8.", "3~CopyI64~9.")).is_err());
    assert!(check(&row.replace("1~CopyI64~6.", "1~CopyI64~5.")).is_err());
}

#[test]
fn transformed_select_requires_the_real_flag_arm_and_target() {
    use super::{Premises, verify};
    for (witness, graph, width, origins, tokens) in [
        (
            "0![RegisterUnitId(97),RegisterUnitId(100)]!2266=0,!3795~MaterializeI64{value:Unsigned(0)}~2266.0.Def,~1~4~[]~[]~[]~115,;3796~WrappingSubtractI64~2266.0.Use,2200.0.Use,2267.0.Def,~1~4~[]~[]~[]~115,;3797~SelectI64{condition:NotEqual}~2267.0.Use,2200.0.Use,2201.0.Def,~1~4~[RegisterUnitId(97)]~[]~[]~;3798~CopyI64~2201.0.Use,2202.0.Def,~1~4~[]~[]~[]~115,;!2200,!3798~SelectTransformedI64{condition:Equal,transform:Negate}~2200.0.Use,2200.0.Use,2202.0.Def,~0~4~[RegisterUnitId(97)]~[]~[]~115,;",
            "rewrite 16 4 1,-,0,-/,0 0 Select{transform:None,cond:NotEqual,true_val:_,false_val:_}~1@4,1,2;Select{transform:Some(Negate),cond:Equal,true_val:_,false_val:_}~1@4,2,2|Sub(_,_)~1@4,3,2|input~0@0|Const(0)~1@4",
            4,
            vec![],
            [0, 0, 0, 0],
        ),
        (
            "0![RegisterUnitId(97),RegisterUnitId(100)]!!427~SelectI64{condition:U64LessOrEqual}~243.0.Use,252.0.Use,230.0.Def,~1~4~[RegisterUnitId(97)]~[]~[]~12,;428~ExactAddI64Immediate{immediate:Unsigned(1),obligation:ObligationId(4),accepted_fact:AcceptedObligationFactIdentity([167,51,113,145,136,112,149,225,149,126,225,200,71,33,99,142,191,140,131,233,252,217,75,9,152,72,5,144,25,126,97,51])}~227.0.Use,244.0.Def,~1~4~[]~[]~[]~12,;429~SelectI64{condition:U64LessOrEqual}~244.0.Use,227.0.Use,231.0.Def,~2~4~[RegisterUnitId(97)]~[]~[]~;!243,252,227,!427~SelectI64{condition:U64LessOrEqual}~243.0.Use,252.0.Use,230.0.Def,~0~4~[RegisterUnitId(97)]~[]~[]~12,;429~SelectTransformedI64{condition:U64GreaterThan,transform:Increment}~227.0.Use,227.0.Use,231.0.Def,~0~4~[RegisterUnitId(97)]~[]~[]~;",
            "rewrite 12 8 0,1,0,0,-,0,-/,0,0,1 0,1 Select{transform:None,cond:U64LessOrEqual,true_val:_,false_val:_}~1@4,2,3|Select{transform:None,cond:U64LessOrEqual,true_val:_,false_val:_}~1@4,4,5;Select{transform:Some(Increment),cond:U64GreaterThan,true_val:_,false_val:_}~1@4,5,5|input~0@0|input~0@0|Add(_,_)~1@4,5,6;AddImm(_,1)~1@4,5|input~0@0|Const(1)~1@4",
            3,
            vec![],
            [1, 0, 0, 0],
        ),
        (
            "0![RegisterUnitId(97),RegisterUnitId(100)]!!1010~SelectI64{condition:NotEqual}~598.0.Use,572.0.Use,580.0.Def,~3~4~[RegisterUnitId(97)]~[]~[]~;1011~ExactAddI64Immediate{immediate:Unsigned(5),obligation:ObligationId(9),accepted_fact:AcceptedObligationFactIdentity([207,198,79,245,87,122,112,188,185,173,247,204,159,150,112,119,239,215,204,176,8,190,29,191,191,219,233,79,107,78,145,84])}~572.0.Use,599.0.Def,~1~4~[]~[]~[]~109,;1012~ExactAddI64Immediate{immediate:Unsigned(1),obligation:ObligationId(10),accepted_fact:AcceptedObligationFactIdentity([238,105,66,79,52,75,170,23,117,182,179,246,123,198,200,126,247,195,99,250,139,5,124,81,40,110,94,20,136,128,121,42])}~572.0.Use,600.0.Def,~1~4~[]~[]~[]~109,;1013~SelectI64{condition:NotEqual}~599.0.Use,600.0.Use,581.0.Def,~3~4~[RegisterUnitId(97)]~[]~[]~;!598,572,!1010~SelectI64{condition:NotEqual}~598.0.Use,572.0.Use,580.0.Def,~0~4~[RegisterUnitId(97)]~[]~[]~109,;1272~ExactAddI64Immediate{immediate:Unsigned(5),obligation:ObligationId(9),accepted_fact:AcceptedObligationFactIdentity([207,198,79,245,87,122,112,188,185,173,247,204,159,150,112,119,239,215,204,176,8,190,29,191,191,219,233,79,107,78,145,84])}~572.0.Use,740.0.Def,~0~4~[]~[]~[]~;1013~SelectTransformedI64{condition:NotEqual,transform:Increment}~740.0.Use,572.0.Use,581.0.Def,~0~4~[RegisterUnitId(97)]~[]~[]~;",
            "rewrite 16 12 0,1,0,0,1,-,-,-/,0,1 0,1 Select{transform:None,cond:NotEqual,true_val:_,false_val:_}~1@4,2,3|Select{transform:None,cond:NotEqual,true_val:_,false_val:_}~1@4,4,5;Select{transform:Some(Increment),cond:NotEqual,true_val:_,false_val:_}~1@4,4,3|input~0@0|input~0@0|Add(_,_)~1@4,3,6;AddImm(_,5)~1@4,3|Add(_,_)~1@4,3,7;AddImm(_,1)~1@4,3|Const(5)~1@4|Const(1)~1@4",
            4,
            vec![0],
            [2, 1, 0, 0],
        ),
    ] {
        let premises = Premises {
            exact_origins: origins,
            flags: Some("RegisterUnitId(97)"),
            ..Default::default()
        };
        let check = |text: &str, plan: &str| verify(text, width, plan, &premises, false);
        assert_eq!(check(witness, graph).unwrap(), tokens);
        assert!(
            check(
                &witness.replacen("RegisterUnitId(97)", "junkRegisterUnitId(97)", 1),
                graph
            )
            .is_err()
        );
        assert!(
            check(
                &witness.replacen("~4~[RegisterUnitId(97)]", "~3~[RegisterUnitId(97)]", 1),
                graph
            )
            .is_err()
        );
        assert!(check(&witness.replace("~[RegisterUnitId(97)]~", "~[]~"), graph).is_err());
        assert!(
            check(
                &witness.replace("~0~4~[RegisterUnitId(97)]", "~0~3~[RegisterUnitId(97)]"),
                graph
            )
            .is_err()
        );
        let changed = if witness.contains("transform:Increment") {
            "Negate"
        } else {
            "Increment"
        };
        let actual = if changed == "Increment" {
            "Negate"
        } else {
            "Increment"
        };
        assert!(check(&witness.replace(actual, changed), graph).is_err());
        assert!(check(witness, &graph.replace(actual, changed)).is_err());
        assert!(
            check(
                witness,
                &graph.replace("false_val:_}~1@4", "false_val:_}~1@3")
            )
            .is_err()
        );
        let wrong_target = Premises {
            flags: Some("RegisterUnitId(160)"),
            ..Default::default()
        };
        assert!(
            verify(
                &witness.replace("RegisterUnitId(97)", "RegisterUnitId(160)"),
                width,
                graph,
                &wrong_target,
                false
            )
            .is_err()
        );
        if witness.contains("740.0.Use,572.0.Use") {
            assert!(
                check(
                    &witness.replace("740.0.Use,572.0.Use", "572.0.Use,740.0.Use"),
                    graph
                )
                .is_err()
            );
        }
        if witness.contains("U64GreaterThan") {
            assert!(check(&witness.replace("U64GreaterThan", "U64LessOrEqual"), graph).is_err());
            assert!(
                check(
                    witness,
                    &graph.replace("cond:U64LessOrEqual", "cond:U64GreaterThan")
                )
                .is_err()
            );
        }
    }
}

#[test]
fn transformed_select_wraps_only_the_false_operand() {
    use super::{Algebra, Value};
    let mut algebra = Algebra::default();
    for (transform, input, result) in [("Increment", u64::MAX, 0), ("Negate", 1 << 63, 1 << 63)] {
        let original = [Value::literal(result), Value::literal(input)];
        let name = format!("SelectTransformedI64{{condition:NotEqual,transform:{transform}}}");
        assert_eq!(
            algebra.apply(&name, &original).unwrap(),
            Value::literal(result)
        );
    }
}

#[test]
fn x86_literal_prices_follow_the_word_even_when_both_prices_change() {
    let premises = super::Premises {
        flags: Some("RegisterUnitId(160)"),
        ..Default::default()
    };
    for (value, bits, price, latency) in [
        ("Unsigned(4294967295)", u32::MAX as u64, 5, 1),
        ("Unsigned(4294967296)", 1 << 32, 10, 2),
        ("Signed(-2147483649)", (-2147483649i64) as u64, 10, 2),
        ("Signed(-2147483648)", (-2147483648i64) as u64, 7, 1),
        ("Signed(-1)", u64::MAX, 7, 1),
        ("Unsigned(18446744073709551615)", u64::MAX, 7, 1),
    ] {
        let check = |row_price: u32, choice_price: u32, weight: u32| {
            let witness = format!(
                "0![RegisterUnitId(162)]!!77~MaterializeI64{{value:{value}}}~67.0.Def,~1~{row_price}~[]~[]~[]~197,v182,;!!="
            );
            let plan =
                format!("keep {row_price} {row_price} 0/ 0 Const({bits})~{weight}@{choice_price}");
            super::verify(&witness, 1, &plan, &premises, false)
        };
        check(price, price, latency).unwrap();
        let wrong = if price == 7 { 10 } else { 7 };
        assert!(check(wrong, wrong, latency).is_err(), "coordinated {value}");
        assert!(check(price, wrong, latency).is_err(), "choice {value}");
        assert!(check(price, price, 3 - latency).is_err(), "latency {value}");
    }
}

#[test]
fn a_shared_literal_needs_its_action_and_both_source_leaves() {
    for (bits, price, latency) in [(7, 5, 1), (u64::MAX, 7, 1), (1 << 32, 10, 2)] {
        let premises = super::Premises {
            literals: vec![(1, bits, 0), (2, bits, 0)],
            flags: Some("RegisterUnitId(160)"),
            ..Default::default()
        };
        let check = |text: &str, plan: &str| super::verify(text, 1, plan, &premises, false);
        let literal = format!("Const({bits})~{latency}@{price}");
        let graph = format!("keep 6 6 0,1/,0,0 0 Sub(_,_)~1@6,1,1|{literal};input~0@0;input~0@0");
        check(SUBTRACT, &graph).unwrap();
        let missing = "keep 6 6 0,0/,0,0 0 Sub(_,_)~1@6,1,1|input~0@0;input~0@0";
        assert!(check(SUBTRACT, missing).is_err());
        let folded = format!("keep 6 6 0,0/ 0 Sub(_,_)~1@6,1,1|{literal}");
        assert!(check(&SUBTRACT.replace("!1,2,!", "!!"), &folded).is_err());
    }
}

#[test]
fn folded_result_cannot_erase_the_independent_binary_choice() {
    for (kind, action, result, bytes) in [
        ("WrappingSubtractI64", "Sub(_,_)~1", 0, 6),
        ("WrappingAddI64", "Add(_,_)~1", 14, 4),
        ("WrappingMultiplyI64", "Mul(_,_)~3", 49, 7),
        ("BitwiseXorI64", "Xor(_,_)~1", 0, 6),
    ] {
        for (flags, price, literal) in [
            ("RegisterUnitId(160)", bytes, 5),
            ("RegisterUnitId(97)", 4, 4),
        ] {
            let premises = super::Premises {
                literals: vec![(1, 7, 0), (2, 7, 0)],
                flags: Some(flags),
                ..Default::default()
            };
            let witness = SUBTRACT
                .replace("WrappingSubtractI64", kind)
                .replace("~6~", &format!("~{price}~"));
            let witness = if price == 4 {
                witness.replace("[RegisterUnitId(160)]", "[]")
            } else {
                witness
            };
            let root = format!("keep {price} {price}");
            let folded = format!("Const({result})~1@{literal}");
            let choice = format!("{action}@{price},1,1");
            let plan = format!(
                "{root} 0,1/,0,0 0 {folded};{choice}|Const(7)~1@{literal};input~0@0;input~0@0"
            );
            let check = |text: &str, plan: &str| super::verify(text, 1, plan, &premises, false);
            check(&witness, &plan).unwrap();
            let duplicate = plan.replace(&choice, &format!("{choice};{action}@1,1,1"));
            assert!(check(&witness, &duplicate).is_err());
            let clobbers = if price == 4 {
                witness.replace("~[]~;", "~[RegisterUnitId(160)]~;")
            } else {
                witness.replace("[RegisterUnitId(160)]", "[]")
            };
            assert!(check(&clobbers, &plan).is_err());
            let deleted = witness.replace("!1,2,!", "!!");
            assert!(
                check(&deleted, &format!("{root} 0/ 0 {folded}")).is_err(),
                "missing {kind}"
            );
            assert!(
                check(
                    &witness,
                    &plan.replace(&choice, &format!("{action}@99,1,1"))
                )
                .is_err()
            );
            let split = format!(
                "{root} 0,-,-/ 0 {folded};{action}@{price},1,2|Const(7)~1@{literal}|Const(7)~1@{literal}"
            );
            assert!(check(&deleted, &split).is_err());
        }
    }
}

#[test]
fn binary_result_can_share_an_input_only_with_an_independent_identity() {
    let premises = super::Premises {
        literals: vec![(1, 0, 0)],
        flags: Some("RegisterUnitId(160)"),
        ..Default::default()
    };
    let collapsed = "keep 6 6 0/,0 0 input~0@0";
    for (operation, source, other) in [("BitwiseAndI64", 1, 2), ("BitwiseOrI64", 2, 1)] {
        let witness = SUBTRACT.replace("WrappingSubtractI64", operation);
        let check = |register| {
            let row = witness.replace("!1,2,!", &format!("!{register},!"));
            super::verify(&row, 1, collapsed, &premises, false)
        };
        check(source).unwrap();
        assert!(check(other).is_err());
    }

    let shared = super::Premises {
        literals: vec![(1, 7, 0), (2, 7, 0)],
        ..premises
    };
    let single = SUBTRACT
        .replace("WrappingSubtractI64", "BitwiseAndI64")
        .replace("!1,2,!", "!1,!");
    assert!(super::verify(&single, 1, collapsed, &shared, false).is_err());
    assert!(super::verify(SUBTRACT, 1, GRAPH, &shared, false).is_err());
}

#[test]
fn signed_literal_requires_the_sign_extended_immediate_price() {
    let flags = Some("RegisterUnitId(160)");
    let kind = "MaterializeI64{value:Signed(-3196)}";
    let witness = |bytes| format!("0~{kind}~1.0.Def,~1~{bytes}~[]~[]~[]~;");
    assert!(super::rows(&witness(7), "0", "[]", flags).is_ok());
    assert!(matches!(
        super::rows(&witness(10), "0", "[]", flags),
        Err(Invalid("literal instruction cost"))
    ));
}

#[test]
fn indexed_exact_discharge_checks_operands_before_arithmetic() {
    let digest = [17u8; 32].map(|byte| byte.to_string()).join(",");
    let mut algebra = super::Algebra::default();
    let input = algebra.input(4);
    let mask = algebra
        .apply("BitwiseAndI64Mask{width:4}", std::slice::from_ref(&input))
        .unwrap();
    let shifted = algebra
        .apply("AddImm(_,1)", std::slice::from_ref(&mask))
        .unwrap();
    algebra.range(4, 0, 15);
    let check = |kind, left: &super::Value, right: &super::Value, expected| {
        let name = format!(
            "Exact{kind}I64{{obligation:ObligationId(3),accepted_fact:AcceptedObligationFactIdentity([{digest}])}}"
        );
        let fact = || super::facts::decode(&name, vec![left.clone(), right.clone()]).unwrap();
        use super::ExactCarrier::{Fixed, Unknown};
        let compare = |carriers: &[super::ExactCarrier], index| {
            super::facts::compare_indexed(
                vec![fact(), fact()],
                vec![fact()],
                &[index],
                &algebra,
                carriers,
            )
        };
        assert_eq!(compare(&[Fixed, Unknown], 1), Ok([2, 1, 0, expected]));
        assert_eq!(compare(&[Fixed, Unknown], 0), Ok([2, 1, 0, 0]));
        assert_eq!(compare(&[], 1), Ok([2, 1, 0, 0]));
        assert!(compare(&[Fixed], 1).is_err());
    };
    let literal = super::Value::literal;
    check("Add", &mask, &literal(112), 1);
    check("Add", &mask, &literal(113), 0);
    check("Add", &shifted, &literal(2), 1);
    check("Add", &input, &literal(1), 0);
    check("Add", &literal(u64::MAX), &literal(1), 0);
    check("Subtract", &literal(15), &mask, 1);
    check("Subtract", &literal(14), &mask, 0);
    check("Multiply", &mask, &literal(8), 1);
    check("Multiply", &mask, &literal(9), 0);
}

#[test]
fn opaque_gpr_image_address_and_byte_view_address_verify_and_reject_mutations() {
    let image_witness = "0![]!!0~ImageAddress{reference:ByteLiteral{operation:OperationId(1),place:PlaceId(2)}}~0.0.Def,~1~8~[]~[]~[]~1,;!!=";
    let image_keep = "keep 8 8 0/ 0 Gpr(ImageAddress{reference:ByteLiteral{operation:OperationId(1),place:PlaceId(2)}})~1@8";
    assert_eq!(
        super::check_evidence(image_witness, 1, image_keep),
        Ok([0, 0, 0, 0])
    );
    let wrong_image = "keep 8 8 0/ 0 Gpr(ImageAddress{reference:ByteLiteral{operation:OperationId(9),place:PlaceId(2)}})~1@8";
    assert!(super::check_evidence(image_witness, 1, wrong_image).is_err());

    let view_witness = "0![]!!0~ByteViewAddress~1.0.Use,2.0.Use,3.0.Def,~1~4~[]~[]~[]~;!1,2,!=";
    let view_keep = "keep 4 4 0,0,0/,0,0 0 Gpr(ByteViewAddress)~1@4,1,2|input~0@0|input~0@0";
    assert_eq!(
        super::check_evidence(view_witness, 1, view_keep),
        Ok([0, 0, 0, 0])
    );
    // Non-commutative: swapping `(base, offset)` must fail closed.
    let swapped_view = "keep 4 4 0,0,0/,0,0 0 Gpr(ByteViewAddress)~1@4,2,1|input~0@0|input~0@0";
    assert!(super::check_evidence(view_witness, 1, swapped_view).is_err());
    // Must not collapse with scalar addition.
    let forged_add =
        "keep 4 4 0,0,0/,0,0 0 Gpr(ByteViewAddress)~1@4,1,2;Add(_,_)~1@4,1,2|input~0@0|input~0@0";
    assert!(super::check_evidence(view_witness, 1, forged_add).is_err());
}
