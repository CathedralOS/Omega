// Unit tests for AArch64 flat mixed scalar/vector literal transfer verification.
use super::super::verify;
use crate::aegraph::byte_site_replay::Coverage;

#[test]
fn internal_low_literal_requires_a_producer_and_every_occurrence() {
    let witness = concat!(
        "0![]!11=2,11=2,!",
        "15~MaterializeI64{value:Unsigned(2)}~11.0.Def,~2~4~[]~[]~[]~;",
        "16~PackedMaterializeZero~32.2.Def,~2~4~[]~[]~[]~;",
        "17~CopyI64~11.0.Use,12.0.Def,~1~4~[]~[]~[]~;",
        "18~CopyI64~11.0.Use,13.0.Def,~1~4~[]~[]~[]~;!!",
        "16~PackedMaterializeZero~32.2.Def,~0~4~[]~[]~[]~;",
        "17~MaterializeI64{value:Unsigned(2)}~12.0.Def,~0~4~[]~[]~[]~;",
        "18~CopyI64~12.0.Use,13.0.Def,~0~4~[]~[]~[]~;"
    );
    let graph = "rewrite 16 12 0,0/ 0,1,1 VecZero~1@4|Const(2)~1@4";
    verify(2, witness, 4, graph).unwrap();
    for changed in [
        witness.replace("11=2,11=2,", "11=2,"),
        witness.replace("11=2,11=2,", "11=2,11=0,"),
        witness.replace("11=2,", "12=2,"),
        witness.replacen("Unsigned(2)", "Unsigned(3)", 1),
        witness.replace("Unsigned(2)}~12", "Unsigned(3)}~12"),
        witness.replace("18~CopyI64~12", "18~CopyI64~11"),
        witness.replace("18~CopyI64~12", "18~CopyI64~32"),
        witness.replace("17~Materialize", "15~Materialize"),
        witness.replace("~0~4~", "~0~3~"),
        witness.replace("~0~4~[]", "~0~4~[RegisterUnitId(160)]"),
    ] {
        assert_ne!(changed, witness);
        assert!(verify(2, &changed, 4, graph).is_err());
    }
    for changed in [
        graph.replace("Const(2)", "Const(0)"),
        graph.replace("VecZero", "Const(0)"),
        graph.replace("0,1,1 ", "0,0,1 "),
        graph.replace("~1@4", "~1@3"),
        graph.replace("0,0/", "0,1/"),
    ] {
        assert_ne!(changed, graph);
        assert!(verify(2, witness, 4, &changed).is_err());
    }
}

#[test]
fn a_vector_copy_and_a_scalar_literal_keep_their_distinct_input_kinds() {
    let witness = concat!(
        "0![]!1=16,!",
        "7~PackedCopy128Reg~9.2.Use,10.2.Def,~1~4~[]~[]~[]~;",
        "8~CopyI64~3.0.Use,4.0.Def,~0~4~[]~[]~[]~;",
        "9~CopyI64~1.0.Use,5.0.Def,~1~4~[]~[]~[]~;!9,1,!",
        "7~PackedCopy128Reg~9.2.Use,10.2.Def,~0~4~[]~[]~[]~;",
        "9~CopyI64~1.0.Use,5.0.Def,~0~4~[]~[]~[]~;"
    );
    let graph = "rewrite 12 8 0,1/,0,1 0,1 vector~0@0|Const(16)~1@4;input~0@0";
    verify(2, witness, 3, graph).unwrap();
    for changed in [
        witness.replace("!1=16,", "!9=16,1=16,"),
        witness.replace("!9,1,", "!1,9,"),
        witness.replace("!9,1,", "!9,3,1,"),
        witness.replace("1.0.Use,5.0.Def,~0", "3.0.Use,5.0.Def,~0"),
        witness.replace("1.0.Use,5.0.Def,~0", "9.0.Use,5.0.Def,~0"),
        witness.replace("9.2.Use,10.2.Def,~0", "1.2.Use,10.2.Def,~0"),
    ] {
        assert_ne!(changed, witness);
        assert!(verify(2, &changed, 3, graph).is_err());
    }
    for changed in [
        graph.replace("vector", "input"),
        graph.replace("0,1/", "0,0/"),
        graph.replace("Const(16)~1@4;", ""),
        graph.replace(",0,1 ", ",1,0 "),
    ] {
        assert_ne!(changed, graph);
        assert!(verify(2, witness, 3, &changed).is_err());
    }
}

#[test]
fn a_second_demand_for_vector_zero_needs_a_packed_transfer_from_the_first() {
    let witness = concat!(
        "0![]!1=0,!",
        "7~PackedMaterializeZero~10.2.Def,~1~4~[]~[]~[]~;",
        "8~PackedMaterializeZero~11.2.Def,~1~4~[]~[]~[]~;",
        "9~CopyI64~1.0.Use,5.0.Def,~1~4~[]~[]~[]~;!1,!",
        "7~PackedMaterializeZero~10.2.Def,~0~4~[]~[]~[]~;",
        "8~PackedCopy128Reg~10.2.Use,11.2.Def,~0~4~[]~[]~[]~;",
        "9~CopyI64~1.0.Use,5.0.Def,~0~4~[]~[]~[]~;"
    );
    let graph = "rewrite 12 12 0,1/,2 0,0,1 VecZero~1@4|Const(0)~1@4;input~0@0";
    verify(2, witness, 3, graph).unwrap();
    for altered in [
        "CopyI64~10.0.Use,11.0.Def",
        "CopyI64~1.0.Use,11.0.Def",
        "PackedCopy128Reg~1.2.Use,11.2.Def",
        "PackedCopy128Reg~10.2.Use,11.0.Def",
        "PackedMaterializeZero~11.2.Def",
    ] {
        let changed = witness.replace("PackedCopy128Reg~10.2.Use,11.2.Def", altered);
        assert_ne!(changed, witness);
        assert!(verify(2, &changed, 3, graph).is_err());
    }
}

#[test]
fn equal_external_bits_still_require_the_latest_input_and_its_primary_copy() {
    let registers = (0..7)
        .map(|index| {
            if index == 2 {
                "2~2~Integer(IntegerType{kind:Fixed(Bits(128)),sign:Unsigned})~Scratch~None~None~;"
                    .to_string()
            } else {
                format!("{index}~0~u64~Scratch~None~None~;")
            }
        })
        .collect::<String>();
    let inventory = format!(
        "DAGPASS2 1 Aarch64 7 b0,b1,p2,p3,p4,p5,t6, {registers}!MaterializeI64{{value:Unsigned(1)}}~~0,~;MaterializeI64{{value:Unsigned(1)}}~~1,~;PackedMaterializeZero~~2,~;CopyI64~3,~4,~;CopyI64~0,~5,~;CopyI64~1,~6,~;~~~;!u2,u5,u6,"
    );
    let witness = concat!(
        "DAGBYTES5 Aarch64 1 0 2 4 - 0![]!0=1,1=1,!",
        "2~PackedMaterializeZero~2.2.Def,~1~4~[]~[]~[]~;",
        "3~CopyI64~3.0.Use,4.0.Def,~0~4~[]~[]~[]~;",
        "4~CopyI64~0.0.Use,5.0.Def,~1~4~[]~[]~[]~;",
        "5~CopyI64~1.0.Use,6.0.Def,~1~4~[]~[]~[]~;!0,1,!",
        "2~PackedMaterializeZero~2.2.Def,~0~4~[]~[]~[]~;",
        "4~CopyI64~1.0.Use,5.0.Def,~0~4~[]~[]~[]~;",
        "5~CopyI64~5.0.Use,6.0.Def,~0~4~[]~[]~[]~; ",
        "rewrite 16 12 0,1/,1,2 0,1,1 VecZero~1@4|Const(1)~1@4;input~0@0;input~0@0"
    );
    let replay = |inventory: &str, observation: &str| {
        let mut coverage = Coverage::default();
        coverage.read(inventory);
        coverage.read(observation);
        (coverage.packed, coverage.correspondence)
    };
    assert_eq!(replay(&inventory, witness), (1, [1, 0]));
    for changed in [
        witness.replace("!0,1,!", "!1,0,!"),
        witness.replace("4~CopyI64~1.", "4~CopyI64~0."),
        witness.replace("4~CopyI64~1.", "4~CopyI64~3."),
        witness.replace("5~CopyI64~5.", "5~CopyI64~1."),
        witness.replace("1=1,", "1=2,"),
        witness.replace("0,1/,1,2", "0,2/,1,2"),
        witness.replace("0,1/,1,2", "0,1/,2,1"),
        witness.replace("1,1 VecZero", "1,0 VecZero"),
        witness.replace("Const(1)", "Const(0)"),
        witness.replace(";input~0@0;input~0@0", ";input~0@0"),
    ] {
        assert_ne!(changed, witness);
        assert!(std::panic::catch_unwind(|| replay(&inventory, &changed)).is_err());
    }
    let wrong = inventory.replacen("Unsigned(1)", "Unsigned(2)", 1);
    assert!(std::panic::catch_unwind(|| replay(&wrong, witness)).is_err());
}
