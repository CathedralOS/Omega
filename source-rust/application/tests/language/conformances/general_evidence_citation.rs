// We verify checked mathematical evidence citations in trait operation records and
// ordinary data records, including refusal of wrong encoders, extra premises,
// mutable resets, value-returning machines, literals, and missing fields.

use crate::program;

const PROOF_PRELUDE: &str = "use {omega}/language/core/proof/foundation.omg as proof;\n\
let positive_number(value: u32): |proof|::Strict<0> = value > 0u32;\n";

const POSITIVE_CODEC_PRELUDE: &str = "use {omega}/language/core/proof/foundation.omg as proof;\n\
let positive_number(value: u32): |proof|::Strict<0> = value > 0u32;\n\
trait PositiveCodec {\n\
    machine encode(value: u32) -> u32 reaches none;\n\
    positive [erased]: (value: u32) -> positive_number(encode(value));\n\
}\n\
machine encode_one(value: u32) -> u32 satisfies PositiveCodec::encode reaches none ensures result == 1u32 { 1u32 }\n";

fn assert_check_refused(source: &str, expected_fragment: Option<&str>) {
    let (output, report) = program::invoke(source, &["--check"]);
    assert!(!output.status.success(), "{report}");
    if let Some(fragment) = expected_fragment {
        assert!(report.contains(fragment), "{report}");
    }
}

#[test]
fn trait_operation_record_and_ordinary_data_record_accept_checked_evidence_citations() {
    let positive_source = format!(
        "{POSITIVE_CODEC_PRELUDE}\
         let above_limit(limit: u32, value: u32): |proof|::Strict<0> = value > limit;\n\
         machine prove_positive_a(value: u32) reaches none ensures positive_number(encode_one(value)) {{}}\n\
         machine prove_positive_b(value: u32) reaches none ensures positive_number(encode_one(value)) {{}}\n\
         data BoundEvidence {{ value: u32; positive [erased]: (value: u32) -> positive_number(encode_one(value)); }}\n\
         data AboveZeroEvidence {{ value: u32; above [erased]: (value: u32) -> above_limit(0u32, encode_one(value)); }}\n\
         machine main() crashes? Trap {{\n\
             let codec_a: PositiveCodec = PositiveCodec {{ encode: encode_one, positive: prove_positive_a }};\n\
             let codec_b: PositiveCodec = PositiveCodec {{ encode: encode_one, positive: prove_positive_b }};\n\
             let evidence: BoundEvidence = BoundEvidence {{ value: invoke codec_a.encode(41u32), positive: prove_positive_a }};\n\
             let above_evidence: AboveZeroEvidence = AboveZeroEvidence {{ value: invoke codec_b.encode(99u32), above: prove_positive_b }};\n\
             transition evidence.value == 1u32 && above_evidence.value == 1u32 {{ true -> done(), false -> wrong() }}\n\
             machine done() {{}}\n\
             machine wrong() crashes? Trap {{ crash Trap; }}\n\
         }}\n"
    );
    program::assert_silent_return(&positive_source);
}

#[test]
fn general_evidence_citation_rejects_wrong_encoder_extra_premise_and_operational_reset() {
    const MISMATCH_DIAGNOSTIC: &str =
        "evidence field citation does not establish its declared mathematical type";
    let cases: [(&str, &str, Option<&str>); 7] = [
        // Negative twin 1: wrong-encoder evidence in a trait operation record.
        (
            POSITIVE_CODEC_PRELUDE,
            "machine encode_zero(value: u32) -> u32 satisfies PositiveCodec::encode reaches none ensures result == 0u32 { 0u32 }\n\
             machine prove_positive(value: u32) reaches none ensures positive_number(encode_one(value)) {}\n\
             machine main() { let _codec: PositiveCodec = PositiveCodec { encode: encode_zero, positive: prove_positive }; }\n",
            Some(MISMATCH_DIAGNOSTIC),
        ),
        // Negative twin 2: mismatched bound in an ordinary data record.
        (
            PROOF_PRELUDE,
            "let above_limit(limit: u32, value: u32): |proof|::Strict<0> = value > limit;\n\
             machine encode_one(value: u32) -> u32 reaches none ensures result == 1u32 { 1u32 }\n\
             machine prove_positive(value: u32) reaches none ensures positive_number(encode_one(value)) {}\n\
             data AboveTwoEvidence { value: u32; above [erased]: (value: u32) -> above_limit(2u32, encode_one(value)); }\n\
             machine main() { let _ev: AboveTwoEvidence = AboveTwoEvidence { value: 1u32, above: prove_positive }; }\n",
            Some(MISMATCH_DIAGNOSTIC),
        ),
        // Negative twin 3: unaccounted premise on cited theorem.
        (
            POSITIVE_CODEC_PRELUDE,
            "machine prove_positive_conditional(value: u32) reaches none requires value > 0u32 ensures positive_number(encode_one(value)) {}\n\
             machine main() { let _codec: PositiveCodec = PositiveCodec { encode: encode_one, positive: prove_positive_conditional }; }\n",
            Some(MISMATCH_DIAGNOSTIC),
        ),
        // Negative twin 4: operational reset through @mutable cannot supply mathematical evidence.
        (
            POSITIVE_CODEC_PRELUDE,
            "machine reset_value(value: @mutable u32) reaches none { $value = 1u32; }\n\
             machine main() { let _codec: PositiveCodec = PositiveCodec { encode: encode_one, positive: reset_value }; }\n",
            None,
        ),
        // Negative twin 5: result-returning machine cannot substitute for logical evidence.
        (
            POSITIVE_CODEC_PRELUDE,
            "machine returns_value(value: u32) -> u32 reaches none ensures positive_number(encode_one(value)) { 1u32 }\n\
             machine main() { let _codec: PositiveCodec = PositiveCodec { encode: encode_one, positive: returns_value }; }\n",
            None,
        ),
        // Negative twin 6: non-machine literal cannot supply mathematical evidence.
        (
            PROOF_PRELUDE,
            "data BoundEvidence { positive [erased]: (value: u32) -> positive_number(value); }\n\
             machine main() { let _ev: BoundEvidence = BoundEvidence { positive: 1u32 }; }\n",
            Some("mathematical evidence field initializer must cite a checked machine"),
        ),
        // Negative twin 7: omitting a mathematical evidence field rejects.
        (
            POSITIVE_CODEC_PRELUDE,
            "machine main() { let _codec: PositiveCodec = PositiveCodec { encode: encode_one }; }\n",
            None,
        ),
    ];
    for (prelude, body, expected_fragment) in cases {
        assert_check_refused(&format!("{prelude}{body}"), expected_fragment);
    }
}
