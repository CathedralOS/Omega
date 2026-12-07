//! General evidence citation in trait operation records and ordinary data
//! records (`wiki/spec/proofs/mathematical_bindings.md`, "Logical hypotheses
//! and machine use"; `wiki/drafts/designs/operation_record_implementations.md`,
//! "Explicit evidence construction").

use crate::program;

#[test]
fn trait_operation_record_and_ordinary_data_record_accept_checked_evidence_citations() {
    let positive = r#"
use {omega}/language/core/proof/foundation.omg as proof;

let positive_number(value: u32): |proof|::Strict<0> = value > 0u32;
let above_limit(limit: u32, value: u32): |proof|::Strict<0> = value > limit;

trait PositiveCodec {
    machine encode(value: u32) -> u32 reaches none;
    positive [erased]: (value: u32) -> positive_number(encode(value));
}

machine encode_one(value: u32) -> u32
    satisfies PositiveCodec::encode
    reaches none
    ensures result == 1u32
{ 1u32 }

machine prove_positive_a(value: u32)
    reaches none
    ensures positive_number(encode_one(value))
{}

machine prove_positive_b(value: u32)
    reaches none
    ensures positive_number(encode_one(value))
{}

data BoundEvidence {
    value: u32;
    positive [erased]: (value: u32) -> positive_number(encode_one(value));
}

data AboveZeroEvidence {
    value: u32;
    above [erased]: (value: u32) -> above_limit(0u32, encode_one(value));
}

machine main() crashes? Trap {
    let codec_a: PositiveCodec = PositiveCodec {
        encode: encode_one,
        positive: prove_positive_a,
    };
    let codec_b: PositiveCodec = PositiveCodec {
        encode: encode_one,
        positive: prove_positive_b,
    };
    let ev: BoundEvidence = BoundEvidence {
        value: codec_a.encode(41u32),
        positive: prove_positive_a,
    };
    let above_ev: AboveZeroEvidence = AboveZeroEvidence {
        value: codec_b.encode(99u32),
        above: prove_positive_b,
    };
    transition ev.value == 1u32 && above_ev.value == 1u32 {
        true -> done(),
        false -> wrong(),
    }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}
"#;
    program::assert_silent_return(positive);
}

#[test]
fn general_evidence_citation_rejects_wrong_encoder_extra_premise_and_operational_reset() {
    // Negative twin 1: wrong-encoder evidence in a trait operation record.
    let wrong_encoder_trait = r#"
use {omega}/language/core/proof/foundation.omg as proof;

let positive_number(value: u32): |proof|::Strict<0> = value > 0u32;

trait PositiveCodec {
    machine encode(value: u32) -> u32 reaches none;
    positive [erased]: (value: u32) -> positive_number(encode(value));
}

machine encode_one(value: u32) -> u32
    satisfies PositiveCodec::encode
    reaches none
    ensures result == 1u32
{ 1u32 }

machine encode_zero(value: u32) -> u32
    satisfies PositiveCodec::encode
    reaches none
    ensures result == 0u32
{ 0u32 }

machine prove_positive(value: u32)
    reaches none
    ensures positive_number(encode_one(value))
{}

machine main() {
    let _codec: PositiveCodec = PositiveCodec {
        encode: encode_zero,
        positive: prove_positive,
    };
}
"#;
    let (output, report) = program::invoke(wrong_encoder_trait, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report
            .contains("evidence field citation does not establish its declared mathematical type"),
        "{report}"
    );

    // Negative twin 2: mismatched bound in an ordinary data record.
    let wrong_bound_data = r#"
use {omega}/language/core/proof/foundation.omg as proof;

let positive_number(value: u32): |proof|::Strict<0> = value > 0u32;
let above_limit(limit: u32, value: u32): |proof|::Strict<0> = value > limit;

machine encode_one(value: u32) -> u32
    reaches none
    ensures result == 1u32
{ 1u32 }

machine prove_positive(value: u32)
    reaches none
    ensures positive_number(encode_one(value))
{}

data AboveTwoEvidence {
    value: u32;
    above [erased]: (value: u32) -> above_limit(2u32, encode_one(value));
}

machine main() {
    let _ev: AboveTwoEvidence = AboveTwoEvidence {
        value: 1u32,
        above: prove_positive,
    };
}
"#;
    let (output, report) = program::invoke(wrong_bound_data, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report
            .contains("evidence field citation does not establish its declared mathematical type"),
        "{report}"
    );

    // Negative twin 3: unaccounted premise on cited theorem.
    let extra_premise = r#"
use {omega}/language/core/proof/foundation.omg as proof;

let positive_number(value: u32): |proof|::Strict<0> = value > 0u32;

trait PositiveCodec {
    machine encode(value: u32) -> u32 reaches none;
    positive [erased]: (value: u32) -> positive_number(encode(value));
}

machine encode_one(value: u32) -> u32
    satisfies PositiveCodec::encode
    reaches none
    ensures result == 1u32
{ 1u32 }

machine prove_positive_conditional(value: u32)
    reaches none
    requires value > 0u32
    ensures positive_number(encode_one(value))
{}

machine main() {
    let _codec: PositiveCodec = PositiveCodec {
        encode: encode_one,
        positive: prove_positive_conditional,
    };
}
"#;
    let (output, report) = program::invoke(extra_premise, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report
            .contains("evidence field citation does not establish its declared mathematical type"),
        "{report}"
    );

    // Negative twin 4: operational reset through @mutable cannot supply mathematical evidence.
    let operational_reset = r#"
use {omega}/language/core/proof/foundation.omg as proof;

let positive_number(value: u32): |proof|::Strict<0> = value > 0u32;

trait PositiveCodec {
    machine encode(value: u32) -> u32 reaches none;
    positive [erased]: (value: u32) -> positive_number(encode(value));
}

machine encode_one(value: u32) -> u32
    satisfies PositiveCodec::encode
    reaches none
    ensures result == 1u32
{ 1u32 }

machine reset_value(value: @mutable u32)
    reaches none
{
    $value = 1u32;
}

machine main() {
    let _codec: PositiveCodec = PositiveCodec {
        encode: encode_one,
        positive: reset_value,
    };
}
"#;
    let (output, report) = program::invoke(operational_reset, &["--check"]);
    assert!(!output.status.success(), "{report}");

    // Negative twin 5: result-returning machine cannot substitute for logical evidence.
    let result_returning = r#"
use {omega}/language/core/proof/foundation.omg as proof;

let positive_number(value: u32): |proof|::Strict<0> = value > 0u32;

trait PositiveCodec {
    machine encode(value: u32) -> u32 reaches none;
    positive [erased]: (value: u32) -> positive_number(encode(value));
}

machine encode_one(value: u32) -> u32
    satisfies PositiveCodec::encode
    reaches none
    ensures result == 1u32
{ 1u32 }

machine returns_value(value: u32) -> u32
    reaches none
    ensures positive_number(encode_one(value))
{ 1u32 }

machine main() {
    let _codec: PositiveCodec = PositiveCodec {
        encode: encode_one,
        positive: returns_value,
    };
}
"#;
    let (output, report) = program::invoke(result_returning, &["--check"]);
    assert!(!output.status.success(), "{report}");

    // Negative twin 6: non-machine literal cannot supply mathematical evidence.
    let literal_supply = r#"
use {omega}/language/core/proof/foundation.omg as proof;

let positive_number(value: u32): |proof|::Strict<0> = value > 0u32;

data BoundEvidence {
    positive [erased]: (value: u32) -> positive_number(value);
}

machine main() {
    let _ev: BoundEvidence = BoundEvidence {
        positive: 1u32,
    };
}
"#;
    let (output, report) = program::invoke(literal_supply, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("mathematical evidence field initializer must cite a checked machine"),
        "{report}"
    );

    // Negative twin 7: omitting a mathematical evidence field rejects.
    let missing_field = r#"
use {omega}/language/core/proof/foundation.omg as proof;

let positive_number(value: u32): |proof|::Strict<0> = value > 0u32;

trait PositiveCodec {
    machine encode(value: u32) -> u32 reaches none;
    positive [erased]: (value: u32) -> positive_number(encode(value));
}

machine encode_one(value: u32) -> u32
    satisfies PositiveCodec::encode
    reaches none
    ensures result == 1u32
{ 1u32 }

machine main() {
    let _codec: PositiveCodec = PositiveCodec {
        encode: encode_one,
    };
}
"#;
    let (output, report) = program::invoke(missing_field, &["--check"]);
    assert!(!output.status.success(), "{report}");
}
