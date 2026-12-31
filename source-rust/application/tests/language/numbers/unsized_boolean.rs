// Integration tests for width-independent unsized `bool` (#30683, owner decision #30673):
// distinctness from `bool<N>` and integers, truth-preserving `as bool` / `as bool<N>`
// conversions (including raw 0x80 read without write-back and canonical 0x01 storage),
// Psi/native agreement across internal calls and branches, preservation of unsized
// identity through published Psi artifacts, and refusals for layout/integer/proof/ABI misuse.

use super::program;
use semantic_vocabulary::{BooleanWidth, ScalarType};
use terminal_codec::CanonicalTerminalArtifact;

const INTEGER_IMPORT: &str = "use {omega}/language/core/numeric/integer.omg;\n";

#[test]
fn unsized_bool_is_distinct_across_predicates_generics_and_type_queries() {
    let source = format!(
        r"{INTEGER_IMPORT}
let is_above(value: u32, limit: u32): bool = value > limit;

machine greater(left: u32, right: u32) -> bool
    ensures result == is_above(left, right)
{{
    left > right
}}

machine identity<T>(value: T) -> T {{
    value
}}

machine below<const Width: u64>(value: u32, limit: u32) -> bool<Width>
    requires Width > 0u64
{{
    value < limit
}}

machine overloaded(flag: bool) -> u8 {{
    transition flag {{
        true -> 1u8,
        false -> 2u8,
    }}
}}

machine overloaded(flag: bool8) -> u8 {{
    transition flag {{
        true -> 3u8,
        false -> 4u8,
    }}
}}

machine main() crashes? Trap {{
    let unsized_true: bool = greater(9u32, 4u32);
    let unsized_false: bool = greater(2u32, 7u32);
    let generic_true: bool = identity::<bool>(unsized_true);
    let generic_false: bool = identity::<bool>(unsized_false);
    let byte_true: bool8 = true;
    let byte_false: bool<8> = false;
    let bit_true: bool1 = below::<1u64>(1u32, 5u32);
    let wide_false: bool<16> = below::<16u64>(9u32, 5u32);

    let integer_queries_are_false: bool =
        !|integer|::is_integer::<bool>()
        && !|integer|::is_signed_integer::<bool>()
        && !|integer|::is_unsigned_integer::<bool>()
        && !|integer|::is_fixed_width_integer::<bool>();

    match generic_true
        && !generic_false
        && bit_true
        && !wide_false
        && integer_queries_are_false
        && overloaded(generic_true) == 1u8
        && overloaded(generic_false) == 2u8
        && overloaded(byte_true) == 3u8
        && overloaded(byte_false) == 4u8
    {{
        true -> {{}},
        false -> {{ crash Trap; }},
    }};
}}
"
    );
    program::assert_silent_return(&source);
}

#[test]
fn boolean_casts_preserve_truth_store_canonical_bytes_and_check_domains() {
    let source = r"
domain bool::Active requires self;
domain bool8::Enabled requires self;

machine negate(flag: bool) -> bool {
    !flag
}

machine main() crashes? Trap {
    // Exhaustive logical truth round-trips across unsized and sized Boolean carriers.
    let f_bool: bool = false;
    let t_bool: bool = true;
    let f_b1: bool1 = f_bool as bool1;
    let t_b1: bool1 = t_bool as bool1;
    let f_b8: bool8 = f_b1 as bool8;
    let t_b8: bool<8> = t_b1 as bool<8>;
    let f_b16: bool16 = f_b8 as bool16;
    let t_b16: bool16 = t_b8 as bool16;
    let f_back: bool = f_b16 as bool;
    let t_back: bool = t_b16 as bool;

    // Converting through `bool` and storing into `bool8` writes canonical 0x01 / 0x00.
    let canonical_true: bool8 = t_back as bool8;
    let canonical_false: bool8 = f_back as bool8;
    let canonical_true_byte: u8 = $(@canonical_true as @u8);
    let canonical_false_byte: u8 = $(@canonical_false as @u8);

    // Domain checks remain enforced across Boolean casts.
    let active: bool in Active = t_back as +Active;
    let stripped: bool = active as -Active;
    let enabled: bool8 in Enabled = (stripped as bool8) as +Enabled;
    let enabled_plain: bool8 = enabled as -Enabled;

    match !f_back
        && t_back
        && !negate(t_back)
        && negate(f_back)
        && canonical_true_byte == 0x01u8
        && canonical_false_byte == 0x00u8
        && enabled_plain
    {
        true -> {},
        false -> { crash Trap; },
    };
}
";
    program::assert_silent_return(source);
}

#[test]
fn published_psi_preserves_unsized_bool_distinct_from_sized_bool8_across_internal_calls() {
    let source = r"
machine predicate(left: u32, right: u32) -> bool {
    left > right
}

machine branch_on_unsized(flag: bool) -> u8 {
    transition flag {
        true -> 11u8,
        false -> 22u8,
    }
}

machine stored_flag(left: u32, right: u32) -> bool8 {
    predicate(left, right) as bool8
}

machine main() crashes? Trap {
    let p: bool = predicate(8u32, 3u32);
    let q: bool = predicate(1u32, 3u32);
    let s: bool8 = stored_flag(8u32, 3u32);
    match branch_on_unsized(p) == 11u8 && branch_on_unsized(q) == 22u8 && (s as bool) {
        true -> {},
        false -> { crash Trap; },
    };
}
";
    program::assert_silent_return(source);

    let scratch = program::project::stage("omega-unsized-bool-psi", &[("main.omg", source)]);
    let output = program::project::omega(
        scratch.path(),
        &[
            "psi",
            "inspect",
            "--machine",
            "main",
            "--target",
            "linux_x86_64",
            "--output",
            "program.psi",
            "main.omg",
        ],
    );
    let (succeeded, report) = program::project::status(&output);
    assert!(succeeded, "psi inspect failed:\n{report}");
    let bytes = std::fs::read(scratch.path().join("program.psi")).unwrap();
    let artifact = CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
    let module = artifact.semantic_module();

    let mut saw_unsized_return = false;
    let mut saw_unsized_param = false;
    let mut saw_sized_byte_return = false;
    for machine in &module.machines {
        if let Some(result) = machine.result.scalar() {
            if result.scalar_type == ScalarType::UnsizedBoolean {
                saw_unsized_return = true;
            } else if result.scalar_type == ScalarType::BooleanBits(BooleanWidth::BYTE) {
                saw_sized_byte_return = true;
            }
        }
        for parameter in &machine.parameters {
            if parameter.scalar_type == ScalarType::UnsizedBoolean {
                saw_unsized_param = true;
            }
        }
    }
    assert!(
        saw_unsized_return,
        "published Psi lost ScalarType::UnsizedBoolean return carrier"
    );
    assert!(
        saw_unsized_param,
        "published Psi lost ScalarType::UnsizedBoolean parameter carrier"
    );
    assert!(
        saw_sized_byte_return,
        "published Psi lost ScalarType::BooleanBits(8) return carrier"
    );
}

#[test]
fn unsized_bool_refuses_layout_queries_integer_casts_implicit_coercions_and_foreign_abi() {
    for (label, source) in [
        (
            "size_of::<bool>()",
            "machine bad() -> u64 { size_of::<bool>() }",
        ),
        (
            "align_of::<bool>()",
            "machine bad() -> u64 { align_of::<bool>() }",
        ),
        (
            "unsized bool to u8 cast",
            "machine bad(flag: bool) -> u8 { flag as u8 }",
        ),
        (
            "u8 to unsized bool cast",
            "machine bad(value: u8) -> bool { value as bool }",
        ),
        (
            "implicit bool to bool8",
            "machine bad(flag: bool) -> bool8 { flag }",
        ),
        (
            "implicit bool8 to bool",
            "machine bad(flag: bool8) -> bool { flag }",
        ),
        (
            "unannotated bool literal constant",
            "const FLAG = true; machine main() {}",
        ),
        (
            "overload ambiguity for fresh truth literal",
            "machine pick(flag: bool) -> u8 { 1u8 } machine pick(flag: bool8) -> u8 { 2u8 } machine main() { let _: u8 = pick(true); }",
        ),
        (
            "unproved domain cast on unsized bool",
            "domain bool::Active requires self; machine bad() -> bool in Active { false as +Active }",
        ),
        (
            "erased proof materialization via as bool",
            "machine bad(erased witness: bool) -> bool { witness as bool }",
        ),
        (
            "foreign ABI parameter bool",
            "extern \"C\" machine foreign_take(flag: bool) -> u8; machine main() { let _: u8 = foreign_take(true); }",
        ),
        (
            "foreign ABI return bool",
            "extern \"C\" machine foreign_give() -> bool; machine main() { let _: bool = foreign_give(); }",
        ),
    ] {
        let (output, report) = program::invoke(source, &["--check"]);
        assert!(
            !output.status.success(),
            "expected `--check` refusal for {label}, got success:\n{report}"
        );
    }
}

#[test]
fn mixed_sized_and_unsized_short_circuit_chains_preserve_bounds_proofs() {
    let source = r"
data Row { start: u64; }
data Bufs { rows: [Row; 2]; }

machine require_true(condition: bool8) crashes? Trap
    ensures condition
{
    transition condition {
        true -> {},
        false -> { crash Trap; },
    }
}

machine init(rows: @mutable [Row]) {
    match rows.length >= 2u64 {
        true -> { rows[1].start = 10u64; },
        false -> {},
    };
}

machine guarded_read(flag: bool8, index: u64, limit: u64, values: @[u64]) -> u64 {
    let chosen: u64 = match {
        flag && (index >= limit || index >= values.length) -> 0u64,
        _ -> match flag {
            false -> 0u64,
            true -> values[index],
        },
    };
    chosen
}

machine field_delta(left: u64, right: u64, target: u64) -> u64 crashes? Trap {
    mutable bufs: Bufs;
    init(@mutable bufs.rows[..]);
    require_true(left >= right);
    require_true(left - right == 49u64 && target > bufs.rows[1].start);
    target - bufs.rows[1].start
}

machine main() crashes? Trap {
    let values: [u64; 3] = [10u64, 20u64, 30u64];
    let hit: u64 = guarded_read(true, 1u64, 3u64, @values[..]);
    let miss: u64 = guarded_read(false, 9u64, 3u64, @values[..]);
    let delta: u64 = field_delta(59u64, 10u64, 17u64);
    match hit == 20u64 && miss == 0u64 && delta == 7u64 {
        true -> {},
        false -> { crash Trap; },
    };
}
";
    program::assert_silent_return(source);
}
