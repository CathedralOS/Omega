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
    ] {
        let (output, report) = program::invoke(source, &["--check"]);
        assert!(
            !output.status.success(),
            "expected `--check` refusal for {label}, got success:\n{report}"
        );
    }
}

#[test]
fn unsized_bool_refuses_storage_arrays_generics_recasts_and_zero_width_with_clear_diagnostics() {
    let cases: &[(&str, &str, &[&str])] = &[
        (
            "unused stored record field",
            "data Bad { flag: bool; } machine main() {}",
            &["record field", "bool8"],
        ),
        (
            "used stored record field",
            "data Bad { flag: bool; } machine main() { let _: Bad = Bad { flag: true }; }",
            &["record field", "bool8"],
        ),
        (
            "unused stored sum variant payload",
            "data Bad { case On(flag: bool); case Off; } machine main() {}",
            &["variant payload", "bool8"],
        ),
        (
            "used stored sum variant payload",
            "data Bad { case On(flag: bool); case Off; } machine main() { let _: Bad = Bad::On { flag: true }; }",
            &["variant payload", "bool8"],
        ),
        (
            "nested stored record field",
            "data Inner { flag: bool; } data Outer { inner: Inner; } machine main() {}",
            &["record field", "bool8"],
        ),
        (
            "generic record instantiated with bool",
            "data Box<T> { value: T; } machine main() { let _: Box<bool> = Box::<bool> { value: true }; }",
            &["Box", "bool8"],
        ),
        (
            "nested generic record instantiated with bool",
            "data Box<T> { value: T; } data Outer { inner: Box<bool>; } machine main() {}",
            &["Box", "bool8"],
        ),
        (
            "generic sum instantiated with bool",
            "data Choice<T> { case One(item: T); case Empty; } machine main() { let _: Choice<bool> = Choice::<bool>::Empty; }",
            &["Choice", "bool8"],
        ),
        (
            "fixed array of bool",
            "machine main() { let arr: [bool; 2] = [true, false]; let _: bool = arr[0]; }",
            &["array", "bool8"],
        ),
        (
            "slice of bool parameter",
            "machine take(xs: @[bool]) -> u64 { xs.length } machine main() {}",
            &["slice", "bool8"],
        ),
        (
            "CLayout<bool>",
            "use {omega}/language/core/memory/c_layout.omg; machine f() -> u64 { size_of::<|c_layout|::CLayout<bool>>() } machine main() { let _: u64 = f(); }",
            &["bool8"],
        ),
        (
            "Layout<bool> conformance",
            "use {omega}/language/core/memory/c_layout.omg; use {omega}/language/core/memory/layout.omg; BadPolicy satisfies |layout|::Layout<bool> { machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan reaches none { |c_layout|::CAbiPolicy::<bool8>::plan(schema, target) } } machine main() {}",
            &["Layout", "bool8"],
        ),
        (
            "direct size_of::<bool>()",
            "machine f() -> u64 { size_of::<bool>() } machine main() { let _: u64 = f(); }",
            &["size_of", "bool8"],
        ),
        (
            "direct align_of::<bool>()",
            "machine f() -> u64 { align_of::<bool>() } machine main() { let _: u64 = f(); }",
            &["align_of", "bool8"],
        ),
        (
            "generic size_of::<T>() instantiated with bool",
            "machine measure<T>() -> u64 { size_of::<T>() } machine main() { let _: u64 = measure::<bool>(); }",
            &["size or alignment", "bool8"],
        ),
        (
            "value-form align_of(flag)",
            "machine f(flag: bool) -> u64 { align_of(flag) } machine main() { let _: u64 = f(true); }",
            &["alignment", "bool8"],
        ),
        (
            "recast @u8 as @bool",
            "machine main() { let byte: u8 = 1u8; let _: @bool = @byte as @bool; }",
            &["recast", "bool8"],
        ),
        (
            "recast @mutable u8 as @mutable bool",
            "machine main() { mutable byte: u8 = 1u8; let _: @mutable bool = @mutable byte as @mutable bool; }",
            &["recast", "bool8"],
        ),
        (
            "recast @bool as @u8",
            "machine f(flag: bool) -> u8 { $(@flag as @u8) } machine main() { let _: u8 = f(true); }",
            &["recast", "bool8"],
        ),
        (
            "recast @bool as @[u8]",
            "machine f(flag: bool) -> u64 { let bytes: @[u8] = @flag as @[u8]; bytes.length } machine main() { let _: u64 = f(true); }",
            &["recast", "bool8"],
        ),
        (
            "recast @[u8] as @[bool]",
            "machine main() { let bytes: [u8; 2] = [1u8, 0u8]; let _: @[bool] = @bytes[..] as @[bool]; }",
            &["bool8"],
        ),
        (
            "zero-width bool0",
            "machine main() { let _: bool0 = false; }",
            &["bool0"],
        ),
        (
            "zero-width bool<0>",
            "machine main() { let _: bool<0> = false; }",
            &["bool<0>", "InvalidConstructorApplication"],
        ),
        (
            "const zero-width bool<Z>",
            "const Z: u64 = 0u64; machine main() { let _: bool<Z> = false; }",
            &["positive"],
        ),
        (
            "unproved generic bool<W> without requires W > 0",
            "machine bad<const W: u64>(x: bool<W>) -> bool<W> { x } machine main() { let _: bool1 = bad::<1u64>(true); }",
            &["positive"],
        ),
    ];

    for &(label, source, expected_any) in cases {
        let (output, report) = program::invoke(source, &["--check"]);
        assert!(
            !output.status.success(),
            "expected `--check` refusal for {label}, got success:\n{report}"
        );
        if expected_any.len() == 2 && label == "zero-width bool<0>" {
            assert!(
                expected_any.iter().any(|needle| report.contains(needle)),
                "unexpected diagnostic for {label}:\n{report}"
            );
        } else {
            for needle in expected_any {
                assert!(
                    report.contains(needle),
                    "expected diagnostic for {label} to contain `{needle}`, got:\n{report}"
                );
            }
        }
    }
}

#[test]
fn explicitly_sized_booleans_and_zero_sized_erased_bool_succeed_in_psi_and_native() {
    let source = r"
use {omega}/language/core/memory/c_layout.omg;

data Flags [copy] {
    enabled: bool8;
    tag: u8;
}

data Box<T> [copy] {
    value: T;
}

data Outer [copy] {
    inner: Box<bool8>;
    count: u8;
}

// Purely computational generic (no stored field of `T`) stays legal for `bool`.
data Marker<T> [copy] {}

// Zero-sized storage with an erased `bool` field is distinct from unsized `bool`.
data OnlyErased [copy] {
    flag [erased]: bool;
}

machine compute_flag(left: u32, right: u32) -> bool {
    mutable local_flag: bool = left > right;
    local_flag = local_flag && true;
    local_flag
}

machine main() crashes? Trap {
    let computed: bool = compute_flag(9u32, 2u32);
    mutable c_flags: |c_layout|::CLayout<Flags>;
    c_flags.enabled = computed as bool8;
    c_flags.tag = 7u8;

    let boxed: Box<bool8> = Box::<bool8> { value: computed as bool8 };
    let outer: Outer = Outer { inner: boxed, count: 3u8 };
    let _marker: Marker<bool> = Marker::<bool> {};
    let _erased: OnlyErased = OnlyErased { flag: computed };
    let pair: [bool8; 2] = [computed as bool8, false];

    match c_flags.enabled
        && c_flags.tag == 7u8
        && outer.inner.value
        && outer.count == 3u8
        && pair[0]
        && !pair[1]
        && size_of::<|c_layout|::CLayout<Flags>>() == 2u64
        && align_of::<|c_layout|::CLayout<Flags>>() == 1u64
        && size_of::<Box<bool8>>() == 1u64
        && align_of::<Box<bool8>>() == 1u64
        && size_of::<OnlyErased>() == 0u64
        && align_of::<OnlyErased>() == 1u64
    {
        true -> {},
        false -> { crash Trap; },
    };
}
";
    program::assert_silent_return(source);
}

#[test]
fn foreign_calling_abi_rejects_unsized_bool_and_admits_sized_bool8() {
    let build =
        include_str!("../../../../../samples/spec/build/generic_calling_policy/local/build.omg");
    let base_main =
        include_str!("../../../../../samples/spec/build/generic_calling_policy/local/main.omg");

    // Negative 1: unsized `bool` parameter on a `Calling<Policy>` boundary trait.
    let bad_param = base_main
        .replace(
            "machine value(\n    ) -> u64",
            "machine value(\n        flag: bool\n    ) -> u64",
        )
        .replace("LocalEntry::value()", "LocalEntry::value(true)");
    let scratch_param = program::project::stage(
        "foreign-abi-bool-param",
        &[("build.omg", build), ("main.omg", &bad_param)],
    );
    let out_param = program::project::omega(scratch_param.path(), &["--check", "build.omg"]);
    let (ok_param, report_param) = program::project::status(&out_param);
    assert!(
        !ok_param && report_param.contains("bool8"),
        "expected foreign ABI bool parameter refusal mentioning `bool8`, got:\n{report_param}"
    );

    // Negative 2: unsized `bool` result on a `Calling<Policy>` boundary trait.
    let bad_result = base_main
        .replace(
            "public boundary trait LocalEntry: |calling|::Calling<GenericPolicy<Box<u64>, PolicyWidth>> {\n    machine value(\n    ) -> u64\n        reaches none;\n}",
            "public boundary trait LocalEntry: |calling|::Calling<GenericPolicy<Box<u64>, PolicyWidth>> {\n    machine value(\n    ) -> bool\n        reaches none;\n}",
        )
        .replace(
            "LocalMap satisfies LocalEntry {\n    machine value(\n    ) -> u64 {\n        42\n    }\n}",
            "LocalMap satisfies LocalEntry {\n    machine value(\n    ) -> bool {\n        true\n    }\n}",
        )
        .replace(
            "let delivered: u64 = LocalEntry::value();\n    let value: u64 = delivered;\n    transition value == 42 {",
            "let delivered: bool = LocalEntry::value();\n    let value: bool = delivered;\n    transition value {",
        );
    let scratch_result = program::project::stage(
        "foreign-abi-bool-result",
        &[("build.omg", build), ("main.omg", &bad_result)],
    );
    let out_result = program::project::omega(scratch_result.path(), &["--check", "build.omg"]);
    let (ok_result, report_result) = program::project::status(&out_result);
    assert!(
        !ok_result && report_result.contains("bool8"),
        "expected foreign ABI bool result refusal mentioning `bool8`, got:\n{report_result}"
    );

    // Positive: explicitly sized `bool8` parameter and result on a `Calling<Policy>` boundary trait.
    let good_bool8 = base_main
        .replace(
            "public const PolicyWidth: u64 = 8;",
            "public const PolicyWidth: u64 = 1;",
        )
        .replace(
            "GenericPolicy<Box<u64>, PolicyWidth>",
            "GenericPolicy<Box<bool8>, PolicyWidth>",
        )
        .replace(
            "public boundary trait LocalEntry: |calling|::Calling<GenericPolicy<Box<bool8>, PolicyWidth>> {\n    machine value(\n    ) -> u64\n        reaches none;\n}",
            "public boundary trait LocalEntry: |calling|::Calling<GenericPolicy<Box<bool8>, PolicyWidth>> {\n    machine value(\n    ) -> bool8\n        reaches none;\n}",
        )
        .replace(
            "LocalMap satisfies LocalEntry {\n    machine value(\n    ) -> u64 {\n        42\n    }\n}",
            "LocalMap satisfies LocalEntry {\n    machine value(\n    ) -> bool8 {\n        true\n    }\n}",
        )
        .replace(
            "let delivered: u64 = LocalEntry::value();\n    let value: u64 = delivered;\n    transition value == 42 {",
            "let delivered: bool8 = LocalEntry::value();\n    let value: bool8 = delivered;\n    transition value {",
        );
    let scratch_good = program::project::stage(
        "foreign-abi-bool8-ok",
        &[("build.omg", build), ("main.omg", &good_bool8)],
    );
    let out_good = program::project::omega(scratch_good.path(), &["--check", "build.omg"]);
    let (ok_good, report_good) = program::project::status(&out_good);
    assert!(
        ok_good,
        "expected explicitly sized bool8 Calling boundary to pass `--check`, got:\n{report_good}"
    );
}

#[test]
fn published_psi_independent_validation_and_abi_reject_unsized_bool_storage_and_boundaries() {
    use semantic_vocabulary::ClosedScalarType;
    use terminal_psi::{StructuralFieldType, StructuralTypeShape};

    // Foreign ABI pre-emission classification refuses UnsizedBoolean while admitting internal calls.
    assert_eq!(
        calling_conventions::ValueShape::for_closed_scalar(ClosedScalarType::UnsizedBoolean),
        None
    );
    assert!(
        calling_conventions::ValueShape::for_closed_scalar(ClosedScalarType::BooleanBits(
            BooleanWidth::BYTE
        ))
        .is_some()
    );
    assert!(
        calling_conventions::ValueShape::for_internal_scalar(ScalarType::UnsizedBoolean).is_some()
    );

    // Compile a program with temporary mutable `bool` storage and internal `bool` calls:
    // verify no inferred sized Boolean width (`BooleanBits(_)`) leaks into the published Psi.
    let source = r"
machine compute(left: u32, right: u32) -> bool {
    mutable temp: bool = left > right;
    temp = !temp;
    !temp
}

machine main() crashes? Trap {
    let ok: bool = compute(7u32, 3u32);
    match ok {
        true -> {},
        false -> { crash Trap; },
    };
}
";
    let scratch = program::project::stage("omega-unsized-bool-no-leak", &[("main.omg", source)]);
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

    let mut saw_compute_unsized = false;
    for machine in &module.machines {
        let name = machine
            .declaration
            .as_ref()
            .and_then(|declaration| module.identities.text(declaration.machine.identity()))
            .unwrap_or("");
        if !name.contains("main.omg::") {
            continue;
        }
        if let Some(result) = machine.result.scalar() {
            assert!(
                !matches!(result.scalar_type, ScalarType::BooleanBits(_)),
                "unexpected inferred sized Boolean width leaked into `{name}` result: {:?}",
                result.scalar_type
            );
            if result.scalar_type == ScalarType::UnsizedBoolean {
                saw_compute_unsized = true;
            }
        }
        for value in machine.scalar_values() {
            assert!(
                !matches!(value.scalar_type, ScalarType::BooleanBits(_)),
                "unexpected inferred sized Boolean width leaked into `{name}` scalar value: {:?}",
                value.scalar_type
            );
        }
    }
    assert!(
        saw_compute_unsized,
        "expected ScalarType::UnsizedBoolean on `compute` in published Psi"
    );

    // Compile a valid sized `bool8` record + array to Psi, then mutate only the stored carrier
    // to `ScalarType::UnsizedBoolean` and verify independent validation rejects both.
    let sized_source = r"
data Holder [copy] { flag: bool8; }
machine main() crashes? Trap {
    let h: Holder = Holder { flag: true };
    let arr: [bool8; 2] = [h.flag, false];
    match arr[0] && !arr[1] {
        true -> {},
        false -> { crash Trap; },
    };
}
";
    let sized_scratch = program::project::stage(
        "omega-unsized-bool-independent-validation",
        &[("main.omg", sized_source)],
    );
    let sized_output = program::project::omega(
        sized_scratch.path(),
        &[
            "psi",
            "inspect",
            "--machine",
            "main",
            "--target",
            "linux_x86_64",
            "--output",
            "sized.psi",
            "main.omg",
        ],
    );
    let (sized_ok, sized_report) = program::project::status(&sized_output);
    assert!(sized_ok, "sized psi inspect failed:\n{sized_report}");
    let sized_bytes = std::fs::read(sized_scratch.path().join("sized.psi")).unwrap();
    let sized_artifact = CanonicalTerminalArtifact::from_bytes(&sized_bytes).unwrap();
    let sized_module = sized_artifact.semantic_module();

    let mut corrupt_primitive = sized_module.clone();
    let mutated_primitive = corrupt_primitive
        .types
        .structural_types
        .iter_mut()
        .any(|decl| {
            if matches!(
                decl.shape,
                StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(_))
            ) {
                decl.shape = StructuralTypeShape::PrimitiveScalar(ScalarType::UnsizedBoolean);
                true
            } else {
                false
            }
        });
    assert!(
        mutated_primitive,
        "expected a PrimitiveScalar(BooleanBits) declaration in sized Psi"
    );
    let primitive_roundtrip = terminal_codec::encode_module(&corrupt_primitive)
        .and_then(|bytes| terminal_codec::decode_module(&bytes));
    assert!(
        primitive_roundtrip.is_err(),
        "independent Psi validation must refuse PrimitiveScalar(UnsizedBoolean)"
    );

    let mut corrupt_record = sized_module.clone();
    let mutated_record =
        corrupt_record
            .types
            .structural_types
            .iter_mut()
            .any(|decl| match &mut decl.shape {
                StructuralTypeShape::Record { fields, .. } => fields.iter_mut().any(|field| {
                    if matches!(
                        field.field_type,
                        StructuralFieldType::Scalar(ScalarType::BooleanBits(_))
                    ) {
                        field.field_type = StructuralFieldType::Scalar(ScalarType::UnsizedBoolean);
                        true
                    } else {
                        false
                    }
                }),
                _ => false,
            });
    assert!(
        mutated_record,
        "expected a stored BooleanBits record field in sized Psi"
    );
    let record_roundtrip = terminal_codec::encode_module(&corrupt_record)
        .and_then(|bytes| terminal_codec::decode_module(&bytes));
    assert!(
        record_roundtrip.is_err(),
        "independent Psi validation must refuse stored record field of UnsizedBoolean"
    );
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

machine merge_pick(
    source_slice: @[u64],
    destination_slice: @mutable [u64],
    left_cursor: u64,
    right_cursor: u64,
    write_cursor: u64,
    take_left: bool8
) -> u64 {
    let done: bool8 = write_cursor >= destination_slice.length;
    let can_write: bool8 = !done && match take_left {
        true -> left_cursor < source_slice.length,
        false -> right_cursor < source_slice.length
    };
    let chosen: u64 = match can_write {
        false -> 0u64,
        true ->
            match take_left {
                true -> {
                    destination_slice[write_cursor] = source_slice[left_cursor];
                    source_slice[left_cursor]
                },
                false -> {
                    destination_slice[write_cursor] = source_slice[right_cursor];
                    source_slice[right_cursor]
                }
            }
    };
    chosen
}

machine main() crashes? Trap {
    let values: [u64; 3] = [10u64, 20u64, 30u64];
    mutable output: [u64; 2] = [0u64, 0u64];
    let hit: u64 = guarded_read(true, 1u64, 3u64, @values[..]);
    let miss: u64 = guarded_read(false, 9u64, 3u64, @values[..]);
    let delta: u64 = field_delta(59u64, 10u64, 17u64);
    let left_pick: u64 = merge_pick(@values[..], @mutable output[..], 1u64, 2u64, 0u64, true);
    let right_pick: u64 = merge_pick(@values[..], @mutable output[..], 1u64, 2u64, 1u64, false);
    match hit == 20u64
        && miss == 0u64
        && delta == 7u64
        && left_pick == 20u64
        && right_pick == 30u64
        && output[0] == 20u64
        && output[1] == 30u64
    {
        true -> {},
        false -> { crash Trap; },
    };
}
";
    program::assert_silent_return(source);
}
