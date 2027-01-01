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
fn unsized_bool_refuses_storage_generics_recasts_queries_and_zero_width_with_width_suggestion() {
    for (label, source, expected_context_fragments) in [
        (
            "stored record field bool",
            "data Holder { flag: bool; } machine main() {}",
            &["record field storage", "bool8"][..],
        ),
        (
            "domain-qualified stored field bool",
            "domain bool::Active requires self; data Holder { flag: bool in Active; } machine main() {}",
            &["record field storage", "bool8"][..],
        ),
        (
            "variant payload bool",
            "data Choice { case Flag(flag: bool); case Empty; } machine main() {}",
            &["variant payload storage", "bool8"][..],
        ),
        (
            "fixed array of bool",
            "machine take(items: [bool; 2]) {} machine main() {}",
            &["array element storage", "bool8"][..],
        ),
        (
            "slice of bool",
            "machine take(items: @[bool]) {} machine main() {}",
            &["slice element storage", "bool8"][..],
        ),
        (
            "array literal of bare bool",
            "machine consume<T>(x: T) {} machine bad(flag: bool) { consume([flag, flag]); } machine main() {}",
            &["array element storage", "bool8"][..],
        ),
        (
            "generic data instantiation Boxed<bool>",
            "data Boxed<T> { value: T; } machine take(b: Boxed<bool>) -> bool { b.value } machine main() {}",
            &["Boxed", "bool8"][..],
        ),
        (
            "nested generic data instantiation Outer<bool>",
            "data Inner<T> { value: T; } data Outer<T> { inner: Inner<T>; } machine take(o: Outer<bool>) -> bool { o.inner.value } machine main() {}",
            &["Inner", "bool8"][..],
        ),
        (
            "generic variant instantiation Maybe<bool>",
            "data Maybe<T> { case Some(value: T); case None; } machine make(x: bool) -> Maybe<bool> { Maybe::Some { value: x } } machine main() {}",
            &["Maybe", "bool8"][..],
        ),
        (
            "generic array field instantiation ArrayBox<bool>",
            "data ArrayBox<T> { items: [T; 2]; } machine take(a: ArrayBox<bool>) {} machine main() {}",
            &["array element storage", "bool8"][..],
        ),
        (
            "CLayout<bool> alias expansion",
            "use {omega}/language/core/memory/c_layout.omg as cl;\ndata Wrap = |cl|::CLayout<bool>;\nmachine main() {}",
            &["storage container", "bool8"][..],
        ),
        (
            "Atomic<bool> storage container",
            "data Cell { flag: Atomic<bool>; } machine main() {}",
            &["storage container", "bool8"][..],
        ),
        (
            "some package concrete witness bool",
            "data Read<S> = machine(state: @S) -> u8 reaches none;\ndata Reader<'a, some S> { state: @'a S; read: Read<S>; }\nmachine read_flag(state: @bool) -> u8 reaches none { transition $state { true -> 1u8, false -> 0u8 } }\nmachine main() { let flag: bool = true; let r: Reader = Reader { state: @flag, read: read_flag }; let _: u8 = invoke r.read(r.state); }",
            &["witness", "bool8"][..],
        ),
        (
            "size_of::<bool>()",
            "machine bad() -> u64 { size_of::<bool>() } machine main() {}",
            &["size_of", "bool8"][..],
        ),
        (
            "align_of::<bool>()",
            "machine bad() -> u64 { align_of::<bool>() } machine main() {}",
            &["align_of", "bool8"][..],
        ),
        (
            "value-form align_of(flag)",
            "machine bad(flag: bool) -> u64 { align_of(flag) } machine main() {}",
            &["align_of", "bool8"][..],
        ),
        (
            "reference value-form align_of(@flag)",
            "machine bad(flag: @bool) -> u64 { align_of(flag) } machine main() {}",
            &["align_of", "bool8"][..],
        ),
        (
            "generic size_of::<T>() instantiated with bool",
            "machine measure<T>() -> u64 { size_of::<T>() } machine main() { let _: u64 = measure::<bool>(); }",
            &["bool8"][..],
        ),
        (
            "scalar representation recast @bool as @u8",
            "machine bad(flag: bool) -> u8 { $(@flag as @u8) } machine main() {}",
            &["recast", "bool8"][..],
        ),
        (
            "raw byte view recast @bool as @[u8]",
            "machine bad(flag: bool) -> u64 { let bytes: @[u8] = @flag as @[u8]; bytes.length } machine main() {}",
            &["recast", "bool8"][..],
        ),
        (
            "raw representation recast @u8 as @bool",
            "machine bad(byte: u8) -> bool { $(@byte as @bool) } machine main() {}",
            &["recast", "bool8"][..],
        ),
        (
            "generic raw recast instantiated with bool",
            "machine raw_byte<T>(value: @T) -> u8 { $(value as @u8) } machine main() { let flag: bool = true; let _: u8 = raw_byte::<bool>(@flag); }",
            &["recast", "bool8"][..],
        ),
        (
            "zero-width bool0",
            "data Bad { flag: bool0; } machine main() {}",
            &["bool0"][..],
        ),
        (
            "zero-width bool<0>",
            "data Bad { flag: bool<0>; } machine main() {}",
            &["InvalidConstructorApplication"][..],
        ),
        (
            "zero-width parametric bool<W> with W=0",
            "machine make<const W: u64>() -> bool<W> requires W > 0u64 { true } machine main() { let _: bool8 = make::<0u64>() as bool8; }",
            &[][..],
        ),
    ] {
        let (output, report) = program::invoke(source, &["--check"]);
        assert!(
            !output.status.success(),
            "expected `--check` refusal for {label}, got success:\n{report}"
        );
        for fragment in expected_context_fragments {
            assert!(
                report.contains(fragment),
                "expected diagnostic for {label} to contain `{fragment}`, got:\n{report}"
            );
        }
    }
}

#[test]
fn sized_booleans_and_zero_sized_data_succeed_across_generic_nested_and_packed_layouts() {
    let source = r"
data Empty [copy] {}
data Boxed<T [copy]> [copy] { value: T; }
data Inner<T [copy]> [copy] { value: T; }
data Outer<T [copy]> [copy] { inner: Inner<T>; }
data Maybe<T [copy]> [copy] {
    case Some(value: T);
    case None;
}
data ArrayBox<T [copy]> [copy] { items: [T; 2]; }

machine measure<T>() -> u64 {
    size_of::<T>()
}

machine main() crashes? Trap {
    // Zero-sized data has a concrete layout (size 0, align 1), distinct from unsized `bool`.
    let empty_size: u64 = size_of::<Empty>();
    let empty_align: u64 = align_of::<Empty>();
    let empty_generic: u64 = measure::<Empty>();
    let _: Boxed<Empty> = Boxed { value: Empty {} };

    // Sized `bool8` in generic, nested generic, variant, and array-box storage.
    let boxed: Boxed<bool8> = Boxed { value: true };
    let outer: Outer<bool8> = Outer { inner: Inner { value: true } };
    let maybe: Maybe<bool8> = Maybe::Some { value: true };
    let arr_box: ArrayBox<bool8> = ArrayBox { items: [true, false] };
    let maybe_ok: bool = match maybe {
        Maybe::Some { value } -> value as bool,
        Maybe::None -> false,
    };
    let bool8_size: u64 = measure::<bool8>();
    let bool8_align: u64 = align_of::<bool8>();
    let byte_value: u8 = $(@boxed.value as @u8);

    // Internal local mutable `bool` and internal calls remain valid without leaking a storage width.
    mutable running: bool = false;
    running = outer.inner.value as bool;

    match empty_size == 0u64
        && empty_align == 1u64
        && empty_generic == 0u64
        && bool8_size == 1u64
        && bool8_align == 1u64
        && byte_value == 1u8
        && maybe_ok
        && arr_box.items[0]
        && !arr_box.items[1]
        && running
    {
        true -> {},
        false -> { crash Trap; },
    };
}
";
    program::assert_silent_return(source);
}

#[test]
fn foreign_abi_exports_and_imports_reject_unsized_bool_and_accept_bool8() {
    let target_name = target::TargetProfile::host().target_name();
    let export_locator = |symbol: &str| match target::TargetProfile::host() {
        target::TargetProfile::WindowsX64 | target::TargetProfile::WindowsArm64 => {
            format!("|native|::ForeignExport::PeByName {{ export: \"{symbol}\", section: \"\" }}")
        }
        target::TargetProfile::MacosArm64 | target::TargetProfile::MacosX64 => format!(
            "|native|::ForeignExport::MachOSymbol {{ symbol: \"_{symbol}\", section: \"\" }}"
        ),
        _ => format!(
            "|native|::ForeignExport::ElfVersioned {{ symbol: \"{symbol}\", version: \"\", section: \"\" }}"
        ),
    };
    let import_locator = |symbol: &str| match target::TargetProfile::host() {
        target::TargetProfile::WindowsX64 | target::TargetProfile::WindowsArm64 => format!(
            "|native|::ForeignBinding::DllImport {{ import: |native|::DllImport::PeByName {{ library: \"kernel32.dll\", export: \"{symbol}\" }} }}"
        ),
        target::TargetProfile::MacosArm64 | target::TargetProfile::MacosX64 => format!(
            "|native|::ForeignBinding::DllImport {{ import: |native|::DllImport::MachODylibSymbol {{ install_name: \"/usr/lib/libSystem.B.dylib\", symbol: \"_{symbol}\" }} }}"
        ),
        _ => format!(
            "|native|::ForeignBinding::DllImport {{ import: |native|::DllImport::ElfVersioned {{ object: \"libc.so.6\", symbol: \"{symbol}\", version: \"GLIBC_2.2.5\" }} }}"
        ),
    };

    // 1. Foreign export (`Build::export_native`) refuses unsized `bool` parameter and return.
    for (label, main_source, symbol) in [
        (
            "export-param-bool",
            "public machine take_flag(flag: bool) -> u8 reaches none { transition flag { true -> 1u8, false -> 0u8 } }",
            "take_flag",
        ),
        (
            "export-return-bool",
            "public machine give_flag(value: u32) -> bool reaches none { value > 0u32 }",
            "give_flag",
        ),
    ] {
        let build_source = format!(
            "use {{omega}}/language/core/process/external_binding.omg as native;\nuse main.omg as app;\n\nmachine build(builder: @mutable BuildPlan) {{\n    builder.product = BuildProduct::SharedLibrary {{ name: \"probe\" }};\n    Build::export_native::<|app|::{symbol}>(builder, {target_name}, {});\n}}\n",
            export_locator(symbol)
        );
        let scratch = program::project::stage(
            &format!("unsized-bool-foreign-{label}"),
            &[("main.omg", main_source), ("build.omg", &build_source)],
        );
        let out_dir = scratch.path().join("out");
        let output = program::project::omega(
            scratch.path(),
            &[
                "build",
                "--target",
                target_name,
                "--build-dir",
                out_dir.to_str().unwrap(),
                "build.omg",
            ],
        );
        let (succeeded, report) = program::project::status(&output);
        assert!(
            !succeeded,
            "expected foreign export refusal for {label}, got success:\n{report}"
        );
        assert!(
            report.contains("bool8"),
            "expected foreign export diagnostic for {label} to suggest `bool8`, got:\n{report}"
        );
    }

    // 2. Foreign import (`Build::bind_native`) refuses unsized `bool` parameter and return.
    for (label, main_source, member) in [
        (
            "import-param-bool",
            "public boundary trait Host { machine take_flag(flag: bool) -> u8 reaches none; }\npublic machine main() reaches Host { let _: u8 = Host::take_flag(true); }",
            "take_flag",
        ),
        (
            "import-return-bool",
            "public boundary trait Host { machine give_flag() -> bool reaches none; }\npublic machine main() reaches Host { let _: bool = Host::give_flag(); }",
            "give_flag",
        ),
    ] {
        let build_source = format!(
            "use {{omega}}/language/core/process/external_binding.omg as native;\nuse main.omg as app;\n\nmachine build(builder: @mutable BuildPlan) {{\n    builder.product = BuildProduct::Application {{ name: \"probe\" }};\n    Build::bind_native::<|app|::Host::{member}>(builder, {target_name}, {});\n    Build::bind(builder, {target_name}::ProgramEntry, |app|::main);\n}}\n",
            import_locator(member)
        );
        let scratch = program::project::stage(
            &format!("unsized-bool-foreign-{label}"),
            &[("main.omg", main_source), ("build.omg", &build_source)],
        );
        let out_dir = scratch.path().join("out");
        let output = program::project::omega(
            scratch.path(),
            &[
                "build",
                "--target",
                target_name,
                "--build-dir",
                out_dir.to_str().unwrap(),
                "build.omg",
            ],
        );
        let (succeeded, report) = program::project::status(&output);
        assert!(
            !succeeded,
            "expected foreign import refusal for {label}, got success:\n{report}"
        );
        assert!(
            report.contains("bool8"),
            "expected foreign import diagnostic for {label} to suggest `bool8`, got:\n{report}"
        );
    }

    // 3. Paired positive case: `bool8` crosses both `Build::export_native` and `Build::bind_native`.
    let export_ok_build = format!(
        "use {{omega}}/language/core/process/external_binding.omg as native;\nuse main.omg as app;\n\nmachine build(builder: @mutable BuildPlan) {{\n    builder.product = BuildProduct::SharedLibrary {{ name: \"probe\" }};\n    Build::export_native::<|app|::invert_flag>(builder, {target_name}, {});\n}}\n",
        export_locator("invert_flag")
    );
    let scratch_ok = program::project::stage(
        "unsized-bool-foreign-export-bool8-ok",
        &[
            (
                "main.omg",
                "public machine invert_flag(flag: bool8) -> bool8 reaches none { !flag }",
            ),
            ("build.omg", &export_ok_build),
        ],
    );
    let out_ok = scratch_ok.path().join("out");
    let output_ok = program::project::omega(
        scratch_ok.path(),
        &[
            "build",
            "--target",
            target_name,
            "--build-dir",
            out_ok.to_str().unwrap(),
            "build.omg",
        ],
    );
    let (succeeded_ok, report_ok) = program::project::status(&output_ok);
    assert!(
        succeeded_ok,
        "expected `bool8` foreign export to succeed:\n{report_ok}"
    );
}

#[test]
fn internal_mutable_bool_and_calls_leak_no_sized_boolean_into_published_psi() {
    let source = r"
machine flip(flag: bool) -> bool {
    !flag
}

machine main() crashes? Trap {
    mutable state: bool = false;
    state = flip(state);
    match state {
        true -> {},
        false -> { crash Trap; },
    };
}
";
    program::assert_silent_return(source);
    let scratch = program::project::stage("omega-unsized-bool-no-leak", &[("main.omg", source)]);
    let output = program::project::omega(
        scratch.path(),
        &[
            "psi",
            "inspect",
            "--machine",
            "main",
            "--target",
            target::TargetProfile::host().target_name(),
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

    let entry_id = match module.entry {
        Some(semantic_vocabulary::TargetMachineCallable::Machine(id)) => id,
        other => panic!("expected machine entry in published Psi, got {other:?}"),
    };
    let mut user_machine_ids = vec![entry_id];
    if let Some(entry_machine) = module.machine(entry_id) {
        for block in &entry_machine.blocks {
            for operation in &block.operations {
                if let terminal_psi::OperationKind::Call { callee, .. } = operation.kind {
                    user_machine_ids.push(callee);
                }
            }
        }
    }

    let mut saw_unsized_param = false;
    let mut saw_unsized_result = false;
    for machine_id in user_machine_ids {
        let machine = module.machine(machine_id).expect("user machine in module");
        for parameter in &machine.parameters {
            assert!(
                !matches!(parameter.scalar_type, ScalarType::BooleanBits(_)),
                "temporary/internal `bool` leaked sized BooleanBits into parameter: {:?}",
                parameter.scalar_type
            );
            if parameter.scalar_type == ScalarType::UnsizedBoolean {
                saw_unsized_param = true;
            }
        }
        if let Some(result) = machine.result.scalar() {
            assert!(
                !matches!(result.scalar_type, ScalarType::BooleanBits(_)),
                "temporary/internal `bool` leaked sized BooleanBits into result: {:?}",
                result.scalar_type
            );
            if result.scalar_type == ScalarType::UnsizedBoolean {
                saw_unsized_result = true;
            }
        }
    }
    assert!(
        saw_unsized_param && saw_unsized_result,
        "expected internal `bool` calls to remain ScalarType::UnsizedBoolean in published Psi"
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

#[test]
fn boolean_truth_is_aligned_across_math_defs_guards_and_finite_sums() {
    let source = r"
use {omega}/language/core/proof/foundation.omg as proof;

data AliasFlag = bool8;

data Color [copy] {
    case Red;
    case Green;
    case Blue;
}

let invert_unsized(flag: bool): bool = !flag;
let invert_byte(flag: bool8): bool8 = !flag;
let invert_bit(flag: bool1): bool1 = !flag;
let invert_wide(flag: bool<16>): bool<16> = !flag;
let invert_alias(flag: AliasFlag): AliasFlag = !flag;
let cast_roundtrip(flag: bool8): bool = (flag as bool);
let cast_to_byte(flag: bool): bool8 = (flag as bool8);
let is_green(color: Color): bool = match color {
    Color::Red -> false,
    Color::Green -> true,
    Color::Blue -> false,
};

let truth_not_false(): |proof|::Identity::<bool>(invert_unsized(false), true) =
    |proof|::reflexivity(true);
let truth_not_true(): |proof|::Identity::<bool>(invert_unsized(true), false) =
    |proof|::reflexivity(false);
let truth_and_tt(): |proof|::Identity::<bool>(true && true, true) =
    |proof|::reflexivity(true);
let truth_and_tf(): |proof|::Identity::<bool>(true && false, false) =
    |proof|::reflexivity(false);
let truth_or_ft(): |proof|::Identity::<bool>(false || true, true) =
    |proof|::reflexivity(true);
let truth_or_ff(): |proof|::Identity::<bool>(false || false, false) =
    |proof|::reflexivity(false);
let truth_eq_ff(): |proof|::Identity::<bool>(false == false, true) =
    |proof|::reflexivity(true);
let truth_ne_tf(): |proof|::Identity::<bool>(true != false, true) =
    |proof|::reflexivity(true);
let truth_sized_carriers(): |proof|::Identity::<bool8>(invert_byte(false), true) =
    |proof|::reflexivity(true);
let truth_bit_carrier(): |proof|::Identity::<bool1>(invert_bit(true), false) =
    |proof|::reflexivity(false);
let truth_wide_carrier(): |proof|::Identity::<bool<16>>(invert_wide(false), true) =
    |proof|::reflexivity(true);
let truth_alias_carrier(): |proof|::Identity::<AliasFlag>(invert_alias(true), false) =
    |proof|::reflexivity(false);
let truth_cast_preserves(flag: bool8): |proof|::Identity::<bool>(cast_roundtrip(flag), flag as bool) =
    |proof|::reflexivity(flag as bool);
let truth_cast_to_byte_true(): |proof|::Identity::<bool8>(cast_to_byte(true), true) =
    |proof|::reflexivity(true);
let truth_color_green(): |proof|::Identity::<bool>(is_green(Color::Green), true) =
    |proof|::reflexivity(true);
let truth_color_red(): |proof|::Identity::<bool>(is_green(Color::Red), false) =
    |proof|::reflexivity(false);

machine prove_int_bridge(left: u64, right: u64) -> u64
    requires left == right
    ensures result == right
{
    left
}

machine check_unsized_guard(flag: bool) -> bool
    requires flag == false
    ensures result == true
{
    !flag
}

machine check_negated_guard(flag: bool) -> bool
    requires !flag
    ensures result == true
{
    transition flag {
        false -> true,
        true -> false,
    }
}

machine main() crashes? Trap {
    let raw_noncanonical: u8 = 0x80u8;
    let viewed_byte: bool8 = $(@raw_noncanonical as @bool8);
    let color: Color = Color::Green;
    let color_is_green: bool = match color {
        Color::Green -> true,
        _ -> false,
    };
    let same_num: u64 = prove_int_bridge(42u64, 42u64);
    let flipped: bool = check_unsized_guard(false);
    let guarded: bool = check_negated_guard(false);
    match viewed_byte
        && (viewed_byte as bool)
        && color_is_green
        && same_num == 42u64
        && flipped
        && guarded
        && raw_noncanonical == 0x80u8
    {
        true -> {},
        false -> { crash Trap; },
    };
}
";
    program::assert_silent_return(source);

    for (label, expected_fragment, bad_source) in [
        (
            "false identity true == false in mathematical kernel",
            "mathematical kernel",
            r"
use {omega}/language/core/proof/foundation.omg as proof;
let bad(): |proof|::Identity::<bool>(true, false) = |proof|::reflexivity(false);
machine main() {}
",
        ),
        (
            "false negation !true == true in mathematical kernel",
            "mathematical kernel",
            r"
use {omega}/language/core/proof/foundation.omg as proof;
let bad(): |proof|::Identity::<bool>(!true, true) = |proof|::reflexivity(true);
machine main() {}
",
        ),
        (
            "false integer bridge when left != right",
            "cannot prove ensures",
            r"
machine bad(left: u64, right: u64) -> u64
    requires !(left == right)
    ensures result == right
{
    left
}
machine main() {}
",
        ),
        (
            "false unsized guard when flag == true",
            "cannot prove ensures",
            r"
machine bad(flag: bool) -> bool
    requires flag == true
    ensures result == true
{
    !flag
}
machine main() {}
",
        ),
        (
            "false finite-sum predicate is_green(Red) == true in mathematical kernel",
            "mathematical kernel",
            r"
use {omega}/language/core/proof/foundation.omg as proof;
data Color [copy] {
    case Red;
    case Green;
    case Blue;
}
let is_green(color: Color): bool = match color {
    Color::Red -> false,
    Color::Green -> true,
    Color::Blue -> false,
};
let bad(): |proof|::Identity::<bool>(is_green(Color::Red), true) = |proof|::reflexivity(true);
machine main() {}
",
        ),
    ] {
        let (output, report) = program::invoke(bad_source, &["--check"]);
        assert!(
            !output.status.success() && report.contains(expected_fragment),
            "expected refusal containing `{expected_fragment}` for {label}, got:\n{report}"
        );
    }
}

#[test]
fn boolean_dependent_match_supports_relevant_and_strict_motives_and_rejects_swapped_branches() {
    let source = r"
use {omega}/language/core/proof/foundation.omg as proof;

data Left [copy] { case L0; }
data Right [copy] { case R0; }

let choose_type(flag: bool): |proof|::Type<0> =
    match flag {
        false -> Left,
        true -> Right,
    };

let choose_value(flag: bool): choose_type(flag) =
    match flag {
        false -> Left::L0,
        true -> Right::R0,
    };

let double_not_unsized(flag: bool): |proof|::Identity::<bool>(!(!flag), flag) =
    match flag {
        false -> |proof|::reflexivity(false),
        true -> |proof|::reflexivity(true),
    };

let double_not_byte(flag: bool8): |proof|::Identity::<bool8>(!(!flag), flag) =
    match flag {
        false -> |proof|::reflexivity(false),
        true -> |proof|::reflexivity(true),
    };

let double_not_wide(flag: bool<16>): |proof|::Identity::<bool<16>>(!(!flag), flag) =
    match flag {
        false -> |proof|::reflexivity(false),
        true -> |proof|::reflexivity(true),
    };

let and_right_true(flag: bool): |proof|::Identity::<bool>(flag && true, flag) =
    match flag {
        false -> |proof|::reflexivity(false),
        _ -> |proof|::reflexivity(true),
    };

let choose_type_reverted(
    flag: bool,
    witness: choose_type(flag)
): choose_type(flag) =
    match flag {
        false -> witness,
        true -> witness,
    };

machine main() {}
";
    let (output, report) = program::invoke(source, &["--check"]);
    assert!(
        output.status.success(),
        "expected dependent Boolean match proofs to pass:\n{report}"
    );

    for (label, bad_source) in [
        (
            "swapped strict branch proofs",
            r"
use {omega}/language/core/proof/foundation.omg as proof;
let bad(flag: bool): |proof|::Identity::<bool>(!(!flag), flag) =
    match flag {
        false -> |proof|::reflexivity(true),
        true -> |proof|::reflexivity(false),
    };
machine main() {}
",
        ),
        (
            "swapped relevant branch values",
            r"
use {omega}/language/core/proof/foundation.omg as proof;
data Left [copy] { case L0; }
data Right [copy] { case R0; }
let choose_type(flag: bool): |proof|::Type<0> =
    match flag {
        false -> Left,
        true -> Right,
    };
let bad(flag: bool): choose_type(flag) =
    match flag {
        false -> Right::R0,
        true -> Left::L0,
    };
machine main() {}
",
        ),
        (
            "missing true branch in dependent Boolean match",
            r"
use {omega}/language/core/proof/foundation.omg as proof;
let bad(flag: bool): |proof|::Identity::<bool>(!(!flag), flag) =
    match flag {
        false -> |proof|::reflexivity(false),
    };
machine main() {}
",
        ),
    ] {
        let (bad_output, bad_report) = program::invoke(bad_source, &["--check"]);
        assert!(
            !bad_output.status.success(),
            "expected refusal for {label}, but check succeeded:\n{bad_report}"
        );
    }
}

#[test]
fn mathematical_generic_proof_constructors_and_computational_refusal() {
    // Positive: generic constructors storing `|proof|::box(...)` or `bool` inside
    // mathematical `let` definitions are erased and must not trigger computational
    // unsized-Boolean field storage refusals.
    let math_pass = r"
use {omega}/language/core/proof/foundation.omg as proof;

public data Both<Left, Right> {
    case Pair(left: Left, right: Right);
}

public let And<v: |proof|::Level>(
    Left: |proof|::Strict<v>,
    Right: |proof|::Strict<v>
): |proof|::Strict<v> = |proof|::Squash::<Both<|proof|::Box<Left>, |proof|::Box<Right>>>;

public let and_intro<
    v: |proof|::Level,
    Left: |proof|::Strict<v>,
    Right: |proof|::Strict<v>
>(
    left: Left,
    right: Right
): And<v>(Left, Right) =
    |proof|::squash(Both::Pair {
        left: |proof|::box(left),
        right: |proof|::box(right)
    });

public let math_bool_pair(flag: bool): Both<bool, bool> =
    Both::Pair { left: flag, right: !flag };

public data PointedCarrier<carrier_level: |proof|::Level> {
    Carrier: |proof|::Type<carrier_level>;
    basepoint: Carrier;
}

public let pointed_carrier_pack<carrier_level: |proof|::Level>(
    Carrier: |proof|::Type<carrier_level>,
    basepoint: Carrier
): PointedCarrier<carrier_level> =
    PointedCarrier { Carrier: Carrier, basepoint: basepoint };

public let pointed_carrier_basepoint<carrier_level: |proof|::Level>(
    bundle: PointedCarrier<carrier_level>
): bundle.Carrier = bundle.basepoint;

public let pointed_carrier_basepoint_beta<carrier_level: |proof|::Level>(
    Carrier: |proof|::Type<carrier_level>,
    basepoint: Carrier
): |proof|::Identity::<Carrier>(
    pointed_carrier_basepoint::<carrier_level>(
        pointed_carrier_pack::<carrier_level>(Carrier, basepoint)
    ),
    basepoint
) = |proof|::reflexivity(basepoint);

machine main() {}
";
    let (output, report) = program::invoke(math_pass, &["--check", "--verify"]);
    assert!(
        output.status.success(),
        "mathematical generic proof/bool constructors must pass --check --verify:\n{report}"
    );

    // Negative twin: constructing the same generic `Both::Pair` with computational
    // unsized `bool` inside a computational `machine` must still be refused.
    let comp_fail = r"
public data Both<Left, Right> {
    case Pair(left: Left, right: Right);
}

machine consume<T>(value: T) {}

machine bad(flag: bool) {
    consume(Both::Pair { left: flag, right: 1u64 });
}

machine main() {
    bad(true);
}
";
    let (bad_output, bad_report) = program::invoke(comp_fail, &["--check"]);
    assert!(
        !bad_output.status.success(),
        "computational generic field storage of unsized bool must still be refused:\n{bad_report}"
    );
    assert!(
        bad_report.contains("generic field storage"),
        "expected generic field storage diagnostic:\n{bad_report}"
    );
}
