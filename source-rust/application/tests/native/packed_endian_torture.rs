// End-to-end torture suite for packed layouts, odd-offset unaligned loads/stores,
// size_of/align_of invariants, zero-initialization (including padding), and
// little-endian/big-endian byte-view (@[u8]) codec round-trips.
//
// Every positive case asserts bit-exact stdout and exit-code agreement across:
//   1. Psi interpreter (`omega run`)
//   2. Native `Optimizations::disable_all` `--every-validator`
//   3. Native full optimizations `--every-validator`
//
// Negative controls verify fail-closed refusal (0 ICEs, non-zero exit) for
// invalid FixedLayout plans (overlap, OOB, bad align, unaligned At) and
// out-of-bounds byte-view operations.

#[path = "../support/project.rs"]
mod project;

use std::path::Path;
use target::TargetProfile;

fn host_build_with_console(product_name: &str) -> String {
    let target = TargetProfile::host().target_name();
    format!(
        r#"use main.omg as app;
use {{omega}}/build/dependency.omg;
use {{omega}}/language/core/authority/process_authority.omg as streams;

machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "{product_name}" }};
    let allowed: [BoundaryServiceReference; 1] = [
        Build::service::<|streams|::StandardOutput>(builder)
    ];
    let system_dependency: DependencyDescription = |dependency|::from_source(Source::Bundled {{
        name: "system"
    }});
    _ = |dependency|::add(builder, system_dependency, @allowed[..]);
    Build::bind(builder, {target}::ProgramEntry, |app|::main);
}}
"#
    )
}

fn host_build_minimal(product_name: &str) -> String {
    let target = TargetProfile::host().target_name();
    format!(
        r#"use main.omg as app;

machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "{product_name}" }};
    Build::bind(builder, {target}::ProgramEntry, |app|::main);
}}
"#
    )
}

fn run_psi(project_directory: &Path, library_root: &Path) -> std::process::Output {
    project::observe_command(
        std::process::Command::new(env!("CARGO_BIN_EXE_omega"))
            .args(["run", "build.omg"])
            .current_dir(project_directory)
            .env("OMEGA_LIBRARY_ROOT", library_root),
    )
}

fn build_and_run_native(
    project_directory: &Path,
    library_root: &Path,
    extra_arguments: &[&str],
    manifest: &str,
) -> project::BuiltProgram {
    let mut command = std::process::Command::new(env!("CARGO_BIN_EXE_omega"));
    command.arg("build");
    for argument in extra_arguments {
        command.arg(argument);
    }
    command
        .arg(manifest)
        .current_dir(project_directory)
        .env("OMEGA_LIBRARY_ROOT", library_root);
    project::build_and_run_command(&mut command)
}

fn assert_psi_and_native_agree(case_name: &str, build_source: &str, main_source: &str) {
    let library_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../source/library");
    let build_disabled = build_source.replace(
        "    Build::bind(",
        "    Optimizations::disable_all(@mutable builder.optimizations);\n    Build::bind(",
    );
    let scratch = project::stage(
        case_name,
        &[
            ("build.omg", build_source),
            ("build_disabled.omg", &build_disabled),
            ("main.omg", main_source),
        ],
    );

    let psi_output = run_psi(scratch.path(), &library_root);
    assert!(
        psi_output.status.success(),
        "[{case_name}] Psi execution failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&psi_output.stdout),
        String::from_utf8_lossy(&psi_output.stderr)
    );

    for (label, manifest) in [
        ("native disable_all --every-validator", "build_disabled.omg"),
        ("native --every-validator", "build.omg"),
    ] {
        let built = build_and_run_native(
            scratch.path(),
            &library_root,
            &["--every-validator"],
            manifest,
        );
        assert!(
            built.compiler.status.success(),
            "[{case_name}] {label} build failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&built.compiler.stdout),
            String::from_utf8_lossy(&built.compiler.stderr)
        );
        let native_output = built
            .execution
            .expect("native executable must run when build succeeds");
        assert!(
            native_output.status.success(),
            "[{case_name}] {label} execution failed (code {:?}):\nstdout: {}\nstderr: {}",
            native_output.status.code(),
            String::from_utf8_lossy(&native_output.stdout),
            String::from_utf8_lossy(&native_output.stderr)
        );
        assert_eq!(
            psi_output.status.code(),
            native_output.status.code(),
            "[{case_name}] {label} exit code mismatch"
        );
        assert_eq!(
            String::from_utf8_lossy(&psi_output.stdout),
            String::from_utf8_lossy(&native_output.stdout),
            "[{case_name}] {label} stdout mismatch against Psi"
        );
        assert_eq!(
            psi_output.stdout, native_output.stdout,
            "[{case_name}] {label} raw stdout byte mismatch against Psi"
        );
    }
}

fn assert_refused_without_ice(case_name: &str, build_source: &str, main_source: &str) {
    let library_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../source/library");
    let scratch = project::stage(
        case_name,
        &[("build.omg", build_source), ("main.omg", main_source)],
    );
    let output = project::observe_command(
        std::process::Command::new(env!("CARGO_BIN_EXE_omega"))
            .args(["--check", "build.omg"])
            .current_dir(scratch.path())
            .env("OMEGA_LIBRARY_ROOT", &library_root),
    );
    let combined = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(
        !output.status.success(),
        "[{case_name}] invalid program unexpectedly passed --check:\n{combined}"
    );
    let lowercase = combined.to_ascii_lowercase();
    assert!(
        !lowercase.contains("panicked at") && !lowercase.contains("internal compiler error"),
        "[{case_name}] compiler panicked or ICEd on negative control:\n{combined}"
    );
}

const PACKED_POLICY_AND_HEX_HELPERS: &str = r#"use {omega}/language/core/memory/c_layout.omg;
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/option.omg;
use {omega}/language/core/authority/process_authority.omg as streams;
use {system}/console/console.omg;

// Generic byte-packed FixedLayout policies (little-endian and big-endian).
// Fields with alignment == 1 (u8, nested Packed<T>, [Packed<T>; N]) use direct
// `FieldPlan::At { offset }`. Multi-byte scalars with alignment > 1 are placed
// at arbitrary unaligned byte offsets via 8-bit `FieldPlan::Bits` containers,
// keeping the overall record alignment at 1 with zero padding.
public data PackedLe<Value> = |layout|::LayoutStorage<Value, PackedLePolicy<Value>>;
public data PackedBe<Value> = |layout|::LayoutStorage<Value, PackedBePolicy<Value>>;

public PackedLePolicy<Value> satisfies |layout|::Layout<Value> {
    public machine plan(
        schema: |layout|::Schema,
        target: |layout|::LayoutTarget
    ) -> |layout|::LayoutPlan
        reaches none
    {
        plan_packed(schema, false)
    }
}

public PackedBePolicy<Value> satisfies |layout|::Layout<Value> {
    public machine plan(
        schema: |layout|::Schema,
        target: |layout|::LayoutTarget
    ) -> |layout|::LayoutPlan
        reaches none
    {
        plan_packed(schema, true)
    }
}

machine plan_packed(schema: |layout|::Schema, big_endian: bool8) -> |layout|::LayoutPlan
    reaches none
{
    mutable entries: [|layout|::FieldEntry; 64];
    let initial: |layout|::LayoutPlan = |layout|::LayoutPlan {
        entries: entries,
        entry_count: 0,
        size_fixed: 0,
        size_is_dynamic: false,
        align: 1
    };
    transition schema.case_count == 0 && schema.field_count > 0 && schema.field_count <= 64 {
        true -> pack_fields(schema.field_count, schema.fields, initial, 0, 0, 0, big_endian, 65),
        _ -> pack_unsupported(initial)
    }
}

machine pack_unsupported(plan: |layout|::LayoutPlan) -> |layout|::LayoutPlan
    reaches none
{
    mutable updated: |layout|::LayoutPlan = move plan;
    updated.entry_count = 65;
    updated
}

machine emit_byte_fragments(
    plan: |layout|::LayoutPlan,
    entry_index: u64,
    field_key: u64,
    base_offset: u64,
    byte_size: u64,
    byte_pos: u64,
    big_endian: bool8
) -> |layout|::LayoutPlan
    reaches none
    terminates by byte_size - byte_pos
    requires entry_index <= 64 && byte_size <= 8 && byte_pos <= byte_size && entry_index + (byte_size - byte_pos) <= 64 && base_offset <= 1000000u64
{
    transition byte_pos < byte_size {
        true -> emit_byte_fragments_advance(move plan, entry_index, field_key, base_offset, byte_size, byte_pos, big_endian),
        false -> plan
    }

    machine emit_byte_fragments_advance(plan: |layout|::LayoutPlan, entry_index: u64, field_key: u64, base_offset: u64, byte_size: u64, byte_pos: u64, big_endian: bool8) -> |layout|::LayoutPlan
    reaches none
    terminates by byte_size - byte_pos
    requires entry_index <= 64 && byte_size <= 8 && byte_pos <= byte_size && entry_index + (byte_size - byte_pos) <= 64 && base_offset <= 1000000u64
        requires byte_pos < byte_size {
            let container_offset: u64 = match big_endian {
                true -> base_offset + (byte_size - 1u64 - byte_pos),
                false -> base_offset + byte_pos
            };
            mutable updated: |layout|::LayoutPlan = move plan;
            updated.entries[entry_index] = |layout|::FieldEntry {
                key: field_key,
                representation: |layout|::FieldPlan::Bits {
                    container: container_offset,
                    container_width: 8,
                    destination_lsb: 0,
                    source_lsb: byte_pos * 8u64,
                    width: 8
                }
            };
            updated.entry_count = entry_index + 1u64;
            emit_byte_fragments(updated, entry_index + 1u64, field_key, base_offset, byte_size, byte_pos + 1u64, big_endian)
        }
}

machine pack_fields(
    field_count: u64,
    fields: [|layout|::SchemaField; 64],
    plan: |layout|::LayoutPlan,
    field_index: u64,
    entry_index: u64,
    byte_offset: u64,
    big_endian: bool8,
    remaining_steps: u64
) -> |layout|::LayoutPlan
    reaches none
    terminates by remaining_steps
    requires field_index <= 64 && entry_index <= 64 && remaining_steps >= 1 && remaining_steps <= 65 && byte_offset <= 1000000u64
{
    transition field_index < field_count && field_index < 64 && remaining_steps > 1 {
        true -> place_one(field_count, fields, plan, field_index, entry_index, byte_offset, big_endian, remaining_steps - 1),
        _ -> finish_pack(plan, byte_offset)
    }
    machine place_one(
        field_count: u64,
        fields: [|layout|::SchemaField; 64],
        plan: |layout|::LayoutPlan,
        field_index: u64,
        entry_index: u64,
        byte_offset: u64,
        big_endian: bool8,
        remaining_steps: u64
    ) -> |layout|::LayoutPlan
        terminates by remaining_steps
        requires field_index < 64 && entry_index <= 64 && remaining_steps >= 1 && remaining_steps <= 64 && byte_offset <= 1000000u64
    {
        let field_size: u64 = fields[field_index].size;
        let field_align: u64 = fields[field_index].align;
        let field_key: u64 = fields[field_index].key;
        transition field_size <= 100000u64 && byte_offset + field_size <= 1000000u64 {
            true -> place_one_finish(field_count, fields, move plan, field_index, entry_index, byte_offset, big_endian, remaining_steps, field_key, field_align, field_size),
            false -> pack_unsupported(plan)
        }

        machine place_one_finish(field_count: u64, fields: [|layout|::SchemaField; 64], plan: |layout|::LayoutPlan, field_index: u64, entry_index: u64, byte_offset: u64, big_endian: bool8, remaining_steps: u64, field_key: u64, field_align: u64, field_size: u64) -> |layout|::LayoutPlan
        terminates by remaining_steps
        requires field_index < 64 && entry_index <= 64 && remaining_steps >= 1 && remaining_steps <= 64 && byte_offset <= 1000000u64
            requires field_size <= 100000u64 && byte_offset + field_size <= 1000000u64 {
                transition field_align == 1u64 {
                    true -> place_one_step_2(field_count, fields, move plan, field_index, entry_index, byte_offset, big_endian, remaining_steps, field_key, field_align, field_size),
                    false -> place_one_step_3(field_count, fields, plan, field_index, entry_index, byte_offset, big_endian, remaining_steps, field_key, field_align, field_size)
                }

                machine place_one_step_2(field_count: u64, fields: [|layout|::SchemaField; 64], plan: |layout|::LayoutPlan, field_index: u64, entry_index: u64, byte_offset: u64, big_endian: bool8, remaining_steps: u64, field_key: u64, field_align: u64, field_size: u64) -> |layout|::LayoutPlan
        terminates by remaining_steps
        requires field_index < 64 && entry_index <= 64 && remaining_steps >= 1 && remaining_steps <= 64 && byte_offset <= 1000000u64
            requires field_size <= 100000u64 && byte_offset + field_size <= 1000000u64
                    requires field_align == 1u64 {
                        transition entry_index < 64u64 {
                            true -> place_one_step_4(field_count, fields, move plan, field_index, entry_index, byte_offset, big_endian, remaining_steps, field_key, field_align, field_size),
                            false -> pack_unsupported(plan)
                        }

                        machine place_one_step_4(field_count: u64, fields: [|layout|::SchemaField; 64], plan: |layout|::LayoutPlan, field_index: u64, entry_index: u64, byte_offset: u64, big_endian: bool8, remaining_steps: u64, field_key: u64, field_align: u64, field_size: u64) -> |layout|::LayoutPlan
        terminates by remaining_steps
        requires field_index < 64 && entry_index <= 64 && remaining_steps >= 1 && remaining_steps <= 64 && byte_offset <= 1000000u64
            requires field_size <= 100000u64 && byte_offset + field_size <= 1000000u64
                    requires field_align == 1u64
                            requires entry_index < 64u64 {
                                mutable updated: |layout|::LayoutPlan = move plan;
                                updated.entries[entry_index] = |layout|::FieldEntry {
                                    key: field_key,
                                    representation: |layout|::FieldPlan::At { offset: byte_offset }
                                };
                                updated.entry_count = entry_index + 1u64;
                                pack_fields(field_count, fields, updated, field_index + 1u64, entry_index + 1u64, byte_offset + field_size, big_endian, remaining_steps)
                            }
                    }

                machine place_one_step_3(field_count: u64, fields: [|layout|::SchemaField; 64], plan: |layout|::LayoutPlan, field_index: u64, entry_index: u64, byte_offset: u64, big_endian: bool8, remaining_steps: u64, field_key: u64, field_align: u64, field_size: u64) -> |layout|::LayoutPlan
        terminates by remaining_steps
        requires field_index < 64 && entry_index <= 64 && remaining_steps >= 1 && remaining_steps <= 64 && byte_offset <= 1000000u64
            requires field_size <= 100000u64 && byte_offset + field_size <= 1000000u64
                    requires field_align != 1u64 {
                        transition field_size <= 8u64 && entry_index + field_size <= 64u64 {
                            true -> place_one_step_4(field_count, fields, plan, field_index, entry_index, byte_offset, big_endian, remaining_steps, field_key, field_align, field_size),
                            false -> pack_unsupported(plan)
                        }

                        machine place_one_step_4(field_count: u64, fields: [|layout|::SchemaField; 64], plan: |layout|::LayoutPlan, field_index: u64, entry_index: u64, byte_offset: u64, big_endian: bool8, remaining_steps: u64, field_key: u64, field_align: u64, field_size: u64) -> |layout|::LayoutPlan
        terminates by remaining_steps
        requires field_index < 64 && entry_index <= 64 && remaining_steps >= 1 && remaining_steps <= 64 && byte_offset <= 1000000u64
            requires field_size <= 100000u64 && byte_offset + field_size <= 1000000u64
                    requires field_align != 1u64
                            requires field_size <= 8u64 && entry_index + field_size <= 64u64 {
                                let next_plan: |layout|::LayoutPlan = emit_byte_fragments(plan, entry_index, field_key, byte_offset, field_size, 0u64, big_endian);
                                pack_fields(field_count, fields, next_plan, field_index + 1u64, entry_index + field_size, byte_offset + field_size, big_endian, remaining_steps)
                            }
                    }
            }
    }
    machine finish_pack(
        plan: |layout|::LayoutPlan,
        total_size: u64
    ) -> |layout|::LayoutPlan {
        mutable updated: |layout|::LayoutPlan = move plan;
        updated.size_fixed = total_size;
        updated.align = 1;
        updated
    }
}

machine hex_digit(nibble: u8) -> u8
    requires nibble < 16u8
    reaches none
{
    transition nibble < 10u8 {
        true -> 48u8 + nibble,
        false -> 87u8 + nibble
    }
}

machine emit_hex_bytes(label: @[u8], bytes: @[u8])
    reaches |streams|::StandardOutput
{
    |console|::Console::write(label);
    |console|::Console::write(":");
    emit_loop(bytes, 0u64);
    |console|::Console::write("\n");

    machine emit_loop(bytes: @[u8], byte_index: u64)
        terminates by bytes.length - byte_index
        requires byte_index <= bytes.length
        reaches |streams|::StandardOutput
    {
        transition byte_index < bytes.length {
            true -> emit_loop_advance(bytes, byte_index),
            false -> {}
        }

        machine emit_loop_advance(bytes: @[u8], byte_index: u64)
        terminates by bytes.length - byte_index
        requires byte_index <= bytes.length
        reaches |streams|::StandardOutput
            requires byte_index < bytes.length {
                let current_byte: u8 = bytes[byte_index];
                let high_nibble: u8 = current_byte / 16u8;
                let low_nibble: u8 = current_byte % 16u8;
                let pair: [u8; 2] = [hex_digit(high_nibble), hex_digit(low_nibble)];
                |console|::Console::write(@pair[..]);
                emit_loop(bytes, byte_index + 1u64)
            }
    }
}

machine emit_u64_hex(label: @[u8], value: u64)
    reaches |streams|::StandardOutput
{
    let raw_bytes: @[u8; 8] = @value as @[u8; 8];
    emit_hex_bytes(label, @raw_bytes[..]);
}
"#;

#[test]
fn packed_unaligned_scalar_float_nested_array_torture() {
    let build = host_build_with_console("packed_unaligned_torture");
    let main_source = format!(
        r#"{PACKED_POLICY_AND_HEX_HELPERS}

// 1. Packed scalar record (size = 1 + 2 + 4 + 8 = 15, align = 1).
// Every multi-byte field sits at an odd byte offset (1, 3, 7).
data InnerIntPayload [copy] {{
    lead_byte: u8;
    unaligned_u16: u16;
    unaligned_u32: u32;
    unaligned_u64: u64;
}}

// 2. Explicit odd-offset policy placing fields at offsets 1, 3, 5, 7, 13 (size = 21, align = 1).
data OddOffsetsRecord [copy] {{
    at_one: u16;
    at_three: u16;
    at_five: u16;
    at_seven: u32;
    at_thirteen: u64;
}}

OddOffsetsPolicy satisfies |layout|::Layout<OddOffsetsRecord> {{
    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan
        reaches none
    {{
        mutable entries: [|layout|::FieldEntry; 64];
        let plan0: |layout|::LayoutPlan = |layout|::LayoutPlan {{
            entries: entries,
            entry_count: 0,
            size_fixed: 21,
            size_is_dynamic: false,
            align: 1
        }};
        let plan1: |layout|::LayoutPlan = emit_byte_fragments(plan0, 0u64, schema.fields[0].key, 1u64, 2u64, 0u64, false);
        let plan2: |layout|::LayoutPlan = emit_byte_fragments(plan1, 2u64, schema.fields[1].key, 3u64, 2u64, 0u64, false);
        let plan3: |layout|::LayoutPlan = emit_byte_fragments(plan2, 4u64, schema.fields[2].key, 5u64, 2u64, 0u64, false);
        let plan4: |layout|::LayoutPlan = emit_byte_fragments(plan3, 6u64, schema.fields[3].key, 7u64, 4u64, 0u64, false);
        emit_byte_fragments(plan4, 10u64, schema.fields[4].key, 13u64, 8u64, 0u64, false)
    }}
}}

// 3. Nested packed record combining LE packed child @ 1, BE packed child @ 17,
//    array of packed structs [PackedLe<InnerIntPayload>; 3] @ 33 (elements at 33, 48, 63),
//    and trailing unaligned u64 @ 79 -> total size 87, align 1.
data OuterPackedPayload [copy] {{
    prefix: u8;
    inner_le: PackedLe<InnerIntPayload>;
    spacer_one: u8;
    inner_be: PackedBe<InnerIntPayload>;
    spacer_two: u8;
    packed_array: [PackedLe<InnerIntPayload>; 3];
    spacer_three: u8;
    tail_u64: u64;
}}

// 4. Natural vs CLayout comparison records with full scalar + float + array + nested packed fields.
data FullMixPayload [copy] {{
    lead_byte: u8;
    word_u16: u16;
    word_u32: u32;
    word_u64: u64;
    single_f32: f32;
    double_f64: f64;
    floats_f32: [f32; 3];
    floats_f64: [f64; 2];
}}

// CLayout containing a nested PackedLe child at offset 1 (align 1) and aligned f32/f64/u64.
data CContainerPayload [copy] {{
    header: u8;
    packed_child: PackedLe<InnerIntPayload>;
    ratio_f32: f32;
    ratio_f64: f64;
    footer_u64: u64;
}}

machine roundtrip_inner_by_value(input: PackedLe<InnerIntPayload>) -> PackedLe<InnerIntPayload>
    requires input.lead_byte <= 200u8 && input.unaligned_u16 <= 50000u16 && input.unaligned_u32 <= 3000000000u32 && input.unaligned_u64 <= 10000000000000000000u64
    reaches none
{{
    mutable copy: PackedLe<InnerIntPayload> = input;
    copy.lead_byte = copy.lead_byte + 1u8;
    copy.unaligned_u16 = copy.unaligned_u16 + 0x0102u16;
    copy.unaligned_u32 = copy.unaligned_u32 + 0x00010003u32;
    copy.unaligned_u64 = copy.unaligned_u64 + 0x0000000100000005u64;
    copy
}}

machine roundtrip_inner_be_by_value(input: PackedBe<InnerIntPayload>) -> PackedBe<InnerIntPayload>
    requires input.lead_byte <= 200u8 && input.unaligned_u16 <= 50000u16 && input.unaligned_u32 <= 3000000000u32 && input.unaligned_u64 <= 10000000000000000000u64
    reaches none
{{
    mutable copy: PackedBe<InnerIntPayload> = input;
    copy.lead_byte = copy.lead_byte + 2u8;
    copy.unaligned_u16 = copy.unaligned_u16 + 0x0204u16;
    copy.unaligned_u32 = copy.unaligned_u32 + 0x00020006u32;
    copy.unaligned_u64 = copy.unaligned_u64 + 0x000000020000000Au64;
    copy
}}

machine mutate_outer_in_place(target: @mutable PackedLe<OuterPackedPayload>)
    reaches none
{{
    match target.inner_le.unaligned_u64 <= 5000000000000000000u64
        && target.inner_be.unaligned_u32 <= 3000000000u32
        && target.packed_array[0].unaligned_u16 <= 50000u16
        && target.packed_array[0].unaligned_u64 <= 5000000000000000000u64 {{
        true -> {{
            target.inner_le.unaligned_u64 = target.inner_le.unaligned_u64 + 100u64;
            target.inner_be.unaligned_u32 = target.inner_be.unaligned_u32 + 55u32;
            target.packed_array[1].unaligned_u16 = target.packed_array[0].unaligned_u16 + 17u16;
            target.packed_array[2].unaligned_u64 = target.packed_array[0].unaligned_u64 + 999u64;
            target.tail_u64 = target.inner_le.unaligned_u64 + target.packed_array[2].unaligned_u64;
        }},
        false -> {{}}
    }};
}}

public machine main()
    reaches |streams|::StandardOutput
    crashes? Trap
{{
    // Exact size_of and align_of checks.
    let inner_le_size: u64 = size_of::<PackedLe<InnerIntPayload>>();
    let inner_le_align: u64 = align_of::<PackedLe<InnerIntPayload>>();
    let inner_be_size: u64 = size_of::<PackedBe<InnerIntPayload>>();
    let inner_be_align: u64 = align_of::<PackedBe<InnerIntPayload>>();
    let odd_size: u64 = size_of::<|layout|::LayoutStorage<OddOffsetsRecord, OddOffsetsPolicy>>();
    let odd_align: u64 = align_of::<|layout|::LayoutStorage<OddOffsetsRecord, OddOffsetsPolicy>>();
    let outer_size: u64 = size_of::<PackedLe<OuterPackedPayload>>();
    let outer_align: u64 = align_of::<PackedLe<OuterPackedPayload>>();
    let arr3_size: u64 = size_of::<[PackedLe<InnerIntPayload>; 3]>();
    let arr3_align: u64 = align_of::<[PackedLe<InnerIntPayload>; 3]>();
    let c_inner_size: u64 = size_of::<|c_layout|::CLayout<InnerIntPayload>>();
    let c_inner_align: u64 = align_of::<|c_layout|::CLayout<InnerIntPayload>>();
    let c_full_size: u64 = size_of::<|c_layout|::CLayout<FullMixPayload>>();
    let c_full_align: u64 = align_of::<|c_layout|::CLayout<FullMixPayload>>();
    let c_cont_size: u64 = size_of::<|c_layout|::CLayout<CContainerPayload>>();
    let c_cont_align: u64 = align_of::<|c_layout|::CLayout<CContainerPayload>>();
    let nat_size: u64 = size_of::<FullMixPayload>();
    let nat_align: u64 = align_of::<FullMixPayload>();

    emit_u64_hex("inner_le_size", inner_le_size);
    emit_u64_hex("inner_le_align", inner_le_align);
    emit_u64_hex("inner_be_size", inner_be_size);
    emit_u64_hex("inner_be_align", inner_be_align);
    emit_u64_hex("odd_size", odd_size);
    emit_u64_hex("odd_align", odd_align);
    emit_u64_hex("outer_size", outer_size);
    emit_u64_hex("outer_align", outer_align);
    emit_u64_hex("arr3_size", arr3_size);
    emit_u64_hex("arr3_align", arr3_align);
    emit_u64_hex("c_inner_size", c_inner_size);
    emit_u64_hex("c_inner_align", c_inner_align);
    emit_u64_hex("c_full_size", c_full_size);
    emit_u64_hex("c_full_align", c_full_align);
    emit_u64_hex("c_cont_size", c_cont_size);
    emit_u64_hex("c_cont_align", c_cont_align);
    emit_u64_hex("nat_size", nat_size);
    emit_u64_hex("nat_align", nat_align);

    let geometry_ok: bool8 =
        inner_le_size == 15u64 && inner_le_align == 1u64
        && inner_be_size == 15u64 && inner_be_align == 1u64
        && odd_size == 21u64 && odd_align == 1u64
        && outer_size == 87u64 && outer_align == 1u64
        && arr3_size == 45u64 && arr3_align == 1u64
        && c_inner_size == 16u64 && c_inner_align == 8u64
        && c_full_size == 64u64 && c_full_align == 8u64
        && c_cont_size == 40u64 && c_cont_align == 8u64
        && nat_size >= 55u64 && nat_align >= 1u64;

    // Exercise unaligned LE & BE packed loads/stores + by-value pass/return.
    mutable inner_le: PackedLe<InnerIntPayload>;
    inner_le.lead_byte = 0xABu8;
    inner_le.unaligned_u16 = 0x1234u16;
    inner_le.unaligned_u32 = 0x89ABCDEFu32;
    inner_le.unaligned_u64 = 0x0123456789ABCDEFu64;

    let inner_le_bytes: @[u8; 15] = @inner_le as @[u8; 15];
    emit_hex_bytes("inner_le_before", @inner_le_bytes[..]);

    let transformed_le: PackedLe<InnerIntPayload> = roundtrip_inner_by_value(inner_le);
    let inner_le_after: @[u8; 15] = @transformed_le as @[u8; 15];
    emit_hex_bytes("inner_le_after", @inner_le_after[..]);

    mutable inner_be: PackedBe<InnerIntPayload>;
    inner_be.lead_byte = 0xABu8;
    inner_be.unaligned_u16 = 0x1234u16;
    inner_be.unaligned_u32 = 0x89ABCDEFu32;
    inner_be.unaligned_u64 = 0x0123456789ABCDEFu64;

    let inner_be_bytes: @[u8; 15] = @inner_be as @[u8; 15];
    emit_hex_bytes("inner_be_before", @inner_be_bytes[..]);

    let transformed_be: PackedBe<InnerIntPayload> = roundtrip_inner_be_by_value(inner_be);
    let inner_be_after: @[u8; 15] = @transformed_be as @[u8; 15];
    emit_hex_bytes("inner_be_after", @inner_be_after[..]);

    // Exercise explicit odd offsets (1, 3, 5, 7, 13) on a packed LayoutStorage record.
    mutable odd_record: |layout|::LayoutStorage<OddOffsetsRecord, OddOffsetsPolicy>;
    odd_record.at_one = 0xBEEFu16;
    odd_record.at_three = 0xCAFEu16;
    odd_record.at_five = 0x4321u16;
    odd_record.at_seven = 0xDEADBEEFu32;
    odd_record.at_thirteen = 0xFEDCBA9876543210u64;
    emit_u64_hex("odd_at_one", odd_record.at_one as u64);
    emit_u64_hex("odd_at_three", odd_record.at_three as u64);
    emit_u64_hex("odd_at_five", odd_record.at_five as u64);
    emit_u64_hex("odd_at_seven", odd_record.at_seven as u64);
    emit_u64_hex("odd_at_thirteen", odd_record.at_thirteen);

    let odd_ok: bool8 =
        odd_record.at_one == 0xBEEFu16
        && odd_record.at_three == 0xCAFEu16
        && odd_record.at_five == 0x4321u16
        && odd_record.at_seven == 0xDEADBEEFu32
        && odd_record.at_thirteen == 0xFEDCBA9876543210u64;

    // Exercise deeply nested OuterPackedPayload with odd-offset LE/BE children & packed array.
    mutable outer: PackedLe<OuterPackedPayload>;
    outer.prefix = 0x55u8;
    outer.inner_le = transformed_le;
    outer.spacer_one = 0x99u8;
    outer.inner_be = transformed_be;
    outer.spacer_two = 0x77u8;
    outer.packed_array[0] = inner_le;
    outer.packed_array[1] = transformed_le;
    outer.packed_array[2] = inner_le;
    outer.spacer_three = 0x33u8;
    outer.tail_u64 = 0u64;

    mutate_outer_in_place(@mutable outer);
    let outer_bytes: @[u8; 87] = @outer as @[u8; 87];
    emit_hex_bytes("outer_bytes", @outer_bytes[..]);

    // Exercise CContainerPayload holding a PackedLe child at offset 1 + floats.
    mutable c_container: |c_layout|::CLayout<CContainerPayload>;
    c_container.header = 0x7Eu8;
    c_container.packed_child = inner_le;
    c_container.ratio_f32 = -12.5f32;
    c_container.ratio_f64 = 3.141592653589793f64;
    c_container.footer_u64 = 0x1122334455667788u64;
    let c_cont_ok: bool8 =
        c_container.header == 0x7Eu8
        && c_container.packed_child.unaligned_u64 == 0x0123456789ABCDEFu64
        && c_container.footer_u64 == 0x1122334455667788u64;
    emit_u64_hex("c_cont_hdr", c_container.header as u64);
    emit_u64_hex("c_cont_child_u64", c_container.packed_child.unaligned_u64);
    emit_u64_hex("c_cont_footer", c_container.footer_u64);
    let c_ratio_f32: f32 = c_container.ratio_f32;
    let c_ratio_f64: f64 = c_container.ratio_f64;
    let c_ratio_f32_bytes: @[u8; 4] = @c_ratio_f32 as @[u8; 4];
    let c_ratio_f64_bytes: @[u8; 8] = @c_ratio_f64 as @[u8; 8];
    emit_hex_bytes("c_cont_f32", @c_ratio_f32_bytes[..]);
    emit_hex_bytes("c_cont_f64", @c_ratio_f64_bytes[..]);

    transition geometry_ok && odd_ok && c_cont_ok {{
        true -> done(),
        false -> fail()
    }}
    machine done() {{}}
    machine fail() crashes Trap {{ crash Trap; }}
}}
"#
    );

    assert_psi_and_native_agree("packed-unaligned-torture", &build, &main_source);
}

#[test]
fn zero_init_nested_and_padding_torture() {
    let build = host_build_with_console("zero_init_padding_torture");
    let main_source = format!(
        r#"{PACKED_POLICY_AND_HEX_HELPERS}

data Status [copy] {{
    case Idle;
    case Running(code: u32);
}}

data NestedNatural [copy] {{
    flag: u8;
    big_id: u64;
    tiny: u8;
    ratio: f64;
    short_tag: u16;
    small_float: f32;
    counts: [u32; 3];
    status: Status;
}}

data OuterNatural [copy] {{
    lead: u8;
    nested: NestedNatural;
    tail_byte: u8;
    tail_wide: u64;
}}

// Tight CLayout record (no padding: 8 + 4 + 4 + 8 = 24 bytes, align 8) so raw bytes are readable.
data TightCRecord [copy] {{
    first_wide: u64;
    first_mid: u32;
    second_mid: u32;
    second_wide: u64;
}}

// CLayout record with internal padding (1..8, 17..20) and trailing padding (25..32).
data PaddedCRecord [copy] {{
    first_byte: u8;
    wide_word: u64;
    middle_byte: u8;
    medium_word: u32;
    last_byte: u8;
}}

// Custom FixedLayout with explicit gaps at offset 0, 3..7, 15..17, 21..24.
data GappedRecord [copy] {{
    short_value: u16;
    wide_value: u64;
    medium_value: u32;
}}

GappedPolicy satisfies |layout|::Layout<GappedRecord> {{
    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan
        reaches none
    {{
        mutable entries: [|layout|::FieldEntry; 64];
        let plan0: |layout|::LayoutPlan = |layout|::LayoutPlan {{
            entries: entries,
            entry_count: 0,
            size_fixed: 24,
            size_is_dynamic: false,
            align: 1
        }};
        let plan1: |layout|::LayoutPlan = emit_byte_fragments(plan0, 0u64, schema.fields[0].key, 1u64, 2u64, 0u64, false);
        let plan2: |layout|::LayoutPlan = emit_byte_fragments(plan1, 2u64, schema.fields[1].key, 7u64, 8u64, 0u64, false);
        emit_byte_fragments(plan2, 10u64, schema.fields[2].key, 17u64, 4u64, 0u64, false)
    }}
}}

// Dirty stack memory with 0xA5 so uninitialized padding leaks are caught immediately.
machine poison_stack_frame(seed: u8) -> u64
    reaches none
{{
    mutable scratch: [u8; 256];
    fill_scratch(@mutable scratch[..], 0u64, seed);
    let first: u64 = scratch[0] as u64;
    let last: u64 = scratch[255] as u64;
    first + last

    machine fill_scratch(target: @mutable [u8], byte_index: u64, byte_value: u8)
        terminates by target.length - byte_index
        requires byte_index <= target.length
        reaches none
    {{
        transition byte_index < target.length {{
            true -> fill_scratch_advance(target, byte_index, byte_value),
            false -> {{}}
        }}

        machine fill_scratch_advance(target: @mutable [u8], byte_index: u64, byte_value: u8)
        terminates by target.length - byte_index
        requires byte_index <= target.length
        reaches none
            requires byte_index < target.length {{
                target[byte_index] = byte_value;
                fill_scratch(target, byte_index + 1u64, byte_value)
            }}
    }}
}}

machine test_zero_init_c_record()
    reaches |streams|::StandardOutput
    crashes? Trap
{{
    let tight_full_zero: |c_layout|::CLayout<TightCRecord> = |c_layout|::CLayout::<TightCRecord> {{ .. }};
    let tight_full_bytes: @[u8; 24] = @tight_full_zero as @[u8; 24];
    emit_hex_bytes("c_tight_full_zero", @tight_full_bytes[..]);

    let tight_partial_zero: |c_layout|::CLayout<TightCRecord> = |c_layout|::CLayout::<TightCRecord> {{
        first_wide: 0x1122334455667788u64,
        second_mid: 0xAABBCCDDu32,
        ..
    }};
    let tight_partial_bytes: @[u8; 24] = @tight_partial_zero as @[u8; 24];
    emit_hex_bytes("c_tight_partial_zero", @tight_partial_bytes[..]);

    let full_zero: |c_layout|::CLayout<PaddedCRecord> = |c_layout|::CLayout::<PaddedCRecord> {{ .. }};
    let partial_zero: |c_layout|::CLayout<PaddedCRecord> = |c_layout|::CLayout::<PaddedCRecord> {{
        first_byte: 0x5Au8,
        medium_word: 0x12345678u32,
        ..
    }};
    emit_u64_hex("c_pad_partial_first", partial_zero.first_byte as u64);
    emit_u64_hex("c_pad_partial_med", partial_zero.medium_word as u64);

    let fields_ok: bool8 =
        tight_full_zero.first_wide == 0u64
        && tight_full_zero.first_mid == 0u32
        && tight_full_zero.second_mid == 0u32
        && tight_full_zero.second_wide == 0u64
        && tight_partial_zero.first_wide == 0x1122334455667788u64
        && tight_partial_zero.first_mid == 0u32
        && tight_partial_zero.second_mid == 0xAABBCCDDu32
        && tight_partial_zero.second_wide == 0u64
        && full_zero.first_byte == 0u8
        && full_zero.wide_word == 0u64
        && full_zero.middle_byte == 0u8
        && full_zero.medium_word == 0u32
        && full_zero.last_byte == 0u8
        && partial_zero.first_byte == 0x5Au8
        && partial_zero.wide_word == 0u64
        && partial_zero.middle_byte == 0u8
        && partial_zero.medium_word == 0x12345678u32
        && partial_zero.last_byte == 0u8;

    transition fields_ok {{
        true -> done(),
        false -> fail()
    }}
    machine done() {{}}
    machine fail() crashes Trap {{ crash Trap; }}
}}

machine test_zero_init_gapped_record()
    reaches |streams|::StandardOutput
    crashes? Trap
{{
    let packed_full_zero: PackedLe<GappedRecord> = PackedLe::<GappedRecord> {{ .. }};
    let packed_full_bytes: @[u8; 14] = @packed_full_zero as @[u8; 14];
    emit_hex_bytes("packed_full_zero", @packed_full_bytes[..]);

    let packed_partial_zero: PackedLe<GappedRecord> = PackedLe::<GappedRecord> {{
        short_value: 0xABCDu16,
        medium_value: 0x87654321u32,
        ..
    }};
    let packed_partial_bytes: @[u8; 14] = @packed_partial_zero as @[u8; 14];
    emit_hex_bytes("packed_partial_zero", @packed_partial_bytes[..]);

    let full_zero: |layout|::LayoutStorage<GappedRecord, GappedPolicy> =
        |layout|::LayoutStorage::<GappedRecord, GappedPolicy> {{ .. }};
    let partial_zero: |layout|::LayoutStorage<GappedRecord, GappedPolicy> =
        |layout|::LayoutStorage::<GappedRecord, GappedPolicy> {{
            short_value: 0xABCDu16,
            medium_value: 0x87654321u32,
            ..
        }};

    let ok: bool8 =
        packed_full_zero.short_value == 0u16
        && packed_full_zero.wide_value == 0u64
        && packed_full_zero.medium_value == 0u32
        && packed_partial_zero.short_value == 0xABCDu16
        && packed_partial_zero.wide_value == 0u64
        && packed_partial_zero.medium_value == 0x87654321u32
        && full_zero.short_value == 0u16
        && full_zero.wide_value == 0u64
        && full_zero.medium_value == 0u32
        && partial_zero.short_value == 0xABCDu16
        && partial_zero.wide_value == 0u64
        && partial_zero.medium_value == 0x87654321u32;

    transition ok {{
        true -> done(),
        false -> fail()
    }}
    machine done() {{}}
    machine fail() crashes Trap {{ crash Trap; }}
}}

machine test_zero_init_nested_natural()
    reaches |streams|::StandardOutput
    crashes? Trap
{{
    let full_zero: OuterNatural = OuterNatural {{ .. }};
    let partial_zero: OuterNatural = OuterNatural {{
        lead: 0x33u8,
        nested: NestedNatural {{
            big_id: 0x778899AABBCCDDEEu64,
            ..
        }},
        ..
    }};

    let status_is_idle: bool8 = full_zero.nested.status in Status::Idle;
    let partial_status_is_idle: bool8 = partial_zero.nested.status in Status::Idle;
    emit_u64_hex("nat_partial_big_id", partial_zero.nested.big_id);
    emit_u64_hex("nat_full_big_id", full_zero.nested.big_id);

    let ok: bool8 =
        full_zero.lead == 0u8
        && full_zero.nested.flag == 0u8
        && full_zero.nested.big_id == 0u64
        && full_zero.nested.tiny == 0u8
        && full_zero.nested.ratio == 0.0f64
        && full_zero.nested.short_tag == 0u16
        && full_zero.nested.small_float == 0.0f32
        && full_zero.nested.counts[0] == 0u32
        && full_zero.nested.counts[1] == 0u32
        && full_zero.nested.counts[2] == 0u32
        && status_is_idle
        && full_zero.tail_byte == 0u8
        && full_zero.tail_wide == 0u64
        && partial_zero.lead == 0x33u8
        && partial_zero.nested.flag == 0u8
        && partial_zero.nested.big_id == 0x778899AABBCCDDEEu64
        && partial_zero.nested.ratio == 0.0f64
        && partial_status_is_idle
        && partial_zero.tail_byte == 0u8
        && partial_zero.tail_wide == 0u64;

    transition ok {{
        true -> done(),
        false -> fail()
    }}
    machine done() {{}}
    machine fail() crashes Trap {{ crash Trap; }}
}}

public machine main()
    reaches |streams|::StandardOutput
    crashes? Trap
{{
    let poison_sum: u64 = poison_stack_frame(0xA5u8);
    emit_u64_hex("poison_sum", poison_sum);
    test_zero_init_c_record();
    let poison_sum_two: u64 = poison_stack_frame(0x5Au8);
    emit_u64_hex("poison_sum_two", poison_sum_two);
    test_zero_init_gapped_record();
    test_zero_init_nested_natural();
}}
"#
    );

    assert_psi_and_native_agree("zero-init-padding-torture", &build, &main_source);
}

#[test]
fn endian_byte_view_codec_roundtrip_torture() {
    let build = host_build_with_console("endian_byte_view_torture");
    let main_source = format!(
        r#"{PACKED_POLICY_AND_HEX_HELPERS}
use {{omega}}/language/core/collections/byte_observation.omg as byte_obs;

data WireHeader [copy] {{
    version: u8;
    port: u16;
    sequence: u32;
    timestamp: u64;
}}

data FloatPair [copy] {{
    gain: f32;
    latitude: f64;
}}

machine write_u16_be(buffer: @mutable [u8], offset: u64, value: u16)
    requires embed(offset) + 2 <= embed(buffer.length)
    reaches none
{{
    buffer[offset] = (value / 256u16) as u8;
    buffer[offset + 1u64] = (value % 256u16) as u8;
}}

machine read_u16_be(buffer: @[u8], offset: u64) -> u16
    requires embed(offset) + 2 <= embed(buffer.length)
    reaches none
{{
    let high_byte: u16 = buffer[offset] as u16;
    let low_byte: u16 = buffer[offset + 1u64] as u16;
    high_byte * 256u16 + low_byte
}}

machine write_u32_be(buffer: @mutable [u8], offset: u64, value: u32)
    requires embed(offset) + 4 <= embed(buffer.length)
    reaches none
{{
    let raw: @[u8; 4] = @value as @[u8; 4];
    buffer[offset] = raw[3];
    buffer[offset + 1u64] = raw[2];
    buffer[offset + 2u64] = raw[1];
    buffer[offset + 3u64] = raw[0];
}}

machine read_u32_be(buffer: @[u8], offset: u64) -> u32
    requires embed(offset) + 4 <= embed(buffer.length)
    reaches none
{{
    let reversed: [u8; 4] = [
        buffer[offset + 3u64],
        buffer[offset + 2u64],
        buffer[offset + 1u64],
        buffer[offset]
    ];
    |byte_obs|::load_u32_le(@reversed[..], 0u64)
}}

machine write_u64_be(buffer: @mutable [u8], offset: u64, value: u64)
    requires embed(offset) + 8 <= embed(buffer.length)
    reaches none
{{
    let raw: @[u8; 8] = @value as @[u8; 8];
    buffer[offset] = raw[7];
    buffer[offset + 1u64] = raw[6];
    buffer[offset + 2u64] = raw[5];
    buffer[offset + 3u64] = raw[4];
    buffer[offset + 4u64] = raw[3];
    buffer[offset + 5u64] = raw[2];
    buffer[offset + 6u64] = raw[1];
    buffer[offset + 7u64] = raw[0];
}}

machine read_u64_be(buffer: @[u8], offset: u64) -> u64
    requires embed(offset) + 8 <= embed(buffer.length)
    reaches none
{{
    let reversed: [u8; 8] = [
        buffer[offset + 7u64],
        buffer[offset + 6u64],
        buffer[offset + 5u64],
        buffer[offset + 4u64],
        buffer[offset + 3u64],
        buffer[offset + 2u64],
        buffer[offset + 1u64],
        buffer[offset]
    ];
    |byte_obs|::load_u64_le(@reversed[..], 0u64)
}}

machine write_f32_be(buffer: @mutable [u8], offset: u64, value: f32)
    requires embed(offset) + 4 <= embed(buffer.length)
    reaches none
{{
    let raw: @[u8; 4] = @value as @[u8; 4];
    buffer[offset] = raw[3];
    buffer[offset + 1u64] = raw[2];
    buffer[offset + 2u64] = raw[1];
    buffer[offset + 3u64] = raw[0];
}}

machine read_f32_be(buffer: @[u8], offset: u64) -> f32
    requires embed(offset) + 4 <= embed(buffer.length)
    reaches none
{{
    let bits: u32 = read_u32_be(buffer, offset);
    let as_float: @f32 = @bits as @f32;
    $as_float
}}

machine write_f64_be(buffer: @mutable [u8], offset: u64, value: f64)
    requires embed(offset) + 8 <= embed(buffer.length)
    reaches none
{{
    let raw: @[u8; 8] = @value as @[u8; 8];
    buffer[offset] = raw[7];
    buffer[offset + 1u64] = raw[6];
    buffer[offset + 2u64] = raw[5];
    buffer[offset + 3u64] = raw[4];
    buffer[offset + 4u64] = raw[3];
    buffer[offset + 5u64] = raw[2];
    buffer[offset + 6u64] = raw[1];
    buffer[offset + 7u64] = raw[0];
}}

machine read_f64_be(buffer: @[u8], offset: u64) -> f64
    requires embed(offset) + 8 <= embed(buffer.length)
    reaches none
{{
    let bits: u64 = read_u64_be(buffer, offset);
    let as_float: @f64 = @bits as @f64;
    $as_float
}}

machine write_f32_le(buffer: @mutable [u8], offset: u64, value: f32)
    requires embed(offset) + 4 <= embed(buffer.length)
    reaches none
{{
    let raw: @[u8; 4] = @value as @[u8; 4];
    buffer[offset] = raw[0];
    buffer[offset + 1u64] = raw[1];
    buffer[offset + 2u64] = raw[2];
    buffer[offset + 3u64] = raw[3];
}}

machine read_f32_le(buffer: @[u8], offset: u64) -> f32
    requires embed(offset) + 4 <= embed(buffer.length)
    reaches none
{{
    let bits: u32 = |byte_obs|::load_u32_le(buffer, offset);
    let as_float: @f32 = @bits as @f32;
    $as_float
}}

machine write_f64_le(buffer: @mutable [u8], offset: u64, value: f64)
    requires embed(offset) + 8 <= embed(buffer.length)
    reaches none
{{
    let raw: @[u8; 8] = @value as @[u8; 8];
    buffer[offset] = raw[0];
    buffer[offset + 1u64] = raw[1];
    buffer[offset + 2u64] = raw[2];
    buffer[offset + 3u64] = raw[3];
    buffer[offset + 4u64] = raw[4];
    buffer[offset + 5u64] = raw[5];
    buffer[offset + 6u64] = raw[6];
    buffer[offset + 7u64] = raw[7];
}}

machine read_f64_le(buffer: @[u8], offset: u64) -> f64
    requires embed(offset) + 8 <= embed(buffer.length)
    reaches none
{{
    let bits: u64 = |byte_obs|::load_u64_le(buffer, offset);
    let as_float: @f64 = @bits as @f64;
    $as_float
}}

machine encode_packet_be(header: @PackedLe<WireHeader>, floats: @FloatPair, buffer: @mutable [u8], base_offset: u64)
    requires embed(base_offset) + 27 <= embed(buffer.length)
    reaches none
{{
    buffer[base_offset] = header.version;
    write_u16_be(buffer, base_offset + 1u64, header.port);
    write_u32_be(buffer, base_offset + 3u64, header.sequence);
    write_u64_be(buffer, base_offset + 7u64, header.timestamp);
    write_f32_be(buffer, base_offset + 15u64, floats.gain);
    write_f64_be(buffer, base_offset + 19u64, floats.latitude);
}}

machine decode_header_be(buffer: @[u8], base_offset: u64) -> PackedLe<WireHeader>
    requires embed(base_offset) + 15 <= embed(buffer.length)
    reaches none
{{
    mutable header: PackedLe<WireHeader>;
    header.version = buffer[base_offset];
    header.port = read_u16_be(buffer, base_offset + 1u64);
    header.sequence = read_u32_be(buffer, base_offset + 3u64);
    header.timestamp = read_u64_be(buffer, base_offset + 7u64);
    header
}}

public machine main()
    reaches |streams|::StandardOutput
    crashes? Trap
{{
    // 1. Unaligned LE primitives at odd offsets 1, 3, 5, 7, 13.
    mutable le_buffer: [u8; 32];
    |byte_obs|::store_u32_le(@mutable le_buffer[..], 1u64, 0x11223344u32);
    |byte_obs|::store_u32_le(@mutable le_buffer[..], 5u64, 0x55667788u32);
    |byte_obs|::store_u64_le(@mutable le_buffer[..], 13u64, 0x0123456789ABCDEFu64);
    emit_hex_bytes("le_odd_buf", @le_buffer[..]);

    let read_le_1: u32 = |byte_obs|::load_u32_le(@le_buffer[..], 1u64);
    let read_le_3: u32 = |byte_obs|::load_u32_le(@le_buffer[..], 3u64);
    let read_le_5: u32 = |byte_obs|::load_u32_le(@le_buffer[..], 5u64);
    let read_le_7: u64 = |byte_obs|::load_u64_le(@le_buffer[..], 7u64);
    let read_le_13: u64 = |byte_obs|::load_u64_le(@le_buffer[..], 13u64);

    emit_u64_hex("read_le_1", read_le_1 as u64);
    emit_u64_hex("read_le_3", read_le_3 as u64);
    emit_u64_hex("read_le_5", read_le_5 as u64);
    emit_u64_hex("read_le_7", read_le_7);
    emit_u64_hex("read_le_13", read_le_13);

    // 2. Big-endian wire encode/decode round-trip at odd base offset 3 into a 40-byte buffer.
    mutable original_header: PackedLe<WireHeader>;
    original_header.version = 7u8;
    original_header.port = 0x1F90u16;
    original_header.sequence = 0xDEADBEEFu32;
    original_header.timestamp = 0xFEDCBA9876543210u64;

    let original_floats: FloatPair = FloatPair {{
        gain: -0.0f32,
        latitude: -37.8136276f64
    }};

    mutable wire_buffer: [u8; 40];
    fill_wire(@mutable wire_buffer[..], 0u64, 0xEEu8);
    encode_packet_be(@original_header, @original_floats, @mutable wire_buffer[..], 3u64);
    emit_hex_bytes("be_wire_buf", @wire_buffer[..]);

    let decoded_header: PackedLe<WireHeader> = decode_header_be(@wire_buffer[..], 3u64);
    let decoded_gain: f32 = read_f32_be(@wire_buffer[..], 18u64);
    let decoded_lat: f64 = read_f64_be(@wire_buffer[..], 22u64);
    let original_bytes: @[u8; 15] = @original_header as @[u8; 15];
    let decoded_bytes: @[u8; 15] = @decoded_header as @[u8; 15];
    let decoded_gain_bytes: @[u8; 4] = @decoded_gain as @[u8; 4];
    let decoded_lat_bytes: @[u8; 8] = @decoded_lat as @[u8; 8];
    emit_hex_bytes("orig_packed", @original_bytes[..]);
    emit_hex_bytes("dec_packed", @decoded_bytes[..]);
    emit_hex_bytes("dec_gain_be_rt", @decoded_gain_bytes[..]);
    emit_hex_bytes("dec_lat_be_rt", @decoded_lat_bytes[..]);

    // 3. Little-endian float round-trip at odd offsets 1 and 13.
    mutable float_le_buf: [u8; 24];
    write_f32_le(@mutable float_le_buf[..], 1u64, -12.5f32);
    write_f64_le(@mutable float_le_buf[..], 13u64, 3.141592653589793f64);
    let rt_f32_le: f32 = read_f32_le(@float_le_buf[..], 1u64);
    let rt_f64_le: f64 = read_f64_le(@float_le_buf[..], 13u64);
    let rt_f32_bytes: @[u8; 4] = @rt_f32_le as @[u8; 4];
    let rt_f64_bytes: @[u8; 8] = @rt_f64_le as @[u8; 8];
    emit_hex_bytes("float_le_buf", @float_le_buf[..]);
    emit_hex_bytes("rt_f32_le", @rt_f32_bytes[..]);
    emit_hex_bytes("rt_f64_le", @rt_f64_bytes[..]);

    // 4. Compare PackedBe<WireHeader> layout directly against manual BE wire bytes!
    mutable packed_be_header: PackedBe<WireHeader>;
    packed_be_header.version = 7u8;
    packed_be_header.port = 0x1F90u16;
    packed_be_header.sequence = 0xDEADBEEFu32;
    packed_be_header.timestamp = 0xFEDCBA9876543210u64;
    let packed_be_bytes: @[u8; 15] = @packed_be_header as @[u8; 15];
    emit_hex_bytes("packed_be_hdr", @packed_be_bytes[..]);

    let le_ok: bool8 =
        read_le_1 == 0x11223344u32
        && read_le_5 == 0x55667788u32
        && read_le_13 == 0x0123456789ABCDEFu64;

    let be_ok: bool8 =
        decoded_header.version == original_header.version
        && decoded_header.port == original_header.port
        && decoded_header.sequence == original_header.sequence
        && decoded_header.timestamp == original_header.timestamp
        && packed_be_bytes[0] == wire_buffer[3]
        && packed_be_bytes[1] == wire_buffer[4]
        && packed_be_bytes[14] == wire_buffer[17]
        && wire_buffer[0] == 0xEEu8
        && wire_buffer[2] == 0xEEu8
        && wire_buffer[30] == 0xEEu8
        && wire_buffer[39] == 0xEEu8;

    transition le_ok && be_ok {{
        true -> done(),
        false -> fail()
    }}
    machine done() {{}}
    machine fail() crashes Trap {{ crash Trap; }}
    machine fill_wire(target: @mutable [u8], byte_index: u64, byte_value: u8)
        terminates by target.length - byte_index
        requires byte_index <= target.length
        reaches none
    {{
        transition byte_index < target.length {{
            true -> fill_wire_advance(target, byte_index, byte_value),
            false -> {{}}
        }}

        machine fill_wire_advance(target: @mutable [u8], byte_index: u64, byte_value: u8)
        terminates by target.length - byte_index
        requires byte_index <= target.length
        reaches none
            requires byte_index < target.length {{
                target[byte_index] = byte_value;
                fill_wire(target, byte_index + 1u64, byte_value)
            }}
    }}
}}
"#
    );

    assert_psi_and_native_agree("endian-byte-view-torture", &build, &main_source);
}

#[test]
fn layout_and_byte_view_negative_controls() {
    let build = host_build_minimal("layout_negative_controls");

    // 1. Overlapping fields in FixedLayout must be refused.
    let overlapping = r#"use {omega}/language/core/memory/layout.omg;
data Pair [copy] { first: u32; second: u32; }
OverlapPolicy satisfies |layout|::Layout<Pair> {
    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan reaches none {
        mutable entries: [|layout|::FieldEntry; 64];
        entries[0] = |layout|::FieldEntry { key: schema.fields[0].key, representation: |layout|::FieldPlan::At { offset: 0 } };
        entries[1] = |layout|::FieldEntry { key: schema.fields[1].key, representation: |layout|::FieldPlan::At { offset: 2 } };
        |layout|::LayoutPlan { entries: entries, entry_count: 2, size_fixed: 8, size_is_dynamic: false, align: 4 }
    }
}
public machine main() {
    let size: u64 = size_of::<|layout|::LayoutStorage<Pair, OverlapPolicy>>();
    let _unused: u64 = size;
}
"#;
    assert_refused_without_ice("neg-overlapping-fields", &build, overlapping);

    // 2. Unaligned direct `FieldPlan::At` for u32 at offset 1 must be refused.
    let unaligned_at = r#"use {omega}/language/core/memory/layout.omg;
data Single [copy] { value: u32; }
UnalignedAtPolicy satisfies |layout|::Layout<Single> {
    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan reaches none {
        mutable entries: [|layout|::FieldEntry; 64];
        entries[0] = |layout|::FieldEntry { key: schema.fields[0].key, representation: |layout|::FieldPlan::At { offset: 1 } };
        |layout|::LayoutPlan { entries: entries, entry_count: 1, size_fixed: 8, size_is_dynamic: false, align: 4 }
    }
}
public machine main() {
    let size: u64 = size_of::<|layout|::LayoutStorage<Single, UnalignedAtPolicy>>();
    let _unused: u64 = size;
}
"#;
    assert_refused_without_ice("neg-unaligned-at-field", &build, unaligned_at);

    // 3. Out-of-bounds field offset exceeding size_fixed must be refused.
    let out_of_bounds_field = r#"use {omega}/language/core/memory/layout.omg;
data Single [copy] { value: u64; }
TooSmallPolicy satisfies |layout|::Layout<Single> {
    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan reaches none {
        mutable entries: [|layout|::FieldEntry; 64];
        entries[0] = |layout|::FieldEntry { key: schema.fields[0].key, representation: |layout|::FieldPlan::At { offset: 8 } };
        |layout|::LayoutPlan { entries: entries, entry_count: 1, size_fixed: 12, size_is_dynamic: false, align: 8 }
    }
}
public machine main() {
    let size: u64 = size_of::<|layout|::LayoutStorage<Single, TooSmallPolicy>>();
    let _unused: u64 = size;
}
"#;
    assert_refused_without_ice("neg-out-of-bounds-field", &build, out_of_bounds_field);

    // 4. Non-power-of-two alignment (3) must be refused.
    let bad_alignment = r#"use {omega}/language/core/memory/layout.omg;
data Single [copy] { value: u32; }
BadAlignPolicy satisfies |layout|::Layout<Single> {
    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan reaches none {
        mutable entries: [|layout|::FieldEntry; 64];
        entries[0] = |layout|::FieldEntry { key: schema.fields[0].key, representation: |layout|::FieldPlan::At { offset: 0 } };
        |layout|::LayoutPlan { entries: entries, entry_count: 1, size_fixed: 6, size_is_dynamic: false, align: 3 }
    }
}
public machine main() {
    let size: u64 = size_of::<|layout|::LayoutStorage<Single, BadAlignPolicy>>();
    let _unused: u64 = size;
}
"#;
    assert_refused_without_ice("neg-bad-alignment", &build, bad_alignment);

    // 5. Out-of-bounds load_u64_le must be refused at check time.
    let out_of_bounds_load = r#"use {omega}/language/core/collections/byte_observation.omg as byte_obs;
public machine main() {
    mutable buffer: [u8; 10];
    let _bad: u64 = |byte_obs|::load_u64_le(@buffer[..], 5u64);
}
"#;
    assert_refused_without_ice("neg-oob-load-u64-le", &build, out_of_bounds_load);

    // 6. Viewing a padded CLayout record as raw bytes @[u8; 32] must be refused fail-closed.
    let padded_byte_recast = r#"use {omega}/language/core/memory/c_layout.omg;
data Padded [copy] { first: u8; wide: u64; }
public machine main() {
    let record: |c_layout|::CLayout<Padded> = |c_layout|::CLayout::<Padded> { .. };
    let _bad_bytes: @[u8; 16] = @record as @[u8; 16];
}
"#;
    assert_refused_without_ice("neg-padded-record-byte-recast", &build, padded_byte_recast);

    // 7. Viewing a gapped fragmented FixedLayout record as raw bytes @[u8; 4] must be refused.
    let gapped_byte_recast = r#"use {omega}/language/core/memory/layout.omg;
data Single [copy] { value: u16; }
GappedSinglePolicy satisfies |layout|::Layout<Single> {
    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan reaches none {
        mutable entries: [|layout|::FieldEntry; 64];
        entries[0] = |layout|::FieldEntry { key: schema.fields[0].key, representation: |layout|::FieldPlan::Bits { container: 1, container_width: 8, destination_lsb: 0, source_lsb: 0, width: 8 } };
        entries[1] = |layout|::FieldEntry { key: schema.fields[0].key, representation: |layout|::FieldPlan::Bits { container: 2, container_width: 8, destination_lsb: 0, source_lsb: 8, width: 8 } };
        |layout|::LayoutPlan { entries: entries, entry_count: 2, size_fixed: 4, size_is_dynamic: false, align: 1 }
    }
}
public machine main() {
    let record: |layout|::LayoutStorage<Single, GappedSinglePolicy> =
        |layout|::LayoutStorage::<Single, GappedSinglePolicy> { .. };
    let _bad_bytes: @[u8; 4] = @record as @[u8; 4];
}
"#;
    assert_refused_without_ice(
        "neg-gapped-fragmented-byte-recast",
        &build,
        gapped_byte_recast,
    );
}
