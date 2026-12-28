// Deterministic backend spill + FFI `--every-validator` stress fuzzer.
//
// Generates programs with 28–37 simultaneously live mixed integer
// (`u8`/`u32`/`u64`/`i64`) and floating-point (`f32`/`f64`) values spilling
// across multi-arm branches, borrowed structural cases, loops, large-offset
// struct/array accesses, wide inlined + non-inlined helpers, and GDI+-style
// multi-argument hosted foreign calls. Every generated program is compiled
// with full target-independent optimizations and `--every-validator` across
// x86-64 and AArch64 targets (`linux_x86_64`, `linux_arm64`, `macos_arm64`,
// `windows_x86_64`), and pure-Omega cases are verified for exact native vs
// Psi stdout and exit-code agreement.

#[path = "../../support/project.rs"]
mod project;

use compiler::stage_validators::StageValidatorRequest;
use std::fmt::Write as _;
use std::path::Path;
use std::sync::OnceLock;
use target::TargetProfile;

const CROSS_TARGETS: &[TargetProfile] = &[
    TargetProfile::LinuxX64,
    TargetProfile::LinuxArm64,
    TargetProfile::MacosArm64,
    TargetProfile::WindowsX64,
];

/// Shared target-independent optimizations that compose cleanly across all
/// three backend optimization profiles (Psi + structural selected-lowering +
/// target-operations + layout/post-alloc peepholes).
const BASE_OPTIMIZATIONS: &[&str] = &[
    "ControlFlowCleanup",
    "SparseConditionalConstantPropagation",
    "CopyPropagation",
    "GlobalValueNumbering",
    "DeadPureScalarElimination",
    "ProofCheckElision",
    "StateSpecialization",
    "RepresentationSpecialization",
    "LoopInvariantScalarMotion",
    "UnsignedPowerOfTwoRemainderMask",
    "SelectedAcyclicCallInlining",
    "SelectedPackedVectorPromotion",
    "SelectedReductionReassociation",
    "SelectedPressureAwareScheduling",
    "SelectedBoundedExactExtraction",
    "LoopFusion",
    "AutoVectorize",
    "PgoBlockLayout",
    "PostAllocPeephole",
    "SelectedScalarCleanup",
    "LoopLengthHoisting",
    "InvariantBlockParameterElimination",
    "TargetTailCallOptimization",
    "TargetInstructionFusion",
    "TargetScalarCleanup",
    "TailCallTrampolineBypass",
];

/// Profile 0: `PreAllocation` phase rules (`redundant_extension`,
/// `address_offset_fold`, copy removal, constant boolean/branch fold, compare
/// cleanup, copied-call-operand fold, stored-load forwarding).
const PRE_ALLOCATION_OPTIMIZATIONS: &[&str] = &[
    "SelectedSameBlockCopyI64Removal",
    "SelectedRedundantExtensionRemoval",
    "SelectedAddressOffsetFold",
    "SelectedConstantBooleanFold",
    "SelectedConstantBranchFold",
    "SelectedDeadCompareRemoval",
    "SelectedRedundantCompareRemoval",
    "SelectedEquivalentCompareRemoval",
    "SelectedCopiedCallOperandFold",
    "SelectedStoredLoadForwarding",
];

/// Profile 1: `SelectedLowering` literal-fold phase rules (`literal-fold-rewrites`).
const LITERAL_FOLD_OPTIMIZATIONS: &[&str] = &[
    "SelectedIncomingU12ExactAddImmediate",
    "SelectedIncomingU12ExactSubtractImmediate",
    "SelectedIncomingU12CompareImmediate",
    "SelectedIncomingLiteralExtensionElimination",
    "SelectedIncomingU12Load8IndexedOffset",
    "SelectedIncomingLiteralCopyMaterialization",
    "SelectedIncomingU12ByteViewAddressOffset",
];

/// Profile 2: `AllocationRecovery` phase rules (spill recovery, rematerialization,
/// simultaneous obstruction coverage, interprocedural regalloc, live-range
/// splitting, post-coloring coalescing).
const ALLOCATION_RECOVERY_OPTIMIZATIONS: &[&str] = &[
    "AdvancedSpillRecovery",
    "RematerializationAlternatives",
    "SimultaneousObstructionCoverage",
    "InterproceduralRegisterAllocation",
    "ColdCallLiveRangeSplitting",
    "PostColoringCoalescing",
];

fn configure_library() {
    static CONFIGURED: OnceLock<()> = OnceLock::new();
    CONFIGURED.get_or_init(|| {
        let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../source/library");
        package_compilation::toolchain_library::configure(&library).expect("configure library");
    });
}

fn every_validator_request() -> StageValidatorRequest {
    StageValidatorRequest::from_exact_names(std::iter::empty::<&str>(), true)
        .expect("construct every-validator request")
}

struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    fn new(seed: u64) -> Self {
        Self {
            state: seed.wrapping_add(0x9E37_79B9_7F4A_7C15),
        }
    }

    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut mixed = self.state;
        mixed = (mixed ^ (mixed >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        mixed ^ (mixed >> 31)
    }

    fn range(&mut self, bound: usize) -> usize {
        (self.next_u64() as usize) % bound
    }
}

fn optimization_lines(profile_index: u64) -> String {
    let mut lines = String::new();
    for rule in BASE_OPTIMIZATIONS {
        let _ = writeln!(
            lines,
            "    Optimizations::enable(@mutable builder.optimizations, Optimization::{rule});"
        );
    }
    let phase_rules = match profile_index % 3 {
        0 => PRE_ALLOCATION_OPTIMIZATIONS,
        1 => LITERAL_FOLD_OPTIMIZATIONS,
        _ => ALLOCATION_RECOVERY_OPTIMIZATIONS,
    };
    for rule in phase_rules {
        let _ = writeln!(
            lines,
            "    Optimizations::enable(@mutable builder.optimizations, Optimization::{rule});"
        );
    }
    lines
}

fn render_pure_build_plan(name: &str, profile_index: u64) -> String {
    let optimization_settings = optimization_lines(profile_index);
    format!(
        r#"use {{omega}}/build/dependency.omg;
use {{omega}}/language/core/process/process_exit.omg;
use {{omega}}/language/core/authority/process_authority.omg;
use main.omg as app;

machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "{name}" }};
    let sys: DependencyDescription = |dependency|::from_source(Source::Bundled {{ name: "system" }});
    let services: [BoundaryServiceReference; 3] = [
        Build::service::<|process_authority|::StandardInput>(builder),
        Build::service::<|process_authority|::StandardOutput>(builder),
        Build::service::<|process_exit|::ProcessExit>(builder)
    ];
    _ = |dependency|::add(builder, sys, @services[..]);
{optimization_settings}    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
}}
"#
    )
}

fn generate_pure_spill_program(seed: u64) -> String {
    let mut generator = SplitMix64::new(seed ^ 0xA5A5_5A5A_1357_2468);
    let u64_count = 8 + generator.range(3);
    let u32_count = 4 + generator.range(2);
    let u8_count = 3 + generator.range(2);
    let i64_count = 3 + generator.range(2);
    let f64_count = 5 + generator.range(3);
    let f32_count = 5 + generator.range(3);
    let loop_iters = 3 + generator.range(3);
    let large_index_a = 400 + generator.range(90);
    let large_index_b = 400 + generator.range(90);
    let large_index_c = 400 + generator.range(90);
    let branch_const = (generator.next_u64() & 0xFF) | 1;
    let cmp_const = 10 + generator.range(200);

    let mut source = String::new();
    let _ = writeln!(
        source,
        r#"use {{omega}}/language/core/float/float.omg as flt;
use {{omega}}/language/core/authority/process_authority.omg;
use {{omega}}/language/core/process/process_exit.omg;
use {{system}}/console/console.omg;

// Large (>12 KB) struct forcing >4096-byte field offsets for address-cse and
// AArch64 large-offset page splitting under heavy register spilling.
data LargeArena {{
    words: [u64; 520];
    doubles: [f64; 520];
    floats: [f32; 520];
    bytes: [u8; 600];
}}

// Borrowed structural case exercising `SelectedCaseDispatchSource::Borrowed`
// and edge-escape tracking while 28+ mixed scalars are live.
data DispatchMode [copy] {{
    case Alpha(primary: u64, weight: f64);
    case Beta(narrow: u32, scale: f32, tag: u64);
    case Gamma(byte_flag: u8, signed_delta: i64);
}}

machine write_hex_u64(value: u64) reaches |process_authority|::StandardOutput terminates? {{
    mutable buffer: [u8; 16];
    fill(@mutable buffer, value, 0u64);
    |console|::Console::write_line(@buffer[0..16]);

    machine fill(buffer: @mutable [u8; 16], value: u64, slot: u64) requires slot <= 16u64 terminates? {{
        transition slot < 16u64 {{
            true -> step(buffer, value, slot),
            false -> {{}}
        }}
    }}

    machine step(buffer: @mutable [u8; 16], value: u64, slot: u64) requires slot < 16u64 terminates? {{
        let shift: u64 = (15u64 -% slot) *% 4u64;
        let nibble: u8 = ((value >> (shift & 63u64)) & 15u64) as u8;
        let ch: u8 = nibble_ascii(nibble);
        buffer[slot] = ch;
        transition {{ _ -> fill(buffer, value, slot + 1u64) }}
    }}

    machine nibble_ascii(nibble: u8) -> u8 {{
        transition nibble < 10u8 {{
            true -> 48u8 +% nibble,
            false -> 87u8 +% nibble
        }}
    }}
}}

machine init_arena(arena: @mutable LargeArena, seed: u64) terminates? {{
    fill(arena, 0u64, seed)
    machine fill(arena: @mutable LargeArena, index: u64, state: u64) requires index <= 520u64 terminates? {{
        transition index < 520u64 {{
            true -> step(arena, index, state),
            false -> {{}}
        }}
    }}
    machine step(arena: @mutable LargeArena, index: u64, state: u64) requires index < 520u64 terminates? {{
        let next: u64 = state *% 6364136223846793005u64 +% 1442695040888963407u64;
        let bits64: u64 = 4607182418800017408u64 | (next & 4503599627370495u64);
        let bits32: u32 = 1065353216u32 | (((next >> 32u64) as u32) & 8388607u32);
        arena.words[index] = next;
        arena.doubles[index] = |flt|::from_bits(bits64);
        arena.floats[index] = |flt|::from_bits(bits32);
        arena.bytes[index] = (next & 255u64) as u8;
        transition {{ _ -> fill(arena, index + 1u64, next) }}
    }}
}}

machine signed_to_u64(value: i64) -> u64 {{
    transition value >= 0i64 {{
        true -> value as u64,
        false -> 1u64
    }}
}}

machine signed_to_i32(value: i64) -> i32 {{
    let masked: i64 = value & 2147483647i64;
    transition masked >= 0i64 {{
        true -> masked as i32,
        false -> 0i32
    }}
}}

// Wide acyclic helper (12 mixed int+float+slice+borrow args) targeted by
// `SelectedAcyclicCallInlining`, `copied_calls`, and `fact_transport`.
machine inlined_mix(
    arena: @LargeArena,
    slice: @[u64],
    mode: @DispatchMode,
    word_a: u64,
    word_b: u64,
    narrow_a: u32,
    byte_a: u8,
    signed_a: i64,
    dbl_a: f64,
    dbl_b: f64,
    flt_a: f32,
    flt_b: f32
) -> u64 {{
    let ext_narrow: u64 = narrow_a as u64;
    let ext_byte: u64 = byte_a as u64;
    let slice_len: u64 = slice.length;
    let high_word: u64 = arena.words[{large_index_a}];
    let high_dbl: f64 = arena.doubles[{large_index_b}] + dbl_a * 0.5 - dbl_b * 0.25;
    let high_flt: f32 = arena.floats[{large_index_c}] + flt_a * 0.5 - flt_b * 0.25;
    let from_mode: u64 = dispatch_mode(mode, high_dbl, high_flt);
    let cmp_bit: u64 = select_cmp_bit(ext_narrow);
    (word_a ^ word_b ^ high_word ^ from_mode)
        +% (ext_narrow *% 3u64)
        +% (ext_byte *% 7u64)
        +% signed_to_u64(signed_a)
        +% slice_len
        +% cmp_bit
        +% |flt|::to_bits(high_dbl)
        +% (|flt|::to_bits(high_flt) as u64)

    machine dispatch_mode(mode: @DispatchMode, high_dbl: f64, high_flt: f32) -> u64 {{
        transition mode {{
            DispatchMode::Alpha {{ primary, weight }} -> primary ^ |flt|::to_bits(weight + high_dbl),
            DispatchMode::Beta {{ narrow, scale, tag }} -> (narrow as u64) ^ (|flt|::to_bits(scale + high_flt) as u64) ^ tag,
            DispatchMode::Gamma {{ byte_flag, signed_delta }} -> (byte_flag as u64) +% signed_to_u64(signed_delta)
        }}
    }}

    machine select_cmp_bit(ext_narrow: u64) -> u64 {{
        transition ext_narrow == {cmp_const}u64 {{
            true -> 17u64,
            false -> 31u64
        }}
    }}
}}

// Non-inlined bounded-loop helper (10 mixed args) forcing caller-saved spills
// and stack argument passing across x86-64 / AArch64 / Win64 ABIs.
machine non_inlined_mix(
    rounds: u64,
    word_a: u64,
    word_b: u64,
    narrow_a: u32,
    byte_a: u8,
    signed_a: i64,
    dbl_a: f64,
    dbl_b: f64,
    flt_a: f32,
    flt_b: f32
) -> u64 terminates? {{
    loop_step(0u64, rounds, word_a ^ word_b, narrow_a, byte_a, signed_a, dbl_a, dbl_b, flt_a, flt_b)
    machine loop_step(
        iter: u64,
        limit: u64,
        acc: u64,
        narrow_v: u32,
        byte_v: u8,
        signed_v: i64,
        dbl_x: f64,
        dbl_y: f64,
        flt_x: f32,
        flt_y: f32
    ) -> u64 terminates? {{
        transition iter < limit {{
            true -> body(iter, limit, acc, narrow_v, byte_v, signed_v, dbl_x, dbl_y, flt_x, flt_y),
            false -> acc ^ |flt|::to_bits(dbl_x + dbl_y) ^ (|flt|::to_bits(flt_x + flt_y) as u64)
        }}
    }}
    machine body(
        iter: u64,
        limit: u64,
        acc: u64,
        narrow_v: u32,
        byte_v: u8,
        signed_v: i64,
        dbl_x: f64,
        dbl_y: f64,
        flt_x: f32,
        flt_y: f32
    ) -> u64 terminates? {{
        let next_acc: u64 = (acc *% 1315423911u64) ^ (narrow_v as u64) ^ (byte_v as u64) ^ signed_to_u64(signed_v);
        let next_narrow: u32 = narrow_v +% 17u32;
        let next_byte: u8 = byte_v +% 5u8;
        let next_signed: i64 = signed_v +% 13i64;
        let next_dbl_x: f64 = dbl_x * 0.75 + dbl_y * 0.125 + 0.5;
        let next_dbl_y: f64 = dbl_y * 0.5 + dbl_x * 0.25;
        let next_flt_x: f32 = flt_x * 0.75 + flt_y * 0.125 + 0.25;
        let next_flt_y: f32 = flt_y * 0.5 + flt_x * 0.25;
        transition {{
            _ -> loop_step(
                iter +% 1u64,
                limit,
                next_acc,
                next_narrow,
                next_byte,
                next_signed,
                next_dbl_x,
                next_dbl_y,
                next_flt_x,
                next_flt_y
            )
        }}
    }}
}}

machine stress_kernel(arena: @mutable LargeArena, entry_byte: u8, entry_narrow: u32, iters: u64) -> u64 terminates? {{
    run(arena, entry_byte, entry_narrow, 0u64, iters, {seed}u64 ^ 14695981039346656037u64)

    machine run(
        arena: @mutable LargeArena,
        edge_byte: u8,
        edge_narrow: u32,
        iter: u64,
        limit: u64,
        acc: u64
    ) -> u64 terminates? {{
        transition iter < limit {{
            true -> step(arena, edge_byte, edge_narrow, iter, limit, acc),
            false -> acc +% (edge_byte as u64) +% (edge_narrow as u64)
        }}
    }}

    machine step(
        arena: @mutable LargeArena,
        edge_byte: u8,
        edge_narrow: u32,
        iter: u64,
        limit: u64,
        acc: u64
    ) -> u64 terminates? {{
"#
    );

    for index in 0..u64_count {
        let offset = 380 + ((index * 17 + generator.range(31)) % 130);
        let immediate = (generator.next_u64() & 0xFFFF) | 1;
        let _ = writeln!(
            source,
            "        let word_{index}: u64 = (arena.words[{offset}] ^ acc) +% {immediate}u64;"
        );
    }
    for index in 0..u32_count {
        let offset = 380 + ((index * 13 + generator.range(31)) % 130);
        let immediate = (generator.next_u64() & 0xFFF) as u32 | 1;
        let _ = writeln!(
            source,
            "        let narrow_{index}: u32 = (((arena.words[{offset}] & 4294967295u64) as u32) ^ edge_narrow) +% {immediate}u32;"
        );
    }
    for index in 0..u8_count {
        let offset = 400 + ((index * 19 + generator.range(37)) % 180);
        let immediate = (generator.next_u64() & 0x7F) as u8 | 1;
        let _ = writeln!(
            source,
            "        let byte_{index}: u8 = (arena.bytes[{offset}] ^ edge_byte) +% {immediate}u8;"
        );
    }
    for index in 0..i64_count {
        let offset = 380 + ((index * 23 + generator.range(29)) % 130);
        let immediate = ((generator.next_u64() & 0x7FF) as i64) - 512;
        let _ = writeln!(
            source,
            "        let signed_{index}: i64 = ((arena.words[{offset}] & 2147483647u64) as i64) +% ({immediate}i64);"
        );
    }
    for index in 0..f64_count {
        let offset = 380 + ((index * 11 + generator.range(31)) % 130);
        let previous_expression = if index == 0 {
            "0.125".to_string()
        } else {
            format!("dbl_{} * 0.25", index - 1)
        };
        let _ = writeln!(
            source,
            "        let dbl_{index}: f64 = arena.doubles[{offset}] + {previous_expression};"
        );
    }
    for index in 0..f32_count {
        let offset = 380 + ((index * 7 + generator.range(31)) % 130);
        let previous_expression = if index == 0 {
            "0.125".to_string()
        } else {
            format!("flt_{} * 0.25", index - 1)
        };
        let _ = writeln!(
            source,
            "        let flt_{index}: f32 = arena.floats[{offset}] + {previous_expression};"
        );
    }

    let _ = writeln!(
        source,
        r#"        let ext_edge_b: u64 = edge_byte as u64;
        let ext_edge_n: u64 = edge_narrow as u64;
        let cse_word_repeat: u64 = arena.words[{large_index_a}] +% arena.words[{large_index_b}];
        let cse_dbl_repeat: f64 = arena.doubles[{large_index_a}] + arena.doubles[{large_index_b}];
        let cse_flt_repeat: f32 = arena.floats[{large_index_a}] + arena.floats[{large_index_c}];
        let eq_flag: bool8 = (ext_edge_b == 0u64) == false;
        let ne_flag: bool8 = ext_edge_n != {cmp_const}u64;
        let mode_val: DispatchMode = build_mode(
            iter & 3u64,
            word_0 ^ cse_word_repeat,
            dbl_0 + cse_dbl_repeat,
            narrow_0,
            flt_0 + cse_flt_repeat,
            word_1,
            byte_0,
            signed_0
        );
        let inlined_out: u64 = inlined_mix(
            arena,
            @arena.words[10..42],
            @mode_val,
            word_0,
            word_1,
            narrow_0,
            byte_0,
            signed_0,
            dbl_0,
            dbl_1,
            flt_0,
            flt_1
        );
        let non_inlined_out: u64 = non_inlined_mix(
            2u64,
            word_2 ^ inlined_out,
            word_3,
            narrow_1,
            byte_1,
            signed_1,
            dbl_2,
            dbl_3,
            flt_2,
            flt_3
        );
        let branch_mix: u64 = select_branch(
            (word_0 ^ non_inlined_out) & 3u64,
            word_4,
            word_5,
            word_6,
            word_7,
            narrow_2,
            byte_2,
            signed_2,
            dbl_0,
            dbl_4,
            cse_dbl_repeat,
            flt_0,
            flt_4,
            inlined_out,
            non_inlined_out
        );
        let flag_bonus: u64 = select_flag_bonus(eq_flag, ne_flag);
"#
    );

    // Group the reduction into balanced sub-sums so expression depth stays
    // shallow while keeping all 28..=37 mixed scalars simultaneously live.
    let mut u64_sum =
        String::from("inlined_out ^ non_inlined_out ^ branch_mix ^ flag_bonus ^ cse_word_repeat");
    for index in 0..u64_count {
        let _ = write!(u64_sum, " +% word_{index}");
    }
    let mut small_sum = String::from("0u64");
    for index in 0..u32_count {
        let _ = write!(small_sum, " +% (narrow_{index} as u64)");
    }
    for index in 0..u8_count {
        let _ = write!(small_sum, " +% (byte_{index} as u64)");
    }
    for index in 0..i64_count {
        let _ = write!(small_sum, " ^ signed_to_u64(signed_{index})");
    }
    let mut dbl_sum = String::from("0u64");
    for index in 0..f64_count {
        let _ = write!(dbl_sum, " ^ |flt|::to_bits(dbl_{index})");
    }
    let mut flt_sum = String::from("0u64");
    for index in 0..f32_count {
        let _ = write!(flt_sum, " ^ (|flt|::to_bits(flt_{index}) as u64)");
    }

    let _ = writeln!(
        source,
        r#"        let part_u64: u64 = {u64_sum};
        let part_small: u64 = {small_sum};
        let part_dbl: u64 = {dbl_sum};
        let part_flt: u64 = {flt_sum};
        let next_acc: u64 = (part_u64 +% part_small) ^ (part_dbl +% part_flt);
        arena.words[{large_index_a}] = next_acc;
        arena.doubles[{large_index_b}] = dbl_0 + cse_dbl_repeat * 0.125;
        arena.floats[{large_index_c}] = flt_0 + cse_flt_repeat * 0.125;
        let next_byte: u8 = (edge_byte +% byte_0 +% 3u8);
        let next_narrow: u32 = (edge_narrow +% narrow_0 +% 11u32);
        transition {{ _ -> run(arena, next_byte, next_narrow, iter +% 1u64, limit, next_acc) }}
    }}

    machine build_mode(
        selector: u64,
        primary: u64,
        weight: f64,
        narrow: u32,
        scale: f32,
        tag: u64,
        byte_flag: u8,
        signed_delta: i64
    ) -> DispatchMode {{
        transition selector {{
            0u64 -> DispatchMode::Alpha {{ primary: primary, weight: weight }},
            1u64 -> DispatchMode::Beta {{ narrow: narrow, scale: scale, tag: tag }},
            _ -> DispatchMode::Gamma {{ byte_flag: byte_flag, signed_delta: signed_delta }}
        }}
    }}

    machine select_branch(
        arm: u64,
        word_4: u64,
        word_5: u64,
        word_6: u64,
        word_7: u64,
        narrow_2: u32,
        byte_2: u8,
        signed_2: i64,
        dbl_0: f64,
        dbl_4: f64,
        cse_dbl_repeat: f64,
        flt_0: f32,
        flt_4: f32,
        inlined_out: u64,
        non_inlined_out: u64
    ) -> u64 {{
        transition arm {{
            0u64 -> (word_4 +% word_5) ^ |flt|::to_bits(dbl_4 + cse_dbl_repeat) ^ (|flt|::to_bits(flt_4) as u64),
            1u64 -> (word_6 ^ (narrow_2 as u64)) +% (byte_2 as u64) +% signed_to_u64(signed_2),
            2u64 -> (word_7 ^ {branch_const}u64) +% (|flt|::to_bits(flt_0 + flt_4) as u64),
            _ -> (inlined_out ^ non_inlined_out) +% |flt|::to_bits(dbl_0 + dbl_4)
        }}
    }}

    machine select_flag_bonus(eq_flag: bool8, ne_flag: bool8) -> u64 {{
        transition eq_flag {{
            true -> select_ne_bonus(ne_flag),
            false -> 303u64
        }}
    }}

    machine select_ne_bonus(ne_flag: bool8) -> u64 {{
        transition ne_flag {{
            true -> 101u64,
            false -> 202u64
        }}
    }}
}}

public machine main() reaches |process_authority|::StandardOutput + |process_exit|::ProcessExit terminates? {{
    mutable arena: LargeArena;
    init_arena(@mutable arena, {seed}u64 +% 123456789u64);
    let checksum: u64 = stress_kernel(@mutable arena, {init_byte}u8, {init_narrow}u32, {loop_iters}u64);
    write_hex_u64(checksum);
    |process_exit|::ProcessExit::exit_process(0)
}}
"#,
        init_byte = (seed.wrapping_mul(37) & 0xFF) as u8,
        init_narrow = ((seed.wrapping_mul(1009) + 17) & 0xFFFF) as u32,
    );

    source
}

fn compile_all_targets_with_every_validator(
    project_directory: &Path,
    targets: &[TargetProfile],
    label: &str,
) -> Option<std::path::PathBuf> {
    configure_library();
    let validators = every_validator_request();
    let mut linux_x64_binary = None;

    for &profile in targets {
        let output_directory = project_directory.join(format!("out-{profile:?}"));
        let planned = package_manager::project::open_product(
            &project_directory.join("build.omg"),
            profile,
            false,
            &output_directory,
            None,
        )
        .unwrap_or_else(|diagnostics| {
            panic!("{label} [{profile:?}]: open_product failed:\n{diagnostics:#?}")
        });

        let stage = planned
            .product_stage(&[profile])
            .unwrap_or_else(|diagnostics| {
                panic!("{label} [{profile:?}]: product_stage failed:\n{diagnostics:#?}")
            });

        let program = stage
            .program(profile, Vec::new())
            .unwrap_or_else(|diagnostics| {
                panic!("{label} [{profile:?}]: stage.program failed:\n{diagnostics:#?}")
            });

        let compiled = compiler::compile(
            compiler::CompileRequest::Native {
                program,
                entry_memory: &[],
            },
            compiler::CompileOptions {
                validators: Some(&validators),
                ..Default::default()
            },
        )
        .unwrap_or_else(|error| {
            panic!("{label} [{profile:?}]: native compile / --every-validator failed:\n{error:#?}")
        });

        assert!(
            !compiled.validations.is_empty(),
            "{label} [{profile:?}]: expected --every-validator rows"
        );

        if profile == TargetProfile::LinuxX64
            && let compiler::Artifact::Native(report) = compiled.artifact
        {
            let published = report
                .publish(&project_directory.join("build.omg"), &output_directory)
                .unwrap_or_else(|error| panic!("{label} [LinuxX64]: publish failed: {error:?}"));
            linux_x64_binary = Some(
                published
                    .checked_native_executable_path()
                    .expect("published LinuxX64 executable path")
                    .to_path_buf(),
            );
        }
    }

    linux_x64_binary
}

#[test]
fn deterministic_spill_and_branch_fuzzer_passes_every_validator_and_agrees_with_psi() {
    let seed_count: u64 = 9;
    for seed in 0..seed_count {
        let label = format!("spill_fuzz_seed_{seed}");
        let main_source = generate_pure_spill_program(seed);
        let build_source = render_pure_build_plan(&label, seed);
        let scratch = project::stage(
            &label,
            &[("build.omg", &build_source), ("main.omg", &main_source)],
        );

        let linux_binary =
            compile_all_targets_with_every_validator(scratch.path(), CROSS_TARGETS, &label);

        let psi = project::omega(scratch.path(), &["run", "build.omg"]);
        let (psi_ok, psi_report) = project::status(&psi);
        assert!(psi_ok, "{label}: Psi run failed:\n{psi_report}");
        let psi_stdout = String::from_utf8_lossy(&psi.stdout).trim().to_string();
        assert_eq!(
            psi_stdout.len(),
            16,
            "{label}: expected 16-hex-char Psi checksum, got `{psi_stdout}`"
        );

        if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
            let binary_path = linux_binary.expect("LinuxX64 binary published");
            let native = std::process::Command::new(&binary_path)
                .output()
                .unwrap_or_else(|error| {
                    panic!("{label}: failed to execute native binary: {error}")
                });
            assert_eq!(
                native.status.code(),
                Some(0),
                "{label}: native exit code {:?}, stderr: {}",
                native.status.code(),
                String::from_utf8_lossy(&native.stderr)
            );
            let native_stdout = String::from_utf8_lossy(&native.stdout).trim().to_string();
            assert_eq!(
                native_stdout, psi_stdout,
                "{label}: native/Psi checksum mismatch! native={native_stdout} psi={psi_stdout}"
            );
        }
    }
}

fn generate_ffi_gdiplus_stress_program(seed: u64) -> (String, String) {
    let mut generator = SplitMix64::new(seed ^ 0xDEAD_BEEF_CAFE_BABE);
    let u64_count = 7 + generator.range(3);
    let u32_count = 4 + generator.range(2);
    let u8_count = 3;
    let i64_count = 3;
    let f64_count = 6 + generator.range(2);
    let f32_count = 6 + generator.range(2);
    let large_index = 410 + generator.range(80);

    let mut main_source = String::new();
    let _ = writeln!(
        main_source,
        r#"use {{omega}}/language/core/memory/unsafe.omg as trust;
use {{omega}}/language/core/float/float.omg as flt;
use {{omega}}/language/core/process/process_exit.omg;

public boundary trait GraphicsHost {{
    // 6-arg mixed int+float (GdipCreateFont-style)
    machine create_font(
        family: u64,
        em_size: f32,
        style: i32,
        unit: u32,
        scale: f64,
        out_slot: u64
    ) -> u32 reaches |trust|::ForeignCodeExecution;

    // 10-arg mixed int+float forcing outgoing stack args on x86-64/Win64/AArch64
    // (GdipDrawString-style)
    machine draw_string(
        graphics: u64,
        text_ptr: u64,
        length: i32,
        font: u64,
        x_pos: f32,
        y_pos: f32,
        width: f32,
        height: f32,
        opacity: f64,
        brush: u64
    ) -> u32 reaches |trust|::ForeignCodeExecution;

    // 12-arg mixed int+float (GdipMeasureString-style)
    machine measure_string(
        graphics: u64,
        text_ptr: u64,
        length: i32,
        font: u64,
        x_pos: f32,
        y_pos: f32,
        max_w: f64,
        max_h: f64,
        flags: u32,
        dpi_x: f32,
        dpi_y: f32,
        out_rect: u64
    ) -> f64 reaches |trust|::ForeignCodeExecution;
}}

data CanvasState {{
    words: [u64; 520];
    doubles: [f64; 520];
    floats: [f32; 520];
    bytes: [u8; 600];
}}

machine ffi_signed_to_u64(value: i64) -> u64 {{
    transition value >= 0i64 {{
        true -> value as u64,
        false -> 1u64
    }}
}}

machine ffi_signed_to_i32(value: i64) -> i32 {{
    let masked: i64 = value & 2147483647i64;
    transition masked >= 0i64 {{
        true -> masked as i32,
        false -> 0i32
    }}
}}

machine ffi_u32_to_i32(value: u32) -> i32 {{
    (value & 2147483647u32) as i32
}}

machine ffi_render_pass(
    canvas: @mutable CanvasState,
    entry_byte: u8,
    entry_flags: u32,
    rounds: u64
) -> u64 reaches |trust|::ForeignCodeExecution terminates? {{
    loop_pass(canvas, entry_byte, entry_flags, 0u64, rounds, {seed}u64 +% 17u64)

    machine loop_pass(
        canvas: @mutable CanvasState,
        edge_byte: u8,
        edge_flags: u32,
        iter: u64,
        limit: u64,
        acc: u64
    ) -> u64 reaches |trust|::ForeignCodeExecution terminates? {{
        transition iter < limit {{
            true -> frame(canvas, edge_byte, edge_flags, iter, limit, acc),
            false -> acc +% (edge_byte as u64) +% (edge_flags as u64)
        }}
    }}

    machine frame(
        canvas: @mutable CanvasState,
        edge_byte: u8,
        edge_flags: u32,
        iter: u64,
        limit: u64,
        acc: u64
    ) -> u64 reaches |trust|::ForeignCodeExecution terminates? {{
"#
    );

    for index in 0..u64_count {
        let offset = 380 + ((index * 13 + generator.range(23)) % 120);
        let immediate = (generator.next_u64() & 0xFFFF) | 1;
        let _ = writeln!(
            main_source,
            "        let word_{index}: u64 = (canvas.words[{offset}] ^ acc) +% {immediate}u64;"
        );
    }
    for index in 0..u32_count {
        let offset = 380 + ((index * 11 + generator.range(19)) % 120);
        let _ = writeln!(
            main_source,
            "        let narrow_{index}: u32 = (((canvas.words[{offset}] & 4294967295u64) as u32) ^ edge_flags) +% 7u32;"
        );
    }
    for index in 0..u8_count {
        let offset = 400 + ((index * 17 + generator.range(29)) % 160);
        let _ = writeln!(
            main_source,
            "        let byte_{index}: u8 = (canvas.bytes[{offset}] ^ edge_byte) +% 3u8;"
        );
    }
    for index in 0..i64_count {
        let offset = 380 + ((index * 19 + generator.range(23)) % 120);
        let _ = writeln!(
            main_source,
            "        let signed_{index}: i64 = ((canvas.words[{offset}] & 2147483647u64) as i64) +% 11i64;"
        );
    }
    for index in 0..f64_count {
        let offset = 380 + ((index * 7 + generator.range(23)) % 120);
        let previous_expression = if index == 0 {
            "0.25".to_string()
        } else {
            format!("dbl_{} * 0.5", index - 1)
        };
        let _ = writeln!(
            main_source,
            "        let dbl_{index}: f64 = canvas.doubles[{offset}] + {previous_expression};"
        );
    }
    for index in 0..f32_count {
        let offset = 380 + ((index * 5 + generator.range(23)) % 120);
        let previous_expression = if index == 0 {
            "0.25".to_string()
        } else {
            format!("flt_{} * 0.5", index - 1)
        };
        let _ = writeln!(
            main_source,
            "        let flt_{index}: f32 = canvas.floats[{offset}] + {previous_expression};"
        );
    }

    let _ = writeln!(
        main_source,
        r#"        // Call 1: GdipCreateFont-style (spilled f32 & f64 reloaded twice).
        let st1: u32 = GraphicsHost::create_font(
            word_0,
            flt_0,
            ffi_signed_to_i32(signed_0),
            narrow_0,
            dbl_0,
            word_1
        );
        // Reuse flt_0 and dbl_0 immediately in a second font call (double reload).
        let st2: u32 = GraphicsHost::create_font(
            word_1 ^ (st1 as u64),
            flt_0 + flt_1,
            ffi_signed_to_i32(signed_1),
            narrow_1,
            dbl_0 + dbl_1,
            word_2
        );
        // Call 3: GdipDrawString-style 10-arg call inside a multi-arm branch.
        let st3: u32 = choose_draw(
            (word_0 ^ (st2 as u64)) & 3u64,
            word_0,
            word_2,
            word_3,
            word_4,
            word_5,
            word_6,
            narrow_2,
            narrow_3,
            edge_flags,
            flt_0,
            flt_1,
            flt_2,
            flt_3,
            flt_4,
            flt_5,
            dbl_2,
            dbl_3,
            dbl_4
        );
        // Call 4: GdipMeasureString-style 12-arg call with repeated spilled scalars
        // in both register and outgoing stack argument slots.
        let measured: f64 = GraphicsHost::measure_string(
            word_0 ^ (st3 as u64),
            word_2,
            ffi_u32_to_i32(narrow_0),
            word_3,
            flt_0,
            flt_1,
            dbl_0,
            dbl_5,
            narrow_2 ^ st3,
            flt_4,
            flt_5,
            word_6
        );
"#
    );

    let mut u64_mix =
        String::from("(st1 as u64) +% (st2 as u64) +% (st3 as u64) ^ |flt|::to_bits(measured)");
    for index in 0..u64_count {
        let _ = write!(u64_mix, " +% word_{index}");
    }
    let mut small_mix = String::from("0u64");
    for index in 0..u32_count {
        let _ = write!(small_mix, " +% (narrow_{index} as u64)");
    }
    for index in 0..u8_count {
        let _ = write!(small_mix, " +% (byte_{index} as u64)");
    }
    for index in 0..i64_count {
        let _ = write!(small_mix, " ^ ffi_signed_to_u64(signed_{index})");
    }
    let mut dbl_mix = String::from("0u64");
    for index in 0..f64_count {
        let _ = write!(dbl_mix, " ^ |flt|::to_bits(dbl_{index})");
    }
    let mut flt_mix = String::from("0u64");
    for index in 0..f32_count {
        let _ = write!(flt_mix, " ^ (|flt|::to_bits(flt_{index}) as u64)");
    }

    let _ = writeln!(
        main_source,
        r#"        let part_u64: u64 = {u64_mix};
        let part_small: u64 = {small_mix};
        let part_dbl: u64 = {dbl_mix};
        let part_flt: u64 = {flt_mix};
        let next_acc: u64 = (part_u64 +% part_small) ^ (part_dbl +% part_flt);
        canvas.words[{large_index}] = next_acc;
        canvas.doubles[{large_index}] = measured + dbl_0;
        canvas.floats[{large_index}] = flt_0 + flt_5;
        transition {{ _ -> loop_pass(canvas, edge_byte +% byte_0, edge_flags +% narrow_0, iter +% 1u64, limit, next_acc) }}
    }}

    machine choose_draw(
        arm: u64,
        word_0: u64,
        word_2: u64,
        word_3: u64,
        word_4: u64,
        word_5: u64,
        word_6: u64,
        narrow_2: u32,
        narrow_3: u32,
        edge_flags: u32,
        flt_0: f32,
        flt_1: f32,
        flt_2: f32,
        flt_3: f32,
        flt_4: f32,
        flt_5: f32,
        dbl_2: f64,
        dbl_3: f64,
        dbl_4: f64
    ) -> u32 reaches |trust|::ForeignCodeExecution {{
        transition arm {{
            0u64 -> GraphicsHost::draw_string(
                word_2, word_3, ffi_u32_to_i32(narrow_2), word_4,
                flt_0, flt_2, flt_3, flt_4, dbl_2, word_5
            ),
            1u64 -> GraphicsHost::draw_string(
                word_3, word_4, ffi_u32_to_i32(narrow_3), word_5,
                flt_1, flt_3, flt_4, flt_5, dbl_3, word_6
            ),
            _ -> GraphicsHost::draw_string(
                word_4, word_5, ffi_u32_to_i32(edge_flags), word_6,
                flt_2, flt_2, flt_5, flt_0, dbl_4, word_0
            )
        }}
    }}
}}

public machine main() reaches |trust|::ForeignCodeExecution + |process_exit|::ProcessExit terminates? {{
    mutable canvas: CanvasState;
    canvas.words[380] = {seed}u64 +% 42u64;
    canvas.doubles[380] = 1.5;
    canvas.floats[380] = 2.25;
    let total: u64 = ffi_render_pass(@mutable canvas, 7u8, 19u32, 3u64);
    transition total == 0u64 {{
        true -> |process_exit|::ProcessExit::exit_process(1),
        false -> |process_exit|::ProcessExit::exit_process(0)
    }}
}}
"#
    );

    let optimization_settings = optimization_lines(seed);
    let build_source = format!(
        r#"use {{omega}}/build/dependency.omg;
use {{omega}}/language/core/memory/unsafe.omg as trust;
use {{omega}}/language/core/process/external_binding.omg as native;
use {{omega}}/language/core/process/process_exit.omg;
use main.omg as app;

machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "ffi_gdiplus_stress_{seed}" }};
    Build::enable_unsafe::<|trust|::ForeignCodeExecution>(builder);
    let sys: DependencyDescription = |dependency|::from_source(Source::Bundled {{ name: "system" }});
    let services: [BoundaryServiceReference; 1] = [
        Build::service::<|process_exit|::ProcessExit>(builder)
    ];
    _ = |dependency|::add(builder, sys, @services[..]);
{optimization_settings}
    Build::bind_native::<|app|::GraphicsHost::create_font>(builder, linux_x86_64,
        |native|::ForeignBinding::DllImport {{ import: |native|::DllImport::ElfVersioned {{
            object: "libc.so.6", symbol: "gdip_create_font", version: "GLIBC_2.2.5"
        }} }});
    Build::bind_native::<|app|::GraphicsHost::draw_string>(builder, linux_x86_64,
        |native|::ForeignBinding::DllImport {{ import: |native|::DllImport::ElfVersioned {{
            object: "libc.so.6", symbol: "gdip_draw_string", version: "GLIBC_2.2.5"
        }} }});
    Build::bind_native::<|app|::GraphicsHost::measure_string>(builder, linux_x86_64,
        |native|::ForeignBinding::DllImport {{ import: |native|::DllImport::ElfVersioned {{
            object: "libc.so.6", symbol: "gdip_measure_string", version: "GLIBC_2.2.5"
        }} }});

    Build::bind_native::<|app|::GraphicsHost::create_font>(builder, linux_arm64,
        |native|::ForeignBinding::DllImport {{ import: |native|::DllImport::ElfVersioned {{
            object: "libc.so.6", symbol: "gdip_create_font", version: "GLIBC_2.17"
        }} }});
    Build::bind_native::<|app|::GraphicsHost::draw_string>(builder, linux_arm64,
        |native|::ForeignBinding::DllImport {{ import: |native|::DllImport::ElfVersioned {{
            object: "libc.so.6", symbol: "gdip_draw_string", version: "GLIBC_2.17"
        }} }});
    Build::bind_native::<|app|::GraphicsHost::measure_string>(builder, linux_arm64,
        |native|::ForeignBinding::DllImport {{ import: |native|::DllImport::ElfVersioned {{
            object: "libc.so.6", symbol: "gdip_measure_string", version: "GLIBC_2.17"
        }} }});

    Build::bind_native::<|app|::GraphicsHost::create_font>(builder, macos_arm64,
        |native|::ForeignBinding::DllImport {{ import: |native|::DllImport::MachODylibSymbol {{
            install_name: "/usr/lib/libSystem.B.dylib", symbol: "_gdip_create_font"
        }} }});
    Build::bind_native::<|app|::GraphicsHost::draw_string>(builder, macos_arm64,
        |native|::ForeignBinding::DllImport {{ import: |native|::DllImport::MachODylibSymbol {{
            install_name: "/usr/lib/libSystem.B.dylib", symbol: "_gdip_draw_string"
        }} }});
    Build::bind_native::<|app|::GraphicsHost::measure_string>(builder, macos_arm64,
        |native|::ForeignBinding::DllImport {{ import: |native|::DllImport::MachODylibSymbol {{
            install_name: "/usr/lib/libSystem.B.dylib", symbol: "_gdip_measure_string"
        }} }});

    Build::bind_native::<|app|::GraphicsHost::create_font>(builder, windows_x86_64,
        |native|::ForeignBinding::DllImport {{ import: |native|::DllImport::PeByName {{
            library: "gdiplus.dll", export: "GdipCreateFont"
        }} }});
    Build::bind_native::<|app|::GraphicsHost::draw_string>(builder, windows_x86_64,
        |native|::ForeignBinding::DllImport {{ import: |native|::DllImport::PeByName {{
            library: "gdiplus.dll", export: "GdipDrawString"
        }} }});
    Build::bind_native::<|app|::GraphicsHost::measure_string>(builder, windows_x86_64,
        |native|::ForeignBinding::DllImport {{ import: |native|::DllImport::PeByName {{
            library: "gdiplus.dll", export: "GdipMeasureString"
        }} }});

    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
}}
"#
    );

    (build_source, main_source)
}

#[test]
fn high_pressure_ffi_gdiplus_style_spills_pass_every_validator_all_targets() {
    let seed_count: u64 = 6;
    for seed in 0..seed_count {
        let label = format!("ffi-gdiplus-seed-{seed}");
        let (build_source, main_source) = generate_ffi_gdiplus_stress_program(seed);
        let scratch = project::stage(
            &label,
            &[("build.omg", &build_source), ("main.omg", &main_source)],
        );
        let _ = compile_all_targets_with_every_validator(scratch.path(), CROSS_TARGETS, &label);
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"))]
#[test]
fn high_pressure_ffi_live_execution_with_libm_agrees_with_expected() {
    let optimization_settings = optimization_lines(0);
    let main_source = r#"use {omega}/language/core/memory/unsafe.omg as trust;
use {omega}/language/core/float/float.omg as flt;
use {omega}/language/core/process/process_exit.omg;

public boundary trait HostMath {
    machine fma_f64(a: f64, b: f64, c: f64) -> f64 reaches |trust|::ForeignCodeExecution;
    machine fma_f32(a: f32, b: f32, c: f32) -> f32 reaches |trust|::ForeignCodeExecution;
}

machine run_spilled_fma(seed: u64) -> u64 reaches |trust|::ForeignCodeExecution {
    let w0: u64 = seed +% 11u64;
    let w1: u64 = w0 *% 3u64 +% 7u64;
    let w2: u64 = w1 ^ 99u64;
    let w3: u64 = w2 +% 13u64;
    let w4: u64 = w3 *% 5u64;
    let w5: u64 = w4 +% 29u64;
    let w6: u64 = w5 ^ 173u64;
    let w7: u64 = w6 +% 41u64;
    let n0: u32 = ((w0 & 4294967295u64) as u32) +% 3u32;
    let n1: u32 = ((w1 & 4294967295u64) as u32) +% 9u32;
    let b0: u8 = ((w2 & 255u64) as u8) +% 1u8;
    let b1: u8 = ((w3 & 255u64) as u8) +% 2u8;

    let d0: f64 = 1.25;
    let d1: f64 = 2.5;
    let d2: f64 = 3.75;
    let d3: f64 = 0.5;
    let d4: f64 = 4.25;
    let d5: f64 = 5.5;
    let d6: f64 = 6.75;
    let d7: f64 = 7.125;

    let f0: f32 = 1.5;
    let f1: f32 = 2.25;
    let f2: f32 = 3.5;
    let f3: f32 = 0.75;
    let f4: f32 = 4.5;
    let f5: f32 = 5.25;

    let r0: f64 = HostMath::fma_f64(d0, d1, d2);
    let r1: f32 = HostMath::fma_f32(f0, f1, f2);
    let r2: f64 = HostMath::fma_f64(d0, d4, r0);
    let r3: f32 = HostMath::fma_f32(f0, f4, r1);
    let r4: f64 = HostMath::fma_f64(d3 + d5, d6 + d7, r2);
    let r5: f32 = HostMath::fma_f32(f3 + f5, f2, r3);

    let expected_d: f64 = (d0 * d1 + d2) + (d0 * d4) + ((d3 + d5) * (d6 + d7));
    let expected_f: f32 = (f0 * f1 + f2) + (f0 * f4) + ((f3 + f5) * f2);
    let sum_d: f64 = (d0 + d1) + (d2 + d3) + (d4 + d5) + (d6 + d7);
    let sum_f: f32 = (f0 + f1) + (f2 + f3) + (f4 + f5);
    let sum_w: u64 = (w0 +% w1 +% w2 +% w3) +% (w4 +% w5 +% w6 +% w7);
    let sum_s: u64 = (n0 as u64) +% (n1 as u64) +% (b0 as u64) +% (b1 as u64);
    let int_check: u64 = (sum_w +% sum_s)
        ^ |flt|::to_bits(sum_d)
        ^ (|flt|::to_bits(sum_f) as u64);

    let r4_bits: u64 = |flt|::to_bits(r4);
    let exp_d_bits: u64 = |flt|::to_bits(expected_d);
    let r5_bits: u32 = |flt|::to_bits(r5);
    let exp_f_bits: u32 = |flt|::to_bits(expected_f);
    let ok_d: bool8 = r4_bits == exp_d_bits;
    let ok_f: bool8 = r5_bits == exp_f_bits;
    check_results(ok_d, ok_f, int_check)

    machine check_results(ok_d: bool8, ok_f: bool8, int_check: u64) -> u64 {
        transition ok_d {
            true -> check_f32(ok_f, int_check),
            false -> 1u64
        }
    }

    machine check_f32(ok_f: bool8, int_check: u64) -> u64 {
        transition ok_f {
            true -> check_int(int_check),
            false -> 2u64
        }
    }

    machine check_int(int_check: u64) -> u64 {
        transition int_check != 0u64 {
            true -> 0u64,
            false -> 3u64
        }
    }
}

public machine main() reaches |trust|::ForeignCodeExecution + |process_exit|::ProcessExit {
    let code: u64 = run_spilled_fma(100u64);
    transition code {
        0u64 -> |process_exit|::ProcessExit::exit_process(0),
        1u64 -> |process_exit|::ProcessExit::exit_process(1),
        2u64 -> |process_exit|::ProcessExit::exit_process(2),
        _ -> |process_exit|::ProcessExit::exit_process(3)
    }
}
"#;
    let build_source = format!(
        r#"use {{omega}}/build/dependency.omg;
use {{omega}}/language/core/memory/unsafe.omg as trust;
use {{omega}}/language/core/process/external_binding.omg as native;
use {{omega}}/language/core/process/process_exit.omg;
use main.omg as app;

machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "ffi_live_libm_spill" }};
    Build::enable_unsafe::<|trust|::ForeignCodeExecution>(builder);
    let sys: DependencyDescription = |dependency|::from_source(Source::Bundled {{ name: "system" }});
    let services: [BoundaryServiceReference; 1] = [
        Build::service::<|process_exit|::ProcessExit>(builder)
    ];
    _ = |dependency|::add(builder, sys, @services[..]);
{optimization_settings}
    Build::bind_native::<|app|::HostMath::fma_f64>(builder, linux_x86_64,
        |native|::ForeignBinding::DllImport {{ import: |native|::DllImport::ElfVersioned {{
            object: "libm.so.6", symbol: "fma", version: "GLIBC_2.2.5"
        }} }});
    Build::bind_native::<|app|::HostMath::fma_f32>(builder, linux_x86_64,
        |native|::ForeignBinding::DllImport {{ import: |native|::DllImport::ElfVersioned {{
            object: "libm.so.6", symbol: "fmaf", version: "GLIBC_2.2.5"
        }} }});
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
}}
"#
    );

    let scratch = project::stage(
        "ffi-live-libm-spill",
        &[("build.omg", &build_source), ("main.omg", main_source)],
    );
    let linux_binary = compile_all_targets_with_every_validator(
        scratch.path(),
        &[TargetProfile::LinuxX64],
        "ffi-live-libm-spill",
    )
    .expect("LinuxX64 binary published");

    let run = std::process::Command::new(&linux_binary)
        .output()
        .expect("run ffi-live-libm-spill");
    assert_eq!(
        run.status.code(),
        Some(0),
        "live libm FFI spill execution failed: status={:?}, stderr={}",
        run.status.code(),
        String::from_utf8_lossy(&run.stderr)
    );
}
