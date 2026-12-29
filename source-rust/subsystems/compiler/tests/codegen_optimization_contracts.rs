//! Generated-code optimization contracts. Compile through Build and inspect the
//! emitted text without executing instructions that the test host may lack.

use compiler::{Artifact, CompileRequest};
use platform_custody::temporary_directory::TemporaryDirectory;
use std::{fs, process::Command};
use target::TargetProfile::{self, LinuxArm64, LinuxX64};

#[path = "support/native_audit.rs"]
mod native_audit;

struct Code(product_publication::CompletedProduct);

impl Code {
    fn text(&self) -> &[u8] {
        self.0
            .retained_native_artifact()
            .unwrap()
            .object()
            .text_bytes()
    }

    fn function(&self, name: &str) -> String {
        let retained = self.0.retained_native_artifact().unwrap();
        let module = retained.psi_artifact().view().module();
        let object = retained.object();
        let function = module
            .machines
            .iter()
            .filter(|machine| native_audit::machine_has_name(module, machine, name))
            .find_map(|machine| object.function_on_machine(machine.id))
            .unwrap_or_else(|| panic!("missing emitted function {name}"));
        disassemble(function.bytes(object))
    }
}

fn compile(source: &str, profile: TargetProfile, feature: Option<&str>) -> Code {
    let scratch = TemporaryDirectory::create("codegen-contract", false).unwrap();
    let build = scratch.path().join("build.omg");
    let deployment = feature.map_or_else(String::new, |name| format!(
        "builder.cpu_features.linux_x86_64[0] = CpuFeatureSetting::<|x86|::Feature>::Set {{ feature: |x86|::Feature::{name}, policy: CpuFeaturePolicy::Guaranteed }};"
    ));
    let dependency = if source.contains("{hardware}") {
        r#"_ = |dependency|::add(builder, |dependency|::from_source(Source::Bundled { name: "hardware" }));"#
    } else {
        ""
    };
    let manifest = format!(
        r#"use main.omg as app;
use {{omega}}/build/dependency.omg;
use {{omega}}/language/core/hardware/x86_64.omg as x86;

machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "canary" }};
    {dependency}
    {deployment}
    Optimizations::enable(@mutable builder.optimizations, Optimization::AutoVectorize);
    Optimizations::enable(@mutable builder.optimizations, Optimization::TargetScalarCleanup);
    Optimizations::enable(@mutable builder.optimizations, Optimization::InvariantBlockParameterElimination);
    Optimizations::enable(@mutable builder.optimizations, Optimization::SelectedAcyclicCallInlining);
    Optimizations::enable(@mutable builder.optimizations, Optimization::SelectedPackedVectorPromotion);
    Optimizations::enable(@mutable builder.optimizations, Optimization::SelectedBoundedExactExtraction);
    Build::bind(builder, {}::ProgramEntry, |app|::main);
}}
"#,
        profile.target_name()
    );
    fs::write(&build, manifest).unwrap();
    fs::write(scratch.path().join("main.omg"), source).unwrap();
    let targets = [profile];
    let product = native_audit::plan_project_product(&build, &targets);
    let stage = product.product_stage(&targets).unwrap();
    let program = stage.program(profile, vec![]).unwrap();
    let output = compiler::compile(
        CompileRequest::Native {
            program,
            entry_memory: &[],
        },
        Default::default(),
    )
    .unwrap();
    let Artifact::Native(product) = output.artifact else {
        panic!("missing native product")
    };
    Code(product)
}

// Wrap raw x86-64 `.text` bytes in a minimal relocatable ELF64 object so
// both GNU `objdump` and Apple/LLVM `objdump` decode at instruction boundaries
// without needing GNU-only `-b binary`.
fn wrap_x86_64_elf_object(text: &[u8]) -> Vec<u8> {
    const EHDR_SIZE: usize = 64;
    const SHDR_SIZE: usize = 64;
    const SHSTRTAB: &[u8] = b"\0.text\0.shstrtab\0";
    let text_offset = EHDR_SIZE;
    let shstrtab_offset = text_offset + text.len();
    let shoff = (shstrtab_offset + SHSTRTAB.len() + 7) & !7;
    let mut object = Vec::with_capacity(shoff + 3 * SHDR_SIZE);

    // ELF64 header (ET_REL = 1, EM_X86_64 = 62, 3 sections, shstrndx = 2).
    object.extend_from_slice(&[0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
    object.extend_from_slice(&1u16.to_le_bytes()); // e_type: ET_REL
    object.extend_from_slice(&62u16.to_le_bytes()); // e_machine: EM_X86_64
    object.extend_from_slice(&1u32.to_le_bytes()); // e_version
    object.extend_from_slice(&0u64.to_le_bytes()); // e_entry
    object.extend_from_slice(&0u64.to_le_bytes()); // e_phoff
    object.extend_from_slice(&(shoff as u64).to_le_bytes()); // e_shoff
    object.extend_from_slice(&0u32.to_le_bytes()); // e_flags
    object.extend_from_slice(&(EHDR_SIZE as u16).to_le_bytes()); // e_ehsize
    object.extend_from_slice(&0u16.to_le_bytes()); // e_phentsize
    object.extend_from_slice(&0u16.to_le_bytes()); // e_phnum
    object.extend_from_slice(&(SHDR_SIZE as u16).to_le_bytes()); // e_shentsize
    object.extend_from_slice(&3u16.to_le_bytes()); // e_shnum
    object.extend_from_slice(&2u16.to_le_bytes()); // e_shstrndx

    object.extend_from_slice(text);
    object.extend_from_slice(SHSTRTAB);
    object.resize(shoff, 0);

    // Section 0: SHT_NULL
    object.resize(shoff + SHDR_SIZE, 0);

    // Section 1: .text (SHT_PROGBITS = 1, SHF_ALLOC | SHF_EXECINSTR = 6)
    object.extend_from_slice(&1u32.to_le_bytes()); // sh_name (".text")
    object.extend_from_slice(&1u32.to_le_bytes()); // sh_type: SHT_PROGBITS
    object.extend_from_slice(&6u64.to_le_bytes()); // sh_flags: ALLOC | EXECINSTR
    object.extend_from_slice(&0u64.to_le_bytes()); // sh_addr
    object.extend_from_slice(&(text_offset as u64).to_le_bytes()); // sh_offset
    object.extend_from_slice(&(text.len() as u64).to_le_bytes()); // sh_size
    object.extend_from_slice(&0u32.to_le_bytes()); // sh_link
    object.extend_from_slice(&0u32.to_le_bytes()); // sh_info
    object.extend_from_slice(&16u64.to_le_bytes()); // sh_addralign
    object.extend_from_slice(&0u64.to_le_bytes()); // sh_entsize

    // Section 2: .shstrtab (SHT_STRTAB = 3)
    object.extend_from_slice(&7u32.to_le_bytes()); // sh_name (".shstrtab")
    object.extend_from_slice(&3u32.to_le_bytes()); // sh_type: SHT_STRTAB
    object.extend_from_slice(&0u64.to_le_bytes()); // sh_flags
    object.extend_from_slice(&0u64.to_le_bytes()); // sh_addr
    object.extend_from_slice(&(shstrtab_offset as u64).to_le_bytes()); // sh_offset
    object.extend_from_slice(&(SHSTRTAB.len() as u64).to_le_bytes()); // sh_size
    object.extend_from_slice(&0u32.to_le_bytes()); // sh_link
    object.extend_from_slice(&0u32.to_le_bytes()); // sh_info
    object.extend_from_slice(&1u64.to_le_bytes()); // sh_addralign
    object.extend_from_slice(&0u64.to_le_bytes()); // sh_entsize

    object
}

// Decode x86 instructions at instruction boundaries. Prefix bytes can also
// occur in immediates and displacements.
fn disassemble(bytes: &[u8]) -> String {
    let scratch = TemporaryDirectory::create("codegen-text", false).unwrap();
    let path = scratch.path().join("text.o");
    fs::write(&path, wrap_x86_64_elf_object(bytes)).unwrap();
    let output = match Command::new("objdump")
        .args(["-d", "-Mintel", "--no-show-raw-insn"])
        .arg(&path)
        .output()
    {
        Ok(output) => output,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => Command::new("llvm-objdump")
            .args(["-d", "-Mintel", "--no-show-raw-insn"])
            .arg(&path)
            .output()
            .expect("objdump or llvm-objdump"),
        Err(error) => panic!("objdump: {error}"),
    };
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let listing = String::from_utf8(output.stdout).unwrap();
    let assembly = listing
        .lines()
        .filter_map(|line| line.split_once(':'))
        .filter(|(address, _)| usize::from_str_radix(address.trim(), 16).is_ok())
        .map(|(_, instruction)| {
            // Normalize LLVM objdump Intel formatting to match GNU objdump.
            let mut line = instruction.trim().replace('\t', " ");
            while line.contains("  ") {
                line = line.replace("  ", " ");
            }
            line.replace(", ", ",")
                .replace(" + ", "+")
                .replace(" - ", "-")
                .replace("zmmword ptr", "ZMMWORD PTR")
                .replace("ymmword ptr", "YMMWORD PTR")
                .replace("xmmword ptr", "XMMWORD PTR")
                .replace("qword ptr", "QWORD PTR")
                .replace("dword ptr", "DWORD PTR")
                .replace("word ptr", "WORD PTR")
                .replace("byte ptr", "BYTE PTR")
        })
        .collect::<Vec<_>>()
        .join("\n");
    assert!(
        !assembly.is_empty() && !assembly.contains("(bad)"),
        "invalid x86 text"
    );
    assembly
}

fn require(assembly: &str, mnemonic: &str, register: &str) {
    assert!(
        assembly.lines().any(|line| {
            line.split_whitespace().next() == Some(mnemonic) && line.contains(register)
        }),
        "missing {mnemonic} {register}"
    );
}

#[test]
fn scalar_saturation() {
    let source = include_str!(
        "../../../application/tests/fixtures/simd/positive/auto_vectorize_x86/main.omg"
    );
    for (feature, prefix, width) in [(None, "", "xmm"), (Some("Avx2"), "v", "ymm")] {
        let program = compile(source, LinuxX64, feature);
        let saturating_maps = program.function("saturating_maps");
        for operation in ["paddusb", "psubusb", "paddsw", "psubsw"] {
            require(&saturating_maps, &format!("{prefix}{operation}"), width);
        }
        assert!(!disassemble(program.text()).contains("zmm"));
    }
}

#[test]
fn runtime_features() {
    let source = include_str!(
        "../../../application/tests/fixtures/cpu_features/positive/shift_and_bytes/main.omg"
    );
    let mixed = source
        .replacen("false -> {}", "false -> shift(3u64, 5u64)", 1)
        .replacen("false -> {}", "false -> bytes()", 1);
    let guarded = compile(source, LinuxX64, None);
    let dispatch = guarded.function("main");
    require(&dispatch, "cpuid", "");
    require(&guarded.function("shift"), "shlx", "");
    let bytes = guarded.function("bytes");
    require(&bytes, "vmovdqu", "ymm0,YMMWORD PTR");
    require(&bytes, "vmovdqu", "YMMWORD PTR [");
    require(&bytes, "vpxor", "xmm0,xmm0,xmm0");
    // Both false edges reach the same callees, invalidating their entry proofs.
    let mixed = compile(&mixed, LinuxX64, None);
    require(&mixed.function("shift"), "shl", "cl");
    let baseline = format!("{dispatch}\n{}", disassemble(mixed.text()));
    for forbidden in ["shlx", "ymm", "zmm", "vpxor"] {
        assert!(!baseline.contains(forbidden), "{forbidden} outside guard");
    }
}

// Distinct operations identify each module even when the optimizer inlines it.
// The last column is the A64 three-register encoding with Rm, Rn and Rd cleared.
const MODULES: [(&str, usize, &str, &str, u32); 6] = [
    ("i8", 32, "saturating_add", "vpaddsb", 0x4e20_0c00),
    ("i8", 64, "saturating_sub", "vpsubsb", 0x4e20_2c00),
    ("u16", 16, "saturating_add", "vpaddusw", 0x6e60_0c00),
    ("u16", 32, "saturating_sub", "vpsubusw", 0x6e60_2c00),
    ("i64", 4, "wrapping_add", "vpaddq", 0x4ee0_8400),
    ("i64", 8, "wrapping_sub", "vpsubq", 0x6ee0_8400),
];

fn integer_source() -> String {
    let mut imports = String::from("use {hardware}/simd/simd.omg;\n");
    let mut body = String::from("public machine main() crashes? Trap {\n");
    for (scalar, lanes, operation, _, _) in MODULES {
        let module = format!("{scalar}x{lanes}");
        // Observe one distinct value in every 128-bit chunk so dead lane
        // elimination cannot discard the middle of a wide result.
        let step = 128 / scalar[1..].parse::<usize>().unwrap();
        let mut seed = String::new();
        let mut bias = String::new();
        let mut checks = String::new();
        for lane in (0..lanes).step_by(step) {
            let value = lane + 7;
            seed.push_str(&format!("    input_{module}[{lane}] = {value}{scalar};\n"));
            bias.push_str(&format!("    other_{module}[{lane}] = 2{scalar};\n"));
            let expected = if operation.ends_with("add") {
                value + 2
            } else {
                value - 2
            };
            checks.push_str(&format!(
                "    expect(result_{module}.values[{lane}] == {expected}{scalar});\n"
            ));
        }
        imports.push_str(&format!("use {{hardware}}/simd/{module}.omg;\n"));
        body.push_str(&format!(r#"
    mutable input_{module}: [{scalar}; {lanes}];
{seed}
    let left_{module}: |simd|::Lanes<{scalar}, {lanes}> = |{module}|::load(@input_{module});
    mutable other_{module}: [{scalar}; {lanes}];
{bias}
    let right_{module}: |simd|::Lanes<{scalar}, {lanes}> = |{module}|::load(@other_{module});
    let result_{module}: |simd|::Lanes<{scalar}, {lanes}> = |{module}|::{operation}(@left_{module}, @right_{module});
{checks}"#));
    }
    imports
        + &body
        + r#"}
machine expect(condition: bool8) crashes? Trap {
    transition condition {
        true -> {},
        false -> { crash Trap; }
    }
}
"#
}

#[test]
fn integer_modules_x86() {
    for feature in ["Avx2", "Avx512bw"] {
        let program = compile(&integer_source(), LinuxX64, Some(feature));
        let main_assembly = program.function("main");
        for (scalar, lanes, _, operation, _) in MODULES {
            let bits = scalar[1..].parse::<usize>().unwrap() * lanes;
            let wide = bits == 512 && feature == "Avx512bw";
            let width = if wide { "zmm" } else { "ymm" };
            let expected = if wide { 1 } else { bits / 256 };
            let instructions: Vec<_> = main_assembly
                .lines()
                .filter(|line| line.split_whitespace().next() == Some(operation))
                .collect();
            assert_eq!(
                instructions.len(),
                expected,
                "{scalar}x{lanes} on {feature}: {instructions:?}"
            );
            assert!(
                instructions.iter().all(|line| line.contains(width)),
                "{instructions:?}"
            );
        }
        if feature == "Avx2" {
            assert!(!disassemble(program.text()).contains("zmm"));
        }
    }
}

#[test]
fn integer_modules_neon() {
    let program = compile(&integer_source(), LinuxArm64, None);
    let text = program.text();
    let (words, tail) = text.as_chunks::<4>();
    assert!(tail.is_empty());
    for (scalar, lanes, _, _, encoding) in MODULES {
        let count = words
            .iter()
            .filter(|word| u32::from_le_bytes(**word) & 0xffe0_fc00 == encoding)
            .count();
        let bits = scalar[1..].parse::<usize>().unwrap() * lanes;
        assert!(
            count >= bits / 128,
            "{scalar}x{lanes}: only {count} NEON operations"
        );
    }
}

#[test]
fn guarded_halves_and_min_max() {
    let source = r#"use {omega}/language/core/hardware/x86_64.omg as x86;
use {hardware}/simd/simd.omg;
use {hardware}/simd/u8x32.omg;
use {hardware}/simd/u8x64.omg;

public machine main() crashes? Trap {
    match |x86|::cpu_supports(|x86|::Feature::Avx512bw) {
        true -> combine(),
        false -> {}
    };
}

machine combine() crashes? Trap {
    mutable bytes: [u8; 32];
    bytes[0] = 5u8;
    let low: |simd|::Lanes<u8, 32> = |u8x32|::load(@bytes);
    bytes[0] = 9u8;
    let high: |simd|::Lanes<u8, 32> = |u8x32|::load(@bytes);
    let input: |simd|::Lanes<u8, 64> = |u8x64|::from_halves(@low, @high);
    // Swapping identical operands lets commutative CSE eliminate the second
    // min/max pair. Keep lane zero equal while varying the remaining lanes.
    let repeated: |simd|::Lanes<u8, 32> = |u8x32|::splat(5u8);
    let other: |simd|::Lanes<u8, 64> = |u8x64|::from_halves(@high, @repeated);
    let smaller: |simd|::Lanes<u8, 64> = |u8x64|::min(@input, @other);
    let larger: |simd|::Lanes<u8, 64> = |u8x64|::max(@input, @other);
    transition smaller.values[0] == 5u8 && smaller.values[32] == 5u8 && larger.values[0] == 9u8 && larger.values[32] == 9u8 {
        true -> {},
        false -> { crash Trap; }
    }
}
"#;
    // The same arithmetic must remain YMM-only without the runtime proof.
    let control = source.replace("|x86|::Feature::Avx512bw", "|x86|::Feature::Avx2");
    let avx2 = disassemble(compile(&control, LinuxX64, Some("Avx2")).text());
    require(&avx2, "vpminub", "ymm");
    require(&avx2, "vpmaxub", "ymm");
    assert!(!avx2.contains("zmm"));

    let guarded = compile(source, LinuxX64, Some("Avx2"));
    let dispatch = guarded.function("main");
    require(&dispatch, "cpuid", "");
    assert!(!dispatch.contains("zmm"));
    let assembly = guarded.function("combine");
    require(&assembly, "vinserti64x4", "zmm");
    assert!(
        assembly.lines().any(|line| line.starts_with("vmovdqu64")
            && line.contains("ZMMWORD PTR [rsp")
            && line.contains("],zmm")),
        "missing direct 512-bit stack store"
    );
    // Two input writes and four observed lanes account for all scalar bytes.
    assert!(
        assembly.matches("BYTE PTR").count() <= 6,
        "scalar byte copies in combine"
    );
    require(&assembly, "vpminub", "zmm");
    require(&assembly, "vpmaxub", "zmm");
}
