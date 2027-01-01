// Cross-stage regression using the published Linux image. Building the CLI
// separately keeps selection independent of allocation and encoding.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use std::path::Path;
use std::process::{Command, Stdio};

fn checked(command: &mut Command) -> String {
    let result = command.stdin(Stdio::null()).output().unwrap();
    assert!(result.status.success(), "{command:?}: {result:?}");
    String::from_utf8(result.stdout).unwrap()
}

fn compiler_paths() -> (&'static Path, &'static Path, std::path::PathBuf) {
    let manifest = Path::new(env!("CARGO_MANIFEST_DIR"));
    let root = manifest.ancestors().nth(7).unwrap();
    let compiler = std::env::var_os("OMEGA_BIN")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| root.join("target/release/omega"));
    assert!(
        compiler.is_file(),
        "build omega with mbx build --release -p omega or set OMEGA_BIN"
    );
    (manifest, root, compiler)
}

#[test]
fn scalar_loop_eliminates_stack_spills() {
    let (manifest, root, compiler) = compiler_paths();
    let fixture = manifest.join("tests/fixtures/pressure_order/positive/scalar_loop/build.omg");
    let scratch = root.join(format!("target/pressure-{}", std::process::id()));
    std::fs::create_dir(&scratch).unwrap();
    let compile = |name: &str| {
        let directory = scratch.join(name);
        let mut build = Command::new(&compiler);
        build
            .env("OMEGA_LIBRARY_ROOT", root.join("source/library"))
            .args([
                "build",
                "--target",
                "linux_x86_64",
                "--every-validator",
                "--build-dir",
            ])
            .arg(&directory);
        build.args(["--profile", name]);
        checked(build.arg(&fixture));
        let image = directory.join("scalar_loop");
        checked(&mut Command::new(&image));
        checked(
            Command::new("objdump")
                .args([
                    "-D",
                    "-b",
                    "binary",
                    "-m",
                    "i386:x86-64",
                    "-Mintel",
                    "--no-show-raw-insn",
                ])
                .arg(image),
        )
    };
    // The default vector and graph rewrites can already interleave the definitions
    // of the XOR operands with their uses. Keep that production path covered,
    // then isolate the pressure scheduler by disabling those peers on both sides.
    let production = compile("default");
    let scheduled = compile("scheduled");
    let baseline = compile("baseline");
    std::fs::remove_dir_all(scratch).unwrap();
    // The loop has no source memory. The baseline spills intermediate
    // words, then consumes them directly as XOR memory operands.
    assert!(
        baseline
            .lines()
            .any(|line| line.contains("mov") && line.contains("PTR [rsp") && line.contains("],")),
        "{baseline}"
    );
    assert!(
        baseline
            .lines()
            .any(|line| line.contains("xor") && line.contains("[rsp")),
        "{baseline}"
    );
    assert!(!production.contains("[rsp"), "{production}");
    assert!(production.matches("xor ").count() >= 19, "{production}");
    assert!(!scheduled.contains("[rsp"), "{scheduled}");
    assert!(scheduled.matches("xor ").count() >= 19, "{scheduled}");
}

#[test]
fn disabled_avx_keeps_aggregate_transfers_and_scalar_floats_on_sse2() {
    let manifest = Path::new(env!("CARGO_MANIFEST_DIR"));
    let root = manifest.ancestors().nth(7).unwrap();
    let compiler = std::env::var_os("OMEGA_BIN")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| root.join("target/release/omega"));
    let fixture = manifest.join("tests/fixtures/vector_promotion/positive/no_avx/build.omg");
    let directory = root.join(format!("target/no-avx-{}", std::process::id()));
    checked(
        Command::new(compiler)
            .env("OMEGA_LIBRARY_ROOT", root.join("source/library"))
            .args([
                "build",
                "--target",
                "linux_x86_64",
                "--compare-tests",
                "--build-dir",
            ])
            .arg(&directory)
            .arg(fixture),
    );
    let image = directory.join("no_avx");
    // The sectionless Linux executable puts this fixture's text after the ELF header page.
    // Decode instruction boundaries so immediates and displacements cannot masquerade as VEX.
    let bytes = std::fs::read(&image).unwrap();
    let text = &bytes[0x1000..];
    let mut decoder = iced_x86::Decoder::new(64, text, iced_x86::DecoderOptions::NONE);
    let mut unpacked = false;
    let mut multiplied = false;
    while decoder.can_decode() {
        let offset = decoder.position();
        let instruction = decoder.decode();
        assert!(
            !instruction.is_invalid(),
            "invalid instruction at {offset:#x}"
        );
        assert!(
            !matches!(text[offset], 0xc4 | 0xc5)
                && instruction.encoding() == iced_x86::EncodingKind::Legacy,
            "VEX at {offset:#x}: {instruction:?}"
        );
        multiplied |= instruction.mnemonic() == iced_x86::Mnemonic::Mulsd;
        unpacked |= instruction.mnemonic() == iced_x86::Mnemonic::Punpcklqdq;
    }
    assert!(multiplied, "expected an SSE2 scalar multiply");
    assert!(unpacked, "expected an SSE2 pair construction");
    checked(&mut Command::new(image));
    std::fs::remove_dir_all(directory).unwrap();
}
