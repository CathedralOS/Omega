// Check PE stack reserves and Linux guarded startup against the
// demand of the emitted program (wiki/spec/resources/storage.md).

#[path = "../support/project.rs"]
mod project;
#[path = "../support/mod.rs"]
mod support;

/// Build `main` for `target` with a local record of `bytes` bytes and a
/// console write, and return the exit status, everything printed and the
/// staged project.
fn build(
    name: &str,
    target: &str,
    bytes: u32,
) -> (
    Option<i32>,
    String,
    platform_custody::temporary_directory::TemporaryDirectory,
) {
    let library = support::repository_root().join("source/library/system");
    let library = library.to_string_lossy().replace('\\', "/");
    let application = name.replace('-', "_");
    let build = format!(
        "use main.omg as app;
use {{omega}}/build/dependency.omg;
use {{omega}}/language/core/authority/process_authority.omg as streams;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: \"{application}\" }};
    let allowed: [BoundaryServiceReference; 1] = [Build::service::<|streams|::StandardOutput>(builder)];
    let system: DependencyDescription = |dependency|::from_source(Source::Path {{ location: \"{library}\" }});
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::bind(builder, {target}::ProgramEntry, |app|::main);
}}
"
    );
    let main_source = format!(
        "use {{omega}}/language/core/authority/process_authority.omg;
use {{system}}/console/console.omg;
data Buffers {{
    input: [u8; {bytes}];
    count: u64;
}}
public machine main() reaches |process_authority|::StandardOutput {{
    mutable buffers: Buffers;
    buffers.count = 3u64;
    buffers.input[{last}] = 65u8;
    |console|::Console::write_line(@buffers.input[{last}..{bytes}]);
}}
",
        last = bytes - 1
    );
    let scratch = project::stage(name, &[("build.omg", &build), ("main.omg", &main_source)]);
    let output = project::omega(
        scratch.path(),
        &[
            "build",
            "--target",
            target,
            "--build-dir",
            "out",
            "build.omg",
        ],
    );
    let report = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    eprintln!("{report}");
    (output.status.code(), report, scratch)
}

// Reads `SizeOfStackReserve` from the PE32+ optional header (offset +72).
fn stack_reserve(image: &[u8]) -> u64 {
    let header = u32::from_le_bytes(image[0x3c..0x40].try_into().unwrap()) as usize;
    let field = header + 24 + 72;
    u64::from_le_bytes(image[field..field + 8].try_into().unwrap())
}

// Console output puts Omega frames on the loader stack; Windows used to hardcode
// 1 MiB and die with `STATUS_STACK_OVERFLOW` on 2 MB local records, so the image
// must now reserve enough for the checked frames.
#[test]
fn a_windows_image_reserves_the_stack_its_frames_need() {
    for (bytes, reserve) in [(2_000_000, 2_097_152), (512_000, 1_048_576)] {
        let (status, report, scratch) = build("loader-stack-reserve", "windows_x86_64", bytes);
        assert_eq!(status, Some(0), "{report}");
        let image = std::fs::read(scratch.path().join("out/loader_stack_reserve.exe")).unwrap();
        assert_eq!(stack_reserve(&image), reserve, "{report}");
    }
}

// Inspect the actual ELF entry, independent of section names and image base.
fn elf_entry(image: &[u8]) -> &[u8] {
    let word = |offset: usize| u64::from_le_bytes(image[offset..offset + 8].try_into().unwrap());
    let entry = word(24);
    let phoff = word(32) as usize;
    let stride = u16::from_le_bytes(image[54..56].try_into().unwrap()) as usize;
    let count = u16::from_le_bytes(image[56..58].try_into().unwrap()) as usize;
    for index in 0..count {
        let header = phoff + index * stride;
        let address = word(header + 16);
        if image[header..header + 4] == 1u32.to_le_bytes()
            && (address..address + word(header + 32)).contains(&entry)
        {
            return &image[(word(header + 8) + entry - address) as usize..];
        }
    }
    panic!("missing ELF entry load segment");
}

fn check_linux_entry(target: &str, entry: &[u8], mapped: bool) {
    match (target, mapped) {
        ("linux_x86_64", false) => assert_eq!(entry[0], 0xe8), // CALL body
        ("linux_arm64", false) => assert_eq!(entry[3] >> 2, 0b100101), // BL body
        ("linux_x86_64", true) => {
            assert!(entry.starts_with(&[0x57, 0x56, 0x31, 0xff, 0x48, 0xbe]))
        }
        ("linux_arm64", true) => assert!(entry.starts_with(&0xa9bf_07e0u32.to_le_bytes())),
        _ => unreachable!(),
    }
}

#[test]
fn linux_uses_a_guarded_mapping_only_above_the_loader_budget() {
    for target in ["linux_x86_64", "linux_arm64"] {
        for (bytes, mapped) in [(4096, false), (9_000_000, true)] {
            let (status, report, scratch) = build("linux-stack", target, bytes);
            assert_eq!(status, Some(0), "{report}");
            let executable = scratch.path().join("out/linux_stack");
            let image = std::fs::read(&executable).unwrap();
            let entry = elf_entry(&image);
            check_linux_entry(target, entry, mapped);
            if cfg!(target_os = "linux")
                && ((target == "linux_x86_64" && cfg!(target_arch = "x86_64"))
                    || (target == "linux_arm64" && cfg!(target_arch = "aarch64")))
            {
                let output = std::process::Command::new(&executable).output().unwrap();
                assert!(output.status.success(), "{output:?}");
                assert_eq!(output.stdout, b"A\n");
            }
        }
    }
}

#[test]
#[cfg(all(
    target_os = "linux",
    any(target_arch = "x86_64", target_arch = "aarch64")
))]
fn linux_large_cli_entry_preserves_the_argument_view() {
    let main_source = r#"machine start(arguments: @[@[u8]]) crashes? Trap {
        mutable input: [u8; 9000000];
        match {
            arguments.length == 2 && arguments[1].length == 1 -> {
                input[8999999] = arguments[1][0];
                match input[8999999] == 65 { true -> {}, false -> { crash Trap; } }
            },
            _ -> { crash Trap; }
        };
    }"#;
    let build = include_str!("../fixtures/arguments/run/linux_cli_entry/build.omg").replace(
        "plan.product = BuildProduct::Application { name: \"linux_cli_entry\" };",
        "plan.product = BuildProduct::Application { name: \"linux_cli_entry\" };\n    Optimizations::disable_all(@mutable plan.optimizations);",
    );
    let scratch = project::stage(
        "large-cli-stack",
        &[("build.omg", &build), ("main.omg", main_source)],
    );
    let target = if cfg!(target_arch = "x86_64") {
        "linux_x86_64"
    } else {
        "linux_arm64"
    };
    let output = project::omega(
        scratch.path(),
        &[
            "build",
            "--target",
            target,
            "--build-dir",
            "out",
            "build.omg",
        ],
    );
    assert!(output.status.success(), "{output:?}");
    let executable = scratch.path().join("out/linux_cli_entry");
    let image = std::fs::read(&executable).unwrap();
    let prefix: &[u8] = if cfg!(target_arch = "x86_64") {
        &[0x57, 0x56, 0x31, 0xff, 0x48, 0xbe]
    } else {
        &[0xe0, 7, 0xbf, 0xa9, 0, 0, 0x80, 0xd2]
    };
    assert!(
        elf_entry(&image)
            .windows(prefix.len())
            .any(|window| window == prefix)
    );
    let output = std::process::Command::new(executable)
        .arg("A")
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
}

// A child launch with a large argument buffer also needs guarded startup.
#[test]
fn linux_child_process_calls_use_the_guarded_stack() {
    let build = r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/process/program_launch.omg;
machine build(
    builder: @mutable BuildPlan
) {
    builder.product = BuildProduct::Application { name: "linux_child_stack" };
    let allowed: [BoundaryServiceReference; 1] = [Build::service::<|program_launch|::ProgramLaunch>(builder)];
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
}
"#;
    let main_source = r#"use {omega}/language/core/process/program_launch.omg;
use {system}/console_process/console_process.omg as process;
public machine main()
    reaches |program_launch|::ProgramLaunch
    blocks?
{
    mutable input: [u8; 9000000];
    input[8999999] = 65;
    let arguments: [@[u8]; 1] = [@input[8999999..9000000]];
    let environment: [@[u8]; 0] = [];
    let child: |process|::SpawnOutcome = blocks? |process|::ConsoleProcessService::spawn(
        "/bin/true",
        @arguments[..],
        "",
        @environment[..],
        |process|::stdio_inherit()
    );
    match child {
        |process|::SpawnOutcome::Ok { child as spawned } -> {
            _ = |process|::ConsoleProcessService::close_writer(move spawned.stdin);
            _ = |process|::ConsoleProcessService::close_reader(move spawned.stdout);
            _ = |process|::ConsoleProcessService::close_reader(move spawned.stderr);
            _ = blocks? |process|::ConsoleProcessService::wait(move spawned.process);
        },
        |process|::SpawnOutcome::Error { .. } -> {}
    };
}
"#;
    let scratch = project::stage(
        "linux-child-stack",
        &[("build.omg", build), ("main.omg", main_source)],
    );
    for target in ["linux_x86_64", "linux_arm64"] {
        let output = project::omega(
            scratch.path(),
            &[
                "build",
                "--target",
                target,
                "--build-dir",
                &format!("out-{target}"),
                "build.omg",
            ],
        );
        assert!(
            output.status.success(),
            "{target}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        let image = std::fs::read(
            scratch
                .path()
                .join(format!("out-{target}/linux_child_stack")),
        )
        .unwrap();
        check_linux_entry(target, elf_entry(&image), true);
    }
}
