// We qualify deterministic macOS `.app` bundle publication, ad-hoc `CodeDirectory`
// identifiers, flat non-macOS deliverables, and identifier/subsystem negative
// controls (`wiki/spec/build/macos_application.md`).

#[path = "../support/project.rs"]
mod project;

use platform_custody::temporary_directory::TemporaryDirectory;
use std::fs;
use std::path::{Path, PathBuf};

const MACHO_64_MAGIC: u32 = 0xfeed_facf;
const CPU_TYPE_X86_64: u32 = 0x0100_0007;
const CPU_TYPE_ARM64: u32 = 0x0100_000c;

fn le_u32(bytes: &[u8], offset: usize) -> Option<u32> {
    Some(u32::from_le_bytes(
        bytes.get(offset..offset + 4)?.try_into().ok()?,
    ))
}

fn be_u32(bytes: &[u8], offset: usize) -> Option<u32> {
    Some(u32::from_be_bytes(
        bytes.get(offset..offset + 4)?.try_into().ok()?,
    ))
}

// We parse `LC_CODE_SIGNATURE` (`0x1d`) -> `CSMAGIC_EMBEDDED_SIGNATURE` (`0xfade_0cc0`)
// -> `CSMAGIC_CODEDIRECTORY` (`0xfade_0c02`) directly from raw bytes so cross-compiling
// hosts can verify the embedded identifier without macOS `codesign`.
fn macho_code_directory_identifier(bytes: &[u8]) -> Option<String> {
    if le_u32(bytes, 0)? != MACHO_64_MAGIC {
        return None;
    }
    let command_count = le_u32(bytes, 16)? as usize;
    let mut cursor = 32usize;
    let mut signature = None;
    for _ in 0..command_count {
        let command = le_u32(bytes, cursor)?;
        let size = le_u32(bytes, cursor + 4)? as usize;
        let end = cursor.checked_add(size)?;
        if command == 0x1d
            && signature
                .replace((
                    le_u32(bytes, cursor + 8)? as usize,
                    le_u32(bytes, cursor + 12)? as usize,
                ))
                .is_some()
        {
            return None;
        }
        cursor = end;
    }
    let (offset, size) = signature?;
    let blob = bytes.get(offset..offset.checked_add(size)?)?;
    if be_u32(blob, 0)? != 0xfade_0cc0 {
        return None;
    }
    let directory = blob.get(be_u32(blob, 16)? as usize..)?;
    if be_u32(directory, 0)? != 0xfade_0c02 {
        return None;
    }
    let identifier = directory.get(be_u32(directory, 20)? as usize..)?;
    let nul = identifier.iter().position(|byte| *byte == 0)?;
    String::from_utf8(identifier[..nul].to_vec()).ok()
}

fn expected_info_plist(application_name: &str, identifier: &str) -> String {
    format!(
        "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n\
         <!DOCTYPE plist PUBLIC \"-//Apple//DTD PLIST 1.0//EN\" \"http://www.apple.com/DTDs/PropertyList-1.0.dtd\">\n\
         <plist version=\"1.0\">\n\
         <dict>\n\
         \t<key>CFBundleExecutable</key>\n\
         \t<string>{application_name}</string>\n\
         \t<key>CFBundleIdentifier</key>\n\
         \t<string>{identifier}</string>\n\
         \t<key>CFBundleName</key>\n\
         \t<string>{application_name}</string>\n\
         \t<key>CFBundlePackageType</key>\n\
         \t<string>APPL</string>\n\
         </dict>\n\
         </plist>\n"
    )
}

fn collect_relative_tree(root: &Path) -> Vec<PathBuf> {
    let mut found = Vec::new();
    let mut pending = vec![root.to_path_buf()];
    while let Some(directory) = pending.pop() {
        for entry in fs::read_dir(&directory).unwrap() {
            let entry = entry.unwrap();
            let path = entry.path();
            if entry.file_type().unwrap().is_dir() {
                pending.push(path.clone());
            }
            found.push(path.strip_prefix(root).unwrap().to_path_buf());
        }
    }
    found.sort();
    found
}

fn stage_application(root: &Path, build_settings: &str) {
    fs::write(
        root.join("main.omg"),
        "machine main() crashes? Trap {\n\
             let value: i64 = 19 + 23;\n\
             transition value == 42 {\n\
                 true -> ok(),\n\
                 false -> bad(),\n\
             }\n\
             machine ok() {}\n\
             machine bad() crashes Trap { crash Trap; }\n\
         }\n",
    )
    .unwrap();
    fs::write(
        root.join("build.omg"),
        format!(
            "use main.omg as app;\n\
             machine build(builder: @mutable BuildPlan) {{\n\
                 builder.product = BuildProduct::Application {{ name: \"bundle_demo\" }};\n\
                 {build_settings}\n\
                 Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);\n\
                 Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);\n\
                 Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);\n\
                 Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);\n\
             }}\n"
        ),
    )
    .unwrap();
}

#[test]
fn macos_gui_bundle_publishes_deterministically_and_runs_on_matching_host() {
    let workspace = TemporaryDirectory::create("macos-app-publication", false).unwrap();
    let root = workspace.path();
    let identifier = "com.omega.bundle-demo";
    stage_application(
        root,
        &format!("builder.identifier = \"{identifier}\";\n    builder.subsystem = Subsystem::Gui;"),
    );

    let first_build = project::omega(
        root,
        &[
            "build",
            "--target",
            "macos_x86_64",
            "--target",
            "macos_arm64",
            "--target",
            "windows_x86_64",
            "--target",
            "linux_x86_64",
            "--build-dir",
            "out-first",
            "--report-file",
            "report-first.txt",
            "build.omg",
        ],
    );
    assert!(
        first_build.status.success(),
        "multi-target GUI build failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&first_build.stdout),
        String::from_utf8_lossy(&first_build.stderr)
    );
    let report = fs::read_to_string(root.join("report-first.txt")).unwrap();
    let expected_plist = expected_info_plist("bundle_demo", identifier);

    for (target_name, expected_cpu) in [
        ("macos_x86_64", CPU_TYPE_X86_64),
        ("macos_arm64", CPU_TYPE_ARM64),
    ] {
        let target_directory = root.join("out-first").join(target_name);
        let bundle_root = target_directory.join("bundle_demo.app");
        let plist_path = bundle_root.join("Contents/Info.plist");
        let executable_path = bundle_root.join("Contents/MacOS/bundle_demo");
        let symbol_map = fs::read_to_string(target_directory.join("omega-symbols.tsv")).unwrap();
        let symbol_lines: Vec<&str> = symbol_map.lines().collect();
        assert_eq!(symbol_lines[0], "omega-symbols-v1", "{target_name}");
        assert_eq!(
            symbol_lines[1], "symbol\tmachine_id\ttext_offset\tbyte_count\tlabel\tdeclaration",
            "{target_name}"
        );
        assert!(
            symbol_lines.len() >= 3
                && symbol_lines[2..]
                    .iter()
                    .all(|row| row.split('\t').count() == 6)
                && symbol_map.contains("\tmain\t"),
            "unexpected omega-symbols.tsv for {target_name}:\n{symbol_map}"
        );

        assert!(bundle_root.is_dir(), "missing bundle for {target_name}");
        assert!(
            !target_directory.join("bundle_demo").exists()
                && !target_directory.join("omega-program").exists(),
            "{target_name} must not publish a redundant flat executable beside the bundle"
        );
        assert_eq!(
            collect_relative_tree(&bundle_root),
            vec![
                PathBuf::from("Contents"),
                PathBuf::from("Contents/Info.plist"),
                PathBuf::from("Contents/MacOS"),
                PathBuf::from("Contents/MacOS/bundle_demo"),
            ],
            "exact v1 bundle tree for {target_name}"
        );
        assert_eq!(
            fs::read_to_string(&plist_path).unwrap(),
            expected_plist,
            "exact deterministic Info.plist for {target_name}"
        );

        let executable_bytes = fs::read(&executable_path).unwrap();
        assert_eq!(
            le_u32(&executable_bytes, 0),
            Some(MACHO_64_MAGIC),
            "{target_name} inner executable must be 64-bit Mach-O"
        );
        assert_eq!(
            le_u32(&executable_bytes, 4),
            Some(expected_cpu),
            "{target_name} inner executable CPU type"
        );
        assert_eq!(
            macho_code_directory_identifier(&executable_bytes).as_deref(),
            Some(identifier),
            "{target_name} CodeDirectory identifier must match CFBundleIdentifier"
        );

        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            assert_eq!(
                fs::metadata(&executable_path).unwrap().permissions().mode() & 0o777,
                0o755,
                "{target_name} inner executable must be executable"
            );
        }

        let canonical_bundle = bundle_root.canonicalize().unwrap();
        let canonical_executable = executable_path.canonicalize().unwrap();
        assert!(
            report.contains(&format!(
                "published macOS package to {}",
                canonical_bundle.display()
            )),
            "report must name checked package root for {target_name}:\n{report}"
        );
        assert!(
            report.contains(&format!(
                "published native output to {}",
                canonical_executable.display()
            )),
            "report must name inner executable path for {target_name}:\n{report}"
        );
    }

    // Non-macOS targets keep flat deliverables with no `.app` bundle.
    let windows_directory = root.join("out-first/windows_x86_64");
    assert!(!windows_directory.join("bundle_demo.app").exists());
    assert!(
        fs::read(windows_directory.join("bundle_demo.exe"))
            .unwrap()
            .starts_with(b"MZ")
    );
    let linux_directory = root.join("out-first/linux_x86_64");
    assert!(!linux_directory.join("bundle_demo.app").exists());
    assert!(
        fs::read(linux_directory.join("bundle_demo"))
            .unwrap()
            .starts_with(b"\x7fELF")
    );
    for (target_name, directory) in [
        ("windows_x86_64", &windows_directory),
        ("linux_x86_64", &linux_directory),
    ] {
        let symbol_map = fs::read_to_string(directory.join("omega-symbols.tsv")).unwrap();
        let symbol_lines: Vec<&str> = symbol_map.lines().collect();
        assert_eq!(symbol_lines[0], "omega-symbols-v1", "{target_name}");
        assert!(
            symbol_lines.len() >= 3
                && symbol_lines[2..]
                    .iter()
                    .all(|row| row.split('\t').count() == 6)
                && symbol_map.contains("\tmain\t"),
            "unexpected omega-symbols.tsv for {target_name}:\n{symbol_map}"
        );
    }

    // A second build produces byte-for-byte identical macOS bundle outputs.
    let second_build = project::omega(
        root,
        &[
            "build",
            "--target",
            "macos_x86_64",
            "--target",
            "macos_arm64",
            "--build-dir",
            "out-second",
            "build.omg",
        ],
    );
    assert!(
        second_build.status.success(),
        "{}",
        String::from_utf8_lossy(&second_build.stderr)
    );
    for target_name in ["macos_x86_64", "macos_arm64"] {
        for member in ["Contents/Info.plist", "Contents/MacOS/bundle_demo"] {
            assert_eq!(
                fs::read(
                    root.join("out-first")
                        .join(target_name)
                        .join("bundle_demo.app")
                        .join(member)
                )
                .unwrap(),
                fs::read(
                    root.join("out-second")
                        .join(target_name)
                        .join("bundle_demo.app")
                        .join(member)
                )
                .unwrap(),
                "deterministic {target_name} {member}"
            );
        }
    }

    // On a matching macOS host, verify Info.plist with plutil, verify the ad-hoc
    // CodeDirectory identifier with codesign, and confirm native/Psi agreement.
    #[cfg(target_os = "macos")]
    {
        let host_target = if cfg!(target_arch = "x86_64") {
            "macos_x86_64"
        } else {
            "macos_arm64"
        };
        let host_bundle = root
            .join("out-first")
            .join(host_target)
            .join("bundle_demo.app");
        let host_plist = host_bundle.join("Contents/Info.plist");
        let host_executable = host_bundle.join("Contents/MacOS/bundle_demo");

        let plutil = std::process::Command::new("plutil")
            .args(["-lint"])
            .arg(&host_plist)
            .output()
            .expect("run plutil -lint");
        assert!(
            plutil.status.success(),
            "plutil rejected Info.plist: {}",
            String::from_utf8_lossy(&plutil.stderr)
        );

        let codesign = std::process::Command::new("codesign")
            .args(["-dv"])
            .arg(&host_executable)
            .output()
            .expect("run codesign -dv");
        assert!(
            codesign.status.success(),
            "codesign -dv failed: {}",
            String::from_utf8_lossy(&codesign.stderr)
        );
        let codesign_stderr = String::from_utf8_lossy(&codesign.stderr);
        assert!(
            codesign_stderr.contains(&format!("Identifier={identifier}")),
            "codesign did not report authored identifier:\n{codesign_stderr}"
        );

        let native_run = std::process::Command::new(&host_executable)
            .stdin(std::process::Stdio::null())
            .output()
            .expect("execute inner macOS bundle binary");
        assert_eq!(native_run.status.code(), Some(0), "{native_run:?}");
        assert!(native_run.stdout.is_empty());
        assert!(native_run.stderr.is_empty());

        let psi_run = project::omega(root, &["run", "--target", host_target, "build.omg"]);
        assert_eq!(psi_run.status.code(), Some(0), "{psi_run:?}");
        assert!(psi_run.stdout.is_empty());
        let psi_stderr = String::from_utf8_lossy(&psi_run.stderr);
        assert!(
            psi_stderr.is_empty(),
            "unexpected Psi stderr:\n{psi_stderr}"
        );
    }
}

#[test]
fn macos_application_publication_controls_enforce_identifier_and_subsystem_rules() {
    let workspace = TemporaryDirectory::create("macos-app-controls", false).unwrap();

    // 1. Missing identifier rejects macOS GUI builds, while Windows GUI and
    //    terminal-only `--emit-psi` succeed without an identifier.
    let no_id = workspace.path().join("no_id");
    fs::create_dir(&no_id).unwrap();
    stage_application(&no_id, "builder.subsystem = Subsystem::Gui;");

    for macos_target in ["macos_x86_64", "macos_arm64"] {
        let output_directory = format!("out-{macos_target}");
        let refused = project::omega(
            &no_id,
            &[
                "build",
                "--target",
                macos_target,
                "--build-dir",
                &output_directory,
                "build.omg",
            ],
        );
        assert!(
            !refused.status.success(),
            "{macos_target} GUI build without identifier must fail"
        );
        let stderr = String::from_utf8_lossy(&refused.stderr);
        assert!(
            stderr
                .contains("signed macOS GUI image emission requires the retained build identifier"),
            "{macos_target} refusal diagnostic:\n{stderr}"
        );
        assert!(
            !no_id
                .join(&output_directory)
                .join("bundle_demo.app")
                .exists(),
            "failed {macos_target} build must not leave a bundle"
        );
    }

    let windows_build_output = project::omega(
        &no_id,
        &[
            "build",
            "--target",
            "windows_x86_64",
            "--build-dir",
            "out-win",
            "build.omg",
        ],
    );
    assert!(
        windows_build_output.status.success(),
        "Windows GUI without identifier must succeed: {}",
        String::from_utf8_lossy(&windows_build_output.stderr)
    );
    assert!(no_id.join("out-win/bundle_demo.exe").is_file());

    let psi_ok = project::omega(
        &no_id,
        &[
            "--target",
            "macos_x86_64",
            "--emit-psi",
            "terminal.psi",
            "build.omg",
        ],
    );
    assert!(
        psi_ok.status.success(),
        "terminal-only --emit-psi without identifier must succeed: {}",
        String::from_utf8_lossy(&psi_ok.stderr)
    );
    assert!(no_id.join("terminal.psi").is_file());

    // 2. `Subsystem::Unspecified { value: 2 }` cannot acquire GUI meaning.
    let unspec2 = workspace.path().join("unspec2");
    fs::create_dir(&unspec2).unwrap();
    stage_application(
        &unspec2,
        "builder.subsystem = Subsystem::Unspecified { value: 2 };",
    );
    let unspec_ok = project::omega(
        &unspec2,
        &[
            "build",
            "--target",
            "macos_x86_64",
            "--build-dir",
            "out",
            "build.omg",
        ],
    );
    assert!(
        unspec_ok.status.success(),
        "{}",
        String::from_utf8_lossy(&unspec_ok.stderr)
    );
    assert!(!unspec2.join("out/bundle_demo.app").exists());
    assert!(unspec2.join("out/bundle_demo").is_file());

    // 3. Console output on macOS stays flat and honors an explicit identifier.
    let console_id = workspace.path().join("console_id");
    fs::create_dir(&console_id).unwrap();
    stage_application(
        &console_id,
        "builder.subsystem = Subsystem::Console;\n    builder.identifier = \"com.omega.console-only\";",
    );
    let console_ok = project::omega(
        &console_id,
        &[
            "build",
            "--target",
            "macos_x86_64",
            "--build-dir",
            "out",
            "build.omg",
        ],
    );
    assert!(
        console_ok.status.success(),
        "{}",
        String::from_utf8_lossy(&console_ok.stderr)
    );
    assert!(!console_id.join("out/bundle_demo.app").exists());
    let console_bytes = fs::read(console_id.join("out/bundle_demo")).unwrap();
    assert_eq!(
        macho_code_directory_identifier(&console_bytes).as_deref(),
        Some("com.omega.console-only")
    );

    // 4. Invalid authored identifier rejects at Build configuration.
    let bad_id = workspace.path().join("bad_id");
    fs::create_dir(&bad_id).unwrap();
    stage_application(
        &bad_id,
        "builder.subsystem = Subsystem::Gui;\n    builder.identifier = \"com..invalid\";",
    );
    let bad_refused = project::omega(
        &bad_id,
        &[
            "build",
            "--target",
            "macos_x86_64",
            "--build-dir",
            "out",
            "build.omg",
        ],
    );
    assert!(!bad_refused.status.success());
    let bad_stderr = String::from_utf8_lossy(&bad_refused.stderr);
    assert!(
        bad_stderr.contains("not a valid application identifier"),
        "{bad_stderr}"
    );
}
