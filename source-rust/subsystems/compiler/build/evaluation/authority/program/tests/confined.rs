// End-to-end integration tests for `build_program_launch`, re-entering this
// binary as the Linux namespace supervisor with real guest executables and
// scratch filesystems.

const TEST_NAME: &str = "confined";

// This test runs with `harness = false` so `main` can intercept
// `run_worker_if_requested` before `libtest` spawns threads (which would block
// Linux namespace unshare). We parse standard `libtest`/`cargo-nextest` flags
// here so test listing and filtering never trigger host confinement setup.
fn should_run_confined_test() -> bool {
    let mut list_only = false;
    let mut ignored_only = false;
    let mut exact_match = false;
    let mut benches_only = false;
    let mut tests_flag = false;
    let mut filters: Vec<String> = Vec::new();
    let mut skip_filters: Vec<String> = Vec::new();
    let mut positional_only = false;

    let mut arguments = std::env::args().skip(1);
    while let Some(argument) = arguments.next() {
        if positional_only {
            filters.push(argument);
            continue;
        }
        match argument.as_str() {
            "--" => positional_only = true,
            "--list" => list_only = true,
            "--ignored" => ignored_only = true,
            "--exact" => exact_match = true,
            "--bench" => benches_only = true,
            "--test" => tests_flag = true,
            "--skip" => {
                if let Some(pattern) = arguments.next() {
                    skip_filters.push(pattern);
                }
            }
            "--format" | "--color" | "--test-threads" | "--logfile" | "--shuffle-seed" | "-Z" => {
                let _ = arguments.next();
            }
            other if other.starts_with("--skip=") => {
                skip_filters.push(other["--skip=".len()..].to_owned());
            }
            other if other.starts_with('-') => {}
            _ => filters.push(argument),
        }
    }

    let matches_pattern = |pattern: &str| {
        if exact_match {
            TEST_NAME == pattern
        } else {
            TEST_NAME.contains(pattern)
        }
    };
    let excluded_by_bench_mode = benches_only && !tests_flag;
    let selected = !ignored_only
        && !excluded_by_bench_mode
        && (filters.is_empty() || filters.iter().any(|pattern| matches_pattern(pattern)))
        && !skip_filters.iter().any(|pattern| matches_pattern(pattern));

    if list_only {
        if selected {
            println!("{TEST_NAME}: test");
        }
        return false;
    }

    selected
}

fn main() {
    #[cfg(target_os = "linux")]
    build_program_launch::run_worker_if_requested();

    if !should_run_confined_test() {
        return;
    }

    run_confined_test();
}

#[cfg(target_os = "linux")]
fn run_confined_test() {
    use bounded_process::PrivateFilesystemFiles;
    use build_program_launch::{ReviewedProgram, RunStatus};
    use platform_custody::temporary_directory::TemporaryDirectory;
    use std::{process::Command, time::Duration};

    let scratch = TemporaryDirectory::create("program-launch-test", false).unwrap();
    let image = scratch.path().join("reviewed");
    let worker = std::env::current_exe().unwrap();
    build_program_launch::require_host(&worker).unwrap();
    let input = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/guest.c");
    assert!(
        Command::new("cc")
            .args(["-static", "-O2"])
            .arg(input)
            .arg("-o")
            .arg(&image)
            .status()
            .unwrap()
            .success()
    );
    let program = ReviewedProgram::capture(&image).unwrap();
    // The approved image remains bound even after its path is overwritten.
    std::fs::write(image, "changed").unwrap();
    assert!(
        ReviewedProgram::capture(&worker).is_err(),
        "test runner has a dynamic loader"
    );
    let run = |args: &[&[u8]], files, timeout| {
        let args = args.iter().map(|arg| arg.to_vec()).collect::<Vec<_>>();
        program.run(&worker, &args, files, timeout).unwrap()
    };
    let files = PrivateFilesystemFiles {
        initial: [(b"in".to_vec(), b"A".as_slice().into())].into(),
        outputs: vec![b"nested/out".to_vec(), b"absent".to_vec()],
    };
    let timeout = Duration::from_secs(3);
    let observed = run(&[b"probe", b"", b"two words"], files, timeout);
    assert_eq!(observed.status, RunStatus::Exited(17));
    assert_eq!(observed.outputs, [Some(b"B".to_vec()), None]);
    assert_eq!(
        run(&[b"143"], Default::default(), timeout).status,
        RunStatus::Exited(143)
    );
    assert_eq!(
        run(&[b"signal"], Default::default(), timeout).status,
        RunStatus::AbnormalExit
    );
    assert_eq!(
        run(&[b"never"], Default::default(), Duration::from_millis(150)).status,
        RunStatus::TimedOut
    );
    let marker = scratch.path().file_name().unwrap().as_encoded_bytes();
    assert_eq!(
        run(&[b"descendant", marker], Default::default(), timeout).status,
        RunStatus::Exited(19)
    );
    for process in std::fs::read_dir("/proc").unwrap().flatten() {
        if let Ok(argv) = std::fs::read(process.path().join("cmdline")) {
            assert!(
                !argv.split(|&b| b == 0).any(|arg| arg == marker),
                "a detached child survived program return"
            );
        }
    }
    for invalid in [b"a\0b".as_slice(), &[0xff]] {
        assert_eq!(
            run(&[invalid], Default::default(), timeout).status,
            RunStatus::StartFailed
        );
    }
}

#[cfg(windows)]
fn run_confined_test() {
    use bounded_process::PrivateFilesystemFiles;
    use build_program_launch::{ReviewedProgram, RunStatus};
    use platform_custody::temporary_directory::TemporaryDirectory;
    use std::{fs, process::Command, time::Duration};

    let scratch = TemporaryDirectory::create("program-launch-test", false).unwrap();
    let worker = std::env::current_exe().unwrap();
    build_program_launch::require_host(&worker).unwrap();

    let guest_src = scratch.path().join("guest.rs");
    fs::write(
        &guest_src,
        r#"use std::{env, fs, process, thread, time::Duration};
fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 { process::exit(1); }
    match args[1].as_str() {
        "143" => process::exit(143),
        "exit-access-violation" => process::exit(0xC000_0005_u32 as i32),
        "exit-max" => process::exit(u32::MAX as i32),
        "abort" => {
            #[link(name = "kernel32")]
            extern "system" {
                fn RaiseException(code: u32, flags: u32, count: u32, args: *const usize);
            }
            unsafe { RaiseException(0xC000_0005, 1, 0, std::ptr::null()) };
        }
        "null-deref" => unsafe {
            let null = std::hint::black_box(std::ptr::null_mut::<u8>());
            std::ptr::write_volatile(null, 1);
        },
        "fastfail-abort" => process::abort(),
        "never" => loop { thread::sleep(Duration::from_secs(1)); },
        "sleep-child" => {
            thread::sleep(Duration::from_millis(300));
            if let Some(path) = args.get(2) {
                let _ = fs::write(path, "survived");
            }
            process::exit(0);
        }
        "descendant" => {
            let exe = env::current_exe().unwrap();
            let marker = args.get(2).cloned().unwrap_or_default();
            let _child = process::Command::new(exe)
                .args(["sleep-child", &marker])
                .spawn()
                .unwrap();
            process::exit(19);
        }
        "probe" => {
            if args.len() != 4 || args[2] != "" || args[3] != "two words" {
                process::exit(2);
            }
            if env::vars_os().next().is_some() {
                process::exit(3);
            }
            if fs::read("in").ok().as_deref() != Some(b"A") {
                process::exit(5);
            }
            if fs::write("in", b"Z").is_ok() {
                process::exit(6);
            }
            if fs::write("nested/out", b"B").is_err() {
                process::exit(7);
            }
            process::exit(17);
        }
        _ => process::exit(9),
    }
}
"#,
    )
    .unwrap();
    let image = scratch.path().join("reviewed.exe");
    let rustc = std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
    let compiled = Command::new(rustc)
        .args(["-O", "-o"])
        .arg(&image)
        .arg(&guest_src)
        .status()
        .unwrap();
    assert!(compiled.success(), "failed to compile Windows test guest");

    let program = ReviewedProgram::capture(&image).unwrap();
    // Overwriting the original path after grant creation must not alter execution.
    fs::write(&image, b"not a PE image").unwrap();
    assert!(
        ReviewedProgram::capture(&image).is_err(),
        "non-PE replacement must be rejected"
    );

    let run = |args: &[&[u8]], files, timeout| {
        let args = args.iter().map(|arg| arg.to_vec()).collect::<Vec<_>>();
        program.run(&worker, &args, files, timeout).unwrap()
    };
    let files = PrivateFilesystemFiles {
        initial: [(b"in".to_vec(), b"A".as_slice().into())].into(),
        outputs: vec![b"nested/out".to_vec(), b"absent".to_vec()],
    };
    let timeout = Duration::from_secs(15);
    let observed = run(&[b"probe", b"", b"two words"], files, timeout);
    assert_eq!(observed.status, RunStatus::Exited(17));
    assert_eq!(observed.outputs, [Some(b"B".to_vec()), None]);
    assert_eq!(
        run(&[b"143"], Default::default(), timeout).status,
        RunStatus::Exited(143)
    );
    assert_eq!(
        run(&[b"exit-access-violation"], Default::default(), timeout).status,
        RunStatus::Exited(0xC000_0005)
    );
    assert_eq!(
        run(&[b"exit-max"], Default::default(), timeout).status,
        RunStatus::Exited(u32::MAX)
    );
    assert_eq!(
        run(&[b"abort"], Default::default(), timeout).status,
        RunStatus::AbnormalExit
    );
    assert_eq!(
        run(&[b"null-deref"], Default::default(), timeout).status,
        RunStatus::AbnormalExit
    );
    assert_eq!(
        run(&[b"fastfail-abort"], Default::default(), timeout).status,
        RunStatus::AbnormalExit
    );
    assert_eq!(
        run(&[b"never"], Default::default(), Duration::from_millis(150)).status,
        RunStatus::TimedOut
    );

    // Detached descendant must be terminated with the Job Object when primary exits.
    let survivor_marker = scratch.path().join("survivor.txt");
    let marker_argument = survivor_marker.to_str().unwrap().as_bytes();
    assert_eq!(
        run(
            &[b"descendant", marker_argument],
            Default::default(),
            timeout
        )
        .status,
        RunStatus::Exited(19)
    );
    std::thread::sleep(Duration::from_millis(450));
    assert!(
        !survivor_marker.exists(),
        "a detached child survived program return"
    );

    for invalid in [b"a\0b".as_slice(), &[0xff]] {
        assert_eq!(
            run(&[invalid], Default::default(), timeout).status,
            RunStatus::StartFailed
        );
    }
}

#[cfg(not(any(target_os = "linux", windows)))]
fn run_confined_test() {
    use build_program_launch::ReviewedProgram;
    assert!(ReviewedProgram::capture(&std::env::current_exe().unwrap()).is_err());
}
