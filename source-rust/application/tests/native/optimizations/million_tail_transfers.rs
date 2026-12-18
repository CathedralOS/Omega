use super::{OptimizationProfile, TargetProfile, TemporaryDirectory, composable_full_opt_rules};
use std::fmt::Write;
use std::process::{Command, Stdio};

const PROGRAM_PRELUDE: &str = include_str!("../../fixtures/tail_transfers/run/million/support.omg");
const BUILD: &str = include_str!("../../fixtures/tail_transfers/run/million/build.omg");
const TRANSFERS: u64 = 1_000_000;

#[test]
fn million_self_transfers() {
    verify_transfers(&["repeat"]);
}

#[test]
fn million_mutual_transfers() {
    verify_transfers(&["first", "second", "third"]);
}

fn program(states: &[&str]) -> String {
    let mut source = format!(
        "{PROGRAM_PRELUDE}\n\
        data Payload [copy] {{
            tag: u64;
            words: [u64; 16];
            total: u64;
        }}\n"
    );
    for (index, state) in states.iter().enumerate() {
        let next = states[(index + 1) % states.len()];
        let weight = index + 1;
        let cell = index % 2;
        writeln!(
            source,
            r#"
machine {state}(remaining: u64, payload: Payload, window: @mutable [u64], sum: f64)
    requires window.length == 2
    reaches |process_authority|::StandardOutput
    terminates by remaining
{{
    transition remaining == 0 {{
        true -> {{
            emit_hex_u64(payload.tag);
            emit_hex_u64(payload.total);
            emit_hex_u64(bits_f64_to_u64(sum));
            emit_hex_u64({weight}u64);
            emit_words(payload.words);
        }},
        false -> {{
            mutable updated: Payload = payload;
            let slot: u64 = remaining & 15u64;
            updated.words[slot] = wrap_add_u64(payload.words[slot], {weight}u64);
            updated.total = wrap_add_u64(payload.total, remaining);
            window[{cell}] = wrap_add_u64(window[{cell}], {weight}u64);
            {next}(remaining - 1, updated, window, sum + {weight}.25f64)
        }}
    }}
}}"#
        )
        .unwrap();
    }
    source.push_str(
        "machine emit_words(words: [u64; 16]) reaches |process_authority|::StandardOutput {\n",
    );
    for slot in 0..16 {
        writeln!(source, "    emit_hex_u64(words[{slot}]);").unwrap();
    }
    writeln!(
        source,
        r#"}}
public machine main() reaches |process_authority|::StandardOutput {{
    mutable storage: [u64; 4] = [71, 0, 0, 97];
    let initial: Payload = Payload {{
        tag: 0xfedcba9876543210u64,
        words: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
        total: 0
    }};
    {}({TRANSFERS}u64, initial, @mutable storage[1..3], -0.5f64);
    emit_hex_u64(storage[0]);
    emit_hex_u64(storage[1]);
    emit_hex_u64(storage[2]);
    emit_hex_u64(storage[3]);
}}"#,
        states[0]
    )
    .unwrap();
    source
}

fn expected_output(state_count: u64) -> String {
    let mut words = std::array::from_fn::<_, 16, _>(|index| index as u64);
    let mut storage = [71u64, 0, 0, 97];
    let mut sum = -0.5f64;
    for step in 0..TRANSFERS {
        let state = step % state_count;
        let weight = state + 1;
        words[((TRANSFERS - step) % 16) as usize] += weight;
        storage[1 + (state % 2) as usize] += weight;
        sum += weight as f64 + 0.25;
    }
    let mut expected = String::from("fedcba9876543210");
    for value in [
        TRANSFERS * (TRANSFERS + 1) / 2,
        sum.to_bits(),
        TRANSFERS % state_count + 1,
    ]
    .into_iter()
    .chain(words)
    .chain(storage)
    {
        write!(expected, "{value:016x}").unwrap();
    }
    expected
}

fn verify_transfers(states: &[&str]) {
    let scratch = TemporaryDirectory::create("million-transfers", false).unwrap();
    let root = scratch.path();
    std::fs::write(root.join("main.omg"), program(states)).unwrap();
    let build_path = root.join("build.omg");
    std::fs::write(&build_path, BUILD).unwrap();
    let omega = || {
        let mut command = Command::new(env!("CARGO_BIN_EXE_omega"));
        command.env(
            "OMEGA_LIBRARY_ROOT",
            std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../source/library"),
        );
        command.current_dir(root).stdin(Stdio::null());
        command
    };
    // Separate guest streams from compiler diagnostics.
    let psi = omega()
        .args(["run", "--outputs", "observed", "build.omg"])
        .output()
        .unwrap();
    assert_eq!(psi.status.code(), Some(0), "{psi:?}");
    let observed = root.join("observed");
    assert_eq!(
        std::fs::read(observed.join("termination.tsv")).unwrap(),
        b"psi\treturn\n"
    );
    let stdout = std::fs::read(observed.join("stdout")).unwrap();
    let stderr = std::fs::read(observed.join("stderr")).unwrap();
    let expected = expected_output(states.len() as u64);
    assert_eq!(stdout, expected.as_bytes());
    assert!(stderr.is_empty(), "{stderr:?}");

    // Selected lowering and pre-allocation cannot be selected together.
    use OptimizationProfile::{FullPipeline, PreAllocationSlice, SelectedIncomingSlice};
    for (mode, profile) in [
        ("no-opt", FullPipeline),
        ("full", FullPipeline),
        ("incoming", SelectedIncomingSlice),
        ("preallocation", PreAllocationSlice),
    ] {
        let mut plan = BUILD.trim_end().strip_suffix('}').unwrap().to_owned();
        for rule in composable_full_opt_rules(TargetProfile::host(), profile) {
            writeln!(
                plan,
                "    Optimizations::enable(@mutable builder.optimizations, Optimization::{});",
                rule.build_case_name()
            )
            .unwrap();
        }
        plan.push_str("}\n");
        std::fs::write(&build_path, plan).unwrap();
        let mut command = omega();
        command.args(["build", "--every-validator"]);
        if mode == "no-opt" {
            command.arg("--no-opt");
        }
        let build = command
            .args(["--build-dir", mode, "--report-file", "report", "build.omg"])
            .output()
            .unwrap();
        assert!(build.status.success(), "{mode}: {build:?}");
        let report = std::fs::read_to_string(root.join("report")).unwrap();
        let executable = report
            .lines()
            .find_map(|line| line.strip_prefix("published native output to "))
            .unwrap_or_else(|| panic!("{mode}: {report}"));
        // Even a single 16-byte slot retained per transfer exceeds this 8 MiB limit.
        let native = Command::new("prlimit")
            .args(["--stack=8388608", "--", executable])
            .current_dir(root)
            .stdin(Stdio::null())
            .output()
            .unwrap();
        assert_eq!(native.status.code(), Some(0), "{mode}: {native:?}");
        assert_eq!(native.stdout, expected.as_bytes(), "{mode}");
        assert!(native.stderr.is_empty(), "{mode}: {native:?}");
        assert_eq!(native.stdout, stdout, "{mode}");
        assert_eq!(native.stderr, stderr, "{mode}");
    }
}
