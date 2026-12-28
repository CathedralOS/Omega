// Deterministic compile-time scaling regression suite covering synthetic machines,
// large enum match arms, wide mutable structs, and deep guarded CFGs across
// Stages 00-07 and `psi-to-code` via `omega build --timings`.

use std::collections::BTreeMap;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

const BUILD_SOURCE: &str = r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "scale_cliff_probe" };
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
}
"#;

fn generate_machines(machine_count: usize) -> String {
    let mut source = String::new();
    for index in 0..machine_count {
        let body = if index + 1 < machine_count {
            format!("step_{}(value ^ {}u64)", index + 1, index + 1)
        } else {
            String::from("value ^ 7u64")
        };
        source.push_str(&format!(
            "machine step_{index}(value: u64) -> u64 {{ {body} }}\n"
        ));
    }
    source.push_str("machine main() { _ = step_0(1u64); }\n");
    source
}

fn generate_match_arms(arm_count: usize) -> String {
    let mut source = String::from("data Tag [copy] {\n");
    for index in 0..arm_count {
        source.push_str(&format!("    case V{index}(payload: u64);\n"));
    }
    source.push_str("}\nmachine dispatch(tag: Tag) -> u64 {\n    transition tag {\n");
    for index in 0..arm_count {
        source.push_str(&format!(
            "        Tag::V{index} {{ payload }} -> payload ^ {}u64,\n",
            index + 1
        ));
    }
    source.push_str("    }\n}\nmachine main() {\n");
    source.push_str("    let first: u64 = dispatch(Tag::V0 { payload: 10u64 });\n");
    source.push_str(&format!(
        "    _ = dispatch(Tag::V{} {{ payload: first }});\n}}\n",
        arm_count - 1
    ));
    source
}

fn generate_struct_fields(field_count: usize) -> String {
    let mut source = String::from("data Wide [copy] {\n");
    for index in 0..field_count {
        source.push_str(&format!("    field_{index}: u64;\n"));
    }
    source.push_str("}\nmachine touch(record: @mutable Wide) -> u64 {\n");
    for index in 0..field_count {
        source.push_str(&format!("    record.field_{index} = {}u64;\n", index + 1));
    }
    source.push_str("    mutable accumulator: u64 = 0u64;\n");
    for index in 0..field_count {
        source.push_str(&format!(
            "    accumulator = accumulator ^ record.field_{index};\n"
        ));
    }
    source.push_str("    accumulator\n}\nmachine main() {\n");
    source.push_str("    mutable record: Wide;\n    _ = touch(@mutable record);\n}\n");
    source
}

fn generate_deep_guarded_control_flow(branch_count: usize) -> String {
    let mut source =
        String::from("machine branch_chain(initial: u64) -> u64 requires initial <= 1000u64 {\n");
    source.push_str("    stage_0(initial)\n");
    for index in 0..branch_count {
        let next_state = if index + 1 < branch_count {
            format!("stage_{}", index + 1)
        } else {
            String::from("finish")
        };
        source.push_str(&format!(
            "    machine stage_{index}(accumulator: u64) -> u64 requires accumulator <= {}u64 {{\n",
            1000 + index
        ));
        source.push_str("        transition accumulator < 500u64 {\n");
        source.push_str(&format!(
            "            true -> {next_state}(accumulator + 1u64),\n"
        ));
        source.push_str(&format!(
            "            false -> {next_state}(accumulator),\n"
        ));
        source.push_str("        }\n    }\n");
    }
    source.push_str(&format!(
        "    machine finish(accumulator: u64) -> u64 requires accumulator <= {}u64 {{ accumulator }}\n",
        1000 + branch_count
    ));
    source.push_str("}\nmachine main() { _ = branch_chain(42u64); }\n");
    source
}

struct BuildMeasurement {
    wall: Duration,
    stages_us: BTreeMap<String, u64>,
}

fn compile_synthetic(label: &str, main_source: &str) -> BuildMeasurement {
    let unique = format!(
        "omega_scale_cliff_{label}_{}_{}",
        std::process::id(),
        SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system clock")
            .as_nanos()
    );
    let scratch = std::env::temp_dir().join(unique);
    let cache_directory = scratch.join("cache");
    let build_directory = scratch.join("build");
    std::fs::create_dir_all(&cache_directory).expect("create temp cache dir");
    std::fs::create_dir_all(&build_directory).expect("create temp build dir");
    std::fs::write(scratch.join("build.omg"), BUILD_SOURCE).expect("write build.omg");
    std::fs::write(scratch.join("main.omg"), main_source).expect("write main.omg");

    let started = Instant::now();
    let output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .args([
            "build",
            "--timings",
            "--target",
            "linux_x86_64",
            "--build-dir",
        ])
        .arg(&build_directory)
        .arg(scratch.join("build.omg"))
        .env("OMEGA_CACHE_DIR", &cache_directory)
        .stdin(Stdio::null())
        .output()
        .expect("launch omega build");
    let wall = started.elapsed();

    let _ = std::fs::remove_dir_all(&scratch);

    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.success(),
        "{label} failed (exit {:?}):\n{stderr}",
        output.status.code()
    );

    let mut stages_us = BTreeMap::new();
    for line in stderr.lines() {
        let Some((ms_part, rest)) = line.split_once(" ms  ") else {
            continue;
        };
        let Ok(elapsed_ms) = ms_part.trim().parse::<f64>() else {
            continue;
        };
        let Some((scope, after_scope)) = rest.split_once(" / ") else {
            continue;
        };
        let stage = after_scope
            .split_once("  [n=")
            .map_or(after_scope, |(name, _)| name);
        let key = format!("{}|{}", scope.trim(), stage.trim());
        *stages_us.entry(key).or_insert(0) += (elapsed_ms * 1000.0).round() as u64;
    }
    assert!(
        stages_us
            .keys()
            .any(|key| key.starts_with("Product (source)|Product/judge")),
        "{label}: missing Stage 06 Product/judge timing in --timings output:\n{stderr}"
    );
    assert!(
        stages_us
            .keys()
            .any(|key| key.starts_with("Product (linux_x86_64)|Native/emit")),
        "{label}: missing psi-to-code Native/emit timing in --timings output:\n{stderr}"
    );
    BuildMeasurement { wall, stages_us }
}

#[test]
fn synthetic_machines_match_arms_structs_and_deep_cfg_compile_without_scaling_cliffs() {
    for machine_count in [50usize, 100, 200, 400] {
        let measurement = compile_synthetic(
            &format!("machines_{machine_count}"),
            &generate_machines(machine_count),
        );
        assert!(
            measurement.wall < Duration::from_secs(30),
            "machines_{machine_count} exceeded scaling ceiling: {:?}",
            measurement.wall
        );
    }

    for arm_count in [50usize, 100, 200] {
        let measurement = compile_synthetic(
            &format!("match_arms_{arm_count}"),
            &generate_match_arms(arm_count),
        );
        // Before the Stage 06 `SharedKnowledgeIndex` + `Known` inactive-implication
        // fix, `match_arms_200` hit an O(N^3) cliff (~5-6 s CPU, ~670 MB RSS).
        assert!(
            measurement.wall < Duration::from_secs(15),
            "match_arms_{arm_count} exceeded scaling ceiling: {:?} (stages: {:?})",
            measurement.wall,
            measurement.stages_us
        );
    }

    for field_count in [50usize, 100, 200] {
        let measurement = compile_synthetic(
            &format!("struct_fields_{field_count}"),
            &generate_struct_fields(field_count),
        );
        assert!(
            measurement.wall < Duration::from_secs(30),
            "struct_fields_{field_count} exceeded scaling ceiling: {:?}",
            measurement.wall
        );
    }

    let deep_control_flow =
        compile_synthetic("deep_cfg_64", &generate_deep_guarded_control_flow(64));
    assert!(
        deep_control_flow.wall < Duration::from_secs(30),
        "deep_cfg_64 exceeded scaling ceiling: {:?}",
        deep_control_flow.wall
    );
}
