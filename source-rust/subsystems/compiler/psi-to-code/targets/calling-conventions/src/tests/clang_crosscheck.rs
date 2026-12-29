// We cross-check `evaluate_call_plan` byte-for-byte against clang's `-stop-after=finalize-isel` MIR across hosted targets (`#[ignore]`; run manually via `mbx test -p calling-conventions --lib clang_crosscheck -- --ignored --nocapture`, with optional `OMEGA_CLANG`).

mod clang_mir;
mod signatures;

use crate::structural_shapes::classify_scalar_leaves;
use crate::{
    CallPlan, CallSignature, CallingPolicy, IndirectPointerLocation, MachineRegister, ValueClass,
    ValueLocation, ValueShape, evaluate_call_plan,
};
use clang_mir::{Placements, SortedMap, caller_bodies, clang_placements};
use signatures::{GeneratedSignature, GeneratedValue, c_source, generated_signatures};
use std::process::Command;

/// Fixed so every run compares the same signatures.
const SEED: u64 = 0x4f6d_6567_6141_4249;
const SIGNATURE_COUNT: usize = 1440;

struct HostedTarget {
    name: &'static str,
    clang_triple: &'static str,
    native: fn() -> target::NativeTarget,
}

const TARGETS: [HostedTarget; 6] = [
    HostedTarget {
        name: "linux_arm64",
        clang_triple: "aarch64-linux-gnu",
        native: target::NativeTarget::linux_arm64,
    },
    HostedTarget {
        name: "macos_arm64",
        clang_triple: "arm64-apple-macos",
        native: target::NativeTarget::macos_arm64,
    },
    HostedTarget {
        name: "linux_x86_64",
        clang_triple: "x86_64-linux-gnu",
        native: target::NativeTarget::linux_x64,
    },
    HostedTarget {
        name: "macos_x86_64",
        clang_triple: "x86_64-apple-macos",
        native: target::NativeTarget::macos_x64,
    },
    HostedTarget {
        name: "windows_x86_64",
        clang_triple: "x86_64-pc-windows-msvc",
        native: target::NativeTarget::windows_x64,
    },
    HostedTarget {
        name: "windows_arm64",
        clang_triple: "aarch64-pc-windows-msvc",
        native: target::NativeTarget::windows_arm64,
    },
];

#[test]
#[ignore = "needs clang; run it on a LAN VM with --ignored"]
fn clang_crosscheck() {
    let started = std::time::Instant::now();
    let clang = std::env::var("OMEGA_CLANG").unwrap_or_else(|_| "clang".to_string());
    if !Command::new(&clang)
        .arg("--version")
        .output()
        .is_ok_and(|output| output.status.success())
    {
        println!(
            "clang cross-check skipped: `{clang}` did not run; install clang or set OMEGA_CLANG"
        );
        return;
    }
    let signatures = generated_signatures(SEED, SIGNATURE_COUNT);
    let mir = clang_mir_by_target(&clang, &signatures);

    let mut failures = Vec::new();
    for target in &TARGETS {
        let report = compare_target(
            target,
            &signatures,
            mir.get(&target.name)
                .expect("every hosted target produced MIR"),
        );
        println!(
            "{}: {} signatures, {} agree, {} unexplained, {} refused by Omega, {} unreadable clang output",
            target.name,
            signatures.len(),
            report.agree,
            report.unexplained.len(),
            report.refused,
            report.harness.len(),
        );
        for text in report.unexplained.iter().chain(&report.harness) {
            failures.push(format!("{}: {text}", target.name));
        }
    }
    println!("clang cross-check took {:.1?}", started.elapsed());
    if !failures.is_empty() {
        for failure in &failures {
            println!("WOULD BLOCK: {failure}");
        }
        panic!(
            "{} clang cross-check failures (listed above)",
            failures.len()
        );
    }
}

/// Lowers the generated callers with clang for every target at once.
fn clang_mir_by_target(
    clang: &str,
    signatures: &[GeneratedSignature],
) -> SortedMap<&'static str, String> {
    let dir = std::env::temp_dir().join(format!("omega-clang-crosscheck-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let source = dir.join("signatures.c");
    std::fs::write(&source, c_source(signatures)).unwrap();
    let children: Vec<_> = TARGETS
        .iter()
        .map(|target| {
            let output = dir.join(format!("{}.mir", target.name));
            let child = Command::new(clang)
                .arg(format!("--target={}", target.clang_triple))
                .args(["-O0", "-ffreestanding", "-fno-stack-protector", "-S"])
                .args(["-mllvm", "-stop-after=finalize-isel"])
                .arg(&source)
                .arg("-o")
                .arg(&output)
                .spawn()
                .unwrap_or_else(|error| panic!("start clang: {error}"));
            (target.name, output, child)
        })
        .collect();
    let mir = children
        .into_iter()
        .map(|(name, output, mut child)| {
            let status = child.wait().unwrap();
            assert!(status.success(), "clang failed for {name}: {status}");
            (name, std::fs::read_to_string(output).unwrap())
        })
        .collect();
    let _ = std::fs::remove_dir_all(&dir);
    mir
}

#[derive(Default)]
struct TargetReport {
    agree: usize,
    refused: usize,
    unexplained: Vec<String>,
    harness: Vec<String>,
}

fn compare_target(
    target: &HostedTarget,
    signatures: &[GeneratedSignature],
    mir: &str,
) -> TargetReport {
    let policy = CallingPolicy::native_for_target((target.native)());
    let bodies = caller_bodies(mir);
    let mut report = TargetReport::default();
    for (k, signature) in signatures.iter().enumerate() {
        let Some(plan) = omega_plan(policy, signature) else {
            // A refused signature is safe: Omega rejects the binding.
            report.refused += 1;
            continue;
        };
        let Some(body) = bodies.get(&k) else {
            report
                .harness
                .push(format!("signature {k}: clang emitted no caller c{k}"));
            continue;
        };
        let clang = match clang_placements(k, body, signature.parameters.len()) {
            Ok(placements) => placements,
            Err(failure) => {
                report.harness.push(format!(
                    "signature {k}: unreadable clang output: {}",
                    failure.0
                ));
                continue;
            }
        };
        let omega = omega_placements(&plan);
        let rows = compared_rows(signature, &plan, &clang, &omega);
        if rows.iter().all(|row| !row.differs) {
            report.agree += 1;
            continue;
        }
        report.unexplained.push(mismatch_text(k, signature, &rows));
    }
    report
}

fn omega_plan(policy: CallingPolicy, signature: &GeneratedSignature) -> Option<CallPlan> {
    let shape = |value: &GeneratedValue| -> Option<ValueShape> {
        let alignment = u16::try_from(value.alignment).ok()?;
        if !value.record {
            let (_, size, is_float) = value.leaves[0];
            return Some(if is_float {
                ValueShape::float(u16::try_from(size).ok()?)
            } else {
                ValueShape::integer(size, alignment)
            });
        }
        let referent = ValueShape::integer(value.byte_size, alignment);
        let class = classify_scalar_leaves(&value.leaves, referent, policy).ok()?;
        Some(ValueShape { class, ..referent })
    };
    let parameters = signature
        .parameters
        .iter()
        .map(shape)
        .collect::<Option<_>>()?;
    let result = match &signature.result {
        Some(result) => Some(shape(result)?),
        None => None,
    };
    evaluate_call_plan(policy, &CallSignature { parameters, result }).ok()
}

fn register_name(register: MachineRegister) -> String {
    match register {
        MachineRegister::X86Xmm(index) => format!("xmm{index}"),
        MachineRegister::Aarch64X(index) => format!("x{index}"),
        MachineRegister::Aarch64V(index) => format!("v{index}"),
        other @ MachineRegister::X86Rax
        | other @ MachineRegister::X86Rcx
        | other @ MachineRegister::X86Rdx
        | other @ MachineRegister::X86Rbx
        | other @ MachineRegister::X86Rsp
        | other @ MachineRegister::X86Rbp
        | other @ MachineRegister::X86Rsi
        | other @ MachineRegister::X86Rdi
        | other @ MachineRegister::X86R8
        | other @ MachineRegister::X86R9
        | other @ MachineRegister::X86R10
        | other @ MachineRegister::X86R11
        | other @ MachineRegister::X86R12
        | other @ MachineRegister::X86R13
        | other @ MachineRegister::X86R14
        | other @ MachineRegister::X86R15
        | other @ MachineRegister::Alpha(_)
        | other @ MachineRegister::RiscvX(_)
        | other @ MachineRegister::RiscvF(_) => format!("{other:?}")
            .trim_start_matches("X86")
            .to_lowercase(),
    }
}

/// Byte placements in the same spelling `clang_mir` uses.
fn omega_placements(plan: &CallPlan) -> Placements {
    let bytes = |locations: &[ValueLocation]| {
        let mut map = SortedMap::new();
        for location in locations {
            match *location {
                ValueLocation::Register {
                    register,
                    value_byte_offset,
                    byte_size,
                } => {
                    for byte_offset in value_byte_offset..value_byte_offset + byte_size {
                        let at = format!(
                            "reg:{}@{}",
                            register_name(register),
                            byte_offset - value_byte_offset
                        );
                        map.insert(byte_offset, at);
                    }
                }
                ValueLocation::Stack {
                    stack_byte_offset,
                    value_byte_offset,
                    byte_size,
                    ..
                } => {
                    for byte_offset in value_byte_offset..value_byte_offset + byte_size {
                        map.insert(
                            byte_offset,
                            format!("sp+{}", stack_byte_offset + byte_offset - value_byte_offset),
                        );
                    }
                }
                ValueLocation::Indirect {
                    pointer, byte_size, ..
                } => {
                    let pointer = match pointer {
                        IndirectPointerLocation::Register(register) => {
                            format!("reg:{}", register_name(register))
                        }
                        IndirectPointerLocation::Stack {
                            stack_byte_offset, ..
                        } => {
                            format!("sp+{stack_byte_offset}")
                        }
                    };
                    for byte_offset in 0..byte_size {
                        map.insert(byte_offset, format!("ind({pointer})@{byte_offset}"));
                    }
                }
            }
        }
        map
    };
    Placements {
        parameters: plan
            .parameters
            .iter()
            .map(|parameter| bytes(&parameter.locations))
            .collect(),
        result: plan
            .result
            .as_ref()
            .map(|result| bytes(&result.locations))
            .unwrap_or_default(),
    }
}

/// One parameter or the result, with where its first byte goes on each side.
struct Row<'a> {
    name: String,
    value: &'a GeneratedValue,
    class: Option<ValueClass>,
    first_difference: Option<(u32, String, String)>,
    differs: bool,
}

/// An indirect copy's temporary offset is the caller's choice, so compare
/// only where the pointer travels.
fn comparable(location: &str) -> &str {
    if location.starts_with("ind(") {
        location.split(")@").next().unwrap_or(location)
    } else {
        location
    }
}

fn compared_rows<'a>(
    signature: &'a GeneratedSignature,
    plan: &CallPlan,
    clang: &Placements,
    omega: &Placements,
) -> Vec<Row<'a>> {
    let none = "<none>".to_string();
    let row = |name: String,
               value: &'a GeneratedValue,
               class,
               clang: &SortedMap<u32, String>,
               omega: &SortedMap<u32, String>| {
        let first_difference = value.value_bytes().find_map(|byte_offset| {
            let (c, w) = (
                clang.get(&byte_offset).unwrap_or(&none),
                omega.get(&byte_offset).unwrap_or(&none),
            );
            (comparable(c) != comparable(w)).then(|| (byte_offset, c.clone(), w.clone()))
        });
        Row {
            name,
            value,
            class,
            differs: first_difference.is_some(),
            first_difference,
        }
    };
    let mut rows: Vec<_> = signature
        .parameters
        .iter()
        .enumerate()
        .map(|(i, value)| {
            row(
                format!("p{i}"),
                value,
                Some(plan.parameters[i].shape.class),
                &clang.parameters[i],
                &omega.parameters[i],
            )
        })
        .collect();
    if let Some(result) = &signature.result {
        rows.push(row(
            "result".to_string(),
            result,
            None,
            &clang.result,
            &omega.result,
        ));
    }
    rows
}

fn mismatch_text(k: usize, signature: &GeneratedSignature, rows: &[Row<'_>]) -> String {
    let mut text = format!(
        "signature {k} {} disagrees with clang",
        signature.describe()
    );
    for row in rows {
        if let Some((byte, clang, omega)) = &row.first_difference {
            text.push_str(&format!(
                "\n    {} {} {:?}: byte {byte} clang={clang} omega={omega}",
                row.name,
                row.value.describe(),
                row.class
            ));
        }
    }
    text
}
