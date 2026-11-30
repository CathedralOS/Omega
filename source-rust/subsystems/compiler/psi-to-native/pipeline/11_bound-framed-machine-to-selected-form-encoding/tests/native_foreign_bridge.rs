//! Execute emitted adapters against the host C compiler's actual ABI.
//! The retained-pointer provider is the same independently authored C fixture
//! used by the language fact; this test establishes only physical transport.

use std::{fmt::Write, path::PathBuf, process::Command};

use calling_conventions::{
    CallSignature, CallingPolicy, ValueShape, evaluate_ordinary_boundary_entry_plan,
};
use entry_planning::test_support::native_foreign_bridge::{
    NativeForeignBridgeError, NativeForeignBridgeRequest, plan_native_foreign_bridge,
};
use native_encoding::test_support::{NativeForeignBridge, encode_native_foreign_bridge};
use semantic_vocabulary::{IeeeFloatFormat, IntegerSign, IntegerType, ScalarType};
use target::{Architecture, NativeTarget, ObjectFormat};

fn emit_native_foreign_bridge(
    request: NativeForeignBridgeRequest,
) -> Result<NativeForeignBridge<entry_planning::PhysicalRecipeOrigin>, NativeForeignBridgeError> {
    plan_native_foreign_bridge(request).and_then(encode_native_foreign_bridge)
}

fn append_bridge(
    assembly: &mut String,
    target: NativeTarget,
    symbol: &str,
    parameters: Vec<ValueShape>,
    result: Option<ValueShape>,
    scalar_parameters: Vec<Option<ScalarType>>,
) {
    let bridge = emit_native_foreign_bridge(NativeForeignBridgeRequest {
        target,
        scalar_parameters,
        foreign: evaluate_ordinary_boundary_entry_plan(
            CallingPolicy::native_for_target(target),
            &CallSignature { parameters, result },
        )
        .expect("host C calling plan"),
    })
    .expect("physical C adapter");
    append_encoded_call(
        assembly,
        target,
        symbol,
        bridge.bytes(),
        bridge.call_field_offset(),
    );
}

fn append_encoded_call(
    assembly: &mut String,
    target: NativeTarget,
    symbol: &str,
    bytes: &[u8],
    call_field: usize,
) {
    let prefix = if target.object_format == ObjectFormat::MachO {
        "_"
    } else {
        ""
    };
    writeln!(
        assembly,
        ".p2align 4\n.globl {prefix}bridge_{symbol}\n{prefix}bridge_{symbol}:"
    )
    .unwrap();
    // Keep the unresolved ordinary call with the assembler's real relocation.
    // All other instructions are the bytes emitted by the production encoder.
    let (call_start, call_size, mnemonic) = match target.architecture {
        Architecture::X86_64 => (call_field - 1, 5, "call"),
        Architecture::Aarch64 => (call_field, 4, "bl"),
    };
    for part in [&bytes[..call_start], &bytes[call_start + call_size..]]
        .iter()
        .enumerate()
    {
        if part.0 == 1 {
            writeln!(assembly, "{mnemonic} {prefix}{symbol}").unwrap();
        }
        for chunk in part.1.chunks(16) {
            let bytes = chunk
                .iter()
                .map(|byte| format!("0x{byte:02x}"))
                .collect::<Vec<_>>()
                .join(",");
            writeln!(assembly, ".byte {bytes}").unwrap();
        }
    }
}

#[test]
fn actual_c_retention_stack_float_and_record_calls() {
    let target = NativeTarget::host();
    let word = ValueShape::integer(8, 8);
    let pointer = ValueShape::borrowed_reference(8, 8);
    let mut assembly = String::from(".text\n");
    let unsigned = |bits| {
        Some(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, bits).unwrap(),
        ))
    };
    let signed = |bits| {
        Some(ScalarType::Integer(
            IntegerType::new(IntegerSign::Signed, bits).unwrap(),
        ))
    };
    for (symbol, parameters, result, scalars) in [
        ("retention_acquire", vec![], Some(word), vec![]),
        (
            "retention_register",
            vec![word, pointer],
            Some(word),
            vec![None, None],
        ),
        (
            "retention_complete",
            vec![word, pointer],
            Some(word),
            vec![None, None],
        ),
        ("retention_release", vec![word], None, vec![None]),
        (
            "stack_words",
            vec![word; 12],
            Some(word),
            vec![unsigned(64); 12],
        ),
        (
            "stack_floats",
            vec![ValueShape::float(8); 10],
            Some(ValueShape::float(8)),
            vec![Some(ScalarType::IeeeFloat(IeeeFloatFormat::Binary64)); 10],
        ),
        (
            "small_record",
            vec![ValueShape::integer(16, 8), word],
            Some(ValueShape::integer(16, 8)),
            vec![None, unsigned(64)],
        ),
        (
            "large_record",
            vec![ValueShape::integer(24, 8), word],
            Some(ValueShape::integer(24, 8)),
            vec![None, unsigned(64)],
        ),
        (
            "narrow_scalars_and_records",
            vec![
                ValueShape::integer(1, 1),
                ValueShape::integer(2, 2),
                ValueShape::integer(1, 1),
                ValueShape::integer(2, 2),
                ValueShape::integer(1, 1),
                ValueShape::integer(2, 2),
            ],
            Some(word),
            vec![signed(8), signed(16), None, None, unsigned(8), unsigned(16)],
        ),
    ] {
        append_bridge(&mut assembly, target, symbol, parameters, result, scalars);
    }
    if target.object_format == ObjectFormat::Elf {
        assembly.push_str(".section .note.GNU-stack,\"\",@progbits\n");
    }
    let has_retained = target == NativeTarget::linux_x64() || target == NativeTarget::windows_x64();
    if has_retained {
        let bridge = entry_planning::test_support::retained_call::plan_returning_job_bridge(
            &NativeForeignBridgeRequest {
                target,
                foreign: evaluate_ordinary_boundary_entry_plan(
                    CallingPolicy::native_for_target(target),
                    &CallSignature {
                        parameters: vec![word],
                        result: Some(word),
                    },
                )
                .unwrap(),
                scalar_parameters: vec![unsigned(64)],
            },
        )
        .expect("ordinary private worker call");
        let homes = bridge.homes();
        assert_eq!(
            (
                homes.argument_offset(),
                homes.result_offset(),
                homes.byte_size()
            ),
            (8, 16, 24)
        );
        assert!(homes.fits(4096, 24));
        assert!(!homes.fits(4096, 23));
        assert!(!homes.fits(4097, 24));
        let (bytes, call) =
            native_encoding::test_support::encode_instructions(bridge.instructions()).unwrap();
        assembly.push_str(".text\n");
        append_encoded_call(&mut assembly, target, "return_owned_job", &bytes, call);
    }
    let nonce = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let directory =
        std::env::temp_dir().join(format!("omega-foreign-abi-{}-{nonce}", std::process::id()));
    std::fs::create_dir(&directory).unwrap();
    std::fs::write(directory.join("bridge.S"), assembly).unwrap();
    std::fs::write(
        directory.join("driver.c"),
        include_str!("native_foreign_bridge.c"),
    )
    .unwrap();
    let repository = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let provider = repository
        .ancestors()
        .nth(6)
        .unwrap()
        .join("samples/cli/facts/extended/foreign_retained_shared_borrow/fixture/provider.c");
    let executable = directory.join(if cfg!(windows) { "probe.exe" } else { "probe" });
    let output = Command::new(std::env::var_os("CC").unwrap_or_else(|| {
        if cfg!(windows) {
            "clang".into()
        } else {
            "cc".into()
        }
    }))
    .args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"])
    .arg(if has_retained {
        "-DTEST_RETAINED_JOB=1"
    } else {
        "-DTEST_RETAINED_JOB=0"
    })
    .arg(directory.join("driver.c"))
    .arg(directory.join("bridge.S"))
    .arg(provider)
    .arg("-o")
    .arg(&executable)
    .output()
    .expect("host C compiler");
    assert!(
        output.status.success(),
        "C build failed; retained at {}: {}",
        directory.display(),
        String::from_utf8_lossy(&output.stderr)
    );
    let output = Command::new(executable)
        .output()
        .expect("actual C ABI execution");
    assert!(
        output.status.success(),
        "C execution failed; retained at {}: {:?}\n{}\n{}",
        directory.display(),
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    std::fs::remove_dir_all(directory).unwrap();
}

#[test]
fn an_inline_job_requires_a_supported_target_and_one_closed_scalar() {
    let scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    for (target, kinds, error) in [
        (
            NativeTarget::linux_arm64(),
            vec![Some(scalar)],
            NativeForeignBridgeError::IncompatiblePlan,
        ),
        (
            NativeTarget::windows_x64(),
            vec![None],
            NativeForeignBridgeError::UnsupportedValueTransport,
        ),
        (
            NativeTarget::linux_x64(),
            vec![Some(scalar); 2],
            NativeForeignBridgeError::UnsupportedValueTransport,
        ),
    ] {
        let foreign = evaluate_ordinary_boundary_entry_plan(
            CallingPolicy::native_for_target(target),
            &CallSignature {
                parameters: vec![ValueShape::integer(8, 8); kinds.len()],
                result: None,
            },
        )
        .unwrap();
        assert_eq!(
            entry_planning::test_support::retained_call::plan_returning_job_bridge(
                &NativeForeignBridgeRequest {
                    target,
                    foreign,
                    scalar_parameters: kinds,
                }
            )
            .unwrap_err(),
            error
        );
    }
}

#[test]
fn a_call_without_arguments_does_not_read_an_argument_table() {
    use post_allocation_machine::adapters::AdapterOperation;
    for target in [
        NativeTarget::windows_x64(),
        NativeTarget::linux_x64(),
        NativeTarget::macos_arm64(),
    ] {
        let plan = plan_native_foreign_bridge(NativeForeignBridgeRequest {
            target,
            foreign: evaluate_ordinary_boundary_entry_plan(
                CallingPolicy::native_for_target(target),
                &CallSignature {
                    parameters: vec![],
                    result: Some(ValueShape::integer(8, 8)),
                },
            )
            .unwrap(),
            scalar_parameters: vec![],
        })
        .unwrap();
        let reads = plan
            .instructions()
            .operations
            .iter()
            .filter_map(|operation| match operation {
                AdapterOperation::PointerMemory {
                    load: true, offset, ..
                } => Some(*offset),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(
            reads,
            [runtime_abi::NATIVE_FOREIGN_FRAME_RESULT_BYTE_OFFSET]
        );
    }
}

#[test]
fn another_host_calling_policy_is_rejected() {
    for target in [
        NativeTarget::macos_arm64(),
        NativeTarget::linux_arm64(),
        NativeTarget::linux_x64(),
        NativeTarget::windows_x64(),
    ] {
        let plan = evaluate_ordinary_boundary_entry_plan(
            if CallingPolicy::native_for_target(target) == CallingPolicy::MicrosoftX64 {
                CallingPolicy::SystemVAMD64
            } else {
                CallingPolicy::MicrosoftX64
            },
            &CallSignature {
                parameters: vec![ValueShape::integer(8, 8)],
                result: None,
            },
        )
        .unwrap();
        assert!(
            emit_native_foreign_bridge(NativeForeignBridgeRequest {
                target,
                foreign: plan,
                scalar_parameters: vec![None],
            })
            .is_err()
        );
    }
}

#[test]
fn unresolved_scalar_widths_fail_at_parameter_admission() {
    let scalar = ScalarType::Integer(IntegerType::parameterized(
        IntegerSign::Signed,
        semantic_vocabulary::WidthParameter {
            owner: semantic_vocabulary::MachineId::new(7).unwrap(),
            value: semantic_vocabulary::ValueId::new(11).unwrap(),
        },
    ));
    for target in [
        NativeTarget::macos_arm64(),
        NativeTarget::linux_arm64(),
        NativeTarget::linux_x64(),
        NativeTarget::windows_x64(),
    ] {
        let foreign = evaluate_ordinary_boundary_entry_plan(
            CallingPolicy::native_for_target(target),
            &CallSignature {
                parameters: vec![ValueShape::integer(1, 1)],
                result: None,
            },
        )
        .unwrap();
        assert_eq!(
            emit_native_foreign_bridge(NativeForeignBridgeRequest {
                target,
                foreign,
                scalar_parameters: vec![Some(scalar)],
            }),
            Err(NativeForeignBridgeError::ScalarParameterMismatch)
        );
    }
}

#[test]
fn narrow_signed_register_arguments_extend_without_changing_request_tags() {
    for target in [
        NativeTarget::macos_arm64(),
        NativeTarget::linux_arm64(),
        NativeTarget::linux_x64(),
        NativeTarget::windows_x64(),
    ] {
        for bits in [8, 16] {
            let signed = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, bits).unwrap());
            let unsigned =
                ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, bits).unwrap());
            let foreign = evaluate_ordinary_boundary_entry_plan(
                CallingPolicy::native_for_target(target),
                &CallSignature {
                    parameters: vec![ValueShape::for_scalar(signed).unwrap()],
                    result: None,
                },
            )
            .unwrap();
            let request = NativeForeignBridgeRequest {
                target,
                foreign,
                scalar_parameters: vec![Some(signed)],
            };
            let signed_bridge = emit_native_foreign_bridge(request.clone()).unwrap();
            assert_eq!(signed_bridge.request(), &request);
            let unsigned_bridge = emit_native_foreign_bridge(NativeForeignBridgeRequest {
                scalar_parameters: vec![Some(unsigned)],
                ..request
            })
            .unwrap();
            for bridge in [&signed_bridge, &unsigned_bridge] {
                assert_eq!(
                    emit_native_foreign_bridge(bridge.request().clone()).unwrap(),
                    *bridge
                );
            }
            assert_ne!(
                signed_bridge.bytes(),
                unsigned_bridge.bytes(),
                "signed {bits}-bit register transport requires its extension"
            );
        }
    }
}
