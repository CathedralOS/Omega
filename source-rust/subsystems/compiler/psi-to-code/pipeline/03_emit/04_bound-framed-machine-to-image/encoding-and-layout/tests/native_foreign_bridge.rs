// Integration tests that assemble and execute emitted native foreign-call bridge adapters against the host C compiler's actual ABI.

use std::{fmt::Write, path::PathBuf, process::Command};

use calling_conventions::{
    CallSignature, CallingPolicy, ValueShape, evaluate_ordinary_boundary_entry_plan,
};
use entry_planning::test_support::native_foreign_bridge::{
    NativeForeignBridgeError, NativeForeignBridgeRequest, plan_native_foreign_bridge,
};
use selected_form_encoding_to_resolved_layout::encoding::test_support::{
    NativeForeignBridge, encode_native_foreign_bridge,
};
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

#[cfg(windows)]
fn use_msvc_toolchain() -> bool {
    let cc_env = std::env::var_os("CC");
    let explicit_msvc = cc_env.as_ref().is_some_and(|cc| {
        let name = std::path::Path::new(cc)
            .file_name()
            .and_then(|file_name| file_name.to_str())
            .unwrap_or_default();
        name.eq_ignore_ascii_case("cl") || name.eq_ignore_ascii_case("cl.exe")
    });
    let clang_available =
        cc_env.is_none() && Command::new("clang").arg("--version").output().is_ok();
    explicit_msvc || (cc_env.is_none() && !clang_available)
}

#[cfg(not(windows))]
fn use_msvc_toolchain() -> bool {
    false
}

#[cfg(windows)]
fn find_vcvarsall() -> Option<PathBuf> {
    let vswhere = PathBuf::from(
        std::env::var_os("ProgramFiles(x86)").unwrap_or_else(|| r"C:\Program Files (x86)".into()),
    )
    .join(r"Microsoft Visual Studio\Installer\vswhere.exe");
    let output = Command::new(vswhere)
        .args(["-latest", "-products", "*", "-property", "installationPath"])
        .output()
        .ok()?;
    if !output.status.success() {
        return None;
    }
    let install = String::from_utf8_lossy(&output.stdout).trim().to_owned();
    if install.is_empty() {
        return None;
    }
    let vcvarsall = PathBuf::from(install).join(r"VC\Auxiliary\Build\vcvarsall.bat");
    vcvarsall.is_file().then_some(vcvarsall)
}

#[cfg(windows)]
fn compile_msvc_bridge_executable(
    directory: &std::path::Path,
    masm_source: &std::path::Path,
    c_sources: &[&std::path::Path],
    defines: &[&str],
    executable: &std::path::Path,
) {
    let compat = directory.join("msvc_compat.h");
    std::fs::write(
        &compat,
        "#include <intrin.h>\n#if defined(_M_AMD64) || defined(_M_IX86)\n#define __builtin_trap() __ud2()\n#else\n#define __builtin_trap() __fastfail(7)\n#endif\n",
    )
    .unwrap();
    let bridge_obj = directory.join("bridge.obj");
    let mut cl_args = String::from("cl.exe /nologo /std:c11 /O2");
    for define in defines {
        cl_args.push_str(&format!(" /D{define}"));
    }
    cl_args.push_str(&format!(
        " \"/FI{}\" \"/Fe{}\"",
        compat.display(),
        executable.display()
    ));
    for source in c_sources {
        cl_args.push_str(&format!(" \"{}\"", source.display()));
    }
    cl_args.push_str(&format!(" \"{}\"", bridge_obj.display()));
    let ml_line = format!(
        "ml64.exe /nologo /c \"/Fo{}\" \"{}\"",
        bridge_obj.display(),
        masm_source.display(),
    );
    let full_line = if Command::new("cl.exe").arg("/?").output().is_ok()
        && Command::new("ml64.exe").arg("/?").output().is_ok()
    {
        format!("{ml_line} && {cl_args}")
    } else {
        let vcvarsall = find_vcvarsall().expect(
            "Windows C/ASM fixture compiler requires `CC`, `clang`, `cl.exe`+`ml64.exe` on PATH, or Visual Studio Build Tools",
        );
        format!(
            "call \"{}\" x64 >NUL && {ml_line} && {cl_args}",
            vcvarsall.display(),
        )
    };
    use std::os::windows::process::CommandExt;
    let output = Command::new("cmd")
        .current_dir(directory)
        .arg("/C")
        .raw_arg(format!("\"{full_line}\""))
        .output()
        .expect("Windows MSVC C/ASM toolchain");
    assert!(
        output.status.success(),
        "MSVC build failed; retained at {}:\nstdout:\n{}\nstderr:\n{}",
        directory.display(),
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

fn append_encoded_call(
    assembly: &mut String,
    target: NativeTarget,
    symbol: &str,
    bytes: &[u8],
    call_field: usize,
) {
    // On x86-64 `call_field` points at the 4-byte rel32 operand right after the 0xe8 opcode;
    // on AArch64 `bl` packs the 26-bit displacement inside the 4-byte instruction itself.
    let (call_start, call_size, mnemonic) = match target.architecture {
        Architecture::X86_64 => (call_field - 1, 5, "call"),
        Architecture::Aarch64 => (call_field, 4, "bl"),
        Architecture::Riscv64
        | Architecture::Alpha
        | Architecture::Wasm32
        | Architecture::Wasm64 => unreachable!(),
    };
    if use_msvc_toolchain() && target.architecture == Architecture::X86_64 {
        if !assembly.contains(&format!("PUBLIC {symbol}\n")) {
            writeln!(assembly, "EXTERN {symbol}:PROC").unwrap();
        }
        writeln!(assembly, "PUBLIC bridge_{symbol}\nbridge_{symbol} PROC").unwrap();
        for (part_index, part) in [&bytes[..call_start], &bytes[call_start + call_size..]]
            .iter()
            .enumerate()
        {
            if part_index == 1 {
                writeln!(assembly, "  {mnemonic} {symbol}").unwrap();
            }
            for chunk in part.chunks(16) {
                let encoded_bytes = chunk
                    .iter()
                    .map(|byte| format!("0{byte:02x}h"))
                    .collect::<Vec<_>>()
                    .join(", ");
                writeln!(assembly, "  DB {encoded_bytes}").unwrap();
            }
        }
        writeln!(assembly, "bridge_{symbol} ENDP").unwrap();
        return;
    }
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
    let msvc = use_msvc_toolchain() && target.architecture == Architecture::X86_64;
    let mut assembly = String::from(if msvc {
        "_TEXT SEGMENT ALIGN(16) 'CODE'\n"
    } else {
        ".text\n"
    });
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
        selected_form_encoding_to_resolved_layout::encoding::test_support::encode_instructions(
            bridge.instructions(),
        )
        .unwrap();
    if !msvc {
        assembly.push_str(".text\n");
    }
    append_encoded_call(&mut assembly, target, "return_owned_job", &bytes, call);
    if msvc {
        assembly.push_str("_TEXT ENDS\nEND\n");
    }
    let nonce = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let directory =
        std::env::temp_dir().join(format!("omega-foreign-abi-{}-{nonce}", std::process::id()));
    std::fs::create_dir(&directory).unwrap();
    let driver_path = directory.join("driver.c");
    std::fs::write(&driver_path, include_str!("native_foreign_bridge.c")).unwrap();
    let repository = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let provider = repository
        .ancestors()
        .find_map(|dir| {
            let candidate =
                dir.join("samples/spec/build/foreign_retained_shared_borrow/fixture/provider.c");
            candidate.is_file().then_some(candidate)
        })
        .expect("repository fixture provider.c exists");
    let executable = directory.join(if cfg!(windows) { "probe.exe" } else { "probe" });
    #[cfg(windows)]
    if msvc {
        let asm_path = directory.join("bridge.asm");
        std::fs::write(&asm_path, &assembly).unwrap();
        compile_msvc_bridge_executable(
            &directory,
            &asm_path,
            &[driver_path.as_path(), provider.as_path()],
            &["TEST_RETAINED_JOB=1"],
            &executable,
        );
    }
    if !msvc {
        std::fs::write(directory.join("bridge.S"), &assembly).unwrap();
        let output = Command::new(std::env::var_os("CC").unwrap_or_else(|| {
            if cfg!(windows) {
                "clang".into()
            } else {
                "cc".into()
            }
        }))
        .args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"])
        .arg("-DTEST_RETAINED_JOB=1")
        .arg(&driver_path)
        .arg(directory.join("bridge.S"))
        .arg(&provider)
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
    }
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
fn returning_job_bridge_plans_and_encodes_on_all_six_hosted_targets() {
    let scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let word = ValueShape::integer(8, 8);
    for target in [
        NativeTarget::linux_x64(),
        NativeTarget::linux_arm64(),
        NativeTarget::macos_arm64(),
        NativeTarget::macos_x64(),
        NativeTarget::windows_x64(),
        NativeTarget::windows_arm64(),
    ] {
        let foreign = evaluate_ordinary_boundary_entry_plan(
            CallingPolicy::native_for_target(target),
            &CallSignature {
                parameters: vec![word],
                result: Some(word),
            },
        )
        .unwrap();
        let bridge = entry_planning::test_support::retained_call::plan_returning_job_bridge(
            &NativeForeignBridgeRequest {
                target,
                foreign,
                scalar_parameters: vec![Some(scalar)],
            },
        )
        .unwrap_or_else(|error| panic!("returning job bridge failed for {target:?}: {error:?}"));
        let homes = bridge.homes();
        assert_eq!(
            (
                homes.argument_offset(),
                homes.result_offset(),
                homes.byte_size(),
                homes.alignment()
            ),
            (8, 16, 24, 8)
        );
        let (bytes, call_field) =
            selected_form_encoding_to_resolved_layout::encoding::test_support::encode_instructions(
                bridge.instructions(),
            )
            .unwrap_or_else(|error| panic!("encode failed for {target:?}: {error:?}"));
        match target.architecture {
            Architecture::Aarch64 => {
                assert_eq!(bytes.len() % 4, 0);
                assert_eq!(call_field % 4, 0);
                assert_eq!(
                    &bytes[call_field..call_field + 4],
                    &0x9400_0000u32.to_le_bytes()
                );
                assert_eq!(bridge.frame_bytes() % 16, 0);
            }
            Architecture::X86_64 => {
                assert_eq!(bytes[call_field - 1], 0xe8);
                assert_eq!(&bytes[call_field..call_field + 4], &[0, 0, 0, 0]);
                assert_eq!(bridge.frame_bytes() % 16, 8);
            }
            Architecture::Riscv64
            | Architecture::Alpha
            | Architecture::Wasm32
            | Architecture::Wasm64 => unreachable!(),
        }
    }
}

#[test]
fn an_inline_job_requires_a_matching_target_policy_and_one_closed_scalar() {
    let scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let non_64_bit = NativeTarget {
        architecture: Architecture::Aarch64,
        object_format: ObjectFormat::Coff,
        pointer_size: 4,
        pointer_alignment: 4,
    };
    for (target, policy, kinds, error) in [
        (
            non_64_bit,
            CallingPolicy::Aapcs64,
            vec![Some(scalar)],
            NativeForeignBridgeError::IncompatiblePlan,
        ),
        (
            NativeTarget::windows_arm64(),
            CallingPolicy::MicrosoftX64,
            vec![Some(scalar)],
            NativeForeignBridgeError::IncompatiblePlan,
        ),
        (
            NativeTarget::windows_arm64(),
            CallingPolicy::DarwinAapcs64,
            vec![Some(scalar)],
            NativeForeignBridgeError::IncompatiblePlan,
        ),
        (
            NativeTarget::windows_arm64(),
            CallingPolicy::Aapcs64,
            vec![None],
            NativeForeignBridgeError::UnsupportedValueTransport,
        ),
        (
            NativeTarget::windows_x64(),
            CallingPolicy::MicrosoftX64,
            vec![None],
            NativeForeignBridgeError::UnsupportedValueTransport,
        ),
        (
            NativeTarget::windows_arm64(),
            CallingPolicy::Aapcs64,
            vec![Some(scalar); 2],
            NativeForeignBridgeError::UnsupportedValueTransport,
        ),
        (
            NativeTarget::linux_x64(),
            CallingPolicy::SystemVAMD64,
            vec![Some(scalar); 2],
            NativeForeignBridgeError::UnsupportedValueTransport,
        ),
    ] {
        let foreign = evaluate_ordinary_boundary_entry_plan(
            policy,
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
        NativeTarget::windows_arm64(),
        NativeTarget::linux_x64(),
        NativeTarget::linux_arm64(),
        NativeTarget::macos_arm64(),
        NativeTarget::macos_x64(),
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
        NativeTarget::macos_x64(),
        NativeTarget::linux_arm64(),
        NativeTarget::linux_x64(),
        NativeTarget::windows_x64(),
        NativeTarget::windows_arm64(),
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
        NativeTarget::macos_x64(),
        NativeTarget::linux_arm64(),
        NativeTarget::linux_x64(),
        NativeTarget::windows_x64(),
        NativeTarget::windows_arm64(),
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
        NativeTarget::macos_x64(),
        NativeTarget::linux_arm64(),
        NativeTarget::linux_x64(),
        NativeTarget::windows_x64(),
        NativeTarget::windows_arm64(),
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

#[test]
fn independently_authored_x86_64_r10_and_stack_policy_and_duplicate_r10_refusal() {
    use calling_conventions::{
        BoundaryEntryPlan, CallPlan, EntryControl, EntryStack, MachineRegime, MachineRegister,
        MachineState, MachineStateSet, Preemption, RegisterSet, StatePlan, ValueLocation,
        ValuePlacement, validate_boundary_entry_plan,
    };
    use post_allocation_machine::adapters::AdapterOperation;

    let target = NativeTarget::linux_x64();
    let word = ValueShape::integer(8, 8);
    let signature = CallSignature {
        parameters: vec![word, word],
        result: Some(word),
    };
    let state = StatePlan {
        initial_regime: MachineRegime::X86Long64,
        interrupted_state: MachineStateSet::empty(),
        saved_state: MachineStateSet::empty(),
        restored_state: MachineStateSet::empty(),
        permitted_transitive_use: MachineStateSet::new([
            MachineState::GeneralRegisters,
            MachineState::Flags,
        ]),
        stack: EntryStack::ProviderSelected,
        preemption: Preemption::NotApplicable,
    };
    let clobbers = RegisterSet::new([
        MachineRegister::X86Rax,
        MachineRegister::X86Rcx,
        MachineRegister::X86Rdx,
        MachineRegister::X86Rsi,
        MachineRegister::X86Rdi,
        MachineRegister::X86R8,
        MachineRegister::X86R9,
        MachineRegister::X86R10,
        MachineRegister::X86R11,
    ]);
    let r10_location = ValueLocation::Register {
        register: MachineRegister::X86R10,
        value_byte_offset: 0,
        byte_size: 8,
    };
    let stack_location = ValueLocation::Stack {
        stack_byte_offset: 0,
        value_byte_offset: 0,
        byte_size: 8,
        alignment: 8,
    };
    let rax_location = ValueLocation::Register {
        register: MachineRegister::X86Rax,
        value_byte_offset: 0,
        byte_size: 8,
    };

    // Assigning both live arguments to r10 must reject.
    let duplicate_plan = BoundaryEntryPlan {
        call: CallPlan {
            policy: CallingPolicy::native_for_target(target),
            parameters: vec![
                ValuePlacement {
                    shape: word,
                    locations: vec![r10_location],
                },
                ValuePlacement {
                    shape: word,
                    locations: vec![r10_location],
                },
            ],
            result: Some(ValuePlacement {
                shape: word,
                locations: vec![rax_location],
            }),
            callback_materializations: Vec::new(),
            ordinary_clobbers: clobbers.clone(),
            stack_alignment: 16,
            shadow_bytes: 0,
            entry_control: EntryControl::CallReturn,
        },
        state: state.clone(),
    };
    let refusal = validate_boundary_entry_plan(duplicate_plan, &signature)
        .expect_err("assigning both live arguments to r10 must reject");
    assert!(
        refusal
            .to_string()
            .contains("reuses a register occupied by another parameter"),
        "{refusal}"
    );

    // Passing arg 0 in r10 and arg 1 on the stack must validate, plan, and encode
    // with the outgoing stack store emitted before r10 is loaded for the call.
    let valid_plan = BoundaryEntryPlan {
        call: CallPlan {
            policy: CallingPolicy::native_for_target(target),
            parameters: vec![
                ValuePlacement {
                    shape: word,
                    locations: vec![r10_location],
                },
                ValuePlacement {
                    shape: word,
                    locations: vec![stack_location],
                },
            ],
            result: Some(ValuePlacement {
                shape: word,
                locations: vec![rax_location],
            }),
            callback_materializations: Vec::new(),
            ordinary_clobbers: clobbers,
            stack_alignment: 16,
            shadow_bytes: 0,
            entry_control: EntryControl::CallReturn,
        },
        state,
    };
    let validated =
        validate_boundary_entry_plan(valid_plan, &signature).expect("authored r10 + stack plan");
    let signed64 = Some(ScalarType::Integer(
        IntegerType::new(IntegerSign::Signed, 64).unwrap(),
    ));
    let request = NativeForeignBridgeRequest {
        target,
        foreign: validated,
        scalar_parameters: vec![signed64, signed64],
    };
    let planned = plan_native_foreign_bridge(request).expect("plan authored r10 + stack bridge");
    let operations = &planned.instructions().operations;
    let call_index = operations
        .iter()
        .position(|op| matches!(op, AdapterOperation::Call))
        .expect("call instruction");
    let stack_store_index = operations[..call_index]
        .iter()
        .rposition(|op| {
            matches!(
                op,
                AdapterOperation::FrameMemory {
                    offset: 0,
                    size: 8,
                    load: false,
                    ..
                }
            )
        })
        .expect("outgoing stack argument store at offset 0");
    let r10_load_index = operations[..call_index]
        .iter()
        .rposition(|op| {
            matches!(
                op,
                AdapterOperation::FrameMemory {
                    register: MachineRegister::X86R10,
                    size: 8,
                    load: true,
                    ..
                }
            )
        })
        .expect("outgoing r10 argument load");
    assert!(
        stack_store_index < r10_load_index,
        "stack store ({stack_store_index}) must precede final r10 load ({r10_load_index}) so r10 is not clobbered before call"
    );
    let encoded =
        encode_native_foreign_bridge(planned).expect("encode authored r10 + stack bridge");
    assert!(!encoded.bytes().is_empty());

    if NativeTarget::host().architecture == Architecture::X86_64 {
        let host = NativeTarget::host();
        let msvc = use_msvc_toolchain();
        let mut assembly = String::new();
        if msvc {
            assembly.push_str(
                "_TEXT SEGMENT ALIGN(16) 'CODE'\n\
                 PUBLIC sub_r10_stack\n\
                 sub_r10_stack PROC\n\
                   mov rax, QWORD PTR [rsp+8]\n\
                   sub r10, rax\n\
                   mov rax, r10\n\
                   ret\n\
                 sub_r10_stack ENDP\n",
            );
        } else {
            assembly.push_str(".text\n");
            let prefix = if host.object_format == ObjectFormat::MachO {
                "_"
            } else {
                ""
            };
            writeln!(
                assembly,
                ".p2align 4\n.globl {prefix}sub_r10_stack\n{prefix}sub_r10_stack:\n\
                 movq 8(%rsp), %rax\n\
                 subq %rax, %r10\n\
                 movq %r10, %rax\n\
                 ret\n"
            )
            .unwrap();
        }
        let host_bridge = emit_native_foreign_bridge(NativeForeignBridgeRequest {
            target: host,
            foreign: validate_boundary_entry_plan(
                BoundaryEntryPlan {
                    call: CallPlan {
                        policy: CallingPolicy::native_for_target(host),
                        ..encoded.request().foreign.plan().call.clone()
                    },
                    state: encoded.request().foreign.plan().state.clone(),
                },
                &signature,
            )
            .expect("host x86-64 r10 + stack plan"),
            scalar_parameters: vec![signed64, signed64],
        })
        .expect("host x86-64 bridge");
        append_encoded_call(
            &mut assembly,
            host,
            "sub_r10_stack",
            host_bridge.bytes(),
            host_bridge.call_field_offset(),
        );
        if msvc {
            assembly.push_str("_TEXT ENDS\nEND\n");
        } else if host.object_format == ObjectFormat::Elf {
            assembly.push_str(".section .note.GNU-stack,\"\",@progbits\n");
        }
        let driver = r#"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct {
    const void *const *arguments;
    void *result;
} ForeignFrame;

extern void bridge_sub_r10_stack(ForeignFrame *frame);

int main(void) {
    int64_t a = 37;
    int64_t b = 5;
    int64_t out = 0;
    const void *args[2] = { &a, &b };
    ForeignFrame frame = { args, &out };
    bridge_sub_r10_stack(&frame);
    if (out != 32) {
        fprintf(stderr, "expected 32, got %lld\n", (long long)out);
        return 1;
    }
    return 0;
}
"#;
        let nonce = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let directory = std::env::temp_dir().join(format!(
            "omega-authored-r10-stack-{}-{nonce}",
            std::process::id()
        ));
        std::fs::create_dir(&directory).unwrap();
        let driver_path = directory.join("driver.c");
        std::fs::write(&driver_path, driver).unwrap();
        let executable = directory.join(if cfg!(windows) { "probe.exe" } else { "probe" });
        #[cfg(windows)]
        if msvc {
            let asm_path = directory.join("bridge.asm");
            std::fs::write(&asm_path, &assembly).unwrap();
            compile_msvc_bridge_executable(
                &directory,
                &asm_path,
                &[driver_path.as_path()],
                &[],
                &executable,
            );
        }
        if !msvc {
            std::fs::write(directory.join("bridge.S"), &assembly).unwrap();
            let build = Command::new(std::env::var_os("CC").unwrap_or_else(|| {
                if cfg!(windows) {
                    "clang".into()
                } else {
                    "cc".into()
                }
            }))
            .args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"])
            .arg(&driver_path)
            .arg(directory.join("bridge.S"))
            .arg("-o")
            .arg(&executable)
            .output()
            .expect("host C compiler");
            assert!(
                build.status.success(),
                "build failed: {}",
                String::from_utf8_lossy(&build.stderr)
            );
        }
        let run = Command::new(&executable)
            .output()
            .expect("run r10 + stack probe");
        assert!(
            run.status.success(),
            "probe failed: {:?}\n{}",
            run.status,
            String::from_utf8_lossy(&run.stderr)
        );
        std::fs::remove_dir_all(directory).unwrap();
    }
}
