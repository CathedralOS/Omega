//! Exercise the Linux argument view (`{system}/families/linux/arguments.omg`) from a
//! validated static x86-64 ELF initial stack image: indexed pathname, empty
//! argument, missing/extra operands, and refusal of fabricated views,
//! out-of-range projections, and mutable writes to the returned slice.
use super::*;
use psi_authorization::AuthorizedTerminalArtifact;
use semantic_vocabulary::{BoundaryMachineId, IntegerSign, IntegerType, IntegerValue};
use terminal_interpreter::{
    TerminalExecutionResult, TerminalExecutionStatus, TerminalInstantiation, TerminalProgram,
    TerminalRuntimeSupplyRequest, TerminalScalarValue, TerminalStructuralInputs,
    TerminalStructuralScalarFieldValue, TerminalStructuralValue,
};
use terminal_psi::{StructuralTypeShape, TargetMachineCallable};
use terminal_runtime::embedding::LinuxStaticElfArguments;

fn compile_linux_args_package(
    label: &str,
    main_source: &str,
) -> Result<AuthorizedTerminalArtifact, Vec<diagnostics::Diagnostic>> {
    let tmp =
        platform_custody::temporary_directory::TemporaryDirectory::create(label, false).unwrap();
    let system_lib = fixture_repository::root().join("source/library/system");
    for file in ["families/linux/arguments.omg", "filesystem_host.omg"] {
        let contents = std::fs::read_to_string(system_lib.join(file)).unwrap();
        let dest = tmp.path().join(file);
        if let Some(parent) = dest.parent() {
            std::fs::create_dir_all(parent).unwrap();
        }
        std::fs::write(dest, contents).unwrap();
    }
    let build_path = tmp.path().join("build.omg");
    std::fs::write(
        &build_path,
        format!(
            r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Package {{ name: "{label}" }};
    Build::export_provider::<|app|::CliEntry, |app|::CliEntryImpl>(builder);
}}"#
        ),
    )
    .unwrap();
    std::fs::write(tmp.path().join("main.omg"), main_source).unwrap();
    let target = TargetProfile::LinuxX64;
    let (stage, inputs) = run_project_build_with_sources(
        &build_path,
        &[target],
        &[
            "main.omg",
            "build.omg",
            "families/linux/arguments.omg",
            "filesystem_host.omg",
        ],
    );
    let product = stage
        .settle_dependency(inputs.clone())
        .unwrap()
        .open_product(inputs)
        .unwrap();
    let stage = product.product_stage(&[target]).unwrap();
    let produced = source_compiler::compile_for_target(stage.source(), target.target_name(), None)?
        .into_parts()
        .0;
    let received = CanonicalTerminalArtifact::from_bytes(&produced.to_bytes()).unwrap();
    let trust = HostProducerTrust::accept("linux arguments test host");
    Ok(authorize_terminal_artifact(Arc::new(received), Some(&trust)).unwrap())
}

fn editor_startup_source(body: &str) -> String {
    format!(
        r#"use {{omega}}/language/core/byte_observation/byte_observation.omg as bytes;
use families/linux/arguments.omg as linux_args;
use filesystem_host.omg as paths;

public boundary trait CliEntry {{
    machine start(args: @|linux_args|::Arguments) -> i32 reaches none;
}}

public CliEntryImpl satisfies CliEntry {{
    machine start(args: @|linux_args|::Arguments) -> i32 {{
        {body}
    }}
}}"#
    )
}

fn find_boundary(module: &terminal_psi::TerminalModule, needle: &str) -> BoundaryMachineId {
    module
        .interfaces
        .boundary_machines
        .iter()
        .find(|boundary| {
            module
                .identities
                .text(boundary.identity)
                .is_some_and(|name| name.contains(needle))
        })
        .unwrap_or_else(|| {
            let available: Vec<_> = module
                .interfaces
                .boundary_machines
                .iter()
                .filter_map(|b| module.identities.text(b.identity))
                .collect();
            panic!("expected boundary machine containing `{needle}`, available: {available:?}")
        })
        .id
}

fn run_with_static_elf_stack(
    authorized: &AuthorizedTerminalArtifact,
    initial_rsp: u64,
    argv: &[&[u8]],
) -> i128 {
    let stack = LinuxStaticElfArguments::build_initial_stack(initial_rsp, argv).unwrap();
    let elf_args = LinuxStaticElfArguments::from_initial_stack(initial_rsp, &stack).unwrap();
    let module = authorized.artifact().semantic_module();
    let [export] = module.interfaces.provider_exports.as_slice() else {
        panic!("expected one exported CliEntry provider record");
    };
    let [member] = export.members.as_slice() else {
        panic!("expected one exported CliEntry::start member");
    };
    let entry = member.machine;
    let entry_machine = module.machine(entry).expect("entry machine");
    let [param] = entry_machine.structural_parameters.as_slice() else {
        panic!("expected one @Arguments structural parameter");
    };
    let count_boundary = find_boundary(module, "ProcessArguments::count");
    let argument_boundary = find_boundary(module, "ProcessArguments::argument");

    let program = TerminalProgram::admit(authorized);
    let installation = program
        .admit_runtime_supplies(TerminalRuntimeSupplyRequest {
            native_code_layouts: None,
            x86_flags: None,
            memory_ordering: None,
            entry: Some(TargetMachineCallable::Machine(entry)),
            installation: None,
            host_imports: &[count_boundary, argument_boundary],
            external_completions: &[],
            target_machines: None,
            target_layouts: None,
        })
        .expect("linux arguments installation must admit");

    let (root_id, _) = psi_entry_memory::private_entry_ram_identity_pair(module, 0).unwrap();
    let args_decl = module
        .structural_type(param.structural_type)
        .expect("Arguments structural type declaration");
    let StructuralTypeShape::Record { fields, .. } = &args_decl.shape else {
        panic!("expected Record shape for Arguments");
    };
    let count_field = fields
        .iter()
        .find(|field| {
            module
                .identities
                .text(field.identity)
                .is_some_and(|name| name == "count")
        })
        .expect("Arguments::count field");
    let args_value = TerminalStructuralValue::minted(
        root_id,
        param.structural_type,
        param.qualifications.clone(),
    );
    let args_slice = [args_value.clone()];
    let scalar_fields = [TerminalStructuralScalarFieldValue {
        argument_index: 0,
        path: Vec::new(),
        field: count_field.id,
        value: TerminalScalarValue::Integer {
            scalar_type: IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
            value: IntegerValue::Unsigned(u128::from(elf_args.count())),
        },
    }];
    let mut instance = program
        .instantiate(TerminalInstantiation {
            structural_inputs: TerminalStructuralInputs {
                arguments: &args_slice,
                scalar_fields: &scalar_fields,
                ..TerminalStructuralInputs::default()
            },
            installation: Some(&installation),
            ..Default::default()
        })
        .expect("instantiation with admitted Arguments view must succeed");

    elf_args
        .bind_instance(&mut instance, args_value, count_boundary, argument_boundary)
        .expect("binding ProcessArguments host imports must succeed");

    let status = instance
        .invoke(&mut terminal_work::WorkMeter::with_budget(10_000))
        .expect("invocation must complete");
    match status {
        TerminalExecutionStatus::Complete(TerminalExecutionResult::Scalar(
            TerminalScalarValue::Integer {
                value: IntegerValue::Signed(code),
                ..
            },
        )) => code,
        other => panic!("unexpected execution status: {other:?}"),
    }
}

#[test]
fn linux_argument_view_checks_indexed_pathname_empty_argument_and_stack_validation() {
    // Editor startup checking `argc == 2`, projecting `argument(args, 1)` as a
    // NUL-free `|paths|::Path`, rejecting empty arguments with 64, and verifying
    // `"notes.txt"` (length 9, first byte `'n'`, last byte `'t'`) returns 0.
    let body = r#"
        transition |linux_args|::ProcessArguments::count(args) {
            2 -> {
                let raw: @[u8] = |linux_args|::ProcessArguments::argument(args, 1);
                transition |bytes|::no_nul(raw) {
                    true -> open_argument(raw),
                    false -> 66i32
                }
            },
            _ -> 64i32
        }
        machine open_argument<'p>(path: @'p [u8]) -> i32 {
            transition path.length {
                0 -> 64i32,
                9 -> check_notes(path),
                _ -> 66i32
            }
        }
        machine check_notes<'p>(path: @'p [u8]) -> i32
        requires path.length == 9 {
            transition path[0] == 110u8 && path[4] == 115u8 && path[8] == 116u8 {
                true -> 0i32,
                false -> 66i32
            }
        }
    "#;
    let authorized = compile_linux_args_package("linux_args_editor", &editor_startup_source(body))
        .expect("Linux argument view startup must compile");

    let initial_rsp = 0x0000_7fff_ffff_e000u64;

    // 1. Indexed pathname: `./editor notes.txt` -> slot 1 is `"notes.txt"` -> exit 0.
    assert_eq!(
        run_with_static_elf_stack(&authorized, initial_rsp, &[b"./editor", b"notes.txt"]),
        0
    );

    // 2. Different pathname of length 9: `./editor other.txt` -> exit 66.
    assert_eq!(
        run_with_static_elf_stack(&authorized, initial_rsp, &[b"./editor", b"other.txt"]),
        66
    );

    // 3. Empty argument: `./editor ""` -> slot 1 is a zero-length slice -> exit 64.
    assert_eq!(
        run_with_static_elf_stack(&authorized, initial_rsp, &[b"./editor", b""]),
        64
    );

    // 4. Missing or extra operand -> exit 64.
    assert_eq!(
        run_with_static_elf_stack(&authorized, initial_rsp, &[b"./editor"]),
        64
    );
    assert_eq!(
        run_with_static_elf_stack(&authorized, initial_rsp, &[b"./editor", b"a", b"b"]),
        64
    );

    // 5. Static ELF stack validation rejects unaligned rsp, truncated stack,
    //    missing trailing NULL, out-of-range argv pointer, and unterminated string.
    assert!(LinuxStaticElfArguments::build_initial_stack(0x1008, &[b"./editor"]).is_err());
    assert!(LinuxStaticElfArguments::build_initial_stack(initial_rsp, &[b"bad\0arg"]).is_err());
    assert!(LinuxStaticElfArguments::from_initial_stack(initial_rsp, &[0u8; 4]).is_err());

    let mut bad_null =
        LinuxStaticElfArguments::build_initial_stack(initial_rsp, &[b"./editor"]).unwrap();
    // Corrupt trailing NULL slot at offset 16.
    bad_null[16..24].copy_from_slice(&1u64.to_le_bytes());
    assert!(LinuxStaticElfArguments::from_initial_stack(initial_rsp, &bad_null).is_err());

    let mut bad_ptr =
        LinuxStaticElfArguments::build_initial_stack(initial_rsp, &[b"./editor"]).unwrap();
    // Point argv[0] outside the stack image.
    bad_ptr[8..16].copy_from_slice(&(initial_rsp - 8).to_le_bytes());
    assert!(LinuxStaticElfArguments::from_initial_stack(initial_rsp, &bad_ptr).is_err());

    let mut unterminated =
        LinuxStaticElfArguments::build_initial_stack(initial_rsp, &[b"./editor"]).unwrap();
    *unterminated.last_mut().unwrap() = b'x';
    assert!(LinuxStaticElfArguments::from_initial_stack(initial_rsp, &unterminated).is_err());

    // 6. Runtime out-of-range projection and mismatched Arguments root custody reject.
    let valid_stack =
        LinuxStaticElfArguments::build_initial_stack(initial_rsp, &[b"./editor", b"notes.txt"])
            .unwrap();
    let elf_args = LinuxStaticElfArguments::from_initial_stack(initial_rsp, &valid_stack).unwrap();
    assert_eq!(elf_args.count(), 2);
    assert_eq!(elf_args.argument(0).unwrap(), b"./editor");
    assert_eq!(elf_args.argument(1).unwrap(), b"notes.txt");
    assert!(
        elf_args.argument(2).is_err(),
        "out-of-range argument index must reject at runtime"
    );

    // Runtime invocation with missing argument rejects.
    let module = authorized.artifact().semantic_module();
    let entry = module.interfaces.provider_exports[0].members[0].machine;
    let count_boundary = find_boundary(module, "ProcessArguments::count");
    let argument_boundary = find_boundary(module, "ProcessArguments::argument");
    let program = TerminalProgram::admit(&authorized);
    let installation = program
        .admit_runtime_supplies(TerminalRuntimeSupplyRequest {
            native_code_layouts: None,
            x86_flags: None,
            memory_ordering: None,
            entry: Some(TargetMachineCallable::Machine(entry)),
            installation: None,
            host_imports: &[count_boundary, argument_boundary],
            external_completions: &[],
            target_machines: None,
            target_layouts: None,
        })
        .unwrap();
    assert!(
        program
            .instantiate(TerminalInstantiation {
                structural_inputs: TerminalStructuralInputs::default(),
                installation: Some(&installation),
                ..Default::default()
            })
            .is_err(),
        "missing Arguments input must reject"
    );

    // Runtime invocation with a differently-minted (forged) Arguments root rejects.
    let param = &module.machine(entry).unwrap().structural_parameters[0];
    let (genuine_root_id, _) =
        psi_entry_memory::private_entry_ram_identity_pair(module, 0).unwrap();
    let (forged_root_id, _) = psi_entry_memory::private_entry_ram_identity_pair(module, 1).unwrap();
    let genuine_args = TerminalStructuralValue::minted(
        genuine_root_id,
        param.structural_type,
        param.qualifications.clone(),
    );
    let forged_args = TerminalStructuralValue::minted(
        forged_root_id,
        param.structural_type,
        param.qualifications.clone(),
    );
    let args_decl = module.structural_type(param.structural_type).unwrap();
    let StructuralTypeShape::Record { fields, .. } = &args_decl.shape else {
        panic!("expected Record shape for Arguments");
    };
    let count_field = fields
        .iter()
        .find(|f| module.identities.text(f.identity) == Some("count"))
        .unwrap();
    let forged_slice = [forged_args];
    let scalar_fields = [TerminalStructuralScalarFieldValue {
        argument_index: 0,
        path: Vec::new(),
        field: count_field.id,
        value: TerminalScalarValue::Integer {
            scalar_type: IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
            value: IntegerValue::Unsigned(2),
        },
    }];
    let mut forged_instance = program
        .instantiate(TerminalInstantiation {
            structural_inputs: TerminalStructuralInputs {
                arguments: &forged_slice,
                scalar_fields: &scalar_fields,
                ..TerminalStructuralInputs::default()
            },
            installation: Some(&installation),
            ..Default::default()
        })
        .unwrap();
    elf_args
        .bind_instance(
            &mut forged_instance,
            genuine_args,
            count_boundary,
            argument_boundary,
        )
        .unwrap();
    assert!(
        forged_instance
            .invoke(&mut terminal_work::WorkMeter::with_budget(10_000))
            .is_err(),
        "forged Arguments root must be rejected by ProcessArguments host binding"
    );
}

#[test]
fn linux_argument_view_rejects_fabricated_view_out_of_range_projection_and_writes() {
    // 1. Out-of-range projection: calling `argument(args, 1)` without proving
    //    `1 < ProcessArguments::count(args)` must be refused by the checker.
    let unchecked_index = compile_linux_args_package(
        "linux_args_unchecked_index",
        &editor_startup_source(
            "let path: @[u8] = |linux_args|::ProcessArguments::argument(args, 1);\n        path.length as i32",
        ),
    )
    .expect_err("unproved argument index must be rejected");
    assert!(
        !unchecked_index.is_empty(),
        "expected diagnostic for unproved argument index"
    );

    // 2. Out-of-range projection even after checking `count == 2`: index 2 is
    //    out of range (`!(2 < 2)`).
    let oob_index = compile_linux_args_package(
        "linux_args_oob_index",
        &editor_startup_source(
            r#"transition |linux_args|::ProcessArguments::count(args) {
                2 -> {
                    let path: @[u8] = |linux_args|::ProcessArguments::argument(args, 2);
                    path.length as i32
                },
                _ -> 64i32
            }"#,
        ),
    )
    .expect_err("out-of-range index 2 when count == 2 must be rejected");
    assert!(
        !oob_index.is_empty(),
        "expected diagnostic for out-of-range index 2"
    );

    // 3. Fabricated view: ordinary Omega source cannot construct `boundary data Arguments`.
    let fabricated_view = compile_linux_args_package(
        "linux_args_fabricated",
        &editor_startup_source(
            "let fake: |linux_args|::Arguments;\n        |linux_args|::ProcessArguments::count(@fake) as i32",
        ),
    )
    .expect_err("fabricating boundary data Arguments must be rejected");
    assert!(
        !fabricated_view.is_empty(),
        "expected diagnostic for fabricated Arguments view"
    );

    // 4. Writing through the returned shared `@'a [u8]` slice must be rejected.
    let write_returned = compile_linux_args_package(
        "linux_args_write_slice",
        &editor_startup_source(
            r#"transition |linux_args|::ProcessArguments::count(args) {
                2 -> mutate(|linux_args|::ProcessArguments::argument(args, 1)),
                _ -> 64i32
            }
            machine mutate(path: @[u8]) -> i32 {
                transition path.length > 0 {
                    true -> { path[0] = 65u8; 0i32 },
                    false -> 64i32
                }
            }"#,
        ),
    )
    .expect_err("mutating shared argument slice must be rejected");
    assert!(
        !write_returned.is_empty(),
        "expected diagnostic for writing shared argument slice"
    );
}
