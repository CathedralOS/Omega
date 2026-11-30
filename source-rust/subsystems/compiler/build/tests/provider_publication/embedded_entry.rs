//! Exercise an embedded entry that lends a protected record, checks handback
//! against the original backing bytes, and refuses missing arguments, forged
//! backing, and mutable byte views of protected fields.
use super::*;
use psi_authorization::AuthorizedTerminalArtifact;
use psi_target_layouts::{LayoutTargetFacts, admit_target_layouts, terminal_target_context};
use semantic_vocabulary::{CanonicalStructuralPathSegment, IntegerSign, IntegerType, IntegerValue};
use terminal_interpreter::{
    TerminalExecutionResult, TerminalExecutionStatus, TerminalInstantiation,
    TerminalObservationRoot, TerminalProgram, TerminalRuntimeSupplyRequest, TerminalScalarValue,
    TerminalStorageContents, TerminalStorageObservationValue, TerminalStructuralInputs,
    TerminalStructuralScalarFieldValue, TerminalStructuralValue,
};
use terminal_psi::{StructuralPathSegment, StructuralTypeShape, TargetMachineCallable};

fn decode_hex(text: &str) -> Vec<u8> {
    let trimmed = text.trim();
    assert!(
        trimmed.len().is_multiple_of(2),
        "hex input must have even length"
    );
    trimmed
        .as_bytes()
        .as_chunks::<2>()
        .0
        .iter()
        .map(|pair| {
            let s = std::str::from_utf8(pair).unwrap();
            u8::from_str_radix(s, 16).unwrap()
        })
        .collect()
}

fn placed_entry_source(entry_body: &str) -> String {
    format!(
        r#"use {{omega}}/language/core/access/access.omg;
use {{omega}}/language/core/layout.omg;
use {{omega}}/language/core/reflect/reflect.omg;

public data Registers {{
    status: u32;
    transmit: u8;
}}

public domain Registers::Placed access RegisterAccess;
public data RegisterStorage = |layout|::LayoutStorage<Registers, RegisterLayout>;

public RegisterLayout satisfies |layout|::FixedLayout<Registers> {{
    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan
    reaches none crashes none terminates {{
        let mutable entries: [|layout|::FieldEntry; 64];
        entries[0] = |layout|::FieldEntry {{ key: schema.fields[0].key, representation: |layout|::FieldPlan::At {{ offset: 0 }} }};
        entries[1] = |layout|::FieldEntry {{ key: schema.fields[1].key, representation: |layout|::FieldPlan::At {{ offset: 4 }} }};
        |layout|::LayoutPlan {{ entries: entries, entry_count: 2, size_fixed: 8, size_is_dynamic: false, align: 4 }}
    }}
}}

public RegisterAccess satisfies |layout|::AccessPolicy {{
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan
    reaches none crashes none terminates {{
        let mutable plan: |layout|::AccessPlan = |access|::new_plan(@schema, |layout|::Issuance::Only {{ routes: [|reflect|::callable(run_registers)] }});
        |access|::allow_writers(@mutable plan, |reflect|::field(Registers::status), []);
        |access|::allow_readers(@mutable plan, |reflect|::field(Registers::transmit), []);
        plan
    }}
}}

machine run_registers(view: @mutable RegisterStorage in Registers::Placed) -> u32 {{
    let observed: u32 = view.status;
    view.transmit = 9u8;
    observed
}}

public boundary trait RegisterEntry {{
    machine start(view: @mutable RegisterStorage in Registers::Placed) -> u32 reaches none crashes none;
}}

public RegisterEntryImpl satisfies RegisterEntry {{
    machine start(view: @mutable RegisterStorage in Registers::Placed) -> u32 {{
        {entry_body}
    }}
}}"#
    )
}

fn compile_embedded_package(
    label: &str,
    main_source: &str,
) -> Result<AuthorizedTerminalArtifact, Vec<diagnostics::Diagnostic>> {
    let tmp =
        platform_custody::temporary_directory::TemporaryDirectory::create(label, false).unwrap();
    let build_path = tmp.path().join("build.omg");
    std::fs::write(
        &build_path,
        format!(
            r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Package {{ name: "{label}" }};
    Build::export_provider::<|app|::RegisterEntry, |app|::RegisterEntryImpl>(builder);
}}"#
        ),
    )
    .unwrap();
    std::fs::write(tmp.path().join("main.omg"), main_source).unwrap();
    let target = TargetProfile::LinuxX64;
    let (stage, inputs) = run_project_build(&build_path, &[target]);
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
    let trust = HostProducerTrust::accept("embedded entry test host");
    Ok(authorize_terminal_artifact(Arc::new(received), Some(&trust)).unwrap())
}

fn layout_facts(profile: &str) -> LayoutTargetFacts {
    LayoutTargetFacts {
        profile: profile.into(),
        pointer_size: 8,
        pointer_alignment: 8,
        case_tag_size: 4,
        case_tag_alignment: 4,
        little_endian: true,
    }
}

#[test]
fn embedded_entry_lends_protected_record_and_rejects_missing_or_forged_backing() {
    let probe_dir = fixture_repository::root().join("samples/cli/probes/placed_entry_ram");
    let initial_bytes =
        decode_hex(&std::fs::read_to_string(probe_dir.join("entry_ram.hex")).unwrap());
    let expected_backing = decode_hex(
        &std::fs::read_to_string(probe_dir.join("expected_original_backing.hex")).unwrap(),
    );
    let expected_status: u32 = std::fs::read_to_string(probe_dir.join("expected_stdout.txt"))
        .unwrap()
        .trim()
        .parse()
        .unwrap();

    let authorized = compile_embedded_package(
        "embedded_placed_entry",
        &placed_entry_source("run_registers(view)"),
    )
    .expect("embedded package with protected entry parameter must compile");

    let module = authorized.artifact().semantic_module();
    let [export] = module.interfaces.provider_exports.as_slice() else {
        panic!("expected one exported RegisterEntry provider record");
    };
    let [member] = export.members.as_slice() else {
        panic!("expected one exported RegisterEntry::start member");
    };
    let entry = member.machine;
    let entry_machine = module
        .machine(entry)
        .expect("exported RegisterEntry::start machine must exist in Psi module");
    let [param] = entry_machine.structural_parameters.as_slice() else {
        panic!(
            "entry_start must declare one borrowed structural parameter, got {:?}",
            entry_machine.structural_parameters
        );
    };
    assert_eq!(
        param.qualifications.len(),
        1,
        "entry_start parameter must require the Registers::Placed qualification"
    );
    let linux_machines = terminal_target_context(authorized.artifact().view(), "linux_x86_64");
    let linux_layouts = admit_target_layouts(
        authorized.artifact().view(),
        &linux_machines,
        &layout_facts("linux_x86_64"),
    )
    .unwrap();
    let geometry = linux_layouts
        .geometry(authorized.artifact().view())
        .unwrap();
    let declarations: Vec<_> = geometry.declarations().cloned().collect();
    let record_decl = declarations
        .iter()
        .find(|decl| decl.id == param.structural_type)
        .expect("RegisterStorage declaration must exist in admitted layout");
    let StructuralTypeShape::Record { fields, .. } = &record_decl.shape else {
        panic!(
            "expected Record shape for RegisterStorage, got {:?}",
            record_decl.shape
        );
    };
    let status_field = fields
        .iter()
        .find(|field| {
            module
                .identities
                .text(field.identity)
                .is_some_and(|name| name == "status")
        })
        .expect("status field");
    let transmit_field = fields
        .iter()
        .find(|field| {
            module
                .identities
                .text(field.identity)
                .is_some_and(|name| name == "transmit")
        })
        .expect("transmit field");

    // Verify admitted layout offsets match the frozen entry_ram.hex layout (status@0, transmit@4, size 8).
    let (byte_count, _) =
        terminal_semantics::reference_storage_layout(declarations.iter(), param.structural_type)
            .expect("RegisterStorage layout");
    assert_eq!(byte_count as usize, initial_bytes.len());
    let status_proj = terminal_semantics::reference_storage_projection(
        declarations.iter(),
        param.structural_type,
        &[StructuralPathSegment::Field(status_field.identity)],
    )
    .expect("status projection");
    let transmit_proj = terminal_semantics::reference_storage_projection(
        declarations.iter(),
        param.structural_type,
        &[StructuralPathSegment::Field(transmit_field.identity)],
    )
    .expect("transmit projection");
    assert_eq!(status_proj.byte_offset, 0);
    assert_eq!(transmit_proj.byte_offset, 4);

    let initial_status = u32::from_le_bytes(initial_bytes[0..4].try_into().unwrap());
    let initial_transmit = initial_bytes[4];
    assert_eq!(initial_status, 41);
    assert_eq!(initial_transmit, 3);

    let program = TerminalProgram::admit(&authorized);
    let installation = program
        .admit_runtime_supplies(TerminalRuntimeSupplyRequest {
            native_code_layouts: None,
            x86_flags: None,
            memory_ordering: None,
            entry: Some(TargetMachineCallable::Machine(entry)),
            installation: None,
            host_imports: &[],
            external_completions: &[],
            target_machines: Some(&linux_machines),
            target_layouts: Some(&linux_layouts),
        })
        .expect("embedded entry installation must admit");

    // 1. Positive path: lend the qualified protected record decoded from entry_ram.hex,
    //    capture Console output, and check handback against expected_original_backing.hex.
    let (root_id, _) = psi_entry_memory::private_entry_ram_identity_pair(module, 0).unwrap();
    let qualified_arg = [TerminalStructuralValue::minted(
        root_id,
        param.structural_type,
        param.qualifications.clone(),
    )];
    let scalar_fields = [
        TerminalStructuralScalarFieldValue {
            argument_index: 0,
            path: Vec::new(),
            field: status_field.id,
            value: TerminalScalarValue::Integer {
                scalar_type: IntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
                value: IntegerValue::Unsigned(u128::from(initial_status)),
            },
        },
        TerminalStructuralScalarFieldValue {
            argument_index: 0,
            path: Vec::new(),
            field: transmit_field.id,
            value: TerminalScalarValue::Integer {
                scalar_type: IntegerType::new(IntegerSign::Unsigned, 8).unwrap(),
                value: IntegerValue::Unsigned(u128::from(initial_transmit)),
            },
        },
    ];
    let mut instance = program
        .instantiate(TerminalInstantiation {
            structural_inputs: TerminalStructuralInputs {
                arguments: &qualified_arg,
                scalar_fields: &scalar_fields,
                ..TerminalStructuralInputs::default()
            },
            installation: Some(&installation),
            ..Default::default()
        })
        .expect("embedded entry instantiation with qualified backing must succeed");

    let status = instance
        .invoke(&mut terminal_work::WorkMeter::with_budget(10_000))
        .expect("embedded entry execution must complete");
    let TerminalExecutionStatus::Complete(TerminalExecutionResult::Scalar(
        TerminalScalarValue::Integer {
            value: IntegerValue::Unsigned(returned_status),
            ..
        },
    )) = status
    else {
        panic!("expected normal u32 return, got {status:?}");
    };
    assert_eq!(returned_status, u128::from(expected_status));

    // Handback: observe the mutated borrowed record and write back to the original backing bytes.
    let mut observed_backing = initial_bytes.clone();
    let TerminalStorageObservationValue::Storage(TerminalStorageContents::Scalar {
        value:
            TerminalScalarValue::Integer {
                value: IntegerValue::Unsigned(status_after),
                ..
            },
        ..
    }) = instance
        .observe_storage(
            TerminalObservationRoot::ReturnedArgument(0),
            &[CanonicalStructuralPathSegment::Field(status_field.id)],
        )
        .expect("handback must observe status field")
    else {
        panic!("expected unsigned u32 scalar for status");
    };
    let TerminalStorageObservationValue::Storage(TerminalStorageContents::Scalar {
        value:
            TerminalScalarValue::Integer {
                value: IntegerValue::Unsigned(transmit_after),
                ..
            },
        ..
    }) = instance
        .observe_storage(
            TerminalObservationRoot::ReturnedArgument(0),
            &[CanonicalStructuralPathSegment::Field(transmit_field.id)],
        )
        .expect("handback must observe transmit field")
    else {
        panic!("expected unsigned u8 scalar for transmit");
    };
    observed_backing[0..4].copy_from_slice(&(status_after as u32).to_le_bytes());
    observed_backing[4] = transmit_after as u8;
    assert_eq!(observed_backing, expected_backing);

    // 2. Reject missing arguments.
    let missing_arg = program
        .instantiate(TerminalInstantiation {
            structural_inputs: TerminalStructuralInputs::default(),
            installation: Some(&installation),
            ..Default::default()
        })
        .err();
    assert!(
        missing_arg.is_some(),
        "invoking embedded entry with missing argument must be rejected"
    );

    // 3. Reject forged backing:
    //    (a) Host supplies backing without establishing the required Registers::Placed qualification.
    let unqualified_arg = [TerminalStructuralValue::minted(
        root_id,
        param.structural_type,
        Vec::new(),
    )];
    let missing_qualification = program
        .instantiate(TerminalInstantiation {
            structural_inputs: TerminalStructuralInputs {
                arguments: &unqualified_arg,
                scalar_fields: &scalar_fields,
                ..TerminalStructuralInputs::default()
            },
            installation: Some(&installation),
            ..Default::default()
        })
        .err();
    assert!(
        missing_qualification.is_some(),
        "backing without Registers::Placed qualification must be rejected"
    );

    //    (b) Host supplies qualified shell with missing field backing: execution must
    //        reject rather than fabricating zeroed field bytes.
    let unbacked = program.instantiate(TerminalInstantiation {
        structural_inputs: TerminalStructuralInputs {
            arguments: &qualified_arg,
            ..TerminalStructuralInputs::default()
        },
        installation: Some(&installation),
        ..Default::default()
    });
    let unbacked_rejected = match unbacked {
        Err(_) => true,
        Ok(mut instance) => instance
            .invoke(&mut terminal_work::WorkMeter::with_budget(10_000))
            .is_err(),
    };
    assert!(
        unbacked_rejected,
        "qualified argument without field backing must be rejected"
    );

    //    (c) Ordinary Omega source cannot forge Registers::Placed (Issuance::Only { routes: [run_registers] }).
    let forged_source = compile_embedded_package(
        "forged_placed_record",
        &placed_entry_source(
            "let mutable fake: RegisterStorage;\n    fake.status = 41u32;\n    fake.transmit = 3u8;\n    let mutable forged: RegisterStorage in Registers::Placed = fake as +Placed;\n    run_registers(@mutable forged)",
        ),
    )
    .expect_err("forging Registers::Placed from local storage must be rejected");
    assert!(
        forged_source.iter().any(|d| d.message.contains("Placed")
            || d.message.contains("establishment")
            || d.message.contains("issue")
            || d.message.contains("permit")),
        "expected issuance rejection for forged backing, got {forged_source:?}"
    );
}

#[test]
fn protected_field_rejects_mutable_byte_view_and_forbidden_access() {
    // 1. Mutable byte view of the read-only protected field `view.status` must be rejected.
    let field_recast = compile_embedded_package(
        "protected_field_mut_byte_view",
        &placed_entry_source(
            "let bytes: @mutable [u8] = @mutable view.status as @mutable [u8];\n    bytes[0] = 7u8;\n    0u32",
        ),
    )
    .expect_err("mutable byte view of protected field `view.status` must be rejected");
    assert!(
        !field_recast.is_empty(),
        "expected diagnostic for mutable byte view of protected field"
    );

    // 2. Mutable byte view of the whole protected record `view` must be rejected.
    let record_recast = compile_embedded_package(
        "protected_record_mut_byte_view",
        &placed_entry_source(
            "let bytes: @mutable [u8; 8] = view as @mutable [u8; 8];\n    bytes[0] = 7u8;\n    0u32",
        ),
    )
    .expect_err("mutable byte view of protected record `view` must be rejected");
    assert!(
        !record_recast.is_empty(),
        "expected diagnostic for mutable byte view of protected record"
    );

    // 3. Direct write to read-only `view.status` and direct read of write-only `view.transmit`
    //    must both be rejected.
    let write_status = compile_embedded_package(
        "protected_status_write",
        &placed_entry_source("view.status = 0u32;\n    0u32"),
    )
    .expect_err("writing read-only protected field `view.status` must be rejected");
    assert!(
        !write_status.is_empty(),
        "expected diagnostic for writing read-only protected field"
    );

    let read_transmit = compile_embedded_package(
        "protected_transmit_read",
        &placed_entry_source("let leaked: u8 = view.transmit;\n    leaked as u32"),
    )
    .expect_err("reading write-only protected field `view.transmit` must be rejected");
    assert!(
        !read_transmit.is_empty(),
        "expected diagnostic for reading write-only protected field"
    );
}
