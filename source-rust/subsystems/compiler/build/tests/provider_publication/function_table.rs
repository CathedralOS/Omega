//! The Build's plain data must agree with the Product signature and field it describes.

use semantic_vocabulary::NativeBindingLocator;
use target::TargetProfile;

#[test]
fn table_bindings_check_unreached_requirements_and_their_borrowed_fields() {
    let product = r"
public data Protocol { reset: address; output: address; revision: u64; }
public data Other { reset: address; output: address; }
public boundary trait Firmware {
    machine write(text: @[u16; 2], table: @Protocol) reaches none;
    machine clear(text: @[u16; 2], table: @Protocol) reaches none;
}
machine main() {}
";
    for (formal, field, expected) in [
        ("Firmware::write::table", "Protocol::output", None),
        (
            "Firmware::clear::table",
            "Protocol::output",
            Some("different requirement parameter"),
        ),
        (
            "Firmware::write::table",
            "Other::output",
            Some("different field, owner application or source revision"),
        ),
        (
            "Firmware::write::table",
            "Protocol::revision",
            Some("live, non-atomic address field"),
        ),
    ] {
        let scratch = platform_custody::temporary_directory::TemporaryDirectory::create(
            "function-table-product",
            false,
        )
        .unwrap();
        let root = scratch.path().join("build.omg");
        let build = r#"use main.omg as app;
use {omega}/language/core/process/external_binding.omg as native;
use {omega}/language/core/types/reflect.omg as reflect;
machine build<'selection>(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "firmware" };
    let binding: |native|::FunctionFieldBinding<'selection> = |native|::FunctionFieldBinding {
        table: |reflect|::parameter(FORMAL),
        field: |reflect|::field(FIELD),
    };
    Build::bind_native::<Firmware::write>(builder, linux_x86_64, binding);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
}
"#;
        std::fs::write(
            &root,
            build.replace("FORMAL", formal).replace("FIELD", field),
        )
        .unwrap();
        std::fs::write(scratch.path().join("main.omg"), product).unwrap();
        let target = TargetProfile::LinuxX64;
        let project = super::open_project(&root, &[target]);
        let rows = &project.evaluated().configuration.native_binding_requests;
        let [row] = rows.as_slice() else {
            panic!("one executed function field binding")
        };
        let NativeBindingLocator::FunctionField(binding) = &row.locator else {
            panic!("Build lost its selected table");
        };
        assert_eq!(binding.table.declaration_position, 1);
        assert_eq!(
            binding.field.declaration_position,
            if field == "Protocol::revision" { 2 } else { 1 }
        );
        let checked = project.product_stage(&[target]).and_then(|stage| {
            source_compiler::compile_for_target(stage.source(), target.target_name(), None)
                .map(|_| ())
        });
        match expected {
            None => checked.unwrap(),
            Some(message) => assert!(
                checked
                    .unwrap_err()
                    .iter()
                    .any(|error| error.message.contains(message)),
                "{message}"
            ),
        }
    }
}

#[test]
fn uefi_boot_services_and_console_output_carry_checked_function_fields_through_saved_psi() {
    use review_evidence::record::PackagePolicyProviderBinding;
    use terminal_codec::CanonicalTerminalArtifact;

    // 1. Exercise firmware console output (also-passed `this`) on `uefi_x86_64`,
    //    verifying `dispatch_only_formal == None`, field position, and saved-Psi roundtrip.
    let console_scratch = platform_custody::temporary_directory::TemporaryDirectory::create(
        "uefi-console-function-table",
        false,
    )
    .unwrap();
    let console_build = console_scratch.path().join("build.omg");
    std::fs::write(
        &console_build,
        r#"use main.omg as app;
use {omega}/language/core/process/external_binding.omg as native;
use {omega}/language/core/types/reflect.omg as reflect;
machine build<'selection>(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "uefi_console" };
    let binding: |native|::FunctionFieldBinding<'selection> = |native|::FunctionFieldBinding {
        table: |reflect|::parameter(|app|::TextOutput::output_string::this),
        field: |reflect|::field(|app|::EfiTextOutputProtocol::output_string),
    };
    Build::bind_native::<|app|::TextOutput::output_string>(builder, uefi_x86_64, binding);
}
"#,
    )
    .unwrap();
    std::fs::write(
        console_scratch.path().join("main.omg"),
        r"public data EfiTextOutputProtocol {
    reset: address;
    output_string: address;
}
public boundary trait TextOutput {
    machine output_string(this: @EfiTextOutputProtocol, text: @[u16; 19]) reaches none;
}
",
    )
    .unwrap();
    let target = TargetProfile::UefiX64;
    let console_policy = super::reviewed_policy(&console_build, target).policy;
    let [console_row] = console_policy.native_bindings.as_slice() else {
        panic!(
            "expected one console FunctionFieldBinding row, got {}",
            console_policy.native_bindings.len()
        );
    };
    let PackagePolicyProviderBinding::FunctionField { selector, .. } = &console_row.binding else {
        panic!("expected FunctionField binding for TextOutput::output_string");
    };
    assert_eq!(selector.table.declaration_position, 0);
    assert_eq!(selector.field.declaration_position, 1);
    let [console_calling] = console_row.method.calling.as_slice() else {
        panic!("expected one pinned calling application for TextOutput::output_string");
    };
    assert_eq!(console_calling.dispatch_only_formal, None);
    assert_eq!(console_calling.native_parameters.len(), 2);

    // Roundtrip the compiled console declaration-only package Psi bytes without source.
    let console_project = super::open_project(&console_build, &[target]);
    let console_stage = console_project.product_stage(&[target]).unwrap();
    let (_, console_reviewed) = source_compiler::review_package(
        console_stage.source(),
        target.target_name(),
        &mut Default::default(),
    )
    .unwrap();
    let console_psi = console_reviewed.into_parts().0;
    let reopened = CanonicalTerminalArtifact::from_bytes(&console_psi.to_bytes()).unwrap();
    assert_eq!(reopened.to_bytes(), console_psi.to_bytes());
    assert_eq!(reopened.view().identity(), console_psi.view().identity());

    // 2. Exercise the `UefiBootServices` slots plus the package-private
    //    `UefiExitBootServicesLeaf` and `UefiRuntimeServicesLeaf` slots
    //    (dispatch-only `this`) in the bundled `system` library on `uefi_x86_64`.
    let system_root =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../../source/library/system");
    let system_build = system_root.join("build.omg");
    let system_files = [
        "build.omg",
        "calling.omg",
        "targets/windows_x86_64/calling.omg",
        "targets/uefi_x86_64/calling.omg",
        "targets/uefi_x86_64/tables.omg",
        "targets/uefi_x86_64/session.omg",
        "targets/uefi_x86_64/table_views.omg",
        "targets/uefi_x86_64/handoff_session.omg",
        "targets/uefi_x86_64/handoff.omg",
    ];
    let boot_scratch = platform_custody::temporary_directory::TemporaryDirectory::create(
        "uefi-boot-services-function-table",
        false,
    )
    .unwrap();
    for relative in &system_files[1..] {
        let dest = boot_scratch.path().join(relative);
        if let Some(parent) = dest.parent() {
            std::fs::create_dir_all(parent).unwrap();
        }
        std::fs::copy(system_root.join(relative), &dest).unwrap();
    }
    let boot_build = boot_scratch.path().join("build.omg");
    std::fs::write(
        &boot_build,
        r#"use {omega}/language/core/process/external_binding.omg as native;
use {omega}/language/core/types/reflect.omg as reflect;
use targets/uefi_x86_64/handoff_session.omg as uefi_handoff_session;
use targets/uefi_x86_64/tables.omg as uefi_tables;
use targets/uefi_x86_64/handoff.omg as uefi_handoff;

machine build<'selection>(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "uefi_boot_services" };
    let allocate_pages: |native|::FunctionFieldBinding<'selection> = |native|::FunctionFieldBinding {
        table: |reflect|::parameter(|uefi_handoff|::UefiBootServices::allocate_pages::this),
        field: |reflect|::field(|uefi_tables|::EfiBootServicesFields::allocate_pages),
    };
    Build::bind_native::<|uefi_handoff|::UefiBootServices::allocate_pages>(builder, uefi_x86_64, allocate_pages);
    let free_pages: |native|::FunctionFieldBinding<'selection> = |native|::FunctionFieldBinding {
        table: |reflect|::parameter(|uefi_handoff|::UefiBootServices::free_pages::this),
        field: |reflect|::field(|uefi_tables|::EfiBootServicesFields::free_pages),
    };
    Build::bind_native::<|uefi_handoff|::UefiBootServices::free_pages>(builder, uefi_x86_64, free_pages);
    let get_memory_map: |native|::FunctionFieldBinding<'selection> = |native|::FunctionFieldBinding {
        table: |reflect|::parameter(|uefi_handoff|::UefiBootServices::get_memory_map::this),
        field: |reflect|::field(|uefi_tables|::EfiBootServicesFields::get_memory_map),
    };
    Build::bind_native::<|uefi_handoff|::UefiBootServices::get_memory_map>(builder, uefi_x86_64, get_memory_map);
    let exit_boot_services: |native|::FunctionFieldBinding<'selection> = |native|::FunctionFieldBinding {
        table: |reflect|::parameter(|uefi_handoff_session|::UefiExitBootServicesLeaf::exit_boot_services::this),
        field: |reflect|::field(|uefi_tables|::EfiBootServicesFields::exit_boot_services),
    };
    Build::bind_native::<|uefi_handoff_session|::UefiExitBootServicesLeaf::exit_boot_services>(builder, uefi_x86_64, exit_boot_services);
    let set_virtual_address_map: |native|::FunctionFieldBinding<'selection> = |native|::FunctionFieldBinding {
        table: |reflect|::parameter(|uefi_handoff_session|::UefiRuntimeServicesLeaf::set_virtual_address_map::this),
        field: |reflect|::field(|uefi_tables|::EfiRuntimeServicesFields::set_virtual_address_map),
    };
    Build::bind_native::<|uefi_handoff_session|::UefiRuntimeServicesLeaf::set_virtual_address_map>(builder, uefi_x86_64, set_virtual_address_map);
}
"#,
    )
    .unwrap();
    let _ = system_build;
    let (returned, inputs) =
        super::run_project_build_with_sources(&boot_build, &[target], &system_files);
    let settled = returned.settle_dependency(inputs.clone()).unwrap();
    let product = settled.open_product(inputs).unwrap();
    let stage = product.product_stage(&[target]).unwrap();
    let boot_policy = stage.review_policy(target).unwrap().policy;

    // Verify all five slots: dispatch-only `this` (formal 0), exact table
    // member position, and exact native argument counts (excluding dispatch-only `this`).
    let expected_slots = [
        ("UefiBootServices::allocate_pages", 3u64, 4usize),
        ("UefiBootServices::free_pages", 4u64, 2usize),
        ("UefiBootServices::get_memory_map", 5u64, 5usize),
        (
            "UefiExitBootServicesLeaf::exit_boot_services",
            27u64,
            2usize,
        ),
        (
            "UefiRuntimeServicesLeaf::set_virtual_address_map",
            5u64,
            4usize,
        ),
    ];
    assert_eq!(boot_policy.native_bindings.len(), expected_slots.len());
    for (slot_name, expected_field_position, expected_native_params) in expected_slots {
        let row = boot_policy
            .native_bindings
            .iter()
            .find(|row| row.method.requirement.path.ends_with(slot_name))
            .unwrap_or_else(|| panic!("missing {slot_name} binding"));
        let PackagePolicyProviderBinding::FunctionField { selector, .. } = &row.binding else {
            panic!("expected FunctionField binding for {slot_name}");
        };
        assert_eq!(selector.table.declaration_position, 0, "{slot_name}");
        assert_eq!(
            selector.field.declaration_position, expected_field_position,
            "{slot_name}"
        );
        let [calling] = row.method.calling.as_slice() else {
            panic!("expected one calling application for {slot_name}");
        };
        assert_eq!(calling.dispatch_only_formal, Some(0), "{slot_name}");
        assert_eq!(
            calling.native_parameters.len(),
            expected_native_params,
            "{slot_name}"
        );
    }

    // Saved-Psi roundtrip of the Boot Services package without source.
    let boot_psi = source_compiler::compile_for_target(stage.source(), target.target_name(), None)
        .unwrap()
        .into_parts()
        .0;
    let reopened_boot = CanonicalTerminalArtifact::from_bytes(&boot_psi.to_bytes()).unwrap();
    assert_eq!(reopened_boot.to_bytes(), boot_psi.to_bytes());
    assert_eq!(reopened_boot.view().identity(), boot_psi.view().identity());

    // Negative: forging `allocate_pages` to point at `EfiBootServicesFields::header`
    // (a non-address record field) must be refused.
    let forged_build = boot_scratch.path().join("build.omg");
    let forged = std::fs::read_to_string(&forged_build).unwrap().replace(
        "EfiBootServicesFields::allocate_pages",
        "EfiBootServicesFields::header",
    );
    std::fs::write(&forged_build, forged).unwrap();
    let (returned, inputs) =
        super::run_project_build_with_sources(&forged_build, &[target], &system_files);
    let product = returned.open_product(Some(&inputs)).unwrap();
    let error = product
        .product_stage(&[target])
        .and_then(|stage| {
            source_compiler::compile_for_target(stage.source(), target.target_name(), None)
                .map(|_| ())
        })
        .unwrap_err();
    assert!(
        error.iter().any(|diagnostic| diagnostic
            .message
            .contains("live, non-atomic address field")),
        "expected non-address field refusal, got: {error:?}"
    );
}
