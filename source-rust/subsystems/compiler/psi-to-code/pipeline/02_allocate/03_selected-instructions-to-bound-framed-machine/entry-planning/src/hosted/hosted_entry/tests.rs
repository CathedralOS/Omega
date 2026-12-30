// Unit tests for hosted entry planning: Windows ARM64 x18/callee-saved preservation, parameter limits, and Windows loader exit imports.
use super::*;

fn storage_row(runtime_position: u32, contents: &[u8], header: &[u8]) -> ReceiverStorage {
    ReceiverStorage {
        contents: contents.to_vec(),
        observation_header: header.to_vec(),
        runtime_position,
    }
}

#[test]
fn windows_arm64_receiver_uses_windows_imports_and_preserves_teb_and_callee_saved_registers() {
    let storage = [
        storage_row(1, &[0x29, 0, 0, 0, 0x03, 0, 0, 0], b"HDR-1"),
        storage_row(0, &[0x07, 0x0b, 0x0d, 0x11], b"HDR-0"),
    ];
    let plan = plan_hosted_entry(
        NativeTarget::windows_arm64(),
        HostedEntryMode::Receiver,
        &storage,
    )
    .expect("windows_arm64 receiver plan");
    assert_eq!(plan.call_overhead(), 0);
    let expected_imports =
        machine_code::hosted_entry::windows_receiver_import_locators(NativeTarget::windows_arm64())
            .expect("Windows ARM64 imports");
    assert_eq!(plan.imports(), expected_imports.as_slice());

    let effects = plan.effects();
    assert!(
        !effects
            .registers_read()
            .as_slice()
            .contains(&R::Aarch64X(18))
            && !effects.registers().as_slice().contains(&R::Aarch64X(18)),
        "Windows ARM64 receiver must leave TEB register x18 untouched"
    );
    for register in 19..=28 {
        assert!(
            !effects
                .registers_read()
                .as_slice()
                .contains(&R::Aarch64X(register))
                && !effects
                    .registers()
                    .as_slice()
                    .contains(&R::Aarch64X(register)),
            "Windows ARM64 receiver must not clobber callee-saved x{register}"
        );
    }

    // Eight parameters fit in AAPCS64 x0..x7; a ninth must be refused.
    let eight = (0..8)
        .map(|position| storage_row(position, &[position as u8], b"H"))
        .collect::<Vec<_>>();
    assert!(
        plan_hosted_entry(
            NativeTarget::windows_arm64(),
            HostedEntryMode::Receiver,
            &eight,
        )
        .is_ok()
    );
    let nine = (0..9)
        .map(|position| storage_row(position, &[position as u8], b"H"))
        .collect::<Vec<_>>();
    assert!(
        plan_hosted_entry(
            NativeTarget::windows_arm64(),
            HostedEntryMode::Receiver,
            &nine,
        )
        .is_err()
    );
    // Duplicate or out-of-range runtime positions must be refused.
    let duplicate = [storage_row(0, &[1], b"H"), storage_row(0, &[2], b"H")];
    assert!(
        plan_hosted_entry(
            NativeTarget::windows_arm64(),
            HostedEntryMode::Receiver,
            &duplicate,
        )
        .is_err()
    );
    assert!(
        plan_hosted_entry(
            NativeTarget::windows_arm64(),
            HostedEntryMode::Receiver,
            &[]
        )
        .is_err()
    );
}

#[test]
fn windows_unit_entries_exit_the_process_after_the_body() {
    for (target, exit) in [
        (
            NativeTarget::windows_x64(),
            target_vocabulary::CompilerImport::WindowsProcessExit,
        ),
        (
            NativeTarget::windows_arm64(),
            target_vocabulary::CompilerImport::WindowsArm64ProcessExit,
        ),
    ] {
        for mode in [HostedEntryMode::LoaderStack, HostedEntryMode::OwnedStack] {
            let plan = plan_hosted_entry(target, mode, &[]).unwrap();
            assert_eq!(plan.imports(), std::slice::from_ref(exit.locator()));
            let operations = plan.into_parts().1;
            let (before_exit, tail) = operations.split_at(operations.len() - 2);
            let body = Operation::Call(EntrySymbol::Body);
            match mode {
                HostedEntryMode::LoaderStack => {
                    assert!(matches!(before_exit, [_, call] if *call == body))
                }
                HostedEntryMode::OwnedStack => {
                    assert!(matches!(before_exit, [.., call, _, _] if *call == body));
                    assert!(matches!(
                        before_exit.last(),
                        Some(
                            Operation::X86Stack {
                                bytes: 40,
                                release: false
                            } | Operation::A64Fixed(A64Template::WindowsRestoreObserverStack)
                        )
                    ));
                }
                HostedEntryMode::Receiver | HostedEntryMode::LinuxArguments => unreachable!(),
            }
            let zero = if target == NativeTarget::windows_x64() {
                Operation::X86Fixed(X86Template::WindowsExitStatusZero)
            } else {
                Operation::A64Fixed(A64Template::WindowsExitStatusZero)
            };
            assert_eq!(tail, [zero, Operation::Call(EntrySymbol::Import(0))]);
        }
    }
}

#[test]
fn windows_arm64_unit_entries_preserve_x18() {
    for mode in [HostedEntryMode::LoaderStack, HostedEntryMode::OwnedStack] {
        let plan = plan_hosted_entry(NativeTarget::windows_arm64(), mode, &[])
            .expect("windows_arm64 unit entry plan");
        let effects = plan.effects();
        assert!(
            !effects
                .registers_read()
                .as_slice()
                .contains(&R::Aarch64X(18))
                && !effects.registers().as_slice().contains(&R::Aarch64X(18)),
            "{mode:?}"
        );
    }
}
