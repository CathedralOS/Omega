use super::*;

#[test]
fn encodes_all_six_hosted_targets_with_exact_pc_relative_dispatch_table() {
    let entry_offsets = [0x100usize, 0x240, 0x1880];
    let shim_start = 0x4000usize;
    let cases = [
        (
            NativeTarget::windows_x64(),
            None,
            4usize,
            COHORT_ENTRY_ENV_NAME,
        ),
        (
            NativeTarget::windows_arm64(),
            None,
            4usize,
            COHORT_ENTRY_ENV_NAME,
        ),
        (
            NativeTarget::linux_x64(),
            Some(LinuxStack::Initial),
            0usize,
            COHORT_ENTRY_ENV_PREFIX,
        ),
        (
            NativeTarget::linux_x64(),
            Some(LinuxStack::Mapped {
                mapping_bytes: 16 * 1024 * 1024,
            }),
            0usize,
            COHORT_ENTRY_ENV_PREFIX,
        ),
        (
            NativeTarget::linux_arm64(),
            Some(LinuxStack::Initial),
            0usize,
            COHORT_ENTRY_ENV_PREFIX,
        ),
        (
            NativeTarget::linux_arm64(),
            Some(LinuxStack::Mapped {
                mapping_bytes: 16 * 1024 * 1024,
            }),
            0usize,
            COHORT_ENTRY_ENV_PREFIX,
        ),
        (
            NativeTarget::macos_x64(),
            None,
            0usize,
            COHORT_ENTRY_ENV_PREFIX,
        ),
        (
            NativeTarget::macos_arm64(),
            None,
            0usize,
            COHORT_ENTRY_ENV_PREFIX,
        ),
    ];
    for (target, linux_stack, expected_imports, expected_literal) in cases {
        let encoded = encode_dispatch_shim(target, shim_start, &entry_offsets, linux_stack)
            .unwrap_or_else(|error| panic!("failed for {target:?}: {error:?}"));
        assert_eq!(
            encoded.import_calls.len(),
            expected_imports,
            "import call count mismatch for {target:?}"
        );
        if target.architecture == Architecture::Aarch64 {
            assert_eq!(
                encoded.bytes.len() % 4,
                0,
                "AArch64 shim must remain 4-byte aligned for {target:?}"
            );
        }
        assert!(
            encoded
                .bytes
                .windows(expected_literal.len())
                .any(|window| window == expected_literal),
            "missing selector literal for {target:?}"
        );
        let table_bytes_len = entry_offsets.len() * 4;
        let table_in_shim = encoded.bytes.len() - table_bytes_len;
        let table_text_offset = shim_start + table_in_shim;
        for (index, &expected_entry) in entry_offsets.iter().enumerate() {
            let slot_start = table_in_shim + index * 4;
            let delta = i32::from_le_bytes(
                encoded.bytes[slot_start..slot_start + 4]
                    .try_into()
                    .unwrap(),
            );
            let resolved = (table_text_offset as i128 + i128::from(delta)) as usize;
            assert_eq!(
                resolved, expected_entry,
                "dispatch table slot {index} mismatch for {target:?}"
            );
        }
    }
}

#[test]
fn windows_cohort_import_program_matches_entry_planning_and_encoder() {
    for target in [NativeTarget::windows_x64(), NativeTarget::windows_arm64()] {
        let locators = windows_cohort_import_locators(target).expect("Windows cohort locators");
        let planned = entry_planning::test_support::plan_import_program(
            target,
            locators.into_iter().map(Into::into),
        )
        .expect("plan Windows cohort imports");
        let expected = placement::encoding::test_support::encode_import_program(planned);
        let actual = machine_code::hosted_entry::windows_cohort_import_program(target)
            .expect("Windows cohort import program");
        assert_eq!(actual, expected, "Windows import mismatch for {target:?}");
    }
}

#[test]
fn rejects_unsupported_target_in_cohort_dispatch_encoder() {
    let error = encode_dispatch_shim(NativeTarget::wasm32_wasi(), 0x100, &[0x10, 0x20], None)
        .err()
        .expect("wasm32_wasi must be refused by hosted cohort encoder");
    assert!(error.message.contains("hosted cohort entry"), "{error:?}");
}

#[test]
fn rejects_entry_beyond_signed_i32_dispatch_table_reach() {
    let error = encode_dispatch_shim(
        NativeTarget::windows_x64(),
        0x100,
        &[0x10, (i32::MAX as usize) + 0x1000],
        None,
    )
    .err()
    .expect("out-of-range dispatch table target must be refused");
    assert!(error.message.contains("table reach"), "{error:?}");
}
