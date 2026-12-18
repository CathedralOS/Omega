//! Adversarial Psi wire-decoder resource-exhaustion and malformed-input regression suite.
//!
//! Verifies that `PSITERM\0`, `PSICORE\0`, `PSISUM\0\0`, `PSIDBG\0\0`, `PSIOEXE\0`,
//! and `PSIOP\0\0\0` decoders reject truncated headers, lying `u32::MAX`/`u64::MAX`
//! length prefixes before allocating, out-of-range/self-referential table indices,
//! invalid tags, deep prefix level chains, and trailing garbage in bounded time
//! with zero panics and zero OOM.

use std::time::Instant;
use terminal_wire::{
    INTERFACE_SUMMARY_FORMAT_MARKER, INTERFACE_SUMMARY_MAGIC, decode_debug_map,
    decode_interface_summary, decode_mathematical_proof_evidence, decode_module,
    decode_operation_evidence, decode_psi_optimization_execution_record,
};

fn assert_wire_rejected<T, E>(label: &str, result: Result<T, E>) {
    assert!(
        result.is_err(),
        "{label}: malformed wire payload must be rejected fail-closed"
    );
}

#[test]
fn truncated_headers_and_invalid_magic_are_rejected_across_all_wire_decoders() {
    let started = Instant::now();
    let magics: &[&[u8]] = &[
        b"PSITERM\0",
        b"PSICORE\0",
        INTERFACE_SUMMARY_MAGIC,
        b"PSIDBG\0\0",
        b"PSIOEXE\0",
        b"PSIOP\0\0\0",
        b"GARBAGE!",
    ];

    let empty_module = terminal_psi::TerminalModule::declarations();
    for magic in magics {
        for prefix_len in 0..=magic.len() {
            let slice = &magic[..prefix_len];
            assert_wire_rejected("decode_module_trunc", decode_module(slice));
            assert_wire_rejected(
                "decode_core_trunc",
                decode_mathematical_proof_evidence(slice),
            );
            assert_wire_rejected("decode_summary_trunc", decode_interface_summary(slice));
            assert_wire_rejected("decode_debug_trunc", decode_debug_map(&empty_module, slice));
            assert_wire_rejected(
                "decode_opt_trunc",
                decode_psi_optimization_execution_record(slice),
            );
            assert_wire_rejected("decode_op_evidence_trunc", decode_operation_evidence(slice));
        }
    }
    assert!(started.elapsed().as_secs() < 2);
}

#[test]
fn lying_u32_max_counts_are_rejected_before_allocation() {
    let started = Instant::now();

    // PSICORE\0 with u32::MAX node_count / signature_count / context_count
    for (label, node_count, sig_count, ctx_count) in [
        ("psicore_oom_nodes", u32::MAX, 0u32, 0u32),
        ("psicore_oom_signatures", 0u32, u32::MAX, 0u32),
        ("psicore_oom_context", 0u32, 0u32, u32::MAX),
        ("psicore_half_max_signatures", 0u32, 0x7fff_ffff, 0u32),
    ] {
        let mut bytes = Vec::new();
        bytes.extend_from_slice(b"PSICORE\0");
        bytes.extend_from_slice(&5u16.to_le_bytes()); // format marker
        bytes.extend_from_slice(&0u32.to_le_bytes()); // level arity
        bytes.extend_from_slice(&node_count.to_le_bytes());
        bytes.extend_from_slice(&sig_count.to_le_bytes());
        bytes.extend_from_slice(&ctx_count.to_le_bytes());
        assert_wire_rejected(label, decode_mathematical_proof_evidence(&bytes));
    }

    // PSISUM\0\0 with identity_count = 0 or u32::MAX
    for (label, identity_count) in [
        ("psisum_zero_identities", 0u32),
        ("psisum_u32_max_identities", u32::MAX),
        ("psisum_half_max_identities", 0x7fff_ffff),
    ] {
        let mut bytes = Vec::new();
        bytes.extend_from_slice(INTERFACE_SUMMARY_MAGIC);
        bytes.extend_from_slice(&INTERFACE_SUMMARY_FORMAT_MARKER.to_le_bytes());
        bytes.extend_from_slice(&1u16.to_le_bytes()); // vocabulary marker
        bytes.extend_from_slice(&[0x11u8; 32]); // semantic fingerprint
        bytes.extend_from_slice(&[0x22u8; 32]); // abi digest
        bytes.extend_from_slice(&identity_count.to_le_bytes());
        assert_wire_rejected(label, decode_interface_summary(&bytes));
    }

    // PSIDBG\0\0 with u32::MAX file_count or site_count
    let empty_module = terminal_psi::TerminalModule::declarations();
    for (label, file_count, site_count) in [
        ("psidbg_u32_max_files", u32::MAX, 0u32),
        ("psidbg_u32_max_sites", 0u32, u32::MAX),
    ] {
        let mut bytes = Vec::new();
        bytes.extend_from_slice(b"PSIDBG\0\0");
        bytes.extend_from_slice(&1u16.to_le_bytes()); // format marker
        bytes.extend_from_slice(&1u16.to_le_bytes()); // vocab marker
        bytes.extend_from_slice(&[0x33u8; 32]); // program fingerprint
        bytes.extend_from_slice(&file_count.to_le_bytes());
        bytes.extend_from_slice(&site_count.to_le_bytes());
        assert_wire_rejected(label, decode_debug_map(&empty_module, &bytes));
    }

    // PSIOP\0\0\0 with u32::MAX seal count
    let mut op_bytes = Vec::new();
    op_bytes.extend_from_slice(b"PSIOP\0\0\0");
    op_bytes.extend_from_slice(&1u16.to_le_bytes());
    op_bytes.extend_from_slice(&1u16.to_le_bytes());
    op_bytes.extend_from_slice(&[0x44u8; 32]);
    op_bytes.extend_from_slice(&u32::MAX.to_le_bytes());
    assert_wire_rejected("psiop_u32_max_seals", decode_operation_evidence(&op_bytes));

    assert!(started.elapsed().as_secs() < 2);
}

#[test]
fn psicore_rejects_self_referential_out_of_range_invalid_tags_deep_levels_and_trailing_garbage() {
    let started = Instant::now();

    // 1. Self-referential / cyclic term table: row 0 is Apply { function: 0, argument: 0 }
    let mut cyclic = Vec::new();
    cyclic.extend_from_slice(b"PSICORE\0");
    cyclic.extend_from_slice(&5u16.to_le_bytes());
    cyclic.extend_from_slice(&0u32.to_le_bytes());
    cyclic.extend_from_slice(&1u32.to_le_bytes()); // 1 node
    cyclic.push(5); // Apply tag
    cyclic.extend_from_slice(&0u32.to_le_bytes()); // self-reference to row 0!
    cyclic.extend_from_slice(&0u32.to_le_bytes());
    assert_wire_rejected(
        "psicore_self_referential_row",
        decode_mathematical_proof_evidence(&cyclic),
    );

    // 2. Out-of-range root index
    let mut bad_root = Vec::new();
    bad_root.extend_from_slice(b"PSICORE\0");
    bad_root.extend_from_slice(&5u16.to_le_bytes());
    bad_root.extend_from_slice(&0u32.to_le_bytes());
    bad_root.extend_from_slice(&1u32.to_le_bytes()); // 1 node: Two
    bad_root.push(10);
    bad_root.extend_from_slice(&0u32.to_le_bytes()); // 0 signatures
    bad_root.extend_from_slice(&0u32.to_le_bytes()); // 0 context
    bad_root.extend_from_slice(&99u32.to_le_bytes()); // out-of-range term root
    bad_root.extend_from_slice(&0u32.to_le_bytes());
    assert_wire_rejected(
        "psicore_out_of_range_root",
        decode_mathematical_proof_evidence(&bad_root),
    );

    // 3. Invalid term tag (0xff)
    let mut bad_tag = Vec::new();
    bad_tag.extend_from_slice(b"PSICORE\0");
    bad_tag.extend_from_slice(&5u16.to_le_bytes());
    bad_tag.extend_from_slice(&0u32.to_le_bytes());
    bad_tag.extend_from_slice(&1u32.to_le_bytes());
    bad_tag.push(0xff);
    assert_wire_rejected(
        "psicore_invalid_term_tag",
        decode_mathematical_proof_evidence(&bad_tag),
    );

    // 4. Trailing garbage after a valid PSICORE\0 payload
    let mut trailing = Vec::new();
    trailing.extend_from_slice(b"PSICORE\0");
    trailing.extend_from_slice(&5u16.to_le_bytes());
    trailing.extend_from_slice(&0u32.to_le_bytes());
    trailing.extend_from_slice(&2u32.to_le_bytes()); // Two, TwoZero
    trailing.push(10);
    trailing.push(11);
    trailing.extend_from_slice(&0u32.to_le_bytes()); // 0 signatures
    trailing.extend_from_slice(&0u32.to_le_bytes()); // 0 context
    trailing.extend_from_slice(&1u32.to_le_bytes()); // term = TwoZero
    trailing.extend_from_slice(&0u32.to_le_bytes()); // expected = Two
    trailing.push(0xde); // trailing garbage byte
    assert_wire_rejected(
        "psicore_trailing_garbage",
        decode_mathematical_proof_evidence(&trailing),
    );

    // 5. Deep prefix-order Level::Successor chain (5000 nested tags) on 1 MiB stack:
    //    must decode + drop iteratively with zero stack overflow.
    let mut deep_level = Vec::new();
    deep_level.extend_from_slice(b"PSICORE\0");
    deep_level.extend_from_slice(&5u16.to_le_bytes());
    deep_level.extend_from_slice(&0u32.to_le_bytes());
    deep_level.extend_from_slice(&1u32.to_le_bytes()); // 1 node
    deep_level.push(2); // Sort
    deep_level.push(1); // Sort::Type
    deep_level.extend(std::iter::repeat_n(3u8, 5000)); // 5000x Level::Successor
    deep_level.push(1); // Level::Constant
    deep_level.extend_from_slice(&0u32.to_le_bytes());
    deep_level.extend_from_slice(&0u32.to_le_bytes()); // 0 signatures
    deep_level.extend_from_slice(&0u32.to_le_bytes()); // 0 context
    deep_level.extend_from_slice(&0u32.to_le_bytes()); // term
    deep_level.extend_from_slice(&0u32.to_le_bytes()); // expected
    let handle = std::thread::Builder::new()
        .name("psicore-deep-level".into())
        .stack_size(1024 * 1024)
        .spawn(move || {
            let decoded = decode_mathematical_proof_evidence(&deep_level)
                .expect("valid 5000-deep Level chain should decode and drop iteratively");
            drop(decoded);
        })
        .expect("spawn deep-level worker");
    handle
        .join()
        .expect("deep Level decode/drop must not overflow stack");

    assert!(started.elapsed().as_secs() < 2);
}
