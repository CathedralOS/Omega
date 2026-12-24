// Fail-closed disk persistence for Tier 6A prior verified proof records (`OMGPPR01`).
//
// Stores the prior compilation's compiler binary identity, `declarations_digest`,
// 64-byte-aligned Section 6 v2 `PSIALN\0\0` table, per-machine `content_sha256`
// digests, obligation lengths, two-edge reverse CSR tables (`abi_rev` and
// `body_rev`), and canonical `PSIOEVD\0` evidence seals under a trailing BLAKE3
// integrity commitment. Any missing, truncated, tampered, or mismatched record
// fails closed to `None` (full recheck).

use std::path::{Path, PathBuf};
use std::sync::{Mutex, OnceLock};

use arena::{CsrBuilder, CsrTable};
use lowered_program_to_checked_program::PriorVerifiedProofSet;
use terminal_codec::{
    AlignedMachineSummaryBuffer, InterfaceSummaryTrustPolicy, SemanticFingerprint,
    TerminalPsiIdentity, TrustedInterfaceArtifact, decode_operation_evidence,
    encode_operation_evidence,
};
use terminal_psi::VocabularyMarker;
use wire::crypto::blake3;

const PRIOR_PROOF_MAGIC: &[u8; 8] = b"OMGPPR01";
const PRIOR_PROOF_VERSION: u16 = 2;
const PRIOR_PROOF_HEADER_BYTES: usize = 8 + 2 + 2 + 4 + 32 + 32 + 32 + 4 + 4 + 4 + 4 + 8 + 8;
const PRIOR_PROOF_TRAILER_BYTES: usize = 32;
const PRIOR_PROOF_DIGEST_DOMAIN: &[u8] = b"omega-tier6a-prior-proof-envelope-v1\0";
const MAX_PRIOR_PROOF_BYTES: u64 = 256 * 1024 * 1024;

static ACTIVE_PRIOR_PROOF_PATH: OnceLock<Mutex<Option<PathBuf>>> = OnceLock::new();

fn active_path_slot() -> &'static Mutex<Option<PathBuf>> {
    ACTIVE_PRIOR_PROOF_PATH.get_or_init(|| Mutex::new(None))
}

/// Configures the active prior-proof artifact path for the current CLI
/// invocation (`None` disables reading and writing, e.g. under `--verify`).
pub fn set_active_prior_proof_path(path: Option<PathBuf>) {
    if let Ok(mut guard) = active_path_slot().lock() {
        *guard = path;
    }
}

/// Returns the active prior-proof artifact path configured by the CLI, if any.
pub fn active_prior_proof_path() -> Option<PathBuf> {
    active_path_slot()
        .lock()
        .ok()
        .and_then(|guard| guard.clone())
}

/// Computes the deterministic prior-proof artifact path for a build or check.
///
/// Uses `build_dir` when explicitly supplied; otherwise keeps the record under
/// the OS temporary directory keyed by the canonical root path hash so `--check`
/// never pollutes the project tree.
pub fn default_prior_proof_path(
    root_path: &Path,
    build_dir: Option<&Path>,
    target_label: &str,
) -> PathBuf {
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"omega-tier6a-prior-proof-path-v1\0");
    let canonical = std::fs::canonicalize(root_path).unwrap_or_else(|_| root_path.to_path_buf());
    hasher.update(canonical.to_string_lossy().as_bytes());
    hasher.update(b"\0");
    hasher.update(target_label.as_bytes());
    let digest = *hasher.finalize().as_bytes();
    let mut hex = String::with_capacity(32);
    const HEX: &[u8; 16] = b"0123456789abcdef";
    for &byte in &digest[..16] {
        hex.push(HEX[(byte >> 4) as usize] as char);
        hex.push(HEX[(byte & 0x0f) as usize] as char);
    }
    match build_dir {
        Some(dir) => dir.join(format!("omega-prior-proof-{hex}.bin")),
        None => std::env::temp_dir()
            .join("omega-prior-proof")
            .join(format!("{hex}.bin")),
    }
}

fn current_compiler_identity_bytes() -> [u8; 32] {
    compiler_identity::compiler_identity()
}

fn compute_envelope_digest(body: &[u8]) -> [u8; 32] {
    let mut hasher = blake3::Hasher::new();
    hasher.update(PRIOR_PROOF_DIGEST_DOMAIN);
    hasher.update(body);
    *hasher.finalize().as_bytes()
}

fn read_u16_le(bytes: &[u8], offset: usize) -> Option<u16> {
    let slice = bytes.get(offset..offset + 2)?;
    Some(u16::from_le_bytes([slice[0], slice[1]]))
}

fn read_u32_le(bytes: &[u8], offset: usize) -> Option<u32> {
    let slice = bytes.get(offset..offset + 4)?;
    Some(u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]))
}

fn read_u64_le(bytes: &[u8], offset: usize) -> Option<u64> {
    let slice = bytes.get(offset..offset + 8)?;
    Some(u64::from_le_bytes([
        slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
    ]))
}

fn read_bytes32(bytes: &[u8], offset: usize) -> Option<[u8; 32]> {
    let slice = bytes.get(offset..offset + 32)?;
    let mut out = [0u8; 32];
    out.copy_from_slice(slice);
    Some(out)
}

fn write_csr_u32(out: &mut Vec<u8>, table: &CsrTable<u32>) {
    let row_count = table.row_count() as u32;
    for row_index in 0..row_count {
        let count = table.row(row_index).len() as u32;
        out.extend_from_slice(&count.to_le_bytes());
    }
    for &item in table.items() {
        out.extend_from_slice(&item.to_le_bytes());
    }
}

fn read_csr_u32(
    bytes: &[u8],
    offset: &mut usize,
    machine_count: u32,
    item_count: usize,
) -> Option<CsrTable<u32>> {
    let count_bytes = (machine_count as usize).checked_mul(4)?;
    let counts_end = offset.checked_add(count_bytes)?;
    let counts_slice = bytes.get(*offset..counts_end)?;
    *offset = counts_end;

    let mut builder = CsrBuilder::new(machine_count);
    let mut row_counts = Vec::with_capacity(machine_count as usize);
    let mut total = 0usize;
    for row_index in 0..(machine_count as usize) {
        let count = read_u32_le(counts_slice, row_index * 4)?;
        total = total.checked_add(count as usize)?;
        row_counts.push(count);
        for _ in 0..count {
            builder.count(row_index as u32).ok()?;
        }
    }
    if total != item_count {
        return None;
    }

    let items_bytes = item_count.checked_mul(4)?;
    let items_end = offset.checked_add(items_bytes)?;
    let items_slice = bytes.get(*offset..items_end)?;
    *offset = items_end;

    let mut fill = builder.start_fill::<u32>().ok()?;
    let mut cursor = 0usize;
    for (row_index, &count) in row_counts.iter().enumerate() {
        for _ in 0..count {
            let item = read_u32_le(items_slice, cursor * 4)?;
            fill.push(row_index as u32, item).ok()?;
            cursor += 1;
        }
    }
    fill.finish().ok()
}

fn write_csr_u8(out: &mut Vec<u8>, table: &CsrTable<u8>) {
    let row_count = table.row_count() as u32;
    for row_index in 0..row_count {
        let count = table.row(row_index).len() as u32;
        out.extend_from_slice(&count.to_le_bytes());
    }
    out.extend_from_slice(table.items());
}

fn read_csr_u8(
    bytes: &[u8],
    offset: &mut usize,
    machine_count: u32,
    item_count: usize,
) -> Option<CsrTable<u8>> {
    let count_bytes = (machine_count as usize).checked_mul(4)?;
    let counts_end = offset.checked_add(count_bytes)?;
    let counts_slice = bytes.get(*offset..counts_end)?;
    *offset = counts_end;

    let mut builder = CsrBuilder::new(machine_count);
    let mut row_counts = Vec::with_capacity(machine_count as usize);
    let mut total = 0usize;
    for row_index in 0..(machine_count as usize) {
        let count = read_u32_le(counts_slice, row_index * 4)?;
        total = total.checked_add(count as usize)?;
        row_counts.push(count);
        for _ in 0..count {
            builder.count(row_index as u32).ok()?;
        }
    }
    if total != item_count {
        return None;
    }

    let items_end = offset.checked_add(item_count)?;
    let items_slice = bytes.get(*offset..items_end)?;
    *offset = items_end;

    let mut fill = builder.start_fill::<u8>().ok()?;
    let mut cursor = 0usize;
    for (row_index, &count) in row_counts.iter().enumerate() {
        for _ in 0..count {
            let item = *items_slice.get(cursor)?;
            if item > 1 {
                return None;
            }
            fill.push(row_index as u32, item).ok()?;
            cursor += 1;
        }
    }
    fill.finish().ok()
}

/// Encodes a verified [`PriorVerifiedProofSet`] into the canonical `OMGPPR01`
/// envelope bound to this compiler binary's identity.
pub fn encode_prior_proof_artifact(proof: &PriorVerifiedProofSet) -> Option<Vec<u8>> {
    encode_prior_proof_artifact_inner(proof, 0)
}

fn encode_prior_proof_artifact_inner(proof: &PriorVerifiedProofSet, depth: u8) -> Option<Vec<u8>> {
    if depth > 1 {
        return None;
    }
    let aligned_bytes = proof.aligned_summaries.as_bytes();
    let evidence_bytes = match &proof.evidence_seals {
        Some(seals) => encode_operation_evidence(seals).ok()?,
        None => Vec::new(),
    };
    let pass2_bytes = match &proof.pass2 {
        Some(nested) => Some(encode_prior_proof_artifact_inner(nested, depth + 1)?),
        None => None,
    };
    let machine_count = u32::try_from(proof.content_digests.len()).ok()?;
    let abi_rev_items_len = u32::try_from(proof.abi_rev.items().len()).ok()?;
    let body_rev_items_len = u32::try_from(proof.body_rev.items().len()).ok()?;
    let rank_items_len = u32::try_from(proof.rank_comparisons.items().len()).ok()?;
    let compiler_id = current_compiler_identity_bytes();

    let pass2_extra = pass2_bytes.as_ref().map_or(1, |bytes| 1 + 8 + bytes.len());
    let estimated = PRIOR_PROOF_HEADER_BYTES
        + aligned_bytes.len()
        + proof.content_digests.len() * 32
        + proof.obligations_lens.len() * 4
        + (proof.abi_rev.row_count() + proof.abi_rev.items().len()) * 4
        + (proof.body_rev.row_count() + proof.body_rev.items().len()) * 4
        + proof.rank_comparisons.row_count() * 4
        + proof.rank_comparisons.items().len()
        + evidence_bytes.len()
        + pass2_extra
        + PRIOR_PROOF_TRAILER_BYTES;
    let mut out = Vec::with_capacity(estimated);
    out.extend_from_slice(PRIOR_PROOF_MAGIC);
    out.extend_from_slice(&PRIOR_PROOF_VERSION.to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&compiler_id);
    out.extend_from_slice(&proof.declarations_digest);
    out.extend_from_slice(&proof.program_fingerprint);
    out.extend_from_slice(&machine_count.to_le_bytes());
    out.extend_from_slice(&abi_rev_items_len.to_le_bytes());
    out.extend_from_slice(&body_rev_items_len.to_le_bytes());
    out.extend_from_slice(&rank_items_len.to_le_bytes());
    out.extend_from_slice(&(aligned_bytes.len() as u64).to_le_bytes());
    out.extend_from_slice(&(evidence_bytes.len() as u64).to_le_bytes());

    out.extend_from_slice(aligned_bytes);
    for digest in &proof.content_digests {
        out.extend_from_slice(digest);
    }
    for &len in &proof.obligations_lens {
        out.extend_from_slice(&len.to_le_bytes());
    }
    write_csr_u32(&mut out, &proof.abi_rev);
    write_csr_u32(&mut out, &proof.body_rev);
    write_csr_u8(&mut out, &proof.rank_comparisons);
    out.extend_from_slice(&evidence_bytes);
    match pass2_bytes {
        Some(bytes) => {
            out.push(1);
            out.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
            out.extend_from_slice(&bytes);
        }
        None => out.push(0),
    }

    let digest = compute_envelope_digest(&out);
    out.extend_from_slice(&digest);
    Some(out)
}

/// Decodes and cryptographically verifies an `OMGPPR01` prior-proof envelope,
/// returning `None` (fail closed to full recheck) on any mismatch or corruption.
pub fn decode_prior_proof_artifact(bytes: &[u8]) -> Option<PriorVerifiedProofSet> {
    decode_prior_proof_artifact_inner(bytes, 0)
}

fn decode_prior_proof_artifact_inner(bytes: &[u8], depth: u8) -> Option<PriorVerifiedProofSet> {
    if depth > 1 {
        return None;
    }
    if bytes.len() < PRIOR_PROOF_HEADER_BYTES + PRIOR_PROOF_TRAILER_BYTES {
        return None;
    }
    let body_len = bytes.len() - PRIOR_PROOF_TRAILER_BYTES;
    let (body, trailer) = bytes.split_at(body_len);
    if &body[0..8] != PRIOR_PROOF_MAGIC {
        return None;
    }
    if read_u16_le(body, 8)? != PRIOR_PROOF_VERSION {
        return None;
    }
    if read_u16_le(body, 10)? != 0 || read_u32_le(body, 12)? != 0 {
        return None;
    }
    if compute_envelope_digest(body) != trailer {
        return None;
    }
    let compiler_id = read_bytes32(body, 16)?;
    if compiler_id != current_compiler_identity_bytes() {
        return None;
    }
    let declarations_digest = read_bytes32(body, 48)?;
    let program_fingerprint = read_bytes32(body, 80)?;
    let machine_count = read_u32_le(body, 112)?;
    let abi_rev_items_len = read_u32_le(body, 116)? as usize;
    let body_rev_items_len = read_u32_le(body, 120)? as usize;
    let rank_items_len = read_u32_le(body, 124)? as usize;
    let aligned_summary_len = usize::try_from(read_u64_le(body, 128)?).ok()?;
    let evidence_seals_len = usize::try_from(read_u64_le(body, 136)?).ok()?;

    let mut offset = PRIOR_PROOF_HEADER_BYTES;
    let aligned_end = offset.checked_add(aligned_summary_len)?;
    let aligned_slice = body.get(offset..aligned_end)?;
    offset = aligned_end;

    // Verify PSIALN\0\0 header and table digests strictly before trusting it.
    if aligned_slice.len() < 128 {
        return None;
    }
    let vocab_raw = read_u16_le(aligned_slice, 10)?;
    let vocab = VocabularyMarker::new(vocab_raw)?;
    let header_fp = read_bytes32(aligned_slice, 16)?;
    let header_abi = read_bytes32(aligned_slice, 48)?;
    let header_content = read_bytes32(aligned_slice, 80)?;
    if header_fp != program_fingerprint {
        return None;
    }
    let trust_policy = InterfaceSummaryTrustPolicy::authorize_exact(TrustedInterfaceArtifact {
        semantic: TerminalPsiIdentity {
            vocabulary_marker: vocab,
            program_fingerprint: SemanticFingerprint::from_bytes(program_fingerprint),
        },
        expected_abi_hash: terminal_codec::InterfaceAbiDigest::from_bytes(header_abi),
        expected_content_sha256: terminal_codec::InterfaceContentDigest::from_bytes(header_content),
    });
    let aligned_summaries =
        AlignedMachineSummaryBuffer::from_bytes_verified(aligned_slice, &trust_policy).ok()?;

    let digests_bytes = (machine_count as usize).checked_mul(32)?;
    let digests_end = offset.checked_add(digests_bytes)?;
    let digests_slice = body.get(offset..digests_end)?;
    offset = digests_end;
    let mut content_digests = Vec::with_capacity(machine_count as usize);
    for index in 0..(machine_count as usize) {
        content_digests.push(read_bytes32(digests_slice, index * 32)?);
    }

    let obl_bytes = (machine_count as usize).checked_mul(4)?;
    let obl_end = offset.checked_add(obl_bytes)?;
    let obl_slice = body.get(offset..obl_end)?;
    offset = obl_end;
    let mut obligations_lens = Vec::with_capacity(machine_count as usize);
    for index in 0..(machine_count as usize) {
        obligations_lens.push(read_u32_le(obl_slice, index * 4)?);
    }

    let abi_rev = read_csr_u32(body, &mut offset, machine_count, abi_rev_items_len)?;
    let body_rev = read_csr_u32(body, &mut offset, machine_count, body_rev_items_len)?;
    let rank_comparisons = read_csr_u8(body, &mut offset, machine_count, rank_items_len)?;

    let evidence_end = offset.checked_add(evidence_seals_len)?;
    let evidence_slice = body.get(offset..evidence_end)?;
    offset = evidence_end;
    let evidence_seals = if evidence_slice.is_empty() {
        None
    } else {
        Some(decode_operation_evidence(evidence_slice).ok()?)
    };

    let has_pass2 = *body.get(offset)?;
    offset += 1;
    let pass2 = match has_pass2 {
        0 => None,
        1 => {
            if depth >= 1 {
                return None;
            }
            let pass2_len = usize::try_from(read_u64_le(body, offset)?).ok()?;
            offset = offset.checked_add(8)?;
            let pass2_end = offset.checked_add(pass2_len)?;
            let pass2_slice = body.get(offset..pass2_end)?;
            offset = pass2_end;
            Some(Box::new(decode_prior_proof_artifact_inner(
                pass2_slice,
                depth + 1,
            )?))
        }
        _ => return None,
    };
    if offset != body.len() {
        return None;
    }

    Some(PriorVerifiedProofSet {
        declarations_digest,
        program_fingerprint,
        aligned_summaries,
        content_digests,
        obligations_lens,
        abi_rev,
        body_rev,
        rank_comparisons,
        evidence_seals,
        pass2,
    })
}

/// Loads and verifies a prior-proof artifact from `path`, failing closed to `None`.
pub fn load_prior_proof_artifact(path: &Path) -> Option<PriorVerifiedProofSet> {
    let metadata = std::fs::metadata(path).ok()?;
    if !metadata.is_file() || metadata.len() > MAX_PRIOR_PROOF_BYTES {
        return None;
    }
    let bytes = std::fs::read(path).ok()?;
    decode_prior_proof_artifact(&bytes)
}

/// Atomically writes `proof` to `path` (temp sibling + rename).
pub fn store_prior_proof_artifact(path: &Path, proof: &PriorVerifiedProofSet) -> bool {
    let Some(bytes) = encode_prior_proof_artifact(proof) else {
        return false;
    };
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
        && std::fs::create_dir_all(parent).is_err()
    {
        return false;
    }
    let temp_path = path.with_extension(format!("tmp.{}", std::process::id()));
    if std::fs::write(&temp_path, &bytes).is_err() {
        let _ = std::fs::remove_file(&temp_path);
        return false;
    }
    if std::fs::rename(&temp_path, path).is_err() {
        let _ = std::fs::remove_file(&temp_path);
        return false;
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use terminal_codec::{
        InterfaceContentDigest, InterfaceSummarySection, MachineSummary,
        compute_interface_abi_hash, encode_aligned_machine_summaries,
    };

    fn make_csr_u32(rows: &[&[u32]]) -> CsrTable<u32> {
        let mut builder = CsrBuilder::new(rows.len() as u32);
        for (row_index, items) in rows.iter().enumerate() {
            for _ in *items {
                builder.count(row_index as u32).expect("count");
            }
        }
        let mut fill = builder.start_fill::<u32>().expect("fill");
        for (row_index, items) in rows.iter().enumerate() {
            for &item in *items {
                fill.push(row_index as u32, item).expect("push");
            }
        }
        fill.finish().expect("finish")
    }

    fn make_csr_u8(rows: &[&[u8]]) -> CsrTable<u8> {
        let mut builder = CsrBuilder::new(rows.len() as u32);
        for (row_index, items) in rows.iter().enumerate() {
            for _ in *items {
                builder.count(row_index as u32).expect("count");
            }
        }
        let mut fill = builder.start_fill::<u8>().expect("fill");
        for (row_index, items) in rows.iter().enumerate() {
            for &item in *items {
                fill.push(row_index as u32, item).expect("push");
            }
        }
        fill.finish().expect("finish")
    }

    fn sample_proof(seed: u8, with_pass2: bool) -> PriorVerifiedProofSet {
        let declarations_digest = [seed; 32];
        let program_fingerprint = [seed.wrapping_add(1); 32];
        let content_digest = [seed.wrapping_add(2); 32];
        let summaries = vec![MachineSummary {
            decl_id: 1,
            reaches_mask: 0,
            write_frame: 0,
            ret_lo: 0,
            ret_hi: 0,
            abi_hash: 42,
            crashes_mask: 0,
            flags: 0,
            frame_bytes: 0,
            code_offset: 0,
        }];
        let identities = vec![String::new()];
        let abi_hash = compute_interface_abi_hash(&identities, &[], &[], &[], &summaries);
        let section = InterfaceSummarySection {
            semantic: TerminalPsiIdentity {
                vocabulary_marker: VocabularyMarker::CURRENT,
                program_fingerprint: SemanticFingerprint::from_bytes(program_fingerprint),
            },
            abi_hash,
            content_sha256: InterfaceContentDigest::from_bytes(content_digest),
            identities,
            public_decls: Vec::new(),
            public_types: Vec::new(),
            public_fields: Vec::new(),
            machine_summaries: summaries,
            machine_content_digests: vec![InterfaceContentDigest::from_bytes(content_digest)],
        };
        let aligned_summaries =
            encode_aligned_machine_summaries(&section).expect("aligned summary encoding");
        let pass2 = with_pass2.then(|| Box::new(sample_proof(seed.wrapping_add(10), false)));
        PriorVerifiedProofSet {
            declarations_digest,
            program_fingerprint,
            aligned_summaries,
            content_digests: vec![content_digest],
            obligations_lens: vec![7],
            abi_rev: make_csr_u32(&[&[]]),
            body_rev: make_csr_u32(&[&[]]),
            rank_comparisons: make_csr_u8(&[&[0, 1]]),
            evidence_seals: None,
            pass2,
        }
    }

    fn resign_envelope(body: &mut Vec<u8>) -> Vec<u8> {
        let digest = compute_envelope_digest(body);
        body.extend_from_slice(&digest);
        std::mem::take(body)
    }

    #[test]
    fn prior_proof_v2_round_trips_with_ranks_and_pass2() {
        let proof = sample_proof(0x11, true);
        let encoded = encode_prior_proof_artifact(&proof).expect("encode");
        let decoded = decode_prior_proof_artifact(&encoded).expect("decode");
        assert_eq!(decoded.declarations_digest, proof.declarations_digest);
        assert_eq!(decoded.program_fingerprint, proof.program_fingerprint);
        assert_eq!(decoded.content_digests, proof.content_digests);
        assert_eq!(decoded.obligations_lens, proof.obligations_lens);
        assert_eq!(decoded.rank_comparisons.row(0), &[0, 1]);
        let pass2 = decoded.pass2.expect("nested pass2");
        assert_eq!(pass2.declarations_digest, [0x1b; 32]);
        assert_eq!(pass2.rank_comparisons.row(0), &[0, 1]);
        assert!(pass2.pass2.is_none());
    }

    #[test]
    fn prior_proof_rejects_tamper_truncation_version_and_compiler_id() {
        let proof = sample_proof(0x22, false);
        let encoded = encode_prior_proof_artifact(&proof).expect("encode");

        // Tampered payload byte.
        let mut tampered = encoded.clone();
        tampered[PRIOR_PROOF_HEADER_BYTES + 16] ^= 0xFF;
        assert!(decode_prior_proof_artifact(&tampered).is_none());

        // Truncated envelope.
        assert!(decode_prior_proof_artifact(&encoded[..encoded.len() - 1]).is_none());

        // Trailing extra byte.
        let mut trailing = encoded.clone();
        trailing.push(0);
        assert!(decode_prior_proof_artifact(&trailing).is_none());

        // Bad magic (re-signed).
        let mut bad_magic = encoded[..encoded.len() - PRIOR_PROOF_TRAILER_BYTES].to_vec();
        bad_magic[0] = b'X';
        assert!(decode_prior_proof_artifact(&resign_envelope(&mut bad_magic)).is_none());

        // Old version 1 (re-signed).
        let mut old_version = encoded[..encoded.len() - PRIOR_PROOF_TRAILER_BYTES].to_vec();
        old_version[8..10].copy_from_slice(&1u16.to_le_bytes());
        assert!(decode_prior_proof_artifact(&resign_envelope(&mut old_version)).is_none());

        // Mismatched compiler identity (re-signed).
        let mut bad_compiler = encoded[..encoded.len() - PRIOR_PROOF_TRAILER_BYTES].to_vec();
        bad_compiler[16] ^= 0x01;
        assert!(decode_prior_proof_artifact(&resign_envelope(&mut bad_compiler)).is_none());

        // Nested pass2 depth > 1 rejected on encode.
        let mut deep = sample_proof(0x33, true);
        if let Some(p2) = deep.pass2.as_mut() {
            p2.pass2 = Some(Box::new(sample_proof(0x44, false)));
        }
        assert!(encode_prior_proof_artifact(&deep).is_none());
    }

    #[test]
    fn default_prior_proof_path_honors_build_dir_and_temp_dir() {
        let root = Path::new("source/subsystems/interpreter/build.omg");
        let build_dir = Path::new("custom-build");
        let pinned = default_prior_proof_path(root, Some(build_dir), "windows_x86_64");
        assert!(pinned.starts_with(build_dir));
        let isolated = default_prior_proof_path(root, None, "windows_x86_64");
        assert!(isolated.starts_with(std::env::temp_dir().join("omega-prior-proof")));
        assert_ne!(
            default_prior_proof_path(root, Some(build_dir), "windows_x86_64"),
            default_prior_proof_path(root, Some(build_dir), "linux_x86_64"),
        );
    }
}
