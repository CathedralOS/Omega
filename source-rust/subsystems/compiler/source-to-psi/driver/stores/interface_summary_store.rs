// Fail-closed in-process store for verified modular `.psi` Section 6 interface summaries (`PSISUM\0\0` and 64-byte-aligned `PSIALN\0\0`).

#![forbid(unsafe_code)]

use std::cmp::Ordering;
use std::sync::{Arc, Mutex, OnceLock};
use worker_budget::prelude::*;

use checked_program_to_psi::Section6InterfaceBundle;
use symbol_resolved_trees::side_table::{
    ImportedDeclarationKind, ImportedInterfaceSummary, ImportedMachineSummary,
    ImportedPublicDeclaration,
};
use terminal_codec::{
    AdmittedInterfaceSummary, AlignedMachineSummaryBuffer, AlignedMachineSummaryView,
    InterfaceSummaryError, InterfaceSummaryTrustPolicy, PsiLoadLimits, PublicDeclKind,
    TrustedInterfaceArtifact, load_psi_interface_summary,
};

const KEY_DOMAIN: &[u8] = b"omega-psi-section6-package-key-v1";

const PARALLEL_HASH_CHUNK_BYTES: usize = 1 << 20;

/// Identity of this compiler build, including its host target.
pub fn compiler_binary_identity() -> &'static str {
    static ID: OnceLock<String> = OnceLock::new();
    ID.get_or_init(|| {
        format!(
            "{}-{}-{}",
            format_hex_digest(&compiler_identity::compiler_identity()),
            std::env::consts::OS,
            std::env::consts::ARCH
        )
    })
}

fn digest_with_workers(domain: &[u8], segments: &[&[u8]], parallel: bool) -> [u8; 32] {
    let mut hasher = wire::crypto::blake3::Hasher::new();
    hasher.update(&(domain.len() as u64).to_le_bytes());
    hasher.update(domain);
    for segment in segments {
        hasher.update(&(segment.len() as u64).to_le_bytes());
        // The `1u8` / `0u8` mode byte separates chunked leaf-folding from
        // direct hashing so the two representations can never collide.
        if segment.len() >= PARALLEL_HASH_CHUNK_BYTES * 2 {
            hasher.update(&[1u8]);
            if parallel {
                let leaf_digests: Vec<[u8; 32]> = segment
                    .par_chunks(PARALLEL_HASH_CHUNK_BYTES)
                    .map(|chunk| *wire::crypto::blake3::hash(chunk).as_bytes())
                    .collect();
                for leaf in &leaf_digests {
                    hasher.update(leaf);
                }
            } else {
                for chunk in segment.chunks(PARALLEL_HASH_CHUNK_BYTES) {
                    hasher.update(wire::crypto::blake3::hash(chunk).as_bytes());
                }
            }
        } else {
            hasher.update(&[0u8]);
            hasher.update(segment);
        }
    }
    *hasher.finalize().as_bytes()
}

/// Domain-separated, length-prefixed BLAKE3 commitment for interface-summary
/// keys and payload integrity checks.
///
/// Segments of at least two chunks (`>= 2 MiB`) hash fixed 1 MiB leaves (in
/// parallel when multiple workers are available) and fold those leaf digests
/// in order, so the output is identical regardless of worker count.
pub fn core_artifact_digest(domain: &[u8], segments: &[&[u8]]) -> [u8; 32] {
    digest_with_workers(domain, segments, worker_budget::current_workers() > 1)
}

fn format_hex_digest(digest: &[u8; 32]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(64);
    for &byte in digest {
        out.push(HEX[(byte >> 4) as usize] as char);
        out.push(HEX[(byte & 0x0f) as usize] as char);
    }
    out
}
const MAX_IN_PROCESS_INTERFACES: usize = 256;

/// One upstream source file contributing to an upstream package's cryptographic
/// store key.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct UpstreamSourceUnit<'a> {
    pub relative_path: &'a str,
    pub source_text: &'a str,
}

/// Strongly-typed reason a Section 6 interface lookup or verification failed closed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InterfaceStoreMissReason {
    NotStored,
    SummaryVerificationFailed(InterfaceSummaryError),
    AlignedViewVerificationFailed(InterfaceSummaryError),
    MachineSummaryParityMismatch {
        summary_count: usize,
        aligned_count: usize,
    },
    MachineSummaryRecordMismatch {
        index: usize,
    },
}

/// Outcome of loading or compiling an upstream package's Section 6 interface.
#[derive(Debug, Clone)]
pub enum UpstreamInterfaceLoadOutcome {
    /// Verified Section 6 `PSISUM\0\0` + `PSIALN\0\0` loaded in O(interface size)
    /// without lexing, parsing, or checking upstream bodies.
    StoreHit(Arc<RetainedUpstreamInterface>),
    /// In-process store missed or failed closed (`reason`); caller fell back to
    /// full source compilation and retained the fresh verified Section 6 bundle.
    FallbackFullCompile {
        reason: InterfaceStoreMissReason,
        compiled: Arc<RetainedUpstreamInterface>,
    },
}

impl UpstreamInterfaceLoadOutcome {
    pub fn interface(&self) -> &Arc<RetainedUpstreamInterface> {
        match self {
            Self::StoreHit(interface) => interface,
            Self::FallbackFullCompile { compiled, .. } => compiled,
        }
    }

    pub const fn is_store_hit(&self) -> bool {
        matches!(self, Self::StoreHit(_))
    }
}

/// Verified upstream package Section 6 interface ready for zero-copy `PSIALN\0\0`
/// reads and O(interface size) Stage 02 symbol/summary injection.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RetainedUpstreamInterface {
    pub package_name: Box<str>,
    pub package_key: [u8; 32], // Admitted Section 6 `content_sha256` commitment (or explicit caller key via `admit_section6_interface_bytes`).
    pub admitted: AdmittedInterfaceSummary,
    pub section6_bytes: Vec<u8>, // Verified `PSISUM\0\0` wire bytes.
    pub aligned_summaries: AlignedMachineSummaryBuffer, // 64-byte-aligned `PSIALN\0\0` table for zero-copy views.
    stage02_summary: ImportedInterfaceSummary, // Pre-projected Stage 02 view so hits skip re-walking `admitted`.
}

impl RetainedUpstreamInterface {
    /// Exact host trust commitment for the admitted `PSISUM\0\0` summary.
    pub const fn trust_artifact(&self) -> TrustedInterfaceArtifact {
        let section = self.admitted.section();
        TrustedInterfaceArtifact {
            semantic: section.semantic,
            expected_abi_hash: section.abi_hash,
            expected_content_sha256: section.content_sha256,
        }
    }

    /// Exact host trust commitment for the 64-byte-aligned `PSIALN\0\0` view.
    pub const fn aligned_trust_artifact(&self) -> TrustedInterfaceArtifact {
        self.aligned_summaries.trusted_artifact()
    }

    /// Opens a zero-copy 64-byte-aligned read-only view over `PSIALN\0\0` under `policy`.
    pub fn open_aligned_view(
        &self,
        policy: &InterfaceSummaryTrustPolicy,
    ) -> Result<AlignedMachineSummaryView<'_>, InterfaceSummaryError> {
        AlignedMachineSummaryView::open(self.aligned_summaries.as_bytes(), policy)
    }

    /// Returns the pre-projected Stage 02 [`ImportedInterfaceSummary`] for O(interface size)
    /// symbol indexing without lexing or parsing upstream bodies.
    pub fn stage02_imported_interface(&self) -> &ImportedInterfaceSummary {
        &self.stage02_summary
    }
}

struct StructuralPackageKey {
    package_name_end: usize,
    total_source_bytes: usize,
    fingerprint: u64,
    // Single packed buffer holding `package_name` followed by every
    // `(relative_path, source_text)` pair, sliced via `(path_end, source_end)`.
    packed_text: Arc<str>,
    source_spans: Arc<[(usize, usize)]>,
}

impl StructuralPackageKey {
    fn from_parts(
        package_name: &str,
        total_source_bytes: usize,
        fingerprint: u64,
        ordered: &[UpstreamSourceUnit<'_>],
    ) -> Self {
        let mut packed_len = package_name.len();
        for unit in ordered {
            packed_len = packed_len
                .saturating_add(unit.relative_path.len())
                .saturating_add(unit.source_text.len());
        }
        let mut packed = String::with_capacity(packed_len);
        packed.push_str(package_name);
        let package_name_end = packed.len();
        let mut spans = Vec::with_capacity(ordered.len());
        for unit in ordered {
            packed.push_str(unit.relative_path);
            let path_end = packed.len();
            packed.push_str(unit.source_text);
            let source_end = packed.len();
            spans.push((path_end, source_end));
        }
        Self {
            package_name_end,
            total_source_bytes,
            fingerprint,
            packed_text: Arc::from(packed),
            source_spans: Arc::from(spans),
        }
    }

    #[inline]
    fn package_name(&self) -> &str {
        &self.packed_text[..self.package_name_end]
    }
}

struct RetainedInterfaceSlot {
    key: StructuralPackageKey,
    interface: Arc<RetainedUpstreamInterface>,
}

static IN_PROCESS_INTERFACES: Mutex<Vec<RetainedInterfaceSlot>> = Mutex::new(Vec::new());

/// Clears the in-process Section 6 interface summary table (for tests/benchmarks).
pub fn clear_in_process_interface_summaries() {
    if let Ok(mut entries) = IN_PROCESS_INTERFACES.lock() {
        entries.clear();
    }
}

fn sort_upstream_sources<'a>(
    upstream_sources: &[UpstreamSourceUnit<'a>],
) -> (Vec<UpstreamSourceUnit<'a>>, usize, u64) {
    const MIX_PRIME: u64 = 0x9e37_79b9_7f4a_7c15;
    const FINAL_MIX: u64 = 0xbf58_476d_1ce4_e5b9;
    let mut ordered: Vec<UpstreamSourceUnit<'a>> = upstream_sources.to_vec();
    ordered.sort_by(|left, right| {
        left.relative_path
            .cmp(right.relative_path)
            .then_with(|| left.source_text.cmp(right.source_text))
    });
    let mut total_source_bytes = 0usize;
    let mut state = (ordered.len() as u64).wrapping_mul(MIX_PRIME);
    for unit in &ordered {
        total_source_bytes = total_source_bytes.saturating_add(unit.source_text.len());
        for segment in [unit.relative_path.as_bytes(), unit.source_text.as_bytes()] {
            state = (state ^ (segment.len() as u64))
                .rotate_left(27)
                .wrapping_mul(MIX_PRIME);
            let (word_chunks, tail) = segment.as_chunks::<8>();
            for chunk in word_chunks {
                let word = u64::from_le_bytes(*chunk);
                state = (state ^ word).rotate_left(27).wrapping_mul(MIX_PRIME);
            }
            if !tail.is_empty() {
                let mut tail_bytes = [0u8; 8];
                tail_bytes[..tail.len()].copy_from_slice(tail);
                let word = u64::from_le_bytes(tail_bytes);
                state = (state ^ word).rotate_left(27).wrapping_mul(MIX_PRIME);
            }
        }
    }
    state ^= state >> 30;
    state = state.wrapping_mul(FINAL_MIX);
    let fingerprint = state ^ (state >> 27);
    (ordered, total_source_bytes, fingerprint)
}

fn compare_package_key(
    slot_key: &StructuralPackageKey,
    package_name: &str,
    total_source_bytes: usize,
    fingerprint: u64,
    ordered: &[UpstreamSourceUnit<'_>],
) -> Ordering {
    slot_key
        .package_name()
        .cmp(package_name)
        .then_with(|| slot_key.total_source_bytes.cmp(&total_source_bytes))
        .then_with(|| slot_key.fingerprint.cmp(&fingerprint))
        .then_with(|| slot_key.source_spans.len().cmp(&ordered.len()))
        .then_with(|| {
            let mut cursor = slot_key.package_name_end;
            for (&(path_end, source_end), right) in slot_key.source_spans.iter().zip(ordered.iter())
            {
                let left_path = &slot_key.packed_text[cursor..path_end];
                let left_source = &slot_key.packed_text[path_end..source_end];
                cursor = source_end;
                let ord = left_path
                    .cmp(right.relative_path)
                    .then_with(|| left_source.cmp(right.source_text));
                if ord != Ordering::Equal {
                    return ord;
                }
            }
            Ordering::Equal
        })
}

/// Computes the deterministic cryptographic store key binding compiler identity,
/// package name, and exact sorted upstream source paths and bytes.
pub fn package_interface_source_key(
    package_name: &str,
    upstream_sources: &[UpstreamSourceUnit<'_>],
) -> [u8; 32] {
    let (ordered, _, _) = sort_upstream_sources(upstream_sources);
    let compiler_id = compiler_binary_identity();
    let mut segments: Vec<&[u8]> = Vec::with_capacity(2 + ordered.len() * 2);
    segments.push(compiler_id.as_bytes());
    segments.push(package_name.as_bytes());
    for unit in &ordered {
        segments.push(unit.relative_path.as_bytes());
        segments.push(unit.source_text.as_bytes());
    }
    core_artifact_digest(KEY_DOMAIN, &segments)
}

fn lookup_in_process(
    package_name: &str,
    total_source_bytes: usize,
    fingerprint: u64,
    ordered: &[UpstreamSourceUnit<'_>],
) -> Option<Arc<RetainedUpstreamInterface>> {
    let entries = IN_PROCESS_INTERFACES.lock().ok()?;
    let index = entries
        .binary_search_by(|slot| {
            compare_package_key(
                &slot.key,
                package_name,
                total_source_bytes,
                fingerprint,
                ordered,
            )
        })
        .ok()?;
    Some(Arc::clone(&entries[index].interface))
}

fn insert_in_process_sorted(
    package_name: &str,
    total_source_bytes: usize,
    fingerprint: u64,
    ordered: &[UpstreamSourceUnit<'_>],
    interface: &Arc<RetainedUpstreamInterface>,
) {
    let Ok(mut entries) = IN_PROCESS_INTERFACES.lock() else {
        return;
    };
    match entries.binary_search_by(|slot| {
        compare_package_key(
            &slot.key,
            package_name,
            total_source_bytes,
            fingerprint,
            ordered,
        )
    }) {
        Ok(existing) => {
            entries[existing].interface = Arc::clone(interface);
        }
        Err(insert_index) => {
            let key = StructuralPackageKey::from_parts(
                package_name,
                total_source_bytes,
                fingerprint,
                ordered,
            );
            let slot = RetainedInterfaceSlot {
                key,
                interface: Arc::clone(interface),
            };
            if entries.len() == MAX_IN_PROCESS_INTERFACES {
                // Evict the lowest key and rotate only the prefix below `insert_index`
                // so the sorted table stays bounded without reallocating.
                entries[0] = slot;
                if insert_index > 1 {
                    entries[..insert_index].rotate_left(1);
                }
            } else {
                entries.insert(insert_index, slot);
            }
        }
    }
}

fn project_to_stage02_interface_summary(
    package_name: &str,
    admitted: &AdmittedInterfaceSummary,
    aligned_view: &AlignedMachineSummaryView<'_>,
) -> Result<ImportedInterfaceSummary, InterfaceStoreMissReason> {
    let section = admitted.section();
    if section.machine_summaries.len() != aligned_view.len() {
        return Err(InterfaceStoreMissReason::MachineSummaryParityMismatch {
            summary_count: section.machine_summaries.len(),
            aligned_count: aligned_view.len(),
        });
    }
    let mut declarations = Vec::with_capacity(section.public_decls.len());
    for decl in &section.public_decls {
        let Some(name) = section.identity_text(decl.name_index) else {
            return Err(InterfaceStoreMissReason::SummaryVerificationFailed(
                InterfaceSummaryError::InvalidIdentityIndex(decl.name_index),
            ));
        };
        let kind = match decl.kind {
            PublicDeclKind::Data => ImportedDeclarationKind::Data,
            PublicDeclKind::Machine => ImportedDeclarationKind::Machine,
            PublicDeclKind::Trait => ImportedDeclarationKind::Trait,
            PublicDeclKind::Conformance => ImportedDeclarationKind::Conformance,
            PublicDeclKind::Domain => ImportedDeclarationKind::Domain,
            PublicDeclKind::Const => ImportedDeclarationKind::Const,
            PublicDeclKind::Proposition => ImportedDeclarationKind::Proposition,
        };
        declarations.push(ImportedPublicDeclaration {
            decl_id: decl.decl_id,
            kind,
            name: Box::from(name),
            flags: decl.flags,
            abi_hash: decl.abi_hash,
        });
    }

    let mut machines = Vec::with_capacity(section.machine_summaries.len());
    for (index, (expected_machine, content_digest)) in section
        .machine_summaries
        .iter()
        .zip(section.machine_content_digests.iter())
        .enumerate()
    {
        let Some(aligned_machine) = aligned_view.get(index) else {
            return Err(InterfaceStoreMissReason::MachineSummaryRecordMismatch { index });
        };
        if aligned_machine != *expected_machine {
            return Err(InterfaceStoreMissReason::MachineSummaryRecordMismatch { index });
        }
        machines.push(ImportedMachineSummary {
            decl_id: aligned_machine.decl_id,
            reaches_mask: aligned_machine.reaches_mask,
            write_frame: aligned_machine.write_frame,
            ret_lo: aligned_machine.ret_lo,
            ret_hi: aligned_machine.ret_hi,
            abi_hash: aligned_machine.abi_hash,
            crashes_mask: aligned_machine.crashes_mask,
            flags: aligned_machine.flags,
            frame_bytes: aligned_machine.frame_bytes,
            code_offset: aligned_machine.code_offset,
            content_sha256: *content_digest.as_bytes(),
        });
    }

    Ok(ImportedInterfaceSummary {
        package_name: Box::from(package_name),
        program_fingerprint: *section.semantic.program_fingerprint.as_bytes(),
        abi_hash: *section.abi_hash.as_bytes(),
        content_sha256: *section.content_sha256.as_bytes(),
        declarations,
        machines,
    })
}

/// Strictly verifies raw `PSISUM\0\0` and `PSIALN\0\0` bytes under explicit host
/// trust policies (`stage_trust.md`) and projects them into a
/// [`RetainedUpstreamInterface`] ready for Stage 02 O(interface size) loading.
///
/// Fails closed on any magic, format version, vocabulary marker, alignment,
/// `abi_hash`, `content_sha256`, trust policy, or `MachineSummary` parity error.
pub fn admit_section6_interface_bytes(
    package_name: &str,
    package_key: [u8; 32],
    section6_bytes: &[u8],
    aligned_bytes: &[u8],
    summary_policy: &InterfaceSummaryTrustPolicy,
    aligned_policy: &InterfaceSummaryTrustPolicy,
) -> Result<RetainedUpstreamInterface, InterfaceStoreMissReason> {
    let admitted =
        load_psi_interface_summary(section6_bytes, summary_policy, PsiLoadLimits::default())
            .map_err(InterfaceStoreMissReason::SummaryVerificationFailed)?;
    let aligned_summaries =
        AlignedMachineSummaryBuffer::from_bytes_verified(aligned_bytes, aligned_policy)
            .map_err(InterfaceStoreMissReason::AlignedViewVerificationFailed)?;
    let aligned_view =
        AlignedMachineSummaryView::open(aligned_summaries.as_bytes(), aligned_policy)
            .map_err(InterfaceStoreMissReason::AlignedViewVerificationFailed)?;
    let stage02_summary =
        project_to_stage02_interface_summary(package_name, &admitted, &aligned_view)?;
    Ok(RetainedUpstreamInterface {
        package_name: Box::from(package_name),
        package_key,
        admitted,
        section6_bytes: section6_bytes.to_vec(),
        aligned_summaries,
        stage02_summary,
    })
}

/// Retains a freshly emitted Stage 07 [`Section6InterfaceBundle`] in the
/// in-process flat sorted interface table after verifying both `PSISUM\0\0` and
/// `PSIALN\0\0` commitments.
pub fn store_retained_upstream_interface(
    package_name: &str,
    upstream_sources: &[UpstreamSourceUnit<'_>],
    bundle: &Section6InterfaceBundle,
) -> Result<Arc<RetainedUpstreamInterface>, InterfaceStoreMissReason> {
    let (ordered, total_source_bytes, fingerprint) = sort_upstream_sources(upstream_sources);
    let package_key = *bundle.trust_artifact().expected_content_sha256.as_bytes();
    let summary_policy = InterfaceSummaryTrustPolicy::authorize_exact(bundle.trust_artifact());
    let aligned_policy =
        InterfaceSummaryTrustPolicy::authorize_exact(bundle.aligned_trust_artifact());
    let verified = Arc::new(admit_section6_interface_bytes(
        package_name,
        package_key,
        &bundle.section6_bytes,
        bundle.aligned_summaries.as_bytes(),
        &summary_policy,
        &aligned_policy,
    )?);
    insert_in_process_sorted(
        package_name,
        total_source_bytes,
        fingerprint,
        &ordered,
        &verified,
    );
    Ok(verified)
}

/// Attempts to load a verified Section 6 interface summary for `package_name`
/// from the in-process table in O(interface size).
///
/// Fails closed with [`InterfaceStoreMissReason::NotStored`] on a miss.
pub fn load_retained_upstream_interface(
    package_name: &str,
    upstream_sources: &[UpstreamSourceUnit<'_>],
) -> Result<Arc<RetainedUpstreamInterface>, InterfaceStoreMissReason> {
    let (ordered, total_source_bytes, fingerprint) = sort_upstream_sources(upstream_sources);
    lookup_in_process(package_name, total_source_bytes, fingerprint, &ordered)
        .ok_or(InterfaceStoreMissReason::NotStored)
}

/// Loads an unchanged upstream package's Section 6 interface in O(interface size),
/// or falls back cleanly to full source compilation (`compile_upstream`) on a
/// miss, retaining the fresh Stage 07 [`Section6InterfaceBundle`] in-process
/// for subsequent lookups in the same invocation.
pub fn load_or_compile_upstream_interface<E>(
    package_name: &str,
    upstream_sources: &[UpstreamSourceUnit<'_>],
    compile_upstream: impl FnOnce() -> Result<Section6InterfaceBundle, E>,
) -> Result<UpstreamInterfaceLoadOutcome, E> {
    match load_retained_upstream_interface(package_name, upstream_sources) {
        Ok(retained) => Ok(UpstreamInterfaceLoadOutcome::StoreHit(retained)),
        Err(reason) => {
            let bundle = compile_upstream()?;
            let compiled =
                store_retained_upstream_interface(package_name, upstream_sources, &bundle)
                    .expect("freshly emitted Stage 07 Section 6 bundle must self-verify");
            Ok(UpstreamInterfaceLoadOutcome::FallbackFullCompile { reason, compiled })
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Instant;
    use symbol_resolved_trees::side_table::ResolveRefusalKind;
    use syntax_trees_to_symbol_resolved_trees::{
        ResolutionOptions, ResolutionRequest, resolve_side_table,
    };
    use terminal_codec::{InterfaceAbiDigest, InterfaceContentDigest};

    fn compile_standalone_section6_bundle(source_text: &str) -> Section6InterfaceBundle {
        let mut syntax = syntax_trees::SyntaxTrees::default();
        let mut sources = crate::source_inputs::SourceMap::default();
        let source_id = sources
            .add_with_metadata(
                std::path::PathBuf::from("upstream.omg"),
                source_text.to_owned(),
                std::path::PathBuf::new(),
                None,
                source_admission::SourceOrigin::User,
            )
            .source_id;
        let mut scratch = tokens::TokenScratch::default();
        let lexed = source_lexer::lex_unit_reusing(source_text, &mut scratch)
            .expect("upstream lex succeeds");
        source_parser::parse_with_shared_source(
            &mut syntax,
            source_id,
            Arc::from(source_text),
            &lexed,
        )
        .expect("upstream parse succeeds");
        let mut request = crate::SideTablePipelineRequest::from_syntax_trees(syntax);
        request.resolution.sources = Some(Arc::new(sources));
        let checked = crate::check_syntax_via_side_tables(request)
            .expect("upstream check_syntax_via_side_tables succeeds");
        checked_program_to_psi::emit_section6_interface_bundle_from_checked_program(
            checked.checked.program(),
        )
        .expect("Stage 07 Section 6 bundle emission succeeds")
    }

    fn synthesize_upstream_package(machine_count: usize) -> String {
        let mut source = String::with_capacity(machine_count * 220);
        source.push_str("public data Accumulator [copy] {\n    left: u64;\n    right: u64;\n}\n");
        for index in 0..machine_count {
            let offset = (index as u64) + 1;
            source.push_str(&format!(
                "public machine compute_{index}(value: u64) -> u64 {{\n\
                 \x20   let step_a: u64 = value +% {offset};\n\
                 \x20   let step_b: u64 = step_a +% 1;\n\
                 \x20   let acc: Accumulator = Accumulator {{ left: step_a, right: step_b }};\n\
                 \x20   acc.left +% acc.right\n\
                 }}\n"
            ));
        }
        source
    }

    #[test]
    fn section6_stage07_emit_cache_and_stage02_load_roundtrip() {
        let upstream_source = synthesize_upstream_package(8);
        let upstream_units = [UpstreamSourceUnit {
            relative_path: "upstream.omg",
            source_text: &upstream_source,
        }];

        // 1. Cold compile: misses cache, emits Stage 07 Section 6 bundle, and caches it.
        let mut compile_calls = 0usize;
        let first = load_or_compile_upstream_interface(
            "test_pkg_roundtrip",
            &upstream_units,
            || -> Result<Section6InterfaceBundle, String> {
                compile_calls += 1;
                Ok(compile_standalone_section6_bundle(&upstream_source))
            },
        )
        .expect("cold compile succeeds");
        assert!(!first.is_store_hit());
        assert_eq!(compile_calls, 1);

        // 2. Warm load: hits cache in O(interface size) with zero upstream compilation.
        let second = load_or_compile_upstream_interface(
            "test_pkg_roundtrip",
            &upstream_units,
            || -> Result<Section6InterfaceBundle, String> {
                compile_calls += 1;
                Ok(compile_standalone_section6_bundle(&upstream_source))
            },
        )
        .expect("warm cache hit succeeds");
        assert!(second.is_store_hit());
        assert_eq!(compile_calls, 1, "cache hit must not recompile upstream");

        let cached = second.interface();
        assert_eq!(
            cached.admitted.section().machine_summaries.len(),
            8,
            "Section 6 summary must record all 8 upstream machines"
        );
        let aligned_policy =
            InterfaceSummaryTrustPolicy::authorize_exact(cached.aligned_trust_artifact());
        let aligned_view = cached
            .open_aligned_view(&aligned_policy)
            .expect("64-byte-aligned PSIALN view opens with zero copies");
        assert_eq!(aligned_view.len(), 8);

        // 3. Downstream Stage 02 loads ONLY downstream source + cached Section 6 summary.
        let downstream_source = "public machine main_entry() -> u64 { 42 }";
        let request =
            crate::SideTablePipelineRequest::from_downstream_with_retained_upstream_interfaces(
                &[("downstream.omg", downstream_source)],
                &[Arc::clone(cached)],
            )
            .expect("downstream parse succeeds");
        assert_eq!(
            request.resolution.syntax.root_item_count(),
            1,
            "upstream AST must NOT be lexed or parsed when loading cached Section 6 interface"
        );
        let resolved = resolve_side_table(
            request.resolution,
            ResolutionOptions {
                imported_interfaces: &request.imported_interfaces,
                deferred_test_groups: None,
            },
        );
        assert!(
            resolved.is_ok(),
            "Stage 02 resolution with imported Section 6 interface must succeed: {:?}",
            resolved.resolution_diagnostics()
        );
        assert_eq!(resolved.side_table.imported_interface_count(), 1);
        assert_eq!(resolved.side_table.imported_machine_summaries.len(), 8);
        for binding in &resolved.side_table.imported_symbol_bindings {
            assert_eq!(
                resolved.side_table.lookup_imported_symbol(binding.symbol),
                Some(binding)
            );
        }
        for machine in &resolved.side_table.imported_machine_summaries {
            assert_eq!(
                resolved
                    .side_table
                    .lookup_imported_machine_summary(machine.symbol),
                Some(machine)
            );
        }
    }

    #[test]
    fn section6_in_process_roundtrip_and_source_change_invalidation() {
        let upstream_v1 = synthesize_upstream_package(4);
        let units_v1 = [UpstreamSourceUnit {
            relative_path: "lib.omg",
            source_text: &upstream_v1,
        }];
        let bundle = compile_standalone_section6_bundle(&upstream_v1);
        let stored = store_retained_upstream_interface("test_pkg_in_process", &units_v1, &bundle)
            .expect("store succeeds");
        let loaded = load_retained_upstream_interface("test_pkg_in_process", &units_v1)
            .expect("in-process lookup hits");
        assert_eq!(*loaded, *stored);

        // Changing a single byte in upstream source invalidates the key.
        let upstream_v2 = format!("{upstream_v1}\n// changed");
        let units_v2 = [UpstreamSourceUnit {
            relative_path: "lib.omg",
            source_text: &upstream_v2,
        }];
        assert_ne!(
            package_interface_source_key("test_pkg_in_process", &units_v1),
            package_interface_source_key("test_pkg_in_process", &units_v2)
        );
        assert_eq!(
            load_retained_upstream_interface("test_pkg_in_process", &units_v2),
            Err(InterfaceStoreMissReason::NotStored)
        );
        // Different package name misses even with identical sources.
        assert_eq!(
            load_retained_upstream_interface("test_pkg_other_name", &units_v1),
            Err(InterfaceStoreMissReason::NotStored)
        );
        // Identical sources passed in a different order hit via canonical sorting.
        let units_multi_a = [
            UpstreamSourceUnit {
                relative_path: "a.omg",
                source_text: &upstream_v1,
            },
            UpstreamSourceUnit {
                relative_path: "b.omg",
                source_text: "public machine helper() -> u64 { 1 }",
            },
        ];
        let units_multi_b = [units_multi_a[1], units_multi_a[0]];
        let stored_multi =
            store_retained_upstream_interface("test_pkg_order", &units_multi_a, &bundle)
                .expect("store multi succeeds");
        let loaded_multi = load_retained_upstream_interface("test_pkg_order", &units_multi_b)
            .expect("reordered upstream sources must hit");
        assert_eq!(*loaded_multi, *stored_multi);
    }

    #[test]
    fn section6_fail_closed_on_tampered_magic_version_abi_hash_content_sha256_and_untrusted() {
        let upstream = synthesize_upstream_package(3);
        let units = [UpstreamSourceUnit {
            relative_path: "tamper.omg",
            source_text: &upstream,
        }];
        let bundle = compile_standalone_section6_bundle(&upstream);
        let stored = store_retained_upstream_interface("test_pkg_tamper", &units, &bundle)
            .expect("store succeeds");

        // Direct PSISUM / PSIALN trust & tampering twins.
        let summary_policy = InterfaceSummaryTrustPolicy::authorize_exact(bundle.trust_artifact());
        let aligned_policy =
            InterfaceSummaryTrustPolicy::authorize_exact(bundle.aligned_trust_artifact());

        // 1. Bad PSISUM magic.
        let mut bad_psisum_magic = bundle.section6_bytes.clone();
        bad_psisum_magic[0] = b'X';
        assert_eq!(
            admit_section6_interface_bytes(
                "test_pkg_tamper",
                stored.package_key,
                &bad_psisum_magic,
                bundle.aligned_summaries.as_bytes(),
                &summary_policy,
                &aligned_policy,
            ),
            Err(InterfaceStoreMissReason::SummaryVerificationFailed(
                InterfaceSummaryError::InvalidMagic
            ))
        );

        // 2. Bad PSISUM version.
        let mut bad_psisum_version = bundle.section6_bytes.clone();
        bad_psisum_version[8..10].copy_from_slice(&77u16.to_le_bytes());
        assert_eq!(
            admit_section6_interface_bytes(
                "test_pkg_tamper",
                stored.package_key,
                &bad_psisum_version,
                bundle.aligned_summaries.as_bytes(),
                &summary_policy,
                &aligned_policy,
            ),
            Err(InterfaceStoreMissReason::SummaryVerificationFailed(
                InterfaceSummaryError::UnsupportedFormatMarker(77)
            ))
        );

        // 3. Wrong abi_hash in trust policy -> fail closed.
        let mut wrong_abi = *bundle.trust_artifact().expected_abi_hash.as_bytes();
        wrong_abi[0] ^= 0x55;
        let wrong_abi_policy =
            InterfaceSummaryTrustPolicy::authorize_exact(TrustedInterfaceArtifact {
                semantic: bundle.trust_artifact().semantic,
                expected_abi_hash: InterfaceAbiDigest::from_bytes(wrong_abi),
                expected_content_sha256: bundle.trust_artifact().expected_content_sha256,
            });
        assert!(matches!(
            admit_section6_interface_bytes(
                "test_pkg_tamper",
                stored.package_key,
                &bundle.section6_bytes,
                bundle.aligned_summaries.as_bytes(),
                &wrong_abi_policy,
                &aligned_policy,
            ),
            Err(InterfaceStoreMissReason::SummaryVerificationFailed(
                InterfaceSummaryError::AbiHashMismatch { .. }
            ))
        ));

        // 4. Wrong content_sha256 in trust policy -> fail closed.
        let mut wrong_sha = *bundle.trust_artifact().expected_content_sha256.as_bytes();
        wrong_sha[0] ^= 0xaa;
        let wrong_sha_policy =
            InterfaceSummaryTrustPolicy::authorize_exact(TrustedInterfaceArtifact {
                semantic: bundle.trust_artifact().semantic,
                expected_abi_hash: bundle.trust_artifact().expected_abi_hash,
                expected_content_sha256: InterfaceContentDigest::from_bytes(wrong_sha),
            });
        assert!(matches!(
            admit_section6_interface_bytes(
                "test_pkg_tamper",
                stored.package_key,
                &bundle.section6_bytes,
                bundle.aligned_summaries.as_bytes(),
                &wrong_sha_policy,
                &aligned_policy,
            ),
            Err(InterfaceStoreMissReason::SummaryVerificationFailed(
                InterfaceSummaryError::ContentDigestMismatch { .. }
            ))
        ));

        // 5. Untrusted empty policy -> fail closed.
        assert!(matches!(
            admit_section6_interface_bytes(
                "test_pkg_tamper",
                stored.package_key,
                &bundle.section6_bytes,
                bundle.aligned_summaries.as_bytes(),
                &InterfaceSummaryTrustPolicy::default(),
                &aligned_policy,
            ),
            Err(InterfaceStoreMissReason::SummaryVerificationFailed(
                InterfaceSummaryError::UntrustedArtifact(_)
            ))
        ));

        // 6. Bad PSIALN magic -> fail closed.
        let mut bad_psialn_magic = bundle.aligned_summaries.as_bytes().to_vec();
        bad_psialn_magic[0] = b'Z';
        assert_eq!(
            admit_section6_interface_bytes(
                "test_pkg_tamper",
                stored.package_key,
                &bundle.section6_bytes,
                &bad_psialn_magic,
                &summary_policy,
                &aligned_policy,
            ),
            Err(InterfaceStoreMissReason::AlignedViewVerificationFailed(
                InterfaceSummaryError::InvalidMagic
            ))
        );

        // 7. Tampered 64-byte MachineSummary record inside PSIALN -> AbiHashMismatch.
        let mut bad_psialn_body = bundle.aligned_summaries.as_bytes().to_vec();
        bad_psialn_body[terminal_codec::ALIGNED_MACHINE_SUMMARY_HEADER_BYTES] ^= 0x01;
        assert!(matches!(
            admit_section6_interface_bytes(
                "test_pkg_tamper",
                stored.package_key,
                &bundle.section6_bytes,
                &bad_psialn_body,
                &summary_policy,
                &aligned_policy,
            ),
            Err(InterfaceStoreMissReason::AlignedViewVerificationFailed(
                InterfaceSummaryError::AbiHashMismatch { .. }
            ))
        ));

        // 8. Stage 02 negative twin: zero abi_hash commitment -> InvalidImportedInterface refusal.
        let mut invalid_stage02 = stored.stage02_imported_interface().clone();
        invalid_stage02.abi_hash = [0u8; 32];
        let resolved_invalid = resolve_side_table(
            ResolutionRequest::new(syntax_trees::SyntaxTrees::default()),
            ResolutionOptions {
                imported_interfaces: &[invalid_stage02],
                deferred_test_groups: None,
            },
        );
        assert!(!resolved_invalid.is_ok());
        assert_eq!(
            resolved_invalid.side_table.resolve_refusals[0].kind,
            ResolveRefusalKind::InvalidImportedInterface
        );
    }

    #[test]
    fn section6_upstream_interface_loading_benchmark() {
        let upstream_source = synthesize_upstream_package(64);
        let downstream_source = "public machine downstream_entry() -> u64 { 7 }";
        let units = [UpstreamSourceUnit {
            relative_path: "upstream_64.omg",
            source_text: &upstream_source,
        }];

        let bundle = compile_standalone_section6_bundle(&upstream_source);
        let stored = store_retained_upstream_interface("bench_upstream_64", &units, &bundle)
            .expect("store succeeds");
        let summary_policy = InterfaceSummaryTrustPolicy::authorize_exact(bundle.trust_artifact());
        let aligned_policy =
            InterfaceSummaryTrustPolicy::authorize_exact(bundle.aligned_trust_artifact());

        let iterations = 5usize;

        // BEFORE: full source compile of upstream + downstream (lex + parse + Stage 02..06).
        let before_start = Instant::now();
        for _ in 0..iterations {
            let _ = compile_standalone_section6_bundle(&upstream_source);
        }
        let before_us = before_start.elapsed().as_micros() / (iterations as u128);

        // AFTER (direct PSISUM + PSIALN admission + Stage 02 downstream resolve):
        let after_admit_start = Instant::now();
        for _ in 0..iterations {
            let loaded = admit_section6_interface_bytes(
                "bench_upstream_64",
                stored.package_key,
                &bundle.section6_bytes,
                bundle.aligned_summaries.as_bytes(),
                &summary_policy,
                &aligned_policy,
            )
            .expect("Section 6 bytes verify");
            let request =
                crate::SideTablePipelineRequest::from_downstream_with_retained_upstream_interfaces(
                    &[("downstream.omg", downstream_source)],
                    &[Arc::new(loaded)],
                )
                .expect("downstream parse succeeds");
            let resolved = resolve_side_table(
                request.resolution,
                ResolutionOptions {
                    imported_interfaces: &request.imported_interfaces,
                    deferred_test_groups: None,
                },
            );
            assert!(resolved.is_ok());
            assert_eq!(resolved.side_table.imported_machine_summaries.len(), 64);
        }
        let after_admit_us = after_admit_start.elapsed().as_micros() / (iterations as u128);

        // AFTER (in-process store hit + Stage 02 downstream resolve):
        let after_mem_start = Instant::now();
        for _ in 0..iterations {
            let retained = load_retained_upstream_interface("bench_upstream_64", &units)
                .expect("in-process store hit");
            let request =
                crate::SideTablePipelineRequest::from_downstream_with_retained_upstream_interfaces(
                    &[("downstream.omg", downstream_source)],
                    &[retained],
                )
                .expect("downstream parse succeeds");
            let resolved = resolve_side_table(
                request.resolution,
                ResolutionOptions {
                    imported_interfaces: &request.imported_interfaces,
                    deferred_test_groups: None,
                },
            );
            assert!(resolved.is_ok());
            assert_eq!(resolved.side_table.imported_machine_summaries.len(), 64);
        }
        let after_mem_us = after_mem_start.elapsed().as_micros() / (iterations as u128);

        eprintln!(
            "SECTION6_BENCH (64 upstream machines): before_full_compile={} us/iter | after_admit={} us/iter ({:.1}x) | after_in_process_hit={} us/iter ({:.1}x) | psisum_bytes={} | psialn_bytes={}",
            before_us,
            after_admit_us,
            (before_us as f64) / (after_admit_us.max(1) as f64),
            after_mem_us,
            (before_us as f64) / (after_mem_us.max(1) as f64),
            bundle.section6_bytes.len(),
            bundle.aligned_summaries.as_bytes().len(),
        );
        assert!(
            after_admit_us < before_us,
            "Section 6 admission ({after_admit_us} us) should beat full source compile ({before_us} us)"
        );
    }

    #[test]
    fn compiler_key_uses_the_embedded_binary_identity() {
        let fingerprint = compiler_identity::compiler_identity();
        let expected = format!(
            "{}-{}-{}",
            super::format_hex_digest(&fingerprint),
            std::env::consts::OS,
            std::env::consts::ARCH
        );
        assert_eq!(super::compiler_binary_identity(), expected);
    }

    #[test]
    fn blake3_domain_hash_separates_domains_and_segment_boundaries() {
        assert_ne!(
            super::core_artifact_digest(b"domain-a", &[b"payload"]),
            super::core_artifact_digest(b"domain-b", &[b"payload"]),
        );
        assert_ne!(
            super::core_artifact_digest(b"domain", &[b"ab", b"c"]),
            super::core_artifact_digest(b"domain", &[b"a", b"bc"]),
        );
    }

    #[test]
    fn blake3_chunked_hash_matches_sequential_and_detects_single_byte_tamper() {
        let mut buf = vec![0x5au8; super::PARALLEL_HASH_CHUNK_BYTES * 2 + 137];
        buf[0] = 1;
        buf[super::PARALLEL_HASH_CHUNK_BYTES] = 2;
        buf[super::PARALLEL_HASH_CHUNK_BYTES * 2 + 136] = 3;

        let seq = super::digest_with_workers(b"payload", &[b"key", &buf], false);
        let par = super::digest_with_workers(b"payload", &[b"key", &buf], true);
        assert_eq!(seq, par);
        assert_eq!(
            super::core_artifact_digest(b"payload", &[b"key", &buf]),
            seq
        );

        for pos in [0, super::PARALLEL_HASH_CHUNK_BYTES, buf.len() - 1] {
            let mut tampered = buf.clone();
            tampered[pos] ^= 1;
            let digest = super::digest_with_workers(b"payload", &[b"key", &tampered], true);
            assert_ne!(digest, par, "tamper at byte {pos} must change digest");
        }
    }
}
