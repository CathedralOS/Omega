//! Persistent and in-process store for pre-checked `{omega}/core` and
//! retained frontend continuation state, keyed on compiler identity,
//! toolchain identity, optimization selections, target profiles, core
//! vocabulary version, `BuildHelperSelection`, and exact source inputs.

use super::activation::SourceContext;
use super::{BodyDemandRequest, PrecheckedCoreScope, SourceCompletionInput};
use crate::compile_time_invocations::PreCheckEvaluation;
use crate::driver::core_store;
use crate::source_inputs::SourceMap;
use crate::source_symbols::SourceScopedTopLevelBinding;
use declaration_scope::PackageDeclarationScope;
use record_storage::RecordLimits;
use semantic_vocabulary::PackageKeyIdentity;
use source_provenance::DependencyScope;
use std::borrow::Cow;
use std::collections::VecDeque;
use std::sync::{Arc, Condvar, Mutex, OnceLock};
use symbol_resolved_trees_to_typed_trees::{ProjectedTypingBase, SeededTypingBase};
use syntax_trees_to_symbol_resolved_trees as resolution;

const CORE_MAGIC: &[u8; 8] = b"OMGCOR07";
const BASE_MAGIC: &[u8; 8] = b"OMGBAS06";
const BASE_HEADER_BYTES: usize = BASE_MAGIC.len() + 32;
const CORE_HEADER_BYTES: usize = CORE_MAGIC.len() + 1 + 4 + 32 + 32;
const CORE_FLAG_HAS_NO_PENDING: u8 = 0x01;
const CORE_FLAG_HAS_FULL: u8 = 0x02;
const CORE_SOURCES_DOMAIN: &[u8] = b"omega-prechecked-core-sources-v1";

fn core_sources_digest(sources: &SourceMap) -> Option<[u8; 32]> {
    let bytes = sources.canonical_core_inputs_bytes(core_record_limits())?;
    Some(core_store::hash_domain(CORE_SOURCES_DOMAIN, &[&bytes]))
}
const KEY_DOMAIN: &[u8] = b"omega-prechecked-core-key-v1";
const BASE_KEY_DOMAIN: &[u8] = b"omega-prechecked-core-base-key-v2";
const PAYLOAD_DOMAIN: &[u8] = b"omega-prechecked-core-payload-v2";
const BASE_PAYLOAD_DOMAIN: &[u8] = b"omega-prechecked-core-base-payload-v2";
const MAXIMUM_CORE_ENTRY_BYTES: usize = 128 * 1024 * 1024;
const MAX_IN_PROCESS_CORES: usize = 8;

pub(super) struct PrecheckedBaseEntry {
    pub(super) typing: ProjectedTypingBase,
    pub(super) pending_pre_checks: Vec<PreCheckEvaluation>,
    pub(super) recorded_requests: Result<(), Vec<diagnostics::Diagnostic>>,
}

struct DecodedBaseEntry {
    typing: SeededTypingBase,
    pending_pre_checks: Vec<PreCheckEvaluation>,
}

pub(super) enum LoadedPrecheckedCore {
    Finalized {
        typed: Arc<typed_trees::TypedTrees>,
        pending_pre_checks: Vec<PreCheckEvaluation>,
    },
    Full(Arc<SourceCompletionInput>),
}

struct RetainedFinalizedCore {
    typed: Arc<typed_trees::TypedTrees>,
    pending_pre_checks: Vec<PreCheckEvaluation>,
}

static RETAINED_CORES: OnceLock<Mutex<Vec<([u8; 32], Arc<SourceCompletionInput>)>>> =
    OnceLock::new();

static RETAINED_FINALIZED_CORES: OnceLock<Mutex<Vec<([u8; 32], Arc<RetainedFinalizedCore>)>>> =
    OnceLock::new();

struct RetainedBase {
    declarations_only: bool,
    entry: PrecheckedBaseEntry,
}

static RETAINED_BASES: OnceLock<Mutex<Vec<([u8; 32], Arc<RetainedBase>)>>> = OnceLock::new();

fn retained_cores() -> &'static Mutex<Vec<([u8; 32], Arc<SourceCompletionInput>)>> {
    RETAINED_CORES.get_or_init(|| Mutex::new(Vec::new()))
}

fn retained_finalized_cores() -> &'static Mutex<Vec<([u8; 32], Arc<RetainedFinalizedCore>)>> {
    RETAINED_FINALIZED_CORES.get_or_init(|| Mutex::new(Vec::new()))
}

fn retained_bases() -> &'static Mutex<Vec<([u8; 32], Arc<RetainedBase>)>> {
    RETAINED_BASES.get_or_init(|| Mutex::new(Vec::new()))
}

// Dependency handoffs cache toolchain declarations under a separate key.
// Product resolution cannot use them. Active consumers own their projections.
pub(super) fn release_declaration_bases() {
    if let Some(table) = RETAINED_BASES.get()
        && let Ok(mut guard) = table.lock()
    {
        // Dropping the last owner can free a whole resolved forest. Let other
        // compilations acquire the table while those allocations are freed.
        let retired: Vec<_> = guard
            .extract_if(.., |(_, base)| base.declarations_only)
            .collect();
        drop(guard);
        drop(retired);
    }
}

pub(crate) fn clear_in_process_cores() {
    flush_pending_core_store_writes();
    if let Some(table) = RETAINED_CORES.get()
        && let Ok(mut guard) = table.lock()
    {
        guard.clear();
        guard.shrink_to_fit();
    }
    if let Some(table) = RETAINED_FINALIZED_CORES.get()
        && let Ok(mut guard) = table.lock()
    {
        guard.clear();
        guard.shrink_to_fit();
    }
    if let Some(table) = RETAINED_BASES.get()
        && let Ok(mut guard) = table.lock()
    {
        guard.clear();
        guard.shrink_to_fit();
    }
}

enum PendingWritePayload {
    Base {
        payload: Vec<u8>,
    },
    Core {
        flags: u8,
        fast_payload: Vec<u8>,
        full_payload: Option<Vec<u8>>,
    },
}

struct PendingWriteJob {
    backend: &'static dyn core_store::CoreArtifactBackend,
    sublane: &'static str,
    key: [u8; 32],
    payload: PendingWritePayload,
}

struct WriteQueueState {
    queued: VecDeque<PendingWriteJob>,
    active: Option<(&'static str, [u8; 32])>,
    worker_running: bool,
}

struct PendingWriteQueue {
    state: Mutex<WriteQueueState>,
    changed: Condvar,
}

static PENDING_WRITES: OnceLock<PendingWriteQueue> = OnceLock::new();

fn pending_writes() -> &'static PendingWriteQueue {
    PENDING_WRITES.get_or_init(|| PendingWriteQueue {
        state: Mutex::new(WriteQueueState {
            queued: VecDeque::new(),
            active: None,
            worker_running: false,
        }),
        changed: Condvar::new(),
    })
}

fn execute_write_job(job: PendingWriteJob) {
    let bytes = match job.payload {
        PendingWritePayload::Base { payload } => {
            finalize_base_entry_bytes(&job.key, payload, |domain, segments| {
                job.backend.hash_domain(domain, segments)
            })
        }
        PendingWritePayload::Core {
            flags,
            fast_payload,
            full_payload,
        } => finalize_core_entry_bytes(
            &job.key,
            flags,
            fast_payload,
            full_payload.as_deref(),
            |domain, segments| job.backend.hash_domain(domain, segments),
        ),
    };
    let Some(bytes) = bytes else {
        return;
    };
    let key_hex = core_store::format_hex_digest(&job.key);
    job.backend.write_entry(job.sublane, &key_hex, &bytes);
}

fn enqueue_core_store_write(job: PendingWriteJob) {
    let queue = pending_writes();
    let should_spawn = {
        let Ok(mut state) = queue.state.lock() else {
            execute_write_job(job);
            return;
        };
        if let Some(existing) = state
            .queued
            .iter_mut()
            .find(|queued| queued.sublane == job.sublane && queued.key == job.key)
        {
            *existing = job;
        } else {
            state.queued.push_back(job);
        }
        if state.worker_running {
            false
        } else {
            state.worker_running = true;
            true
        }
    };
    if !should_spawn {
        return;
    }
    let spawned = std::thread::Builder::new()
        .name("omega-core-store-writer".to_owned())
        .spawn(run_write_queue_worker);
    if spawned.is_err() {
        run_write_queue_worker();
    }
}

fn run_write_queue_worker() {
    let queue = pending_writes();
    loop {
        let next = {
            let Ok(mut state) = queue.state.lock() else {
                return;
            };
            match state.queued.pop_front() {
                Some(job) => {
                    state.active = Some((job.sublane, job.key));
                    job
                }
                None => {
                    state.active = None;
                    state.worker_running = false;
                    queue.changed.notify_all();
                    return;
                }
            }
        };
        let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            execute_write_job(next);
        }));
        if let Ok(mut state) = queue.state.lock() {
            state.active = None;
            queue.changed.notify_all();
        }
    }
}

fn wait_for_pending_write(sublane: &'static str, key: [u8; 32]) {
    let Some(queue) = PENDING_WRITES.get() else {
        return;
    };
    let Ok(mut state) = queue.state.lock() else {
        return;
    };
    while state.active == Some((sublane, key))
        || state
            .queued
            .iter()
            .any(|job| job.sublane == sublane && job.key == key)
    {
        match queue.changed.wait(state) {
            Ok(guard) => state = guard,
            Err(_) => return,
        }
    }
}

/// Wait for any background `core-state-store` hashing and disk writes to commit.
pub fn flush_pending_core_store_writes() {
    let Some(queue) = PENDING_WRITES.get() else {
        return;
    };
    let Ok(mut state) = queue.state.lock() else {
        return;
    };
    while state.active.is_some() || !state.queued.is_empty() {
        match queue.changed.wait(state) {
            Ok(guard) => state = guard,
            Err(_) => return,
        }
    }
}

#[derive(record_storage::Record)]
struct StoredScopeMatrix {
    packages: Vec<PackageKeyIdentity>,
    edges: Vec<(PackageKeyIdentity, PackageKeyIdentity)>,
}

#[derive(record_storage::Record)]
struct StoredPreCheck {
    has_scope: bool,
    scope: StoredScopeMatrix,
    needs_scope_check: bool,
}

fn core_record_limits() -> RecordLimits {
    RecordLimits {
        bytes: MAXIMUM_CORE_ENTRY_BYTES,
        elements: 16_000_000,
        depth: 1024,
        ..RecordLimits::default()
    }
}

fn non_toolchain_packages(sources: &SourceMap) -> Vec<PackageKeyIdentity> {
    let mut packages: Vec<_> = sources
        .selected_files()
        .filter(|file| !file.origin.is_toolchain())
        .filter_map(|file| file.package_identity)
        .collect();
    if packages.len() > 1 {
        if !packages.is_sorted() {
            packages.sort_unstable();
        }
        packages.dedup();
    }
    packages
}

fn snapshot_scope(
    scope: Option<&PackageDeclarationScope>,
    packages: &[PackageKeyIdentity],
) -> (bool, StoredScopeMatrix) {
    let Some(scope) = scope else {
        return (
            false,
            StoredScopeMatrix {
                packages: Vec::new(),
                edges: Vec::new(),
            },
        );
    };
    let mut edges = Vec::new();
    for &requester in packages {
        for &owner in packages {
            if scope.allows_declaration_selection(requester, owner) {
                edges.push((requester, owner));
            }
        }
    }
    (
        true,
        StoredScopeMatrix {
            packages: packages.to_vec(),
            edges,
        },
    )
}

fn restore_scope(
    has_scope: bool,
    matrix: StoredScopeMatrix,
) -> Option<Arc<PackageDeclarationScope>> {
    has_scope.then(|| {
        Arc::new(PackageDeclarationScope::from_direct_dependencies(
            &matrix.packages,
            matrix.edges,
        ))
    })
}

pub(super) fn has_toolchain_sources(sources: &SourceMap) -> bool {
    sources
        .selected_files()
        .any(|file| file.origin.is_toolchain())
}

fn encode_body_demand(body_demand: &BodyDemandRequest, sources: &SourceMap) -> Option<Vec<u8>> {
    fn encode_conformances<'a>(
        provider_conformances: &'a [(std::path::PathBuf, source_text::Span)],
        sources: &SourceMap,
    ) -> Vec<(bool, Vec<u64>, Cow<'a, str>, usize, usize)> {
        provider_conformances
            .iter()
            .map(|(path, span)| {
                let ids = sources.matching_source_ids(path);
                if !ids.is_empty() {
                    (true, ids, Cow::Borrowed(""), span.start, span.end)
                } else {
                    (
                        false,
                        Vec::new(),
                        path.to_string_lossy(),
                        span.start,
                        span.end,
                    )
                }
            })
            .collect()
    }
    match body_demand {
        BodyDemandRequest::Default => Some(vec![0u8]),
        BodyDemandRequest::DeclarationEntryFiles(files) => {
            let entry_files: Vec<u64> = files.iter().map(|id| id.0 as u64).collect();
            let payload = (3u8, entry_files);
            record_storage::encode(&payload, core_record_limits()).ok()
        }
        BodyDemandRequest::BuildDemand {
            entry_machine,
            subject_files,
            provider_conformances,
            ..
        } => {
            let conformances = encode_conformances(provider_conformances, sources);
            let subjects: Vec<u64> = subject_files.iter().map(|id| id.0 as u64).collect();
            let payload = (
                1u8,
                entry_machine.source_id.0 as u64,
                entry_machine.span.start as u64,
                entry_machine.span.end as u64,
                subjects,
                conformances,
            );
            record_storage::encode(&payload, core_record_limits()).ok()
        }
        BodyDemandRequest::ProductDemand {
            subject_files,
            extra_files,
            provider_conformances,
        } => {
            let conformances = encode_conformances(provider_conformances, sources);
            let subjects: Vec<u64> = subject_files.iter().map(|id| id.0 as u64).collect();
            let extras: Vec<u64> = extra_files.iter().map(|id| id.0 as u64).collect();
            let payload = (2u8, subjects, extras, conformances);
            record_storage::encode(&payload, core_record_limits()).ok()
        }
    }
}

fn encode_item_identity<'a>(
    syntax: &'a syntax_trees::SyntaxTrees,
    handle: syntax_trees::item::ItemHandle,
    override_source_id: Option<source_text::SourceId>,
) -> (u8, Vec<(Cow<'a, str>, u64, u64, u64)>) {
    use syntax_trees::item::Item;
    let id_tuple =
        |ident: &'a syntax_trees::identifier::Identifier| -> (Cow<'a, str>, u64, u64, u64) {
            let span = ident.source_span();
            let source_id = override_source_id.unwrap_or(span.source_id);
            (
                Cow::Borrowed(ident.as_str(syntax)),
                source_id.0 as u64,
                span.span.start as u64,
                span.span.end as u64,
            )
        };
    let path_tuples = |span: arena::HandleSpan<syntax_trees::identifier::Identifier>| {
        syntax
            .tables
            .items
            .identifier_path_members(span)
            .iter()
            .map(id_tuple)
            .collect()
    };
    match syntax.root_item(handle) {
        Item::Capability(item) => (0, vec![id_tuple(&item.name)]),
        Item::Conformance(item) => (1, vec![id_tuple(&item.trait_name)]),
        Item::Const(item) => (2, vec![id_tuple(&item.declaration.name)]),
        Item::Data(item) => (3, vec![id_tuple(&item.name)]),
        Item::Domain(item) => (4, vec![id_tuple(&item.name)]),
        Item::Measure(item) => (5, path_tuples(item.name)),
        Item::Package(item) => (6, path_tuples(item.path)),
        Item::Proposition(item) => (7, vec![id_tuple(&item.name)]),
        Item::Use(item) => (8, vec![id_tuple(&item.alias)]),
        Item::Machine(item) => (9, vec![id_tuple(&item.name)]),
        Item::Trait(item) => (10, vec![id_tuple(&item.name)]),
        Item::TypeAlias(item) => (11, vec![id_tuple(&item.name)]),
    }
}

fn encode_item_identity_owned(
    syntax: &syntax_trees::SyntaxTrees,
    handle: syntax_trees::item::ItemHandle,
    override_source_id: Option<source_text::SourceId>,
) -> (u8, Vec<(Cow<'static, str>, u64, u64, u64)>) {
    let (tag, parts) = encode_item_identity(syntax, handle, override_source_id);
    (
        tag,
        parts
            .into_iter()
            .map(|(name, source_id, start, end)| {
                (Cow::Owned(name.into_owned()), source_id, start, end)
            })
            .collect(),
    )
}

pub(super) fn source_selection_digest(
    root_sources: &[source_text::SourceId],
    source_items: &[(source_text::SourceId, crate::SourceItems)],
    syntax: &crate::SourceSyntax,
) -> Option<[u8; 32]> {
    let roots: Vec<u64> = root_sources.iter().map(|id| id.0 as u64).collect();
    let items: Vec<_> = source_items
        .iter()
        .map(|(id, source_items)| {
            let build_machines: Vec<(u64, u64)> = source_items
                .build_machines()
                .iter()
                .map(|span| (span.start as u64, span.end as u64))
                .collect();
            let item_identities: Vec<(u8, Vec<(Cow<'_, str>, u64, u64, u64)>)> =
                if let Some(deferred) = syntax.deferred_unit(*id) {
                    if let Some(summary) = deferred.unit.summary_or_compute() {
                        summary
                            .item_identities
                            .iter()
                            .map(|(tag, parts)| {
                                (
                                    *tag,
                                    parts
                                        .iter()
                                        .map(|(name, start, end)| {
                                            (
                                                Cow::Borrowed(name.as_str()),
                                                id.0 as u64,
                                                *start,
                                                *end,
                                            )
                                        })
                                        .collect(),
                                )
                            })
                            .collect()
                    } else if let Ok(parsed) = deferred.unit.parsed_unit() {
                        let unit_syntax = &parsed.syntax;
                        parsed
                            .root_items()
                            .iter()
                            .map(|&handle| {
                                encode_item_identity_owned(unit_syntax, handle, Some(*id))
                            })
                            .collect()
                    } else {
                        return None;
                    }
                } else {
                    source_items
                        .handles
                        .iter()
                        .map(|&handle| encode_item_identity(&syntax.trees, handle, None))
                        .collect()
                };
            Some((
                id.0 as u64,
                source_items.declares_build_data(),
                build_machines,
                item_identities,
            ))
        })
        .collect::<Option<Vec<_>>>()?;
    let encoded = record_storage::encode(&(roots, items), core_record_limits()).ok()?;
    Some(core_store::hash_domain(
        b"omega-prechecked-core-selection-v1",
        &[&encoded],
    ))
}

fn encode_canonical_target_profiles(target_profiles: &[String]) -> Option<Vec<u8>> {
    if target_profiles
        .windows(2)
        .all(|window| window[0] < window[1])
    {
        record_storage::encode(&Cow::Borrowed(target_profiles), core_record_limits()).ok()
    } else {
        let mut sorted_targets = target_profiles.to_vec();
        if !sorted_targets.is_sorted() {
            sorted_targets.sort_unstable();
        }
        sorted_targets.dedup();
        record_storage::encode(&sorted_targets, core_record_limits()).ok()
    }
}

pub(super) fn prechecked_core_key_with_sources_digest(
    sources: &SourceMap,
    selection_digest: &[u8; 32],
    context: &SourceContext,
    scope: &PrecheckedCoreScope,
    body_demand: &BodyDemandRequest,
) -> Option<([u8; 32], [u8; 32])> {
    if !has_toolchain_sources(sources) {
        return None;
    }
    let demand_bytes = encode_body_demand(body_demand, sources)?;
    let compiler_id = core_store::compiler_binary_identity();
    let toolchain_id = core_store::toolchain_identity()?;
    let vocab_version = core_store::CORE_VOCABULARY_VERSION.to_le_bytes();
    let opt_bytes = scope.optimizations.encode();
    let targets_bytes = encode_canonical_target_profiles(&scope.target_profiles)?;
    let purpose_byte = match context.purpose {
        DependencyScope::Build => [0u8],
        DependencyScope::Product => [1u8],
    };
    let bindings_bytes = record_storage::encode(&context.bindings, core_record_limits()).ok()?;
    let packages = non_toolchain_packages(sources);
    let (has_scope, scope_matrix) = snapshot_scope(context.declaration_scope.as_deref(), &packages);
    let scope_bytes =
        record_storage::encode(&(has_scope, scope_matrix), core_record_limits()).ok()?;
    let encoded_sources = sources.canonical_core_inputs_bytes(core_record_limits())?;
    let sources_digest = core_store::hash_domain(CORE_SOURCES_DOMAIN, &[&encoded_sources]);
    let files_digest = core_store::hash_domain(
        b"omega-prechecked-core-sources-v3",
        &[&encoded_sources, selection_digest],
    );
    let key = core_store::hash_domain(
        KEY_DOMAIN,
        &[
            compiler_id.as_bytes(),
            toolchain_id.as_bytes(),
            &vocab_version,
            &opt_bytes,
            &targets_bytes,
            &purpose_byte,
            context.build_helper_identity.as_bytes(),
            &bindings_bytes,
            &scope_bytes,
            &demand_bytes,
            &files_digest,
        ],
    );
    Some((key, sources_digest))
}

pub(super) fn prechecked_selected_declaration_key(
    sources: &SourceMap,
    selection_digest: &[u8; 32],
    context: &SourceContext,
    scope: &PrecheckedCoreScope,
    body_demand: &BodyDemandRequest,
) -> Option<[u8; 32]> {
    if !has_toolchain_sources(sources) {
        return None;
    }
    let demand_bytes = encode_body_demand(body_demand, sources)?;
    let compiler_id = core_store::compiler_binary_identity();
    let toolchain_id = core_store::toolchain_identity()?;
    let vocab_version = core_store::CORE_VOCABULARY_VERSION.to_le_bytes();
    let opt_bytes = scope.optimizations.encode();
    let targets_bytes = encode_canonical_target_profiles(&scope.target_profiles)?;
    let purpose_byte = match context.purpose {
        DependencyScope::Build => [0u8],
        DependencyScope::Product => [1u8],
    };
    let bindings_bytes = record_storage::encode(&context.bindings, core_record_limits()).ok()?;
    let packages = non_toolchain_packages(sources);
    let (has_scope, scope_matrix) = snapshot_scope(context.declaration_scope.as_deref(), &packages);
    let scope_bytes =
        record_storage::encode(&(has_scope, scope_matrix), core_record_limits()).ok()?;
    let encoded_sources = sources.canonical_selected_core_inputs_bytes(core_record_limits())?;
    let files_digest = core_store::hash_domain(
        b"omega-prechecked-core-selected-sources-v1",
        &[&encoded_sources, selection_digest],
    );
    Some(core_store::hash_domain(
        KEY_DOMAIN,
        &[
            compiler_id.as_bytes(),
            toolchain_id.as_bytes(),
            &vocab_version,
            &opt_bytes,
            &targets_bytes,
            &purpose_byte,
            context.build_helper_identity.as_bytes(),
            &bindings_bytes,
            &scope_bytes,
            &demand_bytes,
            &files_digest,
        ],
    ))
}

#[cfg(test)]
pub(super) fn prechecked_core_key(
    sources: &SourceMap,
    selection_digest: &[u8; 32],
    context: &SourceContext,
    scope: &PrecheckedCoreScope,
    body_demand: &BodyDemandRequest,
) -> Option<[u8; 32]> {
    prechecked_core_key_with_sources_digest(sources, selection_digest, context, scope, body_demand)
        .map(|(key, _)| key)
}

pub(super) fn prechecked_base_key(
    base_sources: &SourceMap,
    base_selection_digest: &[u8; 32],
    base_bindings: &[SourceScopedTopLevelBinding],
    base_scope: Option<&PackageDeclarationScope>,
    build_helper_identity: &str,
    purpose: DependencyScope,
    scope: &PrecheckedCoreScope,
) -> Option<[u8; 32]> {
    if !has_toolchain_sources(base_sources) {
        return None;
    }
    let compiler_id = core_store::compiler_binary_identity();
    let toolchain_id = core_store::toolchain_identity()?;
    let vocab_version = core_store::CORE_VOCABULARY_VERSION.to_le_bytes();
    let opt_bytes = scope.optimizations.encode();
    let targets_bytes = encode_canonical_target_profiles(&scope.target_profiles)?;
    let purpose_byte = match purpose {
        DependencyScope::Build => [0u8],
        DependencyScope::Product => [1u8],
    };
    let bindings_bytes =
        record_storage::encode(&Cow::Borrowed(base_bindings), core_record_limits()).ok()?;
    let packages = non_toolchain_packages(base_sources);
    let (has_scope, scope_matrix) = snapshot_scope(base_scope, &packages);
    let scope_bytes =
        record_storage::encode(&(has_scope, scope_matrix), core_record_limits()).ok()?;
    let encoded_sources = base_sources.canonical_core_inputs_bytes(core_record_limits())?;
    let files_digest = core_store::hash_domain(
        b"omega-prechecked-core-base-sources-v2",
        &[&encoded_sources, base_selection_digest],
    );
    Some(core_store::hash_domain(
        BASE_KEY_DOMAIN,
        &[
            compiler_id.as_bytes(),
            toolchain_id.as_bytes(),
            &vocab_version,
            &opt_bytes,
            &targets_bytes,
            &purpose_byte,
            build_helper_identity.as_bytes(),
            &bindings_bytes,
            &scope_bytes,
            &files_digest,
        ],
    ))
}

pub(super) fn load_prechecked_base_by_key(
    key: [u8; 32],
    activation_sources: &Arc<SourceMap>,
    retain_in_process: bool,
    declarations_only: bool,
) -> Option<PrecheckedBaseEntry> {
    if let Ok(guard) = retained_bases().lock()
        && let Some((_, base)) = guard.iter().find(|(entry_key, _)| *entry_key == key)
        && base.entry.typing.matches(activation_sources)
    {
        return Some(PrecheckedBaseEntry {
            typing: base.entry.typing.clone(),
            pending_pre_checks: base.entry.pending_pre_checks.clone(),
            recorded_requests: base.entry.recorded_requests.clone(),
        });
    }
    let backend = core_store::backend()?;
    wait_for_pending_write("base", key);
    let key_hex = core_store::format_hex_digest(&key);
    let bytes = backend.read_entry("base", &key_hex, MAXIMUM_CORE_ENTRY_BYTES)?;
    let decoded = decode_base_entry(&bytes, &key, activation_sources)?;
    let typing = decoded.typing.into_prechecked_projection().ok()?;
    let recorded_requests = PreCheckEvaluation::require_recorded_requests(typing.typed());
    let restored = PrecheckedBaseEntry {
        typing,
        pending_pre_checks: decoded.pending_pre_checks,
        recorded_requests,
    };
    retain_prechecked_projection(
        key,
        &restored.typing,
        &restored.pending_pre_checks,
        &restored.recorded_requests,
        retain_in_process,
        declarations_only,
    );
    Some(restored)
}

pub(super) fn retain_prechecked_projection(
    key: [u8; 32],
    typing: &ProjectedTypingBase,
    pending_pre_checks: &[PreCheckEvaluation],
    recorded_requests: &Result<(), Vec<diagnostics::Diagnostic>>,
    retain_in_process: bool,
    declarations_only: bool,
) {
    if retain_in_process || core_store::backend().is_none() {
        insert_in_process_table(
            retained_bases(),
            key,
            Arc::new(RetainedBase {
                declarations_only,
                entry: PrecheckedBaseEntry {
                    typing: typing.clone(),
                    pending_pre_checks: pending_pre_checks.to_vec(),
                    recorded_requests: recorded_requests.clone(),
                },
            }),
        );
    }
}

pub(super) fn store_prechecked_base_with_key(
    key: [u8; 32],
    base_sources: &SourceMap,
    typing: &SeededTypingBase,
    pending_pre_checks: &[PreCheckEvaluation],
) {
    let Some(backend) = core_store::backend() else {
        return;
    };
    if !backend.is_writable() {
        return;
    }
    let Some(payload) = encode_base_payload(base_sources, typing, pending_pre_checks) else {
        return;
    };
    enqueue_core_store_write(PendingWriteJob {
        backend,
        sublane: "base",
        key,
        payload: PendingWritePayload::Base { payload },
    });
}

#[cfg(test)]
pub(super) fn load_prechecked_core(
    request: &super::ResolveAndTypeRequest,
    context: &SourceContext,
    body_demand: &BodyDemandRequest,
) -> Option<Arc<SourceCompletionInput>> {
    let selection_digest = source_selection_digest(
        &request.root_sources,
        &request.source_items,
        &request.syntax,
    )?;
    let (key, sources_digest) = prechecked_core_key_with_sources_digest(
        &request.sources,
        &selection_digest,
        context,
        &request.core_scope,
        body_demand,
    )?;
    match load_prechecked_core_by_key(key, Some(sources_digest), &request.sources, true)? {
        LoadedPrecheckedCore::Full(input) => Some(input),
        LoadedPrecheckedCore::Finalized { .. } => None,
    }
}

pub(super) fn load_prechecked_core_by_key(
    key: [u8; 32],
    expected_sources_digest: Option<[u8; 32]>,
    sources: &Arc<SourceMap>,
    need_full: bool,
) -> Option<LoadedPrecheckedCore> {
    if let Ok(guard) = retained_cores().lock()
        && let Some((_, input)) = guard.iter().find(|(entry_key, _)| *entry_key == key)
        && let Some(stored) = input.typing.typed().symbols.source_map()
    {
        if stored.as_ref() == sources.as_ref() {
            return Some(LoadedPrecheckedCore::Full(Arc::clone(input)));
        }
        if stored.equivalent_for_core_reuse(sources.as_ref()) {
            let mut rebound = (**input).clone();
            rebound.typing.replace_sources(Arc::clone(sources));
            rebound.pending_bodies.replace_sources(Arc::clone(sources));
            return Some(LoadedPrecheckedCore::Full(Arc::new(rebound)));
        }
        return None;
    }
    if !need_full
        && let Ok(guard) = retained_finalized_cores().lock()
        && let Some((_, entry)) = guard.iter().find(|(entry_key, _)| *entry_key == key)
        && let Some(stored) = entry.typed.symbols.source_map()
    {
        if stored.as_ref() == sources.as_ref() {
            return Some(LoadedPrecheckedCore::Finalized {
                typed: Arc::clone(&entry.typed),
                pending_pre_checks: entry.pending_pre_checks.clone(),
            });
        }
        if stored.equivalent_for_core_reuse(sources.as_ref()) {
            let mut rebound = (*entry.typed).clone();
            rebound.replace_sources(Arc::clone(sources));
            return Some(LoadedPrecheckedCore::Finalized {
                typed: Arc::new(rebound),
                pending_pre_checks: entry.pending_pre_checks.clone(),
            });
        }
        return None;
    }
    let backend = core_store::backend()?;
    wait_for_pending_write("core", key);
    let key_hex = core_store::format_hex_digest(&key);
    let bytes = backend.read_entry("core", &key_hex, MAXIMUM_CORE_ENTRY_BYTES)?;
    let loaded = decode_core_entry_with_sources_digest(
        &bytes,
        &key,
        expected_sources_digest,
        sources,
        need_full,
    )?;
    if need_full && let LoadedPrecheckedCore::Full(ref restored) = loaded {
        insert_in_process(key, Arc::clone(restored));
    }
    Some(loaded)
}

pub(super) fn store_prechecked_core_with_key(
    key: [u8; 32],
    sources_digest: Option<[u8; 32]>,
    sources: &SourceMap,
    input: &Arc<SourceCompletionInput>,
    retain_in_process: bool,
) {
    if retain_in_process || core_store::backend().is_none() {
        insert_in_process(key, Arc::clone(input));
    }
    let Some(backend) = core_store::backend() else {
        return;
    };
    if !backend.is_writable() {
        return;
    }
    let Some((flags, fast_payload, full_payload)) =
        encode_core_payloads(sources, input, retain_in_process, sources_digest)
    else {
        return;
    };
    enqueue_core_store_write(PendingWriteJob {
        backend,
        sublane: "core",
        key,
        payload: PendingWritePayload::Core {
            flags,
            fast_payload,
            full_payload,
        },
    });
}

/// Store a finalized-only `TypedTrees` snapshot (such as a `DeclarationEntryFiles`
/// dependency handoff) without serializing or retaining `DeferredResolvedFrontier`.
pub(super) fn store_finalized_core_with_key(
    key: [u8; 32],
    sources_digest: [u8; 32],
    sources: &SourceMap,
    typed: &Arc<typed_trees::TypedTrees>,
    pending_pre_checks: &[PreCheckEvaluation],
) {
    let Some(backend) = core_store::backend() else {
        insert_in_process_table(
            retained_finalized_cores(),
            key,
            Arc::new(RetainedFinalizedCore {
                typed: Arc::clone(typed),
                pending_pre_checks: pending_pre_checks.to_vec(),
            }),
        );
        return;
    };
    if !backend.is_writable() {
        return;
    }
    let Some(fast_payload) =
        encode_fast_core_payload(sources, typed, pending_pre_checks, Some(sources_digest))
    else {
        return;
    };
    enqueue_core_store_write(PendingWriteJob {
        backend,
        sublane: "core",
        key,
        payload: PendingWritePayload::Core {
            flags: CORE_FLAG_HAS_NO_PENDING,
            fast_payload,
            full_payload: None,
        },
    });
}

fn insert_in_process(key: [u8; 32], input: Arc<SourceCompletionInput>) {
    insert_in_process_table(retained_cores(), key, input);
}

fn insert_in_process_table<T>(
    table: &Mutex<Vec<([u8; 32], Arc<T>)>>,
    key: [u8; 32],
    input: Arc<T>,
) {
    if let Ok(mut guard) = table.lock() {
        if guard.iter().any(|(entry_key, _)| *entry_key == key) {
            return;
        }
        if guard.len() >= MAX_IN_PROCESS_CORES {
            guard.remove(0);
        }
        guard.push((key, input));
    }
}

fn snapshot_pre_checks(
    pending_pre_checks: &[PreCheckEvaluation],
    packages: &[PackageKeyIdentity],
) -> Vec<StoredPreCheck> {
    pending_pre_checks
        .iter()
        .map(|pending| {
            let (scope, needs_scope_check) = pending.parts();
            let (has_scope, scope) = snapshot_scope(scope.map(Arc::as_ref), packages);
            StoredPreCheck {
                has_scope,
                scope,
                needs_scope_check,
            }
        })
        .collect()
}

fn restore_pre_checks(stored: Vec<StoredPreCheck>) -> Vec<PreCheckEvaluation> {
    stored
        .into_iter()
        .map(|pending| {
            PreCheckEvaluation::from_parts(
                restore_scope(pending.has_scope, pending.scope),
                pending.needs_scope_check,
            )
        })
        .collect()
}

fn encode_base_payload(
    base_sources: &SourceMap,
    typing: &SeededTypingBase,
    pending_pre_checks: &[PreCheckEvaluation],
) -> Option<Vec<u8>> {
    use record_storage::Record;
    let packages = non_toolchain_packages(base_sources);
    let stored_pre_checks = snapshot_pre_checks(pending_pre_checks, &packages);
    let stored_sources = typing.typed().symbols.source_map()?;
    crate::source_symbols::with_omitted_symbol_table_sources(|| {
        let mut writer = record_storage::RecordWriter::new(core_record_limits());
        // Leave room for the background writer to seal this entry in place.
        writer.extend(&[0; BASE_HEADER_BYTES])?;
        stored_sources.as_ref().write(&mut writer)?;
        typing
            .typed()
            .write_parallel_sections(core_record_limits(), true, &mut writer)?;
        typing
            .resolved()
            .write_deduplicated_symbols(Some(&typing.typed().symbols), &mut writer)?;
        stored_pre_checks.write(&mut writer)?;
        Ok::<_, record_storage::RecordError>(writer.finish())
    })
    .ok()
}

fn finalize_base_entry_bytes(
    key: &[u8; 32],
    mut entry: Vec<u8>,
    hash_domain: impl FnOnce(&[u8], &[&[u8]]) -> [u8; 32],
) -> Option<Vec<u8>> {
    let (header, payload) = entry.split_at_mut_checked(BASE_HEADER_BYTES)?;
    let digest = hash_domain(BASE_PAYLOAD_DOMAIN, &[key, payload]);
    header[..BASE_MAGIC.len()].copy_from_slice(BASE_MAGIC);
    header[BASE_MAGIC.len()..].copy_from_slice(&digest);
    Some(entry)
}

#[cfg(test)]
fn encode_base_entry(
    base_sources: &SourceMap,
    typing: &SeededTypingBase,
    pending_pre_checks: &[PreCheckEvaluation],
    key: &[u8; 32],
) -> Option<Vec<u8>> {
    let payload = encode_base_payload(base_sources, typing, pending_pre_checks)?;
    finalize_base_entry_bytes(key, payload, core_store::hash_domain)
}

fn decode_base_entry(
    bytes: &[u8],
    expected_key: &[u8; 32],
    activation_sources: &Arc<SourceMap>,
) -> Option<DecodedBaseEntry> {
    use record_storage::Record;
    let header_len = BASE_HEADER_BYTES;
    if bytes.len() < header_len || &bytes[..BASE_MAGIC.len()] != BASE_MAGIC {
        return None;
    }
    let stored_digest = &bytes[BASE_MAGIC.len()..header_len];
    let payload = &bytes[header_len..];
    let decode_payload = || -> Option<DecodedBaseEntry> {
        let mut reader =
            record_storage::RecordReader::<()>::new(payload, core_record_limits()).ok()?;
        let stored_sources = SourceMap::read(&mut reader).ok()?;
        if !stored_sources.equivalent_selected_for_base_reuse(activation_sources) {
            return None;
        }
        let mut typed =
            typed_trees::TypedTrees::read_parallel_sections(&mut reader, core_record_limits())
                .ok()?;
        typed.replace_sources(Arc::clone(activation_sources));
        let resolved = SeededTypingBase::read_resolved_deduplicated(
            &typed.symbols,
            activation_sources,
            &mut reader,
        )
        .ok()?;
        let stored_pre_checks = Vec::<StoredPreCheck>::read(&mut reader).ok()?;
        reader.finish().ok()?;
        Some(DecodedBaseEntry {
            typing: SeededTypingBase::from_parts(resolved, Arc::new(typed)),
            pending_pre_checks: restore_pre_checks(stored_pre_checks),
        })
    };
    let (actual_digest, decoded) = if worker_budget::current_workers() > 1 {
        worker_budget::join(
            || core_store::hash_domain(BASE_PAYLOAD_DOMAIN, &[expected_key, payload]),
            decode_payload,
        )
    } else {
        (
            core_store::hash_domain(BASE_PAYLOAD_DOMAIN, &[expected_key, payload]),
            decode_payload(),
        )
    };
    if stored_digest != actual_digest {
        return None;
    }
    decoded
}

fn encode_fast_core_payload(
    sources: &SourceMap,
    typed: &typed_trees::TypedTrees,
    pending_pre_checks: &[PreCheckEvaluation],
    sources_digest: Option<[u8; 32]>,
) -> Option<Vec<u8>> {
    use record_storage::Record;
    let packages = non_toolchain_packages(sources);
    let stored_pre_checks = snapshot_pre_checks(pending_pre_checks, &packages);
    let stored_sources = typed.symbols.source_map()?;
    let stored_sources_digest = match sources_digest {
        Some(digest) if std::ptr::eq(stored_sources.as_ref(), sources) => digest,
        _ => core_sources_digest(stored_sources.as_ref())?,
    };
    crate::source_symbols::with_omitted_symbol_table_sources(|| {
        let mut writer = record_storage::RecordWriter::new(core_record_limits());
        writer.extend(&[0; CORE_HEADER_BYTES])?;
        stored_sources_digest.write(&mut writer)?;
        typed.write_parallel_sections(core_record_limits(), true, &mut writer)?;
        stored_pre_checks.write(&mut writer)?;
        Ok::<_, record_storage::RecordError>(writer.finish())
    })
    .ok()
}

fn encode_core_payloads(
    sources: &SourceMap,
    input: &SourceCompletionInput,
    include_full: bool,
    sources_digest: Option<[u8; 32]>,
) -> Option<(u8, Vec<u8>, Option<Vec<u8>>)> {
    use record_storage::Record;
    let packages = non_toolchain_packages(sources);
    let stored_sources = input.typing.typed().symbols.source_map()?;
    let has_no_pending = input.pending_bodies.pending_machines().next().is_none();
    let write_full = include_full || !has_no_pending;
    let flags = if has_no_pending {
        CORE_FLAG_HAS_NO_PENDING
    } else {
        0
    } | if write_full { CORE_FLAG_HAS_FULL } else { 0 };

    let fast_payload = encode_fast_core_payload(
        sources,
        input.typing.typed(),
        &input.pending_pre_checks,
        sources_digest,
    )?;

    let full_payload = if write_full {
        let (has_declaration_scope, declaration_scope) =
            snapshot_scope(input.context.declaration_scope.as_deref(), &packages);
        Some(
            crate::source_symbols::with_omitted_symbol_table_sources(|| {
                let mut writer = record_storage::RecordWriter::new(core_record_limits());
                input
                    .typing
                    .resolved()
                    .write_deduplicated_symbols(Some(&input.typing.typed().symbols), &mut writer)?;
                input.pending_bodies.write_deduplicated(
                    &input.typing.shared_resolved(),
                    Some(stored_sources.as_ref()),
                    &mut writer,
                )?;
                input.context.bindings.write(&mut writer)?;
                input
                    .context
                    .build_helper_identity
                    .to_string()
                    .write(&mut writer)?;
                input.context.purpose.write(&mut writer)?;
                has_declaration_scope.write(&mut writer)?;
                declaration_scope.write(&mut writer)?;
                input.demand_completed.write(&mut writer)?;
                Ok::<_, record_storage::RecordError>(writer.finish())
            })
            .ok()?,
        )
    } else {
        None
    };

    Some((flags, fast_payload, full_payload))
}

fn finalize_core_entry_bytes(
    key: &[u8; 32],
    flags: u8,
    mut entry: Vec<u8>,
    full_payload: Option<&[u8]>,
    hash_domain: impl Fn(&[u8], &[&[u8]]) -> [u8; 32],
) -> Option<Vec<u8>> {
    let (header, fast_payload) = entry.split_at_mut_checked(CORE_HEADER_BYTES)?;
    let fast_len = u32::try_from(fast_payload.len()).ok()?;
    let flags_byte = [flags];
    let fast_digest = hash_domain(PAYLOAD_DOMAIN, &[key, &flags_byte, fast_payload]);
    let full_digest = match full_payload {
        Some(payload) => hash_domain(PAYLOAD_DOMAIN, &[key, &fast_digest, payload]),
        None => [0u8; 32],
    };
    let (magic, metadata) = header.split_at_mut(CORE_MAGIC.len());
    magic.copy_from_slice(CORE_MAGIC);
    metadata[0] = flags;
    metadata[1..5].copy_from_slice(&fast_len.to_le_bytes());
    let (fast_hash, full_hash) = metadata[5..].split_at_mut(32);
    fast_hash.copy_from_slice(&fast_digest);
    full_hash.copy_from_slice(&full_digest);
    if let Some(payload) = full_payload {
        entry.reserve_exact(payload.len());
        entry.extend_from_slice(payload);
    }
    Some(entry)
}

#[cfg(test)]
fn encode_core_entry(
    sources: &SourceMap,
    input: &SourceCompletionInput,
    key: &[u8; 32],
    include_full: bool,
) -> Option<Vec<u8>> {
    let (flags, fast_payload, full_payload) =
        encode_core_payloads(sources, input, include_full, None)?;
    finalize_core_entry_bytes(
        key,
        flags,
        fast_payload,
        full_payload.as_deref(),
        core_store::hash_domain,
    )
}

#[cfg(test)]
fn decode_core_entry(
    bytes: &[u8],
    expected_key: &[u8; 32],
    sources: &Arc<SourceMap>,
    need_full: bool,
) -> Option<LoadedPrecheckedCore> {
    decode_core_entry_with_sources_digest(bytes, expected_key, None, sources, need_full)
}

fn decode_core_entry_with_sources_digest(
    bytes: &[u8],
    expected_key: &[u8; 32],
    expected_sources_digest: Option<[u8; 32]>,
    sources: &Arc<SourceMap>,
    need_full: bool,
) -> Option<LoadedPrecheckedCore> {
    use record_storage::Record;
    let header_len = CORE_HEADER_BYTES;
    if bytes.len() < header_len || &bytes[..CORE_MAGIC.len()] != CORE_MAGIC {
        return None;
    }
    let flags = bytes[CORE_MAGIC.len()];
    if (flags & !(CORE_FLAG_HAS_NO_PENDING | CORE_FLAG_HAS_FULL)) != 0 {
        return None;
    }
    let has_no_pending = (flags & CORE_FLAG_HAS_NO_PENDING) != 0;
    let has_full = (flags & CORE_FLAG_HAS_FULL) != 0;
    if !has_full && (need_full || !has_no_pending) {
        return None;
    }
    let fast_len = u32::from_le_bytes(
        bytes[CORE_MAGIC.len() + 1..CORE_MAGIC.len() + 5]
            .try_into()
            .ok()?,
    ) as usize;
    let fast_digest_start = CORE_MAGIC.len() + 5;
    let full_digest_start = fast_digest_start + 32;
    let fast_digest = &bytes[fast_digest_start..full_digest_start];
    let full_digest = &bytes[full_digest_start..header_len];
    let fast_end = header_len.checked_add(fast_len)?;
    if fast_end > bytes.len() {
        return None;
    }
    let fast_payload = &bytes[header_len..fast_end];
    let full_payload = &bytes[fast_end..];
    if !has_full && (!full_payload.is_empty() || full_digest != [0u8; 32]) {
        return None;
    }
    let decode_fast = || -> Option<(typed_trees::TypedTrees, Vec<PreCheckEvaluation>)> {
        let mut fast_reader =
            record_storage::RecordReader::<()>::new(fast_payload, core_record_limits()).ok()?;
        let stored_sources_digest = <[u8; 32]>::read(&mut fast_reader).ok()?;
        let expected_sources_digest = match expected_sources_digest {
            Some(digest) => digest,
            None => core_sources_digest(sources.as_ref())?,
        };
        if stored_sources_digest != expected_sources_digest {
            return None;
        }
        let mut typed =
            typed_trees::TypedTrees::read_parallel_sections(&mut fast_reader, core_record_limits())
                .ok()?;
        let stored_pre_checks = Vec::<StoredPreCheck>::read(&mut fast_reader).ok()?;
        fast_reader.finish().ok()?;
        typed.replace_sources(Arc::clone(sources));
        let pending_pre_checks = restore_pre_checks(stored_pre_checks);
        Some((typed, pending_pre_checks))
    };
    let (actual_fast_digest, fast_decoded) = if worker_budget::current_workers() > 1 {
        worker_budget::join(
            || core_store::hash_domain(PAYLOAD_DOMAIN, &[expected_key, &[flags], fast_payload]),
            decode_fast,
        )
    } else {
        (
            core_store::hash_domain(PAYLOAD_DOMAIN, &[expected_key, &[flags], fast_payload]),
            decode_fast(),
        )
    };
    if fast_digest != actual_fast_digest {
        return None;
    }
    let (typed, pending_pre_checks) = fast_decoded?;

    if !need_full && has_no_pending {
        return Some(LoadedPrecheckedCore::Finalized {
            typed: Arc::new(typed),
            pending_pre_checks,
        });
    }

    let decode_full = || -> Option<_> {
        let mut full_reader =
            record_storage::RecordReader::<()>::new(full_payload, core_record_limits()).ok()?;
        let resolved =
            SeededTypingBase::read_resolved_deduplicated(&typed.symbols, sources, &mut full_reader)
                .ok()?;
        let pending_bodies = resolution::DeferredResolvedFrontier::read_deduplicated(
            &resolved,
            Some(sources),
            &mut full_reader,
        )
        .ok()?;
        let bindings = Vec::<SourceScopedTopLevelBinding>::read(&mut full_reader).ok()?;
        let build_helper_identity = String::read(&mut full_reader).ok()?;
        let purpose = DependencyScope::read(&mut full_reader).ok()?;
        let has_declaration_scope = bool::read(&mut full_reader).ok()?;
        let declaration_scope_matrix = StoredScopeMatrix::read(&mut full_reader).ok()?;
        let demand_completed = bool::read(&mut full_reader).ok()?;
        full_reader.finish().ok()?;
        let declaration_scope = restore_scope(has_declaration_scope, declaration_scope_matrix);
        Some((
            resolved,
            pending_bodies,
            bindings,
            build_helper_identity,
            purpose,
            declaration_scope,
            demand_completed,
        ))
    };
    let (actual_full_digest, full_decoded) = if worker_budget::current_workers() > 1 {
        worker_budget::join(
            || core_store::hash_domain(PAYLOAD_DOMAIN, &[expected_key, fast_digest, full_payload]),
            decode_full,
        )
    } else {
        (
            core_store::hash_domain(PAYLOAD_DOMAIN, &[expected_key, fast_digest, full_payload]),
            decode_full(),
        )
    };
    if full_digest != actual_full_digest {
        return None;
    }
    let (
        resolved,
        pending_bodies,
        bindings,
        build_helper_identity,
        purpose,
        declaration_scope,
        demand_completed,
    ) = full_decoded?;
    Some(LoadedPrecheckedCore::Full(Arc::new(
        SourceCompletionInput {
            typing: SeededTypingBase::from_parts(resolved, Arc::new(typed)),
            pending_bodies,
            pending_pre_checks,
            context: SourceContext {
                bindings,
                declaration_scope,
                build_helper_identity: Cow::Owned(build_helper_identity),
                purpose,
            },
            demand_completed,
        },
    )))
}

#[cfg(test)]
mod tests {
    use super::*;
    use source_admission::SourceOrigin;
    use source_text::SourceId;
    use std::path::PathBuf;

    fn toolchain_sources() -> SourceMap {
        let mut sources = SourceMap::default();
        let _ = sources.add_checked_instance(
            PathBuf::from("/toolchain/core/sample.omg"),
            "machine id(x: u64) -> u64 { x }",
            PathBuf::from("/toolchain"),
            None,
            SourceOrigin::Toolchain,
            source_admission::SourceResolutionStratum::Base,
            DependencyScope::Product,
        );
        sources
    }

    #[test]
    fn core_key_changes_with_build_helper_optimizations_and_targets() {
        let sources = toolchain_sources();
        let base_context = SourceContext {
            bindings: Vec::new(),
            declaration_scope: None,
            build_helper_identity: std::borrow::Cow::Borrowed(""),
            purpose: DependencyScope::Product,
        };
        let base_scope = PrecheckedCoreScope {
            optimizations: optimization::PsiOptimizationSelections::default(),
            target_profiles: vec!["linux_x86_64".to_owned()],
        };
        let empty_selection = [0u8; 32];
        let key_product = prechecked_core_key(
            &sources,
            &empty_selection,
            &base_context,
            &base_scope,
            &BodyDemandRequest::Default,
        )
        .unwrap();

        let build_context = SourceContext {
            purpose: DependencyScope::Build,
            build_helper_identity: std::borrow::Cow::Borrowed("linux_x86_64"),
            ..base_context.clone()
        };
        let key_build = prechecked_core_key(
            &sources,
            &empty_selection,
            &build_context,
            &base_scope,
            &BodyDemandRequest::Default,
        )
        .unwrap();
        assert_ne!(key_product, key_build);

        let opt_scope = PrecheckedCoreScope {
            optimizations: optimization::PsiOptimizationSelections::new([
                optimization::PsiOptimization::ControlFlowCleanup,
            ])
            .unwrap(),
            target_profiles: vec!["linux_x86_64".to_owned()],
        };
        let key_opt = prechecked_core_key(
            &sources,
            &empty_selection,
            &base_context,
            &opt_scope,
            &BodyDemandRequest::Default,
        )
        .unwrap();
        assert_ne!(key_product, key_opt);

        let multi_target_scope = PrecheckedCoreScope {
            optimizations: optimization::PsiOptimizationSelections::default(),
            target_profiles: vec!["linux_x86_64".to_owned(), "windows_x86_64".to_owned()],
        };
        let key_targets = prechecked_core_key(
            &sources,
            &empty_selection,
            &base_context,
            &multi_target_scope,
            &BodyDemandRequest::Default,
        )
        .unwrap();
        assert_ne!(key_product, key_targets);
        assert_eq!(
            SourceId(0),
            sources.selected_files().next().unwrap().source_id
        );
    }

    #[test]
    fn core_key_distinguishes_dual_entry_with_build_entry_and_root_sources() {
        let dual_text = "machine build_a() -> u64 { 1 }\nmachine build_b() -> u64 { 2 }\nmachine main() -> u64 { 0 }\n";
        let mut sources = SourceMap::default();
        let build_id = sources
            .add_checked_instance(
                PathBuf::from("/pkg/dual.omg"),
                dual_text,
                PathBuf::from("/pkg"),
                None,
                SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                DependencyScope::Build,
            )
            .source_id;
        let product_id = sources
            .add_checked_instance(
                PathBuf::from("/pkg/dual.omg"),
                dual_text,
                PathBuf::from("/pkg"),
                None,
                SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                DependencyScope::Product,
            )
            .source_id;
        let core_id = sources
            .add_checked_instance(
                PathBuf::from("/toolchain/core/sample.omg"),
                "machine id(x: u64) -> u64 { x }",
                PathBuf::from("/toolchain"),
                None,
                SourceOrigin::Toolchain,
                source_admission::SourceResolutionStratum::Base,
                DependencyScope::Product,
            )
            .source_id;
        let sources = Arc::new(sources);
        let parsed = crate::ParsedStageSources::parse(
            Arc::clone(&sources),
            vec![build_id, product_id],
            Vec::new(),
        )
        .unwrap();
        let base_req = parsed
            .into_request("", DependencyScope::Product, product_id)
            .unwrap();
        let decl_for = |name: &str| {
            let start = dual_text.find(name).unwrap();
            let span = source_text::Span::new(start, start + name.len());
            let file = sources.get(build_id).unwrap().clone();
            source_admission::RetainedDeclaration::from_source_occurrence(
                file,
                span,
                symbols::SymbolKind::Machine,
            )
        };
        let req_a = base_req
            .clone()
            .with_build_entry(Some(&decl_for("build_a")));
        let req_b = base_req
            .clone()
            .with_build_entry(Some(&decl_for("build_b")));
        let mut req_diff_roots = base_req;
        req_diff_roots.root_sources = vec![product_id, core_id];

        let context = SourceContext {
            bindings: Vec::new(),
            declaration_scope: None,
            build_helper_identity: std::borrow::Cow::Borrowed(""),
            purpose: DependencyScope::Product,
        };
        let digest_a =
            source_selection_digest(&req_a.root_sources, &req_a.source_items, &req_a.syntax)
                .unwrap();
        let digest_b =
            source_selection_digest(&req_b.root_sources, &req_b.source_items, &req_b.syntax)
                .unwrap();
        let digest_roots = source_selection_digest(
            &req_diff_roots.root_sources,
            &req_diff_roots.source_items,
            &req_diff_roots.syntax,
        )
        .unwrap();
        assert_ne!(digest_a, digest_b);
        assert_ne!(digest_a, digest_roots);

        let key_a = prechecked_core_key(
            &req_a.sources,
            &digest_a,
            &context,
            &req_a.core_scope,
            &BodyDemandRequest::Default,
        )
        .unwrap();
        let key_b = prechecked_core_key(
            &req_b.sources,
            &digest_b,
            &context,
            &req_b.core_scope,
            &BodyDemandRequest::Default,
        )
        .unwrap();
        let key_roots = prechecked_core_key(
            &req_diff_roots.sources,
            &digest_roots,
            &context,
            &req_diff_roots.core_scope,
            &BodyDemandRequest::Default,
        )
        .unwrap();
        assert_ne!(key_a, key_b);
        assert_ne!(key_a, key_roots);
    }

    #[test]
    fn core_key_matches_relocated_user_root_and_rejects_mismatched_logical_name() {
        let make_sources = |user_root: &str, file_rel: &str, text: &str| {
            let mut sources = SourceMap::default();
            let _ = sources.add_checked_instance(
                PathBuf::from(format!("{user_root}/{file_rel}")),
                text,
                PathBuf::from(user_root),
                None,
                SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                DependencyScope::Product,
            );
            let _ = sources.add_checked_instance(
                PathBuf::from("/toolchain/core/sample.omg"),
                "machine id(x: u64) -> u64 { x }",
                PathBuf::from("/toolchain"),
                None,
                SourceOrigin::Toolchain,
                source_admission::SourceResolutionStratum::Base,
                DependencyScope::Product,
            );
            sources
        };

        let stage_a = make_sources(
            "/tmp/omega-program-launch-aaa/workloads/floor",
            "main.omg",
            "machine main() -> u64 { 0 }\n",
        );
        let stage_b = make_sources(
            "/tmp/omega-program-launch-bbb/workloads/floor",
            "main.omg",
            "machine main() -> u64 { 0 }\n",
        );
        let other_rel = make_sources(
            "/tmp/omega-program-launch-bbb/workloads/floor",
            "other.omg",
            "machine main() -> u64 { 0 }\n",
        );
        let other_src = make_sources(
            "/tmp/omega-program-launch-bbb/workloads/floor",
            "main.omg",
            "machine main() -> u64 { 1 }\n",
        );

        assert!(stage_a.equivalent_for_core_reuse(&stage_b));
        assert!(!stage_a.equivalent_for_core_reuse(&other_rel));
        assert!(!stage_a.equivalent_for_core_reuse(&other_src));

        let context = SourceContext {
            bindings: Vec::new(),
            declaration_scope: None,
            build_helper_identity: std::borrow::Cow::Borrowed(""),
            purpose: DependencyScope::Product,
        };
        let scope = PrecheckedCoreScope {
            optimizations: optimization::PsiOptimizationSelections::default(),
            target_profiles: vec!["linux_x86_64".to_owned()],
        };
        let empty_selection = [0u8; 32];
        let key_a = prechecked_core_key(
            &stage_a,
            &empty_selection,
            &context,
            &scope,
            &BodyDemandRequest::Default,
        )
        .unwrap();
        let key_b = prechecked_core_key(
            &stage_b,
            &empty_selection,
            &context,
            &scope,
            &BodyDemandRequest::Default,
        )
        .unwrap();
        let key_rel = prechecked_core_key(
            &other_rel,
            &empty_selection,
            &context,
            &scope,
            &BodyDemandRequest::Default,
        )
        .unwrap();
        let key_src = prechecked_core_key(
            &other_src,
            &empty_selection,
            &context,
            &scope,
            &BodyDemandRequest::Default,
        )
        .unwrap();
        assert_eq!(key_a, key_b);
        assert_ne!(key_a, key_rel);
        assert_ne!(key_a, key_src);
    }

    #[test]
    fn cache_headers_preserve_payload_bytes_and_digest_domains() {
        let key = [7; 32];
        let mut base = vec![0; BASE_HEADER_BYTES];
        base.extend_from_slice(b"base");
        let encoded = finalize_base_entry_bytes(&key, base, core_store::hash_domain).unwrap();
        let digest = core_store::hash_domain(BASE_PAYLOAD_DOMAIN, &[&key, b"base"]);
        assert_eq!(&encoded[..8], BASE_MAGIC);
        assert_eq!(&encoded[8..40], &digest);
        assert_eq!(&encoded[40..], b"base");

        let mut core = vec![0; CORE_HEADER_BYTES];
        core.extend_from_slice(b"fast");
        let flags = CORE_FLAG_HAS_FULL;
        let encoded =
            finalize_core_entry_bytes(&key, flags, core, Some(b"full"), core_store::hash_domain)
                .unwrap();
        let fast = core_store::hash_domain(PAYLOAD_DOMAIN, &[&key, &[flags], b"fast"]);
        let full = core_store::hash_domain(PAYLOAD_DOMAIN, &[&key, &fast, b"full"]);
        assert_eq!(&encoded[..8], CORE_MAGIC);
        assert_eq!(encoded[8], flags);
        assert_eq!(&encoded[9..13], &4u32.to_le_bytes());
        assert_eq!(&encoded[13..45], &fast);
        assert_eq!(&encoded[45..77], &full);
        assert_eq!(&encoded[77..], b"fastfull");
    }

    #[test]
    fn base_and_two_section_core_entries_round_trip_and_reject_tampered_digests() {
        let mut sources = SourceMap::default();
        let user_id = sources
            .add_checked_instance(
                PathBuf::from("/pkg/app/main.omg"),
                "machine main() -> u64 { helper(1) }\n",
                PathBuf::from("/pkg/app"),
                None,
                SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                DependencyScope::Product,
            )
            .source_id;
        let _core_id = sources
            .add_checked_instance(
                PathBuf::from("/toolchain/core/helper.omg"),
                "machine helper(x: u64) -> u64 { x }\n",
                PathBuf::from("/toolchain"),
                None,
                SourceOrigin::Toolchain,
                source_admission::SourceResolutionStratum::Base,
                DependencyScope::Product,
            )
            .source_id;
        let sources = Arc::new(sources);
        let parsed =
            crate::ParsedStageSources::parse(Arc::clone(&sources), vec![user_id], Vec::new())
                .unwrap();
        let mut req = parsed
            .into_request("", DependencyScope::Product, user_id)
            .unwrap();
        req.syntax
            .materialize_deferred(
                &req.sources,
                &mut req.source_items,
                &mut crate::CompileTimings::default(),
            )
            .unwrap();
        let frontier = resolution::resolve(resolution::ResolutionRequest {
            syntax: Arc::unwrap_or_clone(req.syntax.trees),
            sources: Some(Arc::clone(&sources)),
            top_level_bindings: Vec::new(),
            retained_base: None,
        })
        .unwrap();
        let mut frontier = frontier;
        let pending = frontier
            .pending_machines_in(resolution::DeferredBodyScope::All)
            .unwrap();
        if !pending.is_empty() {
            frontier = frontier.advance_machine_bodies(&pending).unwrap();
        }
        let typing =
            symbol_resolved_trees_to_typed_trees::lower_symbol_resolved_trees_to_seeded_base(
                frontier.shared_trees(),
            )
            .unwrap();
        let key = [0x42u8; 32];

        // 1. Dedicated base format (`OMGBAS02`) round-trip + tamper negative twin.
        let base_bytes = encode_base_entry(&sources, &typing, &[], &key).unwrap();
        assert_eq!(&base_bytes[..BASE_MAGIC.len()], BASE_MAGIC);
        let restored_base = decode_base_entry(&base_bytes, &key, &sources).unwrap();
        assert_eq!(
            restored_base.typing.typed().machines().len(),
            typing.typed().machines().len()
        );
        assert!(restored_base.typing.typed().symbols.source_map().is_some());
        assert!(
            restored_base
                .typing
                .resolved()
                .symbols
                .source_map()
                .is_some()
        );
        let mut tampered_base = base_bytes.clone();
        let last = tampered_base.len() - 1;
        tampered_base[last] ^= 0xff;
        assert!(decode_base_entry(&tampered_base, &key, &sources).is_none());

        // 2. Finalized-only core format (`OMGCOR03`, `include_full = false`):
        //    succeeds for non-retained loads, refuses retained full loads and tampering.
        let input = SourceCompletionInput {
            typing,
            pending_bodies: frontier,
            pending_pre_checks: Vec::new(),
            context: SourceContext {
                bindings: Vec::new(),
                declaration_scope: None,
                build_helper_identity: std::borrow::Cow::Borrowed(""),
                purpose: DependencyScope::Product,
            },
            demand_completed: true,
        };
        let finalized_bytes = encode_core_entry(&sources, &input, &key, false).unwrap();
        assert_eq!(&finalized_bytes[..CORE_MAGIC.len()], CORE_MAGIC);
        let fast_only = decode_core_entry(&finalized_bytes, &key, &sources, false).unwrap();
        match fast_only {
            LoadedPrecheckedCore::Finalized { typed, .. } => {
                assert_eq!(
                    typed.machines().len(),
                    input.typing.typed().machines().len()
                );
                assert!(typed.symbols.source_map().is_some());
            }
            LoadedPrecheckedCore::Full(_) => panic!("expected fast finalized decode"),
        }
        // Negative twins: finalized-only entry refuses full decode, trailing bytes, or tampered fast digest.
        assert!(decode_core_entry(&finalized_bytes, &key, &sources, true).is_none());
        let mut with_trailing = finalized_bytes.clone();
        with_trailing.push(0);
        assert!(decode_core_entry(&with_trailing, &key, &sources, false).is_none());
        let mut tampered_finalized = finalized_bytes.clone();
        let last_finalized = tampered_finalized.len() - 1;
        tampered_finalized[last_finalized] ^= 0xff;
        assert!(decode_core_entry(&tampered_finalized, &key, &sources, false).is_none());

        // 3. Full two-section core format (`OMGCOR03`, `include_full = true`):
        //    strictly larger than finalized-only, supports both fast and full decode.
        let core_bytes = encode_core_entry(&sources, &input, &key, true).unwrap();
        assert_eq!(&core_bytes[..CORE_MAGIC.len()], CORE_MAGIC);
        assert!(finalized_bytes.len() < core_bytes.len());

        let fast = decode_core_entry(&core_bytes, &key, &sources, false).unwrap();
        match fast {
            LoadedPrecheckedCore::Finalized { typed, .. } => {
                assert_eq!(
                    typed.machines().len(),
                    input.typing.typed().machines().len()
                );
                assert!(typed.symbols.source_map().is_some());
            }
            LoadedPrecheckedCore::Full(_) => panic!("expected fast finalized decode"),
        }

        let full = decode_core_entry(&core_bytes, &key, &sources, true).unwrap();
        match full {
            LoadedPrecheckedCore::Full(restored) => {
                assert!(Arc::ptr_eq(
                    &restored.typing.shared_resolved(),
                    &restored.pending_bodies.shared_trees()
                ));
                assert_eq!(
                    restored.typing.typed().machines().len(),
                    input.typing.typed().machines().len()
                );
            }
            LoadedPrecheckedCore::Finalized { .. } => panic!("expected full decode"),
        }

        // Negative twin: tampering Section 2 rejects full decode.
        let mut tampered_full = core_bytes.clone();
        let last = tampered_full.len() - 1;
        tampered_full[last] ^= 0xff;
        assert!(decode_core_entry(&tampered_full, &key, &sources, true).is_none());

        // Negative twin: tampering Section 1 rejects both fast and full decode.
        let header_len = CORE_HEADER_BYTES;
        let mut tampered_fast = core_bytes;
        tampered_fast[header_len] ^= 0xff;
        assert!(decode_core_entry(&tampered_fast, &key, &sources, false).is_none());
        assert!(decode_core_entry(&tampered_fast, &key, &sources, true).is_none());
    }

    #[test]
    fn prechecked_base_key_ignores_relocated_non_toolchain_root_and_tracks_content() {
        let make_sources = |pkg_root: &str, body: &str| {
            let mut sources = toolchain_sources();
            let pkg = PackageKeyIdentity::from_digest([7u8; 32]).unwrap();
            let _ = sources.add_checked_instance(
                PathBuf::from(format!("{pkg_root}/lib.omg")),
                body,
                PathBuf::from(pkg_root),
                Some(pkg),
                SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                DependencyScope::Product,
            );
            sources
        };
        let s1 = make_sources("/tmp/stage-a/dep", "machine dep() -> u64 { 1 }");
        let s2 = make_sources("/tmp/stage-b/dep", "machine dep() -> u64 { 1 }");
        let s3 = make_sources("/tmp/stage-b/dep", "machine dep() -> u64 { 2 }");
        let sel = [0x11u8; 32];
        let scope = PrecheckedCoreScope::default();
        let k1 = prechecked_base_key(&s1, &sel, &[], None, "", DependencyScope::Product, &scope)
            .unwrap();
        let k2 = prechecked_base_key(&s2, &sel, &[], None, "", DependencyScope::Product, &scope)
            .unwrap();
        let k3 = prechecked_base_key(&s3, &sel, &[], None, "", DependencyScope::Product, &scope)
            .unwrap();
        assert_eq!(k1, k2, "relocated non-toolchain root should reuse base key");
        assert_ne!(k1, k3, "different dependency content must change base key");
    }

    #[test]
    fn pending_store_writes_serialize_read_after_write_and_flush_cleanly() {
        struct MemoryBackend {
            written: Mutex<Vec<(String, String, Vec<u8>)>>,
        }
        impl core_store::CoreArtifactBackend for MemoryBackend {
            fn compiler_binary_identity(&self) -> &str {
                "mem-test"
            }
            fn toolchain_identity(&self) -> Option<String> {
                Some("mem-toolchain".to_owned())
            }
            fn hash_domain(&self, domain: &[u8], segments: &[&[u8]]) -> [u8; 32] {
                core_store::hash_domain(domain, segments)
            }
            fn read_entry(&self, _: &str, _: &str, _: usize) -> Option<Vec<u8>> {
                None
            }
            fn write_entry(&self, sublane: &str, key_hex: &str, bytes: &[u8]) {
                self.written.lock().unwrap().push((
                    sublane.to_owned(),
                    key_hex.to_owned(),
                    bytes.to_vec(),
                ));
            }
        }
        static BACKEND: OnceLock<MemoryBackend> = OnceLock::new();
        let backend = BACKEND.get_or_init(|| MemoryBackend {
            written: Mutex::new(Vec::new()),
        });
        let key = [0x99u8; 32];
        let mut fast_payload = vec![0; CORE_HEADER_BYTES];
        fast_payload.extend_from_slice(&[1, 2, 3, 4]);
        enqueue_core_store_write(PendingWriteJob {
            backend,
            sublane: "core",
            key,
            payload: PendingWritePayload::Core {
                flags: CORE_FLAG_HAS_NO_PENDING,
                fast_payload,
                full_payload: None,
            },
        });
        wait_for_pending_write("core", key);
        flush_pending_core_store_writes();
        let written = backend.written.lock().unwrap();
        let expected_hex = core_store::format_hex_digest(&key);
        assert!(written.iter().any(|(sub, hex, bytes)| sub == "core"
            && hex == &expected_hex
            && bytes.starts_with(CORE_MAGIC)
            && bytes[CORE_HEADER_BYTES..] == [1, 2, 3, 4]));
    }

    #[test]
    fn declaration_entry_files_core_key_separates_demand_kinds_and_entry_lists() {
        let sources = toolchain_sources();
        let context = SourceContext {
            bindings: Vec::new(),
            declaration_scope: None,
            build_helper_identity: std::borrow::Cow::Borrowed(""),
            purpose: DependencyScope::Product,
        };
        let scope = PrecheckedCoreScope {
            optimizations: optimization::PsiOptimizationSelections::default(),
            target_profiles: vec!["linux_x86_64".to_owned()],
        };
        let empty_selection = [0u8; 32];

        let key_default = prechecked_core_key(
            &sources,
            &empty_selection,
            &context,
            &scope,
            &BodyDemandRequest::Default,
        )
        .unwrap();
        let key_product = prechecked_core_key(
            &sources,
            &empty_selection,
            &context,
            &scope,
            &BodyDemandRequest::ProductDemand {
                subject_files: vec![SourceId(0)],
                extra_files: Vec::new(),
                provider_conformances: Vec::new(),
            },
        )
        .unwrap();
        let key_empty_decl = prechecked_core_key(
            &sources,
            &empty_selection,
            &context,
            &scope,
            &BodyDemandRequest::DeclarationEntryFiles(Vec::new()),
        )
        .unwrap();
        let key_decl_0 = prechecked_core_key(
            &sources,
            &empty_selection,
            &context,
            &scope,
            &BodyDemandRequest::DeclarationEntryFiles(vec![SourceId(0)]),
        )
        .unwrap();
        let key_decl_1 = prechecked_core_key(
            &sources,
            &empty_selection,
            &context,
            &scope,
            &BodyDemandRequest::DeclarationEntryFiles(vec![SourceId(1)]),
        )
        .unwrap();

        assert_ne!(key_empty_decl, key_default);
        assert_ne!(key_decl_0, key_product);
        assert_ne!(key_empty_decl, key_decl_0);
        assert_ne!(key_decl_0, key_decl_1);
    }
}
