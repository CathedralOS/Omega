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
use std::sync::{Arc, Mutex, OnceLock};
use symbol_resolved_trees_to_typed_trees::SeededTypingBase;
use syntax_trees_to_symbol_resolved_trees as resolution;

const CORE_MAGIC: &[u8; 8] = b"OMGCOR01";
const KEY_DOMAIN: &[u8] = b"omega-prechecked-core-key-v1";
const BASE_KEY_DOMAIN: &[u8] = b"omega-prechecked-core-base-key-v1";
const PAYLOAD_DOMAIN: &[u8] = b"omega-prechecked-core-payload-v1";
const MAXIMUM_CORE_ENTRY_BYTES: usize = 128 * 1024 * 1024;
const MAX_IN_PROCESS_CORES: usize = 8;

static RETAINED_CORES: OnceLock<Mutex<Vec<([u8; 32], Arc<SourceCompletionInput>)>>> =
    OnceLock::new();

static RETAINED_BASES: OnceLock<Mutex<Vec<([u8; 32], Arc<SourceCompletionInput>)>>> =
    OnceLock::new();

fn retained_cores() -> &'static Mutex<Vec<([u8; 32], Arc<SourceCompletionInput>)>> {
    RETAINED_CORES.get_or_init(|| Mutex::new(Vec::new()))
}

fn retained_bases() -> &'static Mutex<Vec<([u8; 32], Arc<SourceCompletionInput>)>> {
    RETAINED_BASES.get_or_init(|| Mutex::new(Vec::new()))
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

#[derive(record_storage::Record)]
struct StoredCoreRecord {
    typing: SeededTypingBase,
    pending_bodies: resolution::DeferredResolvedFrontier,
    bindings: Vec<SourceScopedTopLevelBinding>,
    build_helper_identity: String,
    purpose: DependencyScope,
    has_declaration_scope: bool,
    declaration_scope: StoredScopeMatrix,
    pending_pre_checks: Vec<StoredPreCheck>,
    demand_completed: bool,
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
    packages.sort_unstable();
    packages.dedup();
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
    let encode_conformances =
        |provider_conformances: &[(std::path::PathBuf, source_text::Span)]| {
            provider_conformances
                .iter()
                .map(|(path, span)| {
                    let ids = sources.matching_source_ids(path);
                    if !ids.is_empty() {
                        (true, ids, String::new(), span.start, span.end)
                    } else {
                        (
                            false,
                            Vec::new(),
                            path.to_string_lossy().into_owned(),
                            span.start,
                            span.end,
                        )
                    }
                })
                .collect::<Vec<_>>()
        };
    match body_demand {
        BodyDemandRequest::Default => Some(vec![0u8]),
        BodyDemandRequest::DeclarationEntryFiles(_) => None,
        BodyDemandRequest::BuildDemand {
            entry_machine,
            subject_files,
            provider_conformances,
            ..
        } => {
            let conformances = encode_conformances(provider_conformances);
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
            let conformances = encode_conformances(provider_conformances);
            let subjects: Vec<u64> = subject_files.iter().map(|id| id.0 as u64).collect();
            let extras: Vec<u64> = extra_files.iter().map(|id| id.0 as u64).collect();
            let payload = (2u8, subjects, extras, conformances);
            record_storage::encode(&payload, core_record_limits()).ok()
        }
    }
}

fn encode_item_identity(
    syntax: &syntax_trees::SyntaxTrees,
    handle: syntax_trees::item::ItemHandle,
) -> (u8, Vec<(String, u64, u64, u64)>) {
    use syntax_trees::item::Item;
    let id_tuple = |ident: &syntax_trees::identifier::Identifier| {
        let span = ident.source_span();
        (
            ident.as_str(syntax).to_owned(),
            span.source_id.0 as u64,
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

pub(super) fn source_selection_digest(
    root_sources: &[source_text::SourceId],
    source_items: &[(source_text::SourceId, crate::SourceItems)],
    syntax: &syntax_trees::SyntaxTrees,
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
            let item_identities: Vec<_> = source_items
                .handles
                .iter()
                .map(|&handle| encode_item_identity(syntax, handle))
                .collect();
            (
                id.0 as u64,
                source_items.declares_build_data(),
                build_machines,
                item_identities,
            )
        })
        .collect();
    let encoded = record_storage::encode(&(roots, items), core_record_limits()).ok()?;
    Some(core_store::hash_domain(
        b"omega-prechecked-core-selection-v1",
        &[&encoded],
    ))
}

pub(super) fn prechecked_core_key(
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
    let mut sorted_targets = scope.target_profiles.clone();
    sorted_targets.sort_unstable();
    sorted_targets.dedup();
    let targets_bytes = record_storage::encode(&sorted_targets, core_record_limits()).ok()?;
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
    let files_digest = core_store::hash_domain(
        b"omega-prechecked-core-sources-v3",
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
    let mut sorted_targets = scope.target_profiles.clone();
    sorted_targets.sort_unstable();
    sorted_targets.dedup();
    let targets_bytes = record_storage::encode(&sorted_targets, core_record_limits()).ok()?;
    let purpose_byte = match purpose {
        DependencyScope::Build => [0u8],
        DependencyScope::Product => [1u8],
    };
    let bindings_bytes =
        record_storage::encode(&base_bindings.to_vec(), core_record_limits()).ok()?;
    let packages = non_toolchain_packages(base_sources);
    let (has_scope, scope_matrix) = snapshot_scope(base_scope, &packages);
    let scope_bytes =
        record_storage::encode(&(has_scope, scope_matrix), core_record_limits()).ok()?;
    let encoded_sources = record_storage::encode(base_sources, core_record_limits()).ok()?;
    let files_digest = core_store::hash_domain(
        b"omega-prechecked-core-base-sources-v1",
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
) -> Option<SourceCompletionInput> {
    if let Ok(guard) = retained_bases().lock()
        && let Some((_, input)) = guard.iter().find(|(entry_key, _)| *entry_key == key)
        && input
            .typing
            .typed()
            .symbols
            .source_map()
            .is_some_and(|stored| stored.equivalent_selected_for_base_reuse(activation_sources))
    {
        let mut rebound = (**input).clone();
        rebound
            .typing
            .replace_sources(Arc::clone(activation_sources));
        rebound
            .pending_bodies
            .replace_sources(Arc::clone(activation_sources));
        return Some(rebound);
    }
    let backend = core_store::backend()?;
    let key_hex = core_store::format_hex_digest(&key);
    let bytes = backend.read_entry("base", &key_hex, MAXIMUM_CORE_ENTRY_BYTES)?;
    let mut restored = decode_core_entry(&bytes, &key)?;
    if !restored
        .typing
        .typed()
        .symbols
        .source_map()
        .is_some_and(|stored| stored.equivalent_selected_for_base_reuse(activation_sources))
    {
        return None;
    }
    restored
        .typing
        .replace_sources(Arc::clone(activation_sources));
    restored
        .pending_bodies
        .replace_sources(Arc::clone(activation_sources));
    insert_in_process_table(retained_bases(), key, Arc::new(restored.clone()));
    Some(restored)
}

pub(super) fn store_prechecked_base_with_key(
    key: [u8; 32],
    base_sources: &SourceMap,
    input: &Arc<SourceCompletionInput>,
) {
    insert_in_process_table(retained_bases(), key, Arc::clone(input));
    let Some(backend) = core_store::backend() else {
        return;
    };
    let Some(bytes) = encode_core_entry(base_sources, input, &key) else {
        return;
    };
    let key_hex = core_store::format_hex_digest(&key);
    backend.write_entry("base", &key_hex, &bytes);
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
        &request.syntax.trees,
    )?;
    let key = prechecked_core_key(
        &request.sources,
        &selection_digest,
        context,
        &request.core_scope,
        body_demand,
    )?;
    load_prechecked_core_by_key(key, &request.sources)
}

pub(super) fn load_prechecked_core_by_key(
    key: [u8; 32],
    sources: &Arc<SourceMap>,
) -> Option<Arc<SourceCompletionInput>> {
    if let Ok(guard) = retained_cores().lock()
        && let Some((_, input)) = guard.iter().find(|(entry_key, _)| *entry_key == key)
        && let Some(stored) = input.typing.typed().symbols.source_map()
    {
        if stored.as_ref() == sources.as_ref() {
            return Some(Arc::clone(input));
        }
        if stored.equivalent_for_core_reuse(sources.as_ref()) {
            let mut rebound = (**input).clone();
            rebound.typing.replace_sources(Arc::clone(sources));
            rebound.pending_bodies.replace_sources(Arc::clone(sources));
            return Some(Arc::new(rebound));
        }
        return None;
    }
    let backend = core_store::backend()?;
    let key_hex = core_store::format_hex_digest(&key);
    let bytes = backend.read_entry("core", &key_hex, MAXIMUM_CORE_ENTRY_BYTES)?;
    let mut restored = decode_core_entry(&bytes, &key)?;
    let stored = restored.typing.typed().symbols.source_map()?;
    if !stored.equivalent_for_core_reuse(sources.as_ref()) {
        return None;
    }
    if stored.as_ref() != sources.as_ref() {
        restored.typing.replace_sources(Arc::clone(sources));
        restored.pending_bodies.replace_sources(Arc::clone(sources));
    }
    let restored = Arc::new(restored);
    insert_in_process(key, Arc::clone(&restored));
    Some(restored)
}

pub(super) fn store_prechecked_core_with_key(
    key: [u8; 32],
    sources: &SourceMap,
    input: &Arc<SourceCompletionInput>,
) {
    insert_in_process(key, Arc::clone(input));
    let Some(backend) = core_store::backend() else {
        return;
    };
    let Some(bytes) = encode_core_entry(sources, input, &key) else {
        return;
    };
    let key_hex = core_store::format_hex_digest(&key);
    backend.write_entry("core", &key_hex, &bytes);
}

fn insert_in_process(key: [u8; 32], input: Arc<SourceCompletionInput>) {
    insert_in_process_table(retained_cores(), key, input);
}

fn insert_in_process_table(
    table: &Mutex<Vec<([u8; 32], Arc<SourceCompletionInput>)>>,
    key: [u8; 32],
    input: Arc<SourceCompletionInput>,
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

fn encode_core_entry(
    sources: &SourceMap,
    input: &SourceCompletionInput,
    key: &[u8; 32],
) -> Option<Vec<u8>> {
    let packages = non_toolchain_packages(sources);
    let (has_declaration_scope, declaration_scope) =
        snapshot_scope(input.context.declaration_scope.as_deref(), &packages);
    let pending_pre_checks = input
        .pending_pre_checks
        .iter()
        .map(|pending| {
            let (scope, needs_scope_check) = pending.parts();
            let (has_scope, scope) = snapshot_scope(scope.map(Arc::as_ref), &packages);
            StoredPreCheck {
                has_scope,
                scope,
                needs_scope_check,
            }
        })
        .collect();
    let record = StoredCoreRecord {
        typing: input.typing.clone(),
        pending_bodies: input.pending_bodies.clone(),
        bindings: input.context.bindings.clone(),
        build_helper_identity: input.context.build_helper_identity.to_string(),
        purpose: input.context.purpose,
        has_declaration_scope,
        declaration_scope,
        pending_pre_checks,
        demand_completed: input.demand_completed,
    };
    let payload = record_storage::encode(&record, core_record_limits()).ok()?;
    let digest = core_store::hash_domain(PAYLOAD_DOMAIN, &[key, &payload]);
    let mut out = Vec::with_capacity(CORE_MAGIC.len() + digest.len() + payload.len());
    out.extend_from_slice(CORE_MAGIC);
    out.extend_from_slice(&digest);
    out.extend_from_slice(&payload);
    Some(out)
}

fn decode_core_entry(bytes: &[u8], expected_key: &[u8; 32]) -> Option<SourceCompletionInput> {
    let header_len = CORE_MAGIC.len() + 32;
    if bytes.len() < header_len || &bytes[..CORE_MAGIC.len()] != CORE_MAGIC {
        return None;
    }
    let stored_digest = &bytes[CORE_MAGIC.len()..header_len];
    let payload = &bytes[header_len..];
    let actual_digest = core_store::hash_domain(PAYLOAD_DOMAIN, &[expected_key, payload]);
    if stored_digest != actual_digest {
        return None;
    }
    let record: StoredCoreRecord = record_storage::decode(payload, core_record_limits()).ok()?;
    let declaration_scope = restore_scope(record.has_declaration_scope, record.declaration_scope);
    let pending_pre_checks = record
        .pending_pre_checks
        .into_iter()
        .map(|pending| {
            PreCheckEvaluation::from_parts(
                restore_scope(pending.has_scope, pending.scope),
                pending.needs_scope_check,
            )
        })
        .collect();
    Some(SourceCompletionInput {
        typing: record.typing,
        pending_bodies: record.pending_bodies,
        pending_pre_checks,
        context: SourceContext {
            bindings: record.bindings,
            declaration_scope,
            build_helper_identity: std::borrow::Cow::Owned(record.build_helper_identity),
            purpose: record.purpose,
        },
        demand_completed: record.demand_completed,
    })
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
        let digest_a = source_selection_digest(
            &req_a.root_sources,
            &req_a.source_items,
            &req_a.syntax.trees,
        )
        .unwrap();
        let digest_b = source_selection_digest(
            &req_b.root_sources,
            &req_b.source_items,
            &req_b.syntax.trees,
        )
        .unwrap();
        let digest_roots = source_selection_digest(
            &req_diff_roots.root_sources,
            &req_diff_roots.source_items,
            &req_diff_roots.syntax.trees,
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
}
