// Pass 1 of Stage 02's additive side-table resolver: indexes source module scopes, toolchain/build-prelude bindings, file import aliases, top-level and nested declarations, and free machine overload groups over frozen `SyntaxTrees`.

use super::ResolveSink;
use super::symbols::{
    NS_CONFORMANCE, NS_DOMAIN, NS_MATHEMATICAL, NS_MEASURE, NS_TYPE, NS_VALUE,
    SideTableSymbolIndex, SideTableSymbolKind, with_str_path_segments,
};
use crate::source_inputs::SourceMap;
use crate::source_symbols::{SourceScopedTopLevelBinding, is_builtin_type_spelling};
use language_core::bundled_files::BundledFile;
use language_core::sealed_intrinsics::{SealedIntrinsic, SealedIntrinsicCatalog};
use source_text::SourceId;
use symbol_resolved_trees::side_table::{FileAliasEntry, ResolveRefusalKind, SymbolId};
use syntax_trees::SyntaxTrees;
use syntax_trees::identifier::Identifier;
use syntax_trees::item::{
    CapabilityMember, ConformanceMember, DataMember, Item, ItemHandle, Machine, TypeParameterKind,
    UseItem,
};
use syntax_trees::types::TypeReferenceNode;

const BUILD_DESIGNATED_OPERATIONS: &[&str] = &[
    "bind",
    "bind_native",
    "export_native",
    "select_provider",
    "export_provider",
    "select_representation",
    "service",
    "enable_unsafe",
    "accept_boundary",
    "exclude_service",
    "audit_service",
    "await_provider",
    "require_wire_compatibility",
];

pub(crate) fn index_file_aliases(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    sources: Option<&SourceMap>,
    top_level_bindings: &[SourceScopedTopLevelBinding],
) {
    index_scoped_aliases(
        ast,
        sink,
        symbols,
        sources,
        top_level_bindings,
        false,
        |_| true,
    );
}

fn for_each_source_map_file<'a>(
    source_map: &'a SourceMap,
    selected_only: bool,
    mut visit: impl FnMut(&'a source_admission::SourceFile),
) {
    if selected_only {
        for file in source_map.selected_files() {
            visit(file);
        }
    } else {
        for file in source_map.files() {
            visit(file);
        }
    }
}

pub(super) fn index_scoped_aliases(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    sources: Option<&SourceMap>,
    top_level_bindings: &[SourceScopedTopLevelBinding],
    selected_only: bool,
    include: impl Fn(&source_admission::SourceFile) -> bool,
) {
    // Ensure every source present in `SourceMap` or root items has a module scope.
    let mut all_source_ids: Vec<SourceId> = if selected_only {
        Vec::with_capacity(32)
    } else {
        Vec::with_capacity(sources.map_or(0, |map| map.len()) + 4)
    };
    if let Some(source_map) = sources {
        for_each_source_map_file(source_map, selected_only, |file| {
            if include(file) {
                all_source_ids.push(file.source_id);
            }
        });
    }
    all_source_ids.push(ast.source_id);
    let mut last_item_source: Option<SourceId> = None;
    for &item_handle in ast.root_item_handles() {
        let source_id = item_source_id(ast, ast.root_item(item_handle));
        if last_item_source != Some(source_id) {
            last_item_source = Some(source_id);
            all_source_ids.push(source_id);
        }
    }
    all_source_ids.sort_unstable_by_key(|source_id| source_id.0);
    all_source_ids.dedup();
    for source_id in &all_source_ids {
        symbols.ensure_source_module(*source_id);
    }

    // Seed compiler-supplied proof-kernel declarations (`Level`, `Type`, `Strict`, `Squash`,
    // `Box`, `Identity`) into any toolchain `proof/foundation.omg` module scope, and mark
    // `<build-prelude>` + `DependencyScope::Build` sources + designated `Build::*` operations.
    if let Some(source_map) = sources {
        const PROOF_FOUNDATION_DECLARATIONS: &[&str] =
            &["Level", "Type", "Strict", "Squash", "Box", "Identity"];
        let prelude_root = source_admission::source_identity::BUILD_PRELUDE_ROOT;
        let mut user_build_files: Vec<&source_admission::SourceFile> = Vec::new();
        for_each_source_map_file(source_map, selected_only, |file| {
            if !include(file) {
                return;
            }
            if file.dependency_scope == source_provenance::DependencyScope::Build {
                symbols.mark_build_scope_source(file.source_id);
                sink.side_table.build_sources.push(file.source_id);
                if file.origin != source_admission::SourceOrigin::Toolchain {
                    user_build_files.push(file);
                }
                if (selected_only || source_map.source_is_selected(file.source_id))
                    && let Some(companion) = source_map.build_companion_file(file.source_id)
                {
                    sink.side_table
                        .build_companions
                        .push((file.source_id, companion));
                }
            }
            if file.origin != source_admission::SourceOrigin::Toolchain {
                return;
            }
            symbols.mark_toolchain_source(file.source_id);
            let stripped_relative = file.path.strip_prefix(&file.package_root).ok();
            if let Some(relative) = stripped_relative
                && let Some(bundled) = BundledFile::from_core_relative_path(relative)
                && source_map.source_is_selected(file.source_id)
                && source_map.bundled_core_file(file.source_id) == Some(bundled)
            {
                match bundled {
                    hardware @ (BundledFile::CoreX86_64 | BundledFile::CoreAarch64) => {
                        let module = symbols.ensure_source_module(file.source_id);
                        symbols.local.cpu_feature_modules.push((module, hardware));
                    }
                    BundledFile::CoreReflect => {
                        if file.dependency_scope == source_provenance::DependencyScope::Build {
                            let module = symbols.ensure_source_module(file.source_id);
                            symbols.local.build_reflection_modules.push(module);
                        }
                    }
                    BundledFile::CoreLayout => {
                        let module = symbols.ensure_source_module(file.source_id);
                        symbols.local.layout_modules.push(module);
                    }
                    BundledFile::CoreCodeLayout => {
                        let module = symbols.ensure_source_module(file.source_id);
                        symbols.code_layout_modules.push(module);
                    }
                    BundledFile::CoreExternalBinding => {
                        sink.side_table
                            .external_binding_sources
                            .push(file.source_id);
                    }
                    BundledFile::CoreProcessExit => {
                        sink.side_table.core_exit_sources.push(file.source_id);
                    }
                    BundledFile::CoreFloatOperations => {
                        sink.side_table
                            .core_float_operation_sources
                            .push(file.source_id);
                    }
                    BundledFile::CoreProcessExitNative => {
                        sink.side_table
                            .core_exit_primitive_sources
                            .push(file.source_id);
                    }
                    BundledFile::CoreAccess
                    | BundledFile::CoreActivation
                    | BundledFile::CoreAlphaPrimitives
                    | BundledFile::CoreAssembly
                    | BundledFile::CoreAssemblyModel
                    | BundledFile::CoreAssemblyPackedInteger
                    | BundledFile::CoreAtomic
                    | BundledFile::CoreBacking
                    | BundledFile::CoreByteObservation
                    | BundledFile::CoreCacheMemory
                    | BundledFile::CoreCodeSegment
                    | BundledFile::CoreMeasure
                    | BundledFile::CoreDataSegment
                    | BundledFile::CoreEach
                    | BundledFile::CoreEquality
                    | BundledFile::CoreFilesystemAuthority
                    | BundledFile::CoreFloatFormat
                    | BundledFile::CoreFloatMeaning
                    | BundledFile::CoreFoundation
                    | BundledFile::CoreIndexing
                    | BundledFile::CoreInteger
                    | BundledFile::CoreInterrupt
                    | BundledFile::CoreNat
                    | BundledFile::CoreNaturalProjection
                    | BundledFile::CoreNativeExecutionAuthority
                    | BundledFile::CoreNetworkAuthority
                    | BundledFile::CoreNever
                    | BundledFile::CoreNumericPolicy
                    | BundledFile::CorePresentationAuthority
                    | BundledFile::CoreProcessAuthority
                    | BundledFile::CoreProgramImage
                    | BundledFile::CoreProgramLaunch
                    | BundledFile::CoreProvider
                    | BundledFile::CoreRegion
                    | BundledFile::CoreRelation
                    | BundledFile::CoreReply
                    | BundledFile::CoreRepresentation
                    | BundledFile::CoreResident
                    | BundledFile::CoreStaticInterrupt
                    | BundledFile::CoreSynchronization
                    | BundledFile::CoreTask
                    | BundledFile::CoreTaskRegister
                    | BundledFile::CoreTimeAuthority
                    | BundledFile::CoreUefiHandoffTermination
                    | BundledFile::CoreUnsafe
                    | BundledFile::CoreWaitWake
                    | BundledFile::CoreWasmPrimitives => {}
                }
            }
            // Most files sit under an absolute package root and cannot be Build
            // prelude sources, so compare the leading bytes before components.
            let maybe_prelude = file
                .path
                .as_os_str()
                .as_encoded_bytes()
                .starts_with(prelude_root.as_bytes());
            if maybe_prelude && file.path.as_ref() == std::path::Path::new(prelude_root) {
                let prelude_scope = symbols.ensure_source_module(file.source_id);
                symbols.set_build_prelude_module(prelude_scope);
                sink.side_table.prelude_sources.push(file.source_id);
            } else if maybe_prelude
                && source_admission::source_identity::is_build_prelude_path(&file.path)
                && let Some(namespace) = file
                    .path
                    .parent()
                    .and_then(std::path::Path::file_name)
                    .and_then(std::ffi::OsStr::to_str)
            {
                let name = symbols.names.intern(namespace);
                symbols
                    .local
                    .build_prelude_namespaces
                    .push((name, file.source_id));
                if namespace == "Build" {
                    let build_module_scope = symbols.ensure_source_module(file.source_id);
                    for &operation_name in BUILD_DESIGNATED_OPERATIONS {
                        let name_id = symbols.names.intern(operation_name);
                        if symbols
                            .find_direct_child_by_name_and_kind(
                                build_module_scope,
                                name_id,
                                SideTableSymbolKind::FixedCore,
                            )
                            .is_none()
                        {
                            symbols.insert_build_member(
                                build_module_scope,
                                name_id,
                                file.source_id,
                                operation_name,
                            );
                        }
                    }
                }
            }
            if !source_map.source_is_selected(file.source_id) {
                return;
            }
            let core = source_map.bundled_core_file(file.source_id);
            if let Some(
                file_kind @ (BundledFile::CoreReflect
                | BundledFile::CoreAtomic
                | BundledFile::CoreActivation
                | BundledFile::CoreMeasure
                | BundledFile::CoreInteger
                | BundledFile::CoreNumericPolicy
                | BundledFile::CoreResident
                | BundledFile::CoreEach
                | BundledFile::CoreUnsafe
                | BundledFile::CoreRelation
                | BundledFile::CoreAccess),
            ) = core
            {
                let module = symbols.ensure_source_module(file.source_id);
                symbols.local.builtin_modules.push((module, file_kind));
            }
            if core == Some(BundledFile::CoreFloatMeaning) {
                sink.side_table
                    .core_float_meaning_sources
                    .push(file.source_id);
            }
            if core == Some(BundledFile::CoreNat) {
                let nat_scope = symbols.ensure_source_module(file.source_id);
                symbols.set_core_nat_module(nat_scope);
            }
            if matches!(
                core,
                Some(
                    BundledFile::CoreFilesystemAuthority
                        | BundledFile::CoreNativeExecutionAuthority
                        | BundledFile::CoreNetworkAuthority
                        | BundledFile::CorePresentationAuthority
                        | BundledFile::CoreProcessAuthority
                        | BundledFile::CoreTimeAuthority
                        | BundledFile::CoreUnsafe
                        | BundledFile::CoreProcessExit
                )
            ) {
                let service_scope = symbols.ensure_source_module(file.source_id);
                symbols.add_core_service_module(service_scope);
            }
            if core == Some(BundledFile::CoreAssemblyModel) {
                use language_core::core_vocabulary::{
                    AssemblyEffect, CoreVocabulary, CoreVocabularyCatalog,
                };
                let module = symbols.ensure_source_module(file.source_id);
                for effect in [
                    AssemblyEffect::PortWritten,
                    AssemblyEffect::ModelSpecificWritten,
                    AssemblyEffect::AtomicReleaseWritten,
                ] {
                    let declaration =
                        CoreVocabularyCatalog::declaration(CoreVocabulary::AssemblyEffect(effect))
                            .expect("catalogued assembly effect");
                    let name = symbols.names.intern(declaration.declaration);
                    let symbol = symbols.insert_symbol(
                        SideTableSymbolKind::Proposition,
                        Some(module),
                        name,
                        file.source_id,
                        true,
                        None,
                    );
                    use symbol_resolved_trees::side_table::AssemblyEffect as ResolvedEffect;
                    let resolved = match effect {
                        AssemblyEffect::PortWritten => ResolvedEffect::PortWritten,
                        AssemblyEffect::ModelSpecificWritten => {
                            ResolvedEffect::ModelSpecificWritten
                        }
                        AssemblyEffect::AtomicReleaseWritten => {
                            let mut parameter = |name: &str| {
                                let name = symbols.names.intern(name);
                                symbols.insert_symbol(
                                    SideTableSymbolKind::GenericParam,
                                    Some(symbol),
                                    name,
                                    file.source_id,
                                    false,
                                    None,
                                )
                            };
                            ResolvedEffect::AtomicReleaseWritten {
                                cell: parameter("Cell"),
                                value: parameter("Value"),
                            }
                        }
                    };
                    sink.side_table.assembly_effects.push((symbol, resolved));
                }
            }
            if core == Some(BundledFile::CoreFoundation) {
                let module_scope = symbols.ensure_source_module(file.source_id);
                for &declaration_name in PROOF_FOUNDATION_DECLARATIONS {
                    let name_id = symbols.names.intern(declaration_name);
                    if symbols
                        .find_direct_child_by_name_and_kind(
                            module_scope,
                            name_id,
                            SideTableSymbolKind::FixedCore,
                        )
                        .is_none()
                    {
                        symbols.insert_symbol(
                            SideTableSymbolKind::FixedCore,
                            Some(module_scope),
                            name_id,
                            file.source_id,
                            true,
                            None,
                        );
                    }
                }
            }
        });
        // Record same-package product module scopes visible to user `DependencyScope::Build`
        // sources (e.g. `build.omg` referencing `InitSlot` / `plugin_init` declared in sibling
        // `main.omg` under the same `package_root` and `package_identity`).
        if !user_build_files.is_empty() {
            user_build_files.sort_unstable_by(|left, right| {
                left.package_identity
                    .cmp(&right.package_identity)
                    .then_with(|| left.package_root.cmp(&right.package_root))
            });
            // Group borrowed runs, then sort a single flat column. Creating
            // scopes still follows source-map order, even for interleaved packages.
            let groups: Vec<_> = user_build_files
                .chunk_by(|left, right| {
                    left.package_identity == right.package_identity
                        && left.package_root == right.package_root
                })
                .collect();
            let mut modules = Vec::new();
            for_each_source_map_file(source_map, selected_only, |product_file| {
                if product_file.dependency_scope == source_provenance::DependencyScope::Product
                    && let Ok(group) = groups.binary_search_by(|files| {
                        files[0]
                            .package_identity
                            .cmp(&product_file.package_identity)
                            .then_with(|| files[0].package_root.cmp(&product_file.package_root))
                    })
                {
                    modules.push((group, symbols.ensure_source_module(product_file.source_id)));
                }
            });
            modules.sort_unstable_by_key(|&(group, scope)| (group, scope.raw()));
            modules.dedup();
            symbols.add_build_package_product_groups(
                modules
                    .chunk_by(|left, right| left.0 == right.0)
                    .map(|run| {
                        (
                            groups[run[0].0].iter().map(|file| file.source_id),
                            run.iter().map(|&(_, scope)| scope),
                        )
                    }),
            );
        }
    }

    // 1. Recover explicit file-import bindings supplied via `top_level_bindings`.
    let unresolved_bindings = if top_level_bindings.is_empty() {
        Vec::new()
    } else {
        register_explicit_top_level_file_aliases(
            sink,
            symbols,
            sources,
            top_level_bindings,
            &all_source_ids,
        )
    };

    // 2. Resolve authored `Item::Use` file imports against `SourceMap`.
    let mut imports = ImportScratch::default();
    for &item_handle in ast.root_item_handles() {
        let Item::Use(use_item) = ast.root_item(item_handle) else {
            continue;
        };
        let importer_source = use_item.span.source_id;
        let alias_text = use_item.alias.as_str(ast);
        let alias_name = symbols.names.intern(alias_text);

        if let Some(existing) = sink.side_table.file_alias(importer_source, alias_name) {
            sink.bind_item_symbol(item_handle, existing.target_scope);
            if let Some(target) = symbols.record(existing.target_scope) {
                record_sibling_import(sink, sources, use_item, target.source_id());
            }
            continue;
        }

        // A loader binding owns its alias even when its targets conflict or
        // are unavailable. Never retry that name against a lookalike file.
        if !unresolved_bindings.contains(&(importer_source, alias_name))
            && let Some(source_map) = sources
            && let Some(target_source) = imports.resolve(ast, use_item, source_map)
        {
            let target_scope = symbols.ensure_source_module(target_source);
            record_sibling_import(sink, sources, use_item, target_source);
            let same_instance = sources_share_instance(source_map, importer_source, target_source);
            sink.side_table.file_alias_spellings.push((
                importer_source,
                Box::from(alias_text),
                target_source,
            ));
            if let Some(bundled_file) = source_map.bundled_core_file(target_source) {
                sink.side_table.bundled_file_aliases.push((
                    importer_source,
                    Box::from(alias_text),
                    bundled_file,
                ));
            }
            if source_map.get(target_source).is_some_and(|file| {
                file.dependency_scope == source_provenance::DependencyScope::Product
            }) {
                sink.side_table.product_aliases.push((
                    importer_source,
                    Box::from(alias_text),
                    target_source,
                ));
            }
            sink.side_table.record_file_alias(FileAliasEntry {
                importer_source,
                alias_name,
                target_scope,
                same_instance,
            });
            sink.bind_item_symbol(item_handle, target_scope);
        } else if sources.is_none()
            && !unresolved_bindings.contains(&(importer_source, alias_name))
            && use_item
                .root
                .as_ref()
                .is_some_and(|root| root.as_str(ast) == "omega")
        {
            imports.read_components(ast, use_item);
            if let Some(bundled_file) =
                BundledFile::from_core_module_components(&imports.components)
            {
                sink.side_table.bundled_file_aliases.push((
                    importer_source,
                    Box::from(alias_text),
                    bundled_file,
                ));
            }
        }
    }
}

fn register_explicit_top_level_file_aliases(
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    sources: Option<&SourceMap>,
    top_level_bindings: &[SourceScopedTopLevelBinding],
    all_source_ids: &[SourceId],
) -> Vec<(SourceId, u32)> {
    let mut unresolved_bindings = Vec::new();
    let mut file_aliases: Vec<(SourceId, u32, SourceId)> = Vec::new();
    let mut product_aliases: Vec<(SourceId, u32, SourceId)> = Vec::new();
    let mut prelude_bindings: Vec<(SourceId, &str, SourceId)> = Vec::new();

    for binding in top_level_bindings {
        let importer_source = binding.reference_source();
        if let Some((alias, target_source)) = binding.file_import_alias() {
            let alias_name = symbols.names.intern(alias);
            file_aliases.push((importer_source, alias_name, target_source));
        } else if let Some((alias, target_source)) = binding.product_file_import_alias() {
            let alias_name = symbols.names.intern(alias);
            product_aliases.push((importer_source, alias_name, target_source));
        } else if let Some((namespace, target_source)) = binding.prelude_module_alias() {
            prelude_bindings.push((importer_source, namespace, target_source));
        }
    }

    // 1. Ordinary file aliases: unique per `(importer_source, alias_name)` targeting an admitted source.
    if file_aliases.len() > 1 {
        file_aliases.sort_unstable_by_key(|&(importer, alias_name, _)| (importer.0, alias_name));
    }
    let mut index = 0;
    while index < file_aliases.len() {
        let (importer_source, alias_name, target_source) = file_aliases[index];
        let mut end = index + 1;
        while end < file_aliases.len()
            && file_aliases[end].0 == importer_source
            && file_aliases[end].1 == alias_name
        {
            end += 1;
        }
        let unique = end == index + 1;
        let known_target = all_source_ids
            .binary_search_by_key(&target_source.0, |existing| existing.0)
            .is_ok();
        if unique
            && known_target
            && sources.is_none_or(|files| {
                files.source_is_selected(importer_source) && files.source_is_selected(target_source)
            })
        {
            let target_scope = symbols.ensure_source_module(target_source);
            // Product operands can use a normal Product import as well as a
            // designated Build import. Keep the two lookup scopes separate.
            if let Some(alias) = symbols.names.spelling(alias_name) {
                sink.side_table.file_alias_spellings.push((
                    importer_source,
                    Box::from(alias),
                    target_source,
                ));
                if let Some(bundled_file) =
                    sources.and_then(|files| files.bundled_core_file(target_source))
                {
                    sink.side_table.bundled_file_aliases.push((
                        importer_source,
                        Box::from(alias),
                        bundled_file,
                    ));
                }
                if sources
                    .and_then(|files| files.get(target_source))
                    .is_some_and(|file| {
                        file.dependency_scope == source_provenance::DependencyScope::Product
                    })
                {
                    sink.side_table.product_aliases.push((
                        importer_source,
                        Box::from(alias),
                        target_source,
                    ));
                }
            }
            let same_instance = sources.is_some_and(|source_map| {
                sources_share_instance(source_map, importer_source, target_source)
            });
            sink.side_table.record_file_alias(FileAliasEntry {
                importer_source,
                alias_name,
                target_scope,
                same_instance,
            });
        } else {
            unresolved_bindings.push((importer_source, alias_name));
        }
        index = end;
    }

    // 2. Designated product-file aliases (`use main.omg as app;` in Build files)
    // when no ordinary Build-scope file alias already owns the name.
    if product_aliases.len() > 1 {
        product_aliases.sort_unstable_by_key(|&(importer, alias_name, _)| (importer.0, alias_name));
    }
    let mut index = 0;
    while index < product_aliases.len() {
        let (importer_source, alias_name, target_source) = product_aliases[index];
        let mut end = index + 1;
        let mut duplicate = false;
        while end < product_aliases.len()
            && product_aliases[end].0 == importer_source
            && product_aliases[end].1 == alias_name
        {
            if product_aliases[end].2 != target_source {
                duplicate = true;
            }
            end += 1;
        }
        if !duplicate
            && sources.is_none_or(|files| {
                files.source_is_selected(importer_source) && files.source_is_selected(target_source)
            })
        {
            if let Some(alias) = symbols.names.spelling(alias_name) {
                let product_alias = (importer_source, Box::from(alias), target_source);
                if !sink.side_table.product_aliases.contains(&product_alias) {
                    sink.side_table.product_aliases.push(product_alias);
                }
            }
            if sink
                .side_table
                .file_alias(importer_source, alias_name)
                .is_none()
            {
                let target_scope = symbols.ensure_source_module(target_source);
                let same_instance = sources.is_some_and(|source_map| {
                    sources_share_instance(source_map, importer_source, target_source)
                });
                sink.side_table.record_file_alias(FileAliasEntry {
                    importer_source,
                    alias_name,
                    target_scope,
                    same_instance,
                });
            }
        } else if duplicate {
            unresolved_bindings.push((importer_source, alias_name));
        }
        index = end;
    }

    // 3. Recover `<build-prelude>` namespace module bindings (`Build`, `TestGroup`,
    // `Optimizations`, `BuildLog`, `BuildDeclarations`, `RequiredOutput`, etc.).
    for &(importer_source, namespace, binding_target) in &prelude_bindings {
        let alias_name = symbols.names.intern(namespace);
        let target_source = symbols.build_namespace_source(alias_name).or_else(|| {
            // Non-standard/unit-test prelude module paths: first matching binding for
            // `(importer_source, namespace)` whose declaration source is in `all_source_ids`.
            let first_target = prelude_bindings
                .iter()
                .find_map(|&(imp, ns, target)| {
                    (imp == importer_source && ns == namespace).then_some(target)
                })
                .unwrap_or(binding_target);
            all_source_ids
                .binary_search_by_key(&first_target.0, |existing| existing.0)
                .is_ok()
                .then_some(first_target)
        });
        if let Some(target_source) = target_source {
            // If the Build prelude module was supplied under a non-standard test path,
            // still seed compiler-owned designated `Build::*` operations into it.
            if namespace == "Build" {
                let build_module_scope = symbols.ensure_source_module(target_source);
                for &operation_name in BUILD_DESIGNATED_OPERATIONS {
                    let name_id = symbols.names.intern(operation_name);
                    if symbols
                        .find_direct_child_by_name_and_kind(
                            build_module_scope,
                            name_id,
                            SideTableSymbolKind::FixedCore,
                        )
                        .is_none()
                    {
                        symbols.insert_build_member(
                            build_module_scope,
                            name_id,
                            target_source,
                            operation_name,
                        );
                    }
                }
            }
            let target_scope = symbols.ensure_source_module(target_source);
            let same_instance = importer_source == target_source
                || sources.is_some_and(|source_map| {
                    sources_share_instance(source_map, importer_source, target_source)
                });
            sink.side_table.record_file_alias(FileAliasEntry {
                importer_source,
                alias_name,
                target_scope,
                same_instance,
            });
        }
    }
    unresolved_bindings
}

fn record_sibling_import(
    sink: &mut ResolveSink<'_>,
    sources: Option<&SourceMap>,
    import: &UseItem,
    target: SourceId,
) {
    let importer = import.span.source_id;
    if import.root.is_none()
        && let Some(files) = sources
        && sources_share_instance(files, importer, target)
        && let (Some(source), Some(selected)) = (files.get(importer), files.get(target))
        && source.origin == selected.origin
    {
        sink.side_table.sibling_imports.push((importer, target));
    }
}

fn sources_share_instance(
    source_map: &SourceMap,
    importer_source: SourceId,
    target_source: SourceId,
) -> bool {
    let (Some(importer), Some(target)) = (
        source_map.get(importer_source),
        source_map.get(target_source),
    ) else {
        return importer_source == target_source;
    };
    let same_scope = importer.dependency_scope == target.dependency_scope
        || (importer.dependency_scope == source_provenance::DependencyScope::Build
            && target.dependency_scope == source_provenance::DependencyScope::Product);
    importer.package_root == target.package_root
        && importer.package_identity == target.package_identity
        && same_scope
}

/// One workspace for all imports in a resolution pass. Only the sorted
/// source directory survives a lookup. Both path spellings reuse storage.
#[derive(Default)]
struct ImportScratch<'syntax, 'source> {
    components: Vec<&'syntax str>,
    filename: String,
    module: String,
    selected_paths: Option<Vec<(&'source str, SourceId)>>,
}

impl<'syntax, 'source> ImportScratch<'syntax, 'source> {
    fn read_components(&mut self, syntax: &'syntax SyntaxTrees, item: &UseItem) {
        self.components.clear();
        self.components.extend(
            syntax
                .items
                .identifier_path_members(item.components)
                .iter()
                .map(|part| part.as_str(syntax)),
        );
    }

    fn resolve(
        &mut self,
        syntax: &'syntax SyntaxTrees,
        use_item: &UseItem,
        source_map: &'source SourceMap,
    ) -> Option<SourceId> {
        let importer = source_map.get(use_item.span.source_id)?;
        self.read_components(syntax, use_item);
        let root_name = use_item.root.as_ref().map(|root| root.as_str(syntax));
        let relative = match (root_name, self.components.as_slice()) {
            (Some("omega"), ["language", "core", rest @ ..] | ["build", rest @ ..]) => rest,
            (Some("omega"), _) => return None,
            (_, path) => path,
        };
        self.filename.clear();
        for (position, component) in relative.iter().enumerate() {
            if position != 0 {
                self.filename.push('/');
            }
            self.filename.push_str(component);
        }
        self.module.clear();
        self.module.push_str(&self.filename);
        self.module.push_str("/mod.omg");
        self.filename.push_str(".omg");
        let dependency = match (root_name, importer.package_identity) {
            (None | Some("omega"), _) | (_, None) => None,
            (Some(alias), Some(requester)) => {
                Some(source_map.product_dependency_target(requester, alias)?)
            }
        };
        // Explicit bindings usually cover all imports. Build the fallback
        // index lazily and retain every package instance of both spellings.
        let paths = self.selected_paths.get_or_insert_with(|| {
            let mut paths: Vec<_> = source_map
                .selected_files()
                .filter_map(|file| {
                    Some((
                        source_map.logical_filename(file.source_id)?.ok()?,
                        file.source_id,
                    ))
                })
                .collect();
            paths.sort_unstable_by_key(|row| row.0);
            paths
        });
        let mut candidates = [self.filename.as_str(), self.module.as_str()]
            .into_iter()
            .flat_map(|path| {
                let first = paths.partition_point(|row| row.0 < path);
                paths[first..].iter().take_while(move |row| row.0 == path)
            })
            .filter_map(|row| source_map.get(row.1))
            .filter(|file| {
                match root_name {
                    None => {
                        file.package_root == importer.package_root
                            && file.package_identity == importer.package_identity
                    }
                    Some("omega") => file.origin == source_admission::SourceOrigin::Toolchain,
                    Some(_) if dependency.is_some() => file.package_identity == dependency,
                    // Standalone toolchain inputs can lack package keys. A directory
                    // name alone never authorizes a user package.
                    Some(alias) => {
                        file.origin == source_admission::SourceOrigin::Toolchain
                            && file.package_identity.is_none()
                            && file
                                .package_root
                                .file_name()
                                .is_some_and(|name| name == alias)
                    }
                }
            });
        let target = candidates.next()?;
        candidates.next().is_none().then_some(target.source_id)
    }
}

fn system_boundary_entry(trait_name: &str, method: &str) -> Option<String> {
    use application_identity::system_boundary::SystemBoundary;
    let role = match (trait_name, method) {
        ("LinuxX64CommandLineIo", "openat") => SystemBoundary::LinuxX64Openat,
        ("LinuxX64CommandLineIo", "read") => SystemBoundary::LinuxX64Read,
        ("LinuxX64CommandLineIo", "close") => SystemBoundary::LinuxX64Close,
        ("LinuxArm64CommandLineIo", "openat") => SystemBoundary::LinuxArm64Openat,
        ("LinuxArm64CommandLineIo", "read") => SystemBoundary::LinuxArm64Read,
        ("LinuxArm64CommandLineIo", "close") => SystemBoundary::LinuxArm64Close,
        ("MacosArm64CommandLineIo", "getpid") => SystemBoundary::MacosGetpid,
        ("MacosArm64CommandLineIo", "sysctl") => SystemBoundary::MacosSysctl,
        ("LinuxCpuTopologyIo", "open_topology") => SystemBoundary::TopologyOpen,
        ("LinuxCpuTopologyIo", "read") => SystemBoundary::TopologyRead,
        ("LinuxCpuTopologyIo", "close") => SystemBoundary::TopologyClose,
        ("LinuxCpuTopologyIo", "sysconf") => SystemBoundary::TopologySysconf,
        _ => return None,
    };
    Some(role.entry())
}

pub(crate) fn index_all_declarations(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    sources: Option<&SourceMap>,
) {
    let mut deferred_nested_data = Vec::new();
    let mut deferred_attached_machines: Vec<(SymbolId, ItemHandle)> = Vec::new();
    let mut deferred_nested_type_aliases: Vec<(
        SymbolId,
        ItemHandle,
        semantic_vocabulary::SourceLocator<'_>,
        &str,
    )> = Vec::new();
    let mut deferred_qualified_consts: Vec<(SymbolId, ItemHandle)> = Vec::new();
    for &item_handle in ast.root_item_handles() {
        let item = ast.root_item(item_handle);
        let source_id = item_source_id(ast, item);
        let module_scope = symbols.ensure_source_module(source_id);
        match item {
            Item::Data(data) => {
                if let Some((owner, member)) =
                    data.name.locator(ast).and_then(|locator| locator.member())
                {
                    deferred_nested_data.push((module_scope, item_handle, owner, member));
                    continue;
                }
            }
            Item::Machine(machine) if machine.attached_data.is_some() => {
                deferred_attached_machines.push((module_scope, item_handle));
                continue;
            }
            Item::Const(constant)
                if !constant.scope.as_str(ast).is_empty()
                    || constant
                        .name
                        .locator(ast)
                        .and_then(|locator| locator.member())
                        .is_some() =>
            {
                deferred_qualified_consts.push((module_scope, item_handle));
                continue;
            }
            Item::Machine(_)
            | Item::Const(_)
            | Item::Capability(_)
            | Item::Conformance(_)
            | Item::Domain(_)
            | Item::Measure(_)
            | Item::Package(_)
            | Item::Trait(_)
            | Item::Use(_) => {}
            Item::TypeAlias(alias) => {
                if let Some((owner, member)) =
                    alias.name.locator(ast).and_then(|locator| locator.member())
                {
                    deferred_nested_type_aliases.push((module_scope, item_handle, owner, member));
                    continue;
                }
            }
        }
        index_item(ast, sink, symbols, module_scope, item_handle, false);
        if let Some(files) = sources
            && let Some(symbol) = sink.item_symbol(item_handle)
            && let Some(kind) = admitted_intrinsic(ast, item, files, source_id)
        {
            sink.side_table.intrinsics.push((symbol, kind));
        }
        if let Item::Trait(owner) = item
            && owner.is_boundary
            && let Some(sources) = sources
            && sources.source_is_selected(source_id)
            && let Some(file) = sources.get(source_id)
            && file.origin == source_admission::SourceOrigin::User
            && file.package_identity.is_some()
            && file.resolution_stratum == source_admission::SourceResolutionStratum::Base
            && file.package_root.file_name() == Some(std::ffi::OsStr::new("system"))
            && let Ok(relative) = file.path.strip_prefix(&file.package_root)
            && bundled_declarations::system_boundary_file(
                relative,
                file.source.as_bytes(),
                owner.name.as_str(ast),
            )
        {
            for &handle in ast.items.state_signatures(owner.machines) {
                let method = ast.items.state_signature(handle);
                if method.name.source_span().source_id == source_id
                    && let Some(entry) =
                        system_boundary_entry(owner.name.as_str(ast), method.name.as_str(ast))
                {
                    sink.side_table
                        .system_entries
                        .push((handle, entry.into_boxed_str()));
                }
            }
        }
        // Keep the prelude signatures for ordinary argument typing. Only the
        // installed Build namespace can issue an evaluated enum exclusion.
        if let Item::Machine(machine) = item
            && machine.is_public
            && symbols
                .names
                .lookup("Build")
                .and_then(|name| symbols.build_namespace_source(name))
                == Some(source_id)
            && let Some(symbol) = sink.item_symbol(item_handle)
            && let Some(
                operation @ (symbol_resolved_trees::side_table::BuildCall::ExcludeCrash
                | symbol_resolved_trees::side_table::BuildCall::ExcludePhysicalAuthority),
            ) =
                symbol_resolved_trees::side_table::BuildCall::from_member(machine.name.as_str(ast))
        {
            symbols.local.build_members.push((symbol, operation));
        }
        if let Item::Machine(machine) = item
            && (machine.bodyless || machine.boundary)
            && let Some(files) = sources
            && files.source_is_selected(source_id)
            && let Some(file) = files.bundled_core_file(source_id)
            && let Some(symbol) = sink.item_symbol(item_handle)
        {
            let machine_name = machine.name.as_str(ast);
            if machine.bodyless
                && machine.is_public
                && !machine.boundary
                && let Some(operation) = core_observation(file, machine_name)
            {
                sink.side_table.core_observations.push((symbol, operation));
            }
            if let Some(intrinsic) = sealed_boundary_intrinsic(file, machine_name) {
                sink.side_table
                    .sealed_boundary_intrinsics
                    .push((symbol, intrinsic));
            }
        }
    }

    // Index nested data declarations (e.g. `Command::Operation`, `Command::Operation::Account`)
    // outer-before-inner so deeper nested types attach cleanly to their owning nested type.
    // The owner's declaration is strictly shorter than any path nested in it.
    deferred_nested_data.sort_by_key(|(_, _, owner, _)| owner.declaration.len());
    for (module_scope, item_handle, owner, member) in deferred_nested_data {
        index_nested_data_item(ast, sink, symbols, module_scope, item_handle, owner, member);
    }

    deferred_nested_type_aliases.sort_by_key(|(_, _, owner, _)| owner.declaration.len());
    for (module_scope, item_handle, owner, member) in deferred_nested_type_aliases {
        index_nested_type_alias_item(ast, sink, symbols, module_scope, item_handle, owner, member);
    }

    // Index qualified constants (e.g. `FloatFormat::BINARY32`) after nominal `Data` items
    // so they attach to their owning nominal type or toolchain namespace cleanly.
    for (module_scope, item_handle) in deferred_qualified_consts {
        index_qualified_const_item(ast, sink, symbols, module_scope, item_handle);
    }

    // Index data-owned / attached machines after all nominal `Data` and `TypeAlias`
    // items are registered so forward references to the owning data type resolve cleanly.
    for (module_scope, item_handle) in deferred_attached_machines {
        if let Item::Machine(machine) = ast.root_item(item_handle) {
            index_attached_machine_item(ast, sink, symbols, module_scope, item_handle, machine);
            let source_id = machine.name.source_span().source_id;
            if (machine.bodyless || machine.boundary)
                && let Some(files) = sources
                && files.source_is_selected(source_id)
                && let Some(file) = files.bundled_core_file(source_id)
                && let Some(symbol) = sink.item_symbol(item_handle)
                && let Some(intrinsic) = sealed_boundary_intrinsic(file, machine.name.as_str(ast))
            {
                sink.side_table
                    .sealed_boundary_intrinsics
                    .push((symbol, intrinsic));
            }
        }
    }

    // Seed compiler-owned designated `Build::*` operations onto `<build-prelude>`'s `Build`
    // declaration when `<build-prelude>` declares `Build` directly without a separate
    // `<build-prelude>/Build/mod.omg` module (e.g. minimal build-stage test fixtures).
    if let Some(prelude_module) = symbols.build_prelude_module()
        && let Some(build_name_id) = symbols.names.lookup("Build")
        && let Some(build_symbol) = symbols.find_direct_child_in_namespace(
            prelude_module,
            build_name_id,
            NS_TYPE | NS_VALUE,
        )
        && let Some(build_source_id) = symbols
            .record(build_symbol)
            .map(|record| record.source_id())
    {
        for &operation_name in BUILD_DESIGNATED_OPERATIONS {
            let name_id = symbols.names.intern(operation_name);
            if symbols
                .find_direct_child_in_namespace(build_symbol, name_id, NS_VALUE)
                .is_none()
            {
                symbols.insert_build_member(build_symbol, name_id, build_source_id, operation_name);
            }
        }
    }

    for &math_handle in ast.root_mathematical_definition_handles() {
        let definition = ast.root_mathematical_definition(math_handle);
        let source_id = definition.name.source_span().source_id;
        let module_scope = symbols.ensure_source_module(source_id);
        let name_id = symbols.intern_identifier(ast, &definition.name);
        if let Some(existing) =
            symbols.find_direct_child_in_namespace(module_scope, name_id, NS_MATHEMATICAL)
        {
            SideTableSymbolIndex::record_refusal(
                sink.side_table,
                ResolveRefusalKind::DuplicateDeclaration,
                definition.name.source_span(),
                Some(existing),
                None,
            );
            continue;
        }
        let math_symbol = symbols.insert_symbol(
            SideTableSymbolKind::MathematicalDefinition,
            Some(module_scope),
            name_id,
            source_id,
            definition.is_public,
            None,
        );
        index_type_parameters(
            ast,
            sink,
            symbols,
            math_symbol,
            source_id,
            &[],
            definition.type_parameters,
        );
    }
}

fn core_observation(
    file: BundledFile,
    name: &str,
) -> Option<symbol_resolved_trees::side_table::CoreObservation> {
    use language_core::sealed_intrinsics::{
        ByteWordAccessPrimitive, CompilerPrimitive, CpuHintPrimitive, ScalarBitPrimitive,
        SealedIntrinsic, SealedIntrinsicCatalog,
    };
    use symbol_resolved_trees::side_table::CoreObservation;

    let SealedIntrinsic::CompilerPrimitive(primitive) =
        SealedIntrinsicCatalog::classify_bundled(file, name)?
    else {
        return None;
    };
    // Catalog filter: non-observation compiler primitives fail closed to `None`.
    Some(match primitive {
        CompilerPrimitive::Collection(operation) => CoreObservation::Collection(operation),
        CompilerPrimitive::ByteObservation(predicate) => CoreObservation::Bytes(predicate),
        CompilerPrimitive::CpuHint(CpuHintPrimitive::StoreStreamU8x16) => {
            CoreObservation::StoreStreamU8x16
        }
        CompilerPrimitive::CpuHint(CpuHintPrimitive::StoreStreamF32x8) => {
            CoreObservation::StoreStreamF32x8
        }
        CompilerPrimitive::CpuHint(CpuHintPrimitive::PrefetchReadT0) => {
            CoreObservation::PrefetchReadT0
        }
        CompilerPrimitive::CpuHint(CpuHintPrimitive::PrefetchReadNta) => {
            CoreObservation::PrefetchReadNta
        }
        CompilerPrimitive::CpuHint(CpuHintPrimitive::CpuPause) => CoreObservation::CpuPause,
        CompilerPrimitive::ByteWordAccess(operation) => match operation {
            ByteWordAccessPrimitive::LoadU32Le => CoreObservation::LoadLittleEndian(32),
            ByteWordAccessPrimitive::LoadU64Le => CoreObservation::LoadLittleEndian(64),
            ByteWordAccessPrimitive::StoreU32Le => CoreObservation::StoreLittleEndian(32),
            ByteWordAccessPrimitive::StoreU64Le => CoreObservation::StoreLittleEndian(64),
        },
        CompilerPrimitive::ScalarBit(operation) => match operation {
            ScalarBitPrimitive::TrailingZerosU32 => CoreObservation::TrailingZeros(32),
            ScalarBitPrimitive::TrailingZerosU64 => CoreObservation::TrailingZeros(64),
            ScalarBitPrimitive::LeadingZerosU32 => CoreObservation::LeadingZeros(32),
            ScalarBitPrimitive::LeadingZerosU64 => CoreObservation::LeadingZeros(64),
            ScalarBitPrimitive::SwapBytesU32 => CoreObservation::SwapBytes(32),
            ScalarBitPrimitive::SwapBytesU64 => CoreObservation::SwapBytes(64),
            ScalarBitPrimitive::CountOnesU32 => CoreObservation::CountOnes(32),
            ScalarBitPrimitive::CountOnesU64 => CoreObservation::CountOnes(64),
        },
        CompilerPrimitive::PackedInteger(_)
        | CompilerPrimitive::AtomicFence
        | CompilerPrimitive::FloatProjection
        | CompilerPrimitive::FloatSemantics
        | CompilerPrimitive::NaturalRanking
        | CompilerPrimitive::CoreResident(_)
        | CompilerPrimitive::CoreResidentPinnedFieldMut
        | CompilerPrimitive::CoreEach(_)
        | CompilerPrimitive::NativeBorrow(_)
        | CompilerPrimitive::CpuSupports(_) => return None,
    })
}

fn sealed_boundary_intrinsic(
    file: BundledFile,
    name: &str,
) -> Option<symbol_resolved_trees::side_table::SealedBoundaryIntrinsic> {
    use language_core::sealed_intrinsics::{
        AlphaOperation, CompilerPrimitive, PlacementContent, PlacementOperation, SealedIntrinsic,
        SealedIntrinsicCatalog,
    };
    use language_core::static_interrupts::StaticInterruptOperation;
    use symbol_resolved_trees::side_table::SealedBoundaryIntrinsic;

    let classified = SealedIntrinsicCatalog::classify_bundled(file, name)?;
    // Catalog filter: non-boundary intrinsics fail closed to `None`.
    Some(match classified {
        SealedIntrinsic::AlphaPrimitive(AlphaOperation::ConsoleReadByte) => {
            SealedBoundaryIntrinsic::AlphaConsoleReadByte
        }
        SealedIntrinsic::AlphaPrimitive(AlphaOperation::ConsoleWriteByte) => {
            SealedBoundaryIntrinsic::AlphaConsoleWriteByte
        }
        SealedIntrinsic::OwnedActivation(operation) => {
            use language_core::sealed_intrinsics::ActivationOperation as Op;
            match operation {
                Op::Prepare => SealedBoundaryIntrinsic::ActivationPrepare,
                Op::StepFixed => SealedBoundaryIntrinsic::ActivationStepFixed,
                Op::StepFixedProgress => SealedBoundaryIntrinsic::ActivationStepFixedProgress,
                Op::StepSplit => SealedBoundaryIntrinsic::ActivationStepSplit,
                Op::StepSplitProgress => SealedBoundaryIntrinsic::ActivationStepSplitProgress,
                Op::Park => SealedBoundaryIntrinsic::ActivationPark,
                Op::Resume => SealedBoundaryIntrinsic::ActivationResume,
                Op::ParkShared => SealedBoundaryIntrinsic::ActivationParkShared,
                Op::ParkMutable => SealedBoundaryIntrinsic::ActivationParkMutable,
                Op::OpenLease => SealedBoundaryIntrinsic::ActivationOpenLease,
                Op::LeaseGet => SealedBoundaryIntrinsic::ActivationLeaseGet,
                Op::LeaseGetMutable => SealedBoundaryIntrinsic::ActivationLeaseGetMutable,
                Op::ResumeLease => SealedBoundaryIntrinsic::ActivationResumeLease,
            }
        }
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreResident(operation)) => {
            use language_core::sealed_intrinsics::CoreResidentOperation as Op;
            match operation {
                Op::Initialize => SealedBoundaryIntrinsic::CoreResidentInitialize,
                Op::InitializePinned => SealedBoundaryIntrinsic::CoreResidentInitializePinned,
                Op::MoveOut => SealedBoundaryIntrinsic::CoreResidentMoveOut,
                Op::DestroyTake => SealedBoundaryIntrinsic::CoreResidentDestroyTake,
                Op::BorrowShared => SealedBoundaryIntrinsic::CoreResidentBorrowShared,
                Op::BorrowMut => SealedBoundaryIntrinsic::CoreResidentBorrowMut,
                Op::BorrowPinnedMut => SealedBoundaryIntrinsic::CoreResidentBorrowPinnedMut,
                Op::PinnedAsRef => SealedBoundaryIntrinsic::CoreResidentPinnedAsRef,
                Op::StackBackingOpen => SealedBoundaryIntrinsic::CoreResidentStackBackingOpen,
                Op::StackBackingClose => SealedBoundaryIntrinsic::CoreResidentStackBackingClose,
                Op::BorrowSlice => SealedBoundaryIntrinsic::CoreResidentBorrowSlice,
                Op::BorrowSliceMut => SealedBoundaryIntrinsic::CoreResidentBorrowSliceMut,
                Op::AdoptZeroed => SealedBoundaryIntrinsic::CoreResidentAdoptZeroed,
                Op::ZeroInitialize => SealedBoundaryIntrinsic::CoreResidentZeroInitialize,
                Op::RetirePlain => SealedBoundaryIntrinsic::CoreResidentRetirePlain,
                Op::Relocate => SealedBoundaryIntrinsic::CoreResidentRelocate,
            }
        }
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreResidentPinnedFieldMut) => {
            SealedBoundaryIntrinsic::CoreResidentPinnedFieldMut
        }
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreEach(operation)) => {
            SealedBoundaryIntrinsic::CoreEach(operation)
        }
        SealedIntrinsic::LayoutTargetFacts => SealedBoundaryIntrinsic::LayoutTargetFacts,
        SealedIntrinsic::FloatOperationRequirement => SealedBoundaryIntrinsic::NumericPrimitive,
        SealedIntrinsic::StaticInterrupt(StaticInterruptOperation::Install) => {
            SealedBoundaryIntrinsic::StaticInterruptInstall
        }
        SealedIntrinsic::StaticInterrupt(StaticInterruptOperation::Context) => {
            SealedBoundaryIntrinsic::StaticInterruptContext
        }
        SealedIntrinsic::StaticInterrupt(StaticInterruptOperation::BeginCompletion) => {
            SealedBoundaryIntrinsic::StaticInterruptBeginCompletion
        }
        SealedIntrinsic::StaticInterrupt(StaticInterruptOperation::FinishCompletion) => {
            SealedBoundaryIntrinsic::StaticInterruptFinishCompletion
        }
        SealedIntrinsic::StaticInterrupt(StaticInterruptOperation::ArrivalFrame) => {
            SealedBoundaryIntrinsic::StaticInterruptArrivalFrame
        }
        SealedIntrinsic::PlacementLifecycle {
            operation: PlacementOperation::View,
            content: PlacementContent::Resident,
        } => SealedBoundaryIntrinsic::AccessView,
        SealedIntrinsic::ActivationClaim(operation) => {
            use language_core::sealed_intrinsics::ActivationClaimOperation as ClaimOp;
            match operation {
                ClaimOp::TryClaim => SealedBoundaryIntrinsic::ActivationTryClaim,
                ClaimOp::Bytes => SealedBoundaryIntrinsic::ActivationClaimBytes,
                ClaimOp::Release => SealedBoundaryIntrinsic::ActivationClaimRelease,
            }
        }
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::NativeBorrow(operation)) => {
            use language_core::sealed_intrinsics::NativeBorrow;
            match operation {
                NativeBorrow::SharedAt => SealedBoundaryIntrinsic::NativeBorrowSharedAt,
                NativeBorrow::MutableAt => SealedBoundaryIntrinsic::NativeBorrowMutableAt,
                NativeBorrow::SharedSliceAt => SealedBoundaryIntrinsic::NativeBorrowSharedSliceAt,
                NativeBorrow::MutableSliceAt => SealedBoundaryIntrinsic::NativeBorrowMutableSliceAt,
                NativeBorrow::Upgrade => SealedBoundaryIntrinsic::NativeBorrowUpgrade,
            }
        }
        SealedIntrinsic::EqualityProtocol
        | SealedIntrinsic::EqualityEvidence
        | SealedIntrinsic::LayoutTargetData
        | SealedIntrinsic::LayoutStorageData
        | SealedIntrinsic::ActivationClaimData
        | SealedIntrinsic::PrivateLayoutPlacement
        | SealedIntrinsic::PlacedPrimitive(_)
        | SealedIntrinsic::OwnedProviderData
        | SealedIntrinsic::TaskRuntimeStart
        | SealedIntrinsic::TaskRuntimeTryStart
        | SealedIntrinsic::PlacedAccessorTemplate
        | SealedIntrinsic::HostedRequirement(_)
        | SealedIntrinsic::HostedPrimitive(_)
        | SealedIntrinsic::FixedImageRequirement(_)
        | SealedIntrinsic::FixedImageRealization(_)
        | SealedIntrinsic::WasmRequirement(_)
        | SealedIntrinsic::WasmRealization(_)
        | SealedIntrinsic::UefiHandoffTermination(_)
        | SealedIntrinsic::CompilerPrimitive(
            CompilerPrimitive::PackedInteger(_)
            | CompilerPrimitive::AtomicFence
            | CompilerPrimitive::ByteObservation(_)
            | CompilerPrimitive::FloatProjection
            | CompilerPrimitive::FloatSemantics
            | CompilerPrimitive::NaturalRanking
            | CompilerPrimitive::Collection(_)
            | CompilerPrimitive::ScalarBit(_)
            | CompilerPrimitive::ByteWordAccess(_)
            | CompilerPrimitive::CpuHint(_)
            | CompilerPrimitive::CpuSupports(_),
        ) => return None,
    })
}

fn index_item(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    parent_scope: SymbolId,
    item_handle: ItemHandle,
    is_nested: bool,
) {
    match ast.root_item(item_handle) {
        Item::Machine(machine) => {
            index_machine_item(
                ast,
                sink,
                symbols,
                parent_scope,
                item_handle,
                machine,
                is_nested,
            );
        }
        Item::Data(data) => {
            let source_id = data.name.source_span().source_id;
            if !symbols.is_toolchain_source(source_id)
                && refuse_builtin_type_conflict(ast, sink, &data.name)
            {
                return;
            }
            let name_id = symbols.intern_identifier(ast, &data.name);
            if let Some(existing) =
                symbols.find_direct_child_in_namespace(parent_scope, name_id, NS_TYPE)
            {
                SideTableSymbolIndex::record_refusal(
                    sink.side_table,
                    ResolveRefusalKind::DuplicateDeclaration,
                    data.name.source_span(),
                    Some(existing),
                    None,
                );
                return;
            }
            let data_symbol = symbols.insert_symbol(
                SideTableSymbolKind::Data,
                Some(parent_scope),
                name_id,
                source_id,
                data.is_public,
                Some(item_handle),
            );
            sink.bind_item_symbol(item_handle, data_symbol);
            sink.side_table
                .data_declarations
                .push((data.name.source_span(), data_symbol));
            if symbols.is_layout_module(parent_scope)
                && SealedIntrinsicCatalog::classify_bundled(
                    BundledFile::CoreLayout,
                    data.name.as_str(ast),
                ) == Some(SealedIntrinsic::LayoutStorageData)
            {
                sink.side_table.layout_storage_symbols.push(data_symbol);
            }
            index_type_parameters(
                ast,
                sink,
                symbols,
                data_symbol,
                source_id,
                &data.lifetime_parameters,
                data.type_parameters,
            );
            index_data_members(ast, sink, symbols, data_symbol, source_id, data.members);
        }
        Item::Trait(trait_def) => {
            let source_id = trait_def.name.source_span().source_id;
            if refuse_builtin_type_conflict(ast, sink, &trait_def.name) {
                return;
            }
            let name_id = symbols.intern_identifier(ast, &trait_def.name);
            if let Some(existing) =
                symbols.find_direct_child_in_namespace(parent_scope, name_id, NS_TYPE)
            {
                SideTableSymbolIndex::record_refusal(
                    sink.side_table,
                    ResolveRefusalKind::DuplicateDeclaration,
                    trait_def.name.source_span(),
                    Some(existing),
                    None,
                );
                return;
            }
            let trait_symbol = symbols.insert_symbol(
                SideTableSymbolKind::Trait,
                Some(parent_scope),
                name_id,
                source_id,
                trait_def.is_public,
                Some(item_handle),
            );
            sink.bind_item_symbol(item_handle, trait_symbol);
            index_type_parameters(
                ast,
                sink,
                symbols,
                trait_symbol,
                source_id,
                &trait_def.lifetime_parameters,
                trait_def.type_parameters,
            );
            for (ordinal, &signature_handle) in ast
                .items
                .state_signatures(trait_def.machines)
                .iter()
                .enumerate()
            {
                let signature = ast.items.state_signature(signature_handle);
                let member_name_id = symbols.intern_identifier(ast, &signature.name);
                let member_symbol = symbols.insert_symbol(
                    SideTableSymbolKind::State,
                    Some(trait_symbol),
                    member_name_id,
                    source_id,
                    true,
                    None,
                );
                sink.side_table
                    .trait_members
                    .push((member_symbol, trait_symbol, ordinal as u32));
                if trait_def.is_boundary {
                    sink.side_table
                        .boundary_members
                        .push((signature_handle, member_symbol));
                }
                if trait_def.is_boundary
                    && symbols.build_prelude_module() == Some(parent_scope)
                    && symbols.is_build_scope_source(source_id)
                    && symbols.is_toolchain_source(source_id)
                    && signature.name.source_span().source_id == source_id
                {
                    sink.side_table
                        .build_prelude_members
                        .push((signature_handle, member_symbol));
                }
                for &param_handle in ast.items.state_parameters(signature.parameters) {
                    let parameter = ast.items.state_parameter(param_handle);
                    let parameter_name_id = symbols.intern_identifier(ast, &parameter.name);
                    symbols.insert_symbol(
                        SideTableSymbolKind::Parameter,
                        Some(member_symbol),
                        parameter_name_id,
                        source_id,
                        true,
                        None,
                    );
                }
            }
            for field in ast.items.trait_fields(trait_def.fields) {
                let field_name_id = symbols.intern_identifier(ast, &field.name);
                if let Some(existing) = symbols.find_direct_child_by_name_and_kind(
                    trait_symbol,
                    field_name_id,
                    SideTableSymbolKind::Field,
                ) {
                    SideTableSymbolIndex::record_refusal(
                        sink.side_table,
                        ResolveRefusalKind::DuplicateMember,
                        field.name.source_span(),
                        Some(existing),
                        Some(trait_symbol),
                    );
                    continue;
                }
                symbols.insert_symbol(
                    SideTableSymbolKind::Field,
                    Some(trait_symbol),
                    field_name_id,
                    source_id,
                    true,
                    None,
                );
            }
        }
        Item::TypeAlias(alias) => {
            let source_id = alias.name.source_span().source_id;
            if refuse_builtin_type_conflict(ast, sink, &alias.name) {
                return;
            }
            let name_id = symbols.intern_identifier(ast, &alias.name);
            if let Some(existing) =
                symbols.find_direct_child_in_namespace(parent_scope, name_id, NS_TYPE)
            {
                SideTableSymbolIndex::record_refusal(
                    sink.side_table,
                    ResolveRefusalKind::DuplicateDeclaration,
                    alias.name.source_span(),
                    Some(existing),
                    None,
                );
                return;
            }
            let alias_symbol = symbols.insert_symbol(
                SideTableSymbolKind::TypeAlias,
                Some(parent_scope),
                name_id,
                source_id,
                alias.is_public,
                Some(item_handle),
            );
            sink.bind_item_symbol(item_handle, alias_symbol);
            index_type_parameters(
                ast,
                sink,
                symbols,
                alias_symbol,
                source_id,
                &alias.lifetime_parameters,
                alias.type_parameters,
            );
        }
        Item::Const(constant) => {
            let source_id = constant.name.source_span().source_id;
            let name_id = symbols.intern_identifier(ast, &constant.name);
            let is_public = constant.is_public;
            let span = constant.name.source_span();
            if let Some(existing) =
                symbols.find_direct_child_in_namespace(parent_scope, name_id, NS_VALUE)
            {
                SideTableSymbolIndex::record_refusal(
                    sink.side_table,
                    ResolveRefusalKind::DuplicateDeclaration,
                    span,
                    Some(existing),
                    None,
                );
                return;
            }
            let const_symbol = symbols.insert_symbol(
                SideTableSymbolKind::Constant,
                Some(parent_scope),
                name_id,
                source_id,
                is_public,
                Some(item_handle),
            );
            sink.bind_item_symbol(item_handle, const_symbol);
        }
        Item::Domain(domain) => {
            let source_id = domain.name.source_span().source_id;
            let leaf_domain_name = domain
                .qualified_member
                .as_deref()
                .unwrap_or(&domain.name)
                .as_str(ast);
            let name_id = symbols.names.intern(leaf_domain_name);
            // Domains with distinct carriers (e.g. `domain [u8; 31]::Utf8` and
            // `domain [u8; 4]::Utf8`) share a leaf name legally; only refuse duplicate
            // bare domains (no carrier prefix) in the same module scope.
            if domain.qualified_member.is_none()
                && let Some(existing) =
                    symbols.find_direct_child_in_namespace(parent_scope, name_id, NS_DOMAIN)
            {
                SideTableSymbolIndex::record_refusal(
                    sink.side_table,
                    ResolveRefusalKind::DuplicateDeclaration,
                    domain.name.source_span(),
                    Some(existing),
                    None,
                );
                return;
            }
            let domain_symbol = symbols.insert_symbol(
                SideTableSymbolKind::Domain,
                Some(parent_scope),
                name_id,
                source_id,
                domain.is_public,
                Some(item_handle),
            );
            if domain.qualified_member.is_some()
                && let Some(member) =
                    semantic_vocabulary::RequirementName::parse(domain.name.as_str(ast))
            {
                let carrier_name_id = symbols.names.intern(member.owner);
                let path_name_id = symbols.names.intern(domain.name.as_str(ast));
                symbols.set_domain_carrier_name(domain_symbol, carrier_name_id, path_name_id);
            }
            sink.bind_item_symbol(item_handle, domain_symbol);
            sink.side_table
                .domain_names
                .push((domain_symbol, Box::from(leaf_domain_name)));
            index_type_parameters(
                ast,
                sink,
                symbols,
                domain_symbol,
                source_id,
                &[],
                domain.type_parameters,
            );
        }
        Item::Capability(capability) => {
            let source_id = capability.name.source_span().source_id;
            let name_id = symbols.intern_identifier(ast, &capability.name);
            if let Some(existing) =
                symbols.find_direct_child_in_namespace(parent_scope, name_id, NS_TYPE)
            {
                SideTableSymbolIndex::record_refusal(
                    sink.side_table,
                    ResolveRefusalKind::DuplicateDeclaration,
                    capability.name.source_span(),
                    Some(existing),
                    None,
                );
                return;
            }
            let capability_symbol = symbols.insert_symbol(
                SideTableSymbolKind::Capability,
                Some(parent_scope),
                name_id,
                source_id,
                true,
                Some(item_handle),
            );
            sink.bind_item_symbol(item_handle, capability_symbol);
            for member in ast.items.capability_members(capability.members) {
                match member {
                    CapabilityMember::Field(field) => {
                        let field_name_id = symbols.intern_identifier(ast, &field.name);
                        symbols.insert_symbol(
                            SideTableSymbolKind::Field,
                            Some(capability_symbol),
                            field_name_id,
                            source_id,
                            true,
                            None,
                        );
                    }
                    CapabilityMember::State(state) => {
                        let state_name_id = symbols.intern_identifier(ast, &state.signature.name);
                        symbols.insert_symbol(
                            SideTableSymbolKind::State,
                            Some(capability_symbol),
                            state_name_id,
                            source_id,
                            true,
                            None,
                        );
                    }
                }
            }
        }
        Item::Conformance(conformance) => {
            let source_id = conformance.trait_name.source_span().source_id;
            let name_id = conformance
                .alias
                .as_ref()
                .map_or(0, |alias| symbols.intern_identifier(ast, alias));
            if name_id != 0
                && let Some(existing) =
                    symbols.find_direct_child_in_namespace(parent_scope, name_id, NS_CONFORMANCE)
            {
                let span = conformance.alias.as_ref().map_or(
                    conformance.trait_name.source_span(),
                    Identifier::source_span,
                );
                sink.side_table
                    .record_refusal(symbol_resolved_trees::side_table::ResolveRefusal {
                    kind: ResolveRefusalKind::DuplicateDeclaration,
                    span,
                    existing_symbol: Some(existing),
                    related_symbol: None,
                    type_lookup: Some(
                        symbol_resolved_trees::side_table::TypeLookup::DuplicateConformanceAlias(
                            item_handle,
                        ),
                    ),
                });
                return;
            }
            let conformance_symbol = symbols.insert_symbol(
                SideTableSymbolKind::Conformance,
                Some(parent_scope),
                name_id,
                source_id,
                conformance.is_public,
                Some(item_handle),
            );
            sink.bind_item_symbol(item_handle, conformance_symbol);
            index_type_parameters(
                ast,
                sink,
                symbols,
                conformance_symbol,
                source_id,
                &conformance.lifetime_parameters,
                conformance.type_parameters,
            );
            for (ordinal, member) in ast
                .items
                .conformance_members(conformance.members)
                .iter()
                .enumerate()
            {
                match member {
                    ConformanceMember::Machine(machine)
                    | ConformanceMember::TraitDefault { machine, .. }
                    | ConformanceMember::Synthesized(machine) => {
                        let member_name_id = symbols.intern_identifier(ast, &machine.name);
                        let member_sym = symbols.insert_symbol(
                            SideTableSymbolKind::Machine,
                            Some(conformance_symbol),
                            member_name_id,
                            source_id,
                            conformance.is_public,
                            None,
                        );
                        sink.side_table.bind_conformance_member(
                            conformance_symbol,
                            ordinal,
                            member_sym,
                        );
                        index_type_parameters(
                            ast,
                            sink,
                            symbols,
                            member_sym,
                            source_id,
                            &machine.lifetime_parameters,
                            machine.type_parameters,
                        );
                        index_named_states(ast, symbols, member_sym, machine);
                        for nested_handle in machine.nested_machines.handles() {
                            index_item(ast, sink, symbols, member_sym, nested_handle, true);
                        }
                    }
                    ConformanceMember::Selection { requirement, .. } => {
                        let name = symbols.intern_identifier(ast, requirement);
                        let member = symbols.insert_symbol(
                            SideTableSymbolKind::Machine,
                            Some(conformance_symbol),
                            name,
                            source_id,
                            conformance.is_public,
                            None,
                        );
                        sink.side_table.bind_conformance_member(
                            conformance_symbol,
                            ordinal,
                            member,
                        );
                    }
                }
            }
        }
        Item::Measure(measure) => {
            let name_parts = ast.items.identifier_path_members(measure.name);
            let Some(leaf_name) = name_parts.last() else {
                return;
            };
            let source_id = leaf_name.source_span().source_id;
            // Computed measures require one subject parameter and a return type.
            if !measure.lexicographic
                && (!measure.parameter.is_valid() || !measure.return_type.is_valid())
            {
                SideTableSymbolIndex::record_refusal(
                    sink.side_table,
                    ResolveRefusalKind::InvalidComputedMeasure,
                    leaf_name.source_span(),
                    None,
                    None,
                );
                return;
            }
            let full_name = name_parts
                .iter()
                .map(|part| part.as_str(ast))
                .collect::<Vec<_>>()
                .join("::");
            let name_id = symbols.names.intern(&full_name);
            if let Some(existing) =
                symbols.find_direct_child_in_namespace(parent_scope, name_id, NS_MEASURE)
            {
                SideTableSymbolIndex::record_refusal(
                    sink.side_table,
                    ResolveRefusalKind::DuplicateDeclaration,
                    leaf_name.source_span(),
                    Some(existing),
                    None,
                );
                return;
            }
            let measure_symbol = symbols.insert_symbol(
                SideTableSymbolKind::Measure,
                Some(parent_scope),
                name_id,
                source_id,
                true,
                Some(item_handle),
            );
            sink.bind_item_symbol(item_handle, measure_symbol);
        }
        Item::Use(_) | Item::Package(_) => {}
    }
}

fn index_nested_data_item(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    module_scope: SymbolId,
    item_handle: ItemHandle,
    owner: semantic_vocabulary::SourceLocator<'_>,
    leaf_name: &str,
) {
    let Item::Data(data) = ast.root_item(item_handle) else {
        return;
    };
    let source_id = data.name.source_span().source_id;
    let super::symbols::QualifiedNameLookup::Resolved {
        symbol: owner_scope,
        ..
    } = symbols.resolve_path_str(
        sink.side_table,
        module_scope,
        source_id,
        owner.declaration,
        NS_TYPE,
    )
    else {
        SideTableSymbolIndex::record_refusal(
            sink.side_table,
            ResolveRefusalKind::UndeclaredType,
            data.name.source_span(),
            None,
            None,
        );
        return;
    };
    if owner.alias.is_some() {
        SideTableSymbolIndex::record_refusal(
            sink.side_table,
            ResolveRefusalKind::InvalidHandle,
            data.name.source_span(),
            None,
            None,
        );
        return;
    }
    let name_id = symbols.names.intern(leaf_name);
    if let Some(existing) = symbols.find_direct_child_in_namespace(owner_scope, name_id, NS_TYPE) {
        SideTableSymbolIndex::record_refusal(
            sink.side_table,
            ResolveRefusalKind::DuplicateDeclaration,
            data.name.source_span(),
            Some(existing),
            None,
        );
        return;
    }
    if let Some(existing) = symbols.find_direct_child_by_name_and_kind(
        owner_scope,
        name_id,
        SideTableSymbolKind::Variant,
    ) {
        SideTableSymbolIndex::record_refusal(
            sink.side_table,
            ResolveRefusalKind::DuplicateMember,
            data.name.source_span(),
            Some(existing),
            Some(owner_scope),
        );
        return;
    }
    let data_symbol = symbols.insert_symbol(
        SideTableSymbolKind::Data,
        Some(owner_scope),
        name_id,
        source_id,
        data.is_public,
        Some(item_handle),
    );
    sink.bind_item_symbol(item_handle, data_symbol);
    index_type_parameters(
        ast,
        sink,
        symbols,
        data_symbol,
        source_id,
        &data.lifetime_parameters,
        data.type_parameters,
    );
    index_data_members(ast, sink, symbols, data_symbol, source_id, data.members);
}

fn index_nested_type_alias_item(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    module_scope: SymbolId,
    item_handle: ItemHandle,
    owner: semantic_vocabulary::SourceLocator<'_>,
    leaf_name: &str,
) {
    let Item::TypeAlias(alias) = ast.root_item(item_handle) else {
        return;
    };
    let source_id = alias.name.source_span().source_id;
    let super::symbols::QualifiedNameLookup::Resolved {
        symbol: owner_scope,
        ..
    } = symbols.resolve_path_str(
        sink.side_table,
        module_scope,
        source_id,
        owner.declaration,
        NS_TYPE,
    )
    else {
        SideTableSymbolIndex::record_refusal(
            sink.side_table,
            ResolveRefusalKind::UndeclaredType,
            alias.name.source_span(),
            None,
            None,
        );
        return;
    };
    if owner.alias.is_some() {
        SideTableSymbolIndex::record_refusal(
            sink.side_table,
            ResolveRefusalKind::InvalidHandle,
            alias.name.source_span(),
            None,
            None,
        );
        return;
    }
    let name_id = symbols.names.intern(leaf_name);
    if let Some(existing) = symbols.find_direct_child_in_namespace(owner_scope, name_id, NS_TYPE) {
        SideTableSymbolIndex::record_refusal(
            sink.side_table,
            ResolveRefusalKind::DuplicateDeclaration,
            alias.name.source_span(),
            Some(existing),
            None,
        );
        return;
    }
    let alias_symbol = symbols.insert_symbol(
        SideTableSymbolKind::TypeAlias,
        Some(owner_scope),
        name_id,
        source_id,
        alias.is_public,
        Some(item_handle),
    );
    sink.bind_item_symbol(item_handle, alias_symbol);
    index_type_parameters(
        ast,
        sink,
        symbols,
        alias_symbol,
        source_id,
        &alias.lifetime_parameters,
        alias.type_parameters,
    );
}

fn index_qualified_const_item(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    module_scope: SymbolId,
    item_handle: ItemHandle,
) {
    let Item::Const(constant) = ast.root_item(item_handle) else {
        return;
    };
    let source_id = constant.name.source_span().source_id;
    let is_public = constant.is_public;
    let span = constant.name.source_span();
    let scope_text = constant.scope.as_str(ast);
    let raw_name = constant.name.as_str(ast);
    let (owner_prefix, leaf_name) = if !scope_text.is_empty() {
        (scope_text, raw_name)
    } else if let Some((owner, member)) = constant
        .name
        .locator(ast)
        .and_then(|locator| locator.member())
        && owner.alias.is_none()
    {
        (owner.declaration, member)
    } else {
        SideTableSymbolIndex::record_refusal(
            sink.side_table,
            ResolveRefusalKind::InvalidHandle,
            span,
            None,
            None,
        );
        return;
    };
    let owner_scope = with_str_path_segments(owner_prefix, |owner_segments| {
        match symbols.resolve_qualified_path(
            sink.side_table,
            module_scope,
            source_id,
            owner_segments,
            NS_TYPE | NS_VALUE,
        ) {
            super::symbols::QualifiedNameLookup::Resolved { symbol, .. } => symbol,
            super::symbols::QualifiedNameLookup::NotFound
            | super::symbols::QualifiedNameLookup::UnknownMember { .. }
                if symbols.is_toolchain_source(source_id) && owner_segments.len() == 1 =>
            {
                let ns_name = symbols.names.intern(owner_segments[0]);
                symbols
                    .find_direct_child_by_name_and_kind(
                        module_scope,
                        ns_name,
                        SideTableSymbolKind::Namespace,
                    )
                    .unwrap_or_else(|| {
                        symbols.insert_symbol(
                            SideTableSymbolKind::Namespace,
                            Some(module_scope),
                            ns_name,
                            source_id,
                            true,
                            None,
                        )
                    })
            }
            super::symbols::QualifiedNameLookup::NotFound
            | super::symbols::QualifiedNameLookup::UnknownMember { .. } => module_scope,
        }
    });
    if owner_scope == module_scope {
        SideTableSymbolIndex::record_refusal(
            sink.side_table,
            ResolveRefusalKind::UndeclaredIdentifier,
            span,
            None,
            None,
        );
        return;
    }
    let name_id = symbols.names.intern(leaf_name);
    if let Some(existing) = symbols.find_direct_child_in_namespace(owner_scope, name_id, NS_VALUE) {
        SideTableSymbolIndex::record_refusal(
            sink.side_table,
            ResolveRefusalKind::DuplicateDeclaration,
            span,
            Some(existing),
            None,
        );
        return;
    }
    let const_symbol = symbols.insert_symbol(
        SideTableSymbolKind::Constant,
        Some(owner_scope),
        name_id,
        source_id,
        is_public,
        Some(item_handle),
    );
    sink.bind_item_symbol(item_handle, const_symbol);
}

// The parser retains the final token as the entry state, separately
// from the owner and the full declaration path used for diagnostics.
fn machine_entry_name<'syntax>(
    ast: &'syntax SyntaxTrees,
    machine: &Machine,
) -> Option<&'syntax str> {
    let entry = *ast.items.state_handles(machine.states).first()?;
    Some(ast.items.state(entry).name.as_str(ast))
}

fn index_attached_machine_item(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    module_scope: SymbolId,
    item_handle: ItemHandle,
    machine: &Machine,
) {
    let Some(attached_ident) = machine.attached_data.as_ref() else {
        index_machine_item(
            ast,
            sink,
            symbols,
            module_scope,
            item_handle,
            machine,
            false,
        );
        return;
    };
    let owner_name = attached_ident.as_str(ast);
    let source_id = machine.name.source_span().source_id;
    let owner_symbol = with_str_path_segments(owner_name, |owner_segments| {
        match symbols.resolve_qualified_path(
            sink.side_table,
            module_scope,
            source_id,
            owner_segments,
            NS_TYPE | NS_DOMAIN,
        ) {
            super::symbols::QualifiedNameLookup::Resolved { symbol, .. }
                if symbols
                    .record(symbol)
                    .is_some_and(|record| record.kind == SideTableSymbolKind::Data) =>
            {
                // Under `no-data-code-attachment` (`wiki/spec/language/machines.md`), a data
                // declaration cannot own a machine. Sealed toolchain bodyless compiler
                // primitives and `::provider_defaults` policy declarations are the only
                // retained exceptions.
                let toolchain_bodyless = machine.bodyless && symbols.is_toolchain_source(source_id);
                let provider_defaults =
                    machine_entry_name(ast, machine) == Some("provider_defaults");
                if !toolchain_bodyless && !provider_defaults {
                    SideTableSymbolIndex::record_refusal(
                        sink.side_table,
                        ResolveRefusalKind::DataOwnedMachine,
                        machine.name.source_span(),
                        Some(symbol),
                        None,
                    );
                    return None;
                }
                Some(symbol)
            }
            super::symbols::QualifiedNameLookup::Resolved { symbol, .. }
                if symbols.record(symbol).is_some_and(|record| {
                    matches!(
                        record.kind,
                        SideTableSymbolKind::Namespace | SideTableSymbolKind::Domain
                    )
                }) =>
            {
                Some(symbol)
            }
            super::symbols::QualifiedNameLookup::Resolved { .. }
            | super::symbols::QualifiedNameLookup::NotFound
            | super::symbols::QualifiedNameLookup::UnknownMember { .. }
                if owner_segments.len() == 1 =>
            {
                // Static machine namespaces (e.g. `Flags::identity`, `Float::...`) group
                // static machines without a nominal `data` declaration.
                let ns_name = symbols.names.intern(owner_segments[0]);
                Some(
                    symbols
                        .find_direct_child_by_name_and_kind(
                            module_scope,
                            ns_name,
                            SideTableSymbolKind::Namespace,
                        )
                        .unwrap_or_else(|| {
                            symbols.insert_symbol(
                                SideTableSymbolKind::Namespace,
                                Some(module_scope),
                                ns_name,
                                source_id,
                                true,
                                None,
                            )
                        }),
                )
            }
            super::symbols::QualifiedNameLookup::Resolved { .. }
            | super::symbols::QualifiedNameLookup::NotFound
            | super::symbols::QualifiedNameLookup::UnknownMember { .. } => {
                SideTableSymbolIndex::record_refusal(
                    sink.side_table,
                    ResolveRefusalKind::DataOwnedMachine,
                    attached_ident.source_span(),
                    None,
                    None,
                );
                None
            }
        }
    });
    if let Some(owner_symbol) = owner_symbol {
        index_machine_item(
            ast,
            sink,
            symbols,
            owner_symbol,
            item_handle,
            machine,
            false,
        );
    }
}

pub(super) fn index_machine_item(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    parent_scope: SymbolId,
    item_handle: ItemHandle,
    machine: &Machine,
    is_nested: bool,
) {
    let source_id = machine.name.source_span().source_id;
    let raw_machine_name = machine.name.as_str(ast);
    let effective_name = if machine.attached_data.is_some() {
        let Some(member) = machine_entry_name(ast, machine) else {
            SideTableSymbolIndex::record_refusal(
                sink.side_table,
                ResolveRefusalKind::InvalidHandle,
                machine.name.source_span(),
                Some(parent_scope),
                None,
            );
            return;
        };
        member
    } else {
        raw_machine_name
    };
    let name_id = symbols.names.intern(effective_name);
    let kind = if is_nested {
        SideTableSymbolKind::State
    } else {
        SideTableSymbolKind::Machine
    };

    let (parameter_count, first_parameter_slot, _has_constrained_return) =
        entry_state_overload_metadata(ast, machine);
    let is_toolchain_namespace_machine =
        machine.attached_data.is_some() && symbols.is_toolchain_source(source_id);
    let is_free_machine =
        !is_nested && (machine.attached_data.is_none() || is_toolchain_namespace_machine);

    let prior = symbols.find_direct_child_in_namespace(parent_scope, name_id, NS_VALUE);
    let is_overload_peer = prior.is_some_and(|prior_symbol| {
        is_free_machine
            && symbols.record(prior_symbol).is_some_and(|prior_record| {
                prior_record.overload_free() && prior_record.source_id() == source_id
            })
    });

    if let Some(existing) = prior
        && !is_overload_peer
    {
        SideTableSymbolIndex::record_refusal(
            sink.side_table,
            ResolveRefusalKind::DuplicateDeclaration,
            machine.name.source_span(),
            Some(existing),
            None,
        );
        return;
    }

    let machine_symbol = symbols.insert_symbol(
        kind,
        Some(parent_scope),
        name_id,
        source_id,
        machine.is_public,
        Some(item_handle),
    );
    if machine.attached_data.is_some() {
        sink.side_table
            .attached_owners
            .push((machine_symbol, parent_scope));
    }
    symbols.set_machine_signature_metadata(
        machine_symbol,
        is_free_machine,
        parameter_count,
        first_parameter_slot,
    );
    if let Some(prior_symbol) = prior
        && is_overload_peer
    {
        symbols.record_overload_pair(
            sink.side_table,
            prior_symbol,
            machine_symbol,
            parameter_count,
            first_parameter_slot,
        );
    }

    sink.bind_item_symbol(item_handle, machine_symbol);
    index_type_parameters(
        ast,
        sink,
        symbols,
        machine_symbol,
        source_id,
        &machine.lifetime_parameters,
        machine.type_parameters,
    );

    for nested_handle in machine.nested_machines.handles() {
        index_item(ast, sink, symbols, machine_symbol, nested_handle, true);
    }
    index_named_states(ast, symbols, machine_symbol, machine);
}

fn index_named_states(
    ast: &SyntaxTrees,
    symbols: &mut SideTableSymbolIndex,
    machine_scope: SymbolId,
    machine: &Machine,
) {
    for &handle in ast.items.state_handles(machine.states) {
        let name = &ast.items.state(handle).name;
        if name.is_source_backed() {
            symbols.state_scope(
                ast,
                machine_scope,
                name,
                machine.name.source_span().source_id,
            );
        }
    }
}

fn entry_state_overload_metadata(syntax: &SyntaxTrees, machine: &Machine) -> (u32, u32, bool) {
    let Some(&first_state_handle) = syntax.items.state_handles(machine.states).first() else {
        return (0, 0, false);
    };
    let state = syntax.items.state(first_state_handle);
    let parameters = syntax.items.state_parameters(state.parameters);
    let parameter_count = u32::try_from(parameters.len()).unwrap_or(u32::MAX);
    let first_parameter_slot = parameters.first().map_or(0, |handle| handle.arena_index());
    let has_constrained_return = state.return_type.is_valid()
        && matches!(
            syntax.type_references.type_reference(state.return_type),
            TypeReferenceNode::Constrained { .. }
        );
    (
        parameter_count,
        first_parameter_slot,
        has_constrained_return,
    )
}

fn index_type_parameters(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    owner: SymbolId,
    source_id: SourceId,
    lifetime_parameters: &[Identifier],
    type_parameters: arena::HandleSpan<syntax_trees::item::TypeParameter>,
) {
    for lifetime in lifetime_parameters {
        let name_id = symbols.intern_identifier(ast, lifetime);
        if let Some(existing) = symbols.find_direct_child_by_name_and_kind(
            owner,
            name_id,
            SideTableSymbolKind::LifetimeParam,
        ) {
            SideTableSymbolIndex::record_refusal(
                sink.side_table,
                ResolveRefusalKind::DuplicateParameter,
                lifetime.source_span(),
                Some(existing),
                Some(owner),
            );
            continue;
        }
        symbols.insert_symbol(
            SideTableSymbolKind::LifetimeParam,
            Some(owner),
            name_id,
            source_id,
            false,
            None,
        );
    }

    for parameter in ast.items.type_parameters(type_parameters) {
        if matches!(
            parameter.kind,
            TypeParameterKind::Type | TypeParameterKind::SomeType
        ) && refuse_builtin_type_conflict(ast, sink, &parameter.name)
        {
            continue;
        }
        let name_id = symbols.intern_identifier(ast, &parameter.name);
        if let Some(existing) =
            symbols.find_direct_child_in_namespace(owner, name_id, NS_TYPE | NS_VALUE)
        {
            SideTableSymbolIndex::record_refusal(
                sink.side_table,
                ResolveRefusalKind::DuplicateParameter,
                parameter.name.source_span(),
                Some(existing),
                Some(owner),
            );
            continue;
        }
        let parameter_kind = if parameter.kind.is_const_or_value() {
            SideTableSymbolKind::GenericConstParam
        } else {
            SideTableSymbolKind::GenericParam
        };
        let symbol =
            symbols.insert_symbol(parameter_kind, Some(owner), name_id, source_id, false, None);
        if matches!(parameter.kind, TypeParameterKind::Value { .. })
            && symbols
                .record(owner)
                .is_some_and(|record| record.kind == SideTableSymbolKind::Data)
        {
            symbols.mark_non_inheritable_data_value_param(symbol);
        }
        sink.side_table
            .parameter_symbols
            .push((parameter.name.source_span(), symbol));
    }
}

fn index_data_members(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    data_symbol: SymbolId,
    source_id: SourceId,
    members: arena::HandleSpan<DataMember>,
) {
    let mut variant_ordinal = 0;
    for member in ast.items.data_members(members) {
        match member {
            DataMember::Field(field) => {
                let name_id = symbols.intern_identifier(ast, &field.name);
                if let Some(existing) = symbols.find_direct_child_by_name_and_kind(
                    data_symbol,
                    name_id,
                    SideTableSymbolKind::Field,
                ) {
                    SideTableSymbolIndex::record_refusal(
                        sink.side_table,
                        ResolveRefusalKind::DuplicateMember,
                        field.name.source_span(),
                        Some(existing),
                        Some(data_symbol),
                    );
                    continue;
                }
                let field_symbol = symbols.insert_symbol(
                    SideTableSymbolKind::Field,
                    Some(data_symbol),
                    name_id,
                    source_id,
                    true,
                    None,
                );
                sink.side_table
                    .field_owners
                    .push((field_symbol, data_symbol));
            }
            DataMember::Variant(variant) => {
                let name_id = symbols.intern_identifier(ast, &variant.name);
                if let Some(existing) = symbols.find_direct_child_by_name_and_kind(
                    data_symbol,
                    name_id,
                    SideTableSymbolKind::Variant,
                ) {
                    SideTableSymbolIndex::record_refusal(
                        sink.side_table,
                        ResolveRefusalKind::DuplicateMember,
                        variant.name.source_span(),
                        Some(existing),
                        Some(data_symbol),
                    );
                    continue;
                }
                let variant_symbol = symbols.insert_symbol(
                    SideTableSymbolKind::Variant,
                    Some(data_symbol),
                    name_id,
                    source_id,
                    true,
                    None,
                );
                sink.side_table
                    .record_variant_owner(variant_symbol, data_symbol, variant_ordinal);
                variant_ordinal += 1;
                for payload_field in ast.items.data_payload_fields(variant.payload) {
                    let field_name_id = symbols.intern_identifier(ast, &payload_field.name);
                    if let Some(existing) = symbols.find_direct_child_by_name_and_kind(
                        variant_symbol,
                        field_name_id,
                        SideTableSymbolKind::Field,
                    ) {
                        SideTableSymbolIndex::record_refusal(
                            sink.side_table,
                            ResolveRefusalKind::DuplicateMember,
                            payload_field.name.source_span(),
                            Some(existing),
                            Some(variant_symbol),
                        );
                        continue;
                    }
                    let field_symbol = symbols.insert_symbol(
                        SideTableSymbolKind::Field,
                        Some(variant_symbol),
                        field_name_id,
                        source_id,
                        true,
                        None,
                    );
                    sink.side_table
                        .field_owners
                        .push((field_symbol, data_symbol));
                }
            }
            DataMember::Retired(_) => {}
        }
    }
}

fn refuse_builtin_type_conflict(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    name: &Identifier,
) -> bool {
    let spelling = name.as_str(ast);
    if is_builtin_type_spelling(spelling) {
        SideTableSymbolIndex::record_refusal(
            sink.side_table,
            ResolveRefusalKind::BindingNameConflict,
            name.source_span(),
            None,
            None,
        );
        return true;
    }
    false
}

pub(crate) fn item_source_id(syntax: &SyntaxTrees, item: &Item) -> SourceId {
    match item {
        Item::Machine(machine) => machine.name.source_span().source_id,
        Item::Data(data) => data.name.source_span().source_id,
        Item::Trait(trait_def) => trait_def.name.source_span().source_id,
        Item::TypeAlias(alias) => alias.name.source_span().source_id,
        Item::Const(constant) => constant.name.source_span().source_id,
        Item::Domain(domain) => domain.name.source_span().source_id,
        Item::Capability(capability) => capability.name.source_span().source_id,
        Item::Conformance(conformance) => conformance.trait_name.source_span().source_id,
        Item::Measure(measure) => syntax
            .items
            .identifier_path_members(measure.name)
            .first()
            .map_or(syntax.source_id, |ident| ident.source_span().source_id),
        Item::Use(use_item) => use_item.span.source_id,
        Item::Package(package) => syntax
            .items
            .identifier_path_members(package.path)
            .first()
            .map_or(syntax.source_id, |ident| ident.source_span().source_id),
    }
}

fn admitted_intrinsic(
    ast: &SyntaxTrees,
    item: &Item,
    files: &SourceMap,
    source: SourceId,
) -> Option<symbol_resolved_trees::side_table::IntrinsicDeclaration> {
    use symbol_resolved_trees::side_table::IntrinsicDeclaration as Intrinsic;

    let file = files.get(source)?;
    match item {
        Item::Data(data)
            if file.origin.is_toolchain()
                && source_admission::source_identity::is_build_prelude_path(&file.path)
                && data.name.as_str(ast) == "BuildPlan" =>
        {
            Some(Intrinsic::BuildPlan)
        }
        Item::Trait(owner)
            if file.origin.is_toolchain()
                && owner.is_boundary
                && owner.is_public
                && owner.machines.is_empty()
                && owner.type_parameters.is_empty()
                && file.path.file_name() == Some(std::ffi::OsStr::new("assembly.omg")) =>
        {
            match owner.name.as_str(ast) {
                "MachineControl" => Some(Intrinsic::AssemblyMachineControl),
                "PortIo" => Some(Intrinsic::AssemblyPortIo),
                "InterruptControl" => Some(Intrinsic::AssemblyInterruptControl),
                _ => None,
            }
        }
        Item::Machine(machine) => checked_crypto_round(
            files.logical_filename(source)?.ok()?,
            machine.name.as_str(ast),
            file.source.as_bytes(),
        ),
        Item::Capability(_)
        | Item::Conformance(_)
        | Item::Const(_)
        | Item::Data(_)
        | Item::Domain(_)
        | Item::Measure(_)
        | Item::Package(_)
        | Item::Use(_)
        | Item::Trait(_)
        | Item::TypeAlias(_) => None,
    }
}
/// Authenticate the whole portable implementation, including private helpers.
/// A matching name alone must never authorize a hardware replacement.
fn checked_crypto_round(
    filename: &str,
    name: &str,
    implementation: &[u8],
) -> Option<symbol_resolved_trees::side_table::IntrinsicDeclaration> {
    use symbol_resolved_trees::side_table::CryptoRound as Round;

    const AES: [u8; 32] = [
        0xf5, 0x80, 0xcc, 0x6b, 0x40, 0x18, 0xae, 0xf5, 0x42, 0x0a, 0xdf, 0xbf, 0x18, 0xfb, 0xde,
        0xae, 0x0f, 0x8a, 0xdb, 0xa9, 0x5a, 0x83, 0x52, 0xa8, 0xa4, 0xf1, 0x0f, 0x8f, 0x74, 0x1f,
        0x8a, 0x55,
    ];
    const SHA256: [u8; 32] = [
        0x61, 0xd0, 0x51, 0xb0, 0xb2, 0x4e, 0x33, 0x8d, 0x7a, 0x2d, 0x12, 0xb3, 0xe9, 0x1d, 0xbf,
        0x74, 0xe0, 0x57, 0x54, 0xc4, 0x76, 0xef, 0x9a, 0x2a, 0xf1, 0x29, 0xc8, 0x56, 0xc4, 0x9b,
        0xad, 0x60,
    ];
    let (round, expected) = match (filename, name) {
        ("simd/aes.omg", "aes_encrypt_round") => (Round::AesEncrypt, AES),
        ("simd/aes.omg", "aes_encrypt_last_round") => (Round::AesEncryptLast, AES),
        ("simd/aes.omg", "aes_decrypt_round") => (Round::AesDecrypt, AES),
        ("simd/aes.omg", "aes_decrypt_last_round") => (Round::AesDecryptLast, AES),
        ("simd/sha256.omg", "sha256_rounds2") => (Round::Sha256Rounds2, SHA256),
        ("simd/sha256.omg", "sha256_msg1") => (Round::Sha256Message1, SHA256),
        ("simd/sha256.omg", "sha256_msg2") => (Round::Sha256Message2, SHA256),
        _ => return None,
    };
    (wire::crypto::sha256::Sha256::digest(implementation) == expected)
        .then_some(symbol_resolved_trees::side_table::IntrinsicDeclaration::CryptoRound(round))
}
