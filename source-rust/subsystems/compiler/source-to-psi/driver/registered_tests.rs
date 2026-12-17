//! Each registered satisfier receives its own checked ProgramEntry root.
//! The application and every test start from the same captured source.
#![allow(dead_code)]
use crate::compile_product::ProductSourceInputs;
use crate::*;
use diagnostics::{Diagnostic, DriverRefusalKind};
use source_admission::RetainedDeclaration;
pub use source_declarations::declaration_selection::{
    TestEnginePolicy, TestEngineSelection, TestExpectations, TestFileExpectation,
    TestInvocationInputs, TestTargetEngines,
};
use source_declarations::source_selections::TestGroupRegistration;

pub struct CohortPsiPublication {
    pub publication: PublishedTargetProgram,
    pub entries: Vec<semantic_vocabulary::MachineId>,
}

pub struct TestRoot {
    pub group: String,
    pub name: String,
    pub inputs: TestInvocationInputs,
    pub expected: TestExpectations,
    pub engines: TestEngineSelection,
    pub providers: Vec<crate::declaration_selection::ExecutedProductSelection>,
    group_declaration: RetainedDeclaration,
    registration: crate::declaration_selection::BuildSelectionOrigin,
    declaration: RetainedDeclaration,
    adapter: Option<RetainedDeclaration>,
}

impl TestRoot {
    pub fn registration_origin(&self) -> &crate::declaration_selection::BuildSelectionOrigin {
        &self.registration
    }
}

pub struct RegisteredTests<'a> {
    target: &'a str,
    source: ProductSourceInputs<'a>,
    continuation: crate::SourceTypingCheckpoint,
    pub roots: Vec<TestRoot>,
    pub notes: Vec<String>,
}

#[derive(Clone, Default)]
pub struct TestSelection {
    pub groups: Vec<String>,
    pub tags: Vec<String>,
    pub excluded_tags: Vec<String>,
}

impl TestSelection {
    pub fn is_empty(&self) -> bool {
        self.groups.is_empty() && self.tags.is_empty() && self.excluded_tags.is_empty()
    }

    fn validate(
        &self,
        groups: &[TestGroupRegistration],
        names: &[String],
    ) -> Result<(), Vec<Diagnostic>> {
        if self.is_empty() {
            return Ok(());
        }
        let available_names = if self.groups.is_empty() {
            Vec::new()
        } else {
            let mut names: Vec<_> = names.iter().map(String::as_str).collect();
            names.sort_unstable();
            names.dedup();
            names
        };
        let available_tags = if self.tags.is_empty() && self.excluded_tags.is_empty() {
            Vec::new()
        } else {
            let mut tags: Vec<_> = groups
                .iter()
                .flat_map(|group| group.configuration.tags.iter().map(String::as_str))
                .collect();
            tags.sort_unstable();
            tags.dedup();
            tags
        };
        let mut refusals = Vec::new();
        for (flag, kind, requested, available) in [
            ("--group", "group", &self.groups, &available_names),
            ("--tag", "tag", &self.tags, &available_tags),
            ("--exclude-tag", "tag", &self.excluded_tags, &available_tags),
        ] {
            for name in requested {
                if available.binary_search(&name.as_str()).is_err() {
                    let list = if available.is_empty() {
                        "(none)".to_owned()
                    } else {
                        available
                            .iter()
                            .map(|name| format!("`{name}`"))
                            .collect::<Vec<_>>()
                            .join(", ")
                    };
                    refusals.push(
                        Diagnostic::error(format!(
                            "unknown test {kind} `{name}` for {flag}; available {kind}s: {list}"
                        ))
                        .with_refusal_kind(DriverRefusalKind::RegisteredTestInvalid),
                    );
                }
            }
        }
        if refusals.is_empty() {
            Ok(())
        } else {
            Err(refusals)
        }
    }

    fn includes(&self, name: &str, tags: &[String]) -> bool {
        (self.groups.is_empty() || self.groups.iter().any(|group| group == name))
            && (self.tags.is_empty() || self.tags.iter().any(|tag| tags.contains(tag)))
            && !self.excluded_tags.iter().any(|tag| tags.contains(tag))
    }
}

impl<'a> RegisteredTests<'a> {
    pub fn typing_checkpoint(&self) -> crate::RetainedProductTyping {
        crate::RetainedProductTyping(self.continuation.clone())
    }
}

/// One concrete test machine discovered directly from frozen `SyntaxTrees` +
/// Stage 02/04 additive side-tables without constructing legacy `TypedTrees`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableDiscoveredTest {
    pub name: String,
    pub symbol_id: u32,
    pub spec_id: prepared_source::side_table::SpecId,
    pub source_span: source_text::SourceSpan,
}

/// Discovers concrete, monomorphic, body-bearing, zero-parameter top-level test
/// machines directly from frozen `SyntaxTrees` + `DenseSyntaxIndex` +
/// `ResolvedSideTable` + `PreparedSideTable` (zero `TypedTrees`).
pub fn discover_tests_from_side_tables(
    syntax: &syntax_trees::SyntaxTrees,
    dense_index: &syntax_trees::DenseSyntaxIndex,
    resolved: &symbol_resolved_trees::side_table::ResolvedSideTable,
    prepared: &prepared_source::side_table::PreparedSideTable,
    name_prefix: Option<&str>,
) -> Vec<SideTableDiscoveredTest> {
    let mut discovered = Vec::new();
    for (spec_index, spec) in prepared.specs.iter().enumerate() {
        if spec.type_args.length != 0 || spec.is_nested {
            continue;
        }
        let Some(handle) = dense_index.items.handle_at(spec.declaration_index as usize) else {
            continue;
        };
        let Some(machine) = syntax.root_item(handle).as_machine() else {
            continue;
        };
        if machine.bodyless
            || machine.attached_data.is_some()
            || machine.type_parameters.count() != 0
        {
            continue;
        }
        let entry_has_params = syntax
            .items
            .state_handles(machine.states)
            .first()
            .is_some_and(|&handle| syntax.items.state(handle).parameters.count() != 0);
        if entry_has_params {
            continue;
        }
        let name = machine.name.as_str(syntax);
        if let Some(prefix) = name_prefix
            && !name.starts_with(prefix)
        {
            continue;
        }
        let symbol_id = resolved
            .item_syms
            .get_raw_slot(spec.declaration_index as usize)
            .unwrap_or(spec.declaration_symbol_id);
        discovered.push(SideTableDiscoveredTest {
            name: name.to_owned(),
            symbol_id,
            spec_id: prepared_source::side_table::SpecId::from_zero_based(spec_index),
            source_span: machine.name.source_span(),
        });
    }
    discovered.sort_by(|left, right| left.name.cmp(&right.name));
    discovered
}

/// Discovers concrete, monomorphic, body-bearing, zero-parameter top-level test
/// machines directly from a [`crate::StageSource`] via Stages 02 -> 04 additive
/// side-tables ([`discover_tests_from_side_tables`], zero `TypedTrees`).
pub fn discover_stage_tests_via_side_tables(
    source: &crate::StageSource<'_>,
    name_prefix: Option<&str>,
    timings: &mut crate::CompileTimings,
) -> Result<Vec<SideTableDiscoveredTest>, Vec<Diagnostic>> {
    let request = crate::driver::side_table_pipeline::SideTablePipelineRequest::from_stage_source(
        source, None, timings,
    )?;
    let resolved = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(request.resolution);
    let typed = symbol_resolved_trees_to_typed_trees::type_resolved_syntax_program(resolved);
    let prepared = typed_trees_to_prepared_typed_trees::prepare_syntax_side_table(
        &typed.ast,
        &typed.dense_index,
        &typed.resolved,
        &typed.typed,
    );
    Ok(discover_tests_from_side_tables(
        &typed.ast,
        &typed.dense_index,
        &typed.resolved,
        &prepared,
        name_prefix,
    ))
}

/// Compiles and seals one discovered test machine end-to-end through the
/// additive side-table pipeline (`Stages 02 -> 07`) without touching legacy
/// `TypedTrees`.
pub fn publish_discovered_test_via_side_tables(
    syntax: syntax_trees::SyntaxTrees,
    sources: Option<std::sync::Arc<crate::source_inputs::SourceMap>>,
    test_name: &str,
    timings: &mut crate::CompileTimings,
) -> Result<crate::PublishedPsi, Vec<Diagnostic>> {
    let mut request =
        crate::driver::side_table_pipeline::SideTablePipelineRequest::from_syntax_trees(syntax)
            .with_entry_machine_name(test_name);
    request.resolution.sources = sources;
    let produced = crate::driver::side_table_pipeline::publish_syntax_via_side_tables_with_timings(
        request,
        terminal_codec::TerminalPublication::Portable,
        timings,
    )?;
    let sealed = produced.into_portable_publication().map_err(|error| {
        vec![
            Diagnostic::error(format!(
                "side-table test publication seal failed: {error:?}"
            ))
            .with_refusal_kind(DriverRefusalKind::RegisteredTestInvalid),
        ]
    })?;
    Ok(std::sync::Arc::new(sealed))
}

/// One discovered test machine together with its sealed portable Psi artifact.
#[derive(Clone)]
pub struct SideTablePublishedTest {
    pub test: SideTableDiscoveredTest,
    pub psi: crate::PublishedPsi,
}

/// Discovers and publishes every matching concrete zero-parameter top-level test
/// machine in `source` through Stages `02 -> 07` additive side-tables (zero
/// `TypedTrees`). Fails closed if any matched test fails Stage 06 checking.
pub fn compile_stage_tests_via_side_tables(
    source: &crate::StageSource<'_>,
    name_prefix: Option<&str>,
    timings: &mut crate::CompileTimings,
) -> Result<Vec<SideTablePublishedTest>, Vec<Diagnostic>> {
    let discovered = discover_stage_tests_via_side_tables(source, name_prefix, timings)?;
    let request = crate::driver::side_table_pipeline::SideTablePipelineRequest::from_stage_source(
        source, None, timings,
    )?;
    let base_syntax = request.resolution.syntax;
    let base_sources = request.resolution.sources;
    let mut published = Vec::with_capacity(discovered.len());
    for test in discovered {
        let psi = publish_discovered_test_via_side_tables(
            base_syntax.clone(),
            base_sources.clone(),
            &test.name,
            timings,
        )?;
        published.push(SideTablePublishedTest { test, psi });
    }
    Ok(published)
}

/// Input identifying a concrete registered test machine and its generic adapter machine.
#[derive(Debug, Clone)]
pub struct SideTableAdaptedTestRequest<'a> {
    pub test_name: &'a str,
    pub test_span: source_text::SourceSpan,
    pub adapter_path: &'a str,
    pub adapter_span: source_text::SourceSpan,
    pub target_name: &'a str,
}

/// Result of compiling one adapter-wrapped registered test through side tables.
pub struct SideTableCompiledAdaptedTest {
    pub psi: crate::PublishedPsi,
    pub behavior_exclusions: Vec<build_model::behavior_exclusions::PublishedBehaviorExclusion>,
    pub has_target_entry_contract: bool,
}

fn split_adapter_qualifier(raw: &str) -> (Option<&str>, &str) {
    if let Some(stripped) = raw.strip_prefix('|')
        && let Some((alias, tail)) = stripped.split_once("|::")
    {
        let leaf = tail.rsplit("::").next().unwrap_or(tail);
        (Some(alias), leaf)
    } else {
        let leaf = raw.rsplit("::").next().unwrap_or(raw);
        (None, leaf)
    }
}

fn type_ref_leaf_name(
    syntax: &syntax_trees::SyntaxTrees,
    type_ref: syntax_trees::types::TypeReferenceHandle,
) -> Option<&str> {
    match syntax.type_references.type_reference(type_ref) {
        syntax_trees::types::TypeReferenceNode::Named(ident) => {
            let raw = ident.as_str(syntax);
            Some(raw.rsplit_once("::").map_or(raw, |(_, tail)| tail))
        }
        syntax_trees::types::TypeReferenceNode::Generic { base_name, .. } => {
            let raw = base_name.as_str(syntax);
            Some(raw.rsplit_once("::").map_or(raw, |(_, tail)| tail))
        }
        _ => None,
    }
}

/// Compiles and checks one adapter-wrapped registered test (`adapter::<test>()`)
/// end-to-end through Stages `02 -> 07` additive side-tables, enforcing the spec
/// obligation that the adapter calls `test` on every normal return path.
pub fn compile_adapted_test_via_side_tables(
    source: &crate::StageSource<'_>,
    adapted: &SideTableAdaptedTestRequest<'_>,
    timings: &mut crate::CompileTimings,
) -> Result<SideTableCompiledAdaptedTest, Vec<Diagnostic>> {
    use artifacts::compile_timings::source as stages;
    use std::sync::Arc;
    use syntax_trees::item::{Item, TypeParameter, TypeParameterKind};
    use terminal_semantics::control_graph::{InvocationOnReturn, invocation_on_return};

    let request = crate::driver::side_table_pipeline::side_table_request_from_stage_source(
        &source.parsed,
        &source.product,
        None,
        timings,
    )?;
    let optimization = request.optimization.clone();
    let proof_policy = request.proof_policy;
    let top_level_bindings = request.resolution.top_level_bindings.clone();

    let resolved = timings.record_scope(stages::RESOLVE_SOURCE, |_| {
        syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(request.resolution)
    });
    if !resolved.is_ok() {
        return Err(resolved
            .side_table
            .refusals()
            .iter()
            .map(|refusal| {
                Diagnostic::error(format!(
                    "side-table resolution refused ({:?})",
                    refusal.kind
                ))
                .with_source_span(refusal.span)
            })
            .collect());
    }

    let files = &source.parsed.files;
    let rejoin = |span: source_text::SourceSpan| -> source_text::SourceSpan {
        files
            .get(span.source_id)
            .and_then(|file| files.rejoined_source_id(file))
            .map_or(span, |source_id| {
                source_text::SourceSpan::new(source_id, span.span)
            })
    };
    let rejoined_test_span = rejoin(adapted.test_span);
    let rejoined_adapter_span = rejoin(adapted.adapter_span);

    // 1. Resolve exact test machine symbol.
    let mut test_candidates = Vec::new();
    let mut exact_test_symbol = None;
    for &handle in resolved.ast.root_item_handles() {
        let Item::Machine(machine) = resolved.ast.root_item(handle) else {
            continue;
        };
        if machine.bodyless
            || machine.attached_data.is_some()
            || machine.type_parameters.count() != 0
        {
            continue;
        }
        if machine.name.as_str(&resolved.ast) != adapted.test_name {
            continue;
        }
        let span = machine.name.source_span();
        let Some(file) = files.get(span.source_id) else {
            continue;
        };
        if !files.source_is_selected(span.source_id)
            || file.dependency_scope != source_provenance::DependencyScope::Product
        {
            continue;
        }
        let Some(sym) = resolved
            .side_table
            .item_symbol(&resolved.dense_index, handle)
        else {
            continue;
        };
        if (span.source_id == adapted.test_span.source_id
            || span.source_id == rejoined_test_span.source_id)
            && span.span.start == adapted.test_span.span.start
            && span.span.end == adapted.test_span.span.end
        {
            exact_test_symbol = Some(sym);
            break;
        }
        test_candidates.push(sym);
    }
    let test_symbol = exact_test_symbol
        .or_else(|| (test_candidates.len() == 1).then(|| test_candidates[0]))
        .ok_or_else(|| {
            vec![
                Diagnostic::error(format!(
                    "registered test `{}` could not be resolved to a unique product machine",
                    adapted.test_name,
                ))
                .with_refusal_kind(DriverRefusalKind::RegisteredTestInvalid)
                .with_source_span(adapted.test_span),
            ]
        })?;

    // 2. Resolve and validate the adapter machine (body + single `const` machine parameter).
    let (adapter_qualifier, adapter_leaf) = split_adapter_qualifier(adapted.adapter_path);
    let adapter_target_source = adapter_qualifier.and_then(|alias| {
        top_level_bindings
            .iter()
            .find_map(|binding| {
                if binding.reference_source() != rejoined_adapter_span.source_id
                    && binding.reference_source() != adapted.adapter_span.source_id
                {
                    return None;
                }
                let (bound_alias, target) = binding.file_alias_target()?;
                (bound_alias == alias).then_some(target)
            })
            .or_else(|| {
                top_level_bindings.iter().find_map(|binding| {
                    let (bound_alias, target) = binding.file_alias_target()?;
                    (bound_alias == alias).then_some(target)
                })
            })
    });
    let owner_package = files
        .get(rejoined_adapter_span.source_id)
        .and_then(|file| file.package_identity)
        .or(source.product.subject);
    let mut adapter_candidates = Vec::new();
    for &handle in resolved.ast.root_item_handles() {
        let Item::Machine(machine) = resolved.ast.root_item(handle) else {
            continue;
        };
        if machine.attached_data.is_some() || machine.name.as_str(&resolved.ast) != adapter_leaf {
            continue;
        }
        let span = machine.name.source_span();
        let Some(file) = files.get(span.source_id) else {
            continue;
        };
        if !files.source_is_selected(span.source_id)
            || file.dependency_scope != source_provenance::DependencyScope::Product
        {
            continue;
        }
        if let Some(target_source) = adapter_target_source
            && span.source_id != target_source
        {
            continue;
        }
        if adapter_target_source.is_none()
            && let Some(owner) = owner_package
            && file.package_identity != Some(owner)
            && !machine.is_public
        {
            continue;
        }
        if let Some(sym) = resolved
            .side_table
            .item_symbol(&resolved.dense_index, handle)
        {
            adapter_candidates.push((sym, machine, span));
        }
    }
    let (adapter_symbol, adapter_machine, adapter_decl_span) = match adapter_candidates.as_slice() {
        [single] => *single,
        [] => {
            return Err(vec![
                Diagnostic::error(format!(
                    "registered test adapter `{}` was not found in the Product",
                    adapted.adapter_path,
                ))
                .with_refusal_kind(DriverRefusalKind::RegisteredTestInvalid)
                .with_source_span(adapted.adapter_span),
            ]);
        }
        _ => {
            return Err(vec![
                Diagnostic::error(format!(
                    "registered test adapter `{}` is ambiguous in the Product",
                    adapted.adapter_path,
                ))
                .with_refusal_kind(DriverRefusalKind::RegisteredTestInvalid)
                .with_source_span(adapted.adapter_span),
            ]);
        }
    };
    let adapter_type_params = resolved
        .ast
        .items
        .type_parameters(adapter_machine.type_parameters);
    let adapter_const_type_ref = match adapter_type_params {
        _ if adapter_machine.bodyless => {
            return Err(vec![
                Diagnostic::error(format!(
                    "test adapter `{}` must define a body and take one static machine parameter",
                    adapted.adapter_path,
                ))
                .with_refusal_kind(DriverRefusalKind::RegisteredTestInvalid)
                .with_source_span(adapted.adapter_span),
            ]);
        }
        [
            TypeParameter {
                kind: TypeParameterKind::Machine { .. },
                ..
            },
        ] => None,
        [
            TypeParameter {
                kind: TypeParameterKind::Const { type_reference },
                ..
            },
        ] => Some(*type_reference),
        _ => {
            return Err(vec![
                Diagnostic::error(format!(
                    "test adapter `{}` must define a body and take one static machine parameter",
                    adapted.adapter_path,
                ))
                .with_refusal_kind(DriverRefusalKind::RegisteredTestInvalid)
                .with_source_span(adapted.adapter_span),
            ]);
        }
    };
    let adapter_display_name = adapter_machine.name.as_str(&resolved.ast).to_owned();

    // 3. Admit Product policy / entry bindings when target entry contracts are present.
    let prepared_product = match timings.record_scope(stages::ADMIT_POLICY, |_| {
        crate::compile_product::prepare_product_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            files,
            None,
            &source.product,
        )
    }) {
        Ok(prepared) => Some(prepared),
        Err(diagnostics) => {
            let missing_storage_entry = diagnostics.iter().any(|diag| {
                diag.message.contains("ProgramStorageEntry::enter")
                    || diag.message.contains("has no exact core declaration")
            });
            if !missing_storage_entry {
                return Err(diagnostics);
            }
            None
        }
    };

    // 4. Stage 03 typing.
    let typed = symbol_resolved_trees_to_typed_trees::type_resolved_syntax_program(resolved);
    if !typed.is_ok() {
        return Err(typed
            .refusals()
            .iter()
            .map(|refusal| {
                Diagnostic::error(format!("side-table typing refused ({:?})", refusal.kind))
                    .with_source_span(refusal.span)
            })
            .collect());
    }
    if let Some(type_ref) = adapter_const_type_ref {
        let is_machine_param = type_ref.is_valid()
            && typed
                .dense_index
                .type_reference_slot(type_ref)
                .and_then(|slot| typed.typed.type_reference_type(slot))
                .and_then(|ty| typed.typed.type_pool.row(ty))
                .is_some_and(|row| row.kind == typed_trees::side_table::TypeKind::Machine);
        if !is_machine_param {
            return Err(vec![
                Diagnostic::error(format!(
                    "test adapter `{}` must define a body and take one static machine parameter",
                    adapted.adapter_path,
                ))
                .with_refusal_kind(DriverRefusalKind::RegisteredTestInvalid)
                .with_source_span(adapted.adapter_span),
            ]);
        }
    }

    // 5. Stage 04 preparation with callable-adapter specialization `adapter::<test>()`.
    let mut extent_providers = Vec::new();
    if let Some(prepared) = prepared_product.as_ref() {
        let selections = || prepared.providers.iter().chain(&prepared.default_providers);
        let targets = source.product.realization_targets;
        for selection in selections() {
            let subject = selection.subject.symbol;
            let provider = selection.provider.symbol;
            let consistent = if targets.is_empty() {
                selections()
                    .filter(|row| row.subject.symbol == subject)
                    .all(|row| row.provider.symbol == provider)
            } else {
                targets.iter().all(|target| {
                    selections()
                        .find(|row| {
                            row.subject.symbol == subject
                                && row
                                    .target
                                    .is_none_or(|chosen| chosen.canonical_name() == *target)
                        })
                        .is_some_and(|row| row.provider.symbol == provider)
                })
            };
            let binding = typed_trees_to_prepared_typed_trees::ExplicitProviderBinding {
                requirement_symbol_id: subject.raw(),
                provider_symbol_id: provider.raw(),
                kind: prepared_source::side_table::ProviderBindingKind::BoundaryRequirement,
            };
            if consistent && !extent_providers.contains(&binding) {
                extent_providers.push(binding);
            }
        }
    }
    let adapter_requests = [
        typed_trees_to_prepared_typed_trees::CallableAdapterRequest {
            adapter_symbol_id: adapter_symbol.raw(),
            target_symbol_id: test_symbol.raw(),
        },
    ];
    let prepared_side_table =
        typed_trees_to_prepared_typed_trees::prepare_syntax_side_table_with_adapters(
            &typed.ast,
            &typed.dense_index,
            &typed.resolved,
            &typed.typed,
            typed_trees_to_prepared_typed_trees::PreparationOptions {
                specialization_requests: &request.specialization_requests,
                explicit_provider_bindings: &extent_providers,
            },
            &adapter_requests,
        );
    if !prepared_side_table.is_ok() {
        return Err(prepared_side_table
            .refusals()
            .iter()
            .map(|refusal| {
                Diagnostic::error(format!(
                    "side-table preparation refused ({:?})",
                    refusal.kind
                ))
            })
            .collect());
    }

    let test_spec_id = prepared_side_table
        .specs
        .iter()
        .enumerate()
        .find_map(|(slot, spec)| {
            (!spec.is_nested
                && spec.declaration_symbol_id == test_symbol.raw()
                && spec.type_args.is_empty())
            .then(|| prepared_source::side_table::SpecId::from_zero_based(slot))
        })
        .ok_or_else(|| {
            vec![
                Diagnostic::error(format!(
                    "source preparation lost monomorphic test `{}`",
                    adapted.test_name,
                ))
                .with_refusal_kind(DriverRefusalKind::RegisteredTestInvalid),
            ]
        })?;
    let expected_arg = [prepared_source::side_table::encode_spec_callable(
        test_spec_id,
    )];
    let adapter_spec_id = prepared_side_table
        .specs
        .iter()
        .enumerate()
        .find_map(|(slot, spec)| {
            let spec_id = prepared_source::side_table::SpecId::from_zero_based(slot);
            (!spec.is_nested
                && spec.declaration_symbol_id == adapter_symbol.raw()
                && prepared_side_table.specialization_type_args(spec_id) == expected_arg)
                .then_some(spec_id)
        })
        .ok_or_else(|| {
            vec![
                Diagnostic::error(
                    "source preparation lost the selected test adapter specialization",
                )
                .with_refusal_kind(DriverRefusalKind::RegisteredTestInvalid),
            ]
        })?;

    // 6. Build entry contracts and provider selections when target contracts exist.
    struct PreparedAdapterEntryContract<'a> {
        target_name: &'a str,
        boundary_schema: &'a str,
        physical_arrival_requirement: Option<String>,
        physical_parameters: Vec<String>,
        physical_result: Option<String>,
        physical_source_digest: [u8; 32],
        policy_symbol_id: Option<u32>,
        custody: semantic_vocabulary::compiler_evaluation::DeclarationCustody,
    }
    let mut prepared_entry_contracts: Vec<PreparedAdapterEntryContract<'_>> = Vec::new();
    let mut extra_root_symbols: Vec<u32> = vec![test_symbol.raw()];
    if let Some(prepared) = prepared_product.as_ref() {
        for binding in &prepared.root_bindings {
            let Some((target_name, _)) = binding.slot.split_once("::") else {
                continue;
            };
            if !source.product.calling_targets.is_empty()
                && !source.product.calling_targets.contains(&target_name)
            {
                continue;
            }
            let Some(profile) = source
                .product
                .targets
                .iter()
                .find(|profile| profile.name == target_name)
            else {
                continue;
            };
            let (Some(contract), Some(boundary_schema)) =
                (profile.entry_contract.as_ref(), profile.boundary_schema)
            else {
                continue;
            };
            if prepared_entry_contracts
                .iter()
                .any(|entry| entry.target_name == profile.name)
            {
                continue;
            }
            let custody = match contract.package_owner {
                Some(owner) => {
                    semantic_vocabulary::compiler_evaluation::DeclarationCustody::Package(owner)
                }
                None => {
                    semantic_vocabulary::compiler_evaluation::DeclarationCustody::ToolchainContract
                }
            };
            let mut policy_symbol_id = None;
            let mut physical_arrival_requirement = None;
            let mut physical_parameters = Vec::new();
            let mut physical_result = None;
            if let Ok(selected_schema) =
                crate::compile_product::select_program_entry_contract_from_side_tables(
                    &typed.ast,
                    &typed.dense_index,
                    &typed.resolved,
                    files,
                    profile,
                    Some(boundary_schema),
                )
                && let Item::Trait(boundary_trait) =
                    typed.ast.root_item(selected_schema.schema_item)
            {
                let mut calling_policy_name: Option<String> = None;
                let mut physical_trait_names: Vec<String> = Vec::new();
                for &parent_ref in typed
                    .ast
                    .type_references
                    .type_reference_handles(boundary_trait.parents)
                {
                    match typed.ast.type_references.type_reference(parent_ref) {
                        syntax_trees::types::TypeReferenceNode::Generic {
                            base_name,
                            arguments,
                            ..
                        } => {
                            let raw = base_name.as_str(&typed.ast);
                            let leaf = raw.rsplit_once("::").map_or(raw, |(_, tail)| tail);
                            if leaf == "Calling"
                                && let Some(&arg_ref) = typed
                                    .ast
                                    .type_references
                                    .type_reference_handles(*arguments)
                                    .first()
                                && let Some(policy_name) = type_ref_leaf_name(&typed.ast, arg_ref)
                            {
                                calling_policy_name = Some(policy_name.to_owned());
                            }
                        }
                        syntax_trees::types::TypeReferenceNode::Named(ident) => {
                            let raw = ident.as_str(&typed.ast);
                            let leaf = raw.rsplit_once("::").map_or(raw, |(_, tail)| tail);
                            if leaf != "ProgramStorageEntry" {
                                physical_trait_names.push(leaf.to_owned());
                            }
                        }
                        _ => {}
                    }
                }
                for &handle in typed.ast.root_item_handles() {
                    match typed.ast.root_item(handle) {
                        Item::Conformance(conformance) if policy_symbol_id.is_none() => {
                            let trait_raw = conformance.trait_name.as_str(&typed.ast);
                            let trait_leaf = trait_raw
                                .rsplit_once("::")
                                .map_or(trait_raw, |(_, tail)| tail);
                            let alias_matches = conformance
                                .alias
                                .as_ref()
                                .map(|alias| alias.as_str(&typed.ast))
                                .zip(calling_policy_name.as_deref())
                                .is_some_and(|(alias, expected)| alias == expected);
                            if trait_leaf == "CallingPolicy"
                                && alias_matches
                                && conformance.trait_name.source_span().source_id
                                    == selected_schema.source_id
                                && let Some(sym) =
                                    typed.resolved.item_symbol(&typed.dense_index, handle)
                            {
                                policy_symbol_id = Some(sym.raw());
                                if !extra_root_symbols.contains(&sym.raw()) {
                                    extra_root_symbols.push(sym.raw());
                                }
                            }
                        }
                        Item::Trait(phys_trait)
                            if physical_arrival_requirement.is_none()
                                && phys_trait.is_boundary
                                && phys_trait.name.source_span().source_id
                                    == selected_schema.source_id
                                && physical_trait_names
                                    .iter()
                                    .any(|name| name == phys_trait.name.as_str(&typed.ast)) =>
                        {
                            let phys_trait_name = phys_trait.name.as_str(&typed.ast);
                            if let Some(&sig_handle) = typed
                                .ast
                                .items
                                .state_signatures(phys_trait.machines)
                                .first()
                            {
                                let sig = typed.ast.items.state_signature(sig_handle);
                                let method_name = sig.name.as_str(&typed.ast);
                                let qualified_phys_trait = match boundary_schema.rsplit_once("::") {
                                    Some((prefix, _)) => format!("{prefix}::{phys_trait_name}"),
                                    None => phys_trait_name.to_owned(),
                                };
                                physical_arrival_requirement =
                                    Some(format!("{qualified_phys_trait}::{method_name}"));
                                for &param_handle in
                                    typed.ast.items.state_parameters(sig.parameters)
                                {
                                    let param = typed.ast.items.state_parameter(param_handle);
                                    if let Some(ty_name) =
                                        type_ref_leaf_name(&typed.ast, param.type_reference)
                                    {
                                        physical_parameters.push(ty_name.to_owned());
                                    }
                                }
                                if let Some(ret_name) =
                                    type_ref_leaf_name(&typed.ast, sig.return_type)
                                {
                                    physical_result = Some(ret_name.to_owned());
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
            prepared_entry_contracts.push(PreparedAdapterEntryContract {
                target_name: profile.name,
                boundary_schema,
                physical_arrival_requirement,
                physical_parameters,
                physical_result,
                physical_source_digest: contract.source_digest,
                policy_symbol_id,
                custody,
            });
        }
    }

    let profile = source
        .product
        .targets
        .iter()
        .find(|profile| profile.name == adapted.target_name);
    let target = prepared_typed_trees_to_lowered_program::SideTableTarget {
        address_type: profile
            .and_then(|profile| profile.address_model.as_ref())
            .map_or_else(
                semantic_vocabulary::IntegerType::supported_address_representation,
                |model| model.carrier.as_checking(),
            ),
        cpu_feature_policies: &[profile.and_then(|profile| profile.cpu_feature_policies)],
    };

    struct PreparedAdapterProviderMethod {
        method_name: String,
        requirement_name: String,
        parameter_types: Vec<String>,
        result_type: Option<String>,
    }
    struct PreparedAdapterProviderSelection {
        target_name: String,
        schema_name: String,
        trait_symbol_id: u32,
        provider_name: String,
        conformance_symbol_id: u32,
        package: Option<semantic_vocabulary::PackageKeyIdentity>,
        custody: semantic_vocabulary::compiler_evaluation::DeclarationCustody,
        methods: Vec<PreparedAdapterProviderMethod>,
    }
    let mut provider_conformance_symbols: Vec<(u32, bool)> = Vec::new();
    let mut prepared_provider_selections: Vec<PreparedAdapterProviderSelection> = Vec::new();
    if let Some(prepared) = prepared_product.as_ref() {
        let mut fallback_targets: Vec<&str> = source
            .product
            .calling_targets
            .iter()
            .chain(source.product.realization_targets.iter())
            .copied()
            .collect();
        fallback_targets.sort_unstable();
        fallback_targets.dedup();
        for selection in prepared
            .providers
            .iter()
            .chain(prepared.default_providers.iter())
        {
            let Some(trait_def) = typed.ast.root_item_handles().iter().find_map(|&handle| {
                if typed.resolved.item_symbol(&typed.dense_index, handle)
                    != Some(selection.subject.symbol)
                {
                    return None;
                }
                match typed.ast.root_item(handle) {
                    Item::Trait(trait_def) if trait_def.is_boundary => Some(trait_def),
                    _ => None,
                }
            }) else {
                continue;
            };
            let Some(conformance) = typed.ast.root_item_handles().iter().find_map(|&handle| {
                if typed.resolved.item_symbol(&typed.dense_index, handle)
                    != Some(selection.provider.symbol)
                {
                    return None;
                }
                match typed.ast.root_item(handle) {
                    Item::Conformance(conformance) => Some(conformance),
                    _ => None,
                }
            }) else {
                continue;
            };
            let conf_sym = selection.provider.symbol.raw();
            if !provider_conformance_symbols
                .iter()
                .any(|&(symbol, _)| symbol == conf_sym)
            {
                provider_conformance_symbols
                    .push((conf_sym, prepared.providers.contains(selection)));
            }
            let schema_name = trait_def.name.as_str(&typed.ast).to_owned();
            let provider_name = conformance
                .alias
                .as_ref()
                .map(|alias| alias.as_str(&typed.ast))
                .unwrap_or_else(|| {
                    selection
                        .provider
                        .path
                        .rsplit("::")
                        .next()
                        .unwrap_or(&selection.provider.path)
                })
                .to_owned();
            let package = files
                .get(conformance.trait_name.source_span().source_id)
                .and_then(|file| file.package_identity)
                .or(source.product.subject);
            let custody = match package {
                Some(pkg) => {
                    semantic_vocabulary::compiler_evaluation::DeclarationCustody::Package(pkg)
                }
                None => semantic_vocabulary::compiler_evaluation::DeclarationCustody::UnownedUser,
            };
            let mut methods = Vec::new();
            for &sig_handle in typed.ast.items.state_signatures(trait_def.machines) {
                let sig = typed.ast.items.state_signature(sig_handle);
                let method_name = sig.name.as_str(&typed.ast).to_owned();
                let requirement_name = format!("{schema_name}::{method_name}");
                let mut parameter_types = Vec::new();
                for &param_handle in typed.ast.items.state_parameters(sig.parameters) {
                    let param = typed.ast.items.state_parameter(param_handle);
                    let ty_name = type_ref_leaf_name(&typed.ast, param.type_reference)
                        .unwrap_or("value")
                        .to_owned();
                    parameter_types.push(ty_name);
                }
                let result_type = sig.return_type.is_valid().then(|| {
                    type_ref_leaf_name(&typed.ast, sig.return_type)
                        .unwrap_or("value")
                        .to_owned()
                });
                methods.push(PreparedAdapterProviderMethod {
                    method_name,
                    requirement_name,
                    parameter_types,
                    result_type,
                });
            }
            if methods.is_empty() {
                continue;
            }
            let target_names: Vec<&str> = match selection.target {
                Some(target) => vec![target.canonical_name()],
                None => fallback_targets.clone(),
            };
            for target_name in target_names {
                if prepared_provider_selections
                    .iter()
                    .any(|row| row.target_name == target_name && row.schema_name == schema_name)
                {
                    continue;
                }
                prepared_provider_selections.push(PreparedAdapterProviderSelection {
                    target_name: target_name.to_owned(),
                    schema_name: schema_name.clone(),
                    trait_symbol_id: selection.subject.symbol.raw(),
                    provider_name: provider_name.clone(),
                    conformance_symbol_id: conf_sym,
                    package,
                    custody,
                    methods: methods
                        .iter()
                        .map(|method| PreparedAdapterProviderMethod {
                            method_name: method.method_name.clone(),
                            requirement_name: method.requirement_name.clone(),
                            parameter_types: method.parameter_types.clone(),
                            result_type: method.result_type.clone(),
                        })
                        .collect(),
                });
            }
        }
    }

    // 7. Stage 05 lowering with entry = adapter_spec_id.
    let (mut elaboration, extra_root_machines, conformance_members) =
        timings.record_result(stages::LOWER, || {
            prepared_typed_trees_to_lowered_program::lower_from_side_tables_with_extra_roots_and_conformances(
                prepared_typed_trees_to_lowered_program::SideTableLoweringInput {
                    syntax: &typed.ast,
                    dense_index: &typed.dense_index,
                    resolved: &typed.resolved,
                    typed: &typed.typed,
                    prepared: &prepared_side_table,
                    entry_specialization: Some(adapter_spec_id),
                },
                &extra_root_symbols,
                &provider_conformance_symbols,
                target,
            )
            .map_err(|refusal| {
                vec![Diagnostic::error(format!(
                    "side-table lowering refused ({:?} at {:?}: {})",
                    refusal.reason, refusal.site, refusal.detail
                ))]
            })
        })?;

    let selected_test_machine = extra_root_machines
        .iter()
        .find(|&&(sym_id, _)| sym_id == test_symbol.raw())
        .map(|&(_, machine_id)| machine_id);

    let physical_param_slices: Vec<Vec<&str>> = prepared_entry_contracts
        .iter()
        .map(|entry| {
            entry
                .physical_parameters
                .iter()
                .map(String::as_str)
                .collect()
        })
        .collect();
    let entry_contract_inputs: Vec<_> = prepared_entry_contracts
        .iter()
        .zip(physical_param_slices.iter())
        .map(|(entry, params)| {
            let policy_machine = entry.policy_symbol_id.and_then(|sym_id| {
                extra_root_machines
                    .iter()
                    .find(|&&(id, _)| id == sym_id)
                    .map(|&(_, machine_id)| machine_id)
            });
            prepared_typed_trees_to_lowered_program::SideTableEntryContractInput {
                target_name: entry.target_name,
                boundary_schema: entry.boundary_schema,
                semantic_arrival_requirement: "ProgramStorageEntry::enter",
                physical_arrival_requirement: entry.physical_arrival_requirement.as_deref(),
                physical_parameters: params.as_slice(),
                physical_result: entry.physical_result.as_deref(),
                physical_source_digest: entry.physical_source_digest,
                policy_machine,
                custody: entry.custody,
            }
        })
        .collect();
    crate::driver::side_table_pipeline::qualify_machine_identities_with_logical_paths(
        &mut elaboration,
        &typed.ast,
        files,
    );
    if !entry_contract_inputs.is_empty() {
        prepared_typed_trees_to_lowered_program::attach_side_table_program_entry_contracts(
            &mut elaboration,
            &entry_contract_inputs,
            target.address_type,
        )
        .map_err(|reason| vec![Diagnostic::error(reason)])?;
    }
    if !prepared_provider_selections.is_empty() {
        let param_slices: Vec<Vec<Vec<&str>>> = prepared_provider_selections
            .iter()
            .map(|sel| {
                sel.methods
                    .iter()
                    .map(|method| method.parameter_types.iter().map(String::as_str).collect())
                    .collect()
            })
            .collect();
        let method_inputs: Vec<
            Vec<prepared_typed_trees_to_lowered_program::SideTableProviderMethodInput<'_>>,
        > = prepared_provider_selections
            .iter()
            .zip(param_slices.iter())
            .map(|(sel, sel_params)| {
                sel.methods
                    .iter()
                    .zip(sel_params.iter())
                    .flat_map(|(method, params)| {
                        conformance_members
                            .iter()
                            .filter(move |member| {
                                member.conformance_symbol_id == sel.conformance_symbol_id
                                    && member.method_name == method.method_name
                            })
                            .map(move |member| {
                                prepared_typed_trees_to_lowered_program::SideTableProviderMethodInput {
                                    method_name: method.method_name.as_str(),
                                    requirement_name: method.requirement_name.as_str(),
                                    candidate_machine: member.machine_id,
                                    boundary_id: member.boundary_id,
                                    parameter_types: params.as_slice(),
                                    result_type: method.result_type.as_deref(),
                                }
                            })
                    })
                    .collect()
            })
            .collect();
        let provider_inputs: Vec<
            prepared_typed_trees_to_lowered_program::SideTableProviderSelectionInput<'_>,
        > = prepared_provider_selections
            .iter()
            .zip(method_inputs.iter())
            .filter(|(_, methods)| !methods.is_empty())
            .map(|(sel, methods)| {
                prepared_typed_trees_to_lowered_program::SideTableProviderSelectionInput {
                    target_name: sel.target_name.as_str(),
                    schema_name: sel.schema_name.as_str(),
                    trait_symbol_id: sel.trait_symbol_id,
                    provider_name: sel.provider_name.as_str(),
                    conformance_symbol_id: sel.conformance_symbol_id,
                    package: sel.package,
                    custody: sel.custody,
                    methods: methods.as_slice(),
                }
            })
            .collect();
        prepared_typed_trees_to_lowered_program::attach_side_table_provider_selections(
            &mut elaboration,
            &provider_inputs,
        )
        .map_err(|reason| vec![Diagnostic::error(reason)])?;
    }

    let entry_selection_declarations: Vec<
        semantic_vocabulary::source_selections::SelectionDeclaration,
    > = prepared_entry_contracts
        .iter()
        .map(
            |entry| semantic_vocabulary::source_selections::SelectionDeclaration {
                identity: entry.boundary_schema.to_owned(),
                callable_identity: None,
                name: entry.boundary_schema.to_owned(),
                custody: entry.custody,
                purpose: semantic_vocabulary::source_selections::SelectionPurpose::Product,
            },
        )
        .collect();
    let behavior_exclusions: Vec<build_model::behavior_exclusions::PublishedBehaviorExclusion> =
        prepared_product
            .as_ref()
            .map(|prepared| {
                prepared
                    .policy
                    .exclusions
                    .iter()
                    .map(|exclusion| {
                        let kind = match &exclusion.kind {
                            crate::compile_product::SideTableBehaviorExclusionKind::CrashCause(
                                cause,
                            ) => build_model::behavior_exclusions::PublishedBehaviorExclusionKind::CrashCause(*cause),
                            crate::compile_product::SideTableBehaviorExclusionKind::PhysicalAuthorityClass(class) => {
                                build_model::behavior_exclusions::PublishedBehaviorExclusionKind::PhysicalAuthorityClass(*class)
                            }
                            crate::compile_product::SideTableBehaviorExclusionKind::Service {
                                display_name,
                                ..
                            } => build_model::behavior_exclusions::PublishedBehaviorExclusionKind::Service(display_name.clone()),
                        };
                        build_model::behavior_exclusions::PublishedBehaviorExclusion {
                            kind,
                            source_span: exclusion.source_span,
                        }
                    })
                    .collect()
            })
            .unwrap_or_default();

    let declaration_forms =
        prepared_typed_trees_to_lowered_program::lower_side_table_declaration_forms(
            prepared_typed_trees_to_lowered_program::SideTableLoweringInput {
                syntax: &typed.ast,
                dense_index: &typed.dense_index,
                resolved: &typed.resolved,
                typed: &typed.typed,
                prepared: &prepared_side_table,
                entry_specialization: Some(adapter_spec_id),
            },
            target,
        )
        .map_err(|refusal| {
            vec![Diagnostic::error(format!(
                "side-table declaration-form lowering refused ({:?}) at {:?}: {}",
                refusal.reason, refusal.site, refusal.detail
            ))]
        })?;
    drop(prepared_side_table);
    drop(typed);

    // 8. Stage 06 checking.
    let compilation =
        crate::driver::side_table_pipeline::SideTableLoweredCompilation::from_elaboration_with_forms(
            elaboration,
            declaration_forms,
        );
    let (checked, _accepted_advisories) = timings.record_scope(stages::JUDGE_SOURCE, |_| {
        lowered_program_to_checked_program::judge_publication(
            compilation,
            optimization,
            proof_policy,
        )
    })?;

    // 9. Fail-closed adapter obligation: every normal return must invoke the selected test.
    let refuse_adapter = |why: &str| {
        vec![
            Diagnostic::error(format!(
                "test adapter `{adapter_display_name}` {why} selected test `{}`",
                adapted.test_name,
            ))
            .with_refusal_kind(DriverRefusalKind::TestAdapterInvocationUnproved)
            .with_source_span(adapter_decl_span),
        ]
    };
    let checked_module = &checked.program().elaboration().module;
    let entry_machine = match checked_module.entry {
        Some(terminal_psi::TargetMachineCallable::Machine(id)) => id,
        _ => {
            return Err(vec![
                Diagnostic::error("accepted test adapter entry lost its Terminal machine")
                    .with_refusal_kind(DriverRefusalKind::RegisteredTestInvalid),
            ]);
        }
    };
    let selected_machine =
        selected_test_machine.ok_or_else(|| refuse_adapter("does not invoke"))?;
    match invocation_on_return(checked_module, entry_machine, selected_machine).map_err(|why| {
        vec![
            Diagnostic::error(format!(
                "internal compiler error: cannot verify test adapter control flow: {why:?}"
            ))
            .with_refusal_kind(DriverRefusalKind::RegisteredTestInvalid),
        ]
    })? {
        InvocationOnReturn::Required => {}
        InvocationOnReturn::Bypassed => return Err(refuse_adapter("can return without invoking")),
        InvocationOnReturn::Unreached => return Err(refuse_adapter("does not invoke")),
    }

    // 10. Stage 07 publication.
    let has_target_entry_contract = !prepared_entry_contracts.is_empty()
        && checked_module
            .program_entry_contract(adapted.target_name)
            .is_ok();
    let psi = timings.record_scope(stages::EMIT_PSI, |timings| {
        let mut prepared_pub =
            checked_program_to_psi::PreparedTerminalPublication::from_checked_program(
                checked.program(),
                terminal_codec::TerminalPublication::Portable,
            )?;
        if !entry_selection_declarations.is_empty() {
            let mut questions =
                semantic_vocabulary::source_selections::SelectionQuestions::default();
            if let Ok(declarations) =
                arena::IdTable::from_rows(entry_selection_declarations.into_iter().enumerate().map(
                    |(idx, decl)| {
                        (
                            semantic_vocabulary::SelectionDeclarationId::new((idx as u64) + 1)
                                .expect("nonzero selection declaration id"),
                            decl,
                        )
                    },
                ))
            {
                questions.declarations = declarations;
                prepared_pub = prepared_pub.with_selection_questions(questions);
            }
        }
        let produced = prepared_pub.publish(timings)?;
        let sealed = produced.into_portable_publication().map_err(|error| {
            vec![Diagnostic::error(format!(
                "side-table adapted test `{}` portable publication seal failed: {error:?}",
                adapted.test_name
            ))]
        })?;
        Ok::<_, Vec<Diagnostic>>(Arc::new(sealed))
    })?;

    Ok(SideTableCompiledAdaptedTest {
        psi,
        behavior_exclusions,
        has_target_entry_contract,
    })
}

#[cfg(test)]
mod tests {
    use super::{
        TestSelection, discover_tests_from_side_tables, publish_discovered_test_via_side_tables,
    };

    #[test]
    fn test_selection_validates_groups_and_applies_include_exclude_filters() {
        let selection = TestSelection {
            groups: vec!["Alpha::run".to_owned()],
            tags: vec!["fast".to_owned()],
            excluded_tags: vec!["slow".to_owned()],
        };
        let names = vec!["Alpha::run".to_owned(), "Beta::run".to_owned()];

        // Unknown group is refused.
        let bad_group = TestSelection {
            groups: vec!["Missing::run".to_owned()],
            ..Default::default()
        };
        assert!(bad_group.validate(&[], &names).is_err());

        // Group-only selection validates without needing tags.
        let group_only = TestSelection {
            groups: vec!["Alpha::run".to_owned()],
            ..Default::default()
        };
        assert!(group_only.validate(&[], &names).is_ok());

        // Include/exclude precedence: excluded tag overrides matching included tag.
        assert!(selection.includes("Alpha::run", &["fast".to_owned()]));
        assert!(!selection.includes("Beta::run", &["fast".to_owned()]));
        assert!(!selection.includes("Alpha::run", &["fast".to_owned(), "slow".to_owned()]));
        assert!(!selection.includes("Alpha::run", &["other".to_owned()]));
    }

    #[test]
    fn side_table_test_discovery_and_publication_runs_without_typed_trees() {
        let source_text = "\
machine helper(value: u64) -> u64 {
    value +% 1
}

machine test_alpha() -> u64 {
    helper(41)
}

machine test_beta() -> u64 {
    helper(99)
}
";
        let tokens = crate::test_support::frontend_fixture::Lexer::new(source_text)
            .tokenize()
            .expect("lex test fixture");
        let mut syntax = syntax_trees::SyntaxTrees::new(source_text::SourceId(0));
        source_parser::parse_with_origin(
            &mut syntax,
            source_text::SourceId(0),
            std::sync::Arc::from(source_text),
            None,
            &tokens,
        )
        .expect("parse test fixture");

        let resolved = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(
            syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(syntax.clone()),
        );
        let typed = symbol_resolved_trees_to_typed_trees::type_resolved_syntax_program(resolved);
        let prepared = typed_trees_to_prepared_typed_trees::prepare_syntax_side_table(
            &typed.ast,
            &typed.dense_index,
            &typed.resolved,
            &typed.typed,
        );

        let discovered = discover_tests_from_side_tables(
            &typed.ast,
            &typed.dense_index,
            &typed.resolved,
            &prepared,
            Some("test_"),
        );
        let names: Vec<&str> = discovered.iter().map(|entry| entry.name.as_str()).collect();
        assert_eq!(names, vec!["test_alpha", "test_beta"]);

        let psi = publish_discovered_test_via_side_tables(
            syntax,
            None,
            "test_alpha",
            &mut crate::CompileTimings::default(),
        )
        .expect("publish discovered test via side tables");
        assert!(psi.semantic_bytes().starts_with(b"PSITERM\0"));
        assert!(!psi.view().module().machines.is_empty());
    }

    #[test]
    fn compile_stage_tests_via_side_tables_publishes_valid_and_refuses_invalid() {
        use crate::compile_product::ProductSourceInputs;
        use semantic_vocabulary::source_selections::ProductTarget;
        use std::path::PathBuf;
        use std::sync::Arc;

        let make_stage = |source_text: &str| {
            let mut files = crate::representations::source_inputs::SourceMap::default();
            let root_id = files
                .add_with_metadata(
                    PathBuf::from("tests.omg"),
                    source_text.to_owned(),
                    PathBuf::from("."),
                    None,
                    source_admission::SourceOrigin::User,
                )
                .source_id;
            let parsed =
                crate::ParsedStageSources::parse(Arc::new(files), vec![root_id], Vec::new())
                    .expect("parse test stage fixture");
            crate::StageSource {
                parsed: Box::new(parsed),
                product: ProductSourceInputs {
                    reach_policy: Default::default(),
                    build_accounting: None,
                    declaration_scope: None,
                    build_host: ProductTarget::LinuxX86_64,
                    targets: &[],
                    realization_targets: &[],
                    calling_targets: &[],
                    subject: None,
                    root_binding_requests: &[],
                    policy: Default::default(),
                    default_provider_selections: &[],
                    native_bindings: Default::default(),
                    optimizations: Default::default(),
                    proof_index_expansion_terms: 64,
                    automatic_discharge: crate::AutomaticDischargeMode::Default,
                },
            }
        };

        let valid_stage = make_stage(
            "machine test_one() -> u64 { 1u64 }\n\
             machine test_two() -> u64 { 2u64 }\n\
             machine helper(x: u64) -> u64 { x }\n",
        );
        let published = super::compile_stage_tests_via_side_tables(
            &valid_stage,
            Some("test_"),
            &mut crate::CompileTimings::default(),
        )
        .expect("valid stage tests must compile and seal via side tables");
        let names: Vec<&str> = published
            .iter()
            .map(|entry| entry.test.name.as_str())
            .collect();
        assert_eq!(names, vec!["test_one", "test_two"]);
        assert!(
            published
                .iter()
                .all(|entry| entry.psi.semantic_bytes().starts_with(b"PSITERM\0"))
        );

        // Fail-closed negative twin: invalid test contract must refuse compilation.
        let invalid_stage =
            make_stage("machine test_bad() -> u64 ensures result > 10u64 { 1u64 }\n");
        let refusal = super::compile_stage_tests_via_side_tables(
            &invalid_stage,
            Some("test_"),
            &mut crate::CompileTimings::default(),
        );
        assert!(refusal.is_err(), "invalid test machine must fail closed");
    }
}
