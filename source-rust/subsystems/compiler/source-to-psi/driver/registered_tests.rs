// Discovers, checks, and publishes registered and adapter-wrapped test machines through the additive side-table pipeline.

use diagnostics::{Diagnostic, DriverRefusalKind};
pub use source_declarations::declaration_selection::{
    TestEnginePolicy, TestEngineSelection, TestExpectations, TestFileExpectation,
    TestInvocationInputs, TestTargetEngines,
};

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
}

/// Index the selected Product declarations without checking disabled tests.
pub fn index_test_declarations(
    source: &crate::StageSource<'_>,
    timings: &mut crate::CompileTimings,
) -> Result<symbol_resolved_trees::side_table::ResolvedSyntaxProgram, Vec<Diagnostic>> {
    let request = crate::SideTablePipelineRequest::from_stage_source(source, None, timings)?;
    let indexed =
        syntax_trees_to_symbol_resolved_trees::index_product_declarations(request.resolution);
    if !indexed.is_ok() {
        return Err(crate::driver::side_table_pipeline::resolution_diagnostics(
            &indexed,
            Some(&source.parsed.files),
        ));
    }
    Ok(indexed)
}

/// One concrete test machine discovered directly from frozen `SyntaxTrees` +
/// Stage 02/04 additive side-tables without constructing legacy `TypedTrees`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableDiscoveredTest {
    pub name: String,
    pub symbol_id: u32, // Resolved Stage 02 item symbol ID for the test machine.
    pub spec_id: prepared_source::side_table::SpecId, // Monomorphic Stage 04 specialization ID.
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

use crate::compile_product::{ProductNames, collect_root_bindings_from_side_tables};
use crate::declaration_selection::ProductEntryBinding;
use prepared_source::side_table::{PreparedSideTable, SpecId};
use symbol_resolved_trees::side_table::SymbolId;
use symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram;
use syntax_trees::item::{Item, TypeParameter, TypeParameterKind};

/// A registered invocation is rooted at the exact satisfier, optionally
/// wrapped in a generic adapter from the same Build registration.
pub struct TestBinding {
    pub test: ProductEntryBinding,
    pub adapter: Option<ProductEntryBinding>,
}

impl TestBinding {
    pub fn entry(&self) -> &ProductEntryBinding {
        self.adapter.as_ref().unwrap_or(&self.test)
    }

    pub(crate) fn resolve(
        &self,
        typed: &TypedSyntaxProgram,
        sources: &crate::source_inputs::SourceMap,
    ) -> Result<ResolvedTest, Vec<Diagnostic>> {
        let symbol = |binding| {
            let roots = collect_root_bindings_from_side_tables(
                &typed.ast,
                &typed.dense_index,
                &typed.resolved,
                ProductNames {
                    sources,
                    resolved: &typed.resolved,
                },
                std::slice::from_ref(binding),
            )?;
            let [root] = roots.as_slice() else {
                return Err(vec![Diagnostic::error("test requires one entry binding")]);
            };
            Ok(root.implementation_symbol)
        };
        let test = symbol(&self.test)?;
        let adapter = self.adapter.as_ref().map(symbol).transpose()?;
        if let Some(adapter) = adapter {
            let machine = typed
                .ast
                .root_item_handles()
                .iter()
                .find_map(|&item| {
                    let Item::Machine(machine) = typed.ast.root_item(item) else {
                        return None;
                    };
                    (typed.resolved.item_symbol(&typed.dense_index, item) == Some(adapter))
                        .then_some(machine)
                })
                .ok_or_else(|| {
                    vec![Diagnostic::error(
                        "registered test adapter has no machine declaration",
                    )]
                })?;
            let params = typed.ast.items.type_parameters(machine.type_parameters);
            let callable = match params {
                [
                    TypeParameter {
                        kind: TypeParameterKind::Machine { .. },
                        ..
                    },
                ] => true,
                [
                    TypeParameter {
                        kind: TypeParameterKind::Const { type_reference },
                        ..
                    },
                ] => {
                    type_reference.is_valid()
                        && typed
                            .dense_index
                            .type_reference_slot(*type_reference)
                            .and_then(|slot| typed.typed.type_reference_type(slot))
                            .and_then(|ty| typed.typed.type_pool.row(ty))
                            .is_some_and(|row| {
                                row.kind == typed_trees::side_table::TypeKind::Machine
                            })
                }
                _ => false,
            };
            if machine.bodyless || !callable {
                return Err(vec![Diagnostic::error(format!(
                    "test adapter `{}` must define a body and take one static machine parameter",
                    machine.name.as_str(&typed.ast)
                )).with_refusal_kind(DriverRefusalKind::RegisteredTestInvalid).with_source_span(machine.name.source_span())]);
            }
        }
        Ok(ResolvedTest { test, adapter })
    }
}

pub(crate) struct ResolvedTest {
    pub test: SymbolId,
    pub adapter: Option<SymbolId>,
}

impl ResolvedTest {
    pub(crate) fn adapter_request(
        &self,
    ) -> Option<typed_trees_to_prepared_typed_trees::CallableAdapterRequest> {
        Some(
            typed_trees_to_prepared_typed_trees::CallableAdapterRequest {
                adapter_symbol_id: self.adapter?.raw(),
                target_symbol_id: self.test.raw(),
            },
        )
    }

    pub(crate) fn entry_spec(
        &self,
        prepared: &PreparedSideTable,
    ) -> Result<SpecId, Vec<Diagnostic>> {
        let direct = crate::driver::side_table_pipeline::entry_specialization_for_symbol(
            prepared, self.test,
        )?;
        let Some(adapter) = self.adapter else {
            return Ok(direct);
        };
        let selected = [prepared_source::side_table::encode_spec_callable(direct)];
        prepared
            .specs
            .iter()
            .enumerate()
            .find_map(|(slot, spec)| {
                let id = SpecId::from_zero_based(slot);
                (!spec.is_nested
                    && spec.declaration_symbol_id == adapter.raw()
                    && prepared.specialization_type_args(id) == selected)
                    .then_some(id)
            })
            .ok_or_else(|| {
                vec![
                    Diagnostic::error(
                        "source preparation lost the selected test adapter specialization",
                    )
                    .with_refusal_kind(DriverRefusalKind::RegisteredTestInvalid),
                ]
            })
    }
}

pub(crate) fn verify_adapter(
    binding: &TestBinding,
    module: &terminal_psi::TerminalModule,
    entry: semantic_vocabulary::MachineId,
    selected: Option<semantic_vocabulary::MachineId>,
) -> Result<(), Vec<Diagnostic>> {
    use crate::declaration_selection::RootBindingSelection;
    use terminal_semantics::control_graph::{InvocationOnReturn, invocation_on_return};
    let Some(adapter) = binding.adapter.as_ref() else {
        return Ok(());
    };
    let (RootBindingSelection::AuthoredPath(path), RootBindingSelection::Described(test)) =
        (&adapter.implementation, &binding.test.implementation)
    else {
        return Err(vec![Diagnostic::error(
            "invalid adapter and test entry bindings",
        )]);
    };
    let refuse = |why: &str| {
        vec![
            Diagnostic::error(format!(
                "test adapter `{}` {why} selected test `{}`",
                path.rsplit("::").next().unwrap_or(path),
                test.machine_name
            ))
            .with_refusal_kind(DriverRefusalKind::TestAdapterInvocationUnproved)
            .with_source_span(adapter.source_span),
        ]
    };
    let selected = selected.ok_or_else(|| refuse("does not invoke"))?;
    match invocation_on_return(module, entry, selected).map_err(|why| {
        vec![
            Diagnostic::error(format!(
                "internal compiler error: cannot verify test adapter control flow: {why:?}"
            ))
            .with_refusal_kind(DriverRefusalKind::RegisteredTestInvalid),
        ]
    })? {
        InvocationOnReturn::Required => Ok(()),
        InvocationOnReturn::Bypassed => Err(refuse("can return without invoking")),
        InvocationOnReturn::Unreached => Err(refuse("does not invoke")),
    }
}

#[cfg(test)]
mod tests {
    use super::{discover_tests_from_side_tables, publish_discovered_test_via_side_tables};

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
