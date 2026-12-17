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
