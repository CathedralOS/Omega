//! Plan, execute, observe, and compare each Build-registered test as a separately published Product.

// We discover Build-registered test groups from the evaluated Build's
// `TestGroupRegistration` events, match concrete zero-parameter Product machines
// against each group's `Trait::method` requirement, and compile them into a
// `RegisteredTestPlan`. Non-Wasm tests that share a `CohortKey` (profile,
// execution mode, inputs, expectations, engines, providers) are batched into one
// shared cohort Product so we pay source-to-Psi and native compilation once per
// cohort; Wasm tests and singleton groups compile individually. During
// `execute()`, each cohort warms a single `prepared_host` and `cohort_session`
// and dispatches its tests across up to `min(worker_budget, 16)` threads while
// giving every test a fresh Psi work meter (`TEST_PSI_WORK_ALLOWANCE` unless
// overridden). Diagnostics are indexed by `roster_index` so output order stays
// deterministic regardless of worker completion order.
//
// We intentionally do not interpret application entry points or compare non-test
// binaries here; standalone interpretation belongs to `omega run` and host
// publishing belongs to `planning::product`. Every registered test is sealed and
// observed through the same `result::assess` verdict regardless of whether it
// ran in a cohort or solo.

mod native;
mod observation;
#[path = "plan/plan.rs"]
mod plan;
mod psi;
mod result;
pub mod wasm;

use super::super::ProductStage;
use compiler::{Artifact, CompileRequest, Program, TestSelection};
use diagnostics::Diagnostic;
use installation_conditions::InstallationEnvironmentAssumption;
#[cfg(test)]
use source_compiler::registered_tests::{
    SideTableDiscoveredTest, discover_stage_tests_via_side_tables,
    publish_discovered_test_via_side_tables,
};
use source_compiler::registered_tests::{
    TestEngineSelection, TestExpectations, TestInvocationInputs,
};
use source_declarations::declaration_selection::{
    BuildOperation, TestGroupConfiguration,
    product_operands::{ProductOperandType, ProductStaticOperand, ProductStaticOperandGraph},
};
use std::time::{Duration, Instant};
use target::TargetProfile;

/// Bound the total retained file bytes independently for each engine.
const TEST_FILE_CAPTURE_BYTES: usize = 64 << 20;

// Every interpreted test inherits this finite allowance unless its sponsor specifies a limit.
const TEST_PSI_WORK_ALLOWANCE: u64 = 100_000_000;

#[derive(Default)]
pub(super) struct StageTimingStats {
    discover: Duration,
    cohort_count: usize,
    cohort_tests: usize,
    single_tests: usize,
    pub(super) cohort_source_to_psi: Duration,
    pub(super) cohort_native_compile: Duration,
    pub(super) single_source_to_psi: Duration,
    pub(super) single_native_compile: Duration,
    pub(super) psi_reload: Duration,
    pub(super) exec_wall: Duration,
    pub(super) psi_exec: Duration,
    pub(super) native_exec: Duration,
}

impl StageTimingStats {
    fn report_if_enabled(&self, target: &str) {
        if std::env::var_os("OMEGA_TEST_TIMINGS").is_none() {
            return;
        }
        eprintln!(
            "OMEGA_TEST_TIMINGS target={target} cohorts={} cohort_tests={} single_tests={} \
             discover={:.3}s cohort_src_psi={:.3}s cohort_native={:.3}s \
             single_src_psi={:.3}s single_native={:.3}s psi_reload={:.3}s \
             exec_wall={:.3}s psi_exec={:.3}s native_exec={:.3}s",
            self.cohort_count,
            self.cohort_tests,
            self.single_tests,
            self.discover.as_secs_f64(),
            self.cohort_source_to_psi.as_secs_f64(),
            self.cohort_native_compile.as_secs_f64(),
            self.single_source_to_psi.as_secs_f64(),
            self.single_native_compile.as_secs_f64(),
            self.psi_reload.as_secs_f64(),
            self.exec_wall.as_secs_f64(),
            self.psi_exec.as_secs_f64(),
            self.native_exec.as_secs_f64(),
        );
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum TestExecution {
    /// Interpret registered tests before interpreting the application entry.
    Interpret,
    /// Run every available engine and require at least one passing execution.
    Available,
    /// Require both engines to pass and produce matching observations.
    Compare,
}

/// The invocation plan owns the exact compiled products it announced.
#[derive(Default)]
pub struct RegisteredTestPlan {
    psi_work_budget: Option<std::num::NonZeroU64>, // Per-test step cap; `None` falls back to `TEST_PSI_WORK_ALLOWANCE`.
    target_name: String,
    tests: Vec<plan::PlannedTest>, // Sorted by `roster_index` so `rows()` and `execute()` agree on order.
    notes: Vec<String>,
    stats: StageTimingStats,
    typing_checkpoint: Option<source_compiler::RetainedProductTyping>, // Released before `execute()` starts so compilation memory is not held during test runs.
}

impl ProductStage<'_> {
    pub fn plan_registered_tests(
        &self,
        profile: TargetProfile,
        assumptions: &[InstallationEnvironmentAssumption],
        execution: TestExecution,
        selection: &TestSelection,
    ) -> Result<RegisteredTestPlan, Vec<Diagnostic>> {
        let target = profile.target_name();
        let disabled = self
            .product
            .evaluated()
            .configuration
            .config
            .settings
            .tests_disabled;
        let mut plan = RegisteredTestPlan {
            target_name: target.to_owned(),
            ..Default::default()
        };
        let t_discover = Instant::now();
        let discovered = discover_registered_test_roots(self, profile, disabled, selection)?;
        plan.stats.discover = t_discover.elapsed();
        if let Some((roots, notes)) = discovered {
            let assumptions: Vec<_> = assumptions
                .iter()
                .filter(|a| a.profile() == profile)
                .cloned()
                .collect();
            let mut cohorts: Vec<(plan::CohortKey, Vec<(usize, _)>)> = Vec::new();
            let mut singles = Vec::new();
            if profile.is_wasm() {
                singles.extend(roots.into_iter().enumerate());
            } else {
                for (roster_index, root) in roots.into_iter().enumerate() {
                    if let Some((_, items)) = cohorts
                        .iter_mut()
                        .find(|(existing, _)| existing.matches_root(&root, profile, execution))
                    {
                        items.push((roster_index, root));
                    } else {
                        let key = plan::PlannedTest::cohort_key(&root, profile, execution);
                        cohorts.push((key, vec![(roster_index, root)]));
                    }
                }
            }
            let mut next_cohort_id = 0usize;
            let mut keep_in_memory = true;
            for (_, items) in cohorts {
                if items.len() >= 2 {
                    let cohort_id = next_cohort_id;
                    next_cohort_id += 1;
                    let planned = plan::PlannedTest::prepare_cohort(
                        self,
                        cohort_id,
                        items,
                        profile,
                        &assumptions,
                        execution,
                        &mut keep_in_memory,
                        &mut plan.stats,
                    );
                    plan.tests.extend(planned);
                } else {
                    singles.extend(items);
                }
            }
            if !singles.is_empty() {
                plan.stats.single_tests += singles.len();
                for (roster_index, root) in singles {
                    plan.tests.push(plan::PlannedTest::prepare_single(
                        self,
                        roster_index,
                        root,
                        profile,
                        &assumptions,
                        execution,
                        &mut keep_in_memory,
                        &mut plan.stats,
                    ));
                }
            }
            plan.tests.sort_by_key(|test| test.roster_index);
            plan.notes = notes;
        }
        if execution == TestExecution::Compare && plan.tests.is_empty() {
            plan.notes.insert(
                0,
                format!("0 registered test comparisons (target `{target}`)"),
            );
        }
        Ok(plan)
    }
}

impl RegisteredTestPlan {
    pub fn take_typing_checkpoint(&mut self) -> Option<source_compiler::RetainedProductTyping> {
        self.typing_checkpoint.take()
    }

    /// Describe the same admitted products that execution will consume.
    pub fn rows(&self) -> impl Iterator<Item = String> + '_ {
        self.tests
            .iter()
            .map(plan::PlannedTest::describe)
            .chain(self.notes.iter().map(|note| format!("test plan: {note}")))
    }

    /// Each test starts with a fresh meter, even when it shares a loaded program.
    pub fn with_psi_work_budget(mut self, budget: Option<std::num::NonZeroU64>) -> Self {
        self.psi_work_budget = budget;
        self
    }

    pub fn execute(mut self) -> Result<Vec<String>, Vec<Diagnostic>> {
        self.typing_checkpoint = None;
        let total = self.tests.len();
        let mut diagnostics_by_roster_index: Vec<Vec<Diagnostic>> =
            (0..total).map(|_| Vec::new()).collect();
        let mut grouped: Vec<(Option<usize>, Vec<plan::PlannedTest>)> = Vec::new();
        let mut cohort_bucket_indices: Vec<Option<usize>> = Vec::new();
        for test in self.tests {
            if let Some(cohort_id) = test.cohort_id {
                if cohort_id >= cohort_bucket_indices.len() {
                    cohort_bucket_indices.resize(cohort_id + 1, None);
                }
                if let Some(bucket_index) = cohort_bucket_indices[cohort_id] {
                    grouped[bucket_index].1.push(test);
                } else {
                    let bucket_index = grouped.len();
                    cohort_bucket_indices[cohort_id] = Some(bucket_index);
                    grouped.push((Some(cohort_id), vec![test]));
                }
            } else {
                grouped.push((None, vec![test]));
            }
        }
        for (cohort_id, bucket) in grouped {
            let mut reloaded_shared = None;
            let preloaded = if cohort_id.is_some() {
                bucket
                    .first()
                    .and_then(plan::PlannedTest::shared_loaded_psi)
                    .cloned()
            } else {
                None
            };
            let shared_loaded = if let Some(loaded) = preloaded {
                Some(loaded)
            } else if cohort_id.is_some() {
                reloaded_shared = bucket
                    .first()
                    .and_then(plan::PlannedTest::shared_spilled_psi)
                    .map(|spilled| {
                        let t_reload = Instant::now();
                        let loaded = spilled.reload();
                        self.stats.psi_reload += t_reload.elapsed();
                        loaded
                    });
                None
            } else {
                None
            };
            let execution_start = Instant::now();
            let shared_ref = shared_loaded.as_deref().or(reloaded_shared.as_ref());
            let prepared_host = if cohort_id.is_some()
                && let Some(Ok(program)) = shared_ref
                && let Some(first) = bucket.first()
                && let Some(entry_id) = first.shared_cohort_entry()
                && let Some(layouts_arc) = first.shared_psi_layouts()
                && let Ok(layouts) = layouts_arc.as_ref()
            {
                psi::prepare_cohort_host(program, layouts.as_ref(), first.target(), entry_id).ok()
            } else {
                None
            };
            let cohort_session = prepared_host.as_ref().map(|host| {
                let session = host.session();
                session.warm();
                session
            });
            let interpreter = psi::TestInterpreter {
                shared_loaded: shared_ref,
                cohort_session: cohort_session.as_ref(),
                work_budget: self
                    .psi_work_budget
                    .map_or(TEST_PSI_WORK_ALLOWANCE, std::num::NonZeroU64::get),
            };
            let workers = cohort_worker_count(bucket.len());
            if workers > 1 {
                let queue = std::sync::Mutex::new(bucket.into_iter());
                // Keep workers (and their empty scratch buffers) alive across
                // cohorts on the invocation budget. Embedded callers may have
                // no budget, in which case supply the same worker count here.
                let run_workers = || {
                    use worker_budget::prelude::*;
                    (0..workers)
                        .into_par_iter()
                        .map(|_| {
                            let mut results = Vec::new();
                            loop {
                                let next = queue.lock().expect("cohort test queue").next();
                                let Some(test) = next else { break };
                                let roster_index = test.roster_index;
                                let (rows, psi_duration, native_duration) =
                                    test.execute(interpreter);
                                results.push((roster_index, rows, psi_duration, native_duration));
                            }
                            results
                        })
                        .collect::<Vec<_>>()
                };
                let worker_results = if worker_budget::on_budget_worker() {
                    run_workers()
                } else {
                    worker_budget::ExecutionBudget::with_workers(workers)
                        .expect("cohort test workers")
                        .run(run_workers)
                };
                let cohort_results = worker_results.into_iter().flatten();
                for (roster_index, rows, psi_duration, native_duration) in cohort_results {
                    diagnostics_by_roster_index[roster_index] = rows;
                    self.stats.psi_exec += psi_duration;
                    self.stats.native_exec += native_duration;
                }
            } else {
                for test in bucket {
                    let roster_index = test.roster_index;
                    let (rows, psi_duration, native_duration) = test.execute(interpreter);
                    diagnostics_by_roster_index[roster_index] = rows;
                    self.stats.psi_exec += psi_duration;
                    self.stats.native_exec += native_duration;
                }
            }
            self.stats.exec_wall += execution_start.elapsed();
            drop(cohort_session);
            drop(prepared_host);
            drop(shared_loaded);
            drop(reloaded_shared);
        }
        self.stats.report_if_enabled(&self.target_name);
        let mut roster: Vec<_> = diagnostics_by_roster_index.into_iter().flatten().collect();
        roster.extend(self.notes.into_iter().map(Diagnostic::note));
        if roster.iter().any(Diagnostic::is_error) {
            for row in &mut roster {
                row.build_context =
                    Some(diagnostics::BuildDiagnosticContext::RunningRegisteredTests);
            }
            Err(roster)
        } else {
            Ok(roster.into_iter().map(|row| row.message).collect())
        }
    }
}

fn format_syntax_type_ref_leaf(
    syntax: &syntax_trees::SyntaxTrees,
    handle: syntax_trees::types::TypeReferenceHandle,
) -> Option<String> {
    if !handle.is_valid() {
        return None;
    }
    match syntax.type_references.type_reference(handle) {
        syntax_trees::types::TypeReferenceNode::Named(ident) => {
            let raw = ident.as_str(syntax);
            Some(raw.rsplit("::").next().unwrap_or(raw).to_owned())
        }
        syntax_trees::types::TypeReferenceNode::Generic {
            base_name,
            arguments,
            ..
        } => {
            let raw = base_name.as_str(syntax);
            let leaf = raw.rsplit("::").next().unwrap_or(raw);
            let args: Vec<String> = syntax
                .type_references
                .type_reference_handles(*arguments)
                .iter()
                .filter_map(|&arg| format_syntax_type_ref_leaf(syntax, arg))
                .collect();
            if args.is_empty() {
                Some(leaf.to_owned())
            } else {
                Some(format!("{leaf}<{}>", args.join(", ")))
            }
        }
        syntax_trees::types::TypeReferenceNode::Reference { .. }
        | syntax_trees::types::TypeReferenceNode::Constrained { .. }
        | syntax_trees::types::TypeReferenceNode::FixedArray { .. }
        | syntax_trees::types::TypeReferenceNode::Slice { .. }
        | syntax_trees::types::TypeReferenceNode::StaticSelection(_)
        | syntax_trees::types::TypeReferenceNode::ConstructorCarrier(_)
        | syntax_trees::types::TypeReferenceNode::Callable { .. }
        | syntax_trees::types::TypeReferenceNode::ConstExpression(_)
        | syntax_trees::types::TypeReferenceNode::SomeOpening(_)
        | syntax_trees::types::TypeReferenceNode::Unit => None,
    }
}

// The companion separates the applied trait and its member. Keep the
// argument list complete: dropping an unknown argument can select a
// different satisfaction edge.
fn group_argument(
    graph: &ProductStaticOperandGraph,
    operand: &ProductStaticOperand,
    depth: usize,
) -> Option<String> {
    if depth > graph.operands.len() || operand.projection.is_some() || operand.integer.is_some() {
        return None;
    }
    let raw = if let Some(name) = graph.names.span_or_empty(operand.path).last() {
        &name.text
    } else if operand.structural_type.is_valid()
        && let ProductOperandType::Named(handle) = graph.types.get(operand.structural_type)
    {
        &graph.names.get(*handle).text
    } else {
        return None;
    };
    let leaf = raw.rsplit("::").next()?;
    if !operand.application.is_valid() {
        return Some(leaf.to_owned());
    }
    let app = graph.applications.get(operand.application);
    if app.member.is_valid() || !app.lifetimes.is_empty() {
        return None;
    }
    let args = graph
        .static_arguments
        .span_or_empty(app.arguments)
        .iter()
        .map(|&id| group_argument(graph, graph.operands.get(id), depth + 1))
        .collect::<Option<Vec<_>>>()?;
    Some(format!("{leaf}<{}>", args.join(", ")))
}

fn split_test_group_path<'a>(
    raw: &'a str,
    graph: Option<&'a ProductStaticOperandGraph>,
) -> Option<(Option<&'a str>, &'a str, Vec<String>, &'a str)> {
    let (qualifier, rest) = if let Some(stripped) = raw.strip_prefix('|')
        && let Some((alias, tail)) = stripped.split_once("|::")
    {
        (Some(alias), tail)
    } else {
        (None, raw)
    };
    if let Some(graph) = graph {
        if !graph.root.is_valid() {
            return None;
        }
        let root = graph.operands.get(graph.root);
        if !root.application.is_valid() {
            return None;
        }
        let app = graph.applications.get(root.application);
        if !app.member.is_valid() || !app.lifetimes.is_empty() {
            return None;
        }
        let member = graph.operands.get(app.member);
        let [method] = graph.names.span_or_empty(member.path) else {
            return None;
        };
        if member.application.is_valid() || method.text.is_empty() {
            return None;
        }
        let args = graph
            .static_arguments
            .span_or_empty(app.arguments)
            .iter()
            .map(|&id| group_argument(graph, graph.operands.get(id), 0))
            .collect::<Option<Vec<_>>>()?;
        return Some((qualifier, rest.rsplit("::").next()?, args, &method.text));
    }
    let (trait_part, method_name) = rest.rsplit_once("::")?;
    let (trait_head, inline_args) = if let Some((head, tail)) = trait_part.split_once('<')
        && let Some(inner) = tail.strip_suffix('>')
    {
        let args = inner
            .split(',')
            .map(str::trim)
            .filter(|part| !part.is_empty())
            .map(|part| part.rsplit("::").next().unwrap_or(part).to_owned())
            .collect();
        (head, args)
    } else {
        (trait_part, Vec::new())
    };
    let trait_name = trait_head.rsplit("::").next().unwrap_or(trait_head);
    (!trait_name.is_empty() && !method_name.is_empty()).then_some((
        qualifier,
        trait_name,
        inline_args,
        method_name,
    ))
}

fn validate_test_selection(
    selection: &TestSelection,
    group_names: &[String],
    configs: &[&TestGroupConfiguration],
) -> Result<(), Vec<Diagnostic>> {
    if selection.is_empty() {
        return Ok(());
    }
    let mut available_names: Vec<&str> = group_names.iter().map(String::as_str).collect();
    available_names.sort_unstable();
    available_names.dedup();
    let mut available_tags: Vec<&str> = configs
        .iter()
        .flat_map(|config| config.tags.iter().map(String::as_str))
        .collect();
    available_tags.sort_unstable();
    available_tags.dedup();
    let mut refusals = Vec::new();
    for (flag, kind, requested, available) in [
        ("--group", "group", &selection.groups, &available_names),
        ("--tag", "tag", &selection.tags, &available_tags),
        (
            "--exclude-tag",
            "tag",
            &selection.excluded_tags,
            &available_tags,
        ),
    ] {
        for name in requested {
            if available.binary_search(&name.as_str()).is_err() {
                let list = if available.is_empty() {
                    "(none)".to_owned()
                } else {
                    available
                        .iter()
                        .map(|entry| format!("`{entry}`"))
                        .collect::<Vec<_>>()
                        .join(", ")
                };
                refusals.push(
                    Diagnostic::error(format!(
                        "unknown test {kind} `{name}` for {flag}; available {kind}s: {list}"
                    ))
                    .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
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

fn selection_includes_group(selection: &TestSelection, group_name: &str, tags: &[String]) -> bool {
    (selection.groups.is_empty() || selection.groups.iter().any(|group| group == group_name))
        && (selection.tags.is_empty() || selection.tags.iter().any(|tag| tags.contains(tag)))
        && !selection.excluded_tags.iter().any(|tag| tags.contains(tag))
}

fn engines_for_profile(
    configured: &[source_compiler::registered_tests::TestTargetEngines],
    profile: TargetProfile,
) -> TestEngineSelection {
    let target_name = profile.target_name();
    configured
        .iter()
        .rev()
        .find(|entry| entry.target.canonical_name() == target_name)
        .map(|entry| entry.selection)
        .unwrap_or_default()
}

fn discover_registered_test_roots(
    stage: &ProductStage<'_>,
    profile: TargetProfile,
    disabled: bool,
    selection: &TestSelection,
) -> Result<Option<(Vec<plan::PlannedTestRoot>, Vec<String>)>, Vec<Diagnostic>> {
    let configuration = &stage.product.evaluated().configuration;
    // Only executed registrations carry the settings lent to this Build.
    let mut registrations = configuration
        .product_selection_requests
        .iter()
        .filter(|event| event.request.operation == BuildOperation::TestGroupRegistration)
        .peekable();
    if registrations.peek().is_none() {
        return Ok(None);
    }
    struct ParsedTestGroup<'a> {
        operand_span: source_text::SourceSpan,
        qualifier: Option<String>,
        trait_name: String,
        trait_args: Vec<String>,
        method_name: String,
        group_name: String,
        adapter: Option<plan::PlannedTestAdapter>,
        config: &'a TestGroupConfiguration,
    }
    let mut parsed_groups = Vec::new();
    let mut group_names = Vec::new();
    let mut group_configs = Vec::new();
    for event in registrations {
        let Some(operand) = event.request.operands.first() else {
            return Err(vec![
                Diagnostic::error("registered test group is missing its trait requirement operand")
                    .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid)
                    .with_source_span(event.request.source_span),
            ]);
        };
        let Some(config) = event.test_group.as_ref() else {
            return Err(vec![
                Diagnostic::error("registered test group is missing its evaluated settings")
                    .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid)
                    .with_source_span(event.request.source_span),
            ]);
        };
        let Some((qualifier, trait_name, trait_args, method_name)) =
            split_test_group_path(&operand.path, operand.application.as_deref())
        else {
            return Err(vec![
                Diagnostic::error(format!(
                    "registered test group `{}` must name a trait machine requirement `Trait::method`",
                    operand.path
                ))
                .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid)
                .with_source_span(operand.source_span),
            ]);
        };
        let adapter = event
            .request
            .operands
            .get(1)
            .map(|adapter_op| plan::PlannedTestAdapter {
                path: adapter_op.path.clone(),
                source_span: adapter_op.source_span,
            });
        let group_name = if trait_args.is_empty() {
            format!("{trait_name}::{method_name}")
        } else {
            format!("{trait_name}<{}>::{method_name}", trait_args.join(", "))
        };
        group_names.push(group_name.clone());
        group_configs.push(config);
        parsed_groups.push(ParsedTestGroup {
            operand_span: operand.source_span,
            qualifier: qualifier.map(str::to_owned),
            trait_name: trait_name.to_owned(),
            trait_args,
            method_name: method_name.to_owned(),
            group_name,
            adapter,
            config,
        });
    }

    validate_test_selection(selection, &group_names, &group_configs)?;

    // Disabling execution still leaves a catalog for CLI validation. Stop
    // before preparing Product source or discovering any executable roots.
    if disabled {
        return Ok(Some((
            Vec::new(),
            vec![format!(
                "registered tests disabled by Build (target `{}`)",
                profile.target_name()
            )],
        )));
    }

    let stage_source = stage.source();
    let mut timings = source_compiler::CompileTimings::default();
    let request = source_compiler::SideTablePipelineRequest::from_stage_source(
        &stage_source,
        None,
        &mut timings,
    )?;
    let syntax = &request.resolution.syntax;
    let files = request
        .resolution
        .sources
        .as_deref()
        .unwrap_or(&stage_source.parsed.files);
    let bindings = &request.resolution.top_level_bindings;
    let mut roots = Vec::new();
    let mut notes = Vec::new();
    let mut unrunnable_diagnostics: Vec<(String, usize, usize, Diagnostic)> = Vec::new();
    let subject = stage_source.product.subject;
    let mut registered = std::collections::HashSet::new();
    for parsed in &parsed_groups {
        let target_source = parsed.qualifier.as_deref().and_then(|alias| {
            let owner_source = files
                .get(parsed.operand_span.source_id)
                .and_then(|file| files.rejoined_source_id(file))
                .unwrap_or(parsed.operand_span.source_id);
            bindings
                .iter()
                .find_map(|binding| {
                    if binding.reference_source() != owner_source {
                        return None;
                    }
                    let (bound_alias, target) = binding.file_alias_target()?;
                    (bound_alias == alias).then_some(target)
                })
                .or_else(|| {
                    let mut targets = bindings.iter().filter_map(|binding| {
                        let (bound_alias, target) = binding.file_alias_target()?;
                        (bound_alias == alias).then_some(target)
                    });
                    let target = targets.next()?;
                    targets.all(|other| other == target).then_some(target)
                })
        });

        // A registration exists even if a filter or its final settings leave
        // it out of this run. Compare the requirement application, excluding
        // the adapter and settings. Aliases of one file share its identity.
        let unresolved = parsed
            .qualifier
            .as_deref()
            .filter(|_| target_source.is_none());
        if !registered.insert((
            target_source,
            unresolved,
            &parsed.trait_name,
            &parsed.trait_args,
            &parsed.method_name,
        )) {
            return Err(vec![
                Diagnostic::error("test group registration repeats the same requirement")
                    .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid)
                    .with_source_span(parsed.operand_span),
            ]);
        }

        if let Some(adapter) = &parsed.adapter {
            let (adapter_qualifier, adapter_leaf) = if let Some(stripped) =
                adapter.path.strip_prefix('|')
                && let Some((alias, tail)) = stripped.split_once("|::")
            {
                (Some(alias), tail)
            } else {
                (None, adapter.path.as_str())
            };
            let adapter_target_source = adapter_qualifier.and_then(|alias| {
                let owner_source = files
                    .get(adapter.source_span.source_id)
                    .and_then(|file| files.rejoined_source_id(file))
                    .unwrap_or(adapter.source_span.source_id);
                bindings
                    .iter()
                    .find_map(|binding| {
                        if binding.reference_source() != owner_source {
                            return None;
                        }
                        let (bound_alias, target) = binding.file_alias_target()?;
                        (bound_alias == alias).then_some(target)
                    })
                    .or_else(|| {
                        let mut targets = bindings.iter().filter_map(|binding| {
                            let (bound_alias, target) = binding.file_alias_target()?;
                            (bound_alias == alias).then_some(target)
                        });
                        let target = targets.next()?;
                        targets.all(|other| other == target).then_some(target)
                    })
            });
            let adapter_owner_pkg = files
                .get(adapter.source_span.source_id)
                .and_then(|file| file.package_identity)
                .or(subject);
            let adapter_matches = syntax
                .root_item_handles()
                .iter()
                .filter(|&&handle| {
                    let syntax_trees::item::Item::Machine(machine) = syntax.root_item(handle)
                    else {
                        return false;
                    };
                    if machine.bodyless
                        || machine.attached_data.is_some()
                        || machine.name.as_str(syntax) != adapter_leaf
                    {
                        return false;
                    }
                    let span = machine.name.source_span();
                    let Some(file) = files.get(span.source_id) else {
                        return false;
                    };
                    if !files.source_is_selected(span.source_id)
                        || file.dependency_scope != source_provenance::DependencyScope::Product
                    {
                        return false;
                    }
                    if let Some(required_source) = adapter_target_source {
                        return span.source_id == required_source;
                    }
                    if adapter_qualifier.is_some() {
                        return false;
                    }
                    if let Some(owner) = adapter_owner_pkg
                        && file.package_identity != Some(owner)
                        && !machine.is_public
                    {
                        return false;
                    }
                    true
                })
                .count();
            if adapter_matches != 1 {
                return Err(vec![
                    Diagnostic::error(format!(
                        "test group operand `{}` must name one visible adapter machine with a body",
                        adapter.path
                    ))
                    .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid)
                    .with_source_span(adapter.source_span),
                ]);
            }
        }

        if parsed.config.disabled {
            notes.push(format!(
                "test group `{}` (target `{}`): disabled",
                parsed.group_name,
                profile.target_name()
            ));
            continue;
        }
        if !selection_includes_group(selection, &parsed.group_name, &parsed.config.tags) {
            continue;
        }
        let mut group_roots = Vec::new();
        let mut group_unrunnable: Vec<(String, usize, usize, Diagnostic)> = Vec::new();
        for &handle in syntax.root_item_handles() {
            let syntax_trees::item::Item::Machine(machine) = syntax.root_item(handle) else {
                continue;
            };
            if machine.bodyless || machine.attached_data.is_some() {
                continue;
            }
            let machine_span = machine.name.source_span();
            let Some(file) = files.get(machine_span.source_id) else {
                continue;
            };
            if !files.source_is_selected(machine_span.source_id)
                || file.dependency_scope != source_provenance::DependencyScope::Product
            {
                continue;
            }
            if let Some(pkg) = subject
                && file.package_identity != Some(pkg)
            {
                continue;
            }
            let matches_requirement = syntax
                .items
                .satisfies_clauses(machine.satisfies)
                .iter()
                .any(|clause| {
                    let clause_trait = clause.trait_name.as_str(syntax);
                    let clause_trait_leaf =
                        clause_trait.rsplit("::").next().unwrap_or(clause_trait);
                    let clause_req = clause.requirement.as_ref().map(|req| req.as_str(syntax));
                    if clause_trait_leaf != parsed.trait_name.as_str()
                        || clause_req != Some(parsed.method_name.as_str())
                    {
                        return false;
                    }
                    let clause_args: Vec<String> = syntax
                        .type_references
                        .type_reference_handles(clause.arguments)
                        .iter()
                        .filter_map(|&arg| format_syntax_type_ref_leaf(syntax, arg))
                        .collect();
                    if clause_args != parsed.trait_args {
                        return false;
                    }
                    let Some(required_source) = target_source else {
                        return true;
                    };
                    if machine_span.source_id == required_source {
                        return true;
                    }
                    if let Some(stripped) = clause_trait.strip_prefix('|')
                        && let Some((clause_alias, _)) = stripped.split_once("|::")
                    {
                        return bindings.iter().any(|binding| {
                            binding.reference_source() == machine_span.source_id
                                && binding.file_alias_target()
                                    == Some((clause_alias, required_source))
                        });
                    }
                    true
                });
            if !matches_requirement {
                continue;
            }
            let machine_name = machine.name.as_str(syntax).to_owned();
            if machine.type_parameters.count() != 0 {
                let mut diag = Diagnostic::error(format!(
                    "test `{machine_name}` in group `{}` is not runnable: generic machine requires a concrete wrapper",
                    parsed.group_name
                ))
                .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid)
                .with_source_span(machine_span);
                diag.build_context =
                    Some(diagnostics::BuildDiagnosticContext::RunningRegisteredTests);
                group_unrunnable.push((
                    machine_name,
                    machine_span.source_id.0,
                    machine_span.span.start,
                    diag,
                ));
                continue;
            }
            if parsed.adapter.is_none()
                && let Some(&entry_handle) = syntax.items.state_handles(machine.states).first()
            {
                let param_count = syntax.items.state(entry_handle).parameters.count();
                if param_count != 0 {
                    let mut diag = Diagnostic::error(format!(
                        "test `{machine_name}` in group `{}` is not runnable: hosted `ProgramEntry` exposes no arrival parameters, but `{machine_name}` declares {param_count} visible parameters",
                        parsed.group_name
                    ))
                    .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid)
                    .with_source_span(machine_span);
                    diag.build_context =
                        Some(diagnostics::BuildDiagnosticContext::RunningRegisteredTests);
                    group_unrunnable.push((
                        machine_name,
                        machine_span.source_id.0,
                        machine_span.span.start,
                        diag,
                    ));
                    continue;
                }
            }
            group_roots.push(plan::PlannedTestRoot {
                group: parsed.group_name.clone(),
                tags: parsed.config.tags.clone(),
                name: machine_name,
                declaration: source_admission::RetainedDeclaration::from_source_occurrence(
                    file.clone(),
                    machine_span.span,
                    symbols::SymbolKind::Machine,
                ),
                adapter: parsed.adapter.clone(),
                inputs: parsed.config.inputs.clone(),
                expected: parsed.config.expected.clone(),
                engines: engines_for_profile(&parsed.config.engines, profile),
                providers: parsed.config.providers.clone(),
            });
        }
        group_roots.sort_by(|left, right| {
            (
                left.declaration.source().source_id.0,
                left.declaration.span().start,
                left.name.as_str(),
            )
                .cmp(&(
                    right.declaration.source().source_id.0,
                    right.declaration.span().start,
                    right.name.as_str(),
                ))
        });
        group_unrunnable.sort_by(|left, right| {
            (left.0.as_str(), left.1, left.2).cmp(&(right.0.as_str(), right.1, right.2))
        });
        unrunnable_diagnostics.extend(group_unrunnable);
        if group_roots.is_empty() && unrunnable_diagnostics.is_empty() {
            notes.push(format!(
                "test group `{}` matched 0 tests",
                parsed.group_name
            ));
        }
        roots.extend(group_roots);
    }
    if !unrunnable_diagnostics.is_empty() {
        return Err(unrunnable_diagnostics
            .into_iter()
            .map(|(_, _, _, diag)| diag)
            .collect());
    }
    Ok(Some((roots, notes)))
}

fn cohort_worker_count(bucket_len: usize) -> usize {
    if worker_budget::on_budget_worker() {
        worker_budget::current_workers()
    } else {
        std::thread::available_parallelism().map_or(1, usize::from)
    }
    .min(16)
    .min(bucket_len)
    .max(1)
}

fn run_test(
    product: plan::PreparedProduct,
    interpreter: psi::TestInterpreter<'_, '_, '_>,
    engines: &plan::Engines,
    inputs: &TestInvocationInputs,
    expected: &TestExpectations,
    profile: TargetProfile,
    execution: TestExecution,
) -> (Result<String, String>, Duration, Duration) {
    let t_psi = Instant::now();
    let interpreted = engines
        .psi
        .run(|| psi::execute(product.psi, interpreter, profile, inputs, expected));
    let psi_duration = t_psi.elapsed();
    let t_native = Instant::now();
    let native = engines.native.map(|destination| {
        destination.run(|| native::execute(product.native, inputs, expected, profile))
    });
    let native_duration = t_native.elapsed();
    (
        result::assess(interpreted, native, execution, expected),
        psi_duration,
        native_duration,
    )
}

/// Every hosted target receives a fresh finite input pipe, starting at EOF when
/// the Build supplies no stdin bytes. Each invocation owns its own read cursor.
fn standard_input(inputs: &TestInvocationInputs, target: TargetProfile) -> Option<&[u8]> {
    inputs.stdin.as_deref().or_else(|| {
        matches!(
            target,
            TargetProfile::LinuxX64
                | TargetProfile::LinuxArm64
                | TargetProfile::MacosArm64
                | TargetProfile::MacosX64
                | TargetProfile::WindowsX64
                | TargetProfile::WindowsArm64
                | TargetProfile::Wasm32Wasi
                | TargetProfile::Wasm64Wasi
                | TargetProfile::Wasm32WasiP2
        )
        .then_some(&[])
    })
}

/// One standalone registered test discovered and sealed into portable Psi
/// directly through the additive side-table pipeline (`Stages 02 -> 07`, zero
/// legacy `TypedTrees`).
#[cfg(test)]
#[derive(Clone)]
pub struct SideTableRegisteredTest {
    pub discovered: SideTableDiscoveredTest,
    pub artifact: source_compiler::PublishedPsi,
}

/// Discovers concrete zero-parameter top-level test machines from `source` via
/// [`discover_stage_tests_via_side_tables`] and seals each discovered test into
/// a portable `PublishedPsi` artifact via [`publish_discovered_test_via_side_tables`]
/// without constructing legacy `TypedTrees`.
#[cfg(test)]
pub fn discover_and_publish_side_table_tests(
    source: &compiler::StageSource<'_>,
    name_prefix: Option<&str>,
    timings: &mut source_compiler::CompileTimings,
) -> Result<Vec<SideTableRegisteredTest>, Vec<Diagnostic>> {
    let discovered = discover_stage_tests_via_side_tables(source, name_prefix, timings)?;
    let mut published = Vec::with_capacity(discovered.len());
    for entry in discovered {
        let request = source_compiler::SideTablePipelineRequest::from_stage_source(
            source,
            Some(&entry.name),
            timings,
        )?;
        let artifact = if request.resolution.top_level_bindings.is_empty() {
            publish_discovered_test_via_side_tables(
                request.resolution.syntax,
                request.resolution.sources,
                &entry.name,
                timings,
            )?
        } else {
            let produced = source_compiler::publish_syntax_via_side_tables_with_timings(
                request,
                terminal_codec::TerminalPublication::Portable,
                timings,
            )?;
            let sealed = produced.into_portable_publication().map_err(|error| {
                vec![
                    Diagnostic::error(format!(
                        "side-table multi-file test publication seal failed: {error:?}"
                    ))
                    .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
                ]
            })?;
            std::sync::Arc::new(sealed)
        };
        published.push(SideTableRegisteredTest {
            discovered: entry,
            artifact,
        });
    }
    Ok(published)
}

#[cfg(test)]
mod tests {
    use super::{
        TargetProfile, cohort_worker_count, discover_and_publish_side_table_tests, observation,
        plan, psi,
    };
    use std::path::PathBuf;
    use std::sync::Arc;

    fn standalone_stage_source(source_text: &str) -> compiler::StageSource<'static> {
        let mut files = source_compiler::representations::source_inputs::SourceMap::default();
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
            source_compiler::ParsedStageSources::parse(Arc::new(files), vec![root_id], Vec::new())
                .expect("parse standalone test fixture");
        compiler::StageSource {
            parsed: Box::new(parsed),
            product: source_compiler::compile_product::ProductSourceInputs {
                reach_policy: Default::default(),
                build_accounting: None,
                declaration_scope: None,
                build_host: semantic_vocabulary::source_selections::ProductTarget::LinuxX86_64,
                targets: &[],
                realization_targets: &[],
                calling_targets: &[],
                subject: None,
                root_binding_requests: &[],
                policy: Default::default(),
                default_provider_selections: &[],
                native_bindings: Default::default(),
                optimizations: Default::default(),
                proof_index_expansion_terms: 0,
                automatic_discharge: source_compiler::AutomaticDischargeMode::Default,
            },
        }
    }

    #[test]
    fn cohort_worker_count_respects_active_worker_budget() {
        let budget = worker_budget::ExecutionBudget::with_workers(2).unwrap();
        let (many, one) = budget.run(|| (cohort_worker_count(259), cohort_worker_count(1)));
        assert_eq!(many, 2);
        assert_eq!(one, 1);
    }

    #[test]
    fn side_table_registered_test_discovery_and_psi_publication_runs_without_typed_trees() {
        let source_text = "\
machine helper(value: u64) -> u64 reaches none {
    value +% 1
}

machine test_alpha() reaches none {
    let answer: u64 = helper(41);
    let _check: bool = answer == 42;
}

machine test_beta() reaches none {
    let answer: u64 = helper(99);
    let _check: bool = answer == 100;
}

machine test_parameterized(input: u64) -> u64 reaches none {
    helper(input)
}
";
        let source = standalone_stage_source(source_text);
        let mut timings = source_compiler::CompileTimings::default();
        let published = discover_and_publish_side_table_tests(&source, Some("test_"), &mut timings)
            .expect("discover and publish registered tests via side tables");
        let names: Vec<&str> = published
            .iter()
            .map(|item| item.discovered.name.as_str())
            .collect();
        assert_eq!(names, vec!["test_alpha", "test_beta"]);

        let profile = TargetProfile::host_if_supported().unwrap_or(TargetProfile::LinuxX64);
        for item in published {
            assert!(item.artifact.semantic_bytes().starts_with(b"PSITERM\0"));
            let module = item.artifact.view().module();
            assert!(module.entry.is_some());
            assert!(module.interfaces.boundary_machines.is_empty());
            assert!(module.interfaces.provider_selections.is_empty());
            assert!(module.interfaces.external_providers.is_empty());

            let run = psi::execute_side_table_artifact(
                &item.artifact,
                profile,
                super::TEST_PSI_WORK_ALLOWANCE,
            )
            .expect("execute side-table registered test in Psi interpreter");
            assert!(matches!(
                run.termination,
                observation::TestTermination::Psi(observation::PsiTermination::Returned)
            ));
            assert!(run.stdout.is_empty());
            assert!(run.stderr.is_empty());
        }

        // Negative twin: an unproved test postcondition must fail closed during side-table publication.
        let bad_source = standalone_stage_source(
            "\
machine test_unproved() -> u64
    ensures result == 100
    reaches none
{
    42
}
",
        );
        let refusal = discover_and_publish_side_table_tests(
            &bad_source,
            Some("test_"),
            &mut source_compiler::CompileTimings::default(),
        );
        assert!(
            refusal.is_err(),
            "unproved test postcondition must fail closed via side tables"
        );
    }

    #[test]
    fn side_table_multifile_and_bundled_library_registered_tests_compile_and_execute() {
        let mut files = source_compiler::representations::source_inputs::SourceMap::default();
        let helper_id = files
            .add_with_metadata(
                PathBuf::from("helper.omg"),
                "public machine add_one(value: u64) -> u64 reaches none {\n    value +% 1\n}\n"
                    .to_owned(),
                PathBuf::from("."),
                None,
                source_admission::SourceOrigin::User,
            )
            .source_id;
        let bundled_id = files
            .add_with_metadata(
                PathBuf::from("math/double.omg"),
                "public machine double_u64(value: u64) -> u64 reaches none {\n    value +% value\n}\n"
                    .to_owned(),
                PathBuf::from("math"),
                None,
                source_admission::SourceOrigin::Toolchain,
            )
            .source_id;
        let root_id = files
            .add_with_metadata(
                PathBuf::from("tests.omg"),
                "\
use helper.omg;
use {omega}/math/double.omg;

machine test_multifile_and_library() reaches none {
    let stepped: u64 = |helper|::add_one(20);
    let doubled: u64 = |double|::double_u64(stepped);
    let _check: bool = doubled == 42;
}
"
                .to_owned(),
                PathBuf::from("."),
                None,
                source_admission::SourceOrigin::User,
            )
            .source_id;
        let parsed = source_compiler::ParsedStageSources::parse(
            Arc::new(files),
            vec![root_id, helper_id, bundled_id],
            vec![
                source_compiler::representations::source_symbols::SourceScopedTopLevelBinding::file_import(
                    root_id, helper_id, "helper",
                ),
                source_compiler::representations::source_symbols::SourceScopedTopLevelBinding::file_import(
                    root_id, bundled_id, "double",
                ),
            ],
        )
        .expect("parse multi-file and bundled-library test fixture");
        let source = compiler::StageSource {
            parsed: Box::new(parsed),
            product: source_compiler::compile_product::ProductSourceInputs {
                reach_policy: Default::default(),
                build_accounting: None,
                declaration_scope: None,
                build_host: semantic_vocabulary::source_selections::ProductTarget::LinuxX86_64,
                targets: &[],
                realization_targets: &[],
                calling_targets: &[],
                subject: None,
                root_binding_requests: &[],
                policy: Default::default(),
                default_provider_selections: &[],
                native_bindings: Default::default(),
                optimizations: Default::default(),
                proof_index_expansion_terms: 0,
                automatic_discharge: source_compiler::AutomaticDischargeMode::Default,
            },
        };

        let mut timings = source_compiler::CompileTimings::default();
        let published = discover_and_publish_side_table_tests(&source, Some("test_"), &mut timings)
            .expect("discover and publish multi-file + bundled-library tests via side tables");
        let names: Vec<&str> = published
            .iter()
            .map(|item| item.discovered.name.as_str())
            .collect();
        assert_eq!(names, vec!["test_multifile_and_library"]);

        let profile = TargetProfile::host_if_supported().unwrap_or(TargetProfile::LinuxX64);
        let run = psi::execute_side_table_artifact(
            &published[0].artifact,
            profile,
            super::TEST_PSI_WORK_ALLOWANCE,
        )
        .expect("execute multi-file + bundled-library side-table test in Psi");
        assert!(matches!(
            run.termination,
            observation::TestTermination::Psi(observation::PsiTermination::Returned)
        ));

        let compiled = source_compiler::SideTablePipelineRequest::compile_stage_product(
            &source,
            None,
            None,
            &mut source_compiler::CompileTimings::default(),
        )
        .expect("compile multi-file + bundled-library test via compile_stage_product");
        assert!(compiled.psi.semantic_bytes().starts_with(b"PSITERM\0"));
        assert!(
            compiled
                .psi
                .view()
                .module()
                .interfaces
                .external_providers
                .is_empty()
        );
        assert!(!plan::side_table_test_product_ready(&compiled, profile));
    }

    #[test]
    fn split_test_group_path_parses_qualified_and_parameterized_requirements() {
        assert_eq!(
            super::split_test_group_path("|app|::Checks::modify", None),
            Some((Some("app"), "Checks", Vec::new(), "modify"))
        );
        assert_eq!(
            super::split_test_group_path("|app|::Checks<Primary>::modify", None),
            Some((Some("app"), "Checks", vec!["Primary".to_owned()], "modify"))
        );
        assert_eq!(
            super::split_test_group_path("Suite::run", None),
            Some((None, "Suite", Vec::new(), "run"))
        );
        assert_eq!(super::split_test_group_path("no_method", None), None);
    }
}
