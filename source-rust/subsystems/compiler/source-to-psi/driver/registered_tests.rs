//! Each registered satisfier receives its own checked ProgramEntry root.
//! The application and every test start from the same captured source.
use crate::compile_product::ProductSourceInputs;
#[cfg(feature = "legacy-typed-trees")]
use crate::compile_product::{CohortTestBinding, ProductRoots};
use crate::driver::published_target;
use crate::source_state::{
    TypedTrees, machine::resolve_satisfied_declaration, trait_definition::AppliedTraitScope,
};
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
    pub(super) fn registration<'a>(
        &self,
        typed: &TypedTrees,
        groups: &'a [TestGroupRegistration],
    ) -> Result<&'a TestGroupRegistration, Vec<Diagnostic>> {
        let registration = groups
            .iter()
            .find(|group| group.origin == self.registration)
            .ok_or_else(|| {
                vec![
                    Diagnostic::error("registered test lost its Build selection")
                        .with_refusal_kind(DriverRefusalKind::RegisteredTestInvalid),
                ]
            })?;
        source_symbols::rejoin_declaration(
            &self.group_declaration,
            &typed.symbols,
            [registration.requirement],
        )
        .map_err(|why| {
            vec![Diagnostic::error(why).with_refusal_kind(DriverRefusalKind::RegisteredTestInvalid)]
        })?;
        Ok(registration)
    }

    #[cfg(feature = "legacy-typed-trees")]
    pub(super) fn bind_cohort(
        roots: &[&Self],
        typed: &mut TypedTrees,
        groups: &[TestGroupRegistration],
        target: &str,
    ) -> Result<ProductRoots, Vec<Diagnostic>> {
        let Some((&first, rest)) = roots.split_first() else {
            return Err(vec![
                Diagnostic::error("registered test cohort requires at least one test")
                    .with_refusal_kind(DriverRefusalKind::RegisteredTestInvalid),
            ]);
        };
        if rest.is_empty() {
            return first.bind(typed, groups, target);
        }
        let mut slots = Vec::with_capacity(roots.len());
        let mut applications = Vec::new();
        for &root in roots {
            match root.bind(typed, groups, target)? {
                ProductRoots::Direct(mut bindings) if bindings.len() == 1 => {
                    slots.push(CohortTestBinding::Direct(
                        bindings.pop().expect("checked len == 1"),
                    ));
                }
                ProductRoots::Applied { test, application } => {
                    applications.push(application);
                    slots.push(CohortTestBinding::Applied { test, application });
                }
                _ => {
                    return Err(vec![
                        Diagnostic::error("registered test cohort received unexpected root form")
                            .with_refusal_kind(DriverRefusalKind::RegisteredTestInvalid),
                    ]);
                }
            }
        }
        Ok(ProductRoots::Cohort {
            slots,
            applications,
        })
    }

    #[cfg(feature = "legacy-typed-trees")]
    pub(super) fn bind(
        &self,
        typed: &mut TypedTrees,
        groups: &[TestGroupRegistration],
        target: &str,
    ) -> Result<ProductRoots, Vec<Diagnostic>> {
        let registration = self.registration(typed, groups)?;
        let implementation = source_symbols::rejoin_declaration(
            &self.declaration,
            &typed.symbols,
            satisfiers(typed, registration).map(|m| m.symbol),
        )
        .map_err(|why| {
            vec![Diagnostic::error(why).with_refusal_kind(DriverRefusalKind::RegisteredTestInvalid)]
        })?;
        let test = RootBinding {
            slot: format!("{target}::ProgramEntry"),
            implementation: typed.symbols.display_path(implementation, "::"),
            implementation_symbol: implementation,
            source_span: typed.symbols.symbol_source_span(implementation),
        };
        let adapter = match (&self.adapter, registration.adapter) {
            (None, None) => return Ok(ProductRoots::Direct(vec![test])),
            (Some(retained), Some(candidate)) => {
                source_symbols::rejoin_declaration(retained, &typed.symbols, [candidate]).map_err(
                    |why| {
                        vec![
                            Diagnostic::error(why)
                                .with_refusal_kind(DriverRefusalKind::RegisteredTestInvalid),
                        ]
                    },
                )?
            }
            _ => {
                return Err(vec![
                    Diagnostic::error("registered test lost its selected adapter")
                        .with_refusal_kind(DriverRefusalKind::RegisteredTestInvalid),
                ]);
            }
        };
        use crate::declaration_selection::{
            AuthoredDeclarationSelectionExposure as Exposure,
            AuthoredDeclarationSelectionKind as Kind,
        };
        use crate::source_state::data::{TypeParameter, TypeParameterKind};
        use crate::source_state::expression::StaticMachineArgument;
        use crate::source_state::name::Identifier;
        let adapter_name = typed
            .machine_by_symbol(adapter)
            .filter(|machine| {
                machine.body_is_present
                    && matches!(
                        typed.machine_callable_parameters(machine).as_slice(),
                        [TypeParameter {
                            kind: TypeParameterKind::Machine { .. },
                            ..
                        }]
                    )
            })
            .map(|machine| machine.name.clone())
            .ok_or_else(|| {
                let path = typed.symbols.display_path(adapter, "::");
                let reason = format!(
                    "test adapter `{path}` must define a body and take one static machine parameter"
                );
                vec![
                    Diagnostic::error(reason)
                        .with_refusal_kind(DriverRefusalKind::RegisteredTestInvalid)
                        .with_source_span(registration.source_span),
                ]
            })?;
        // The executed registration and the package-local satisfaction above
        // select this exact machine. Visibility follows the supplying request.
        let occurrence = typed
            .record_resolved_authored_declaration_selection_once(
                registration.source_span,
                Exposure::PrivateImplementation,
                Kind::InstalledStaticArgument,
                implementation,
            )
            .map_err(|reason| {
                vec![
                    Diagnostic::error(format!(
                        "cannot retain the test adapter's callable argument: {reason:?}"
                    ))
                    .with_refusal_kind(DriverRefusalKind::RegisteredTestInvalid)
                    .with_source_span(registration.source_span),
                ]
            })?;
        let argument = StaticMachineArgument {
            symbol: implementation,
            path: vec![Identifier::from(typed.symbols.name(implementation))].into_boxed_slice(),
            authored_selection: Some(occurrence),
            ..Default::default()
        };
        let application = typed.expression_table.retain_static_machine_application(
            adapter,
            adapter_name,
            &[argument],
        );
        typed
            .expression_table
            .static_machine_application_mut(application)
            .lexical_owner = registration.selecting_machine;
        Ok(ProductRoots::Applied {
            test,
            application: prepared_source::EntryApplication::new(typed, application),
        })
    }
}

pub(crate) fn satisfiers<'a>(
    typed: &'a TypedTrees,
    group: &'a TestGroupRegistration,
) -> impl Iterator<Item = &'a crate::source_state::machine::Machine> + 'a {
    let package = typed
        .symbols
        .symbol_package_identity(group.selecting_machine);
    typed.machines().into_iter().filter(move |machine| {
        typed.symbols.symbol_package_identity(machine.symbol) == package
            && typed
                .machine_trait_conformances(machine)
                .iter()
                .any(|edge| {
                    resolve_satisfied_declaration(typed, machine, edge)
                        .is_some_and(|declaration| declaration.symbol() == group.requirement)
                        && group.closed_requirement.is_none_or(|closed| {
                            AppliedTraitScope::from_machine_conformance(typed, machine, edge)
                                .is_some_and(|scope| {
                                    typed.requirement_application_matches_scope(closed, &scope)
                                })
                        })
                })
    })
}

pub(crate) fn deferred_subject_machines(
    typed: &TypedTrees,
    registrations: &[TestGroupRegistration],
) -> Result<
    Option<std::sync::Arc<crate::source_state::references::DeclarationSelection>>,
    Vec<Diagnostic>,
> {
    use crate::source_state::references::{ComputationDependencyRows, DeclarationSelection};

    let roots: Vec<_> = registrations
        .iter()
        .flat_map(|group| {
            group
                .adapter
                .into_iter()
                .chain(satisfiers(typed, group).map(|machine| machine.symbol))
        })
        .collect();
    if roots.is_empty() {
        return Ok(None);
    }
    let test_roots = DeclarationSelection::from_symbols(roots.iter().copied());
    let dependencies = ComputationDependencyRows::of(typed);
    let closure = DeclarationSelection::from_computation_roots(typed, &dependencies, roots)
        .map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(DriverRefusalKind::RegisteredTestInvalid),
            ]
        })?;
    let machines = typed
        .machines()
        .into_iter()
        .filter(|machine| !machine.is_public || test_roots.contains(machine.symbol))
        .map(|machine| machine.symbol)
        .filter(|&symbol| closure.contains(symbol));
    Ok(Some(std::sync::Arc::new(
        DeclarationSelection::from_symbols(machines),
    )))
}

fn display_group_argument(
    typed: &TypedTrees,
    reference: crate::source_state::types::TypeReferenceHandle,
) -> String {
    use crate::source_state::types::TypeReferenceNode;
    match typed.type_reference_table.type_reference(reference) {
        TypeReferenceNode::Named { symbol, .. } if symbol.is_valid() => {
            typed.symbols.display_path(*symbol, "::")
        }
        TypeReferenceNode::Generic {
            base_symbol,
            arguments,
            ..
        } if base_symbol.is_valid() => {
            let base = typed.symbols.display_path(*base_symbol, "::");
            let args = typed
                .type_reference_table
                .type_reference_handles(*arguments)
                .iter()
                .map(|&arg| display_group_argument(typed, arg))
                .collect::<Vec<_>>()
                .join(", ");
            format!("{base}<{args}>")
        }
        _ => typed.display_type_reference(reference),
    }
}

pub struct RegisteredTests<'a> {
    target: &'a str,
    source: ProductSourceInputs<'a>,
    continuation: SourceTypingCheckpoint,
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
    #[cfg(feature = "legacy-typed-trees")]
    pub fn discover(
        mut source: StageSource<'a>,
        target: &str,
        disabled: bool,
        selection: &TestSelection,
    ) -> Result<Option<Self>, Vec<Diagnostic>> {
        if !source.product.policy.executed.iter().any(|event| {
            event.request.operation == declaration_selection::BuildOperation::TestGroupRegistration
        }) {
            selection.validate(&[], &[])?;
            return Ok(None);
        }
        let selected = source
            .product
            .calling_targets
            .iter()
            .find(|&&deployment| deployment == target)
            .ok_or_else(|| {
                vec![
                    Diagnostic::error("test target is outside its Product deployment")
                        .with_refusal_kind(DriverRefusalKind::UnselectedDeploymentTarget),
                ]
            })?;
        // Each test nominates one entry for the target whose group selected it.
        source.product.calling_targets = std::slice::from_ref(selected);
        source.product.realization_targets = std::slice::from_ref(selected);
        let target = *selected;
        let mut timings = if std::env::var_os("OMEGA_TEST_TIMINGS").is_some() {
            crate::CompileTimings::enabled()
        } else {
            crate::CompileTimings::default()
        };
        let (source, continuation) = source.resolve(&mut timings)?;
        let (typed_trees, test_groups) = source.admit_tests(continuation.clone(), &mut timings)?;
        if timings.is_enabled() {
            for phase in timings.phases() {
                eprintln!(
                    "OMEGA_TEST_TIMINGS discover_phase target={} phase={:?} ms={:.1}",
                    target,
                    phase.phase,
                    phase.microseconds as f64 / 1000.0
                );
            }
        }
        let typed = &typed_trees;
        let retain = |symbol| {
            source_symbols::retain_declaration(&typed.symbols, symbol).map_err(|why| {
                vec![
                    Diagnostic::error(why)
                        .with_refusal_kind(DriverRefusalKind::RegisteredTestInvalid),
                ]
            })
        };
        let group_names = test_groups
            .iter()
            .map(|group| {
                let path = if let Some(closed) = group.closed_requirement {
                    let application =
                        typed
                            .closed_requirement_application(closed)
                            .ok_or_else(|| {
                                vec![
                                    Diagnostic::error("test group lost its closed requirement")
                                        .with_refusal_kind(
                                            DriverRefusalKind::RegisteredTestInvalid,
                                        ),
                                ]
                            })?;
                    let owner = typed
                        .symbols
                        .display_path(application.declaring_trait, "::");
                    let arguments = application
                        .trait_arguments
                        .iter()
                        .map(|&reference| display_group_argument(typed, reference))
                        .collect::<Vec<_>>()
                        .join(", ");
                    format!(
                        "{owner}<{arguments}>::{}",
                        typed.symbols.name(group.requirement)
                    )
                } else {
                    typed.symbols.display_path(group.requirement, "::")
                };
                Ok(path)
            })
            .collect::<Result<Vec<_>, Vec<Diagnostic>>>()?;
        selection.validate(&test_groups, &group_names)?;
        let mut roots = Vec::new();
        let mut notes = Vec::new();
        let mut refusals = Vec::new();
        for (group, path) in test_groups.iter().zip(group_names) {
            if !selection.includes(&path, &group.configuration.tags) {
                continue;
            }
            if disabled || group.configuration.disabled {
                notes.push(format!(
                    "group `{path}` (target `{target}`): disabled; its tests were not run"
                ));
                continue;
            }
            let mut candidates: Vec<_> = satisfiers(typed, group)
                .map(|machine| (typed.symbols.display_path(machine.symbol, "::"), machine))
                .collect();
            if candidates.is_empty() {
                notes.push(format!(
                    "group `{path}` (target `{target}`): registered with no tests; nothing ran"
                ));
            }
            candidates.sort_by(|(left, _), (right, _)| left.cmp(right));
            for (name, machine) in candidates {
                let refusal = if !typed.machine_type_parameters(machine).is_empty()
                    || !machine.body_is_present
                {
                    Some(
                        "a test must be a concrete machine with a body; wrap a generic satisfier in a concrete test",
                    )
                } else if group.adapter.is_none()
                    && typed
                        .machine_states(machine)
                        .first()
                        .is_some_and(|entry| entry.parameters.count() != 0)
                {
                    Some(
                        "its entry takes parameters, and no installed runner contract supplies them",
                    )
                } else {
                    None
                };
                if let Some(reason) = refusal {
                    let mut row = Diagnostic::error(format!(
                        "test `{name}` in group `{path}` is not runnable: {reason}"
                    ))
                    .with_refusal_kind(DriverRefusalKind::RegisteredTestInvalid);
                    row.source_span = typed.symbols.symbol_provenance_source_span(machine.symbol);
                    row.build_context =
                        Some(diagnostics::BuildDiagnosticContext::RunningRegisteredTests);
                    refusals.push(row);
                    continue;
                }
                roots.push(TestRoot {
                    group: path.clone(),
                    name,
                    inputs: group.configuration.inputs.clone(),
                    expected: group.configuration.expected.clone(),
                    engines: group
                        .configuration
                        .engines
                        .iter()
                        .find(|row| row.target.canonical_name() == target)
                        .map(|row| row.selection)
                        .unwrap_or_default(),
                    providers: group.configuration.providers.clone(),
                    group_declaration: retain(group.requirement)?,
                    registration: group.origin.clone(),
                    declaration: retain(machine.symbol)?,
                    adapter: group.adapter.map(retain).transpose()?,
                });
            }
        }
        if !refusals.is_empty() {
            return Err(refusals);
        }
        Ok(Some(Self {
            target,
            source,
            continuation,
            roots,
            notes,
        }))
    }

    pub fn typing_checkpoint(&self) -> crate::RetainedProductTyping {
        crate::RetainedProductTyping(self.continuation.clone())
    }

    #[cfg(feature = "legacy-typed-trees")]
    pub fn compile(&self, root: &TestRoot) -> Result<PublishedTargetProgram, Vec<Diagnostic>> {
        let target = self.target;
        let checked = self.source.judge(
            self.continuation.clone(),
            crate::compile_product::ProductEntry::RegisteredTest { root, target },
            &mut Default::default(),
            &mut Default::default(),
        )?;
        let psi = self.source.publish(&checked, &mut Default::default())?;
        published_target(psi, &checked, target, self.source.subject)
    }

    #[cfg(feature = "legacy-typed-trees")]
    pub fn compile_cohort(
        &self,
        roots: &[&TestRoot],
    ) -> Result<CohortPsiPublication, Vec<Diagnostic>> {
        let Some((&primary, _)) = roots.split_first() else {
            return Err(vec![
                Diagnostic::error("registered test cohort requires at least one test")
                    .with_refusal_kind(DriverRefusalKind::RegisteredTestInvalid),
            ]);
        };
        let target = self.target;
        let mut timings = if std::env::var_os("OMEGA_TEST_TIMINGS").is_some() {
            crate::CompileTimings::enabled()
        } else {
            crate::CompileTimings::default()
        };
        let checked = self.source.judge(
            self.continuation.clone(),
            crate::compile_product::ProductEntry::RegisteredTestCohort {
                primary,
                cohort: roots,
                target,
            },
            &mut Default::default(),
            &mut timings,
        )?;
        let psi = self.source.publish(&checked, &mut timings)?;
        if timings.is_enabled() {
            for phase in timings.phases() {
                eprintln!(
                    "OMEGA_TEST_TIMINGS cohort_phase target={} phase={:?} ms={:.1}",
                    target,
                    phase.phase,
                    phase.microseconds as f64 / 1000.0
                );
            }
        }
        let accepted = checked.terminal_publication.accepted()?;
        let mut entries = Vec::with_capacity(checked.cohort_entries.len());
        for &symbol in &checked.cohort_entries {
            let machine = accepted.machine_of(symbol).ok_or_else(|| {
                vec![
                    Diagnostic::error(
                        "published test cohort lost its Terminal machine for a selected test",
                    )
                    .with_refusal_kind(DriverRefusalKind::RegisteredTestInvalid),
                ]
            })?;
            entries.push(machine);
        }
        let publication = published_target(psi, &checked, target, self.source.subject)?;
        Ok(CohortPsiPublication {
            publication,
            entries,
        })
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
