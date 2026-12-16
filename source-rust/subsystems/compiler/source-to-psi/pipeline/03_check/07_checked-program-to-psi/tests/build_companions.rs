//! A Build program's calls of the toolchain protocols are published with the
//! rows its host reads beside them. Each test types a Build program from
//! source through the ordinary lexer, parser, resolver and typer, has the
//! lowered-form checker judge it, and reads what production publishes.

use checked_program_to_psi::{
    AcceptedTerminalSource, BuildCallSite, ProducedTerminalProgram, TerminalBuildBindingOperation,
    TerminalBuildQueryOperation, TerminalBuildRequestOperation, TerminalProductionCustody,
};
use source_compiler::CompileTimings;
use source_compiler::representations::declaration_selection::BuildSelectionRequest;
use source_compiler::representations::declaration_selection::RootBindingOperand;
use source_provenance::DependencyScope;
use std::sync::Arc;

/// The part of the toolchain Build prelude these programs use, declared the
/// way the prelude declares it: in a toolchain source named `<build-prelude>`.
/// Each operation states `crashes none`, as the prelude's do: the checker
/// refuses a boundary call with no published crash contract.
const PRELUDE: &str = r#"
public data Build {
    marker: u64;
    declarations: BuildDeclarations;
}
public data BuildDeclarations {}
public data BuildPlan { marker: u64; }
public data ProductEntryRef [copy] {}
public boundary trait BuildProductOperations {
    machine entry(product: @BuildDeclarations, path: @[u8], slot: @[u8]) -> ProductEntryRef reaches none;
}
public boundary trait BuildBindingOperations {
    machine prepare(builder: @Build) -> u64 reaches none;
    machine bind(activation: u64) reaches none;
}
// Selection first lends the Build to this checked helper, as the
// prelude's does, so the host only observes the original Build's identity.
public machine build_selection_receiver<'activation>(builder: @'activation mutable Build) -> @'activation mutable Build {
    builder
}
public data DependencyRegistration [copy] {}
public boundary trait BuildRequestOperations {
    machine artifact_only(builder: @Build) reaches none;
    machine prepare_dependency(builder: @BuildPlan, registered: DependencyRegistration) reaches none suspends?;
}
public boundary trait Unrelated {
    machine prepare_dependency(builder: @BuildPlan, registered: DependencyRegistration) reaches none suspends?;
}
public boundary trait Probe {
    machine poke(value: u64) reaches none;
}
public const LIMIT: u64 = 4;
"#;

const BUILD_PRODUCT_MODULE: &str = r#"
public machine entry(product: @BuildDeclarations, path: @[u8], slot: @[u8]) -> ProductEntryRef reaches BuildProductOperations invokes BuildProductOperations {
    BuildProductOperations::entry(product, path, slot)
}
"#;

fn package() -> semantic_vocabulary::PackageKeyIdentity {
    semantic_vocabulary::PackageKeyIdentity::from_digest([7; 32]).unwrap()
}

fn typed(build: &str) -> source_compiler::representations::source_state::TypedTrees {
    typed_with_prelude(build, PRELUDE)
}

fn typed_with_prelude(
    build: &str,
    prelude: &str,
) -> source_compiler::representations::source_state::TypedTrees {
    typed_with_external_binding(build, prelude, None)
}

fn typed_with_external_binding(
    build: &str,
    prelude: &str,
    external_binding: Option<&str>,
) -> source_compiler::representations::source_state::TypedTrees {
    typed_with_core_sources(build, prelude, external_binding, &[])
}

fn typed_with_core_sources(
    build: &str,
    prelude: &str,
    external_binding: Option<&str>,
    core: &[(&str, &str)],
) -> source_compiler::representations::source_state::TypedTrees {
    let mut sources = source_compiler::representations::source_inputs::SourceMap::default();
    let mut syntax = None;
    let mut ids = Vec::new();
    let mut inputs = vec![
        (
            "package/build.omg",
            build,
            "package",
            Some(package()),
            source_admission::SourceOrigin::User,
        ),
        (
            "<build-prelude>",
            prelude,
            "<build-prelude>",
            Some(package()),
            source_admission::SourceOrigin::Toolchain,
        ),
        // The prelude's operations belong to code modules that
        // `source_assembly` admits beside the data and protocols.
        (
            "<build-prelude>/Build/mod.omg",
            "",
            "<build-prelude>",
            Some(package()),
            source_admission::SourceOrigin::Toolchain,
        ),
        (
            "<build-prelude>/BuildDeclarations/mod.omg",
            BUILD_PRODUCT_MODULE,
            "<build-prelude>",
            Some(package()),
            source_admission::SourceOrigin::Toolchain,
        ),
    ];
    if let Some(external_binding) = external_binding {
        inputs.push((
            "source/library/core/process/external_binding.omg",
            external_binding,
            "source/library/core",
            None,
            source_admission::SourceOrigin::Toolchain,
        ));
    }
    let core_paths = core
        .iter()
        .map(|(name, _)| format!("source/library/core/{name}"))
        .collect::<Vec<_>>();
    for ((_, text), path) in core.iter().zip(&core_paths) {
        inputs.push((
            path,
            *text,
            "source/library/core",
            None,
            source_admission::SourceOrigin::Toolchain,
        ));
    }
    for (path, text, package_root, owner, origin) in inputs {
        let id = sources
            .add_checked_instance(
                path.into(),
                text,
                package_root.into(),
                owner,
                origin,
                source_admission::SourceResolutionStratum::Base,
                DependencyScope::Build,
            )
            .source_id;
        ids.push(id);
        let tokens = crate::frontend_fixture::Lexer::new(text)
            .tokenize()
            .unwrap();
        match &mut syntax {
            None => {
                syntax =
                    Some(crate::frontend_fixture::parse_syntax_trees_with_id(id, &tokens).unwrap());
            }
            Some(syntax) => {
                crate::frontend_fixture::parse(syntax, id, &tokens).unwrap();
            }
        }
    }
    let syntax = syntax.unwrap();
    let bindings =
        source_compiler::test_support::resolution::test_support::fixture_local_and_core_imports(
            &syntax,
            &sources,
            std::path::Path::new("source/library/core"),
        );
    let mut request = source_compiler::test_support::resolution::ResolutionRequest::new(syntax);
    request.sources = Some(Arc::new(sources));
    // The Build script sees the prelude's `Build` as the compiler binds it.
    request.top_level_bindings = bindings;
    request.top_level_bindings.push(
        source_compiler::representations::source_symbols::SourceScopedTopLevelBinding::new(
            ids[0], ids[1], "Build",
        ),
    );
    request.top_level_bindings.push(
        source_compiler::representations::source_symbols::SourceScopedTopLevelBinding::new(
            ids[0],
            ids[1],
            "BuildPlan",
        ),
    );
    for (namespace, module) in [("Build", ids[2]), ("BuildDeclarations", ids[3])] {
        request.top_level_bindings.push(
            source_compiler::representations::source_symbols::SourceScopedTopLevelBinding::prelude_module(
                ids[0], module, namespace,
            ),
        );
    }
    let resolved =
        source_compiler::test_support::resolution::test_support::resolve_complete(request).unwrap();
    source_compiler::test_support::typing::lower_symbol_resolved_trees(&resolved).unwrap()
}

fn accepted(build: &str) -> Result<AcceptedTerminalSource, Vec<diagnostics::Diagnostic>> {
    accepted_for(build, terminal_codec::TerminalPublication::Invocation)
}

fn accepted_for(
    build: &str,
    publication: terminal_codec::TerminalPublication,
) -> Result<AcceptedTerminalSource, Vec<diagnostics::Diagnostic>> {
    accepted_frontier(typed(build), publication)
}

fn accepted_frontier(
    typed: source_compiler::representations::source_state::TypedTrees,
    publication: terminal_codec::TerminalPublication,
) -> Result<AcceptedTerminalSource, Vec<diagnostics::Diagnostic>> {
    accepted_frontier_with_subjects(typed, publication, &[Some(package())])
}

fn accepted_frontier_with_subjects(
    typed: source_compiler::representations::source_state::TypedTrees,
    publication: terminal_codec::TerminalPublication,
    subjects: &[Option<semantic_vocabulary::PackageKeyIdentity>],
) -> Result<AcceptedTerminalSource, Vec<diagnostics::Diagnostic>> {
    let entry = typed
        .machines()
        .iter()
        .find(|machine| machine.name.as_str() == "build")
        .unwrap()
        .symbol;
    let entries = [entry];
    let compilation = source_compiler::test_support::lowering::Compilation {
        declaration_metadata: &[],
        entries: &entries,
        subjects,
        purpose: DependencyScope::Build,
        selected: &[],
        calling: None,
        providers: None,
        bindings: &[],
        supplies: &[],
    };
    let prepared = source_compiler::test_support::prepare_source_for_test(
        source_compiler::test_support::SourcePreparationRequest {
            program: typed,
            accounting: Default::default(),
            admission: Default::default(),
            compilation,
        },
    )
    .map_err(|failure| failure.diagnostics)?;
    source_compiler::test_support::judge_terminal_source(prepared.program, compilation, publication)
}

fn produced(build: &str) -> Result<ProducedTerminalProgram, Vec<diagnostics::Diagnostic>> {
    accepted(build)
        .unwrap_or_else(|refused| panic!("{refused:?}"))
        .produce(
            TerminalProductionCustody::default(),
            &mut CompileTimings::default(),
        )
}

fn selected_entry(source: &AcceptedTerminalSource) -> symbols::SymbolHandle {
    *source
        .closure()
        .elaboration()
        .machines
        .get(source.entry().unwrap())
        .unwrap()
}

#[test]
fn only_the_checked_invocation_can_borrow_its_published_build_receiver() {
    let build = "machine build(builder: @mutable BuildPlan) {}";
    let (receiver, code) = {
        let source = accepted(build).unwrap();
        let receiver = source.build_receiver(selected_entry(&source)).unwrap();
        let published = source
            .produce(
                TerminalProductionCustody::default(),
                &mut CompileTimings::default(),
            )
            .unwrap();
        (receiver, published.retain_code())
    };
    let parameter = receiver.parameter_for(code.view().module()).unwrap();
    assert_eq!(parameter.position, 0);
    assert_eq!(
        parameter.access,
        terminal_psi::StructuralAccess::MutableBorrow
    );
    let other = produced(build).unwrap();
    assert_eq!(
        receiver.parameter_for(other.view().module()).unwrap_err(),
        "Build receiver belongs to a different accepted invocation"
    );
}

#[test]
fn a_user_declared_build_type_cannot_receive_the_hosts_build() {
    let text = "data BuildDeclarations {}
                data BuildPlan { marker: u64; declarations: BuildDeclarations; }
                machine build(builder: @mutable BuildPlan) {}";
    let mut files = source_compiler::representations::source_inputs::SourceMap::default();
    let id = files
        .add_checked_instance(
            "package/build.omg".into(),
            text,
            "package".into(),
            Some(package()),
            source_admission::SourceOrigin::User,
            source_admission::SourceResolutionStratum::Base,
            DependencyScope::Build,
        )
        .source_id;
    let tokens = frontend_fixture::Lexer::new(text).tokenize().unwrap();
    let syntax = frontend_fixture::parse_syntax_trees_with_id(id, &tokens).unwrap();
    let mut request = source_compiler::test_support::resolution::ResolutionRequest::new(syntax);
    request.sources = Some(Arc::new(files));
    let resolved =
        source_compiler::test_support::resolution::test_support::resolve_complete(request).unwrap();
    let typed =
        source_compiler::test_support::typing::lower_symbol_resolved_trees(&resolved).unwrap();
    let source = accepted_frontier(typed, terminal_codec::TerminalPublication::Invocation).unwrap();
    assert_eq!(
        source.build_receiver(selected_entry(&source)).unwrap_err(),
        "Build entry receiver must name the exact toolchain BuildPlan type"
    );
}

/// Every boundary call the published artifact makes, as the site a host
/// row names: a row is about a call the artifact really makes.
fn published_boundary_calls(program: &ProducedTerminalProgram) -> Vec<BuildCallSite> {
    let mut calls = Vec::new();
    for machine in &program.view().module().machines {
        for operation in machine.operations() {
            if let terminal_psi::OperationKind::BoundaryCall { boundary, .. } = &operation.kind {
                calls.push(BuildCallSite {
                    machine: machine.id,
                    operation: operation.id,
                    boundary: *boundary,
                });
            }
        }
    }
    calls
}

const ONE_BINDING: &str = r#"
machine build(builder: @mutable Build) {
    BuildRequestOperations::artifact_only(builder);
    Build::bind(builder, linux_x86_64::ProgramEntry, main);
}
"#;

#[test]
fn a_root_binding_is_published_with_the_entry_it_names() {
    let program = produced(ONE_BINDING).unwrap();
    let view = program.view();
    let emitted = published_boundary_calls(&program);
    assert_eq!(emitted.len(), 3, "the request, the prepare and the bind");

    let calls = program.build_bindings().calls_for(view).unwrap();
    assert_eq!(
        calls.iter().map(|call| call.action).collect::<Vec<_>>(),
        [
            TerminalBuildBindingOperation::Prepare,
            TerminalBuildBindingOperation::Bind
        ]
    );
    for call in calls.iter() {
        assert!(emitted.contains(&call.site));
        let BuildSelectionRequest::Entry(binding) = &call.request else {
            panic!("{:?}", call.request)
        };
        assert_eq!(binding.slot, "linux_x86_64::ProgramEntry");
        assert_eq!(
            binding.implementation,
            RootBindingOperand::AuthoredPath("main".into())
        );
        // A root binding names its entry by path; it resolves nothing from
        // the selecting machine's own scope.
        assert_eq!(call.selecting_machine, None);
        assert!(call.static_environment.is_none());
        assert!(call.operand.is_none());
    }
    // The two calls of one selection are different operations.
    assert_ne!(calls[0].site, calls[1].site);

    let requests = program.build_requests().calls_for(view).unwrap();
    assert_eq!(requests.len(), 1);
    assert_eq!(
        requests[0].action,
        TerminalBuildRequestOperation::ArtifactOnly
    );
    assert!(emitted.contains(&requests[0].site));
    assert!(
        program
            .build_bindings()
            .declarations_for(view)
            .unwrap()
            .is_empty()
    );
}

#[test]
fn each_binding_of_one_machine_keeps_its_own_entry() {
    let program = produced(
        r#"
machine build(builder: @mutable Build) {
    Build::bind(builder, linux_x86_64::ProgramEntry, first);
    Build::bind(builder, windows_x86_64::ProgramEntry, second);
}
"#,
    )
    .unwrap();
    let calls = program.build_bindings().calls_for(program.view()).unwrap();
    let named: Vec<_> = calls
        .iter()
        .map(|call| {
            let BuildSelectionRequest::Entry(binding) = &call.request else {
                panic!("{:?}", call.request)
            };
            (call.action, binding.slot.as_str())
        })
        .collect();
    assert_eq!(
        named,
        [
            (
                TerminalBuildBindingOperation::Prepare,
                "linux_x86_64::ProgramEntry"
            ),
            (
                TerminalBuildBindingOperation::Bind,
                "linux_x86_64::ProgramEntry"
            ),
            (
                TerminalBuildBindingOperation::Prepare,
                "windows_x86_64::ProgramEntry"
            ),
            (
                TerminalBuildBindingOperation::Bind,
                "windows_x86_64::ProgramEntry"
            ),
        ]
    );
}

#[test]
fn a_build_with_no_selection_publishes_no_binding_row() {
    let program = produced(
        r#"
machine build(builder: @mutable Build) {
    BuildRequestOperations::artifact_only(builder);
}
"#,
    )
    .unwrap();
    let view = program.view();
    assert!(program.build_bindings().calls_for(view).unwrap().is_empty());
    assert_eq!(program.build_requests().calls_for(view).unwrap().len(), 1);
}

const TWO_HELPERS: &str = r#"
machine build(builder: @mutable Build) {
    first(builder);
    second(builder);
}
machine first(builder: @mutable Build) {
    Build::bind(builder, linux_x86_64::ProgramEntry, one);
}
machine second(builder: @mutable Build) {
    Build::bind(builder, windows_x86_64::ProgramEntry, two);
}
"#;

/// Operations are numbered within each machine, so two helpers that each
/// bind an entry make their calls at the same operation numbers of the same
/// boundaries. Each call still has its own row, told apart by its machine,
/// and each row keeps the entry its own helper named.
#[test]
fn two_machines_that_bind_at_the_same_operation_number_keep_their_own_rows() {
    let program = produced(TWO_HELPERS).unwrap();
    let calls = program.build_bindings().calls_for(program.view()).unwrap();
    let emitted = published_boundary_calls(&program);
    let binds: Vec<_> = calls
        .iter()
        .filter(|call| call.action == TerminalBuildBindingOperation::Bind)
        .map(|call| {
            let BuildSelectionRequest::Entry(binding) = &call.request else {
                panic!("{:?}", call.request)
            };
            assert!(emitted.contains(&call.site));
            (call.site, binding.slot.as_str())
        })
        .collect();
    let [(first, first_slot), (second, second_slot)] = binds.as_slice() else {
        panic!("{binds:?}")
    };
    assert_eq!(
        [*first_slot, *second_slot],
        ["linux_x86_64::ProgramEntry", "windows_x86_64::ProgramEntry"]
    );
    // The collision the machine resolves: without it the two rows would be
    // one key with two different entries.
    assert_eq!(
        (first.operation, first.boundary),
        (second.operation, second.boundary)
    );
    assert_ne!(first.machine, second.machine);
}

/// The failing twin: a row is for one machine's call. The other helper's
/// call at the same operation number and boundary is not that row's call,
/// so a host that looks a call up by its site cannot be handed the wrong
/// entry.
#[test]
fn a_row_does_not_answer_for_the_same_operation_of_another_machine() {
    let program = produced(TWO_HELPERS).unwrap();
    let calls = program.build_bindings().calls_for(program.view()).unwrap();
    for site in published_boundary_calls(&program) {
        let rows: Vec<_> = calls.iter().filter(|call| call.site == site).collect();
        assert_eq!(rows.len(), 1, "{site:?}");
    }
}

/// A request row is per call too: two machines that make the same request
/// at the same operation number publish two rows.
#[test]
fn two_machines_that_make_the_same_request_each_publish_its_row() {
    let program = produced(
        r#"
machine build(builder: @mutable Build) {
    first(builder);
    second(builder);
}
machine first(builder: @mutable Build) {
    BuildRequestOperations::artifact_only(builder);
}
machine second(builder: @mutable Build) {
    BuildRequestOperations::artifact_only(builder);
}
"#,
    )
    .unwrap();
    let requests = program.build_requests().calls_for(program.view()).unwrap();
    let sites: Vec<_> = requests.iter().map(|request| request.site).collect();
    assert_eq!(sites, published_boundary_calls(&program));
    assert_eq!(sites.len(), 2);
    assert_ne!(sites[0].machine, sites[1].machine);
}

/// Build admission counts what an activation of the entry can run, not every
/// machine the Build's source declares. A Build is checked as a whole
/// package, so its program also holds helpers the entry never calls; a
/// boundary such a helper calls is nothing this Build asks of its host.
/// `watch` calls `Probe`, which is outside the protocols. In the first
/// program nothing calls `watch`. The twins differ only in who calls it: a
/// helper the entry calls, as a statement and then as its result.
#[test]
fn a_helper_the_entry_never_calls_asks_nothing_of_the_host() {
    let program = |request_body: &str| {
        accepted(&format!(
            r#"
machine build(builder: @Build) {{
    BuildRequestOperations::artifact_only(builder);
    request(builder);
}}
machine request(builder: @Build) {{
    BuildRequestOperations::artifact_only(builder);
    {request_body}
}}
machine watch() {{
    Probe::poke(7);
}}
"#
        ))
        .unwrap()
    };
    let unreached = program("");
    let demand = |accepted: &AcceptedTerminalSource| {
        accepted
            .boundary_call_reach(accepted.entry().unwrap(), &[], None)
            .unwrap()
            .boundaries
            .len()
    };
    assert_eq!(demand(&unreached), 1);
    let unreached = unreached.prepare_publication(None).unwrap();
    // The helper is still part of the program: its call has no host row,
    // and the entry's and the called helper's requests have theirs.
    let produced = unreached.publish(&mut CompileTimings::default()).unwrap();
    assert_eq!(
        produced
            .build_requests()
            .calls_for(produced.view())
            .unwrap()
            .len(),
        2
    );
    assert_eq!(published_boundary_calls(&produced).len(), 3);
    for reached in ["watch();", "watch()"] {
        assert_eq!(demand(&program(reached)), 2, "{reached}");
    }
}

/// Build admission bounds an activation's authority by what its accepted
/// program asks of the host. A call of the toolchain's protocols is inside
/// that bound; a call of any other boundary is outside it, and gets no row.
/// `Probe` is declared in the prelude's own source and is still outside: a
/// protocol is one of the four the toolchain names, not anything it ships.
// Supply an inert marker. These tests inspect publication, before the host
// authenticates the receiver or registration at execution.
fn publish_wait(protocol: &str) -> Result<ProducedTerminalProgram, Vec<diagnostics::Diagnostic>> {
    let build = format!(
        r#"
machine build(builder: @mutable BuildPlan) suspends? {{
    suspends? {protocol}::prepare_dependency(builder, DependencyRegistration {{}});
}}
"#
    );
    let mut trees = typed(&build);
    let entry = trees
        .machines()
        .iter()
        .find(|m| m.name.as_str() == "build")
        .unwrap()
        .symbol;
    trees.build_invocation_entry =
        Some(trees.symbols.symbol_provenance_source_span(entry).unwrap());
    accepted_frontier(trees, terminal_codec::TerminalPublication::Invocation)
        .unwrap()
        .produce(
            TerminalProductionCustody::default(),
            &mut CompileTimings::default(),
        )
}

#[test]
fn only_an_issued_dependency_request_can_wait_in_a_build_invocation() {
    let program = publish_wait("BuildRequestOperations").unwrap();
    let view = program.view();
    let calls = program.build_requests().calls_for(view).unwrap();
    let [wait] = calls.as_ref() else {
        panic!("expected one dependency wait");
    };
    assert_eq!(
        wait.action,
        TerminalBuildRequestOperation::PrepareDependency
    );
    let closed = view.closed_module();
    assert!(closed.admits_build_waits(wait.site.machine, |site| *site == wait.site));
    assert!(!closed.admits_build_waits(wait.site.machine, |_| false));
    assert!(!closed.admits_build_waits(semantic_vocabulary::MachineId::new(99).unwrap(), |_| true));
    assert!(terminal_codec::admit_psi_publication(view.module()).is_err());
    assert!(terminal_codec::first_unreviewed_row(view.module(), view.module().entry).is_some());
    let Err(errors) = publish_wait("Unrelated") else {
        panic!("an unrelated request was allowed to wait");
    };
    assert!(format!("{errors:?}").contains("tag 121"), "{errors:?}");
}

#[test]
fn a_dependency_wait_requires_the_exact_local_site_and_plan() {
    use semantic_vocabulary::{BoundaryMachineId, MachineId, OperationId};
    let program = publish_wait("BuildRequestOperations").unwrap();
    let view = program.view();
    let site = program.build_requests().calls_for(view).unwrap()[0].site;
    let review = |module, sites: &[BuildCallSite]| {
        terminal_codec::ClosedTerminalModule::new(module)
            .is_ok_and(|mut closed| closed.review_build_waits(sites).is_ok())
    };
    let module = || view.module().clone();
    assert!(review(module(), &[site]));
    assert!(!review(module(), &[]));
    assert!(!review(module(), &[site, site]));
    for other in [
        BuildCallSite {
            machine: MachineId::new(99).unwrap(),
            ..site
        },
        BuildCallSite {
            operation: OperationId::new(99).unwrap(),
            ..site
        },
        BuildCallSite {
            boundary: BoundaryMachineId::new(99).unwrap(),
            ..site
        },
    ] {
        assert!(!review(module(), &[other]));
    }
    let mut missing = module();
    missing.execution.suspension_call_plans.clear();
    assert!(!review(missing, &[site]));
    let mut changed = module();
    changed.execution.suspension_call_plans[0].target =
        terminal_psi::TerminalSuspensionCallTarget::Machine(site.machine);
    assert!(!review(changed, &[site]));
    let mut mandatory = module();
    mandatory.machines[0].declared_must_suspend = true;
    assert!(!review(mandatory, &[site]));
}

#[test]
fn a_boundary_outside_the_build_protocols_gets_no_host_row() {
    let inside = accepted(ONE_BINDING)
        .unwrap()
        .prepare_publication(None)
        .unwrap();
    assert!(!inside.uses_build_filesystem());

    let outside = accepted(
        r#"
machine build(builder: @mutable Build) {
    BuildRequestOperations::artifact_only(builder);
    Probe::poke(7);
}
"#,
    )
    .unwrap()
    .prepare_publication(None)
    .unwrap();
    let program = outside.publish(&mut CompileTimings::default()).unwrap();
    assert_eq!(published_boundary_calls(&program).len(), 2);
    assert_eq!(
        program
            .build_requests()
            .calls_for(program.view())
            .unwrap()
            .len(),
        1
    );
}

/// A Build admission must know whether the module it accepted reads a
/// constant: a Product frontier typed later settles nothing for a module
/// that reads none. The accepted module answers from its own declarations.
#[test]
fn an_accepted_build_that_names_no_constant_reads_none() {
    // The prelude declares `LIMIT`; a declaration nobody names is no read.
    assert!(accepted(ONE_BINDING).unwrap().constants_read().is_empty());
}

/// The twins: the same prelude constant named in a body, in a contract of a
/// called machine and in a type the Build declares. Each program is accepted
/// (name resolution recorded the constant's value), so acceptance alone does
/// not show that a Build reads no constant.
#[test]
fn an_accepted_build_states_each_constant_its_declarations_name() {
    for build in [
        "machine build(builder: @mutable Build) { Probe::poke(LIMIT); }
",
        "machine helper(value: u64) requires value < LIMIT { }
         machine build(builder: @mutable Build) { helper(1); }
",
        "data Table { cells: [u64; LIMIT]; }
         machine helper(table: @Table) { }
         machine build(builder: @mutable Build) { }
",
    ] {
        let accepted = accepted(build).unwrap_or_else(|refused| panic!("{build}: {refused:?}"));
        let read = accepted.constants_read();
        let [limit] = read.as_slice() else {
            panic!("{build}: {read:?}");
        };
        assert_eq!(limit.name, "LIMIT", "{build}");
        // The declaration and the value are what a later frontier is held to.
        assert!(limit.declaration.is_some(), "{build}");
        assert!(limit.value.is_some(), "{build}");
    }
}

fn native_binding_prelude() -> String {
    let protocol = PRELUDE.replace(
        "machine bind(activation: u64) reaches none;",
        "machine bind(activation: u64) reaches none;\n    machine bind_native<Locator>(activation: u64, target: u64, locator: Locator) reaches none;",
    );
    // Use the same target catalog and conversion as the Build prelude.
    let mut targets = String::from("public data BuildTarget [copy] {\n");
    for target in semantic_vocabulary::source_selections::ProductTarget::ALL {
        targets.push_str(&format!("    case {};\n", target.source_case()));
    }
    targets.push_str("}\n");
    for target in semantic_vocabulary::source_selections::ProductTarget::ALL {
        targets.push_str(&format!(
            "public const {}: BuildTarget = BuildTarget::{};\n",
            target.canonical_name(),
            target.source_case()
        ));
    }
    targets.push_str(
        "public machine build_selection_target(target: BuildTarget) -> u64 { match target {\n",
    );
    for target in semantic_vocabulary::source_selections::ProductTarget::ALL {
        targets.push_str(&format!(
            "BuildTarget::{} -> {}u64,\n",
            target.source_case(),
            target.code()
        ));
    }
    targets.push_str("} }\n");
    format!("{protocol}\n{targets}")
}

fn native_binding_program(build: &str) -> ProducedTerminalProgram {
    accepted_frontier(
        typed_with_external_binding(
            build,
            &native_binding_prelude(),
            Some(include_str!(
                "../../../../../../../../source/library/core/process/external_binding.omg"
            )),
        ),
        terminal_codec::TerminalPublication::Invocation,
    )
    .unwrap_or_else(|refused| panic!("the native binding must be checked: {refused:?}"))
    .produce(
        TerminalProductionCustody::default(),
        &mut CompileTimings::default(),
    )
    .unwrap()
}

fn published_native_locator(
    program: &ProducedTerminalProgram,
) -> &checked_program_to_psi::TerminalBuildNativeLocator {
    let call = program
        .build_bindings()
        .calls_for(program.view())
        .unwrap()
        .iter()
        .find(|call| call.action == TerminalBuildBindingOperation::BindNative)
        .expect("the published native call keeps its source-issued row");
    let Some(checked_program_to_psi::TerminalBuildBindingOperand::NativeLocator(locator)) =
        &call.operand
    else {
        panic!("the host needs the exact locator shape");
    };
    locator
}

#[test]
fn a_native_binding_publishes_its_closed_locator_shape() {
    let prelude = native_binding_prelude();
    let build = r#"use {omega}/language/core/process/external_binding.omg as native;

machine build(builder: @mutable Build) {
    Build::bind_native::<Probe::poke>(builder, linux_x86_64, |native|::ForeignBinding::Syscall { number: 9u64 });
}
"#;
    let program = native_binding_program(build);
    let locator = published_native_locator(&program);
    assert_eq!(
        locator.kind,
        checked_program_to_psi::TerminalBuildNativeLocatorKind::ForeignBinding {
            widths: [0, 0, 0]
        }
    );
    let formations = program
        .build_bindings()
        .native_formations_for(program.view())
        .unwrap();
    let [formation] = formations.as_ref() else {
        panic!("the native call keeps one source formation")
    };
    assert!(formation.root_scope);
    assert_eq!(formation.author_package, Some(package()));
    assert_ne!(formation.source_occurrence_digest, [0; 32]);

    // Identical syntax and storage do not authorize an edited core source.
    let lookalike = format!(
        "{}\n",
        include_str!("../../../../../../../../source/library/core/process/external_binding.omg")
    );
    // Explicit widths keep this control focused on publication custody;
    // inactive-width inference itself belongs only to the real core type.
    let lookalike_build = r#"use {omega}/language/core/process/external_binding.omg as native;

machine build(builder: @mutable Build) {
    let locator: |native|::ForeignBinding<0, 0, 0> = |native|::ForeignBinding::Syscall { number: 9u64 };
    Build::bind_native::<Probe::poke>(builder, linux_x86_64, locator);
}
"#;
    let lookalike = accepted_frontier(
        typed_with_external_binding(lookalike_build, &prelude, Some(&lookalike)),
        terminal_codec::TerminalPublication::Invocation,
    )
    .unwrap_or_else(|refused| panic!("ordinary lookalike data still checks: {refused:?}"));
    let refused = lookalike
        .produce(
            TerminalProductionCustody::default(),
            &mut CompileTimings::default(),
        )
        .expect_err("a same-shaped edited source cannot supply the native vocabulary");
    assert!(
        refused.iter().any(|diagnostic| {
            diagnostic.to_string().contains(
                "native binding requires the exact compiler-owned `ForeignBinding` declaration",
            )
        }),
        "{refused:?}"
    );
}

/// Generated selection calls retain both their operation and its exact input
/// association. Editing only the operation must fail at source admission,
/// before the request can become a host action.

#[test]
fn a_selection_row_keeps_the_exact_operation_typing_recorded() {
    use language_core::build_protocol::SelectionProtocolOperation as Protocol;
    use source_compiler::representations::source_state::expression::ExpressionNode;
    let build = "use {omega}/language/core/process/external_binding.omg as native;
machine build(builder: @mutable Build) { Build::bind_native::<Probe::poke>(builder, linux_x86_64, |native|::ForeignBinding::Syscall { number: 9u64 }); }";
    let typed = || {
        typed_with_external_binding(
            build,
            &native_binding_prelude(),
            Some(include_str!(
                "../../../../../../../../source/library/core/process/external_binding.omg"
            )),
        )
    };
    let selections = |typed: &source_compiler::representations::source_state::TypedTrees| {
        typed
            .expression_table
            .expression_entries()
            .filter_map(|(handle, expression)| match expression {
                ExpressionNode::Call(call) if call.build_selection.is_valid() => Some((
                    typed.symbols.name(call.target_symbol).to_owned(),
                    call.build_selection,
                    handle,
                )),
                _ => None,
            })
            .collect::<Vec<_>>()
    };
    let recorded = typed();
    let mut operations = selections(&recorded)
        .into_iter()
        .map(|(name, row, _)| {
            let operation = recorded
                .expression_table
                .build_selection_call(row)
                .unwrap()
                .operation;
            (name, operation)
        })
        .collect::<Vec<_>>();
    operations.sort_by(|left, right| left.0.cmp(&right.0));
    assert_eq!(
        operations,
        [
            ("bind_native".to_owned(), Protocol::BindNative),
            ("prepare".to_owned(), Protocol::Prepare),
        ]
    );

    let published = accepted_frontier(recorded, terminal_codec::TerminalPublication::Invocation)
        .expect("the untouched generated calls are accepted")
        .produce(
            TerminalProductionCustody::default(),
            &mut CompileTimings::default(),
        )
        .expect("the untouched generated calls publish their host actions");
    let calls = published
        .build_bindings()
        .calls_for(published.view())
        .unwrap();
    assert_eq!(calls.len(), 2);
    assert!(
        calls
            .iter()
            .any(|call| call.action == TerminalBuildBindingOperation::BindNative)
    );

    // The failing twin: the same program with the commit's record changed.
    let mut edited = typed();
    let (_, commit, call) = selections(&edited)
        .into_iter()
        .find(|(name, _, _)| name == "bind_native")
        .unwrap();
    let request = edited
        .expression_table
        .build_selection_request(commit)
        .unwrap()
        .clone();
    let replaced = edited.expression_table.insert_build_selection_call(
        source_compiler::representations::source_state::expression::BuildSelectionCall {
            request,
            operation: Protocol::Select,
        },
    );
    let ExpressionNode::Call(call) = edited.expression_table.expression_mut(call) else {
        unreachable!("the row was read from a call")
    };
    call.build_selection = replaced;
    let Err(refused) = accepted_frontier(edited, terminal_codec::TerminalPublication::Invocation)
    else {
        panic!("an edited operation cannot reuse the original input association");
    };
    assert!(
        refused.iter().any(|diagnostic| diagnostic
            .to_string()
            .contains("Build input association names another request or generation")),
        "{refused:?}"
    );
}

#[test]
fn a_native_import_infers_nested_byte_widths_and_publishes_their_shapes() {
    use checked_program_to_psi::TerminalBuildValueShape;
    let program = native_binding_program(
        r#"use {omega}/language/core/process/external_binding.omg as native;

machine build(builder: @mutable Build) {
    Build::bind_native::<Probe::poke>(builder, windows_x86_64, |native|::ForeignBinding::DllImport {
        import: |native|::DllImport::PeByName { library: "winmm.dll", export: "PlaySoundW" }
    });
}
"#,
    );
    let locator = published_native_locator(&program);
    assert_eq!(
        locator.kind,
        checked_program_to_psi::TerminalBuildNativeLocatorKind::ForeignBinding {
            widths: [9, 10, 0]
        }
    );
    let TerminalBuildValueShape::Sum { cases } = locator.shape.as_ref() else {
        panic!("the locator retains its checked sum")
    };
    let import = cases.iter().find(|case| case.name == "DllImport").unwrap();
    let [import] = import.fields.as_slice() else {
        panic!("DllImport retains one import field")
    };
    let TerminalBuildValueShape::Sum { cases } = import.shape.as_ref() else {
        panic!("the nested import retains its checked sum")
    };
    let named = cases.iter().find(|case| case.name == "PeByName").unwrap();
    assert_eq!(
        named
            .fields
            .iter()
            .map(|field| field.name.as_str())
            .collect::<Vec<_>>(),
        ["library", "export"]
    );
    for (field, expected) in named.fields.iter().zip([9, 10]) {
        let TerminalBuildValueShape::Array { length, .. } = field.shape.as_ref() else {
            panic!("each import coordinate retains its fixed array")
        };
        assert_eq!(*length, expected);
    }
}

#[test]
fn an_ordinary_helper_result_keeps_its_closed_native_locator_application() {
    let program = native_binding_program(
        r#"use {omega}/language/core/process/external_binding.omg as native;

machine locator() -> |native|::ForeignBinding<9, 10, 0> {
    |native|::ForeignBinding::DllImport {
        import: |native|::DllImport::PeByName { library: "winmm.dll", export: "PlaySoundW" }
    }
}
machine build(builder: @mutable Build) {
    Build::bind_native::<Probe::poke>(builder, windows_x86_64, locator());
}
"#,
    );
    assert_eq!(
        published_native_locator(&program).kind,
        checked_program_to_psi::TerminalBuildNativeLocatorKind::ForeignBinding {
            widths: [9, 10, 0]
        }
    );
}

#[test]
fn a_closed_generic_boundary_call_keeps_its_type_argument() {
    let prelude = PRELUDE.replace(
        "machine poke(value: u64) reaches none;",
        "machine poke(value: u64) reaches none;\n    machine send<T>(value: T) reaches none;",
    );
    let accepted = accepted_frontier(
        typed_with_prelude(
            r#"
machine build(builder: @mutable Build) { Probe::send::<u64>(9u64); Probe::send(11u64); }
"#,
            &prelude,
        ),
        terminal_codec::TerminalPublication::Invocation,
    )
    .unwrap_or_else(|refused| panic!("the closed requirement must be checked: {refused:?}"));
    let program = accepted
        .produce(
            TerminalProductionCustody::default(),
            &mut CompileTimings::default(),
        )
        .unwrap();
    let module = program.view().module();
    assert_eq!(
        module.interfaces.boundary_machines.len(),
        1,
        "explicit and inferred applications share one declaration"
    );
    let boundary = module
        .interfaces
        .boundary_machines
        .iter()
        .find(|boundary| {
            boundary.scalar_parameters
                == [semantic_vocabulary::ScalarType::Integer(
                    semantic_vocabulary::IntegerType::new(
                        semantic_vocabulary::IntegerSign::Unsigned,
                        64,
                    )
                    .unwrap(),
                )]
        })
        .expect("the call has the concrete scalar parameter");
    assert_eq!(
        boundary
            .declaration
            .as_ref()
            .unwrap()
            .method_arguments
            .len(),
        1
    );
}

#[test]
fn distinct_closed_boundary_arguments_keep_distinct_source_declarations() {
    let prelude = PRELUDE.replace(
        "machine poke(value: u64) reaches none;",
        "machine poke(value: u64) reaches none;\n    machine send<T>(value: T) reaches none;",
    );
    let accepted = accepted_frontier(
        typed_with_prelude(
            r#"
machine build(builder: @mutable Build) {
    Probe::send::<u64>(9u64);
    Probe::send(11u64);
    Probe::send::<u32>(9u32);
    Probe::send(11u32);
}
"#,
            &prelude,
        ),
        terminal_codec::TerminalPublication::Invocation,
    )
    .unwrap_or_else(|refused| panic!("both closed applications must be checked: {refused:?}"));
    let program = accepted
        .produce(
            TerminalProductionCustody::default(),
            &mut CompileTimings::default(),
        )
        .unwrap();
    let view = program.view();
    let module = view.module();
    assert_eq!(module.interfaces.boundary_machines.len(), 2);
    let identities = module
        .interfaces
        .boundary_machines
        .iter()
        .map(|boundary| {
            module
                .identities
                .text(
                    boundary
                        .declaration
                        .as_ref()
                        .unwrap()
                        .source
                        .semantic_declaration,
                )
                .unwrap()
        })
        .collect::<Vec<_>>();
    assert_ne!(identities[0], identities[1]);
    let selections = program.source_selections().unwrap();
    let packet = selections.questions_for(view).unwrap();
    for identity in identities {
        let declarations = packet
            .declarations
            .iter()
            .filter(|(_, declaration)| declaration.identity == identity)
            .collect::<Vec<_>>();
        assert_eq!(declarations.len(), 1);
        assert_eq!(
            declarations[0].1.custody,
            semantic_vocabulary::compiler_evaluation::DeclarationCustody::Toolchain
        );
        assert_eq!(
            declarations[0].1.purpose,
            semantic_vocabulary::source_selections::SelectionPurpose::Build
        );
    }
    selections
        .admit(
            view,
            &psi_authorization::selection_questions::SelectionAuthorities {
                build: None,
                product: None,
            },
        )
        .unwrap();

    let mut repeated = packet.clone();
    let duplicate = repeated.declarations.values().next().unwrap().clone();
    repeated.declarations.push(duplicate);
    assert!(
        psi_authorization::selection_questions::validate_selection_questions(module, &repeated)
            .unwrap_err()
            .contains("dictionary repeats a declaration in one purpose")
    );
}

#[test]
fn inferred_const_arguments_still_have_to_fit_their_declared_carriers() {
    let prelude = PRELUDE.replace(
        "machine poke(value: u64) reaches none;",
        "machine poke(value: u64) reaches none;\n    machine send<T>(value: T) reaches none;",
    );
    let build = |bytes: &str| {
        format!(
            r#"
data Bytes<const N: u8> {{ bytes: [u8; N]; }}
machine build(builder: @mutable Build) {{ Probe::send(Bytes {{ bytes: "{bytes}" }}); }}
"#
        )
    };
    accepted_frontier_with_subjects(
        typed_with_prelude(&build("abc"), &prelude),
        terminal_codec::TerminalPublication::Invocation,
        &[],
    )
    .expect("a payload determines a closed three-byte carrier");
    let refused = accepted_frontier_with_subjects(
        typed_with_prelude(&build(&"x".repeat(256)), &prelude),
        terminal_codec::TerminalPublication::Invocation,
        &[],
    )
    .expect_err("inference cannot put 256 into a u8 const binder");
    assert!(
        refused.iter().any(|diagnostic| diagnostic
            .to_string()
            .contains("record const argument does not inhabit its declared carrier")),
        "{refused:?}"
    );
}

#[test]
fn a_case_value_pattern_cannot_discard_its_applied_type() {
    use source_compiler::representations::source_state::expression::{
        ExpressionNode, MatchPattern,
    };
    use source_compiler::representations::source_state::types::TypeReferenceNode;
    let mut typed = typed_with_external_binding(
        "use {omega}/language/core/process/external_binding.omg as native;
machine build(builder: @mutable Build) { Build::bind_native::<Probe::poke>(builder, linux_x86_64, |native|::ForeignBinding::Syscall { number: 9u64 }); }",
        &native_binding_prelude(),
        Some(include_str!(
            "../../../../../../../../source/library/core/process/external_binding.omg"
        )),
    );
    let (matched_handle, mut matched) = typed
        .expression_table
        .expression_entries()
        .find_map(|(handle, expression)| match expression {
            ExpressionNode::Match(matched) => Some((handle, *matched)),
            _ => None,
        })
        .expect("the target conversion has a match");
    let mut arms = typed.expression_table.match_arms(matched.arms).to_vec();
    let [MatchPattern::Destructure(pattern)] =
        typed.expression_table.match_patterns(arms[0].patterns)
    else {
        panic!("typing represents the target's bare case as a destructuring arm");
    };
    let ExpressionNode::Name(path) = typed.expression_table.expression(pattern.head) else {
        panic!("the target conversion names its case")
    };
    let case = path.symbol;
    let owner = typed.symbols.get(case).parent;
    let type_name = source_compiler::representations::source_state::name::Identifier::generated(
        typed.symbols.name(owner).to_owned(),
    );
    let case_name = source_compiler::representations::source_state::name::Identifier::generated(
        typed.symbols.name(case).to_owned(),
    );
    let plain = typed.type_reference_table.insert(TypeReferenceNode::Named {
        symbol: owner,
        name: type_name.clone(),
    });
    // Typing emits a destructuring arm here. At the checked frontier, a
    // value-pattern literal for the same case must preserve any application.
    let head = typed.expression_table.insert(ExpressionNode::StructLiteral(
        source_compiler::representations::source_state::expression::TableStructLiteral {
            package: None,
            zero_omitted_fields: false,
            application_type: plain,
            type_name: type_name.clone(),
            type_symbol: owner,
            case_name: Some(case_name),
            case_symbol: Some(case),
            fields: Default::default(),
        },
    ));
    arms[0].patterns = typed
        .expression_table
        .insert_match_patterns([MatchPattern::Value(head)]);
    matched.arms = typed.expression_table.insert_match_arms(arms);
    *typed.expression_table.expression_mut(matched_handle) = ExpressionNode::Match(matched);
    accepted_frontier(
        typed.clone(),
        terminal_codec::TerminalPublication::Invocation,
    )
    .expect("a case-value pattern with the plain nominal type is admissible");

    let applied = typed
        .type_reference_table
        .insert(TypeReferenceNode::Generic {
            base_symbol: owner,
            base_name: type_name,
            arguments: Default::default(),
            lifetime_arguments: vec![
                source_compiler::representations::source_state::name::Identifier::generated(
                    "foreign",
                ),
            ],
        });
    let ExpressionNode::StructLiteral(literal) = typed.expression_table.expression_mut(head) else {
        unreachable!("the new case-value pattern is a literal")
    };
    literal.application_type = applied;
    let refused = accepted_frontier(typed, terminal_codec::TerminalPublication::Invocation)
        .expect_err("a bare case symbol cannot erase the extra lifetime argument");
    assert!(
        refused.iter().any(|diagnostic| diagnostic
            .to_string()
            .contains("lifetime argument count differs from the data declaration")),
        "{refused:?}"
    );
}

fn provider_selection_prelude() -> String {
    native_binding_prelude().replace(
        "machine bind(activation: u64) reaches none;",
        "machine bind(activation: u64) reaches none;\n    machine select_provider<Value>(activation: u64, target: u64, option: Value) reaches none;\n    machine select_provider_option<Value>(activation: u64, option: Value) reaches none;",
    )
}

#[test]
fn a_provider_selection_keeps_its_exact_generated_protocol_call() {
    let prelude = provider_selection_prelude();
    let typed = typed_with_prelude(
        "machine build(builder: @mutable Build) { Build::select_provider::<Probe, Candidate>(builder, linux_x86_64); }",
        &prelude,
    );
    let probe = typed
        .traits
        .iter()
        .find_map(|(_, declaration)| {
            (declaration.name.as_str() == "Probe").then_some(declaration.symbol)
        })
        .expect("the prelude declares Probe");
    let resolved_inputs = typed
        .expression_table
        .expression_entries()
        .filter_map(|(expression, _)| {
            typed
                .expression_table
                .build_selection_inputs(expression)
                .unwrap()
        })
        .flat_map(|inputs| inputs.inputs.iter())
        .filter(|input| {
            input
                .target
                .as_resolved()
                .is_some_and(|target| target.selected_symbol() == probe)
        })
        .map(|input| {
            assert_eq!(input.resolved_target, Some(probe));
            (input.occurrence.ordinal(), input.argument_ordinal)
        })
        .collect::<Vec<_>>();
    assert_eq!(resolved_inputs.len(), 1);
    let (occurrence, operand) = resolved_inputs[0];
    let accepted = accepted_frontier(typed, terminal_codec::TerminalPublication::Invocation)
        .unwrap_or_else(|refused| {
            panic!("the Build records a provider choice for later Product resolution: {refused:?}")
        });
    let program = accepted
        .produce(
            TerminalProductionCustody::default(),
            &mut CompileTimings::default(),
        )
        .unwrap();
    assert!(
        program
            .build_bindings()
            .calls_for(program.view())
            .unwrap()
            .iter()
            .any(|call| call.action == TerminalBuildBindingOperation::SelectProviderOption)
    );
    use semantic_vocabulary::source_selections::{
        SelectionNode, SelectionPurpose, SelectionReference, SelectionRole,
    };
    let packet = program
        .source_selections()
        .unwrap()
        .questions_for(program.view())
        .unwrap();
    let published = packet
        .questions
        .iter()
        .filter(|(_, question)| {
            matches!(
                question.occurrence.node,
                SelectionNode::AuthoredSelection { occurrence: selected, .. }
                    if selected == occurrence
            )
        })
        .collect::<Vec<_>>();
    assert_eq!(published.len(), 1);
    let question = published[0].1;
    let SelectionRole::ProductDesignation(designation) = &question.role else {
        panic!("the resolved Probe operand must retain its Product designation");
    };
    assert_eq!(designation.operand, operand);
    assert_eq!(question.purpose, SelectionPurpose::Product);
    assert_eq!(
        packet
            .declarations
            .get(question.occurrence.lexical_owner)
            .unwrap()
            .purpose,
        SelectionPurpose::Build
    );
    assert_eq!(
        question.selected,
        SelectionReference::ProductInput {
            input_selection: designation.input_selection,
        }
    );
}

#[test]
fn product_queries_keep_their_selected_operation_in_value_positions() {
    let build = r#"
machine build(builder: @mutable Build, slot: @[u8]) -> ProductEntryRef {
    let selected: ProductEntryRef = BuildDeclarations::entry(@builder.declarations, "first", slot);
    BuildDeclarations::entry(@builder.declarations, "second", slot)
}
"#;
    let accepted = accepted(build).unwrap_or_else(|refused| {
        panic!("Product query values retain the exact protocol operation: {refused:?}")
    });
    let program = accepted
        .produce(
            TerminalProductionCustody::default(),
            &mut CompileTimings::default(),
        )
        .unwrap();
    let queries = program
        .build_bindings()
        .queries_for(program.view())
        .unwrap();
    let [initializer, result] = queries.as_ref() else {
        panic!("expected a query for both value positions: {queries:?}");
    };
    assert_eq!(initializer.action, TerminalBuildQueryOperation::Entry);
    assert_eq!(result.action, TerminalBuildQueryOperation::Entry);
    assert_ne!(initializer.site, result.site);
    assert_eq!(initializer.occurrence.source_id, source_text::SourceId(0));
    assert_eq!(result.occurrence.source_id, source_text::SourceId(0));
    assert!(initializer.occurrence.span.start < result.occurrence.span.start);
}

#[test]
fn boundary_declaration_facts_do_not_admit_pure_execution() {
    use semantic_vocabulary::{TargetMachineCallable, compiler_evaluation::DeclarationCustody};
    let external = "use {omega}/language/core/types/never.omg;\nuse {omega}/language/core/process/process_exit.omg;\nmachine build() -> |never|::Never reaches |process_exit|::ProcessExit { |process_exit|::ProcessExit::exit_process(0); }";
    let core = [
        (
            "types/never.omg",
            include_str!("../../../../../../../../source/library/core/types/never.omg"),
        ),
        (
            "process/process_exit.omg",
            include_str!("../../../../../../../../source/library/core/process/process_exit.omg"),
        ),
    ];
    for (build, reason, external_completion) in [
        (
            "machine build(builder: @Build) { BuildRequestOperations::artifact_only(builder); }",
            "compiler evaluation needs admitted boundary execution",
            false,
        ),
        (
            external,
            "compiler evaluation needs admitted external completion",
            true,
        ),
    ] {
        let typed = typed_with_core_sources(
            build,
            PRELUDE,
            None,
            if external_completion { &core } else { &[] },
        );
        let program = accepted_frontier(typed, terminal_codec::TerminalPublication::Invocation)
            .unwrap()
            .produce(
                TerminalProductionCustody::default(),
                &mut CompileTimings::default(),
            )
            .unwrap();
        let view = program.view();
        let module = view.module();
        assert_eq!(
            module
                .machines
                .iter()
                .any(|machine| machine.blocks.iter().any(|block| matches!(
                    block.terminator,
                    terminal_psi::Terminator::ExternalCompletion { .. }
                ))),
            external_completion
        );
        if !external_completion {
            assert!(module.operations().any(|operation| matches!(
                operation.kind,
                terminal_psi::OperationKind::BoundaryCall { .. }
            )));
        }
        let entry = module.entry.unwrap();
        assert!(matches!(entry, TargetMachineCallable::Machine(_)));
        let scope = &module.scalars.scalar_applications.proof_scope;
        let root = scope.callable_declaration(entry).unwrap();
        let facts = scope
            .callable_headers
            .iter()
            .find(|(_, header)| header.declaration == root)
            .unwrap()
            .1
            .compiler_evaluation
            .as_ref()
            .unwrap();
        assert!(!facts.name.is_empty());
        assert_eq!(facts.custody, DeclarationCustody::Package(package()));
        assert_eq!(facts.invocation_refusal.as_deref(), Some(reason));
        program
            .source_selections()
            .unwrap()
            .admit(
                view,
                &psi_authorization::selection_questions::SelectionAuthorities {
                    build: None,
                    product: None,
                },
            )
            .unwrap();
        let providers =
            psi_provider_selections::admit_provider_execution_installation(view, &[]).unwrap();
        let refusal = build_model::admission::admit_compiler_evaluation(
            view,
            None,
            root,
            providers,
            DeclarationCustody::Package(package()),
            None,
        )
        .unwrap_err();
        assert_eq!(
            refusal, reason,
            "the same accepted artifact remains unavailable for pure invocation"
        );
    }
}

#[path = "../../../../../../../../tests/support/frontend.rs"]
mod frontend_fixture;

#[test]
fn package_review_keeps_the_requirement_of_a_const_generic_trait() {
    let source = typed(
        r#"
public boundary trait Reading<const Tag: u64> {
    machine total() -> u64 reaches none ensures result >= 1000u64;
    machine tagged<const Limit: u64>(value: u64) -> u64 reaches none requires value >= Limit ensures result >= Tag;
}
machine build() {}
"#,
    );
    let owner = source
        .traits()
        .iter()
        .find(|row| row.name.as_str() == "Reading")
        .unwrap();
    let requirements = source.trait_machine_signatures(owner);
    assert_eq!(requirements.len(), 2);
    let declarations = [(requirements[0].symbol, 0), (requirements[1].symbol, 1)];
    let accepted = accepted_frontier(source, terminal_codec::TerminalPublication::Portable)
        .expect("check the unapplied trait");
    for (declaration, parameter_count) in declarations {
        let review = accepted
            .requirement_review(declaration)
            .expect("review the public declaration");
        assert_eq!(review.parameter_types.len(), parameter_count);
        assert_eq!(review.service_reach.as_deref(), Some([].as_slice()));
    }
}

#[test]
fn public_requirement_borrows_keep_their_source_parameter_positions() {
    let source = typed(
        r#"
public trait ReadValues {
    machine pick<'a, 'b>(count: u64, first: @'a u64, flag: bool, second: @'b u64) -> @'b u64;
}
machine build() {}
"#,
    );
    let owner = source
        .traits()
        .iter()
        .find(|row| row.name.as_str() == "ReadValues")
        .unwrap();
    let declaration = source.trait_machine_signatures(owner)[0].symbol;
    let accepted = accepted_frontier(source, terminal_codec::TerminalPublication::Portable)
        .expect("compile the public trait");
    let review = accepted
        .requirement_review(declaration)
        .expect("read its checked requirement");
    assert_eq!(review.structural_parameter_positions, [1, 3]);
    assert_eq!(
        review.result_lifetimes,
        [terminal_psi::DeclaredResultLifetime {
            inputs: vec![terminal_psi::BoundaryLifetimeDependency::Referent {
                argument_index: 1,
                access: terminal_psi::StructuralAccess::SharedBorrow,
            }],
            results: vec![vec![]],
        }]
    );
}

#[test]
fn a_requirement_keeps_each_projected_result_tied_to_its_own_input_lifetime() {
    use terminal_psi::{
        BoundaryLifetimeDependency, DeclaredResultLifetime, LifetimeMember, StructuralAccess,
    };
    let source = typed(
        r#"
data Pair<'a, 'b> { first: @'a u64; second: @'b u64; }
data Bundle<'a, 'b> { entries: [Pair<'a, 'b>; 2]; }
public trait Transport {
    machine exchange<'a, 'b>(count: u64, bundle: Bundle<'a, 'b>) -> Pair<'b, 'a>;
}
machine build() {}
"#,
    );
    let owner = source
        .traits()
        .iter()
        .find(|row| row.name.as_str() == "Transport")
        .unwrap();
    let declaration = source.trait_machine_signatures(owner)[0].symbol;
    let accepted =
        accepted_frontier(source, terminal_codec::TerminalPublication::Portable).unwrap();
    let review = accepted.requirement_review(declaration).unwrap();
    assert_eq!(review.structural_parameter_positions, [1]);
    let field = |name: &str| LifetimeMember::Field(name.to_owned());
    let group = |input: &str, result: &str| DeclaredResultLifetime {
        inputs: vec![BoundaryLifetimeDependency::Stored {
            argument_index: 0,
            access: StructuralAccess::SharedBorrow,
            path: vec![field("entries"), LifetimeMember::AllElements, field(input)],
        }],
        results: vec![vec![field(result)]],
    };
    assert_eq!(
        review.result_lifetimes,
        [group("first", "second"), group("second", "first")]
    );
}

#[test]
fn a_reached_boundary_member_keeps_its_qualified_formal_for_package_review() {
    let source = typed(
        r#"
public domain [u8]::Path;
public boundary trait Files {
    machine create(path: @[u8] in Path) -> i32 reaches none;
    machine unused(path: @[u8] in Path) -> i32 reaches none;
}
machine build(path: @[u8] in Path) -> i32 reaches Files invokes Files {
    Files::create(path)
}
"#,
    );
    let files = source
        .traits()
        .iter()
        .find(|row| row.name.as_str() == "Files")
        .unwrap();
    let signatures = source.trait_machine_signatures(files);
    let (create, unused) = (signatures[0].symbol, signatures[1].symbol);
    let path = source
        .domain_definitions()
        .iter()
        .find(|domain| domain.name.as_str() == "[u8]::Path")
        .unwrap()
        .symbol;
    let accepted =
        accepted_frontier_with_subjects(source, terminal_codec::TerminalPublication::Portable, &[])
            .expect("check the entry and its dependency closure");
    let review = accepted.requirement_review(create).unwrap();
    let [(0, qualification)] = review.parameter_qualifications.as_slice() else {
        panic!("create's path parameter retains its declared qualification");
    };
    assert_eq!(qualification.declaration, path);
    assert!(accepted.requirement_review(unused).is_err());
}

#[test]
fn a_plain_integer_and_a_lookalike_enum_cannot_select_a_provider() {
    let prelude = provider_selection_prelude();
    for operand in ["7u64", "CustomMode::Independent"] {
        let source = format!(
            "data CustomMode [copy] {{ case Independent; }}
             machine build(builder: @mutable Build) {{
                 Build::select_provider::<Probe, Candidate>(builder, {operand});
             }}"
        );
        let typed = typed_with_prelude(&source, &prelude);
        let refused = accepted_frontier(typed, terminal_codec::TerminalPublication::Invocation)
            .and_then(|checked| {
                checked.produce(
                    TerminalProductionCustody::default(),
                    &mut CompileTimings::default(),
                )
            })
            .expect_err("only the exact Build vocabulary can choose a target or composition mode");
        assert!(
            refused.iter().any(|diagnostic| diagnostic
                .to_string()
                .contains("BuildTarget or CompositionMode")),
            "{operand}: {refused:?}"
        );
    }
}
