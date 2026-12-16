use super::*;
use crate::driver::judge_lowered_source;
use symbol_resolved_trees_to_typed_trees as typing;
use syntax_trees_to_symbol_resolved_trees as resolution;
use typed_trees_to_prepared_typed_trees as preparation;

fn deferred(
    text: &str,
) -> (
    typing::SeededTypingBase,
    resolution::DeferredResolvedFrontier,
    Arc<crate::source_inputs::SourceMap>,
) {
    let mut sources = crate::source_inputs::SourceMap::default();
    let id = sources
        .add("completion/main.omg".into(), text.to_owned())
        .source_id;
    let sources = Arc::new(sources);
    let tokens = crate::test_support::frontend_fixture::Lexer::new(text)
        .tokenize()
        .unwrap();
    let syntax =
        crate::test_support::frontend_fixture::parse_syntax_trees_with_id(id, &tokens).unwrap();
    let frontier = resolution::resolve(resolution::ResolutionRequest {
        syntax,
        sources: Some(Arc::clone(&sources)),
        top_level_bindings: Vec::new(),
        retained_base: None,
    })
    .unwrap();
    let typing =
        typing::lower_symbol_resolved_trees_to_seeded_base(frontier.shared_trees()).unwrap();
    (typing, frontier, sources)
}

#[test]
fn exact_projection_matches_direct_activation_and_refuses_changed_declarations() {
    let (typing, _, sources) = deferred("machine first() -> u64 { 1 }");
    let projected = typing.clone().into_prechecked_projection().unwrap();
    assert!(projected.matches(&sources));
    let mut catalogue = sources.as_ref().clone();
    let extra = catalogue
        .add("completion/next.omg".into(), "machine next() {}".into())
        .source_id;
    let current = Arc::new(catalogue.clone());
    catalogue.retain_selected_sources(|file| file.source_id != extra);
    let active = Arc::new(catalogue);
    let mut direct = typing;
    direct.replace_sources(Arc::clone(&active));
    let expected = direct
        .activate_sources(Arc::clone(&active), Arc::clone(&current), Vec::new())
        .unwrap();
    for _ in 0..2 {
        let reused = projected
            .clone()
            .activate(Arc::clone(&active), Arc::clone(&current), Vec::new())
            .unwrap();
        assert_eq!(expected, reused);
    }
    let (_, _, changed) = deferred("machine first() -> u64 { 2 }");
    assert!(!projected.matches(&changed));
    assert!(
        projected
            .clone()
            .activate(Arc::clone(&changed), changed, Vec::new())
            .is_err()
    );
    assert!(
        projected
            .activate(Arc::clone(&current), current, Vec::new())
            .is_err()
    );
}

#[test]
fn resolution_handoff_completes_each_batch_without_changing_its_predecessor() {
    let (mut typing, mut frontier, sources) = deferred(
        "machine first(value: u64) -> u64 { value } machine second(value: u64) -> u64 { value }",
    );
    frontier = frontier
        .with_prepared_allocations(typing.prepare_allocations().unwrap())
        .unwrap();
    let (activated, activation) = frontier.activate_sources(sources, Vec::new()).unwrap();
    frontier = activated;
    typing = typing.activate_body_completion(activation).unwrap();
    let root = frontier.trees().symbols.root();
    assert!(std::ptr::eq(
        typing.typed().symbols.get(root),
        frontier.trees().symbols.get(root),
    ));
    let pending: Vec<_> = frontier.pending_machines().collect();
    assert_eq!(pending.len(), 2);
    for selected in pending {
        frontier = frontier
            .with_prepared_allocations(typing.prepare_allocations().unwrap())
            .unwrap();
        let predecessor = typing.shared_resolved();
        let snapshot = predecessor.as_ref().clone();
        let completed = frontier.complete_machine_bodies(&[selected]).unwrap();
        (typing, frontier) = type_completed_bodies(typing, completed).unwrap();
        assert_eq!(predecessor.as_ref(), &snapshot);
        assert_eq!(typing.resolved(), frontier.trees());
    }
    assert_eq!(frontier.pending_machines().count(), 0);
    assert_eq!(typing.typed().machines.len(), 2);
}

#[test]
fn nonempty_selected_completion_retains_prior_refusal_rows() {
    use crate::source_state::deferred_refusals::DeferredRequest;

    let (mut typing, frontier, sources) = deferred(
        "machine length() -> u64 { 4 } \
         machine first() { let bytes: [u8; length()]; } \
         machine second() { let bytes: [u8; length()]; }",
    );
    let frontier = frontier
        .with_prepared_allocations(typing.prepare_allocations().unwrap())
        .unwrap();
    let (mut frontier, activation) = frontier.activate_sources(sources, Vec::new()).unwrap();
    typing = typing.activate_body_completion(activation).unwrap();
    let owner = |name: &str| {
        frontier
            .pending_machines()
            .find(|symbol| frontier.trees().symbols.name(*symbol) == name)
            .unwrap()
    };
    let first = owner("first");
    let second = owner("second");
    for selected in [first, second] {
        frontier = frontier
            .with_prepared_allocations(typing.prepare_allocations().unwrap())
            .unwrap();
        let predecessor = typing.clone();
        let completed = frontier.complete_machine_bodies(&[selected]).unwrap();
        (typing, frontier) = type_completed_bodies(typing, completed).unwrap();
        assert!(predecessor.typed().deferred_refusal(selected).is_none());
        let introduced: Vec<_> = typing.typed().deferred_refusals_of(selected).collect();
        assert!(introduced.iter().all(|row| row.declaration == selected));
        assert_eq!(
            introduced.iter().map(|row| row.request).collect::<Vec<_>>(),
            [
                DeferredRequest::TypeExpressionEvaluation,
                DeferredRequest::ArrayExtentEvaluation
            ]
        );
        PreCheckEvaluation::require_recorded_requests(typing.typed()).unwrap();
        for retained in &predecessor.typed().deferred_refusals {
            let successor = typing
                .typed()
                .deferred_refusals_of(retained.declaration)
                .find(|row| row.request == retained.request)
                .unwrap();
            assert!(std::ptr::eq(retained, successor));
        }
        assert_eq!(typing.resolved(), frontier.trees());
    }
    assert_eq!(typing.typed().deferred_refusals.len(), 4);
    assert_eq!(frontier.pending_machines().count(), 1);
}

#[test]
fn incremental_frontier_defer_matches_full_scan_and_refuses_recorded_work() {
    use crate::source_state::deferred_refusals::DeferredRequest;

    let (mut typing, frontier, sources) = deferred(
        "machine length() -> u64 { 4 } \
         machine first() { let bytes: [u8; length()]; } \
         machine second() { let bytes: [u8; length()]; }",
    );
    PreCheckEvaluation::defer_declared_requests(typing.typed_mut()).unwrap();
    let frontier = frontier
        .with_prepared_allocations(typing.prepare_allocations().unwrap())
        .unwrap();
    let (mut frontier, activation) = frontier.activate_sources(sources, Vec::new()).unwrap();
    typing = typing.activate_body_completion(activation).unwrap();
    let mut request_frontier = Some(DeferredRequestFrontier::capture(typing.typed()));
    let owner = |name: &str| {
        frontier
            .pending_machines()
            .find(|symbol| frontier.trees().symbols.name(*symbol) == name)
            .unwrap()
    };
    let first = owner("first");
    let second = owner("second");
    for selected in [first, second] {
        frontier = frontier
            .with_prepared_allocations(typing.prepare_allocations().unwrap())
            .unwrap();
        let completed = frontier.complete_machine_bodies(&[selected]).unwrap();
        (typing, frontier) =
            type_completed_bodies_with_frontier(typing, completed, &mut request_frontier).unwrap();
        let introduced: Vec<_> = typing
            .typed()
            .deferred_refusals_of(selected)
            .map(|row| row.request)
            .collect();
        assert_eq!(
            introduced,
            [
                DeferredRequest::TypeExpressionEvaluation,
                DeferredRequest::ArrayExtentEvaluation
            ]
        );
        PreCheckEvaluation::require_recorded_requests(typing.typed()).unwrap();
    }
    let incremental_rows: Vec<_> = typing
        .typed()
        .deferred_refusals
        .iter()
        .map(|row| (row.declaration, row.request))
        .collect();
    let mut full_typed = typing.typed().clone();
    full_typed.deferred_refusals.clear();
    PreCheckEvaluation::defer_declared_requests(&mut full_typed).unwrap();
    let full_rows: Vec<_> = full_typed
        .deferred_refusals
        .iter()
        .map(|row| (row.declaration, row.request))
        .collect();
    assert_eq!(incremental_rows, full_rows);

    let prior = DeferredRequestFrontier::capture(typing.typed());
    let mut with_recorded_work = typing.typed().clone();
    let expr = with_recorded_work
        .expression_table
        .iter_expressions()
        .next()
        .unwrap()
        .0;
    with_recorded_work
        .pending_const_range_endpoints
        .insert(expr);
    let refused =
        PreCheckEvaluation::defer_declared_requests_since(&mut with_recorded_work, prior, &[])
            .expect_err("recorded work outside declarations must still refuse on incremental pass");
    assert_eq!(
        refused[0].refusal_kind,
        Some(diagnostics::RefusalKind::Driver(
            DriverRefusalKind::DeferredEvaluationUnsupported
        ))
    );
}

#[test]
fn resolution_handoff_refuses_cross_paired_completion_and_activation() {
    let (typing, _, _) = deferred("machine first() -> u64 { 1 }");
    let (_, frontier, sources) = deferred("machine second() -> u64 { 2 }");
    let selected: Vec<_> = frontier.pending_machines().collect();
    let completed = frontier.clone().complete_machine_bodies(&selected).unwrap();
    let error = type_completed_bodies(typing.clone(), completed).unwrap_err();
    assert!(
        error.iter().any(|diagnostic| diagnostic
            .message
            .contains("incremental body completion does not match the previous resolved state")),
        "{error:?}"
    );
    let (_, activation) = frontier.activate_sources(sources, Vec::new()).unwrap();
    let error = typing.activate_body_completion(activation).unwrap_err();
    assert!(
        error.iter().any(|diagnostic| diagnostic
            .message
            .contains("incremental typing input does not match the recorded resolved predecessor")),
        "{error:?}"
    );
}

#[test]
fn completed_body_work_is_recorded_before_retained_source_activation() {
    use crate::source_state::deferred_refusals::DeferredRequest;

    let text = "machine length() -> u64 { 4 }\n\
                machine helper() { let bytes: [u8; length()]; }\n";
    let (mut typing, frontier, sources) = deferred(text);
    PreCheckEvaluation::defer_declared_requests(typing.typed_mut()).unwrap();
    let frontier = frontier
        .with_prepared_allocations(typing.prepare_allocations().unwrap())
        .unwrap();
    let (frontier, activation) = frontier.activate_sources(sources, Vec::new()).unwrap();
    typing = typing.activate_body_completion(activation).unwrap();
    let frontier = frontier
        .with_prepared_allocations(typing.prepare_allocations().unwrap())
        .unwrap();
    let helper = frontier
        .pending_machines()
        .find(|symbol| frontier.trees().symbols.name(*symbol) == "helper")
        .unwrap();
    assert!(typing.typed().deferred_refusal(helper).is_none());
    let completed = frontier.complete_machine_bodies(&[helper]).unwrap();
    let (typing, _) = type_completed_bodies(typing, completed).unwrap();

    PreCheckEvaluation::require_recorded_requests(typing.typed())
        .expect("new declaration-owned work is recorded before source activation");
    assert!(
        typing
            .typed()
            .deferred_refusals_of(helper)
            .any(|row| row.request == DeferredRequest::ArrayExtentEvaluation)
    );
    let unserved = typing.typed().deferred_refusal(helper).unwrap().request;
    let program = preparation::prepare_typed_trees(typing.typed().clone(), &[], &[]).unwrap();
    let refused = judge_lowered_source::judge_terminal_source(
        program,
        lowered_source_publication::Compilation {
            calling: None,
            providers: None,
            declaration_metadata: &[],
            entries: &[helper],
            subjects: &[],
            purpose: source_provenance::DependencyScope::Product,
            selected: &[],
            bindings: &[],
            supplies: &[],
        },
        terminal_codec::TerminalPublication::Invocation,
    )
    .expect_err("recording the request cannot admit the helper that needs its evaluation");
    assert!(
        refused
            .iter()
            .any(|diagnostic| diagnostic.message.contains(unserved.construct())),
        "{refused:?}"
    );
}

fn product_file_request(
    text: &str,
    purpose: source_provenance::DependencyScope,
) -> ResolveAndTypeRequest {
    let mut sources = crate::source_inputs::SourceMap::default();
    let id = sources
        .add_checked_instance(
            "program/main.omg".into(),
            text,
            "program".into(),
            Some(semantic_vocabulary::PackageKeyIdentity::from_digest([1; 32]).unwrap()),
            source_admission::SourceOrigin::User,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Product,
        )
        .source_id;
    crate::ParsedStageSources::parse(Arc::new(sources), vec![id], Vec::new())
        .unwrap()
        .into_request("linux_x86_64", purpose, id)
        .unwrap()
}

const UNUSED_HELPER: &str = "machine helper(value: u64) -> u64 { value + 1 }\n\
                             machine main() -> u64 { 0 }\n";

#[test]
fn a_product_typing_resolves_every_body_before_its_first_cohort() {
    use crate::source_state::machine::MachineBodyStatus;
    use source_provenance::DependencyScope;

    let mut timings = crate::CompileTimings::default();
    let product = product_file_request(UNUSED_HELPER, DependencyScope::Product)
        .prepare(&mut timings)
        .unwrap();
    assert_eq!(product.pending_machine_count(), 0);
    assert!(product.is_finalized());
    assert!(
        product
            .typed()
            .machines()
            .iter()
            .all(|machine| machine.body_status == MachineBodyStatus::Complete)
    );
    // A Build typing is retained for later Builds, so its Product bodies wait.
    let build = product_file_request(UNUSED_HELPER, DependencyScope::Build)
        .prepare(&mut timings)
        .unwrap();
    assert_eq!(build.pending_machine_count(), 2);

    let machines = |typed: &crate::source_state::TypedTrees| {
        let mut machines: Vec<_> = typed
            .machines()
            .iter()
            .map(|machine| (machine.name.as_str().to_owned(), machine.body_status))
            .collect();
        machines.sort_by(|left, right| left.0.cmp(&right.0));
        machines
    };
    let product = product.complete(&mut timings).unwrap();
    let build = build.complete(&mut timings).unwrap();
    assert_eq!(machines(&product.typed), machines(&build.typed));
}

#[test]
fn a_declarations_only_product_typing_leaves_product_bodies_deferred() {
    use crate::source_state::machine::MachineBodyStatus;
    use source_provenance::DependencyScope;

    let mut timings = crate::CompileTimings::default();
    let handoff = product_file_request(UNUSED_HELPER, DependencyScope::Product)
        .prepare_declarations(&mut timings)
        .unwrap();
    assert_eq!(handoff.pending_machine_count(), 2);

    // An explicit DeclarationEntryFiles request drops SyntaxTrees and
    // SymbolResolvedTrees immediately while leaving unrequested bodies deferred.
    let mut query = product_file_request(UNUSED_HELPER, DependencyScope::Product);
    query.body_demand = BodyDemandRequest::DeclarationEntryFiles(Vec::new());
    let finalized = query.prepare_declarations(&mut timings).unwrap();
    assert!(finalized.is_finalized());
    assert!(
        finalized
            .typed()
            .machines()
            .iter()
            .all(|machine| machine.body_status == MachineBodyStatus::Deferred)
    );
}

#[test]
fn prechecked_core_store_reuses_matching_key_and_rejects_mismatched_scope() {
    use source_provenance::DependencyScope;

    let mut sources = crate::source_inputs::SourceMap::default();
    let user_id = sources
        .add_checked_instance(
            "core_reuse_app/main.omg".into(),
            "machine entry_fn(x: u64) -> u64 { x }\n",
            "core_reuse_app".into(),
            Some(semantic_vocabulary::PackageKeyIdentity::from_digest([21; 32]).unwrap()),
            source_admission::SourceOrigin::User,
            source_admission::SourceResolutionStratum::Base,
            DependencyScope::Product,
        )
        .source_id;
    let _core_id = sources
        .add_checked_instance(
            "toolchain/core/helper.omg".into(),
            "machine core_used(x: u64) -> u64 { x + 1 }\n\
             machine core_unused(x: u64) -> u64 { x + 2 }\n",
            "toolchain".into(),
            None,
            source_admission::SourceOrigin::Toolchain,
            source_admission::SourceResolutionStratum::Base,
            DependencyScope::Product,
        )
        .source_id;
    let sources = Arc::new(sources);
    let make_req = |purpose: DependencyScope, helper_id: &'static str, targets: Vec<String>| {
        let mut req =
            crate::ParsedStageSources::parse(Arc::clone(&sources), vec![user_id], Vec::new())
                .unwrap()
                .into_request(helper_id, purpose, user_id)
                .unwrap();
        req.core_scope = PrecheckedCoreScope {
            optimizations: Default::default(),
            target_profiles: targets,
        };
        req
    };

    let mut timings = crate::CompileTimings::default();
    let first = make_req(
        DependencyScope::Product,
        "",
        vec!["linux_x86_64".to_owned()],
    )
    .prepare(&mut timings)
    .unwrap();
    let context_same = SourceContext {
        bindings: Vec::new(),
        declaration_scope: None,
        build_helper_identity: std::borrow::Cow::Borrowed(""),
        purpose: DependencyScope::Product,
    };
    let req_same = make_req(
        DependencyScope::Product,
        "",
        vec!["linux_x86_64".to_owned()],
    );
    assert!(
        core_store::load_prechecked_core(
            &req_same,
            &context_same,
            &super::BodyDemandRequest::Default
        )
        .is_some()
    );

    // BuildHelperSelection difference must miss PrecheckedCoreStore.
    let context_build = SourceContext {
        purpose: DependencyScope::Build,
        build_helper_identity: std::borrow::Cow::Borrowed("linux_x86_64"),
        ..context_same.clone()
    };
    let req_build = make_req(
        DependencyScope::Build,
        "linux_x86_64",
        vec!["linux_x86_64".to_owned()],
    );
    assert!(
        core_store::load_prechecked_core(
            &req_build,
            &context_build,
            &super::BodyDemandRequest::Default
        )
        .is_none()
    );

    // Different target_profile_set must miss PrecheckedCoreStore.
    let req_diff_target = make_req(
        DependencyScope::Product,
        "",
        vec!["linux_x86_64".to_owned(), "windows_x86_64".to_owned()],
    );
    assert!(
        core_store::load_prechecked_core(
            &req_diff_target,
            &context_same,
            &super::BodyDemandRequest::Default
        )
        .is_none()
    );

    // Warm activation reuses the stored PrecheckedCoreStore entry end to end.
    let warm = req_same.prepare(&mut timings).unwrap();
    assert_eq!(
        first.typed().machines().len(),
        warm.typed().machines().len()
    );

    // Relocated user package_root with identical logical filename and content still hits
    // and rebinds its live SourceMap paths.
    let mut relocated_sources = crate::source_inputs::SourceMap::default();
    let relocated_user = relocated_sources
        .add_checked_instance(
            "/tmp/omega-program-launch-relocated/core_reuse_app/main.omg".into(),
            "machine entry_fn(x: u64) -> u64 { x }\n",
            "/tmp/omega-program-launch-relocated/core_reuse_app".into(),
            Some(semantic_vocabulary::PackageKeyIdentity::from_digest([21; 32]).unwrap()),
            source_admission::SourceOrigin::User,
            source_admission::SourceResolutionStratum::Base,
            DependencyScope::Product,
        )
        .source_id;
    let _relocated_core = relocated_sources
        .add_checked_instance(
            "toolchain/core/helper.omg".into(),
            "machine core_used(x: u64) -> u64 { x + 1 }\n\
             machine core_unused(x: u64) -> u64 { x + 2 }\n",
            "toolchain".into(),
            None,
            source_admission::SourceOrigin::Toolchain,
            source_admission::SourceResolutionStratum::Base,
            DependencyScope::Product,
        )
        .source_id;
    let mut req_relocated = crate::ParsedStageSources::parse(
        Arc::new(relocated_sources),
        vec![relocated_user],
        Vec::new(),
    )
    .unwrap()
    .into_request("", DependencyScope::Product, relocated_user)
    .unwrap();
    req_relocated.core_scope = PrecheckedCoreScope {
        optimizations: Default::default(),
        target_profiles: vec!["linux_x86_64".to_owned()],
    };
    let reused_relocated = core_store::load_prechecked_core(
        &req_relocated,
        &context_same,
        &super::BodyDemandRequest::Default,
    )
    .expect("relocated staging root should hit stored PrecheckedCoreStore");
    let rebound_user = reused_relocated
        .typing
        .typed()
        .symbols
        .source_map()
        .unwrap()
        .get(relocated_user)
        .unwrap()
        .path
        .clone();
    assert_eq!(
        rebound_user,
        std::path::PathBuf::from("/tmp/omega-program-launch-relocated/core_reuse_app/main.omg")
    );
}

#[test]
fn demanded_lowering_prunes_unreachable_toolchain_declarations_while_keeping_authored() {
    use crate::source_state::references::{ComputationDependencyRows, DeclarationSelection};
    use source_provenance::DependencyScope;

    let pkg = semantic_vocabulary::PackageKeyIdentity::from_digest([22; 32]).unwrap();
    let mut sources = crate::source_inputs::SourceMap::default();
    let user_id = sources
        .add_checked_instance(
            "pruned_app/main.omg".into(),
            "use {toolchain}/core.omg as core;\n\
             machine authored_entry() -> u64 { |core|::used_helper(5) }\n\
             machine authored_unused() -> u64 { 99 }\n",
            "pruned_app".into(),
            Some(pkg),
            source_admission::SourceOrigin::User,
            source_admission::SourceResolutionStratum::Base,
            DependencyScope::Product,
        )
        .source_id;
    let core_id = sources
        .add_checked_instance(
            "toolchain/core.omg".into(),
            "public machine used_helper(x: u64) -> u64 { x + 1 }\n\
             public machine unused_helper(x: u64) -> u64 { x + 2 }\n",
            "toolchain".into(),
            None,
            source_admission::SourceOrigin::Toolchain,
            source_admission::SourceResolutionStratum::Base,
            DependencyScope::Product,
        )
        .source_id;
    let bindings = vec![
        crate::source_symbols::SourceScopedTopLevelBinding::file_import(user_id, core_id, "core"),
    ];
    let mut timings = crate::CompileTimings::default();
    let completed = crate::ParsedStageSources::parse(Arc::new(sources), vec![user_id], bindings)
        .unwrap()
        .into_request("", DependencyScope::Product, user_id)
        .unwrap()
        .prepare(&mut timings)
        .unwrap()
        .complete(&mut timings)
        .unwrap();
    let find_machine = |name: &str| {
        completed
            .typed
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == name)
            .map(|machine| machine.symbol)
            .expect("machine symbol")
    };
    let authored_entry = find_machine("authored_entry");
    let authored_unused = find_machine("authored_unused");
    let used_helper = find_machine("used_helper");
    let unused_helper = find_machine("unused_helper");

    let prepared = preparation::prepare_typed_trees(completed.typed, &[], &[]).unwrap();
    let deps = ComputationDependencyRows::of(prepared.trees());
    // Intentionally pass unused_helper in `selected` to verify pruning drops
    // unreachable `SourceOrigin::Toolchain` declarations not in `demanded`,
    // while keeping authored declarations (`authored_unused`) and demanded
    // toolchain declarations (`used_helper`).
    let demanded = Arc::new(
        DeclarationSelection::from_supplied_computation_roots(
            prepared.trees(),
            &deps,
            vec![authored_entry, authored_unused],
            &[],
        )
        .unwrap(),
    );
    assert!(demanded.contains(used_helper));
    assert!(!demanded.contains(unused_helper));

    let compilation = lowered_source_publication::Compilation {
        declaration_metadata: &[],
        entries: &[authored_entry],
        subjects: &[Some(pkg)],
        purpose: DependencyScope::Product,
        selected: &[unused_helper],
        bindings: &[],
        supplies: &[],
        calling: None,
        providers: None,
    };
    let lowered = prepared_typed_trees_to_lowered_program::lower(
        prepared_typed_trees_to_lowered_program::DemandedCompilationLowering {
            owner: prepared,
            compilation,
            publication: terminal_codec::TerminalPublication::Portable,
            demanded,
        },
    )
    .unwrap();
    let terminal_check_tables::compilation::TerminalCompilation::Prepared(prepared_comp) =
        lowered.program()
    else {
        panic!("expected prepared compilation");
    };
    let names: Vec<_> = prepared_comp
        .closure
        .as_ref()
        .unwrap()
        .machines
        .iter()
        .map(|(_, symbol)| {
            lowered
                .source()
                .owner
                .trees()
                .symbols
                .name(*symbol)
                .to_owned()
        })
        .collect();
    assert!(
        names.iter().any(|name| name == "authored_entry"),
        "{names:?}"
    );
    assert!(
        names.iter().any(|name| name == "authored_unused"),
        "{names:?}"
    );
    assert!(names.iter().any(|name| name == "used_helper"), "{names:?}");
    assert!(
        !names.iter().any(|name| name == "unused_helper"),
        "{names:?}"
    );
}

#[test]
fn base_reuse_survives_root_package_identity_change() {
    use source_provenance::DependencyScope;

    let build_sources = |path: &str, root: &str, pkg_byte: u8, body: &str| {
        let mut sources = crate::source_inputs::SourceMap::default();
        let user_id = sources
            .add_checked_instance(
                path.into(),
                body,
                root.into(),
                Some(semantic_vocabulary::PackageKeyIdentity::from_digest([pkg_byte; 32]).unwrap()),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                DependencyScope::Product,
            )
            .source_id;
        let _core_id = sources
            .add_checked_instance(
                "toolchain/core/base_reuse_helper.omg".into(),
                "machine shared_base_helper(x: u64) -> u64 { x + 7 }\n",
                "toolchain".into(),
                None,
                source_admission::SourceOrigin::Toolchain,
                source_admission::SourceResolutionStratum::Base,
                DependencyScope::Product,
            )
            .source_id;
        (Arc::new(sources), user_id)
    };

    let (sources_a, user_a) = build_sources(
        "/tmp/omega-program-launch-a/base_reuse_app/main.omg",
        "/tmp/omega-program-launch-a/base_reuse_app",
        31,
        "machine entry_a(x: u64) -> u64 { shared_base_helper(x) }\n",
    );
    let mut req_a = crate::ParsedStageSources::parse(sources_a, vec![user_a], Vec::new())
        .unwrap()
        .into_request("", DependencyScope::Product, user_a)
        .unwrap();
    req_a.core_scope = PrecheckedCoreScope {
        optimizations: Default::default(),
        target_profiles: vec!["linux_x86_64".to_owned()],
    };
    let mut timings = crate::CompileTimings::default();
    let compiled_a = req_a.prepare(&mut timings).unwrap();
    assert!(
        compiled_a
            .typed()
            .machines()
            .iter()
            .any(|m| compiled_a.typed().symbols.name(m.symbol) == "entry_a")
    );

    let (sources_b, user_b) = build_sources(
        "/tmp/omega-program-launch-b/base_reuse_app/main.omg",
        "/tmp/omega-program-launch-b/base_reuse_app",
        99,
        "machine entry_b(x: u64) -> u64 { shared_base_helper(x + 1) }\n",
    );
    let mut req_b = crate::ParsedStageSources::parse(sources_b, vec![user_b], Vec::new())
        .unwrap()
        .into_request("", DependencyScope::Product, user_b)
        .unwrap();
    req_b.core_scope = PrecheckedCoreScope {
        optimizations: Default::default(),
        target_profiles: vec!["linux_x86_64".to_owned()],
    };
    let context_b = SourceContext {
        bindings: Vec::new(),
        declaration_scope: None,
        build_helper_identity: std::borrow::Cow::Borrowed(""),
        purpose: DependencyScope::Product,
    };
    // Tier-1 misses because the root PackageKeyIdentity and user body differ.
    assert!(
        core_store::load_prechecked_core(&req_b, &context_b, &super::BodyDemandRequest::Default)
            .is_none()
    );
    // Preparing B reuses Tier-2 base instead of re-resolving toolchain sources and
    // intentionally skips storing a duplicate Tier-1 core entry.
    let compiled_b = req_b.clone().prepare(&mut timings).unwrap();
    assert!(
        compiled_b
            .typed()
            .machines()
            .iter()
            .any(|m| compiled_b.typed().symbols.name(m.symbol) == "entry_b")
    );
    assert!(
        compiled_b
            .typed()
            .machines()
            .iter()
            .any(|m| compiled_b.typed().symbols.name(m.symbol) == "shared_base_helper")
    );
    assert!(
        core_store::load_prechecked_core(&req_b, &context_b, &super::BodyDemandRequest::Default)
            .is_none(),
        "Tier-2 base reuse must skip writing redundant Tier-1 core entries"
    );
}

#[test]
fn declaration_entry_files_reuses_finalized_core_entry_and_distinguishes_entry_files() {
    use crate::source_state::machine::MachineBodyStatus;
    use source_provenance::DependencyScope;

    let mut sources = crate::source_inputs::SourceMap::default();
    let build_id = sources
        .add_checked_instance(
            "decl_handoff_cache/build.omg".into(),
            "machine entry_build() -> u64 { 1 }\n",
            "decl_handoff_cache".into(),
            Some(semantic_vocabulary::PackageKeyIdentity::from_digest([55; 32]).unwrap()),
            source_admission::SourceOrigin::User,
            source_admission::SourceResolutionStratum::Base,
            DependencyScope::Build,
        )
        .source_id;
    let product_id = sources
        .add_checked_instance(
            "decl_handoff_cache/lib.omg".into(),
            "machine product_helper(x: u64) -> u64 { x + 1 }\n",
            "decl_handoff_cache".into(),
            Some(semantic_vocabulary::PackageKeyIdentity::from_digest([55; 32]).unwrap()),
            source_admission::SourceOrigin::User,
            source_admission::SourceResolutionStratum::Base,
            DependencyScope::Product,
        )
        .source_id;
    let _core_id = sources
        .add_checked_instance(
            "toolchain/core/decl_handoff_helper.omg".into(),
            "machine core_decl_helper(x: u64) -> u64 { x }\n",
            "toolchain".into(),
            None,
            source_admission::SourceOrigin::Toolchain,
            source_admission::SourceResolutionStratum::Base,
            DependencyScope::Product,
        )
        .source_id;
    let sources = Arc::new(sources);
    let make_req = |entry_files: Vec<source_text::SourceId>| {
        let mut req = crate::ParsedStageSources::parse(
            Arc::clone(&sources),
            vec![build_id, product_id],
            Vec::new(),
        )
        .unwrap()
        .into_request("", DependencyScope::Product, product_id)
        .unwrap();
        req.core_scope = PrecheckedCoreScope {
            optimizations: Default::default(),
            target_profiles: vec!["linux_x86_64".to_owned()],
        };
        req.body_demand = BodyDemandRequest::DeclarationEntryFiles(entry_files);
        req
    };

    let mut cold_timings = crate::CompileTimings::enabled();
    let cold = make_req(vec![build_id])
        .prepare_declarations(&mut cold_timings)
        .unwrap();
    assert!(cold.is_finalized());
    assert!(
        cold_timings
            .phases()
            .iter()
            .any(|entry| entry.phase == stages::RESOLVE.label()),
        "cold declaration handoff must resolve"
    );
    let status_of = |checkpoint: &SourceTypingCheckpoint, name: &str| {
        checkpoint
            .typed()
            .machines()
            .iter()
            .find(|machine| checkpoint.typed().symbols.name(machine.symbol) == name)
            .map(|machine| machine.body_status)
    };
    assert_eq!(
        status_of(&cold, "entry_build"),
        Some(MachineBodyStatus::Complete)
    );
    assert_eq!(
        status_of(&cold, "product_helper"),
        Some(MachineBodyStatus::Deferred)
    );

    // A product needs complete bodies. It can retire the declaration base
    // without changing a live handoff or its independently cached result.
    let mut product = make_req(Vec::new());
    product.body_demand = BodyDemandRequest::ProductDemand {
        subject_files: vec![product_id],
        extra_files: Vec::new(),
        provider_conformances: Vec::new(),
    };
    let resolved = product
        .prepare(&mut crate::CompileTimings::default())
        .unwrap();
    assert_eq!(
        status_of(&resolved, "product_helper"),
        Some(MachineBodyStatus::Complete)
    );
    assert_eq!(
        status_of(&cold, "product_helper"),
        Some(MachineBodyStatus::Deferred)
    );

    // Positive twin: identical DeclarationEntryFiles request reuses the stored finalized entry.
    let mut warm_timings = crate::CompileTimings::enabled();
    let warm = make_req(vec![build_id])
        .prepare_declarations(&mut warm_timings)
        .unwrap();
    assert!(warm.is_finalized());
    assert!(
        warm_timings.phases().is_empty(),
        "warm declaration handoff should reuse the stored finalized entry without Psi 02/03: {:?}",
        warm_timings.phases()
    );
    assert_eq!(
        status_of(&warm, "entry_build"),
        Some(MachineBodyStatus::Complete)
    );
    assert_eq!(
        status_of(&warm, "product_helper"),
        Some(MachineBodyStatus::Deferred)
    );

    // Negative twin: different entry_files list must miss the cached entry and complete the new entry file.
    let mut other_timings = crate::CompileTimings::enabled();
    let other = make_req(vec![product_id])
        .prepare_declarations(&mut other_timings)
        .unwrap();
    assert!(other.is_finalized());
    assert!(
        other_timings
            .phases()
            .iter()
            .any(|entry| entry.phase == stages::RESOLVE.label()),
        "different DeclarationEntryFiles list must miss and re-resolve"
    );
    assert_eq!(
        status_of(&other, "entry_build"),
        Some(MachineBodyStatus::Deferred)
    );
    assert_eq!(
        status_of(&other, "product_helper"),
        Some(MachineBodyStatus::Complete)
    );
}

#[test]
fn release_retained_frontends_preserves_source_catalogue_for_rejoins() {
    let preparation = SourcePreparation::default();
    let package_root = std::path::PathBuf::from("rejoin_fixture");
    let source_path = package_root.join("build.omg");
    let source_text = "machine build() {}";
    let original_id = {
        let mut catalogue = preparation.catalogue().unwrap();
        let mut initial_selection = catalogue.admission.begin_selection();
        let admitted = catalogue
            .admission
            .admit_checked_instance(
                &mut initial_selection,
                source_path.clone(),
                source_text,
                package_root.clone(),
                None,
                source_files::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Build,
            )
            .unwrap();
        admitted.source_id
    };

    // Releasing Build-stage frontends during dependency validation must keep
    // the shared source catalogue intact so later target/product opening can
    // reselect files and record source rejoins against original coordinates.
    preparation.release_retained_frontends();
    let owner = semantic_vocabulary::PackageKeyIdentity::from_digest([7u8; 32]).unwrap();
    {
        let mut catalogue = preparation.catalogue().unwrap();
        let mut next_selection = catalogue.admission.begin_selection();
        let current_id = catalogue
            .admission
            .admit_checked_instance(
                &mut next_selection,
                source_path,
                source_text,
                package_root,
                Some(owner),
                source_files::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Build,
            )
            .unwrap()
            .source_id;
        assert_ne!(original_id, current_id);
        next_selection
            .retain_source_rejoin(original_id, current_id)
            .expect("source catalogue must retain original file across release_retained_frontends");
    }

    // Explicit `release_catalogue` drops the admitted catalogue entries once
    // project opening has finished.
    preparation.release_catalogue();
    assert!(preparation.catalogue().unwrap().admission.is_empty());
}
