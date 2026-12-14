//! Source-produced helper calls reach the real Build host with separate sites.
//! The test supplies a host-owned receiver and calls the actual host adapter;
//! it does not run ordinary Build activation or the interpreted source body.

use super::*;
use terminal_interpreter::{TerminalEffectWait, TerminalScalarValue};

const PRELUDE: &str = r#"
public data Build { marker: u64; }
public boundary trait BuildBindingOperations {
    machine prepare(builder: @Build) -> u64 reaches none;
    machine bind(activation: u64) reaches none;
}
public machine build_selection_receiver<'activation>(builder: @'activation mutable Build) -> @'activation mutable Build {
    builder
}
"#;

const BUILD: &str = r#"
use main.omg as entries;
machine build(builder: @mutable Build) {
    first(builder);
    second(builder);
}
machine first(builder: @mutable Build) {
    Build::bind(builder, linux_x86_64::ProgramEntry, |entries|::one);
}
machine second(builder: @mutable Build) {
    Build::bind(builder, windows_x86_64::ProgramEntry, |entries|::two);
}
"#;

fn produce(build: &str) -> source_compiler::publication::ProducedTerminalProgram {
    let package = semantic_vocabulary::PackageKeyIdentity::from_digest([7; 32]).unwrap();
    let mut sources = source_compiler::representations::source_inputs::SourceMap::default();
    let mut syntax = None;
    let mut ids = Vec::new();
    // The compiler admits the Build prelude with its own coordinate as both
    // path and root and no package owner, so it is no file of `package`.
    for (path, root, owner, text, origin, scope) in [
        (
            "package/build.omg",
            "package",
            Some(package),
            build,
            source_admission::SourceOrigin::User,
            source_provenance::DependencyScope::Build,
        ),
        (
            source_admission::source_identity::BUILD_PRELUDE_ROOT,
            source_admission::source_identity::BUILD_PRELUDE_ROOT,
            None,
            PRELUDE,
            source_admission::SourceOrigin::Toolchain,
            source_provenance::DependencyScope::Build,
        ),
        (
            "package/main.omg",
            "package",
            Some(package),
            "machine one() {} machine two() {}",
            source_admission::SourceOrigin::User,
            source_provenance::DependencyScope::Product,
        ),
    ] {
        let id = sources
            .add_checked_instance(
                path.into(),
                text,
                root.into(),
                owner,
                origin,
                source_admission::SourceResolutionStratum::Base,
                scope,
            )
            .source_id;
        ids.push(id);
        let tokens = crate::build_execution::frontend_fixture::Lexer::new(text)
            .tokenize()
            .unwrap();
        match &mut syntax {
            None => {
                syntax = Some(
                    crate::build_execution::frontend_fixture::parse_syntax_trees_with_id(
                        id, &tokens,
                    )
                    .unwrap(),
                )
            }
            Some(syntax) => {
                crate::build_execution::frontend_fixture::parse(syntax, id, &tokens).unwrap();
            }
        }
    }
    let mut request =
        source_compiler::test_support::resolution::ResolutionRequest::new(syntax.unwrap());
    request.sources = Some(Arc::new(sources));
    request.top_level_bindings = vec![
        source_compiler::representations::source_symbols::SourceScopedTopLevelBinding::new(ids[0], ids[1], "Build"),
        source_compiler::representations::source_symbols::SourceScopedTopLevelBinding::product_file_import(
            ids[0], ids[2], "entries",
        ),
    ];
    let resolved =
        source_compiler::test_support::resolution::test_support::resolve_complete(request).unwrap();
    let typed =
        source_compiler::test_support::typing::lower_symbol_resolved_trees(&resolved).unwrap();
    let entry = typed
        .machines()
        .iter()
        .find(|machine| machine.name.as_str() == "build")
        .unwrap()
        .symbol;
    let prepared =
        source_compiler::test_support::preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
    let accepted = source_compiler::test_support::judge_terminal_source(
        prepared,
        source_compiler::test_support::TerminalSourceCompilation {
            declaration_metadata: &[],
            entries: &[entry],
            subjects: &[Some(package)],
            purpose: source_provenance::DependencyScope::Build,
            selected: &[],
            calling: None,
            providers: None,
            bindings: &[],
            supplies: &[],
        },
        terminal_codec::TerminalPublication::Invocation,
    )
    .unwrap();
    accepted
        .produce(
            Default::default(),
            &mut source_compiler::CompileTimings::default(),
        )
        .unwrap()
}

fn effect(
    program: &source_compiler::publication::ProducedTerminalProgram,
    call: &TerminalBuildBindingCall,
    arguments: Vec<TerminalScalarValue>,
    structural_arguments: Vec<TerminalStructuralValue>,
) -> TerminalEffect {
    let boundary = program
        .view()
        .module()
        .boundary_machine(call.site.boundary)
        .unwrap();
    let block = program
        .view()
        .module()
        .machine(call.site.machine)
        .unwrap()
        .blocks
        .iter()
        .find(|block| {
            block
                .operations
                .iter()
                .any(|operation| operation.id == call.site.operation)
        })
        .expect("the actual emitted call's block")
        .id;
    TerminalEffect::BoundaryCall {
        float_evaluation: terminal_interpreter::float_result_policy::FloatEvaluation::CompileTime,
        site: TerminalEffectWait {
            program: program.view().custody_identity(),
            machine: call.site.machine,
            block,
            operation: call.site.operation,
            boundary: call.site.boundary,
        },
        arguments,
        byte_sequence_arguments: vec![None; structural_arguments.len()],
        structural_arguments,
        completion_receipts: Vec::new(),
        result: boundary.result.clone(),
    }
}

#[test]
fn source_helper_calls_authenticate_their_site_artifact_receiver_and_ticket() {
    let program = produce(BUILD);
    let view = program.view();
    let calls = program.build_bindings().calls_for(view).unwrap();
    assert_eq!(calls.len(), 4);
    let first = &calls[0];
    let structural_type = view
        .module()
        .boundary_machine(first.site.boundary)
        .unwrap()
        .structural_parameters[0]
        .structural_type;
    let receiver = TerminalStructuralValue::minted(1, structural_type, Vec::new());
    let host = TerminalBuildBindingHost::new(
        view,
        program.build_bindings(),
        program.build_requests(),
        receiver.clone(),
        None,
        Default::default(),
    )
    .unwrap();

    let signature =
        TerminalImportSignature::from(view.module().boundary_machine(first.site.boundary).unwrap());
    let mut adapter = host.adapter(signature);
    let mut wrong_machine = effect(&program, first, Vec::new(), vec![receiver.clone()]);
    let TerminalEffect::BoundaryCall { site, .. } = &mut wrong_machine else {
        unreachable!()
    };
    site.machine = match view.module().entry.unwrap() {
        terminal_psi::TargetMachineCallable::Machine(machine) => machine,
        _ => panic!("source entry is a machine"),
    };
    assert_ne!(site.machine, first.site.machine);
    assert!(
        adapter
            .handle_effect_result(&wrong_machine)
            .unwrap_err()
            .reason
            .contains("no source-issued designated operands")
    );

    let other = produce(BUILD);
    assert_eq!(view.identity(), other.view().identity());
    assert_ne!(view.custody_identity(), other.view().custody_identity());
    let mut wrong_artifact = effect(&program, first, Vec::new(), vec![receiver.clone()]);
    let TerminalEffect::BoundaryCall { site, .. } = &mut wrong_artifact else {
        unreachable!()
    };
    site.program = other.view().custody_identity();
    assert!(
        adapter
            .handle_effect_result(&wrong_artifact)
            .unwrap_err()
            .reason
            .contains("another accepted artifact")
    );

    let mut detached = receiver.clone();
    detached.opaque_identity += 1;
    assert!(
        adapter
            .handle_effect_result(&effect(&program, first, Vec::new(), vec![detached]))
            .unwrap_err()
            .reason
            .contains("original compiler-issued Build receiver")
    );
    drop(adapter);

    let mut previous: Option<source_compiler::publication::BuildCallSite> = None;
    let (pairs, remainder) = calls.as_chunks::<2>();
    assert!(remainder.is_empty());
    for [prepare, commit] in pairs {
        assert_eq!(prepare.action, TerminalBuildBindingOperation::Prepare);
        assert_eq!(commit.action, TerminalBuildBindingOperation::Bind);
        if let Some(previous) = previous {
            assert_ne!(previous.machine, prepare.site.machine);
            assert_eq!(previous.operation, prepare.site.operation);
            assert_eq!(previous.boundary, prepare.site.boundary);
        }
        previous = Some(prepare.site);
        let mut prepare_adapter = host.adapter(TerminalImportSignature::from(
            view.module()
                .boundary_machine(prepare.site.boundary)
                .unwrap(),
        ));
        let TerminalEffectResult::Scalar(ticket) = prepare_adapter
            .handle_effect_result(&effect(
                &program,
                prepare,
                Vec::new(),
                vec![receiver.clone()],
            ))
            .unwrap()
        else {
            panic!("prepare returns its activation ticket")
        };
        drop(prepare_adapter);
        let mut commit_adapter = host.adapter(TerminalImportSignature::from(
            view.module()
                .boundary_machine(commit.site.boundary)
                .unwrap(),
        ));
        let call = effect(&program, commit, vec![ticket], Vec::new());
        assert_eq!(
            commit_adapter.handle_effect_result(&call).unwrap(),
            TerminalEffectResult::Unit
        );
        assert!(
            commit_adapter
                .handle_effect_result(&call)
                .unwrap_err()
                .reason
                .contains("consumed or belongs to another request")
        );
    }
    let selected = host.take_executed().unwrap();
    let selected = selected
        .iter()
        .map(|selection| {
            let ExecutedBuildSelection::Entry(binding) = selection else {
                panic!("entry selection")
            };
            (binding.slot.as_str(), &binding.implementation)
        })
        .collect::<Vec<_>>();
    assert_eq!(
        selected,
        [
            (
                "linux_x86_64::ProgramEntry",
                &RootBindingSelection::AuthoredPath("|entries|::one".into())
            ),
            (
                "windows_x86_64::ProgramEntry",
                &RootBindingSelection::AuthoredPath("|entries|::two".into())
            ),
        ]
    );
}
