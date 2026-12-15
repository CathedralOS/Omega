//! Runtime providers belong to one complete publication, even if another
//! publication keeps its entry, executable semantics and every provider.
use super::*;
use product_publication::RetainedPsiProgram;

#[test]
fn cohort_providers_require_the_original_publication() {
    let profile = TargetProfile::WindowsX64;
    let path = fixture_repository::root()
        .join("tests/fixtures/providers/run/native_boundary_supply/main.omg");
    let project = open_project(&path, &[profile]);
    let stage = project.product_stage(&[profile]).unwrap();
    let Artifact::Runtime(product) = compiler::compile(
        CompileRequest::Runtime {
            program: stage.program(profile, vec![]).unwrap(),
            entry_memory: &[],
        },
        Default::default(),
    )
    .unwrap()
    .artifact
    else {
        panic!("expected a runtime program")
    };
    let artifact = product.artifact().unwrap();
    let provisions = product.runtime_provisions().unwrap();
    assert!(!provisions.host().is_empty());
    let original = Arc::new(CanonicalTerminalArtifact::from_bytes(&artifact.to_bytes()).unwrap());
    let retained = |image| RetainedPsiProgram::from_cohort_parts(image, Some(provisions.clone()));

    let live = retained(Arc::clone(&original)).into_loaded().unwrap();
    let spilled = retained(Arc::clone(&original)).spill().unwrap();
    let reloaded = spilled.reload().unwrap();
    for program in [&live, &reloaded] {
        assert_eq!(program.psi_artifact().to_bytes(), original.to_bytes());
        let execution = program.runtime_provisions().unwrap();
        assert!(execution.matches_artifact(&original));
        assert_eq!(execution.entry(), provisions.entry());
    }

    // Change only the optional debug section. The same semantic fingerprint
    // cannot authorize this distinct manifest with the old provider plan.
    let debug = terminal_codec::TerminalDebugMap {
        semantic: original.view().identity(),
        files: Vec::new(),
        sites: Vec::new(),
    };
    let changed = CanonicalTerminalArtifact::from_closed_parts(
        original.view().closed_module().clone(),
        original.optimization().clone(),
        original.debug_bytes().is_none().then_some(&debug),
    )
    .unwrap()
    .with_publication(
        Arc::clone(original.publication_metadata().unwrap()),
        original.published_evidence().cloned(),
    )
    .unwrap();
    let changed = Arc::new(CanonicalTerminalArtifact::from_bytes(&changed.to_bytes()).unwrap());
    assert_eq!(changed.semantic_bytes(), original.semantic_bytes());
    assert_ne!(
        changed.manifest().identity(),
        original.manifest().identity()
    );
    terminal_codec::admit_psi_publication(changed.semantic_module()).unwrap();
    assert!(!provisions.execution().matches_artifact(&changed));

    let direct = retained(Arc::clone(&changed)).into_loaded().err();
    let disk = retained(changed).spill().err();
    let expected = Some("cohort runtime provisions name another Psi publication");
    assert_eq!((direct.as_deref(), disk.as_deref()), (expected, expected));
}
