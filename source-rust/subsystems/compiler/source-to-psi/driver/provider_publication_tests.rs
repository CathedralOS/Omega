// The native planner and synchronization tests consume these portable programs.
#[path = "../../../../../tests/support/provider_choice_programs.rs"]
mod programs;

use crate::declaration_selection::{
    BuildOperation, ExecutedProductSelection, ProductDeclarationOperand, ProductDeclarationRequest,
};
use crate::source_inputs::SourceMap;
use crate::source_symbols::SourceScopedTopLevelBinding;
use crate::{CompileTimings, ParsedStageSources, StageSource};
use semantic_vocabulary::{PackageKeyIdentity, source_selections::ProductTarget};
use source_admission::{SourceOrigin, SourceResolutionStratum};
use source_provenance::DependencyScope;
use source_text::{SourceSpan, Span};
use std::sync::Arc;

const PROVIDERS: &str = "public boundary trait Service {
    machine go() reaches none;
}
public Native satisfies Service { machine go() reaches none {} }
public Other satisfies Service { machine go() reaches none {} }
";
const REACHED: &str = "use provider.omg as service; machine main() { |service|::Service::go(); }";

fn parse_program(main: &str, package: PackageKeyIdentity) -> (ParsedStageSources, SourceSpan) {
    const BUILD: &str = "machine build() {}";
    let mut files = SourceMap::default();
    let mut add = |name: &str, text: &str, origin, scope| {
        files
            .add_checked_instance(
                name.into(),
                text,
                "program".into(),
                Some(package),
                origin,
                SourceResolutionStratum::Base,
                scope,
            )
            .source_id
    };
    let entry = add(
        "program/main.omg",
        main,
        SourceOrigin::User,
        DependencyScope::Product,
    );
    let providers = add(
        "program/provider.omg",
        PROVIDERS,
        SourceOrigin::Toolchain,
        DependencyScope::Product,
    );
    let build = add(
        "program/build.omg",
        BUILD,
        SourceOrigin::User,
        DependencyScope::Build,
    );
    let parsed = ParsedStageSources::parse(
        Arc::new(files),
        vec![entry, providers, build],
        vec![SourceScopedTopLevelBinding::file_import(
            entry, providers, "service",
        )],
    )
    .unwrap();
    let start = BUILD.find("build").unwrap();
    let author = SourceSpan::new(build, Span::new(start, start + "build".len()));
    (parsed, author)
}

// The test starts with the choice settled by Build for one target. The
// production driver resolves both operands and publishes the selected body.
fn publish(main: &str, selection: Option<(&str, ProductTarget)>) -> crate::PublishedPsi {
    let package = PackageKeyIdentity::from_digest([1; 32]).unwrap();
    let (parsed, build_span) = parse_program(main, package);
    let activation = source_admission::RetainedDeclaration::from_source_occurrence(
        parsed.files.get(build_span.source_id).unwrap().clone(),
        build_span.span,
        symbols::SymbolKind::Machine,
    );
    let executed = selection.map(|(provider, target)| ExecutedProductSelection {
        request: Arc::new(ProductDeclarationRequest {
            operation: BuildOperation::ProviderSelection,
            source_span: build_span,
            operands: ["Service", provider]
                .map(|path| ProductDeclarationOperand {
                    path: Box::from(path),
                    application: None,
                    source_span: build_span,
                })
                .into(),
        }),
        target: Some(target),
        selecting_machine: Some(build_span),
        composition: None,
        test_group: None,
        static_environment: None,
    });
    let declared = executed.as_ref().map(|event| Arc::clone(&event.request));
    let targets = selection.map(|(_, target)| super::tests::standalone_target(target));
    let product = crate::compile_product::ProductSourceInputs {
        targets: targets.as_slice(),
        subject: Some(package),
        policy: crate::compile_product::ProductPolicyInputs {
            activation: Some(&activation),
            declared: declared.as_slice(),
            executed: executed.as_slice(),
            ..Default::default()
        },
        ..super::tests::standalone_product_inputs()
    };
    let stage = StageSource {
        parsed: std::sync::Arc::new(parsed),
        product,
    };
    let (artifact, _) = super::publish_stage(
        stage,
        super::ProductEntry::Inspection("main"),
        None,
        None,
        &mut CompileTimings::default(),
        None,
    )
    .unwrap();
    artifact
}

#[test]
fn provider_choice_publications_match_native_inputs() {
    let native = Some(("Native", ProductTarget::LinuxX86_64));
    let cases = [
        (programs::UNREACHED_DEFAULT, "machine main() {}", native),
        (
            programs::UNREACHED_HELPER,
            "machine helper() {} machine main() { helper(); }",
            native,
        ),
        (programs::REACHED_DEFAULT, REACHED, native),
        (
            programs::OVERRIDE,
            REACHED,
            Some(("Other", ProductTarget::LinuxX86_64)),
        ),
        (programs::MISSING, REACHED, None),
        (
            programs::FOREIGN_DEFAULT,
            REACHED,
            Some(("Native", ProductTarget::WindowsX86_64)),
        ),
    ];
    let published = cases.map(|(name, main, selection)| (name, publish(main, selection)));

    // Emit the full set before opening any file that a wire change may have retired.
    if let Some(directory) = std::env::var_os("OMEGA_PROVIDER_TEST_OUTPUT") {
        let directory = std::path::Path::new(&directory);
        for (name, artifact) in &published {
            let path = directory.join(name).with_extension("new.psi");
            std::fs::write(path, artifact.to_bytes()).unwrap();
        }
    }

    for (name, artifact) in published {
        let saved = programs::open(crate::test_support::fixture_repository::root(), name);
        assert_eq!(
            artifact.view().identity(),
            saved.view().identity(),
            "{name}"
        );
        assert!(artifact.to_bytes() == saved.to_bytes(), "{name} changed");
    }
}
