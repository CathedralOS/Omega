use super::dependency_reach::{ceiling_applications, resolve_deferred_services};
use super::native_supplies::native_supply_selection;
use super::root_selection::is_subject_root_file;
use super::*;

use semantic_vocabulary::PackageKeyIdentity;
use semantic_vocabulary::dependency_reach::{
    DependencyReach, DependencyServiceEdge, ExecutionReachPolicy,
};

#[test]
fn subject_root_file_excludes_dependency_packages_unless_reviewing_all() {
    let mut files = crate::source_inputs::SourceMap::default();
    let subject_pkg = PackageKeyIdentity::from_digest([1u8; 32]).expect("subject digest");
    let dependency_pkg = PackageKeyIdentity::from_digest([2u8; 32]).expect("dependency digest");
    let subject_id = files
        .add_with_metadata(
            std::path::PathBuf::from("subject.omg"),
            String::new(),
            std::path::PathBuf::from("."),
            Some(subject_pkg),
            source_admission::SourceOrigin::User,
        )
        .source_id;
    let dep_id = files
        .add_with_metadata(
            std::path::PathBuf::from("dep.omg"),
            String::new(),
            std::path::PathBuf::from("."),
            Some(dependency_pkg),
            source_admission::SourceOrigin::User,
        )
        .source_id;
    let anon_id = files
        .add_with_metadata(
            std::path::PathBuf::from("anon.omg"),
            String::new(),
            std::path::PathBuf::from("."),
            None,
            source_admission::SourceOrigin::User,
        )
        .source_id;
    let subject_file = files.get(subject_id).unwrap();
    let dep_file = files.get(dep_id).unwrap();
    let anon_file = files.get(anon_id).unwrap();

    assert!(is_subject_root_file(subject_file, Some(subject_pkg), false));
    assert!(!is_subject_root_file(dep_file, Some(subject_pkg), false));
    assert!(is_subject_root_file(dep_file, Some(subject_pkg), true));
    assert!(is_subject_root_file(anon_file, None, false));
    assert!(!is_subject_root_file(dep_file, None, false));
}

#[test]
fn service_ceiling_requires_a_unique_parent_identity() {
    use semantic_vocabulary::ServiceId;
    use terminal_psi::{ServiceDeclaration, TerminalIdentityTableBuilder, TerminalModule};
    let mut module = TerminalModule::declarations();
    let mut names = TerminalIdentityTableBuilder::default();
    let parent = ServiceId::new(1).unwrap();
    let child = ServiceId::new(2).unwrap();
    let parent_identity = names.intern("Parent");
    module.interfaces.services = vec![
        ServiceDeclaration {
            id: parent,
            identity: parent_identity,
            parents: Vec::new(),
        },
        ServiceDeclaration {
            id: child,
            identity: names.intern("Child"),
            parents: vec![parent],
        },
    ];
    module.identities = names.build();
    let applications =
        |module: &TerminalModule| ceiling_applications(module, module.service(child).unwrap());
    assert_eq!(applications(&module).unwrap(), ["Child", "Parent"]);
    module.interfaces.services.push(ServiceDeclaration {
        id: ServiceId::new(3).unwrap(),
        identity: parent_identity,
        parents: Vec::new(),
    });
    assert!(applications(&module).is_err());
}

#[test]
fn native_supply_requires_exact_formation_and_service_commitments() {
    use crate::declaration_selection::{
        BuildOperation, NativeBindingFormation, ProductDeclarationOperand,
        ProductDeclarationRequest,
    };
    use native_binding_declarations::NativeBindingOrigin;
    use semantic_vocabulary::source_selections::ProductTarget;

    let package = PackageKeyIdentity::from_digest([7; 32]).unwrap();
    let request = Arc::new(ProductDeclarationRequest {
        source_span: Default::default(),
        operation: BuildOperation::NativeBinding,
        operands: vec![ProductDeclarationOperand {
            application: None,
            path: "Clock::now".into(),
            source_span: Default::default(),
        }]
        .into(),
    });
    let mut formation = NativeBindingFormation {
        request: request.clone(),
        author: Default::default(),
        author_package: Some(package),
        root_scope: true,
        declaration_path: "build".into(),
        callable_identity: "build(@mutable Build)".into(),
        source_occurrence_digest: [9; 32],
        resolution_stratum: source_admission::SourceResolutionStratum::Base,
    };
    let mut files = crate::source_inputs::SourceMap::default();
    let source = files
        .add_checked_instance(
            "pkg/clock.omg".into(),
            "public boundary trait Clock { machine now() -> u64 reaches none; }",
            "pkg".into(),
            Some(package),
            source_admission::SourceOrigin::User,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Product,
        )
        .source_id;
    let parsed =
        crate::ParsedStageSources::parse(Arc::new(files.clone()), vec![source], vec![]).unwrap();
    let mut resolution =
        syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(parsed.syntax.into_trees());
    resolution.sources = Some(Arc::new(files.clone()));
    let indexed = syntax_trees_to_symbol_resolved_trees::index_product_declarations(resolution);
    let mut services = native_binding_declarations::BoundaryServices::new(
        &indexed.ast,
        &indexed.dense_index,
        &indexed.side_table,
        &files,
    );
    let resolved = services.named(None, "Clock::now").unwrap();
    let commitment = resolved.service.commitment();
    let mut selection = SideTableNativeBindingSelection {
        supplier_package: Some(package),
        target: ProductTarget::LinuxX86_64,
        resolved,
        locator: semantic_vocabulary::NativeBindingLocator::Syscall { number: 1 },
        source_span: Default::default(),
        origin: NativeBindingOrigin::Local {
            request,
            author: formation.author,
        },
    };
    let schemas = Some(commitment);
    let forms = std::slice::from_ref(&formation);
    let local = native_supply_selection(&selection, forms, schemas).unwrap();
    assert_eq!(local.service_declaration, commitment);
    assert_eq!(
        local.source_occurrence_digest,
        formation.source_occurrence_digest
    );
    assert_eq!(
        local.producer.callable_identity.as_ref(),
        formation.callable_identity.as_ref()
    );
    assert_eq!(
        local.requirement_identity.as_ref(),
        application_identity::type_identity::package_declaration_identity(
            package,
            "clock.omg::Clock::now",
        )
    );
    assert!(native_supply_selection(&selection, &[], schemas).is_err());
    assert!(native_supply_selection(&selection, forms, None).is_err());
    assert!(
        native_supply_selection(&selection, &[formation.clone(), formation.clone()], schemas)
            .is_err()
    );
    assert!(native_supply_selection(&selection, forms, Some([1; 32])).is_err());
    formation.source_occurrence_digest = [0; 32];
    assert!(native_supply_selection(&selection, &[formation.clone()], schemas).is_err());
    formation.source_occurrence_digest = [12; 32];
    selection.origin = NativeBindingOrigin::Captured {
        source: formation.seal(package).unwrap(),
        requirement_identity: local.requirement_identity.clone(),
        service_declaration: commitment,
    };
    let captured = native_supply_selection(&selection, &[], None).unwrap();
    assert_eq!(captured.service_declaration, commitment);
    assert_eq!(captured.requirement_identity, local.requirement_identity);
    assert_eq!(captured.source_occurrence_digest, [12; 32]);
    if let NativeBindingOrigin::Captured {
        service_declaration,
        ..
    } = &mut selection.origin
    {
        *service_declaration = [0; 32];
    }
    assert!(native_supply_selection(&selection, &[], None).is_err());
}

#[test]
fn resolve_deferred_services_fast_paths_resolves_root_and_refuses_unresolved() {
    let root_key = PackageKeyIdentity::from_digest([1u8; 32]).unwrap();
    let child_key = PackageKeyIdentity::from_digest([2u8; 32]).unwrap();

    let unchanged_policy = Arc::new(ExecutionReachPolicy {
        root: Some(root_key),
        edges: vec![DependencyServiceEdge {
            requester: Some(root_key),
            package: child_key,
            alias: "child".into(),
            max_reach: DependencyReach::from_checked_services(["svc::clock".to_owned()]),
        }],
        ..Default::default()
    });
    let unchanged = resolve_deferred_services(Arc::clone(&unchanged_policy), &[], &[])
        .expect("policy without deferred services should succeed");
    assert!(Arc::ptr_eq(&unchanged_policy, &unchanged));

    let root_deferred = Arc::new(ExecutionReachPolicy {
        root: Some(root_key),
        edges: vec![DependencyServiceEdge {
            requester: Some(root_key),
            package: child_key,
            alias: "child".into(),
            max_reach: DependencyReach::default().with_deferred(["dep::Log".to_owned()]),
        }],
        ..Default::default()
    });
    let resolved = resolve_deferred_services(
        Arc::clone(&root_deferred),
        &[("dep::Log".to_owned(), vec!["app::log".to_owned()])],
        &[],
    )
    .expect("root deferred service should resolve");
    assert!(resolved.edges[0].max_reach.admits("app::log"));
    assert!(
        resolved.edges[0]
            .max_reach
            .deferred_service_paths()
            .next()
            .is_none()
    );

    let missing_err = resolve_deferred_services(root_deferred, &[], &[])
        .expect_err("missing root deferred service must fail");
    assert_eq!(
        missing_err[0].refusal_kind,
        Some(DriverRefusalKind::BuildRequestOperandInvalid.into())
    );

    let non_root_deferred = Arc::new(ExecutionReachPolicy {
        root: Some(root_key),
        edges: vec![DependencyServiceEdge {
            requester: Some(child_key),
            package: child_key,
            alias: "nested".into(),
            max_reach: DependencyReach::default().with_deferred(["dep::Log".to_owned()]),
        }],
        ..Default::default()
    });
    let non_root_err = resolve_deferred_services(
        non_root_deferred,
        &[("dep::Log".to_owned(), vec!["app::log".to_owned()])],
        &[],
    )
    .expect_err("non-root unresolved deferred service must fail");
    assert_eq!(
        non_root_err[0].refusal_kind,
        Some(DriverRefusalKind::BuildRequestOperandInvalid.into())
    );
}

#[test]
fn deferred_services_rejoin_only_the_requesters_own_declaration() {
    use semantic_vocabulary::dependency_reach::{
        DependencyReach, DependencyServiceDescription, DependencyServiceEdge, ExecutionReachPolicy,
    };
    let requester = PackageKeyIdentity::from_digest([2; 32]).unwrap();
    let supplier = PackageKeyIdentity::from_digest([3; 32]).unwrap();
    let path: Arc<str> = Arc::from("dep::Log");
    let mut policy = ExecutionReachPolicy {
        service_descriptions: vec![
            DependencyServiceDescription {
                requester: supplier,
                path: Arc::clone(&path),
                declaration: [3; 32],
            },
            DependencyServiceDescription {
                requester,
                path: Arc::clone(&path),
                declaration: [2; 32],
            },
        ],
        edges: vec![DependencyServiceEdge {
            requester: Some(requester),
            package: supplier,
            alias: "leaf".into(),
            max_reach: DependencyReach::default().with_deferred([Arc::clone(&path)]),
        }],
        ..Default::default()
    };
    let emitted = [
        ([2; 32], vec!["service#2".to_owned()]),
        ([3; 32], vec!["service#3".to_owned()]),
    ];
    let admitted = resolve_deferred_services(Arc::new(policy.clone()), &[], &emitted).unwrap();
    assert!(admitted.edges[0].max_reach.services().eq(["service#2"]));
    let unused = resolve_deferred_services(Arc::new(policy.clone()), &[], &emitted[1..]).unwrap();
    assert_eq!(unused.edges[0].max_reach, DependencyReach::default());
    policy.service_descriptions[0].requester = requester;
    assert!(resolve_deferred_services(Arc::new(policy), &[], &emitted).is_err());
}

#[test]
fn deferred_services_keep_each_edges_normalized_ceiling_past_sixteen_edges() {
    let child = PackageKeyIdentity::from_digest([2; 32]).unwrap();
    let mut edges = (0..17)
        .map(|index| DependencyServiceEdge {
            requester: None,
            package: child,
            alias: format!("child{index}").into(),
            max_reach: DependencyReach::default().with_deferred(["dep::Log".to_owned()]),
        })
        .collect::<Vec<_>>();
    edges[16].max_reach = DependencyReach::from_checked_services(["app::clock".to_owned()])
        .with_deferred(["dep::Log".to_owned(), "dep::Read".to_owned()]);
    let policy = Arc::new(ExecutionReachPolicy {
        edges,
        ..Default::default()
    });
    let services = [
        (
            "dep::Read".to_owned(),
            vec!["app::io".to_owned(), "app::read".to_owned()],
        ),
        (
            "dep::Log".to_owned(),
            vec!["app::io".to_owned(), "app::log".to_owned()],
        ),
    ];
    let missing = resolve_deferred_services(Arc::clone(&policy), &services[1..], &[])
        .expect_err("a missing service on the last edge must refuse the whole policy");
    assert!(missing[0].message.contains("child16"));
    assert!(missing[0].message.contains("dep::Read"));
    assert_eq!(
        policy.edges[0].max_reach.deferred_service_paths().next(),
        Some("dep::Log")
    );

    let allocation = Arc::as_ptr(&policy);
    let resolved = resolve_deferred_services(policy, &services, &[]).unwrap();
    assert_eq!(Arc::as_ptr(&resolved), allocation);
    for edge in &resolved.edges[..16] {
        assert!(edge.max_reach.services().eq(["app::io", "app::log"]));
    }
    assert!(resolved.edges[16].max_reach.services().eq([
        "app::clock",
        "app::io",
        "app::log",
        "app::read"
    ]));
}

fn prepare_logger_product(provider: &str) -> Result<SideTablePreparedProduct, Vec<Diagnostic>> {
    use crate::compile_product::entries::source_targets::SourceTarget;
    use crate::declaration_selection::{
        BuildOperation, ExecutedProductSelection, ProductDeclarationOperand,
        ProductDeclarationRequest, ProductEntryBinding, RootBindingSelection,
    };
    use semantic_vocabulary::source_selections::ProductTarget;
    use semantic_vocabulary::{ProgramEntrySchema, ProgramEntrySourceContract};
    use std::path::PathBuf;
    use std::sync::Arc;

    let build_source = "machine build() { }\n";
    let core_source = "public boundary trait ProgramEntry {\n    machine run() reaches none;\n}\n";
    let product_source = "\
public boundary trait Logger {
    machine log() reaches none;
}
data LoggerData { level: u32; }
public StdLogger satisfies Logger { machine log() {} }
machine main() { }
";
    let mut build_sources = crate::source_inputs::SourceMap::from_files(Vec::new());
    let mut build_file = build_sources
        .add_with_metadata(
            PathBuf::from("build.omg"),
            build_source.to_owned(),
            PathBuf::from("."),
            None,
            source_admission::SourceOrigin::User,
        )
        .clone();
    build_file.dependency_scope = source_provenance::DependencyScope::Build;
    let build_source_id = build_file.source_id;

    let mut sources = crate::source_inputs::SourceMap::from_files(vec![build_file]);
    let core_source_id = sources
        .add_with_metadata(
            PathBuf::from("core/entry.omg"),
            core_source.to_owned(),
            PathBuf::from("core"),
            None,
            source_admission::SourceOrigin::Toolchain,
        )
        .source_id;
    let product_source_id = sources
        .add_with_metadata(
            PathBuf::from("src/main.omg"),
            product_source.to_owned(),
            PathBuf::from("src"),
            None,
            source_admission::SourceOrigin::User,
        )
        .source_id;

    let mut syntax = syntax_trees::SyntaxTrees::default();
    let mut scratch = tokens::TokenScratch::default();
    for (source_id, text) in [
        (build_source_id, build_source),
        (core_source_id, core_source),
        (product_source_id, product_source),
    ] {
        let lexed = source_lexer::lex_unit_reusing(text, &mut scratch).expect("lex product source");
        source_parser::parse_with_shared_source(
            &mut syntax,
            source_id,
            source_admission::SlabStr::from(text),
            &lexed,
        )
        .expect("parse product source");
    }
    let resolved = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(
        syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(syntax),
    );
    assert!(resolved.is_ok(), "unexpected Stage 02 refusals");

    let build_span = source_text::SourceSpan::new(build_source_id, source_text::Span::new(8, 13));
    let provider_req = Arc::new(ProductDeclarationRequest {
        source_span: build_span,
        operation: BuildOperation::ProviderSelection,
        operands: vec![
            ProductDeclarationOperand {
                path: Box::from("Logger"),
                source_span: build_span,
                application: None,
            },
            ProductDeclarationOperand {
                path: Box::from(provider),
                source_span: build_span,
                application: None,
            },
        ]
        .into(),
    });
    let export_req = Arc::new(ProductDeclarationRequest {
        source_span: build_span,
        operation: BuildOperation::ProviderExport,
        operands: provider_req.operands.clone(),
    });
    let declared = vec![Arc::clone(&provider_req), Arc::clone(&export_req)];
    let executed = vec![
        ExecutedProductSelection {
            test_group: None,
            static_environment: None,
            target: Some(ProductTarget::LinuxX86_64),
            request: provider_req,
            selecting_machine: Some(build_span),
            composition: None,
        },
        ExecutedProductSelection {
            test_group: None,
            static_environment: None,
            target: None,
            request: export_req,
            selecting_machine: Some(build_span),
            composition: None,
        },
    ];
    let targets = vec![SourceTarget {
        name: "linux_x86_64",
        entry: ProgramEntrySourceContract {
            owner: "linux_x86_64",
            slot_name: "ProgramEntry",
            schema: ProgramEntrySchema::HostedApplication,
            semantic_arrival_requirement: "core::ProgramEntry::run",
            visible_parameters: &[],
        },
        boundary_schema: None,
        alternate_entries: Vec::new(),
        entry_contract: None,
        layout: None,
        address_model: None,
        cpu_feature_policies: None,
        numeric_support: language_core::float_operations::NumericTargetCapabilities {
            target: "linux_x86_64",
            operations: Vec::new(),
        },
    }];
    let root_binding_requests = vec![ProductEntryBinding {
        slot: Box::from("linux_x86_64::ProgramEntry"),
        implementation: RootBindingSelection::AuthoredPath(Box::from("main")),
        source_span: build_span,
    }];
    let activation = source_admission::RetainedDeclaration::from_source_occurrence(
        sources.get(build_source_id).unwrap().clone(),
        build_span.span,
        symbols::SymbolKind::Machine,
    );
    let inputs = ProductSourceInputs {
        reach_policy: Arc::new(ExecutionReachPolicy::default()),
        build_accounting: None,
        declaration_scope: None,
        build_host: ProductTarget::LinuxX86_64,
        targets: &targets,
        realization_targets: &["linux_x86_64"],
        calling_targets: &["linux_x86_64"],
        subject: None,
        root_binding_requests: &root_binding_requests,
        policy: ProductPolicyInputs {
            activation: Some(&activation),
            declared: &declared,
            executed: &executed,
            ..ProductPolicyInputs::default()
        },
        default_provider_selections: &[],
        native_bindings: Default::default(),
        optimizations: Default::default(),
        proof_index_expansion_terms: 0,
        automatic_discharge: crate::AutomaticDischargeMode::Default,
    };

    prepare_product_from_side_tables(
        &resolved.ast,
        &resolved.dense_index,
        &resolved.side_table,
        &sources,
        &inputs,
    )
}

#[test]
fn product_preparation_refuses_a_data_type_as_a_provider() {
    let errors = prepare_logger_product("LoggerData")
        .expect_err("a provider must be a named implementation");
    assert_eq!(
        errors[0].refusal_kind,
        Some(DriverRefusalKind::ProviderNotNamedImplementation.into())
    );
}

#[test]
fn prepare_product_from_side_tables_runs_end_to_end_without_typed_trees() {
    let prepared = prepare_logger_product("StdLogger")
        .expect("end-to-end side-table product preparation should succeed");

    assert_eq!(prepared.providers.len(), 1);
    assert_eq!(prepared.provider_exports.len(), 1);
    assert_eq!(prepared.root_bindings.len(), 1);
    assert_eq!(prepared.roster.external_roots.len(), 1);
    assert_eq!(prepared.roster.entry_shapes.len(), 1);
    assert_eq!(
        prepared.roster.entry_shapes[0].requirement_name.as_ref(),
        "run"
    );
    assert_eq!(prepared.roster.layout_scopes.len(), 1);
    assert_eq!(prepared.roster.provider_choices.selections.len(), 1);

    let scope = &prepared.roster.layout_scopes[0];
    assert_eq!(scope.target.as_ref(), "linux_x86_64");
    assert_eq!(scope.providers, prepared.providers);
    assert!(
        scope
            .entry_declarations
            .contains(&prepared.root_bindings[0].implementation_symbol)
    );
}

#[test]
fn admission_beside_publication_reaches_the_verdict_a_later_request_reaches() {
    let target = semantic_vocabulary::source_selections::ProductTarget::LinuxX86_64;
    let calling_targets = [target.canonical_name()];
    let source_targets = [crate::driver::tests::standalone_target(target)];
    let root = PackageKeyIdentity::from_digest([0x71; 32]).expect("fixture package key");
    let requester = PackageKeyIdentity::from_digest([0x72; 32]).expect("requesting package key");
    let contained = "machine main() -> u64 { 42u64 }";
    // The requester's empty ceiling admits no service this Product reaches.
    let excessive = "boundary trait Clock { machine read() -> u64 reaches Clock; }
        machine main() -> u64 reaches Clock { Clock::read() }";
    for (text, admitted) in [(contained, true), (excessive, false)] {
        for optimized in [true, false] {
            let mut stage = crate::driver::tests::standalone_stage(text);
            stage.product.subject = Some(root);
            stage.product.targets = &source_targets;
            stage.product.calling_targets = &calling_targets;
            stage.product.realization_targets = &calling_targets;
            stage.product.reach_policy = Arc::new(ExecutionReachPolicy {
                root: Some(root),
                edges: vec![DependencyServiceEdge {
                    requester: Some(requester),
                    package: root,
                    alias: "product".into(),
                    max_reach: DependencyReach::default(),
                }],
                ..Default::default()
            });
            if optimized {
                stage.product.optimizations = optimization::PsiOptimizationSelections::new([
                    optimization::PsiOptimization::ControlFlowCleanup,
                ])
                .expect("one optimization");
            }
            let compile = |admission| {
                compile_product(
                    &stage,
                    super::ProductEntry::Inspection("main"),
                    None,
                    &mut crate::CompileTimings::default(),
                    None,
                    &[],
                    admission,
                )
                .expect("admission never fails the shared source judgment")
            };
            let settled = compile(DependencyAdmission::BesidePublication {
                retain_reaches: true,
            });
            let settled_without_reaches = compile(DependencyAdmission::BesidePublication {
                retain_reaches: false,
            });
            let requested = compile(DependencyAdmission::OnRequest);
            // `prepare_for_portable_admission` withholds unpublishable ensures
            // before dependency admission, so both optimized and unoptimized
            // publications settle admission beside publication without
            // rehydrating the sealed module afterwards.
            assert_eq!(settled.settled_admissions.len(), 1);
            assert_eq!(settled_without_reaches.settled_admissions.len(), 1);
            assert!(settled_without_reaches.settled_reaches.is_empty());
            assert!(requested.settled_admissions.is_empty());
            let early = settled.admit_dependency_uses(&stage, &calling_targets);
            let early_without_reaches =
                settled_without_reaches.admit_dependency_uses(&stage, &calling_targets);
            let late = requested.admit_dependency_uses(&stage, &calling_targets);
            assert_eq!(early.is_ok(), admitted, "{early:?}");
            assert_eq!(early, late);
            assert_eq!(early_without_reaches, late);
            assert_eq!(settled.psi.to_bytes(), requested.psi.to_bytes());
            assert_eq!(
                settled_without_reaches.psi.to_bytes(),
                requested.psi.to_bytes()
            );
        }
    }
}

/// Compiles a multi-file Build + Product fixture with optional executed
/// `Build::export_mathematics` selections end-to-end through Stage 02 -> Policy
/// Admission -> Stage 03 -> Stage 04 -> Stage 05 -> Stage 06 -> Stage 07.
fn compile_math_export_product(
    build_source: &str,
    product_files: &[(&str, &str, PackageKeyIdentity)],
    subject: PackageKeyIdentity,
    export_operands: &[&str],
) -> Result<SideTableCompiledProduct, Vec<Diagnostic>> {
    use crate::declaration_selection::{
        BuildOperation, ExecutedProductSelection, ProductDeclarationOperand,
        ProductDeclarationRequest,
    };
    use semantic_vocabulary::source_selections::ProductTarget;
    use std::path::PathBuf;

    let foundation_source = std::str::from_utf8(bundled_declarations::bytes(
        language_core::bundled_files::BundledFile::CoreFoundation,
    ))
    .expect("bundled proof/foundation.omg is UTF-8");
    let core_root = PathBuf::from("core");
    let foundation_path = core_root
        .join(language_core::bundled_files::BundledFile::CoreFoundation.core_relative_path());

    let mut files = crate::source_inputs::SourceMap::from_files(Vec::new());
    let build_file = files
        .add_checked_instance(
            PathBuf::from("pkg/build.omg"),
            build_source,
            PathBuf::from("pkg"),
            Some(subject),
            source_admission::SourceOrigin::User,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Build,
        )
        .clone();
    let build_source_id = build_file.source_id;
    let foundation_source_id = files
        .add_checked_instance(
            foundation_path,
            foundation_source,
            core_root,
            None,
            source_admission::SourceOrigin::Toolchain,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Product,
        )
        .source_id;

    let mut selected_ids = vec![build_source_id, foundation_source_id];
    let mut product_entries = Vec::with_capacity(product_files.len());
    for &(relative_path, content, pkg) in product_files {
        let pkg_root = if pkg == subject {
            PathBuf::from("pkg")
        } else {
            PathBuf::from("dep")
        };
        let full_path = pkg_root.join(relative_path);
        let source_id = files
            .add_checked_instance(
                full_path,
                content,
                pkg_root,
                Some(pkg),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        selected_ids.push(source_id);
        product_entries.push((relative_path, source_id, pkg));
    }

    let mut top_level_bindings = Vec::new();
    for &(importer_path, importer_id, importer_pkg) in &product_entries {
        for &(target_path, target_id, target_pkg) in &product_entries {
            if importer_id == target_id || importer_path == target_path {
                continue;
            }
            if target_pkg != importer_pkg {
                let alias = target_path.strip_suffix(".omg").unwrap_or(target_path);
                top_level_bindings.push(
                    crate::source_symbols::SourceScopedTopLevelBinding::file_import(
                        importer_id,
                        target_id,
                        alias,
                    )
                    .from_dependency(Some((alias, target_pkg))),
                );
            }
        }
    }

    let parsed =
        crate::ParsedStageSources::parse(Arc::new(files.clone()), selected_ids, top_level_bindings)
            .expect("parse mathematical export fixture");

    let build_name_start = build_source
        .find("machine build")
        .expect("fixture defines `machine build`")
        + "machine ".len();
    let build_span = source_text::SourceSpan::new(
        build_source_id,
        source_text::Span::new(build_name_start, build_name_start + "build".len()),
    );
    let mut declared = Vec::with_capacity(export_operands.len());
    let mut executed = Vec::with_capacity(export_operands.len());
    for &operand_path in export_operands {
        let request = Arc::new(ProductDeclarationRequest {
            source_span: build_span,
            operation: BuildOperation::MathematicsExport,
            operands: vec![ProductDeclarationOperand {
                path: Box::from(operand_path),
                source_span: build_span,
                application: None,
            }]
            .into(),
        });
        declared.push(Arc::clone(&request));
        executed.push(ExecutedProductSelection {
            test_group: None,
            static_environment: None,
            target: None,
            request,
            selecting_machine: Some(build_span),
            composition: None,
        });
    }
    let activation = source_admission::RetainedDeclaration::from_source_occurrence(
        build_file,
        build_span.span,
        symbols::SymbolKind::Machine,
    );
    let stage = crate::StageSource {
        parsed: Arc::new(parsed),
        product: ProductSourceInputs {
            reach_policy: Arc::new(ExecutionReachPolicy::default()),
            build_accounting: None,
            declaration_scope: None,
            build_host: ProductTarget::LinuxX86_64,
            targets: &[],
            realization_targets: &[],
            calling_targets: &[],
            subject: Some(subject),
            root_binding_requests: &[],
            policy: ProductPolicyInputs {
                activation: Some(&activation),
                declared: &declared,
                executed: &executed,
                ..ProductPolicyInputs::default()
            },
            default_provider_selections: &[],
            native_bindings: Default::default(),
            optimizations: Default::default(),
            proof_index_expansion_terms: 0,
            automatic_discharge: crate::AutomaticDischargeMode::Default,
        },
    };
    compile_product_via_side_tables(&stage, None, &mut crate::CompileTimings::default())
}

#[test]
fn mathematics_only_package_exports_named_definitions_without_machines_or_carriers() {
    let package = PackageKeyIdentity::from_digest([0x31; 32]).unwrap();
    let build_source = "use cantor.omg as cantor;\nmachine build() { }\n";
    let cantor_source = "\
use {omega}/language/core/proof/foundation.omg as proof;

let private_step<u: |proof|::Level, A: |proof|::Type<u>>(value: A): A = value;

public let diagonal<u: |proof|::Level, A: |proof|::Type<u>>(value: A): A =
    private_step::<u, A>(value);

public let unrelated_definition<u: |proof|::Level, A: |proof|::Type<u>>(value: A): A = value;
";
    let compiled = compile_math_export_product(
        build_source,
        &[("cantor.omg", cantor_source, package)],
        package,
        &["|cantor|::diagonal"],
    )
    .expect("mathematics-only package with export_mathematics should compile cleanly");

    // Zero executable entry, zero dummy runtime machines, zero data carriers.
    let module = compiled.psi.semantic_module();
    assert!(module.entry.is_none());
    assert!(module.machines.is_empty());
    assert!(module.types.mathematical_carriers.is_empty());

    // Compacted shared signature carries ONLY `private_step` + `diagonal` (excludes `unrelated_definition`).
    let exports = compiled
        .named_mathematical_exports
        .as_ref()
        .expect("selected mathematical exports must populate CheckedNamedMathematicalExports");
    assert!(
        compiled
            .summary
            .closure()
            .named_mathematical_exports()
            .is_some()
    );
    assert_eq!(exports.declarations.len(), 2);
    assert!(exports.assumptions.is_empty());
    assert_eq!(exports.roots.len(), 1);
    let root = &exports.roots[0];
    assert_eq!(root.package_identity, Some(package));
    assert_eq!(root.module_path.as_ref(), "cantor.omg");
    assert_eq!(root.canonical_name.as_ref(), "diagonal");
    assert_eq!(root.declaration_index, 1);
    assert!(root.assumption_closure.is_empty());
    assert_ne!(root.source_content_digest, [0; 32]);

    // Zero-overhead fast path when Build selects no mathematical exports.
    let without_exports = compile_math_export_product(
        build_source,
        &[("cantor.omg", cantor_source, package)],
        package,
        &[],
    )
    .expect("package without mathematical exports should compile cleanly");
    assert!(without_exports.named_mathematical_exports.is_none());
    assert!(
        without_exports
            .summary
            .closure()
            .named_mathematical_exports()
            .is_none()
    );
}

#[test]
fn named_mathematical_exports_share_helpers_keep_same_type_roots_distinct_and_isolate_assumptions()
{
    let root_pkg = PackageKeyIdentity::from_digest([0x41; 32]).unwrap();
    let dep_pkg = PackageKeyIdentity::from_digest([0x42; 32]).unwrap();
    let build_source = "use theorems.omg as theorems;\nmachine build() { }\n";
    let helpers_source = "\
use {omega}/language/core/proof/foundation.omg as proof;

public boundary let dep_witness<u: |proof|::Level, A: |proof|::Type<u>>(
    inhabited: |proof|::Squash<A>
): A;

public boundary let dep_flag(): bool;

let private_discard(ignored: bool): bool = true;

public let shared_dep_helper(value: bool): bool = private_discard(value);

public let alias_flag(): bool = dep_flag();
";
    let theorems_source = "\
use {omega}/language/core/proof/foundation.omg as proof;
use helpers.omg as helpers;

let discard_first(unused: bool, kept: bool): bool = kept;

public let proof_second(value: bool): bool =
    discard_first(|helpers|::alias_flag(), |helpers|::shared_dep_helper(value));

public let proof_first(value: bool): bool =
    |helpers|::shared_dep_helper(value);

public let completely_unrelated(value: bool): bool = value;
";
    let compiled = compile_math_export_product(
        build_source,
        &[
            ("helpers.omg", helpers_source, dep_pkg),
            ("theorems.omg", theorems_source, root_pkg),
        ],
        root_pkg,
        &["|theorems|::proof_second", "|theorems|::proof_first"],
    )
    .expect("multi-root cross-package mathematical exports should compile cleanly");

    let exports = compiled
        .named_mathematical_exports
        .as_ref()
        .expect("expected CheckedNamedMathematicalExports");
    // Roots are sorted canonically: `proof_first` then `proof_second`.
    // Both share the exact same type (`bool -> bool`) yet stay independently addressable.
    assert_eq!(exports.roots.len(), 2);
    assert_eq!(exports.roots[0].canonical_name.as_ref(), "proof_first");
    assert_eq!(exports.roots[1].canonical_name.as_ref(), "proof_second");
    assert_ne!(
        exports.roots[0].declaration_index,
        exports.roots[1].declaration_index
    );

    // Compacted shared signature includes:
    // dep_flag, private_discard, shared_dep_helper, alias_flag, discard_first, proof_second, proof_first = 7 declarations
    // (excludes `dep_witness` and `completely_unrelated`!).
    assert_eq!(exports.declarations.len(), 7);
    // Only `dep_flag` is in the shared assumption table (excludes unused `dep_witness`).
    assert_eq!(exports.assumptions.len(), 1);
    match &exports.assumptions[0].identity {
        terminal_check_tables::mathematics::AssumptionIdentity::Declared {
            package_identity,
            module_path,
            canonical_name,
            source_content_digest,
        } => {
            assert_eq!(*package_identity, Some(dep_pkg));
            assert_eq!(module_path.as_ref(), "helpers.omg");
            assert_eq!(canonical_name.as_ref(), "dep_flag");
            assert_ne!(*source_content_digest, [0; 32]);
        }
        other => panic!("expected Declared assumption identity, got {other:?}"),
    }

    // `proof_first` has ZERO assumptions; `proof_second` retains `dep_flag` even though
    // `discard_first` erases its first argument under normalization and references it via `alias_flag`!
    assert!(exports.roots[0].assumption_closure.is_empty());
    assert_eq!(exports.roots[1].assumption_closure.len(), 1);
    assert_eq!(
        exports.roots[1].assumption_closure[0],
        exports.assumptions[0]
    );
}

#[test]
fn named_mathematical_exports_fail_closed_on_ineligible_or_transitively_ineligible_roots() {
    let package = PackageKeyIdentity::from_digest([0x51; 32]).unwrap();
    let build_source = "use bad.omg as bad;\nmachine build() { }\n";

    // Negative twin 1: directly ineligible selected root (`i32` / scalar comparison).
    let direct_bad = "\
public let bad_pred(value: i32): bool = value > 0;
";
    let direct_err = compile_math_export_product(
        build_source,
        &[("bad.omg", direct_bad, package)],
        package,
        &["|bad|::bad_pred"],
    )
    .err()
    .expect("ineligible selected mathematical export must fail closed");
    assert!(
        direct_err.iter().any(|diag| diag
            .message
            .contains("not representable in the mathematical kernel")),
        "unexpected diagnostic: {direct_err:?}"
    );

    // Negative twin 2: selected root depending on an ineligible private helper.
    let transitive_bad = "\
let private_bad(value: i32): bool = value > 0;
public let wrapper(value: i32): bool = private_bad(value);
";
    let transitive_err = compile_math_export_product(
        build_source,
        &[("bad.omg", transitive_bad, package)],
        package,
        &["|bad|::wrapper"],
    )
    .err()
    .expect("transitively ineligible selected mathematical export must fail closed");
    assert!(
        transitive_err.iter().any(|diag| diag
            .message
            .contains("not representable in the mathematical kernel")),
        "unexpected diagnostic: {transitive_err:?}"
    );
}

#[test]
fn mathematical_machine_references_are_checked_without_export_selection() {
    let package = PackageKeyIdentity::from_digest([0x61; 32]).unwrap();
    let build = "use statements.omg as statements; machine build() {}";
    let compile = |source: &str| {
        compile_math_export_product(build, &[("statements.omg", source, package)], package, &[])
    };
    let prelude = "use {omega}/language/core/proof/foundation.omg as proof;
        public machine flag() -> bool8 { true }";
    for statement in [
        "let private_unused(): bool8 = flag();",
        "let bad_bound(value: u64): |proof|::Strict<0> = embed(value) <= embed(flag());",
        "public let unexported(): bool8 = flag();",
        "public let bad_eq(): |proof|::Identity::<bool8>(true, false) = |proof|::reflexivity(flag());",
        "public let bad_eq(): |proof|::Identity::<bool>(true, false) = |proof|::reflexivity(flag());",
        "public let bad_eq(): |proof|::Identity::<bool8>(true, false) = |proof|::reflexivity(flag());
         public let dependent(): |proof|::Identity::<bool8>(true, false) = bad_eq();",
    ] {
        let errors = compile(&format!("{prelude}\n{statement}"))
            .err()
            .expect("an unsupported reference must refuse the product");
        assert!(
            errors.iter().any(|error| error.message.contains("machine `flag`")
                && error.message.contains("checked mathematical meaning")),
            "{statement}: {errors:?}"
        );
    }
    compile(&format!("{prelude}\nlet bounded(base: address, length: u64): |proof|::Strict<0> = embed(base) + embed(length) <= address::Bound;"))
        .expect("integer predicate formation uses the contract checker");
    compile(&format!("{prelude}\npublic let good_eq(): |proof|::Identity::<bool>(true, true) = |proof|::reflexivity(true);"))
        .expect("checked foundation calls remain available in unexported definitions");
}

#[test]
fn mathematical_machine_references_follow_only_required_dependencies() {
    let subject = PackageKeyIdentity::from_digest([0x62; 32]).unwrap();
    let dependency = PackageKeyIdentity::from_digest([0x63; 32]).unwrap();
    let helpers = "public machine flag() -> bool8 { true }
        let unsupported(): bool8 = flag();
        public let wrapper(): bool8 = unsupported();
        public let valid(): bool8 = true;";
    let compile = |source: &str| {
        compile_math_export_product(
            "use statements.omg as statements; machine build() {}",
            &[
                ("helpers.omg", helpers, dependency),
                ("statements.omg", source, subject),
            ],
            subject,
            &[],
        )
    };
    compile("use helpers.omg as helpers; let unused(): bool8 = |helpers|::valid();")
        .expect("unrelated dependency declarations are outside the subject");
    let errors = compile("use helpers.omg as helpers; let unused(): bool8 = |helpers|::wrapper();")
        .err()
        .expect("even a private unused root requires its transitive dependencies");
    assert!(
        errors
            .iter()
            .any(|error| error.message.contains("`unsupported`")
                && error.message.contains("machine `flag`")),
        "{errors:?}"
    );
}

#[test]
fn contract_mathematical_definitions_admit_structured_predicates_and_scalar_helpers_while_refusing_machines()
 {
    let package = PackageKeyIdentity::from_digest([0x64; 32]).unwrap();
    let build = "use contracts.omg as contracts; machine build() {}";
    let compile = |source: &str, exports: &[&str]| {
        compile_math_export_product(
            build,
            &[("contracts.omg", source, package)],
            package,
            exports,
        )
    };
    let valid_source = "\
use {omega}/language/core/proof/foundation.omg as proof;
public data Pair [copy] { a: u64; b: u64; }
public data Outer [copy] { first: Pair; second: Pair; }
public let bounded_pair(p: Pair): |proof|::Strict<0> = p.a < 100 && p.b < 200;
public let bounded_outer(o: Outer): |proof|::Strict<0> = bounded_pair(o.first) && bounded_pair(o.second);
let matches2<const Size: u64>(first: @[u8; Size], second: @[u8; Size], start: u64): |proof|::Strict<0> =
    first[start] == second[start] && first[start + 1] == second[start + 1];
let rotl1(word: u64): u64 = (word <<% 1) | (word >> 63);
";
    compile(valid_source, &[])
        .expect("compound record predicates, const-generic array predicates, and scalar helpers must be admitted");

    // Contract definitions remain non-exportable as kernel terms.
    for export in ["|contracts|::bounded_outer", "|contracts|::bounded_pair"] {
        let errors = compile(valid_source, &[export])
            .err()
            .expect("contract mathematical definitions must not export as kernel terms");
        assert!(
            errors.iter().any(|error| error
                .message
                .contains("not representable in the mathematical kernel")),
            "{export}: {errors:?}"
        );
    }

    // Executable machine references inside any contract definition form must still be refused.
    let prelude = "\
use {omega}/language/core/proof/foundation.omg as proof;
public data Pair [copy] { a: u64; b: u64; }
public machine flag() -> u64 { 1 }
";
    for bad in [
        "public let bad_record(p: Pair): |proof|::Strict<0> = p.a < flag() && p.b < 10;",
        "let bad_helper(word: u64): u64 = word ^ flag();",
        "let bad_arr<const N: u64>(xs: @[u8; N]): |proof|::Strict<0> = xs[0] == (flag() as u8);",
        "let inner(p: Pair): |proof|::Strict<0> = p.a < flag();
         public let outer(p: Pair): |proof|::Strict<0> = inner(p) && p.b < 10;",
    ] {
        let errors = compile(&format!("{prelude}\n{bad}"), &[])
            .err()
            .expect("machine reference in contract mathematical definition must be refused");
        assert!(
            errors
                .iter()
                .any(|error| error.message.contains("machine `flag`")
                    && error.message.contains("checked mathematical meaning")),
            "{bad}: {errors:?}"
        );
    }
}

#[test]
fn structural_law_and_quotient_math_definitions_preserve_fail_closed_proofs() {
    let package = PackageKeyIdentity::from_digest([0x64; 32]).unwrap();
    let build = "use statements.omg as statements; machine build() {}";
    let compile = |source: &str| {
        compile_math_export_product(build, &[("statements.omg", source, package)], package, &[])
    };

    let peano_prelude = "use {omega}/language/core/proof/foundation.omg as proof;
        public data Peano { case Zero; case Succ(prev: Peano); }
        public data Pair { left: Peano; right: Peano; }
        public machine plus(a: Peano, b: Peano) -> Peano terminates by a {
            let out: Peano = match a {
                Peano::Zero -> (b),
                Peano::Succ { prev } -> Peano::Succ { prev: plus(prev, b) }
            };
            out
        }
        public machine my_zero() -> Peano { Peano::Zero }";

    // Valid structural-law proposition (`: Type<0>`) and proof-carrier helper (`: Peano`)
    // referencing checked structural-law machines.
    compile(&format!(
        "{peano_prelude}
        public let same_sum(a: Pair, b: Pair): |proof|::Type<0> =
            |proof|::Identity::<Peano>(plus(a.left, b.right), plus(b.left, a.right));
        public let pair_sum(p: Pair): Peano = plus(p.left, p.right);"
    ))
    .expect("checked structural-law proposition and proof-carrier definition must compile");

    // Fail-closed: a Type<0> proposition calling a runtime bool8 machine must still refuse.
    let bad_prop = compile(
        "use {omega}/language/core/proof/foundation.omg as proof;
         public machine flag() -> bool8 { true }
         let bad_prop(): |proof|::Type<0> = |proof|::Identity::<bool8>(flag(), true);",
    )
    .err()
    .expect("Type<0> proposition referencing runtime machine flag must fail closed");
    assert!(
        bad_prop
            .iter()
            .any(|error| error.message.contains("machine `flag`")
                && error.message.contains("checked mathematical meaning")),
        "{bad_prop:?}"
    );

    // Fail-closed (#31034): a kernel Identity proof calling a Peano machine (directly or via a helper) must refuse.
    for proof_case in [
        "public let bad_eq(): |proof|::Identity::<Peano>(Peano::Zero, Peano::Succ { prev: Peano::Zero }) =
            |proof|::reflexivity(my_zero());",
        "let wrap(): Peano = my_zero();
         public let bad_eq(): |proof|::Identity::<Peano>(Peano::Zero, Peano::Succ { prev: Peano::Zero }) =
            |proof|::reflexivity(wrap());",
    ] {
        let errors = compile(&format!("{peano_prelude}\n{proof_case}"))
            .err()
            .expect("kernel Identity proof referencing Peano machine must fail closed");
        assert!(
            errors
                .iter()
                .any(|error| error.message.contains("`bad_eq`")
                    && error.message.contains("machine `my_zero`")),
            "{proof_case}: {errors:?}"
        );
    }
}

#[test]
fn dependent_record_static_evidence_projection_math_definitions_admit_and_export() {
    let package = PackageKeyIdentity::from_digest([0x65; 32]).unwrap();
    let build = "use statements.omg as statements; machine build() {}";
    let source = "\
use {omega}/language/core/proof/foundation.omg as proof;
public data ReflexiveWitness<carrier_level: |proof|::Level> {
    Carrier: |proof|::Type<carrier_level>;
    value: Carrier;
    self_eq: |proof|::Identity::<Carrier>(value, value);
}
public let reflexive_witness_pack<carrier_level: |proof|::Level>(
    Carrier: |proof|::Type<carrier_level>,
    value: Carrier
): ReflexiveWitness<carrier_level> =
    ReflexiveWitness {
        Carrier: Carrier,
        value: value,
        self_eq: |proof|::reflexivity(value)
    };
public let reflexive_witness_eq<carrier_level: |proof|::Level>(
    bundle: ReflexiveWitness<carrier_level>
): |proof|::Identity::<bundle.Carrier>(bundle.value, bundle.value) =
    bundle.self_eq;
";
    compile_math_export_product(
        build,
        &[("statements.omg", source, package)],
        package,
        &["|statements|::reflexive_witness_eq"],
    )
    .expect("dependent record field projection in static type argument must lower and export");
}
