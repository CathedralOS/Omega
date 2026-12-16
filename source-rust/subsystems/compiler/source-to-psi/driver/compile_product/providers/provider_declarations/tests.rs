//! Recorded Product selections retain the source occurrence that authorized each operand.
//! Parsing and typing produce the requests; these tests supply completed host
//! events without executing another Build activation.

use super::{
    CompositionMode, ProviderPlanningContext, ProviderSelection,
    collect_product_provider_selections,
};
use crate::declaration_selection::BuildOperation;
use crate::declaration_selection::ExecutedProductSelection;
use crate::declaration_selection::ProductDeclarationRequest;
use crate::source_state::TypedTrees;
use diagnostics::{DriverRefusalKind, RefusalKind};
use semantic_vocabulary::PackageKeyIdentity;
use semantic_vocabulary::source_selections::ProductTarget;
use source_admission::SourceOrigin;
use source_provenance::DependencyScope;
use std::sync::Arc;
use symbol_resolved_trees_to_typed_trees as typing;
use symbols::SymbolHandle;
use syntax_trees_to_symbol_resolved_trees as resolution;

const PRELUDE: &str = r#"
public data Build { marker: u64; }
public boundary trait BuildBindingOperations {
    machine prepare(builder: @Build) -> u64 reaches none;
    machine select(activation: u64) reaches none;
    machine select_provider<Value>(activation: u64, target: u64, option: Value) reaches none;
    machine select_provider_option<Value>(activation: u64, option: Value) reaches none;
}
public machine build_selection_receiver<'activation>(builder: @'activation mutable Build) -> @'activation mutable Build {
    builder
}
public data BuildTarget [copy] { case LinuxX86_64; case MacosArm64; }
public const linux_x86_64: BuildTarget = BuildTarget::LinuxX86_64;
public const macos_arm64: BuildTarget = BuildTarget::MacosArm64;
public data CompositionMode [copy] { case Fused; case Independent; }
public machine build_selection_target(target: BuildTarget) -> u64 {
    match target {
        BuildTarget::LinuxX86_64 -> 1u64,
        BuildTarget::MacosArm64 -> 2u64
    }
}
public machine build_selection_independent(mode: CompositionMode) -> bool {
    match mode {
        CompositionMode::Fused -> false,
        CompositionMode::Independent -> true
    }
}
"#;

const PRODUCT: &str = r#"
public boundary trait Service { machine tick() reaches none; }
public First satisfies Service { machine tick() reaches none {} }
public Second satisfies Service { machine tick() reaches none {} }
data NotSlot {}
data RuntimeDescriptor {}
"#;

const TWO_CHOICES: &str = r#"
machine build(builder: @mutable Build) { first(builder); second(builder); }
machine first(builder: @mutable Build) {
    Build::select_provider::<|app|::Service, |app|::First>(builder, linux_x86_64);
}
machine second(builder: @mutable Build) {
    Build::select_provider::<|app|::Service, |app|::Second>(builder, macos_arm64, CompositionMode::Independent);
}
machine unrelated(builder: @mutable Build) {}
"#;

fn package(byte: u8) -> PackageKeyIdentity {
    PackageKeyIdentity::from_digest([byte; 32]).unwrap()
}

struct Fixture {
    typed: TypedTrees,
    activation: SymbolHandle,
    declared: Vec<Arc<ProductDeclarationRequest>>,
    authors: Vec<SymbolHandle>,
}

impl Fixture {
    fn new(build: &str, product: &str, dependency: Option<&str>) -> Self {
        Self::for_operation(
            build,
            product,
            dependency,
            BuildOperation::ProviderSelection,
        )
    }

    fn for_operation(
        build: &str,
        product: &str,
        dependency: Option<&str>,
        operation: BuildOperation,
    ) -> Self {
        let dependency_import = if dependency.is_some() {
            "use {dep}/main.omg as dep;\n"
        } else {
            ""
        };
        let build = format!("use main.omg as app;\n{dependency_import}{build}");
        let mut sources = crate::source_inputs::SourceMap::default();
        let mut syntax = None;
        let mut ids = Vec::new();
        let mut inputs = vec![
            (
                "root/build.omg",
                build.as_str(),
                "root",
                package(7),
                SourceOrigin::User,
                DependencyScope::Build,
            ),
            (
                "<build-prelude>",
                PRELUDE,
                "<build-prelude>",
                package(7),
                SourceOrigin::Toolchain,
                DependencyScope::Build,
            ),
            // Authored Build calls resolve in the toolchain code module.
            (
                "<build-prelude>/Build/mod.omg",
                "",
                "<build-prelude>",
                package(7),
                SourceOrigin::Toolchain,
                DependencyScope::Build,
            ),
            (
                "root/main.omg",
                product,
                "root",
                package(7),
                SourceOrigin::User,
                DependencyScope::Product,
            ),
        ];
        if let Some(dependency) = dependency {
            inputs.push((
                "dep/main.omg",
                dependency,
                "dep",
                package(8),
                SourceOrigin::User,
                DependencyScope::Product,
            ));
            sources.retain_product_dependency_scope([(package(7), "dep", package(8))]);
        }
        for (path, text, root, owner, origin, scope) in inputs {
            let id = sources
                .add_checked_instance(
                    path.into(),
                    text,
                    root.into(),
                    Some(owner),
                    origin,
                    source_admission::SourceResolutionStratum::Base,
                    scope,
                )
                .source_id;
            ids.push(id);
            let tokens = crate::test_support::frontend_fixture::Lexer::new(text)
                .tokenize()
                .unwrap();
            match &mut syntax {
                None => {
                    syntax = Some(
                        crate::test_support::frontend_fixture::parse_syntax_trees_with_id(
                            id, &tokens,
                        )
                        .unwrap(),
                    )
                }
                Some(syntax) => {
                    crate::test_support::frontend_fixture::parse(syntax, id, &tokens).unwrap();
                }
            }
        }
        let mut request = resolution::ResolutionRequest::new(syntax.unwrap());
        request.sources = Some(Arc::new(sources));
        request.top_level_bindings = vec![
            crate::source_symbols::SourceScopedTopLevelBinding::new(ids[0], ids[1], "Build"),
            crate::source_symbols::SourceScopedTopLevelBinding::product_file_import(
                ids[0], ids[3], "app",
            ),
            crate::source_symbols::SourceScopedTopLevelBinding::prelude_module(
                ids[0], ids[2], "Build",
            ),
        ];
        if dependency.is_some() {
            request.top_level_bindings.push(
                crate::source_symbols::SourceScopedTopLevelBinding::product_file_import(
                    ids[0], ids[4], "dep",
                ),
            );
        }
        let resolved = resolution::test_support::resolve_complete(request).unwrap();
        let typed = typing::lower_symbol_resolved_trees(&resolved).unwrap();
        let activation = typed
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == "build")
            .unwrap()
            .symbol;
        let mut occurrences =
            crate::source_state::product_operand::collect_product_selection_occurrences(&typed);
        occurrences.retain(|occurrence| occurrence.request.operation == operation);
        occurrences.sort_by_key(|occurrence| occurrence.request.source_span.span.start);
        let mut declared: Vec<Arc<ProductDeclarationRequest>> = Vec::new();
        let mut authors = Vec::new();
        // Preparation and commit share one source request. Their two protocol
        // calls do not invent two authored declarations or two host events.
        for occurrence in occurrences {
            if declared
                .iter()
                .any(|request| typed.same_product_request_source(request, &occurrence.request))
            {
                continue;
            }
            declared.push(occurrence.request);
            authors.push(typed.symbols.authored_origin(occurrence.machine));
        }
        Self {
            typed,
            activation,
            declared,
            authors,
        }
    }

    fn events(&self, values: &[(ProductTarget, CompositionMode)]) -> Vec<ExecutedProductSelection> {
        assert_eq!(self.declared.len(), values.len());
        self.declared
            .iter()
            .zip(&self.authors)
            .zip(values)
            .map(
                |((request, author), (target, composition))| ExecutedProductSelection {
                    test_group: None,
                    static_environment: None,
                    target: Some(*target),
                    request: Arc::clone(request),
                    selecting_machine: self.typed.symbols.symbol_source_span(*author),
                    composition: Some(*composition),
                },
            )
            .collect()
    }

    fn collect(
        &self,
        events: &[ExecutedProductSelection],
    ) -> Result<Vec<ProviderSelection>, Vec<diagnostics::Diagnostic>> {
        collect_product_provider_selections(
            ProviderPlanningContext::new(&self.typed, DependencyScope::Product),
            Some(self.activation),
            &self.declared,
            events,
        )
    }
}

#[test]
fn a_runnable_product_batch_requires_a_named_implementation() {
    let pass =
        include_str!("../../../../tests/fixtures/build/pass/product_declaration_batch/main.omg");
    let fail =
        include_str!("../../../../tests/fixtures/build/fail/product_declaration_batch/main.omg");
    let expected = include_str!(
        "../../../../tests/fixtures/build/fail/product_declaration_batch/expected.txt"
    )
    .trim();
    assert_eq!(
        pass, fail,
        "only the selected provider changes in the Build twin"
    );
    for (program, provider) in [(pass, "SelectedLookup"), (fail, "UnrelatedLookup")] {
        // The harness supplies completed Build events. The kept Build files
        // bind the same declarations for all four hosted targets in CLI runs.
        let build = format!(
            "machine build(builder: @mutable Build) {{ Build::select_provider::<|app|::LookupService, |app|::{provider}>(builder, linux_x86_64); }}"
        );
        let fixture = Fixture::new(&build, program, None);
        let events = fixture.events(&[(ProductTarget::LinuxX86_64, CompositionMode::Fused)]);
        let selected = fixture.collect(&events);
        if provider == "SelectedLookup" {
            assert_eq!(selected.unwrap().len(), 1);
        } else {
            let err = selected.unwrap_err();
            assert_eq!(
                err[0].refusal_kind,
                Some(RefusalKind::Driver(
                    DriverRefusalKind::ProviderNotNamedImplementation
                )),
                "{err:?}"
            );
            assert_eq!(err[0].message, expected);
        }
    }
}

#[test]
fn a_provider_batch_keeps_the_source_of_applied_type_arguments() {
    use crate::source_state::product_operand::{ProductApplicationDemand, ProductSourceLookups};

    // The selected trait and implementation must apply to the same exact data
    // type, even when both data declarations have the same empty storage.
    let product = "public data Tag {} public data Other {}\n\
        public boundary trait Service<T> { machine tick() reaches none; }\n\
        public First<T> satisfies Service<T> { machine tick() reaches none {} }";
    for actual in ["Tag", "Other"] {
        let build = format!(
            "machine build(builder: @mutable Build) {{ Build::select_provider::<|app|::Service<|app|::Tag>, |app|::First<|app|::{actual}>>(builder, linux_x86_64); }}"
        );
        let mut fixture = Fixture::new(&build, product, None);
        let source = fixture.typed.clone();
        let lookups = ProductSourceLookups::new(&source);
        for (request, author) in fixture.declared.iter().zip(&fixture.authors) {
            for (position, operand) in request.operands.iter().enumerate() {
                typed_trees::product_operand::formation::prepare_product_operand_application(
                    &mut fixture.typed,
                    &lookups,
                    operand,
                    request.operation.product_operand_role(position).unwrap(),
                    *author,
                    None,
                    ProductApplicationDemand::FormationOnly,
                )
                .unwrap();
            }
        }
        let events = fixture.events(&[(ProductTarget::LinuxX86_64, CompositionMode::Fused)]);
        let selected = fixture.collect(&events);
        if actual == "Tag" {
            assert_eq!(selected.unwrap().len(), 1);
        } else {
            let err = selected.unwrap_err();
            assert_eq!(
                err[0].refusal_kind,
                Some(RefusalKind::Driver(
                    DriverRefusalKind::ProviderApplicationMismatch
                )),
                "{err:?}"
            );
        }
    }
}

#[test]
fn recorded_targets_composition_and_helper_authors_follow_event_order() {
    let fixture = Fixture::new(TWO_CHOICES, PRODUCT, None);
    let mut events = fixture.events(&[
        (ProductTarget::LinuxX86_64, CompositionMode::Fused),
        (ProductTarget::MacosArm64, CompositionMode::Independent),
    ]);
    events.reverse();
    let selected = fixture.collect(&events).unwrap();
    assert_eq!(selected.len(), 2);
    let activation = fixture
        .typed
        .symbols
        .symbol_source_span(fixture.activation)
        .unwrap();
    for (ordinal, (selection, event)) in selected.iter().zip(&events).enumerate() {
        assert_eq!(selection.target, event.target);
        assert_eq!(Some(selection.composition_mode), event.composition);
        assert_eq!(selection.origin.event_ordinal(), Some(ordinal as u64));
        assert_eq!(selection.origin.activation().span(), activation.span);
        assert_eq!(
            selection.origin.author().span(),
            event.selecting_machine.unwrap().span
        );
        assert_ne!(selection.origin.author().span(), activation.span);
        assert_eq!(
            selection.origin.occurrence(),
            event.request.source_span.span
        );
        assert_eq!(selection.subject.authored_path(), "|app|::Service");
    }
    assert_eq!(selected[0].provider_type.authored_path, "|app|::Second");
    assert_eq!(selected[1].provider_type.authored_path, "|app|::First");
}

#[test]
fn unexecuted_provider_formations_still_validate_both_operands() {
    for (slot, provider, invalid_operand) in [
        ("NotSlot", "First", "NotSlot"),
        ("Service", "MissingProvider", "MissingProvider"),
    ] {
        let build = format!(
            "machine build(builder: @mutable Build) {{ Build::select_provider::<|app|::{slot}, |app|::{provider}>(builder, linux_x86_64); }}"
        );
        let fixture = Fixture::new(&build, PRODUCT, None);
        assert_eq!(fixture.declared.len(), 1);
        let refused = fixture.collect(&[]).unwrap_err();
        assert_eq!(
            refused[0].refusal_kind,
            Some(RefusalKind::Driver(
                DriverRefusalKind::BuildRequestOperandInvalid
            )),
            "{refused:?}"
        );
        assert!(
            refused[0]
                .message
                .contains(&format!("|app|::{invalid_operand}")),
            "{refused:?}"
        );
    }
}

#[test]
fn a_runtime_data_declaration_is_not_a_static_provider_record() {
    let fixture = Fixture::new(
        "machine build(builder: @mutable Build) { Build::select_provider::<|app|::Service, |app|::RuntimeDescriptor>(builder, linux_x86_64); }",
        PRODUCT,
        None,
    );
    let events = fixture.events(&[(ProductTarget::LinuxX86_64, CompositionMode::Fused)]);
    let refused = fixture.collect(&events).unwrap_err();
    assert_eq!(
        refused[0].refusal_kind,
        Some(RefusalKind::Driver(
            DriverRefusalKind::ProviderNotNamedImplementation
        )),
        "{refused:?}"
    );
}

#[test]
fn a_product_dependency_does_not_expose_its_private_provider() {
    let fixture = Fixture::new(
        "machine build(builder: @mutable Build) { Build::select_provider::<|dep|::ForeignService, |dep|::Hidden>(builder, linux_x86_64); }",
        PRODUCT,
        Some(
            "public boundary trait ForeignService { machine tick() reaches none; }\nHidden satisfies ForeignService { machine tick() reaches none {} }",
        ),
    );
    let events = fixture.events(&[(ProductTarget::LinuxX86_64, CompositionMode::Fused)]);
    let refused = fixture.collect(&events).unwrap_err();
    assert_eq!(
        refused[0].refusal_kind,
        Some(RefusalKind::Driver(
            DriverRefusalKind::BuildRequestOperandInvalid
        )),
        "{refused:?}"
    );
}

#[test]
fn provider_events_cannot_replace_their_declared_occurrence_or_lexical_author() {
    let fixture = Fixture::new(TWO_CHOICES, PRODUCT, None);
    let events = fixture.events(&[
        (ProductTarget::LinuxX86_64, CompositionMode::Fused),
        (ProductTarget::MacosArm64, CompositionMode::Independent),
    ]);
    let orphan = collect_product_provider_selections(
        ProviderPlanningContext::new(&fixture.typed, DependencyScope::Product),
        Some(fixture.activation),
        &[],
        &events,
    )
    .unwrap_err();
    assert_eq!(
        orphan[0].refusal_kind,
        Some(RefusalKind::Driver(
            DriverRefusalKind::BuildRequestOccurrenceMissing
        )),
        "{orphan:?}"
    );
    let unrelated = fixture
        .typed
        .machines()
        .iter()
        .find(|machine| machine.name.as_str() == "unrelated")
        .unwrap()
        .symbol;
    let mut changed = events.clone();
    changed[0].selecting_machine = fixture.typed.symbols.symbol_source_span(unrelated);
    let mismatched_author = fixture.collect(&changed).unwrap_err();
    assert_eq!(
        mismatched_author[0].refusal_kind,
        Some(RefusalKind::Driver(
            DriverRefusalKind::BuildRequestOccurrenceMissing
        )),
        "{mismatched_author:?}"
    );
    let mut missing_composition = events;
    missing_composition[0].composition = None;
    let refused = fixture.collect(&missing_composition).unwrap_err();
    assert_eq!(
        refused[0].refusal_kind,
        Some(RefusalKind::Driver(
            DriverRefusalKind::BuildRequestOperandInvalid
        )),
        "{refused:?}"
    );
}

/// A package hands its choices to its consumers as source anchors. A
/// consumer that types the same source finds the same selections again,
/// with the target, composition mode and origin each was made with.
#[test]
fn retained_provider_choices_rejoin_the_same_declarations_in_another_typing() {
    let package = Fixture::new(TWO_CHOICES, PRODUCT, None);
    let selected = package
        .collect(&package.events(&[
            (ProductTarget::LinuxX86_64, CompositionMode::Fused),
            (ProductTarget::MacosArm64, CompositionMode::Independent),
        ]))
        .unwrap();
    let retained = selected
        .iter()
        .map(|selection| super::capture_provider_selection(&package.typed, selection).unwrap())
        .collect::<Vec<_>>();
    let mut consumer = Fixture::new(TWO_CHOICES, PRODUCT, None).typed;
    let rejoined = super::rejoin_provider_defaults(&mut consumer, &retained).unwrap();
    assert_eq!(rejoined.len(), retained.len());
    for (original, rejoined) in selected.iter().zip(&rejoined) {
        assert_eq!(rejoined.target, original.target);
        assert_eq!(rejoined.composition_mode, original.composition_mode);
        assert_eq!(rejoined.origin, original.origin);
        assert_eq!(
            rejoined.subject.canonical_path(),
            original.subject.canonical_path()
        );
        assert_eq!(
            rejoined.provider_type.canonical_path,
            original.provider_type.canonical_path
        );
    }
    assert_eq!(rejoined[0].provider_type.canonical_path, "First");
    assert_eq!(rejoined[1].provider_type.canonical_path, "Second");
}

#[test]
fn forwarded_provider_record_keeps_the_constructor_and_each_constant() {
    let product = format!(
        "{PRODUCT}\npublic const Forward: Service = Pick;\npublic const Pick: Service = First;"
    );
    let build = TWO_CHOICES.replace("|app|::First>", "|app|::Forward>");
    let fixture = Fixture::new(&build, &product, None);
    let selections = fixture
        .collect(&fixture.events(&[
            (ProductTarget::LinuxX86_64, CompositionMode::Fused),
            (ProductTarget::MacosArm64, CompositionMode::Independent),
        ]))
        .unwrap();
    let row = &selections[0];
    assert_eq!(row.provider_type.canonical_path, "First");
    assert_eq!(
        row.record_constants
            .iter()
            .map(|&id| fixture.typed.symbols.name(id))
            .collect::<Vec<_>>(),
        ["Forward", "Pick"]
    );
    for &constant in &row.record_constants {
        let declaration = fixture.typed.const_declaration_by_symbol(constant).unwrap();
        let (selection, value) = fixture
            .typed
            .named_record_constant_value(declaration)
            .unwrap()
            .unwrap();
        assert_eq!(selection.implementation(), Some(row.provider_type.symbol));
        assert_eq!(
            declaration.evaluated_value.as_ref().unwrap().encoding(),
            Some(value.encoding.as_str())
        );
        assert!(!declaration.evaluation_entry.is_valid());
    }
    let retained = super::capture_provider_selection(&fixture.typed, row).unwrap();
    let mut consumer = Fixture::new(&build, &product, None).typed;
    let rejoined =
        super::rejoin_provider_defaults(&mut consumer, std::slice::from_ref(&retained)).unwrap();
    assert_eq!(rejoined[0].provider_type.canonical_path, "First");
    assert_eq!(rejoined[0].record_constants.len(), 2);

    let mut shortened = retained.clone();
    shortened.record_constants.pop();
    assert!(super::rejoin_provider_defaults(&mut consumer, &[shortened]).is_err());

    let different = super::capture_provider_selection(&fixture.typed, &selections[1]).unwrap();
    let mut replaced = retained;
    replaced.provider = different.provider;
    replaced.provider_identity = different.provider_identity;
    assert!(super::rejoin_provider_defaults(&mut consumer, &[replaced]).is_err());
}

#[test]
fn computed_provider_record_evaluates_and_rejoins_across_typings() {
    let product = format!(
        "{PRODUCT}\n\
         public machine direct_tick() satisfies Service::tick reaches none {{}}\n\
         public machine assemble() -> Service reaches none {{ Service {{ tick: direct_tick }} }}\n\
         public const Computed: Service = assemble();\n\
         public const Forward: Service = Computed;"
    );
    let build = TWO_CHOICES.replace("|app|::First>", "|app|::Forward>");
    let mut fixture = Fixture::new(&build, &product, None);
    let events = fixture.events(&[
        (ProductTarget::LinuxX86_64, CompositionMode::Fused),
        (ProductTarget::MacosArm64, CompositionMode::Independent),
    ]);
    let mut accounting = crate::compile_time_invocations::SourceCompletionAccounting::default();
    super::evaluate_provider_request_constants(
        &mut fixture.typed,
        source_provenance::DependencyScope::Product,
        &fixture.declared,
        &events,
        BuildOperation::ProviderSelection,
        &mut accounting,
    )
    .unwrap();
    let selections = fixture.collect(&events).unwrap();
    let row = &selections[0];
    assert_eq!(
        row.provider_type.canonical_path,
        "@computed-record<Computed>"
    );
    assert_eq!(
        row.record_constants
            .iter()
            .map(|&id| fixture.typed.symbols.name(id))
            .collect::<Vec<_>>(),
        ["Forward", "Computed"]
    );
    let retained = super::capture_provider_selection(&fixture.typed, row).unwrap();
    let mut consumer = Fixture::new(&build, &product, None).typed;
    let rejoined =
        super::rejoin_provider_defaults(&mut consumer, std::slice::from_ref(&retained)).unwrap();
    assert_eq!(
        rejoined[0].provider_type.canonical_path,
        "@computed-record<Computed>"
    );
    assert_eq!(rejoined[0].record_constants.len(), 2);

    let mut shortened = retained;
    shortened.record_constants.pop();
    assert!(super::rejoin_provider_defaults(&mut consumer, &[shortened]).is_err());
}

/// The twin: the consumer's source declares the providers one line further
/// down. An anchor names a place in source, so nothing there is the
/// declaration that was chosen, and the same name elsewhere is not taken
/// for it.
#[test]
fn a_retained_provider_choice_is_not_rejoined_by_name_alone() {
    let package = Fixture::new(TWO_CHOICES, PRODUCT, None);
    let selected = package
        .collect(&package.events(&[
            (ProductTarget::LinuxX86_64, CompositionMode::Fused),
            (ProductTarget::MacosArm64, CompositionMode::Independent),
        ]))
        .unwrap();
    let retained = super::capture_provider_selection(&package.typed, &selected[0]).unwrap();
    let moved = format!("\ndata Padding {{}}{PRODUCT}");
    let mut consumer = Fixture::new(TWO_CHOICES, &moved, None).typed;
    let error = super::rejoin_provider_defaults(&mut consumer, std::slice::from_ref(&retained))
        .unwrap_err();
    assert_eq!(
        error[0].refusal_kind,
        Some(RefusalKind::Driver(
            DriverRefusalKind::RetainedDeclarationMissing
        )),
        "{error:?}"
    );

    let mut consumer = Fixture::new(TWO_CHOICES, PRODUCT, None).typed;
    let mut mismatched = retained;
    let second = super::capture_provider_selection(&package.typed, &selected[1]).unwrap();
    assert_ne!(mismatched.provider_identity, second.provider_identity);
    mismatched.provider_identity = second.provider_identity;
    let error = super::rejoin_provider_defaults(&mut consumer, &[mismatched]).unwrap_err();
    assert_eq!(
        error[0].refusal_kind,
        Some(RefusalKind::Driver(
            DriverRefusalKind::RetainedDeclarationMissing
        )),
        "{error:?}"
    );
}

#[test]
fn a_local_build_selection_owns_every_exact_boundary_operator_coordinate() {
    use retained_product_selections::{RetainedOperatorFamily, RetainedProviderSubject};

    let build = "machine build(builder: @mutable Build) {
        Build::select_provider::<|app|::BufferAccess::index, |app|::First>(builder, linux_x86_64);
    }";
    let first = "machine [] index(items: @Buffer, index: u32) -> u8 reaches none;";
    let second = "machine [] index<'view>(items: @'view Buffer, index: u64) -> u8 reaches none;";
    let dependency = "public data Buffer {}
        public boundary trait BufferAccess { machine [] index(items: @Buffer, index: u16) -> u8 reaches none; }";
    let mut orders = Vec::new();
    for (left, right) in [(first, second), (second, first)] {
        let product = format!(
            "{PRODUCT}\npublic data Buffer {{}}\npublic boundary trait BufferAccess {{ {left}\n{right} }}"
        );
        let fixture = Fixture::new(build, &product, Some(dependency));
        let operand = &fixture.declared[0].operands[0];
        let root_grant = crate::declaration_selection::ProductOperandRole::RootGrantSubject;
        let grants = typed_trees::product_operand::ProductDeclarationLookup::new(
            &fixture.typed,
            &[root_grant],
        );
        assert!(
            grants
                .resolve(&operand.path, operand.source_span, root_grant)
                .is_none(),
            "a trust grant must select one declaration"
        );
        let events = fixture.events(&[(ProductTarget::LinuxX86_64, CompositionMode::Fused)]);
        let selected = fixture.collect(&events).unwrap();
        let super::ProviderSelectionSubject::BoundaryOperatorFamily(family) = &selected[0].subject
        else {
            panic!("expected one selected family");
        };
        assert_eq!(family.package, Some(package(7)));
        assert_eq!(family.coordinates().len(), 2);
        let members: Vec<_> = family
            .coordinates()
            .iter()
            .map(|row| row.requirement_identity.clone())
            .collect();
        assert_ne!(members[0], members[1]);
        let mut arities = family
            .coordinates()
            .iter()
            .map(|row| row.static_parameter_count)
            .collect::<Vec<_>>();
        arities.sort_unstable();
        assert_eq!(arities, [0, 1]);
        let retained = super::capture_provider_selection(&fixture.typed, &selected[0]).unwrap();
        let mut receiving = Fixture::new(build, &product, Some(dependency)).typed;
        let rejoined =
            super::rejoin_provider_defaults(&mut receiving, std::slice::from_ref(&retained))
                .unwrap();
        assert_eq!(rejoined.len(), 1);
        assert!(
            rejoined[0]
                .subject
                .same_declaration_as(&selected[0].subject)
        );

        let mut partial = retained;
        let RetainedProviderSubject::OperatorFamily(complete) = &partial.subject else {
            panic!("expected a retained operator family");
        };
        partial.subject = RetainedProviderSubject::OperatorFamily(
            RetainedOperatorFamily::new(
                complete.canonical_path.clone(),
                complete.coordinates()[..1].to_vec(),
            )
            .unwrap(),
        );
        let errors = super::rejoin_provider_defaults(&mut receiving, &[partial]).unwrap_err();
        assert_eq!(
            errors[0].refusal_kind,
            Some(RefusalKind::Driver(
                DriverRefusalKind::RetainedApplicationMismatch
            )),
            "{errors:?}"
        );
        orders.push(members);
    }
    assert_eq!(orders[0], orders[1]);
}

#[test]
fn a_provider_for_an_operator_must_include_the_exact_overload_in_its_record() {
    let build = "machine build(builder: @mutable Build) {
        Build::select_provider::<|app|::BufferAccess::index, |app|::Narrow>(builder, linux_x86_64);
        Build::select_provider::<|app|::BufferAccess::index, |app|::Both>(builder, macos_arm64);
    }";
    let product = "public data Buffer {}
        public boundary trait BufferAccess {
            machine [] index(items: @Buffer, index: u32) -> u8 reaches none;
            machine [] index(items: @Buffer, index: u64) -> u8 reaches none;
        }
        public trait One { machine narrow(items: @Buffer, index: u32) -> u8; }
        public trait Two {
            machine narrow(items: @Buffer, index: u32) -> u8;
            machine wide(items: @Buffer, index: u64) -> u8;
        }
        machine narrow_impl(items: @Buffer, index: u32) -> u8 satisfies BufferAccess::index { 1u8 }
        machine wide_impl(items: @Buffer, index: u64) -> u8 satisfies BufferAccess::index { 2u8 }
        public Narrow satisfies One { One::narrow = narrow_impl; }
        public Both satisfies Two { Two::wide = wide_impl; Two::narrow = narrow_impl; }";
    let fixture = Fixture::new(build, product, None);
    let events = fixture.events(&[
        (ProductTarget::LinuxX86_64, CompositionMode::Fused),
        (ProductTarget::MacosArm64, CompositionMode::Fused),
    ]);
    let selected = fixture.collect(&events).unwrap();
    let super::ProviderSelectionSubject::BoundaryOperatorFamily(family) = &selected[0].subject
    else {
        panic!("expected a selected operator family");
    };
    let mut missing = Vec::new();
    let mut machines = Vec::new();
    for selection in &selected {
        for coordinate in family.coordinates() {
            let supply = crate::source_state::trait_definition::Supply {
                slot: coordinate.symbol,
                provider: selection.provider_type.symbol,
            };
            match supply.realization(&fixture.typed, coordinate.symbol) {
                Ok(machine) => machines.push((
                    selection.provider_type.authored_path.as_str(),
                    machine.name.as_str(),
                )),
                Err(_) => missing.push(coordinate.requirement_identity.as_str()),
            }
        }
    }
    machines.sort_unstable();
    assert_eq!(
        machines,
        [
            ("|app|::Both", "narrow_impl"),
            ("|app|::Both", "wide_impl"),
            ("|app|::Narrow", "narrow_impl")
        ]
    );
    assert_eq!(missing.len(), 1);
    let program = Arc::new(crate::source_state::FrozenTypedTrees::from(fixture.typed));
    let error = crate::compile_product::provider_choices::prepare_with_source_defaults(
        &program,
        &["linux_x86_64"],
        &selected[..1],
        &[],
        &[],
    )
    .err()
    .expect("the missing overload must refuse the entire provider choice");
    assert_eq!(
        error[0].refusal_kind,
        Some(RefusalKind::Driver(
            DriverRefusalKind::ProviderCoverageIncomplete
        )),
        "{error:?}"
    );
    assert!(error[0].message.contains(missing[0]), "{error:?}");
}

#[test]
fn side_table_form_constants_capture_and_rejoin_validate_and_fail_closed() {
    use super::{
        SideTableProviderSelectionIdentity, SideTableProviderSubjectKind,
        capture_provider_selection_from_side_tables,
        collect_provider_request_constants_from_side_tables,
        form_provider_selection_from_side_tables, rejoin_in_scope_from_side_tables,
    };
    use crate::declaration_selection::ProductDeclarationOperand;
    use source_admission::{RetainedDeclaration, SourceResolutionStratum};
    use source_text::{SourceSpan, Span};
    use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};

    let product_text = r#"
public boundary trait Service { machine tick() reaches none; }
public boundary trait GenericService<T> { machine tick() reaches none; }
public Native satisfies Service { machine tick() reaches none {} }
public GenericNative<T> satisfies GenericService<T> { machine tick() reaches none {} }
data NotProvider {}
public const ComputedRecord: u64 = 1u64;
"#;
    let mut sources = crate::source_inputs::SourceMap::default();
    let product_id = sources
        .add_checked_instance(
            "pkg/main.omg".into(),
            product_text,
            "pkg".into(),
            Some(package(9)),
            SourceOrigin::User,
            SourceResolutionStratum::Base,
            DependencyScope::Product,
        )
        .source_id;
    let tokens = crate::test_support::frontend_fixture::Lexer::new(product_text)
        .tokenize()
        .unwrap();
    let syntax =
        crate::test_support::frontend_fixture::parse_syntax_trees_with_id(product_id, &tokens)
            .unwrap();
    let dense_index = syntax.dense_index();
    let mut resolved = ResolvedSideTable::from_counts(syntax.table_counts());
    for (index, &handle) in syntax.root_item_handles().iter().enumerate() {
        resolved.bind_item_symbol(&dense_index, handle, SymbolId::from_zero_based(index));
    }
    let service_sym = SymbolId::from_zero_based(0);
    let generic_service_sym = SymbolId::from_zero_based(1);
    let native_sym = SymbolId::from_zero_based(2);
    let generic_native_sym = SymbolId::from_zero_based(3);
    let not_provider_sym = SymbolId::from_zero_based(4);
    let const_sym = SymbolId::from_zero_based(5);

    let service_id = SideTableProviderSelectionIdentity {
        symbol: service_sym,
        path: "Service".to_owned(),
    };
    let native_id = SideTableProviderSelectionIdentity {
        symbol: native_sym,
        path: "Native".to_owned(),
    };
    let formed = form_provider_selection_from_side_tables(
        &syntax,
        &dense_index,
        &resolved,
        &sources,
        DependencyScope::Product,
        service_id.clone(),
        None,
        native_id.clone(),
        None,
        Some(ProductTarget::LinuxX86_64),
        CompositionMode::Fused,
        SourceSpan::new(product_id, Span::new(0, 1)),
    )
    .expect("named conformance for boundary trait must form");
    assert_eq!(
        formed.subject_kind,
        SideTableProviderSubjectKind::BoundaryTrait
    );

    // Negative twin 1: data declaration cannot be a provider value.
    let data_err = form_provider_selection_from_side_tables(
        &syntax,
        &dense_index,
        &resolved,
        &sources,
        DependencyScope::Product,
        service_id.clone(),
        None,
        SideTableProviderSelectionIdentity {
            symbol: not_provider_sym,
            path: "NotProvider".to_owned(),
        },
        None,
        None,
        CompositionMode::Fused,
        SourceSpan::default(),
    )
    .unwrap_err();
    assert_eq!(
        data_err.refusal_kind,
        Some(RefusalKind::Driver(
            DriverRefusalKind::ProviderNotNamedImplementation
        ))
    );

    // Negative twin 2: bare generic slot or provider without application identity fails closed.
    let generic_slot_err = form_provider_selection_from_side_tables(
        &syntax,
        &dense_index,
        &resolved,
        &sources,
        DependencyScope::Product,
        SideTableProviderSelectionIdentity {
            symbol: generic_service_sym,
            path: "GenericService".to_owned(),
        },
        None,
        native_id.clone(),
        None,
        None,
        CompositionMode::Fused,
        SourceSpan::default(),
    )
    .unwrap_err();
    assert_eq!(
        generic_slot_err.refusal_kind,
        Some(RefusalKind::Driver(
            DriverRefusalKind::ProviderApplicationMismatch
        ))
    );
    let generic_provider_err = form_provider_selection_from_side_tables(
        &syntax,
        &dense_index,
        &resolved,
        &sources,
        DependencyScope::Product,
        service_id.clone(),
        None,
        SideTableProviderSelectionIdentity {
            symbol: generic_native_sym,
            path: "GenericNative".to_owned(),
        },
        None,
        None,
        CompositionMode::Fused,
        SourceSpan::default(),
    )
    .unwrap_err();
    assert_eq!(
        generic_provider_err.refusal_kind,
        Some(RefusalKind::Driver(
            DriverRefusalKind::ProviderApplicationMismatch
        ))
    );

    // Provider request constants: positive collects const, negative refuses applied const.
    let const_request = Arc::new(ProductDeclarationRequest {
        operation: BuildOperation::ProviderSelection,
        source_span: SourceSpan::new(product_id, Span::new(0, 1)),
        operands: vec![
            ProductDeclarationOperand {
                path: "Service".into(),
                source_span: SourceSpan::new(product_id, Span::new(0, 1)),
                application: None,
            },
            ProductDeclarationOperand {
                path: "ComputedRecord".into(),
                source_span: SourceSpan::new(product_id, Span::new(0, 1)),
                application: None,
            },
        ]
        .into(),
    });
    let found_constants = collect_provider_request_constants_from_side_tables(
        &syntax,
        &dense_index,
        &resolved,
        &sources,
        DependencyScope::Product,
        std::slice::from_ref(&const_request),
        &[],
        BuildOperation::ProviderSelection,
    )
    .unwrap();
    assert_eq!(found_constants, vec![const_sym]);

    let mut applied_const_request = (*const_request).clone();
    applied_const_request.operands[1].application = Some(Arc::new(
        crate::declaration_selection::product_operands::ProductStaticOperandGraph::default(),
    ));
    let applied_const_err = collect_provider_request_constants_from_side_tables(
        &syntax,
        &dense_index,
        &resolved,
        &sources,
        DependencyScope::Product,
        &[Arc::new(applied_const_request)],
        &[],
        BuildOperation::ProviderSelection,
    )
    .unwrap_err();
    assert_eq!(
        applied_const_err[0].refusal_kind,
        Some(RefusalKind::Driver(
            DriverRefusalKind::ProviderSelectionInvalid
        ))
    );

    // Capture and rejoin roundtrip + negative twin for missing declaration.
    let origin_file = sources.get(product_id).unwrap().clone();
    let origin_decl = RetainedDeclaration::from_retained_parts(
        origin_file,
        Span::new(0, 1),
        symbols::SymbolKind::Machine,
    )
    .unwrap();
    let origin = crate::declaration_selection::BuildSelectionOrigin::from_retained_parts(
        origin_decl.clone(),
        origin_decl,
        Span::new(0, 1),
        Some(0),
    )
    .unwrap();
    let retained = capture_provider_selection_from_side_tables(
        &syntax,
        &dense_index,
        &resolved,
        &sources,
        DependencyScope::Product,
        &formed.selection,
        None,
        None,
        CompositionMode::Fused,
        origin,
    )
    .expect("capture provider selection");
    let rejoined = rejoin_in_scope_from_side_tables(
        &syntax,
        &dense_index,
        &resolved,
        &sources,
        std::slice::from_ref(&retained),
        DependencyScope::Product,
        false,
    )
    .expect("rejoin captured selection");
    assert_eq!(rejoined.len(), 1);
    assert_eq!(rejoined[0].subject.symbol, service_sym);
    assert_eq!(rejoined[0].provider.symbol, native_sym);

    // Negative twin: explicit rejoin in Build scope (where Product declarations are absent) fails closed.
    let missing_err = rejoin_in_scope_from_side_tables(
        &syntax,
        &dense_index,
        &resolved,
        &sources,
        std::slice::from_ref(&retained),
        DependencyScope::Build,
        false,
    )
    .unwrap_err();
    assert_eq!(
        missing_err[0].refusal_kind,
        Some(RefusalKind::Driver(
            DriverRefusalKind::RetainedDeclarationMissing
        ))
    );
    // Default rejoin skips unloaded dependency files instead of failing.
    let skipped = rejoin_in_scope_from_side_tables(
        &syntax,
        &dense_index,
        &resolved,
        &sources,
        std::slice::from_ref(&retained),
        DependencyScope::Build,
        true,
    )
    .unwrap();
    assert!(skipped.is_empty());
}
