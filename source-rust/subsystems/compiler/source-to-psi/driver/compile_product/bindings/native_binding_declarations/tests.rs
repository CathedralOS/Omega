//! These controls parse real Build binding requests, then supply a completed
//! host event. They check retained admission, without executing a Build.

use super::*;
use semantic_vocabulary::source_selections::ProductTarget;
use source_admission::SourceOrigin;
use source_admission::SourceResolutionStratum;
use source_provenance::DependencyScope;
use std::sync::Arc;
use symbol_resolved_trees_to_typed_trees as typing;
use syntax_trees_to_symbol_resolved_trees as resolution;

const PRELUDE: &str = r#"
public data Build { marker: u64; }
public boundary trait BuildBindingOperations {
    machine prepare(builder: @Build) -> u64 reaches none crashes none;
    machine bind_native<Locator>(activation: u64, target: u64, locator: Locator) reaches none crashes none;
}
public machine build_selection_receiver<'activation>(builder: @'activation mutable Build) -> @'activation mutable Build { builder }
public data BuildTarget [copy] { case LinuxX86_64; }
public const linux_x86_64: BuildTarget = BuildTarget::LinuxX86_64;
public machine build_selection_target(target: BuildTarget) -> u64 {
    match target { BuildTarget::LinuxX86_64 -> 1u64 }
}
"#;
const REQUIREMENT: &str =
    "public boundary trait Raw { machine read() -> u64 reaches none crashes none; }";

fn package(byte: u8) -> PackageKeyIdentity {
    PackageKeyIdentity::from_digest([byte; 32]).unwrap()
}

fn typed_requirement(
    requirement: &str,
    origin: SourceOrigin,
    owner: Option<PackageKeyIdentity>,
    stratum: SourceResolutionStratum,
    dependency: bool,
) -> TypedTrees {
    let path = if dependency {
        "dep::Raw::read"
    } else {
        "Raw::read"
    };
    typed_requirement_at(requirement, path, origin, owner, stratum, dependency)
}

fn typed_requirement_at(
    requirement: &str,
    path: &str,
    origin: SourceOrigin,
    owner: Option<PackageKeyIdentity>,
    stratum: SourceResolutionStratum,
    dependency: bool,
) -> TypedTrees {
    let build = format!(
        "machine build(builder: @mutable Build) {{\n\
         let locator: ForeignBinding<0, 0, 0> = ForeignBinding::Syscall {{ number: 9u64 }};\n\
         Build::bind_native::<{path}>(builder, linux_x86_64, locator);\n}}"
    );
    let mut sources = crate::source_inputs::SourceMap::default();
    if dependency {
        sources.retain_product_dependency_scope([(package(7), "dep", package(8))]);
    }
    let external = include_str!("../../../../../../../../source/library/core/external_binding.omg");
    let inputs = [
        (
            "root/build.omg",
            build.as_str(),
            "root",
            Some(package(7)),
            SourceOrigin::User,
            SourceResolutionStratum::Base,
            DependencyScope::Build,
        ),
        (
            "<build-prelude>",
            PRELUDE,
            "<build-prelude>",
            Some(package(7)),
            SourceOrigin::Toolchain,
            SourceResolutionStratum::Base,
            DependencyScope::Build,
        ),
        (
            "<build-prelude>/Build/mod.omg",
            "",
            "<build-prelude>",
            Some(package(7)),
            SourceOrigin::Toolchain,
            SourceResolutionStratum::Base,
            DependencyScope::Build,
        ),
        (
            "source/library/core/external_binding.omg",
            external,
            "source/library/core",
            None,
            SourceOrigin::Toolchain,
            SourceResolutionStratum::Base,
            DependencyScope::Build,
        ),
        (
            match stratum {
                SourceResolutionStratum::Base => "core/raw.omg",
                SourceResolutionStratum::CurrentActivationExtension
                | SourceResolutionStratum::DependencyActivationExtension => {
                    "core/.omega/generated/raw.omg"
                }
            },
            requirement,
            "core",
            owner,
            origin,
            stratum,
            DependencyScope::Product,
        ),
    ];
    let mut syntax = None;
    let mut ids = Vec::new();
    for (path, text, root, owner, origin, stratum, scope) in inputs {
        let id = sources
            .add_checked_instance(
                path.into(),
                text,
                root.into(),
                owner,
                origin,
                stratum,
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
                    crate::test_support::frontend_fixture::parse_syntax_trees_with_id(id, &tokens)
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
        crate::source_symbols::SourceScopedTopLevelBinding::prelude_module(ids[0], ids[2], "Build"),
        crate::source_symbols::SourceScopedTopLevelBinding::new(ids[0], ids[3], "ForeignBinding"),
        crate::source_symbols::SourceScopedTopLevelBinding::new(ids[0], ids[3], "DllImport"),
    ];
    let resolved = resolution::test_support::resolve_complete(request).unwrap();
    typing::lower_symbol_resolved_trees(&resolved).unwrap()
}

fn capture(typed: &TypedTrees) -> (Vec<CapturedNativeDeclaration>, Vec<CapturedNativeIntent>) {
    let author = typed
        .machines()
        .iter()
        .find(|machine| machine.name.as_str() == "build")
        .unwrap()
        .symbol;
    let request =
        crate::source_state::product_operand::collect_product_selection_occurrences(typed)
            .into_iter()
            .find(|occurrence| occurrence.request.operation == BuildOperation::NativeBinding)
            .unwrap()
            .request;
    let formation = NativeBindingFormations::new(typed)
        .form(author, Some(author), request.clone())
        .unwrap();
    let event = ExecutedNativeBinding {
        request,
        target: ProductTarget::LinuxX86_64,
        locator: semantic_vocabulary::NativeBindingLocator::Syscall { number: 9 },
        selecting_machine: formation.author,
    };
    capture_package_intents(typed, package(7), &[formation], &[event]).unwrap()
}

fn toolchain_product() -> TypedTrees {
    typed_requirement(
        REQUIREMENT,
        SourceOrigin::Toolchain,
        None,
        SourceResolutionStratum::Base,
        false,
    )
}

fn anchor(typed: &TypedTrees) -> source_admission::RetainedDeclaration {
    let owner = typed
        .traits()
        .iter()
        .find(|owner| typed.symbols.display_path(owner.symbol, "::") == "Raw")
        .unwrap();
    crate::source_symbols::retain_declaration(
        &typed.symbols,
        typed.trait_machine_signatures(owner)[0].symbol,
    )
    .unwrap()
}

fn assert_refusal(
    typed: &mut TypedTrees,
    declarations: &[CapturedNativeDeclaration],
    intents: &[CapturedNativeIntent],
    expected: DriverRefusalKind,
) {
    let errors = collect_captured(typed, declarations, intents)
        .expect_err("the captured binding must reject");
    assert!(
        errors
            .iter()
            .any(|error| error.refusal_kind == Some(diagnostics::RefusalKind::Driver(expected))),
        "expected {expected:?}: {errors:?}"
    );
}

#[test]
fn closed_native_requirements_rejoin_the_same_complete_argument() {
    const GENERIC: &str = "public boundary trait Raw { machine read<const Limit: u64>() -> u64 reaches none crashes none; }";
    let make = |path| {
        typed_requirement_at(
            GENERIC,
            path,
            SourceOrigin::User,
            Some(package(7)),
            SourceResolutionStratum::Base,
            false,
        )
    };
    let prepare = |typed: &mut TypedTrees| {
        let source = typed.clone();
        let lookup = crate::source_state::product_operand::ProductSourceLookups::new(&source);
        let author = typed
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == "build")
            .unwrap()
            .symbol;
        let occurrence =
            crate::source_state::product_operand::collect_product_selection_occurrences(&source)
                .into_iter()
                .find(|occurrence| occurrence.request.operation == BuildOperation::NativeBinding)
                .unwrap();
        typed_trees::product_operand::formation::prepare_product_requirement_operand(
            typed,
            &lookup,
            &occurrence.request.operands[0],
            author,
            None,
        )
    };
    let mut four = make("Raw::read<4>");
    let prepared = prepare(&mut four).unwrap();
    assert!(prepared.application.is_some() && prepared.closed_requirement.is_some());
    let (declarations, intents) = capture(&four);
    assert!(declarations[0].application.is_some());
    let mut receiving = make("Raw::read<4>");
    // The receiver prepared a different application in the producer's first slot.
    let mut eight = make("Raw::read<8>");
    prepare(&mut eight).unwrap();
    let (other, _) = capture(&eight);
    let other_selections = collect_captured(&mut receiving, &other, &intents).unwrap();
    let [other_selection] = other_selections.as_slice() else {
        panic!("one other closed binding must rejoin")
    };
    super::require_canonical_requirement(other_selection, &receiving).unwrap();
    let selections = collect_captured(&mut receiving, &declarations, &intents).unwrap();
    let [selection] = selections.as_slice() else {
        panic!("one binding must rejoin")
    };
    assert!(selection.application.is_some());
    assert_eq!(
        prepared.closed_requirement,
        Some(other_selection.requirement)
    );
    assert_ne!(prepared.closed_requirement, Some(selection.requirement));
    assert_eq!(
        selection.requirement_identity,
        declarations[0].requirement_identity
    );
    super::require_canonical_requirement(selection, &receiving).unwrap();
    let mut missing = selection.clone();
    missing.application = None;
    assert_eq!(
        super::require_canonical_requirement(&missing, &receiving).unwrap_err(),
        "native binding lost its complete requirement application"
    );
    let closed = receiving
        .closed_requirement_application(selection.requirement)
        .unwrap();
    assert_eq!(receiving.symbols.name(closed.template), "read");
    assert_eq!(closed.portable_local_arguments.len(), 1);
    assert_ne!(selection.requirement, closed.template);

    let mut changed_handle = selection.clone();
    changed_handle.application = other_selection.application;
    assert_eq!(
        super::require_canonical_requirement(&changed_handle, &receiving).unwrap_err(),
        "native binding application selects another closed requirement"
    );
    assert_ne!(
        declarations[0].requirement_identity,
        other[0].requirement_identity
    );
    assert_eq!(
        selection
            .requirement_identity_for(&receiving, other_selection.requirement)
            .unwrap(),
        None,
        "an explicitly bound tuple must not supply a different application"
    );
    assert_eq!(
        selection
            .requirement_identity_for(&receiving, selection.requirement)
            .unwrap(),
        Some(selection.requirement_identity.clone())
    );

    let (family_declarations, family_intents) = capture(&make("Raw::read"));
    let family = collect_captured(&mut receiving, &family_declarations, &family_intents).unwrap();
    let [family] = family.as_slice() else {
        panic!("one generic binding must rejoin")
    };
    assert!(family.application.is_none());
    for actual in [selection, other_selection] {
        assert_eq!(
            family
                .requirement_identity_for(&receiving, actual.requirement)
                .unwrap(),
            Some(actual.requirement_identity.clone()),
            "one authored generic binding supplies each exact checked tuple"
        );
    }
    assert_eq!(
        family
            .requirement_identity_for(&receiving, SymbolHandle::default())
            .unwrap(),
        None
    );
    let mut changed_family = family.clone();
    changed_family.requirement_identity.push_str("changed");
    assert_eq!(
        changed_family
            .requirement_identity_for(&receiving, selection.requirement)
            .unwrap_err(),
        "native binding lost its checked requirement identity"
    );

    let value = other[0]
        .application
        .as_ref()
        .unwrap()
        .graph
        .operands
        .iter()
        .find_map(|(_, operand)| operand.integer.clone())
        .unwrap();
    let mut wrong = declarations.clone();
    let mut changed = 0;
    wrong[0]
        .application
        .as_mut()
        .unwrap()
        .graph
        .operands
        .for_each_mut(|_, operand| {
            if operand.integer.is_some() {
                operand.integer = Some(value.clone());
                changed += 1;
            }
        });
    assert_eq!(changed, 1, "only the closed argument changes");
    assert_refusal(
        &mut make("Raw::read<4>"),
        &wrong,
        &intents,
        DriverRefusalKind::RetainedApplicationMismatch,
    );

    let error = prepare(&mut make("Raw::read<4, 8>")).unwrap_err();
    assert!(
        error
            .iter()
            .any(|error| error.message.contains("complete argument tuple")),
        "{error:?}"
    );
}

#[test]
fn captured_public_toolchain_product_binding_keeps_its_supplier() {
    let (declarations, intents) = capture(&toolchain_product());
    let mut receiving = toolchain_product();
    let selections = collect_captured(&mut receiving, &declarations, &intents).unwrap();
    let [selection] = selections.as_slice() else {
        panic!("one executed binding must survive")
    };
    super::require_canonical_requirement(selection, &receiving).unwrap();
    assert_eq!(
        receiving
            .symbols
            .symbol_product_package_identity(selection.requirement),
        None
    );
    assert_eq!(selection.supplier_package, package(7));
    assert_eq!(selection.producer, declarations[0].source.producer);
    assert_eq!(
        selection.source_occurrence_digest,
        declarations[0].source.source_occurrence_digest
    );
    assert_eq!(selection.target, intents[0].target);
    assert_eq!(selection.locator, intents[0].locator);
}

#[test]
fn captured_native_bindings_preserve_package_and_dependency_ownership() {
    for dependency in [false, true] {
        let owner = if dependency { package(8) } else { package(7) };
        let mut typed = typed_requirement(
            REQUIREMENT,
            SourceOrigin::User,
            Some(owner),
            SourceResolutionStratum::Base,
            dependency,
        );
        let (declarations, intents) = capture(&typed);
        assert_eq!(
            declarations[0].dependency_alias.as_deref(),
            dependency.then_some("dep")
        );
        let selections = collect_captured(&mut typed, &declarations, &intents).unwrap();
        assert_eq!(selections.len(), 1);
        assert_eq!(
            typed
                .symbols
                .symbol_product_package_identity(selections[0].requirement),
            Some(owner)
        );
    }
}

#[test]
fn captured_toolchain_binding_does_not_authorize_other_ownerless_sources() {
    let (declarations, intents) = capture(&toolchain_product());
    // Even a receipt naming the exact receiving declaration cannot make a
    // private, user-authored, contract-only or temporally hidden source visible.
    for (text, origin, stratum) in [
        (
            "boundary trait Raw { machine read() -> u64 reaches none crashes none; }",
            SourceOrigin::Toolchain,
            SourceResolutionStratum::Base,
        ),
        (
            REQUIREMENT,
            SourceOrigin::User,
            SourceResolutionStratum::Base,
        ),
        (
            REQUIREMENT,
            SourceOrigin::ToolchainContract,
            SourceResolutionStratum::Base,
        ),
        (
            REQUIREMENT,
            SourceOrigin::Toolchain,
            SourceResolutionStratum::CurrentActivationExtension,
        ),
    ] {
        let mut receiving = typed_requirement(text, origin, None, stratum, false);
        let mut forged = declarations.clone();
        forged[0].requirement = anchor(&receiving);
        assert_refusal(
            &mut receiving,
            &forged,
            &intents,
            DriverRefusalKind::CapturedNativeScopeInvalid,
        );
    }
    let mut receiving = typed_requirement(
        REQUIREMENT,
        SourceOrigin::Toolchain,
        None,
        SourceResolutionStratum::Base,
        true,
    );
    let mut forged = declarations.clone();
    forged[0].source.requirement_path = "dep::Raw::read".into();
    forged[0].dependency_alias = Some("dep".into());
    assert_refusal(
        &mut receiving,
        &forged,
        &intents,
        DriverRefusalKind::CapturedNativeScopeInvalid,
    );
}

#[test]
fn captured_toolchain_binding_keeps_complete_source_and_signature_custody() {
    let (declarations, intents) = capture(&toolchain_product());
    let mut receiving = toolchain_product();
    let mut changed = declarations.clone();
    changed[0].requirement_identity.push_str(" changed");
    assert_refusal(
        &mut receiving,
        &changed,
        &intents,
        DriverRefusalKind::CapturedNativeIdentityMismatch,
    );
    let mut changed = declarations.clone();
    changed[0].dependency_alias = Some("dep".into());
    assert_refusal(
        &mut receiving,
        &changed,
        &intents,
        DriverRefusalKind::CapturedNativeScopeInvalid,
    );
    for changed_source in [
        {
            let mut source = declarations[0].requirement.source().clone();
            source.origin = SourceOrigin::ToolchainContract;
            source
        },
        {
            let mut source = declarations[0].requirement.source().clone();
            source.source = format!("{}\n", source.source).into();
            source
        },
        {
            let mut source = declarations[0].requirement.source().clone();
            source.dependency_scope = DependencyScope::Build;
            source
        },
    ] {
        let mut changed = declarations.clone();
        let original = &declarations[0].requirement;
        changed[0].requirement = source_admission::RetainedDeclaration::from_retained_parts(
            changed_source,
            original.span(),
            original.kind(),
        )
        .unwrap();
        assert_refusal(
            &mut receiving,
            &changed,
            &intents,
            DriverRefusalKind::RetainedDeclarationMissing,
        );
    }
    let original = &declarations[0].requirement;
    let mut shortened = original.span();
    shortened.end -= 1;
    for (span, kind) in [
        (shortened, original.kind()),
        (original.span(), symbols::SymbolKind::Data),
    ] {
        let mut changed = declarations.clone();
        changed[0].requirement = source_admission::RetainedDeclaration::from_retained_parts(
            original.source().clone(),
            span,
            kind,
        )
        .unwrap();
        assert_refusal(
            &mut receiving,
            &changed,
            &intents,
            DriverRefusalKind::RetainedDeclarationMissing,
        );
    }
}

#[test]
fn closed_native_array_storage_uses_the_checked_constant_extents() {
    use crate::source_state::types::{FixedArrayLength, TypeReferenceNode};

    let mut typed = typed_requirement_at(
        "public boundary trait Raw { machine read<const Units: u64, const Bytes: u64>(source: @[u16; Units], output: @mutable [u8; Bytes]) -> u64 reaches none crashes none; }",
        "Raw::read<4,8>",
        SourceOrigin::User,
        Some(package(7)),
        SourceResolutionStratum::Base,
        false,
    );
    let source = typed.clone();
    let lookup = crate::source_state::product_operand::ProductSourceLookups::new(&source);
    let author = typed
        .machines()
        .iter()
        .find(|machine| machine.name.as_str() == "build")
        .unwrap()
        .symbol;
    let occurrence =
        crate::source_state::product_operand::collect_product_selection_occurrences(&source)
            .into_iter()
            .find(|occurrence| occurrence.request.operation == BuildOperation::NativeBinding)
            .unwrap();
    let prepared = typed_trees::product_operand::formation::prepare_product_requirement_operand(
        &mut typed,
        &lookup,
        &occurrence.request.operands[0],
        author,
        None,
    )
    .unwrap();
    let requirement = prepared
        .closed_requirement
        .expect("the exact applied requirement");
    let typed = crate::source_state::FrozenTypedTrees::from(typed);
    let catalog = typed.boundary_signatures();
    let id = *catalog
        .abi_for_boundary(requirement)
        .expect("retained ABI row")
        .as_ref()
        .unwrap();
    let abi = catalog
        .abi_signatures()
        .iter()
        .find(|abi| abi.id == id)
        .unwrap();
    assert_eq!(
        abi.operands.len(),
        2,
        "both original constant arguments stay in the ABI key"
    );
    let projection = abi
        .projections_in_context(&typed, DependencyScope::Product)
        .next()
        .unwrap();
    let storage = projection.storage.as_ref().unwrap();
    assert!(
        storage.substitutions.is_empty(),
        "the checked header is already closed"
    );
    assert_eq!(storage.parameters.len(), 2);
    for (&reference, length) in storage.parameters.iter().zip([4, 8]) {
        let TypeReferenceNode::Reference { referee, .. } =
            typed.type_reference_table.type_reference(reference)
        else {
            panic!("the ABI keeps the declared reference carrier")
        };
        assert!(
            matches!(typed.type_reference_table.type_reference(*referee),
                TypeReferenceNode::FixedArray { length: FixedArrayLength::Literal(actual), .. } if *actual == length
            ),
            "the ABI must retain each concrete array extent"
        );
    }
}

#[test]
fn closed_callback_registrar_requirements_capture_rejoin_and_reject_substitutions() {
    let make = |path: &str| {
        typed_requirement_at(
            "public boundary trait TimerCallback {
                machine call(tick: u32) -> u32 reaches none crashes none;
            }
            public boundary trait WrongCallback {
                machine call(tick: u32) -> u32 reaches none crashes none;
            }
            public TimerHandler satisfies TimerCallback {
                machine call(tick: u32) -> u32 reaches none crashes none { tick + 1 }
            }
            public OtherHandler satisfies TimerCallback {
                machine call(tick: u32) -> u32 reaches none crashes none { tick + 2 }
            }
            public WrongHandler satisfies WrongCallback {
                machine call(tick: u32) -> u32 reaches none crashes none { tick + 3 }
            }
            public boundary trait Registrar {
                machine register<const Selected: TimerCallback::call>(
                    native callback handler from Selected,
                    seed: u32
                ) -> u32 reaches none crashes none;
            }",
            path,
            SourceOrigin::User,
            Some(package(7)),
            SourceResolutionStratum::Base,
            false,
        )
    };
    let prepare = |typed: &mut TypedTrees| {
        let source = typed.clone();
        let lookup = crate::source_state::product_operand::ProductSourceLookups::new(&source);
        let author = typed
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == "build")
            .unwrap()
            .symbol;
        let occurrence =
            crate::source_state::product_operand::collect_product_selection_occurrences(&source)
                .into_iter()
                .find(|occurrence| occurrence.request.operation == BuildOperation::NativeBinding)
                .unwrap();
        typed_trees::product_operand::formation::prepare_product_requirement_operand(
            typed,
            &lookup,
            &occurrence.request.operands[0],
            author,
            None,
        )
    };

    let mut timer = make("Registrar::register<TimerHandler::call>");
    let prepared = prepare(&mut timer).unwrap();
    assert!(prepared.application.is_some() && prepared.closed_requirement.is_some());
    let (declarations, intents) = capture(&timer);
    assert!(declarations[0].application.is_some());

    let mut other = make("Registrar::register<OtherHandler::call>");
    prepare(&mut other).unwrap();
    let (other_declarations, _) = capture(&other);
    assert_ne!(
        declarations[0].requirement_identity,
        other_declarations[0].requirement_identity
    );

    // Rejoin in a fresh receiver where OtherHandler::call takes the first slot.
    let mut receiving = make("Registrar::register<TimerHandler::call>");
    let other_selections = collect_captured(&mut receiving, &other_declarations, &intents).unwrap();
    let [other_selection] = other_selections.as_slice() else {
        panic!("one other closed callback registrar binding must rejoin")
    };
    super::require_canonical_requirement(other_selection, &receiving).unwrap();

    let selections = collect_captured(&mut receiving, &declarations, &intents).unwrap();
    let [selection] = selections.as_slice() else {
        panic!("one closed callback registrar binding must rejoin")
    };
    assert!(selection.application.is_some());
    assert_eq!(
        selection.requirement_identity,
        declarations[0].requirement_identity
    );
    super::require_canonical_requirement(selection, &receiving).unwrap();
    assert_eq!(
        selection
            .requirement_identity_for(&receiving, other_selection.requirement)
            .unwrap(),
        None,
        "an explicitly bound callback registrar must not supply a different handler"
    );
    assert_eq!(
        selection
            .requirement_identity_for(&receiving, selection.requirement)
            .unwrap(),
        Some(selection.requirement_identity.clone())
    );

    // Generic Registrar::register supplies both concrete callback applications.
    let (family_declarations, family_intents) = capture(&make("Registrar::register"));
    let family = collect_captured(&mut receiving, &family_declarations, &family_intents).unwrap();
    let [family] = family.as_slice() else {
        panic!("one generic callback registrar binding must rejoin")
    };
    assert!(family.application.is_none());
    for actual in [selection, other_selection] {
        assert_eq!(
            family
                .requirement_identity_for(&receiving, actual.requirement)
                .unwrap(),
            Some(actual.requirement_identity.clone()),
            "one authored generic binding supplies each checked callback tuple"
        );
    }

    // Saved-input substitution: replacing TimerHandler::call's retained anchor
    // with OtherHandler::call's anchor must fail identity verification.
    let other_anchor = other_declarations[0]
        .application
        .as_ref()
        .unwrap()
        .graph
        .names
        .iter()
        .find_map(|(_, name)| (name.text == "call").then_some(name.declaration).flatten())
        .expect("captured callback argument must keep its declaration anchor");
    let mut substituted = declarations.clone();
    let mut changed = 0;
    substituted[0]
        .application
        .as_mut()
        .unwrap()
        .graph
        .names
        .for_each_mut(|_, name| {
            if name.text == "call" && name.declaration.is_some() {
                name.declaration = Some(other_anchor);
                changed += 1;
            }
        });
    assert!(changed >= 1, "callback declaration anchor must change");
    assert_refusal(
        &mut make("Registrar::register<TimerHandler::call>"),
        &substituted,
        &intents,
        DriverRefusalKind::RetainedApplicationMismatch,
    );

    // Nominal contract check: a handler satisfying a different callback trait rejects.
    let wrong = prepare(&mut make("Registrar::register<WrongHandler::call>")).unwrap_err();
    assert!(
        wrong
            .iter()
            .any(|error| error.message.contains("must satisfy the exact requirement")),
        "{wrong:?}"
    );
}
