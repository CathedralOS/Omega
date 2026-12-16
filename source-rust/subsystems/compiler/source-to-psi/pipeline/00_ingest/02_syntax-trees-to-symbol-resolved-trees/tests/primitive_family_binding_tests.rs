/*
    An authored token binding whose operands name no declared type or domain
    joins a primitive operator family, which only the core semantic-home owner
    publishes. The spelled path is not a home: use sites select by operand
    types alone. Every introducer answers the same rule.
*/

use crate::frontend_fixture::Lexer;
use crate::resolver::{ResolutionRequest, resolve_complete as resolve};
use diagnostics::{Diagnostic, RefusalKind, ResolutionRefusalKind};

fn diagnostics(source_text: &str) -> Vec<Diagnostic> {
    let tokens = Lexer::new(source_text).tokenize().unwrap();
    let mut sources = crate::source_inputs::SourceMap::default();
    let source_id = sources
        .add("primitive-family/main.omg".into(), source_text.to_owned())
        .source_id;
    let syntax = crate::frontend_fixture::parse_syntax_trees_with_id(source_id, &tokens).unwrap();
    match resolve(ResolutionRequest {
        syntax,
        sources: Some(std::sync::Arc::new(sources)),
        top_level_bindings: Vec::new(),
        retained_base: None,
    }) {
        Ok(_) => Vec::new(),
        Err(diagnostics) => diagnostics,
    }
}

fn rejects_as_primitive_family(source_text: &str) -> bool {
    diagnostics(source_text).iter().any(|diagnostic| {
        diagnostic.refusal_kind
            == Some(RefusalKind::Resolution(
                ResolutionRefusalKind::PrimitiveOperatorFamilyReserved,
            ))
            && diagnostic.source_span.is_some()
    })
}

#[test]
fn every_introducer_over_primitive_operands_joins_the_primitive_family() {
    for declaration in [
        "boundary machine - Mine::replacement(left: u32, right: u32) -> u32;",
        "boundary machine - u32::replacement(left: u32, right: u32) -> u32;",
        "boundary machine == Comparison::equal(left: i32, right: i32) -> bool;",
        "boundary machine == Float::equal(left: f64, right: f64) -> bool;",
        "machine + add(left: u8, right: u8) -> u8 { left }",
    ] {
        assert!(rejects_as_primitive_family(declaration), "{declaration}");
    }
}

#[test]
fn a_compiler_policy_qualifier_is_not_a_declared_home() {
    assert!(rejects_as_primitive_family(
        "boundary machine - Mine::replacement(left: u32 in Wrapping, right: u32 in Wrapping) -> u32 in Wrapping;"
    ));
}

/*
    A package's own `domain u8::Wrapping;` is a declared home for its `+`;
    an undeclared bare `Wrapping` has no declaration and joins the primitive family.
*/
#[test]
fn a_packages_own_wrapping_domain_is_a_declared_home() {
    let binding = "machine + add(x: u8 in Wrapping, y: u8) -> u8 in Wrapping { x }";
    assert!(diagnostics(&format!("domain u8::Wrapping;\n{binding}")).is_empty());
    assert!(rejects_as_primitive_family(binding));
}

#[test]
fn a_declared_data_or_domain_operand_is_a_home_whatever_the_path() {
    for source_text in [
        "data Meter { value: u32; }\nboundary machine + Float::add(left: Meter, right: Meter) -> Meter;",
        "domain u32::Mine;\nboundary machine - Comparison::subtract(left: u32 in Mine, right: u32 in Mine) -> u32;",
    ] {
        assert!(
            diagnostics(source_text).is_empty(),
            "{source_text}: {:?}",
            diagnostics(source_text)
        );
    }
}

type ScopedSource<'a> = (
    &'a str,
    &'a str,
    source_provenance::DependencyScope,
    source_admission::SourceOrigin,
);

fn scoped_sources(
    units: &[ScopedSource<'_>],
) -> Result<crate::source_resolved::SymbolResolvedTrees, Vec<diagnostics::Diagnostic>> {
    scoped_sources_with_imports(units, &[])
}

fn scoped_sources_with_imports(
    units: &[ScopedSource<'_>],
    imports: &[(&str, &str, &str)],
) -> Result<crate::source_resolved::SymbolResolvedTrees, Vec<diagnostics::Diagnostic>> {
    let mut sources = crate::source_inputs::SourceMap::default();
    let mut syntax = syntax_trees::SyntaxTrees::default();
    for (path, text, scope, origin) in units {
        let path = std::path::PathBuf::from(path);
        let root = std::path::PathBuf::from(path.components().next().unwrap().as_os_str());
        let source = sources
            .add_checked_instance(
                path,
                *text,
                root,
                None,
                *origin,
                source_admission::SourceResolutionStratum::Base,
                *scope,
            )
            .source_id;
        let tokens = Lexer::new(text).tokenize().unwrap();
        let unit = crate::frontend_fixture::parse_syntax_trees_with_id(source, &tokens).unwrap();
        syntax.extend_from(&unit);
    }
    let top_level_bindings = crate::fixtures::fixture_file_bindings(&sources, imports);
    resolve(ResolutionRequest {
        syntax,
        sources: Some(std::sync::Arc::new(sources)),
        top_level_bindings,
        retained_base: None,
    })
}

#[test]
fn satisfaction_selects_a_requirement_from_the_authored_file_alias() {
    use source_admission::SourceOrigin;
    use source_provenance::DependencyScope;

    let traits = "public trait Group { machine run(); }";
    let check = |source: &str| {
        scoped_sources_with_imports(
            &[
                (
                    "app/group.omg",
                    traits,
                    DependencyScope::Product,
                    SourceOrigin::User,
                ),
                (
                    "app/main.omg",
                    source,
                    DependencyScope::Product,
                    SourceOrigin::User,
                ),
            ],
            &[("app/main.omg", "app/group.omg", "group")],
        )
    };
    let exact = "use group.omg as group; machine test() satisfies |group|::Group::run {}";
    check(exact).expect("the selected file declares this requirement");
    let missing = exact.replace("::run", "::absent");
    let errors = check(&missing).expect_err("an existing trait must own the named member");
    let diagnostic = errors
        .iter()
        .find(|error| {
            error.refusal_kind
                == Some(RefusalKind::Resolution(
                    ResolutionRefusalKind::InvalidSatisfactionTarget,
                ))
                && error.message.contains("Group::absent")
        })
        .unwrap_or_else(|| panic!("expected a missing satisfaction target, got {errors:?}"));
    let span = diagnostic
        .source_span
        .expect("the authored member token")
        .span;
    assert_eq!(&missing[span.start..span.end], "absent");
}

#[test]
fn domain_token_homes_keep_distinct_build_and_product_instances() {
    use source_admission::SourceOrigin;
    use source_provenance::DependencyScope;
    let text = "domain<T, const U: u64> T::Quantity<U>;\n\
            machine + Quantity::add(left: u32 in Quantity<1>, right: u32 in Quantity<1>) \
            -> u32 in Quantity<1> { left }";
    let program = scoped_sources(&[
        (
            "core/units.omg",
            text,
            DependencyScope::Build,
            SourceOrigin::Toolchain,
        ),
        (
            "core/units.omg",
            text,
            DependencyScope::Product,
            SourceOrigin::Toolchain,
        ),
    ])
    .unwrap();
    let domains = program.domain_definitions.iter().collect::<Vec<_>>();
    assert_eq!(domains.len(), 2);
    assert_ne!(domains[0].symbol, domains[1].symbol);
    assert_eq!(program.machines.len(), 2);
    let source_of = |symbol| program.symbols.symbol_source_span(symbol).unwrap();
    let sources = program.symbols.source_map().unwrap();
    for scope in [DependencyScope::Build, DependencyScope::Product] {
        let domain = domains
            .iter()
            .find(|domain| {
                sources
                    .file_at(source_of(domain.symbol))
                    .unwrap()
                    .dependency_scope
                    == scope
            })
            .expect("each checked scope declares a domain");
        let source = source_of(domain.symbol).source_id;
        let mut bindings = program
            .machines
            .iter()
            .filter(|binding| source_of(binding.symbol).source_id == source);
        let binding = bindings
            .next()
            .expect("each checked instance declares a binding");
        assert!(bindings.next().is_none());
        assert_eq!(binding.attached_domain_symbol, domain.symbol);
        assert!(domain.semantic_roles.is_empty());
    }
}

#[test]
fn inactive_retained_token_bindings_do_not_rejoin_a_product_frontier() {
    use source_admission::SourceOrigin;
    use source_provenance::DependencyScope;
    let text = "domain<T, const U: u64> T::Quantity<U>;\n\
            machine + Quantity::add(left: u32 in Quantity<1>, right: u32 in Quantity<1>) \
            -> u32 in Quantity<1> { left }";
    let mut program = scoped_sources(&[
        (
            "core/units.omg",
            text,
            DependencyScope::Build,
            SourceOrigin::Toolchain,
        ),
        (
            "core/units.omg",
            text,
            DependencyScope::Product,
            SourceOrigin::Toolchain,
        ),
    ])
    .unwrap();
    let mut sources = program.symbols.source_map().unwrap().as_ref().clone();
    sources.retain_selected_sources(|file| file.dependency_scope == DependencyScope::Product);
    program.symbols = program
        .symbols
        .begin_source_activation(std::sync::Arc::new(sources), Vec::new())
        .unwrap()
        .finish();
    assert_eq!(program.machines.len(), 2);
    let sources = program.symbols.source_map().unwrap();
    let binding_in = |scope| {
        program
            .machines
            .iter()
            .find(|machine| {
                let span = program.symbols.symbol_source_span(machine.symbol).unwrap();
                sources.file_at(span).unwrap().dependency_scope == scope
            })
            .expect("both checked instances remain in the retained forest")
    };
    let build = binding_in(DependencyScope::Build);
    let product = binding_in(DependencyScope::Product);
    assert!(!program.symbols.symbol_source_is_selected(build.symbol));
    assert!(program.symbols.symbol_source_is_selected(product.symbol));
    assert_ne!(build.attached_domain_symbol, product.attached_domain_symbol);
    let product_home = product.attached_domain_symbol;
    crate::selections::machine_token_bindings::reject_duplicate_direct_token_bindings(&mut program)
        .unwrap();

    // A newly selected binding still has to name its semantic home. The
    // retained inactive copy must neither reject the valid twin nor supply
    // missing qualification to the invalid one.
    for qualified in [true, false] {
        let suffix = if qualified { " in Quantity<1>" } else { "" };
        let text = format!(
            "machine - Quantity::subtract(left: u32{suffix}, right: u32{suffix}) -> u32{suffix} {{ left }}"
        );
        let mut sources = program.symbols.source_map().unwrap().as_ref().clone();
        let source = sources
            .add_checked_instance(
                "core/current.omg".into(),
                text.clone(),
                "core".into(),
                None,
                SourceOrigin::Toolchain,
                source_admission::SourceResolutionStratum::Base,
                DependencyScope::Product,
            )
            .source_id;
        let tokens = Lexer::new(&text).tokenize().unwrap();
        let syntax = crate::frontend_fixture::parse_syntax_trees_with_id(source, &tokens).unwrap();
        let result = resolve(ResolutionRequest {
            syntax,
            sources: Some(std::sync::Arc::new(sources)),
            top_level_bindings: Vec::new(),
            retained_base: Some(std::sync::Arc::new(program.clone())),
        });
        if qualified {
            let extension = result.unwrap();
            let binding = extension
                .machines
                .iter()
                .find(|machine| {
                    extension
                        .symbols
                        .symbol_source_span(machine.symbol)
                        .is_some_and(|span| span.source_id == source)
                })
                .expect("the new Product binding remains in the resolved extension");
            assert_eq!(binding.attached_domain_symbol, product_home);
        } else {
            let errors = result.unwrap_err();
            let [error] = errors.as_slice() else {
                panic!("expected one missing-home diagnostic: {errors:?}");
            };
            assert_eq!(error.source_span.map(|span| span.source_id), Some(source));
            assert_eq!(
                error.refusal_kind,
                Some(RefusalKind::Resolution(
                    ResolutionRefusalKind::MissingOperatorDomainHome
                )),
                "{error:?}"
            );
        }
    }
}

#[test]
fn an_unimported_same_leaf_domain_does_not_supply_an_operand_home() {
    use source_admission::SourceOrigin;
    use source_provenance::DependencyScope;
    let errors = scoped_sources(&[
        ("foreign/domain.omg", "public domain u32::Mine;", DependencyScope::Product, SourceOrigin::User),
        ("requester/main.omg", "boundary machine - Comparison::subtract(left: u32 in Mine, right: u32 in Mine) -> u32;", DependencyScope::Product, SourceOrigin::User),
    ]).unwrap_err();
    assert!(
        errors.iter().any(|error| {
            error.refusal_kind
                == Some(RefusalKind::Resolution(
                    ResolutionRefusalKind::PrimitiveOperatorFamilyReserved,
                ))
                && error.source_span.is_some()
        }),
        "{errors:?}"
    );
}

#[test]
fn only_the_declaring_domain_owns_a_core_content_projection() {
    use language_core::bundled_files::BundledFile;
    use source_admission::SourceOrigin;
    use source_provenance::DependencyScope;

    let content = std::str::from_utf8(bundled_declarations::bytes(BundledFile::CoreContent))
        .expect("bundled content.omg is UTF-8");
    let selected = |source| {
        scoped_sources_with_imports(
            &[
                (
                    "core/memory/content.omg",
                    content,
                    DependencyScope::Product,
                    SourceOrigin::Toolchain,
                ),
                (
                    "app/main.omg",
                    source,
                    DependencyScope::Product,
                    SourceOrigin::User,
                ),
            ],
            &[("app/main.omg", "core/memory/content.omg", "algebra")],
        )
    };
    let declaration = r#"use {omega}/language/core/memory/content.omg as algebra;
        data Unit {}
        data Region { length: u64; }
        domain Region::Owned;
        machine Owned::measure(subject: @Region) -> |algebra|::CountedQuantity<Unit>
        satisfies |algebra|::Content<Region, |algebra|::CountedQuantity<Unit>>::project {
            |algebra|::CountedQuantity { magnitude: 0 }
        }"#;
    let program = selected(declaration).expect("a projection declared on the domain");
    let owner = program
        .domain_definitions
        .iter()
        .find(|domain| domain.name.as_str() == "Region::Owned")
        .unwrap();
    let projection = program
        .machines
        .iter()
        .find(|machine| machine.name.as_str() == "Owned::measure")
        .unwrap();
    assert_eq!(projection.attached_domain_symbol, owner.symbol);
    assert_eq!(owner.content_projections, [projection.symbol]);

    let second = declaration[declaration.find("machine Owned::measure").unwrap()..]
        .replace("Owned::measure", "Owned::another");
    let twice = format!("{declaration}\n{second}");
    let errors = selected(&twice).expect_err("one exact domain may publish only one projection");
    assert!(
        errors.iter().any(|error| {
            error.refusal_kind
                == Some(RefusalKind::Resolution(
                    ResolutionRefusalKind::InvalidContentProjection,
                ))
                && error.source_span.is_some()
        }),
        "{errors:?}"
    );
    let separate = format!(
        "{declaration}\ndomain Region::Other;\n{}",
        second.replace("Owned::another", "Other::another")
    );
    let separate =
        selected(&separate).expect("two qualifications can each publish their own projection");
    assert_eq!(
        separate
            .domain_definitions
            .iter()
            .filter(|domain| domain.content_projections.len() == 1)
            .count(),
        2
    );

    let unowned = declaration.replace("machine Owned::measure", "machine measure");
    let errors = selected(&unowned).expect_err("a free machine has no domain owner");
    assert!(
        errors.iter().any(|error| {
            error.refusal_kind
                == Some(RefusalKind::Resolution(
                    ResolutionRefusalKind::InvalidContentProjection,
                ))
                && error.source_span.is_some()
        }),
        "{errors:?}"
    );

    let ordinary = r#"data Region { length: u64; }
        trait Content<Owner, A> { machine project(subject: @Owner) -> A; }
        machine measure(subject: @Region) -> u64
        satisfies Content<Region, u64>::project { subject.length }"#;
    let ordinary = scoped_sources(&[(
        "app/ordinary.omg",
        ordinary,
        DependencyScope::Product,
        SourceOrigin::User,
    )])
    .expect("a user trait with the same name has its ordinary conformance rules");
    assert!(
        ordinary
            .machines
            .iter()
            .all(|machine| !machine.attached_domain_symbol.is_valid())
    );
}

#[test]
fn a_file_import_can_name_a_domain_but_only_its_package_can_publish_the_projection() {
    use language_core::bundled_files::BundledFile;
    use source_admission::SourceOrigin;
    use source_provenance::DependencyScope;

    let content = std::str::from_utf8(bundled_declarations::bytes(BundledFile::CoreContent))
        .expect("bundled content.omg is UTF-8");
    let owner = "public data Region { length: u64; } public domain Region::Owned;";
    let projection = r#"
        data Unit {}
        machine |storage|::Region::Owned::measure(subject: @|storage|::Region)
        -> |algebra|::CountedQuantity<Unit>
        satisfies |algebra|::Content<|storage|::Region, |algebra|::CountedQuantity<Unit>>::project {
            |algebra|::CountedQuantity { magnitude: 0 }
        }"#;
    let check = |path| {
        scoped_sources_with_imports(
            &[
                (
                    "core/memory/content.omg",
                    content,
                    DependencyScope::Product,
                    SourceOrigin::Toolchain,
                ),
                (
                    "resource/types.omg",
                    owner,
                    DependencyScope::Product,
                    SourceOrigin::User,
                ),
                (
                    path,
                    projection,
                    DependencyScope::Product,
                    SourceOrigin::User,
                ),
            ],
            &[
                (path, "resource/types.omg", "storage"),
                (path, "core/memory/content.omg", "algebra"),
            ],
        )
    };
    let mut owned = check("resource/projection.omg")
        .expect("the owner package can define the projection in a sibling file");
    let domain = owned
        .domain_definitions
        .iter()
        .find(|domain| domain.name.as_str() == "Region::Owned")
        .expect("the domain in the imported file");
    let domain_symbol = domain.symbol;
    let [projection_symbol] = domain.content_projections.as_slice() else {
        panic!("the domain must retain its sibling file's projection")
    };
    let projection_symbol = *projection_symbol;
    assert_eq!(
        owned
            .machine(projection_symbol)
            .unwrap()
            .attached_domain_symbol,
        domain_symbol,
    );
    let mut sources = owned.symbols.source_map().unwrap().as_ref().clone();
    let projection_source = owned
        .symbols
        .symbol_source_span(projection_symbol)
        .unwrap()
        .source_id;
    sources.retain_selected_sources(|file| file.source_id != projection_source);
    owned.symbols = owned
        .symbols
        .begin_source_activation(std::sync::Arc::new(sources), Vec::new())
        .unwrap()
        .finish();
    crate::names::domain_attachments::resolve_machine_domain_homes(&mut owned)
        .expect("retained declarations keep the authored projection dependency");
    assert!(!owned.symbols.symbol_source_is_selected(projection_symbol));
    assert_eq!(
        owned
            .domain_definition_by_symbol(domain_symbol)
            .unwrap()
            .content_projections,
        [projection_symbol],
    );
    let errors = check("consumer/projection.omg")
        .expect_err("moving the same projection to another package must refuse");
    assert!(
        errors.iter().any(|error| {
            error.refusal_kind
                == Some(RefusalKind::Resolution(
                    ResolutionRefusalKind::InvalidContentProjection,
                ))
                && error.source_span.is_some()
        }),
        "{errors:?}"
    );
}

#[test]
fn data_owned_machine_is_refused_while_static_machine_and_domain_projection_resolve() {
    use super::resolve_side_table;
    use symbol_resolved_trees::side_table::ResolveRefusalKind;

    let positive = r#"
        data Counter { value: u64; }
        domain Counter::Active requires true;
        machine reset(counter: @mutable Counter) { counter.value = 0u64; }
        machine Active::measure(counter: @Counter) -> u64 { counter.value }
    "#;
    let positive_program = resolve_side_table(positive);
    assert!(
        positive_program.is_ok(),
        "ordinary static machine and domain projection over data resolve cleanly: {:?}",
        positive_program.side_table.refusals()
    );

    for (label, source) in [
        (
            "concrete data owner",
            r#"
                data Counter { value: u64; }
                machine Counter::reset(counter: @mutable Counter) { counter.value = 0u64; }
            "#,
        ),
        (
            "generic data owner",
            r#"
                data Box<T> { value: T; }
                machine Box::get<T>(boxed: @Box<T>) -> T { boxed.value }
            "#,
        ),
    ] {
        let program = resolve_side_table(source);
        assert!(
            program
                .side_table
                .refusals()
                .iter()
                .any(|refusal| refusal.kind == ResolveRefusalKind::DataOwnedMachine),
            "{label}: expected DataOwnedMachine, got {:?}",
            program.side_table.refusals()
        );
    }
}
