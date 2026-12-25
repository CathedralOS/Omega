// Integration tests verifying that entryless products keep empty layout roots,
// claimed native bindings root layout only on their named target, and
// `source_targets` deduplicates profiles in order.

#[test]
fn an_entryless_product_does_not_demand_every_library_layout() {
    let syntax = syntax_trees::SyntaxTrees::new(source_text::SourceId(0));
    let dense_index = syntax_trees::DenseSyntaxIndex::from_trees(&syntax);
    let scopes = source_compiler::compile_product::layout_target_scopes_from_side_tables(
        &syntax,
        &dense_index,
        &Default::default(),
        &source_compiler::representations::source_inputs::SourceMap::default(),
        Default::default(),
        &package_compilation::source_imports::source_targets(None, &target::TargetProfile::ALL)
            .unwrap(),
        &["linux_x86_64"],
    )
    .unwrap();
    assert!(
        scopes
            .iter()
            .all(|scope| scope.entry_declarations.is_empty()),
        "an entryless product needs explicit empty layout roots, not all declarations: {scopes:?}"
    );
}

/// A claimed native binding's requirement is read in full, so the types
/// in its signature are laid out, and only on the target the binding
/// names: a macOS binding's `[CLayout<DarwinTimespec>; 2]` has macOS
/// geometry and no other.
#[test]
fn a_claimed_native_binding_is_a_layout_root_on_its_own_target() {
    use semantic_vocabulary::source_selections::ProductTarget;
    use symbol_resolved_trees::side_table::SymbolId;

    let subject = SymbolId::new(1).expect("nonzero subject symbol id");
    let requirement = SymbolId::new(2).expect("nonzero requirement symbol id");
    let claimed = [
        source_compiler::compile_product::SideTableClaimedNativeRoot {
            target: ProductTarget::MacosArm64,
            subject,
            requirement,
        },
    ];
    let syntax = syntax_trees::SyntaxTrees::new(source_text::SourceId(0));
    let dense_index = syntax_trees::DenseSyntaxIndex::from_trees(&syntax);
    let scopes = source_compiler::compile_product::layout_target_scopes_from_side_tables(
        &syntax,
        &dense_index,
        &Default::default(),
        &source_compiler::representations::source_inputs::SourceMap::default(),
        source_compiler::compile_product::LayoutRoots {
            native_bindings: &claimed,
            ..Default::default()
        },
        &package_compilation::source_imports::source_targets(None, &target::TargetProfile::ALL)
            .unwrap(),
        &["windows_x86_64"],
    )
    .unwrap();
    for scope in &scopes {
        assert_eq!(
            scope.checks_subject,
            scope.target.as_ref() == "windows_x86_64"
        );
        let roots = scope.entry_declarations.contains(&subject)
            && scope.entry_declarations.contains(&requirement);
        assert_eq!(roots, scope.target.as_ref() == "macos_arm64", "{scopes:?}");
    }
    assert!(
        scopes
            .iter()
            .any(|scope| scope.target.as_ref() == "macos_arm64")
    );
}

#[test]
fn source_targets_scopes_to_bound_profiles_and_deduplicates_preserving_order() {
    let targets = package_compilation::source_imports::source_targets(
        None,
        &[
            target::TargetProfile::LinuxX64,
            target::TargetProfile::MacosArm64,
            target::TargetProfile::LinuxX64,
        ],
    )
    .unwrap();
    let names: Vec<_> = targets
        .iter()
        .map(|row| row.numeric_support.target)
        .collect();
    assert_eq!(names, ["linux_x86_64", "macos_arm64"]);
}

#[test]
fn a_target_override_only_shadows_the_matching_provider_application() {
    use semantic_vocabulary::source_selections::ProductTarget;
    use source_compiler::compile_product::{
        LayoutRoots, SideTableProviderSelection, SideTableProviderSelectionIdentity,
        layout_target_scopes_from_side_tables,
    };
    use symbol_resolved_trees::side_table::SymbolId;
    use target::TargetProfile;

    let identity =
        |symbol, path: &str, application: Option<&str>| SideTableProviderSelectionIdentity {
            symbol: SymbolId::new(symbol).unwrap(),
            path: path.into(),
            application: application.map(Box::from),
            application_graph: None,
        };
    let output = |application, provider, target| SideTableProviderSelection {
        subject: identity(1, "Output", Some(application)),
        provider,
        target,
        composition_mode: Default::default(),
        source_span: Default::default(),
    };
    let defaults = [
        output("Output<u8>", identity(2, "ByteWriter", None), None),
        output("Output<u32>", identity(3, "WordWriter", None), None),
    ];
    let replacement = output(
        "Output<u8>",
        identity(4, "LinuxByteWriter", None),
        Some(ProductTarget::LinuxX86_64),
    );
    let targets = package_compilation::source_imports::source_targets(
        None,
        &[TargetProfile::LinuxX64, TargetProfile::MacosArm64],
    )
    .unwrap();
    let syntax = syntax_trees::SyntaxTrees::new(source_text::SourceId(0));
    let scopes = layout_target_scopes_from_side_tables(
        &syntax,
        &syntax_trees::DenseSyntaxIndex::from_trees(&syntax),
        &Default::default(),
        &Default::default(),
        LayoutRoots {
            providers: std::slice::from_ref(&replacement),
            defaults: &defaults,
            ..Default::default()
        },
        &targets,
        &["macos_arm64"],
    )
    .unwrap();
    let linux = scopes
        .iter()
        .find(|scope| scope.target.as_ref() == "linux_x86_64")
        .unwrap();
    assert!(!linux.checks_subject);
    assert_eq!(linux.providers, [replacement, defaults[1].clone()]);
    let mac = scopes
        .iter()
        .find(|scope| scope.target.as_ref() == "macos_arm64")
        .unwrap();
    assert!(mac.checks_subject);
    assert_eq!(mac.providers, defaults);

    // A shadowed dependency default alone cannot demand a Linux scope.
    let mut linux_default = defaults[0].clone();
    linux_default.target = Some(ProductTarget::LinuxX86_64);
    let scopes = layout_target_scopes_from_side_tables(
        &syntax,
        &syntax_trees::DenseSyntaxIndex::from_trees(&syntax),
        &Default::default(),
        &Default::default(),
        LayoutRoots {
            providers: &[output(
                "Output<u8>",
                identity(5, "CommonWriter", None),
                None,
            )],
            defaults: &[linux_default],
            native_bindings: &[
                source_compiler::compile_product::SideTableClaimedNativeRoot {
                    target: ProductTarget::MacosArm64,
                    subject: SymbolId::new(6).unwrap(),
                    requirement: SymbolId::new(7).unwrap(),
                },
            ],
            ..Default::default()
        },
        &targets,
        &["macos_arm64"],
    )
    .unwrap();
    assert_eq!(scopes.len(), 1);
    assert_eq!(scopes[0].target.as_ref(), "macos_arm64");
}
