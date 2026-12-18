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
        &[],
        &[],
        &[],
        &[],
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
        &[],
        &[],
        &[],
        &claimed,
        &package_compilation::source_imports::source_targets(None, &target::TargetProfile::ALL)
            .unwrap(),
        &["windows_x86_64"],
    )
    .unwrap();
    for scope in &scopes {
        assert_eq!(scope.checks_subject, scope.target == "windows_x86_64");
        let roots = scope.entry_declarations.contains(&subject)
            && scope.entry_declarations.contains(&requirement);
        assert_eq!(roots, scope.target == "macos_arm64", "{scopes:?}");
    }
    assert!(scopes.iter().any(|scope| scope.target == "macos_arm64"));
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
