use super::*;
use std::path::PathBuf;

mod source_map_tests {
    use source_text::Span;
    use std::path::PathBuf;

    use super::{
        DependencyScope, SourceFile, SourceId, SourceMap, SourceOrigin, SourceResolutionStratum,
        SourceSpan,
    };
    use source_provenance::PackageKeyIdentity;

    #[test]
    fn two_files_cannot_claim_the_same_logical_filename_without_an_import() {
        let mut sources = SourceMap::default();
        let root = PathBuf::from("package");
        let other = PathBuf::from("other");
        let key = PackageKeyIdentity::from_digest([41; 32]).unwrap();
        let mut add = |root: &PathBuf, path: &str, owner, stratum, scope| {
            sources.add_checked_instance(
                root.join(path),
                "",
                root.clone(),
                owner,
                SourceOrigin::User,
                stratum,
                scope,
            );
        };
        use SourceResolutionStratum::{Base, DependencyActivationExtension};
        add(
            &root,
            "api/value.omg",
            Some(key),
            Base,
            DependencyScope::Product,
        );
        add(
            &root,
            "api/value.omg",
            Some(key),
            Base,
            DependencyScope::Build,
        );
        add(
            &other,
            "api/value.omg",
            None,
            Base,
            DependencyScope::Product,
        );
        add(
            &root,
            ".omega/generated/api/value.omg",
            Some(key),
            DependencyActivationExtension,
            DependencyScope::Product,
        );
        assert_eq!(
            sources.validate_logical_filenames().unwrap_err(),
            "more than one source was admitted as logical file `api/value.omg` in the same package and source context"
        );
        sources.retain_selected_sources(|file| file.resolution_stratum == Base);
        sources.validate_logical_filenames().unwrap();
    }

    #[test]
    fn only_the_issuing_build_describes_its_returned_product() {
        use DependencyScope::{Build, Product};
        let mut sources = SourceMap::default();
        let owner = |byte| PackageKeyIdentity::from_digest([byte; 32]).unwrap();
        let build_owner = owner(1);
        let product_owner = owner(2);
        let dep = owner(3);
        let root = PathBuf::from("project");
        let mut add = |root: &PathBuf, name: &str, owner, scope| {
            let id = sources
                .add_checked_instance(
                    root.join(name),
                    "",
                    root.clone(),
                    Some(owner),
                    SourceOrigin::User,
                    SourceResolutionStratum::Base,
                    scope,
                )
                .source_id;
            SourceSpan::new(id, Span::default())
        };
        let build = add(&root, "build.omg", build_owner, Build);
        let product = add(&root, "main.omg", product_owner, Product);
        let foreign = add(&root, "other.omg", dep, Product);
        let other_root = add(
            &PathBuf::from("elsewhere"),
            "main.omg",
            product_owner,
            Product,
        );
        let other_build = add(&root, "other_build.omg", product_owner, Build);
        sources.retain_product_dependency_scope([(product_owner, "dep", dep)]);
        let without_receipt = sources.clone();
        assert!(!sources.describes_own_product(build, product));
        sources.retain_returned_product(root, build_owner, product_owner);
        assert!(sources.describes_own_product(build, product));
        assert!(!sources.same_package(build, product));
        assert!(!sources.same_checked_instance(build, product));
        for other in [foreign, other_root, other_build] {
            assert!(!sources.describes_own_product(build, other));
        }
        assert!(!sources.describes_own_product(other_build, product));
        assert_eq!(sources.product_dependency_at(build, "dep"), Some(dep));
        assert_eq!(without_receipt.product_dependency_at(build, "dep"), None);
        assert!(!sources.same_product_dependency_scope(&without_receipt, build_owner));
        assert!(sources.same_product_dependency_scope(&without_receipt, product_owner));
        sources.retain_selected_sources(|file| file.source_id != product.source_id);
        assert!(!sources.describes_own_product(build, product));
    }

    #[test]
    fn source_span_carries_source_identity() {
        let file = SourceFile {
            source_id: SourceId(7),
            path: std::path::Path::new("main.omg").into(),
            package_root: std::path::Path::new(".").into(),
            package_identity: None,
            dependency_scope: DependencyScope::Product,
            origin: SourceOrigin::User,
            resolution_stratum: SourceResolutionStratum::Base,
            source: source_admission::SlabStr::from("machine main {}"),
        };
        let span = file.source_span(Span::new(8, 12));

        assert_eq!(span.source_id, SourceId(7));
        assert_eq!(file.text_at(span.span), "main");
    }

    #[test]
    fn retained_descriptions_use_visibility_in_the_captured_product() {
        use DependencyScope::{Build, Product};
        use SourceOrigin::{Toolchain, User};
        use SourceResolutionStratum::{Base, CurrentActivationExtension};

        let owner = PackageKeyIdentity::from_digest([1; 32]).unwrap();
        let dependency = PackageKeyIdentity::from_digest([2; 32]).unwrap();
        let mut sources = SourceMap::default();
        sources.retain_product_dependency_scope([(owner, "protocol", dependency)]);
        let mut visible = |origin, scope, stratum, package, public| {
            let file = sources
                .add_checked_instance(
                    PathBuf::from("record.omg"),
                    "",
                    PathBuf::from("."),
                    package,
                    origin,
                    stratum,
                    scope,
                )
                .clone();
            let mut hidden = sources.clone();
            hidden.retain_selected_sources(|_| false);
            assert!(!hidden.product_description_visible(owner, &file, public));
            sources.product_description_visible(owner, &file, public)
        };
        assert!(visible(
            User,
            Product,
            CurrentActivationExtension,
            Some(owner),
            false
        ));
        assert!(visible(User, Product, Base, Some(dependency), true));
        assert!(!visible(User, Product, Base, Some(dependency), false));
        assert!(visible(Toolchain, Product, Base, None, true));
        assert!(!visible(
            Toolchain,
            Product,
            CurrentActivationExtension,
            None,
            true
        ));
        assert!(!visible(User, Build, Base, Some(owner), true));
    }

    #[test]
    fn query_aliases_stay_in_the_unowned_authors_captured_scope() {
        let mut sources = SourceMap::default();
        let root = PathBuf::from("query-root");
        let selected = PackageKeyIdentity::from_digest([3; 32]).unwrap();
        let foreign = PackageKeyIdentity::from_digest([5; 32]).unwrap();
        let foreign_target = PackageKeyIdentity::from_digest([7; 32]).unwrap();
        let local = sources
            .add_with_metadata(
                root.join("build.omg"),
                String::new(),
                root.clone(),
                None,
                SourceOrigin::User,
            )
            .source_id;
        let helper = sources
            .add_with_metadata(
                PathBuf::from("helper/build.omg"),
                String::new(),
                PathBuf::from("helper"),
                Some(foreign),
                SourceOrigin::User,
            )
            .source_id;
        let toolchain = sources
            .add_with_metadata(
                root.join("prelude.omg"),
                String::new(),
                root.clone(),
                None,
                SourceOrigin::Toolchain,
            )
            .source_id;
        let other = sources
            .add_with_metadata(
                PathBuf::from("unbound/build.omg"),
                String::new(),
                PathBuf::from("unbound"),
                None,
                SourceOrigin::User,
            )
            .source_id;
        sources.retain_product_dependency_scope([(foreign, "dep", foreign_target)]);
        sources
            .retain_query_dependencies(root.clone(), [("dep".into(), selected)])
            .unwrap();
        let at = |source| SourceSpan::new(source, Span::new(0, 0));
        assert_eq!(
            sources.product_dependency_at(at(local), "dep"),
            Some(selected)
        );
        assert_eq!(
            sources.product_dependency_at(at(helper), "dep"),
            Some(foreign_target)
        );
        assert_eq!(sources.product_dependency_at(at(toolchain), "dep"), None);
        assert_eq!(sources.product_dependency_at(at(other), "dep"), None);
        assert_eq!(sources.product_dependency_at(at(local), "missing"), None);
        assert_eq!(
            sources.get(local).unwrap().package_identity,
            None,
            "query routing must not assign a final declaration owner"
        );
        assert!(
            sources
                .retain_query_dependencies(root, [("dep".into(), foreign)])
                .is_err()
        );
        assert_eq!(
            sources.product_dependency_at(at(local), "dep"),
            Some(selected)
        );
    }

    #[test]
    fn invalid_source_span_resolves_to_empty_text() {
        let sources = SourceMap::default();
        let source_span = SourceSpan::new(SourceId(99), Span::new(0, 4));

        assert_eq!(sources.text_at(source_span), "");
    }

    #[test]
    fn authored_visibility_requires_both_source_files() {
        let mut sources = SourceMap::default();
        let known = sources
            .add(PathBuf::from("main.omg"), String::from("name"))
            .source_span(Span::new(0, 4));
        let missing = SourceSpan::new(SourceId(99), Span::new(0, 4));
        assert!(sources.reference_can_see_declaration(known, known));
        assert!(sources.reference_can_see_stratum(known, known));
        for (reference, declaration) in [(missing, known), (known, missing), (missing, missing)] {
            assert!(!sources.reference_can_see_declaration(reference, declaration));
            assert!(!sources.reference_can_see_stratum(reference, declaration));
        }
    }

    #[test]
    fn source_free_reference_remains_permissive_with_an_extension_declaration() {
        let mut sources = SourceMap::default();
        let extension = sources
            .add_checked_instance(
                PathBuf::from(".omega/generated/extension.omg"),
                String::from("data Extension {}"),
                PathBuf::from("."),
                None,
                SourceOrigin::User,
                SourceResolutionStratum::CurrentActivationExtension,
                DependencyScope::Product,
            )
            .source_span(Span::new(5, 14));
        let source_free = sources
            .add(PathBuf::from("main.omg"), String::new())
            .source_span(Span::new(0, 0));

        assert!(sources.reference_can_see_declaration(SourceSpan::default(), extension));
        assert!(sources.reference_can_see_declaration(source_free, extension));
    }

    #[test]
    fn handwritten_and_generated_files_share_the_frozen_dependency_instance() {
        let kit = PackageKeyIdentity::from_digest([3; 32]).expect("nonzero identity");
        let consumer = PackageKeyIdentity::from_digest([4; 32]).expect("nonzero identity");
        let mut sources = SourceMap::default();
        let authored = sources
            .add_with_metadata(
                PathBuf::from("kit/main.omg"),
                String::from("public machine value() -> i32 { generated_value() }"),
                PathBuf::from("kit"),
                Some(kit),
                SourceOrigin::User,
            )
            .source_span(Span::new(29, 44));
        let generated = sources
            .add_checked_instance(
                PathBuf::from("kit/.omega/generated/generated.omg"),
                String::from("public machine generated_value() -> i32 { seed() }"),
                PathBuf::from("kit"),
                Some(kit),
                SourceOrigin::User,
                SourceResolutionStratum::DependencyActivationExtension,
                DependencyScope::Product,
            )
            .source_span(Span::new(12, 27));
        let generated_reference = SourceSpan::new(generated.source_id, Span::new(39, 43));
        let importer = sources
            .add_with_metadata(
                PathBuf::from("app/main.omg"),
                String::from("use {kit}/main.omg; machine entry() -> i32 { |main|::value() }"),
                PathBuf::from("app"),
                Some(consumer),
                SourceOrigin::User,
            )
            .source_span(Span::new(45, 58));

        assert!(sources.reference_can_see_declaration(authored, generated));
        assert!(sources.reference_can_see_declaration(importer, generated));
        assert!(sources.reference_can_see_declaration(generated_reference, authored));
        assert!(sources.reference_can_see_declaration(generated_reference, generated));
        assert!(sources.same_checked_instance(authored, generated));
    }

    #[test]
    fn reconciled_package_identity_supersedes_source_root_spelling() {
        let first_identity = PackageKeyIdentity::from_digest([1; 32]).expect("nonzero identity");
        let second_identity = PackageKeyIdentity::from_digest([2; 32]).expect("nonzero identity");
        let mut sources = SourceMap::default();
        let first = sources
            .add_with_metadata(
                PathBuf::from("cache/a.omg"),
                String::new(),
                PathBuf::from("cache"),
                Some(first_identity),
                source_admission::SourceOrigin::User,
            )
            .source_id;
        let second = sources
            .add_with_metadata(
                PathBuf::from("cache/b.omg"),
                String::new(),
                PathBuf::from("cache"),
                Some(second_identity),
                source_admission::SourceOrigin::User,
            )
            .source_id;
        let relocated = sources
            .add_with_metadata(
                PathBuf::from("other/c.omg"),
                String::new(),
                PathBuf::from("other"),
                Some(first_identity),
                source_admission::SourceOrigin::User,
            )
            .source_id;

        let span = |source_id| SourceSpan::new(source_id, Span::new(0, 0));
        assert!(!sources.same_package(span(first), span(second)));
        assert!(sources.same_package(span(first), span(relocated)));
    }
}

mod identity_tests {
    use super::*;
    use source_admission::source_identity::*;
    use source_provenance::{ConsumedSourceUnit, ConsumedSourceUnitKind};

    fn toolchain(root: &str) -> SourceFile {
        let mut sources = SourceMap::default();
        let root = std::path::PathBuf::from(root).join("core");
        sources
            .add_with_metadata(
                root.join("numbers.omg"),
                "machine answer() -> u64 { 16 }".into(),
                root,
                None,
                SourceOrigin::Toolchain,
            )
            .clone()
    }

    #[test]
    fn toolchain_protocol_is_stable_across_physical_roots_and_source_ids() {
        let first = toolchain("first/toolchain");
        let mut relocated = toolchain("different/cache");
        relocated.source_id = source_text::SourceId(417);
        let digest = toolchain_source_identity_digest(&first).expect("identity");
        let hexadecimal = digest
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect::<String>();
        assert_eq!(
            hexadecimal,
            "ad0299a92ab99ab06d8f44b1fdda63445a4bebc55beb39c00ef0d0261c558450"
        );
        assert_eq!(
            digest,
            toolchain_source_identity_digest(&relocated).expect("relocated identity")
        );
        relocated.source = "machine answer() -> u64 { 17 }".into();
        assert_ne!(
            digest,
            toolchain_source_identity_digest(&relocated).expect("changed identity")
        );
    }

    #[test]
    fn closed_contract_identity_retains_role_without_granting_core_exposure() {
        let mut file = toolchain("toolchain");
        let core = toolchain_source_identity_digest(&file).expect("core identity");
        file.origin = SourceOrigin::ToolchainContract;
        let contract = consumed_source_unit(&file, false).expect("contract identity");
        assert_eq!(contract.kind(), ConsumedSourceUnitKind::ToolchainContract);
        let encoded = canonical_source_entry(&file).expect("canonical contract");
        assert_eq!(encoded[0], 5);
        let digest = toolchain_source_identity_digest(&file).expect("contract digest");
        assert_ne!(core, digest, "changing exposure changes admission identity");
        assert_eq!(
            toolchain_source_identities([&file]).unwrap(),
            vec![(file.source_id, digest)]
        );
        assert_eq!(
            ConsumedSourceUnit::from_retained(
                contract.kind(),
                contract.package(),
                contract.toolchain_namespace().map(str::to_owned),
                contract
                    .relative_path()
                    .iter()
                    .map(|part| part.to_string())
                    .collect(),
                contract.byte_count(),
                contract.content_digest(),
            )
            .unwrap(),
            contract,
        );
        assert!(consumed_source_unit(&file, true).is_err());
        file.path = std::path::Path::new("<build-prelude>").into();
        assert!(consumed_source_unit(&file, false).is_err());
    }

    #[test]
    fn changing_toolchain_role_does_not_share_an_unbound_namespace() {
        let core = toolchain("toolchain");
        let mut contract = core.clone();
        contract.source_id = source_text::SourceId(1);
        contract.origin = SourceOrigin::ToolchainContract;
        let core_span = core.source_span(source_text::Span::new(0, 4));
        let contract_span = contract.source_span(source_text::Span::new(0, 4));
        let sources = SourceMap::from_files(vec![core, contract]);
        assert!(!sources.same_package(core_span, contract_span));
        assert!(!sources.same_checked_instance(core_span, contract_span));
    }

    #[test]
    fn source_identity_does_not_grant_toolchain_or_generated_authority() {
        let mut file = toolchain("toolchain");
        assert!(
            consumed_source_unit(&file, true)
                .expect_err("generated toolchain")
                .contains("generated-source custody")
        );
        file.origin = SourceOrigin::User;
        assert!(
            toolchain_source_identity_digest(&file)
                .expect_err("user source")
                .contains("non-toolchain")
        );
        assert!(
            consumed_source_unit(&file, false)
                .expect_err("missing package")
                .contains("no reconciled package identity")
        );
    }

    #[test]
    fn generated_coordinates_retain_checked_scope_but_authored_bytes_share() {
        let mut file = toolchain("package");
        file.origin = SourceOrigin::User;
        file.package_identity = source_provenance::PackageKeyIdentity::from_digest([1; 32]);
        let authored = consumed_source_unit(&file, false).expect("authored");
        let generated = consumed_source_unit(&file, true).expect("generated");
        file.dependency_scope = source_provenance::DependencyScope::Build;
        assert_eq!(
            authored,
            consumed_source_unit(&file, false).expect("authored Build")
        );
        assert_ne!(
            generated,
            consumed_source_unit(&file, true).expect("generated Build")
        );
    }

    #[test]
    fn bundled_core_identity_is_authenticated_at_admission_and_record_decode() {
        let layout_text =
            std::str::from_utf8(bundled_declarations::bytes(BundledFile::CoreLayout)).unwrap();
        let mut sources = SourceMap::default();
        let core_id = sources
            .add_with_metadata(
                PathBuf::from("/compiler/core/memory/layout.omg"),
                layout_text.to_owned(),
                PathBuf::from("/compiler/core"),
                None,
                SourceOrigin::Toolchain,
            )
            .source_id;
        let user_id = sources
            .add_with_metadata(
                PathBuf::from("/workspace/layout.omg"),
                layout_text.to_owned(),
                PathBuf::from("/workspace"),
                None,
                SourceOrigin::User,
            )
            .source_id;
        let edited_id = sources
            .add_with_metadata(
                PathBuf::from("/compiler/core/memory/layout.omg"),
                format!("{layout_text}\n// edited"),
                PathBuf::from("/compiler/core"),
                None,
                SourceOrigin::Toolchain,
            )
            .source_id;
        let wrong_path_id = sources
            .add_with_metadata(
                PathBuf::from("/compiler/core/other.omg"),
                layout_text.to_owned(),
                PathBuf::from("/compiler/core"),
                None,
                SourceOrigin::Toolchain,
            )
            .source_id;
        let packaged_id = sources
            .add_with_metadata(
                PathBuf::from("/compiler/core/memory/layout.omg"),
                layout_text.to_owned(),
                PathBuf::from("/compiler/core"),
                source_provenance::PackageKeyIdentity::from_digest([7; 32]),
                SourceOrigin::Toolchain,
            )
            .source_id;

        assert_eq!(
            sources.bundled_core_file(core_id),
            Some(BundledFile::CoreLayout)
        );
        assert_eq!(sources.bundled_core_file(user_id), None);
        assert_eq!(sources.bundled_core_file(edited_id), None);
        assert_eq!(sources.bundled_core_file(wrong_path_id), None);
        assert_eq!(sources.bundled_core_file(packaged_id), None);

        let limits = record_storage::RecordLimits::default();
        let bytes = record_storage::encode(&sources, limits).unwrap();
        let restored: SourceMap = record_storage::decode(&bytes, limits).unwrap();
        assert_eq!(restored, sources);
        assert_eq!(
            restored.bundled_core_file(core_id),
            Some(BundledFile::CoreLayout)
        );
        assert_eq!(restored.bundled_core_file(user_id), None);
        assert_eq!(restored.bundled_core_file(edited_id), None);
        assert_eq!(restored.bundled_core_file(wrong_path_id), None);
        assert_eq!(restored.bundled_core_file(packaged_id), None);
    }

    /*
        Build companions are recognized once at admission: each needs its
        installed supplier, package directory, package-relative path and exact
        bytes. A copy from any other supplier, an edited file, or a core file
        is not a companion, and decoding re-authenticates the same answer.
    */
    #[test]
    fn build_companions_are_authenticated_at_admission_and_record_decode() {
        let text = |file| {
            std::str::from_utf8(bundled_declarations::build_companion_bytes(file))
                .unwrap()
                .to_owned()
        };
        let streams = text(BuildCompanionFile::SandboxStreams);
        let program = text(BuildCompanionFile::BuildProgram);
        let network = text(BuildCompanionFile::SandboxDatagram);
        let filesystem = text(BuildCompanionFile::SystemFilesystem);
        let package = source_provenance::PackageKeyIdentity::from_digest([7; 32]);
        let mut sources = SourceMap::default();
        let mut admit = |path: &str, text: &str, root: &str, packaged: bool, origin| {
            sources
                .add_with_metadata(
                    PathBuf::from(path),
                    text.to_owned(),
                    PathBuf::from(root),
                    package.filter(|_| packaged),
                    origin,
                )
                .source_id
        };
        let library = SourceOrigin::ToolchainLibrary;
        let streams_id = admit(
            "/compiler/core/sandbox/streams.omg",
            &streams,
            "/compiler/core",
            false,
            library,
        );
        let program_id = admit(
            "/compiler/build/program.omg",
            &program,
            "/compiler/build",
            false,
            library,
        );
        let network_id = admit(
            "/compiler/core/sandbox/datagram.omg",
            &network,
            "/compiler/core",
            false,
            library,
        );
        let user_network_id = admit(
            "/workspace/core/sandbox/datagram.omg",
            &network,
            "/workspace/core",
            false,
            SourceOrigin::User,
        );
        let edited_network_id = admit(
            "/compiler/core/sandbox/datagram.omg",
            &network.replace("::NetworkSend", "::NetworkReceive"),
            "/compiler/core",
            false,
            library,
        );
        let filesystem_id = admit(
            "/compiler/system/filesystem/filesystem.omg",
            &filesystem,
            "/compiler/system",
            true,
            SourceOrigin::User,
        );
        let user_streams_id = admit(
            "/workspace/core/sandbox/streams.omg",
            &streams,
            "/workspace/core",
            false,
            SourceOrigin::User,
        );
        let packaged_program_id = admit(
            "/compiler/build/program.omg",
            &program,
            "/compiler/build",
            true,
            library,
        );
        let edited_program_id = admit(
            "/compiler/build/program.omg",
            &format!("{program}\n// edited"),
            "/compiler/build",
            false,
            library,
        );
        let wrong_directory_id = admit(
            "/compiler/tools/program.omg",
            &program,
            "/compiler/tools",
            false,
            library,
        );
        let unowned_filesystem_id = admit(
            "/compiler/system/filesystem/filesystem.omg",
            &filesystem,
            "/compiler/system",
            false,
            SourceOrigin::User,
        );
        let expected = [
            (streams_id, Some(BuildCompanionFile::SandboxStreams)),
            (program_id, Some(BuildCompanionFile::BuildProgram)),
            (network_id, Some(BuildCompanionFile::SandboxDatagram)),
            (user_network_id, None),
            (edited_network_id, None),
            (filesystem_id, Some(BuildCompanionFile::SystemFilesystem)),
            (user_streams_id, None),
            (packaged_program_id, None),
            (edited_program_id, None),
            (wrong_directory_id, None),
            (unowned_filesystem_id, None),
        ];
        for (id, companion) in expected {
            assert_eq!(sources.build_companion_file(id), companion, "{id:?}");
            assert_eq!(sources.bundled_core_file(id), None, "{id:?}");
        }

        let limits = record_storage::RecordLimits::default();
        let bytes = record_storage::encode(&sources, limits).unwrap();
        let restored: SourceMap = record_storage::decode(&bytes, limits).unwrap();
        assert_eq!(restored, sources);
        for (id, companion) in expected {
            assert_eq!(restored.build_companion_file(id), companion, "{id:?}");
        }

        // Assigning a package owner re-runs companion recognition.
        let mut captured = SourceMap::default();
        let unowned = captured
            .add_with_metadata(
                PathBuf::from("/compiler/system/filesystem/filesystem.omg"),
                filesystem,
                PathBuf::from("/compiler/system"),
                None,
                SourceOrigin::User,
            )
            .source_id;
        assert_eq!(captured.build_companion_file(unowned), None);
        captured
            .bind_anonymous_owner(std::path::Path::new("/compiler/system"), package.unwrap())
            .unwrap();
        assert_eq!(
            captured.build_companion_file(unowned),
            Some(BuildCompanionFile::SystemFilesystem)
        );
    }

    #[test]
    fn admitted_toolchain_source_identities_match_fresh_digests_across_selection_and_decode() {
        let mut sources = SourceMap::default();
        let first = sources
            .add_with_metadata(
                PathBuf::from("/compiler/core/first.omg"),
                "machine first() {}".to_owned(),
                PathBuf::from("/compiler/core"),
                None,
                SourceOrigin::Toolchain,
            )
            .source_id;
        let user = sources
            .add_with_metadata(
                PathBuf::from("/workspace/app/main.omg"),
                "machine main() {}".to_owned(),
                PathBuf::from("/workspace/app"),
                source_provenance::PackageKeyIdentity::from_digest([3; 32]),
                SourceOrigin::User,
            )
            .source_id;
        let second = sources
            .add_with_metadata(
                PathBuf::from("/compiler/core/second.omg"),
                "machine second() {}".to_owned(),
                PathBuf::from("/compiler/core"),
                None,
                SourceOrigin::ToolchainContract,
            )
            .source_id;

        let fresh = source_admission::source_identity::toolchain_source_identities(
            sources.selected_files(),
        )
        .unwrap();
        let unqueried_clone = sources.clone();
        assert_eq!(
            sources.toolchain_source_identities().unwrap(),
            fresh.as_slice()
        );
        assert_eq!(sources, unqueried_clone);
        assert_eq!(
            sources.toolchain_source_identity_digest(first).unwrap(),
            fresh[0].1
        );
        assert_eq!(
            sources.toolchain_source_identity_digest(second).unwrap(),
            fresh[1].1
        );
        assert!(sources.toolchain_source_identity_digest(user).is_err());

        // Selection mutations invalidate the cached table while preserving exact digests.
        sources.retain_selected_sources(|file| file.source_id != second);
        let retained_fresh = source_admission::source_identity::toolchain_source_identities(
            sources.selected_files(),
        )
        .unwrap();
        assert_eq!(
            sources.toolchain_source_identities().unwrap(),
            retained_fresh.as_slice()
        );
        assert_eq!(retained_fresh.len(), 1);
        assert_eq!(retained_fresh[0].0, first);

        // Adding a new toolchain source invalidates the cached table.
        let third = sources
            .add_with_metadata(
                PathBuf::from("/compiler/core/third.omg"),
                "machine third() {}".to_owned(),
                PathBuf::from("/compiler/core"),
                None,
                SourceOrigin::ToolchainLibrary,
            )
            .source_id;
        let grown_fresh = source_admission::source_identity::toolchain_source_identities(
            sources.selected_files(),
        )
        .unwrap();
        assert_eq!(
            sources.toolchain_source_identities().unwrap(),
            grown_fresh.as_slice()
        );
        assert_eq!(grown_fresh.len(), 2);
        assert_eq!(grown_fresh[1].0, third);

        // Record round-trip restores an equal map with identical cached results.
        let limits = record_storage::RecordLimits::default();
        let bytes = record_storage::encode(&sources, limits).unwrap();
        let restored: SourceMap = record_storage::decode(&bytes, limits).unwrap();
        assert_eq!(restored, sources);
        assert_eq!(
            restored.toolchain_source_identities().unwrap(),
            grown_fresh.as_slice()
        );

        // Negative twin: a malformed toolchain source outside its root still refuses.
        let mut malformed = SourceMap::default();
        let bad = malformed
            .add_with_metadata(
                PathBuf::from("/elsewhere/bad.omg"),
                "machine bad() {}".to_owned(),
                PathBuf::from("/compiler/core"),
                None,
                SourceOrigin::Toolchain,
            )
            .source_id;
        assert!(malformed.toolchain_source_identity_digest(bad).is_err());
        assert!(malformed.toolchain_source_identities().is_err());
    }

    #[test]
    fn sorted_key_map_from_iter_deduplicates_keeping_last_value() {
        let map: SortedKeyMap<u32, &str> = [
            (3, "three-a"),
            (1, "one-a"),
            (3, "three-b"),
            (2, "two"),
            (1, "one-b"),
        ]
        .into_iter()
        .collect();
        let collected: Vec<(u32, &str)> = map.iter().map(|(&k, &v)| (k, v)).collect();
        assert_eq!(collected, vec![(1, "one-b"), (2, "two"), (3, "three-b")]);
    }

    #[test]
    fn canonical_root_numbers_follow_first_use_across_relocation() {
        let encode = |roots: [&str; 3], collide: bool| {
            let mut sources = SourceMap::default();
            for (n, root) in roots.into_iter().enumerate() {
                sources.add_with_metadata(
                    PathBuf::from(root).join(format!("{n}.omg")),
                    "same".to_owned(),
                    root.into(),
                    None,
                    SourceOrigin::User,
                );
            }
            if collide {
                for row in sources.files.materialize_local() {
                    std::sync::Arc::make_mut(row).root_hash = 0;
                }
            }
            sources
                .canonical_core_inputs_bytes(record_storage::RecordLimits::default())
                .unwrap()
        };
        let original = encode(["z", "a", "z"], false);
        assert_eq!(original, encode(["z", "a", "z"], true));
        assert_eq!(original, encode(["first", "second", "first"], false));
        assert_eq!(original, encode(["first", "second", "first/./"], false));
        assert_ne!(original, encode(["first", "second", "second"], true));
    }

    #[test]
    fn base_keeps_interior_coordinates_and_ignores_unselected_catalogue_growth() {
        let mut sources = SourceMap::default();
        sources.add("pkg/first.omg".into(), "first".into());
        sources.add("pkg/other.omg".into(), "other".into());
        sources.add("pkg/last.omg".into(), "last".into());
        let base =
            |sources: &SourceMap| sources.masked_for_base(|file| file.source_id != SourceId(1));
        let initial = base(&sources);
        assert!(!initial.source_is_selected(SourceId(1)));
        assert_eq!(initial.get(SourceId(2)).unwrap().source.as_ref(), "last");
        sources.add("pkg/extra.omg".into(), "later".into());
        assert_ne!(initial, base(&sources));
        sources.retain_selected_sources(|file| file.source_id != SourceId(3));
        let grown = base(&sources);
        assert_eq!(initial, grown);
        assert_eq!(sources.len(), 4);
        let limits = record_storage::RecordLimits::default();
        assert_eq!(
            initial.canonical_core_inputs_bytes(limits).unwrap(),
            grown.canonical_core_inputs_bytes(limits).unwrap()
        );
    }

    #[test]
    fn rewritten_snapshots_replace_only_the_changed_admission_and_its_digest() {
        let mut sources = SourceMap::default();
        sources.add("pkg/first.omg".into(), "first".into());
        sources.add("pkg/other.omg".into(), "other".into());
        let rewritten = sources
            .with_replaced_sources(&[(SourceId(0), source_admission::SlabStr::from("new"))])
            .unwrap();
        assert!(Arc::ptr_eq(
            sources.files.get(1).unwrap(),
            rewritten.files.get(1).unwrap(),
        ));
        assert!(sources.retains_source_storage(&sources.clone()));
        assert!(!sources.retains_source_storage(&rewritten));
        assert_eq!(sources.get(SourceId(0)).unwrap().source.as_ref(), "first");
        let limits = record_storage::RecordLimits::default();
        let previous = sources.canonical_core_inputs_bytes(limits).unwrap();
        let updated = rewritten.canonical_core_inputs_bytes(limits).unwrap();
        assert_ne!(previous, updated);
        let bytes = record_storage::encode(&rewritten, limits).unwrap();
        let restored: SourceMap = record_storage::decode(&bytes, limits).unwrap();
        assert_eq!(
            restored.canonical_core_inputs_bytes(limits).unwrap(),
            updated
        );
        assert_eq!(restored, rewritten);
    }

    #[test]
    fn masked_for_base_and_reuse_handle_interleaved_package_identities() {
        let pkg_a = PackageKeyIdentity::from_digest([1u8; 32]).unwrap();
        let pkg_b = PackageKeyIdentity::from_digest([2u8; 32]).unwrap();
        let pkg_c = PackageKeyIdentity::from_digest([3u8; 32]).unwrap();
        let mut sources = SourceMap::default();
        sources.add_with_metadata(
            PathBuf::from("/workspace/c1.omg"),
            "machine c1() {}".to_owned(),
            PathBuf::from("/workspace"),
            Some(pkg_c),
            SourceOrigin::User,
        );
        sources.add_with_metadata(
            PathBuf::from("/workspace/a1.omg"),
            "machine a1() {}".to_owned(),
            PathBuf::from("/workspace"),
            Some(pkg_a),
            SourceOrigin::User,
        );
        sources.add_with_metadata(
            PathBuf::from("/workspace/b1.omg"),
            "machine b1() {}".to_owned(),
            PathBuf::from("/workspace"),
            Some(pkg_b),
            SourceOrigin::User,
        );
        sources.add_with_metadata(
            PathBuf::from("/workspace/a2.omg"),
            "machine a2() {}".to_owned(),
            PathBuf::from("/workspace"),
            Some(pkg_a),
            SourceOrigin::User,
        );
        sources.retain_product_dependency_scope([
            (pkg_c, "a", pkg_a),
            (pkg_b, "a", pkg_a),
            (pkg_a, "self", pkg_a),
        ]);

        let mut selected_sources = sources;
        selected_sources.retain_selected_sources(|file| file.package_identity != Some(pkg_b));
        let masked = selected_sources.masked_for_base(|_| true);
        assert!(masked.equivalent_selected_for_base_reuse(&selected_sources));

        // Perturbing an unselected package dependency leaves base reuse equivalent.
        let mut modified = selected_sources.clone();
        modified.retain_product_dependency_scope([
            (pkg_c, "a", pkg_a),
            (pkg_b, "extra", pkg_c),
            (pkg_a, "self", pkg_a),
        ]);
        assert!(masked.equivalent_selected_for_base_reuse(&modified));

        // Perturbing a selected package dependency breaks base reuse equivalence.
        let mut broken = selected_sources.clone();
        broken.retain_product_dependency_scope([
            (pkg_c, "extra", pkg_b),
            (pkg_b, "a", pkg_a),
            (pkg_a, "self", pkg_a),
        ]);
        assert!(!masked.equivalent_selected_for_base_reuse(&broken));
    }

    #[test]
    fn toolchain_source_identities_matching_agrees_with_recomputation_and_scopes_errors() {
        let mut sources = SourceMap::default();
        let core_root = PathBuf::from("/toolchain/core");
        let contract_root = PathBuf::from("/toolchain/contracts");
        sources.add_with_metadata(
            core_root.join("values.omg"),
            "data CoreValue {}".to_owned(),
            core_root.clone(),
            None,
            SourceOrigin::Toolchain,
        );
        sources.add_with_metadata(
            contract_root.join("entry.omg"),
            "data EntryContract {}".to_owned(),
            contract_root.clone(),
            None,
            SourceOrigin::ToolchainLibrary,
        );
        sources.add_with_metadata(
            PathBuf::from("/workspace/main.omg"),
            "machine main() {}".to_owned(),
            PathBuf::from("/workspace"),
            None,
            SourceOrigin::User,
        );
        // A toolchain file outside its declared package root has an invalid custody identity.
        sources.add_with_metadata(
            PathBuf::from("/other/bad.omg"),
            "data Bad {}".to_owned(),
            core_root.clone(),
            None,
            SourceOrigin::Toolchain,
        );

        let filtered = sources
            .toolchain_source_identities_matching(|file| {
                file.package_root.as_ref() != core_root.as_path()
            })
            .unwrap();
        let recomputed = source_admission::source_identity::toolchain_source_identities(
            sources
                .selected_files()
                .filter(|file| file.package_root.as_ref() != core_root.as_path()),
        )
        .unwrap();
        assert_eq!(filtered, recomputed);
        assert_eq!(filtered.len(), 1);
        assert_eq!(filtered[0].0, SourceId(1));

        // Including the invalid toolchain file still reports its error.
        assert!(
            sources
                .toolchain_source_identities_matching(|_| true)
                .is_err()
        );
    }

    #[test]
    fn catalogue_index_selected_files_and_selected_canonical_bytes_match_semantics() {
        let mut catalogue = SourceCatalogue::default();
        let pkg_a = PackageKeyIdentity::from_digest([10u8; 32]).unwrap();
        let pkg_b = PackageKeyIdentity::from_digest([20u8; 32]).unwrap();
        let mut first = catalogue.begin_selection();
        let a_id = catalogue
            .admit_checked_instance(
                &mut first,
                PathBuf::from("/workspace/a/main.omg"),
                "machine a() {}",
                PathBuf::from("/workspace/a"),
                Some(pkg_a),
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                DependencyScope::Product,
            )
            .unwrap()
            .source_id;
        assert_eq!(
            first.content_digest(a_id),
            Some(source_provenance::source_content_digest(b"machine a() {}"))
        );

        let limits = record_storage::RecordLimits::default();
        let selected_before_growth = first.canonical_selected_core_inputs_bytes(limits).unwrap();

        // Adding an unrelated package to the shared catalogue does not change
        // selected-only canonical bytes for `a`, and indexed lookup reuses `a`'s exact SourceId.
        let mut second = catalogue.begin_selection();
        let b_id = catalogue
            .admit_checked_instance(
                &mut second,
                PathBuf::from("/workspace/b/main.omg"),
                "machine b() {}",
                PathBuf::from("/workspace/b"),
                Some(pkg_b),
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                DependencyScope::Product,
            )
            .unwrap()
            .source_id;
        assert_ne!(a_id, b_id);
        let selected_b: Vec<_> = second.selected_files().map(|file| file.source_id).collect();
        assert_eq!(selected_b, vec![b_id]);

        let mut third = catalogue.begin_selection();
        let reused_a = catalogue
            .admit_checked_instance(
                &mut third,
                PathBuf::from("/workspace/a/main.omg"),
                "machine a() {}",
                PathBuf::from("/workspace/a"),
                Some(pkg_a),
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                DependencyScope::Product,
            )
            .unwrap()
            .source_id;
        assert_eq!(reused_a, a_id);
        assert_eq!(
            third.canonical_selected_core_inputs_bytes(limits).unwrap(),
            selected_before_growth
        );

        // Mutating a selection in place invalidates the catalogue prefix watermark
        // so admitting through the catalogue refuses a diverged map.
        let mut diverged = third
            .with_replaced_sources(&[(
                a_id,
                source_admission::SlabStr::from("machine changed() {}"),
            )])
            .unwrap();
        assert_eq!(
            diverged.content_digest(a_id),
            Some(source_provenance::source_content_digest(
                b"machine changed() {}"
            ))
        );
        assert!(
            catalogue
                .admit_checked_instance(
                    &mut diverged,
                    PathBuf::from("/workspace/b/main.omg"),
                    "machine b() {}",
                    PathBuf::from("/workspace/b"),
                    Some(pkg_b),
                    SourceOrigin::User,
                    SourceResolutionStratum::Base,
                    DependencyScope::Product,
                )
                .is_err()
        );
    }

    #[test]
    fn frozen_fork_shares_prefix_and_lineage_file_facts() {
        let mut parent = SourceCatalogue::default();
        let pkg_a = PackageKeyIdentity::from_digest([11; 32]).unwrap();
        let pkg_b = PackageKeyIdentity::from_digest([22; 32]).unwrap();
        let mut parent_selection = parent.begin_selection();
        let shared_a_id = parent
            .admit_checked_instance(
                &mut parent_selection,
                PathBuf::from("/workspace/a/main.omg"),
                "machine shared_a() {}",
                PathBuf::from("/workspace/a"),
                Some(pkg_a),
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                DependencyScope::Build,
            )
            .unwrap()
            .source_id;

        parent.freeze_for_fork();
        let mut fork_one = parent.fork();
        let mut fork_two = parent.fork();
        assert_eq!(fork_one.len(), parent.len());
        assert_eq!(fork_two.len(), parent.len());

        // Selection begun on parent remains valid on forks via `parent_watermark`.
        let mut sel_one = parent_selection.clone();
        let mut sel_two = fork_two.begin_selection();
        let b_source_one = source_admission::SlabStr::from("machine shared_b() {}");
        let b_source_two = source_admission::SlabStr::from("machine shared_b() {}");
        assert!(!source_admission::SlabStr::ptr_eq(
            &b_source_one,
            &b_source_two
        ));

        let b_id_one = fork_one
            .admit_checked_instance(
                &mut sel_one,
                PathBuf::from("/workspace/b/main.omg"),
                b_source_one.clone(),
                PathBuf::from("/workspace/b"),
                Some(pkg_b),
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                DependencyScope::Product,
            )
            .unwrap()
            .source_id;
        let b_id_two = fork_two
            .admit_checked_instance(
                &mut sel_two,
                PathBuf::from("/workspace/b/main.omg"),
                b_source_two.clone(),
                PathBuf::from("/workspace/b"),
                Some(pkg_b),
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                DependencyScope::Product,
            )
            .unwrap()
            .source_id;

        assert_eq!(b_id_one, b_id_two);
        assert_eq!(
            sel_one.content_digest(b_id_one),
            sel_two.content_digest(b_id_two)
        );
        assert_eq!(
            sel_one.logical_filename(b_id_one),
            sel_two.logical_filename(b_id_two)
        );
        // Lineage ledger deduplicates identical `SlabStr` source slices across forks.
        assert!(source_admission::SlabStr::ptr_eq(
            &sel_one.get(b_id_one).unwrap().source,
            &sel_two.get(b_id_two).unwrap().source,
        ));
        // Re-admitting an already-shared Build file hits the frozen shared prefix.
        let again_a_id = fork_one
            .admit_checked_instance(
                &mut sel_one,
                PathBuf::from("/workspace/a/main.omg"),
                "machine shared_a() {}",
                PathBuf::from("/workspace/a"),
                Some(pkg_a),
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                DependencyScope::Build,
            )
            .unwrap()
            .source_id;
        assert_eq!(again_a_id, shared_a_id);

        // `Record` roundtrip preserves both shared prefix and local tail rows.
        let mut writer = RecordWriter::new(record_storage::RecordLimits::default());
        fork_one.write(&mut writer).unwrap();
        let bytes = writer.finish();
        let mut reader =
            RecordReader::<()>::new(&bytes, record_storage::RecordLimits::default()).unwrap();
        let restored = SourceCatalogue::read(&mut reader).unwrap();
        reader.finish().unwrap();
        assert_eq!(restored.len(), fork_one.len());
    }
}
