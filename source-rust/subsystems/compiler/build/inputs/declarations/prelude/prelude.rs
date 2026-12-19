// Assembles the virtual `.omg` source units that the toolchain installs into
// every admitted Build activation (`declarations` plus named `modules`),
// splicing target and optimization catalogs from `targets.rs` and
// `optimizations.rs`. We build the concatenated `Arc<str>` buffers once in
// `SHARED_BUILD_PRELUDE` so repeated Build activations share the same
// allocations and keep byte coordinates fixed across diagnostics and caching.

// Provenance: `shared_tests::hosted_build_prelude_matches_installed_sources`
// locks these exact virtual source bytes against the self-hosted compiler's
// `installed_prelude.omg` snapshot.
mod optimizations;
mod targets;

use std::sync::{Arc, OnceLock};

pub struct BuildPrelude {
    pub declarations: String, // Concatenated root-level Build declarations installed as `<build-prelude>`.
    pub modules: Vec<(&'static str, String)>, // `(namespace, source)` pairs installed as `<build-prelude>/<namespace>/mod.omg`.
}

pub(crate) struct SharedBuildPrelude {
    pub declarations: Arc<str>, // Shared backing buffer for `BuildPrelude::declarations`.
    pub modules: Vec<(&'static str, Arc<str>)>, // Shared backing buffers for `BuildPrelude::modules`.
}

static SHARED_BUILD_PRELUDE: OnceLock<SharedBuildPrelude> = OnceLock::new();

pub(crate) fn shared_build_prelude() -> &'static SharedBuildPrelude {
    SHARED_BUILD_PRELUDE.get_or_init(|| {
        // @Volatile: Unit ordering, leading/trailing newlines, and byte
        // coordinates must stay in sync with the self-hosted compiler's
        // `installed_prelude.omg` snapshot (verified by
        // `hosted_build_prelude_matches_installed_sources`).
        let declarations: Arc<str> = [
            "\n",
            include_str!("declarations/deployment.omg"),
            &targets::declarations(),
            "\n",
            &optimizations::declarations(),
            include_str!("declarations/file_handles.omg"),
            include_str!("declarations/product_selection.omg"),
            include_str!("declarations/outputs.omg"),
            include_str!("declarations/builder.omg"),
            include_str!("declarations/dependency_requests.omg"),
            include_str!("declarations/filesystem.omg"),
            "\n",
        ]
        .concat()
        .into();
        let mut modules: Vec<(&'static str, Arc<str>)> = MODULES
            .iter()
            .map(|&(namespace, source)| (namespace, Arc::from(format!("\n{source}\n"))))
            .collect();
        modules.push(("Optimizations", Arc::from(optimizations::module_source())));
        SharedBuildPrelude {
            declarations,
            modules,
        }
    })
}

pub fn build_prelude() -> BuildPrelude {
    let shared = shared_build_prelude();
    BuildPrelude {
        declarations: shared.declarations.as_ref().to_owned(),
        modules: shared
            .modules
            .iter()
            .map(|&(namespace, ref source)| (namespace, source.as_ref().to_owned()))
            .collect(),
    }
}

const MODULES: &[(&str, &str)] = &[
    (
        crate::build_declarations::BUILD_MODULE_NAME,
        include_str!("modules/build_operations.omg"),
    ),
    (
        "RequiredOutput",
        include_str!("modules/required_output.omg"),
    ),
    (
        "ProductTypeSchema",
        include_str!("modules/product_type_schema.omg"),
    ),
    (
        "ProductProviderRef",
        include_str!("modules/product_provider_ref.omg"),
    ),
    (
        "TestGroup",
        include_str!("../../../../../../../source/library/build/test_group.omg"),
    ),
    ("BuildLog", include_str!("modules/build_log.omg")),
    (
        "BuildDeclarations",
        include_str!("modules/build_declarations.omg"),
    ),
];

#[cfg(test)]
mod shared_tests {
    use super::*;

    #[test]
    fn shared_build_prelude_reuses_arc_buffers_and_matches_owned_copy() {
        let first = shared_build_prelude();
        let second = shared_build_prelude();
        assert!(Arc::ptr_eq(&first.declarations, &second.declarations));
        assert_eq!(first.modules.len(), second.modules.len());
        for ((ln, ls), (rn, rs)) in first.modules.iter().zip(&second.modules) {
            assert_eq!(ln, rn);
            assert!(Arc::ptr_eq(ls, rs));
        }
        let owned = build_prelude();
        assert_eq!(owned.declarations.as_str(), first.declarations.as_ref());
        assert_eq!(owned.modules.len(), first.modules.len());
        for ((on, os), (sn, ss)) in owned.modules.iter().zip(&first.modules) {
            assert_eq!(on, sn);
            assert_eq!(os.as_str(), ss.as_ref());
        }
    }

    #[test]
    fn hosted_build_prelude_matches_installed_sources() {
        // The hosted compiler must work without a Rust checkout. Its literal
        // slices preserve every byte, including the virtual files' newlines.
        let installed = shared_build_prelude();
        let units = std::iter::once(("<build-prelude>".to_owned(), &installed.declarations)).chain(
            installed.modules.iter().map(|(namespace, source)| {
                (format!("<build-prelude>/{namespace}/mod.omg"), source)
            }),
        );
        let count = installed.modules.len() + 1;
        let mut paths = String::new();
        let mut sources = String::new();
        for (slot, (path, source)) in units.enumerate() {
            use std::fmt::Write;
            writeln!(paths, "        {slot} -> {path:?},").unwrap();
            writeln!(sources, "        {slot} ->\n            {source:?},").unwrap();
        }
        let snapshot = format!(
            "// Installed virtual sources. See hosted_build_prelude_matches_installed_sources.\npublic const UNIT_COUNT: u64 = {count};\n\n\
             public machine unit_path(\n    slot: u64\n) -> @[u8] {{\n    match slot {{\n{paths}        _ -> \"\"\n    }}\n}}\n\n\
             public machine unit_source(\n    slot: u64\n) -> @[u8] {{\n    match slot {{\n{sources}        _ -> \"\"\n    }}\n}}\n"
        );
        let hosted = include_str!(
            "../../../../../../../source/subsystems/compiler/build/inputs/build_execution/build-execution-inputs/installed/installed_prelude.omg"
        );
        assert!(
            hosted == snapshot,
            "Hosted Build sources differ. Expected installed_prelude.omg follows.\n{snapshot}End of installed_prelude.omg"
        );
    }
}
