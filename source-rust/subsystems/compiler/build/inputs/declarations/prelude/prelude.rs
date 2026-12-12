//! Source units installed by the toolchain for an admitted Build. The host
//! authenticates these declarations and the activation that issued its values.
mod optimizations;
mod targets;

use std::sync::{Arc, OnceLock};

pub struct BuildPrelude {
    pub declarations: String,
    pub modules: Vec<(&'static str, String)>,
}

pub(crate) struct SharedBuildPrelude {
    pub declarations: Arc<str>,
    pub modules: Vec<(&'static str, Arc<str>)>,
}

static SHARED_BUILD_PRELUDE: OnceLock<SharedBuildPrelude> = OnceLock::new();

pub(crate) fn shared_build_prelude() -> &'static SharedBuildPrelude {
    SHARED_BUILD_PRELUDE.get_or_init(|| {
        // Keep the virtual source units and their byte coordinates stable.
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
