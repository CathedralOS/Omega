// Conditional toolchain `<build-prelude>` selection (`prepare_build_prelude`).
//
// Injects `crate::build_declarations::build_prelude()` only when the selected `build`
// entry source declares a `build` machine without declaring its own `BuildPlan` data type.
// When another file in the program declares a product-local `BuildPlan` data type, we
// also emit a `SourceScopedTopLevelBinding` alias (`alias_for`) so `build.omg` binds
// to the toolchain `BuildPlan` declaration while the product's own `BuildPlan` retains its
// separate identity.

use super::SourceStorage;

pub(crate) struct BuildPrelude {
    pub source: &'static crate::build_declarations::SharedBuildPrelude,
    pub alias_for: Option<source_text::SourceId>, // Optional `build.omg` `SourceId` requiring a scoped `BuildPlan` alias.
}

pub(crate) fn prepare_build_prelude(
    source_storage: &SourceStorage,
    build_source_id: Option<source_text::SourceId>,
) -> Option<BuildPrelude> {
    let mut has_build_machine = false;
    let mut build_source_declares_build_data = false;
    let mut program_declares_build_data = false;
    for (_, file) in source_storage.source_roots.iter() {
        let is_build_file = Some(file.source_id) == build_source_id;
        has_build_machine |= is_build_file && !file.root_items.build_machines().is_empty();
        if file.root_items.declares_build_data() {
            if is_build_file {
                build_source_declares_build_data = true;
            } else {
                program_declares_build_data = true;
            }
        }
    }
    let inject_build_vocabulary = has_build_machine && !build_source_declares_build_data;
    if !inject_build_vocabulary {
        return None;
    }

    Some(BuildPrelude {
        source: crate::build_declarations::shared_build_prelude(),
        alias_for: build_source_id.filter(|_| program_declares_build_data),
    })
}
