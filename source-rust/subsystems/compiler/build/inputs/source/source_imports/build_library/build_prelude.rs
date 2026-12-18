// Selects whether to inject the toolchain `<build-prelude>` and scoped `BuildPlan` alias for the active Build entry file.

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
    // Inject the toolchain prelude only when the Build entry declares a `build`
    // machine without shadowing `BuildPlan` itself; if another file declares a
    // product-local `BuildPlan`, `alias_for` pins `build.omg` to the prelude copy.
    let inject_build_vocabulary = has_build_machine && !build_source_declares_build_data;
    if !inject_build_vocabulary {
        return None;
    }

    Some(BuildPrelude {
        source: crate::build_declarations::shared_build_prelude(),
        alias_for: build_source_id.filter(|_| program_declares_build_data),
    })
}
