//! Join independently executed Build registrations to their checked Product.
use super::{AcquiredBuildSource, DeclaredBuildSource, ResolvedBuildSources, SourceHost};
use std::sync::Arc;

/// A child may be demanded while its parent is running and visited again by its
/// final source join. A live grant identifies exactly one issued registration.
pub(super) struct SettledRegistration {
    pub(super) network: Option<Arc<package_compilation::BuildNetworkInvocation>>,
    pub(super) granted_programs: package_compilation::ProgramLaunchTable,
    pub(super) directories: package_compilation::BuildDirectoryMappings,
    pub(super) delegated_filesystem: Option<package_compilation::DelegatedFilesystem>,
    pub(super) required_programs: package_compilation::ProgramLaunchTable,
}

impl SettledRegistration {
    pub(super) fn matches(
        &self,
        backing: &project_build::build_execution::DependencyBacking,
    ) -> bool {
        let same_network = match (&self.network, &backing.network) {
            (Some(prior), Some(current)) => Arc::ptr_eq(prior, current),
            (None, None) => true,
            _ => false,
        };
        same_network
            && self.granted_programs.same_grants(&backing.programs)
            && self.directories == backing.directories
            && self.delegated_filesystem == backing.delegated_filesystem
    }
}

pub(super) struct SettledSource {
    pub(super) registrations: Vec<SettledRegistration>,
    pub(super) source: AcquiredBuildSource,
    pub(super) declaration: DeclaredBuildSource,
    pub(super) build: project_build::SettledDependency,
    pub(super) graph: Option<ResolvedBuildSources>,
    pub(super) stored_handoffs: Vec<(
        (
            package_compilation::build_declarations::DependencyPurpose,
            target::TargetProfile,
            [u8; 32],
        ),
        package_compilation::PackageBuildHandoff,
    )>,
    pub(super) bundled_store_key: Option<[u8; 32]>,
    pub(super) transitive_bundled_children: Vec<super::bundled_store::StoredBundledChild>,
}

pub(super) fn require_programs(
    used: &package_compilation::ProgramLaunchTable,
    granted: &package_compilation::ProgramLaunchTable,
) -> Result<(), String> {
    if let Some(missing) = granted.missing_from(used) {
        return Err(format!(
            "this dependency registration lacks the ProgramLaunch grant for `{missing}`"
        ));
    }
    Ok(())
}

impl SourceHost<'_, '_> {
    /// Each live registration ran with independent admission and effects. The
    /// source graph may join their Products only when both executions agree.
    pub(super) fn remember_settled(&mut self, mut source: SettledSource) -> Result<usize, String> {
        if let Some((index, earlier)) = self
            .settled
            .iter_mut()
            .enumerate()
            .find(|(_, settled)| settled.source.same_source(&source.source))
        {
            source.source.verify_reused_capture(&earlier.source)?;
            let current = source.build.evaluated();
            let prior = earlier.build.evaluated();
            if source.build.inputs().source_inputs() != earlier.build.inputs().source_inputs()
                || !current.same_product_and_observations(prior)
            {
                return Err(format!(
                    "separate Build executions for package {} produced incompatible results",
                    source.declaration.package_name()
                ));
            }
            earlier.registrations.append(&mut source.registrations);
            for entry in source.stored_handoffs {
                if !earlier.stored_handoffs.iter().any(|(k, _)| *k == entry.0) {
                    earlier.stored_handoffs.push(entry);
                }
            }
            if earlier.graph.is_none() && source.graph.is_some() {
                earlier.graph = source.graph;
            }
            if !earlier.build.has_live_source() && source.build.has_live_source() {
                earlier.build = source.build;
            }
            return Ok(index);
        }
        let index = self.settled.len();
        self.settled.push(source);
        Ok(index)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn repeated_access_to_one_live_registration_keeps_its_execution() {
        let network = Arc::new(package_compilation::BuildNetworkInvocation::Granted { peer: None });
        let issued = project_build::build_execution::DependencyBacking {
            network: Some(Arc::clone(&network)),
            ..Default::default()
        };
        let first = SettledRegistration {
            network: Some(Arc::clone(&network)),
            granted_programs: Default::default(),
            directories: Default::default(),
            delegated_filesystem: None,
            required_programs: Default::default(),
        };
        let second = project_build::build_execution::DependencyBacking {
            network: Some(Arc::new(*network)),
            ..Default::default()
        };
        assert!(first.matches(&issued.clone()));
        assert!(!first.matches(&second));
        assert!(!first.matches(&Default::default()));
    }

    #[cfg(feature = "legacy-typed-trees")]
    #[test]
    fn sibling_build_reuses_already_settled_dependency_with_provider_selections() {
        use crate::PackageBuildSession;
        use crate::operations::begin_local_project_preparation;
        use platform_custody::temporary_directory::TemporaryDirectory;
        use std::fs;
        use std::path::Path;
        use target::TargetProfile;

        let host = TargetProfile::host_if_supported().unwrap();
        let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../source/library");
        package_compilation::toolchain_library::configure(&library).unwrap();

        let temp = TemporaryDirectory::create("sibling-settled-dep", false).unwrap();
        let root = temp.path();

        let shared = root.join("shared");
        fs::create_dir_all(&shared).unwrap();
        fs::write(
            shared.join("api.omg"),
            r#"public data Slot { value: u64; }
public boundary trait Role { machine read() -> u64 reaches none; }
public DefaultRole satisfies Role { machine read() -> u64 { 7u64 } }
"#,
        )
        .unwrap();
        fs::write(
            shared.join("build.omg"),
            r#"use api.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "shared" };
    Build::select_provider::<|api|::Role, |api|::DefaultRole>(builder, linux_x86_64);
}
"#,
        )
        .unwrap();

        let consumer = root.join("consumer");
        fs::create_dir_all(&consumer).unwrap();
        fs::write(
            consumer.join("use_shared.omg"),
            r#"use {dep}/api.omg as shared_api;
public data Wrapper { slot: |shared_api|::Slot; }
"#,
        )
        .unwrap();
        fs::write(
            consumer.join("build.omg"),
            r#"use {omega}/build/dependency.omg;
use {omega}/language/core/types/reflect.omg as reflect;
use use_shared.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "consumer" };
    mutable dep: DependencyDescription = |dependency|::from_source(Source::Path { location: "../shared" });
    |dependency|::with_alias(@mutable dep, "dep");
    _ = Build::dependency(builder, dep);
    let _field: |reflect|::FieldInfo = |reflect|::field(|use_shared|::Wrapper::slot);
}
"#,
        )
        .unwrap();

        let app = root.join("app");
        fs::create_dir_all(&app).unwrap();
        fs::write(app.join("main.omg"), "machine main() {}").unwrap();
        fs::write(
            app.join("build.omg"),
            r#"use {omega}/build/dependency.omg;
use main.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "app" };
    _ = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "../shared" }));
    _ = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "../consumer" }));
    Build::bind(builder, linux_x86_64::ProgramEntry, |main|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |main|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |main|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |main|::main);
    Build::bind(builder, windows_x86_64::ProgramEntry, |main|::main);
}
"#,
        )
        .unwrap();

        let resolve = |entry: &Path, out: &Path| {
            let preparation = begin_local_project_preparation(entry, &[host], false)?;
            let acquired = preparation.acquire_root()?;
            let mut acquisitions = preparation.source_acquisitions()?;
            let mut session = PackageBuildSession::create(out)?;
            let result = crate::project::resolve_build_sources(
                &mut session,
                acquired,
                &mut acquisitions,
                Default::default(),
            );
            session.dispose(result)
        };

        let resolved = resolve(&app.join("build.omg"), &root.join("out-ok"))
            .expect("sibling Build demanding an already-executed dependency must reuse it");
        let mut names: Vec<_> = resolved
            .sources
            .closure
            .custodies()
            .iter()
            .map(|custody| custody.key().name().as_str())
            .collect();
        names.sort_unstable();
        assert_eq!(names, ["app", "consumer", "shared"]);

        // Negative twin: a dependency returning Application must still refuse.
        fs::write(
            shared.join("build.omg"),
            r#"use api.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "shared" };
}
"#,
        )
        .unwrap();
        let error = resolve(&app.join("build.omg"), &root.join("out-err"))
            .err()
            .expect("dependency declaring BuildProduct::Application must refuse");
        assert!(
            error
                .to_string()
                .contains("Build provider dependency must declare a package"),
            "{error}"
        );
    }
}
