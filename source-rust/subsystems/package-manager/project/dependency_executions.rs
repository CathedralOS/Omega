// Joins independently executed dependency Build registrations to a single checked Product per source.
//! Join independently executed Build registrations to their checked Product.
use super::{AcquiredBuildSource, DeclaredBuildSource, ResolvedBuildSources, SourceHost};
use std::sync::Arc;

/// A child may be demanded while its parent is running and visited again by its
/// final source join. A live grant identifies exactly one issued registration.
pub(super) struct SettledRegistration {
    pub(super) network: Option<Arc<package_compilation::BuildNetworkInvocation>>, // Matched by `Arc::ptr_eq` so each live issued grant stays distinct.
    pub(super) granted_programs: package_compilation::ProgramLaunchTable,
    pub(super) directories: package_compilation::BuildDirectoryMappings,
    pub(super) delegated_filesystem: Option<package_compilation::DelegatedFilesystem>,
    pub(super) required_programs: package_compilation::ProgramLaunchTable, // Programs actually invoked during this registration's Build.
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
    pub(super) registrations: Vec<SettledRegistration>, // All live registrations that agreed on this source's Product.
    pub(super) source: AcquiredBuildSource,
    pub(super) declaration: DeclaredBuildSource,
    pub(super) build: project_build::SettledDependency,
    pub(super) graph: Option<ResolvedBuildSources>, // `None` for restored bundled entries until lazily materialized.
    pub(super) stored_handoffs: Vec<(
        (
            package_compilation::build_declarations::DependencyPurpose,
            target::TargetProfile,
            [u8; 32], // `compilation_inputs_digest` for the precomputed handoff.
        ),
        package_compilation::PackageBuildHandoff,
    )>,
    pub(super) bundled_store_key: Option<[u8; 32]>, // Present when this source was restored from or stored into `bundled-build-store/v1`.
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
    pub(super) fn find_settled_by_source(&self, target: &AcquiredBuildSource) -> Option<usize> {
        super::search_sorted_by(&self.settled_by_source, |&settled_index| {
            self.settled[settled_index].source.cmp_source(target)
        })
        .ok()
        .map(|slot| self.settled_by_source[slot])
    }

    /// Each live registration ran with independent admission and effects. The
    /// source graph may join their Products only when both executions agree.
    pub(super) fn remember_settled(&mut self, mut source: SettledSource) -> Result<usize, String> {
        if let Some(index) = self.find_settled_by_source(&source.source) {
            let earlier = &mut self.settled[index];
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
        let identity = source.declaration.identity();
        self.settled.push(source);
        match super::search_sorted_by(&self.settled_by_source, |&existing_index| {
            self.settled[existing_index]
                .source
                .cmp_source(&self.settled[index].source)
        }) {
            Ok(slot) => self.settled_by_source[slot] = index,
            Err(slot) => self.settled_by_source.insert(slot, index),
        }
        match super::search_sorted_by(&self.settled_by_identity, |(existing, _)| {
            existing.cmp(&identity)
        }) {
            Ok(slot) => self.settled_by_identity[slot].1 = index,
            Err(slot) => self.settled_by_identity.insert(slot, (identity, index)),
        }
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
}
