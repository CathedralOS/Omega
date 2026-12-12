/*
Request-local package compilation scope (`PackageCompilationScope`) and source-binding assembly.

`PackageCompilationScope` re-roots an immutable `ResolvedPackageSourceClosure` at one
package key. `Product` dependency edges reach from every package in the scope, whereas
`Build` dependency edges reach only from the compilation root (`root`), because a
dependency's own build file resolves in its own compilation where that dependency is
the root.
*/

/*
`compilation_inputs_reusing` captures the root's canonical build-source metadata once
per `(identity, source_root)` pair and reuses it across passes for that root.
*/

use crate::resolution::graph::ResolvedPackageSourceClosure;
use package_compilation::{
    PackageCompilationInputError, PackageCompilationInputs, PackageDependencyAcquisition,
    PackageDependencyBinding, PackageSourceBinding,
};

pub(crate) struct PackageCompilationScope<'closure> {
    closure: &'closure ResolvedPackageSourceClosure,
    root: &'closure crate::declarations::PackageKey,
    reachable: Vec<crate::declarations::PackageKey>,
}

impl<'closure> PackageCompilationScope<'closure> {
    pub(crate) fn new(
        closure: &'closure ResolvedPackageSourceClosure,
        root: &'closure crate::declarations::PackageKey,
    ) -> Self {
        Self {
            closure,
            root,
            reachable: crate::resolution::graph::reachable_packages(
                root,
                |key| closure.graph().package(key),
                |requester, dependency| dependency.purpose().is_product() || requester == root,
            ),
        }
    }

    pub(crate) fn closure(&self) -> &ResolvedPackageSourceClosure {
        self.closure
    }

    pub(crate) fn root(&self) -> &crate::declarations::PackageKey {
        self.root
    }

    pub(crate) fn packages(&self) -> &[crate::declarations::PackageKey] {
        &self.reachable
    }

    pub(crate) fn compilation_inputs_reusing(
        &self,
        root_binding: &mut Option<PackageSourceBinding>,
    ) -> Result<PackageCompilationInputs, Vec<PackageCompilationInputError>> {
        let closure = self.closure;
        let root = self.root;
        let reachable = &self.reachable;
        let mut packages = Vec::with_capacity(reachable.len());
        for custody in closure
            .custodies()
            .iter()
            .filter(|custody| contains_sorted_key(reachable, custody.key()))
        {
            let binding = PackageSourceBinding::new(
                custody.key().identity(),
                custody.key().name().as_str(),
                custody.snapshot_root().to_path_buf(),
            )
            .with_resolution(custody.resolution())
            .with_preparing_source(custody.preparing_source().cloned());
            let binding = match (custody.preparing_source(), custody.key().source_lineage()) {
                (
                    None,
                    build_consent::source_acquisition::SourceLineage::ExternalLocal(lineage),
                ) => binding.with_local_lineage(lineage),
                _ => binding,
            };
            let resolved = if custody.key() == root {
                if let Some(captured) = root_binding.as_ref().filter(|captured| {
                    captured.can_reuse_for(
                        &binding,
                        &custody.build_entries,
                        custody.captured_source(),
                    )
                }) {
                    captured.clone()
                } else {
                    let captured = binding_with_canonical_source_metadata(custody, binding)
                        .map_err(|error| vec![error])?;
                    *root_binding = Some(captured.clone());
                    captured
                }
            } else if let Some(tree) = custody.captured_source() {
                binding
                    .with_captured_source(std::sync::Arc::clone(tree))
                    .and_then(|binding| binding.with_build_entries(custody.build_entries.clone()))
                    .map_err(|reason| {
                        vec![PackageCompilationInputError::InvalidSourceRoot {
                            identity: custody.key().identity(),
                            path: custody.snapshot_root().to_path_buf(),
                            reason,
                        }]
                    })?
            } else {
                binding
            };
            packages.push(resolved);
        }
        let mut dependencies = Vec::with_capacity(reachable.len());
        for package in closure
            .graph()
            .packages()
            .iter()
            .filter(|package| contains_sorted_key(reachable, package.source().key()))
        {
            let requester = package.source().key().identity();
            let custody = closure.custody(package.source().key()).ok_or_else(|| {
                vec![PackageCompilationInputError::InvalidDependencyAcquisition {
                    root: requester,
                    reason: "dependency requester has no captured source".into(),
                }]
            })?;
            for edge in package
                .dependencies()
                .iter()
                .filter(|edge| edge.purpose().is_product() || requester == root.identity())
            {
                let issued = custody
                    .dependency_requests(edge.purpose())
                    .get(edge.dependency_index())
                    .ok_or_else(|| {
                        vec![PackageCompilationInputError::InvalidDependencyAcquisition {
                            root: requester,
                            reason: "selected source has no originating dependency request".into(),
                        }]
                    })?;
                dependencies.push(
                    PackageDependencyBinding::for_purpose(
                        requester,
                        edge.alias().as_str(),
                        edge.target().identity(),
                        edge.purpose(),
                    )
                    .with_max_reach(issued.max_reach.clone()),
                );
            }
        }
        let root_role = if root == closure.graph().root() {
            closure.root_role()
        } else {
            crate::declarations::BuildDeclarationKind::Package
        };
        let invalid = |reason: String| {
            vec![PackageCompilationInputError::InvalidDependencyAcquisition {
                root: root.identity(),
                reason,
            }]
        };
        let custody = closure
            .custody(root)
            .ok_or_else(|| invalid("root source custody is missing".into()))?;
        let node = closure
            .graph()
            .package(root)
            .ok_or_else(|| invalid("root source node is missing".into()))?;
        let mut acquisitions = Vec::with_capacity(node.dependencies().len());
        for dependency in node.dependencies() {
            let request = custody
                .dependency_projections()
                .requests(dependency.purpose())
                .get(dependency.dependency_index())
                .ok_or_else(|| {
                    invalid("selected source has no originating dependency request".into())
                })?;
            acquisitions.push(PackageDependencyAcquisition {
                request_ordinal: dependency.dependency_index(),
                request: request
                    .source
                    .build_request(dependency.purpose(), request.max_reach.clone())
                    .map_err(invalid)?,
                package: dependency.target().identity(),
            });
        }
        PackageCompilationInputs::new(root.identity(), root_role, packages, dependencies)?
            .with_dependency_acquisitions(acquisitions)
    }
}

fn contains_sorted_key<T: Ord>(sorted: &[T], target: &T) -> bool {
    let Some(first) = sorted.first() else {
        return false;
    };
    match first.cmp(target) {
        std::cmp::Ordering::Equal => return true,
        std::cmp::Ordering::Greater => return false,
        std::cmp::Ordering::Less => {}
    }
    let last_index = sorted.len() - 1;
    if last_index == 0 {
        return false;
    }
    match sorted[last_index].cmp(target) {
        std::cmp::Ordering::Equal => return true,
        std::cmp::Ordering::Less => return false,
        std::cmp::Ordering::Greater => {}
    }
    if last_index == 1 {
        return false;
    }
    sorted[1..last_index].binary_search(target).is_ok()
}

fn binding_with_canonical_source_metadata(
    custody: &crate::resolution::source::PackageSourceCustody,
    binding: PackageSourceBinding,
) -> Result<PackageSourceBinding, PackageCompilationInputError> {
    let invalid = |reason: String| PackageCompilationInputError::InvalidSourceRoot {
        identity: custody.key().identity(),
        path: custody.snapshot_root().to_path_buf(),
        reason: format!("invalid canonical build-source metadata: {reason}"),
    };
    if let Some(tree) = custody.captured_source() {
        return binding
            .with_captured_source(std::sync::Arc::clone(tree))
            .and_then(|binding| binding.with_build_entries(custody.build_entries.clone()))
            .map_err(invalid);
    }
    binding.with_canonical_source_metadata().map_err(invalid)
}
