// Re-roots a resolved source closure at one package key and assembles its `PackageCompilationInputs`.

use crate::resolution::graph::ResolvedPackageSourceClosure;
use package_compilation::{
    PackageCompilationInputError, PackageCompilationInputs, PackageDependencyAcquisition,
    PackageDependencyBinding, PackageSourceBinding,
};

pub(crate) struct PackageCompilationScope<'closure> {
    closure: &'closure ResolvedPackageSourceClosure,
    root: &'closure crate::declarations::PackageKey,
    reachable_mask: std::sync::Arc<[bool]>, // Indexed by `closure.graph().packages()` slot.
    reachable: std::sync::Arc<[crate::declarations::PackageKey]>, // Sorted; includes Product edges from all nodes and Build edges from `root` only.
}

impl<'closure> PackageCompilationScope<'closure> {
    // Product edges reach from every package in scope, whereas Build edges reach only
    // from `root` because a dependency's own build file resolves in its own compilation
    // where that dependency is the root.
    pub(crate) fn new(
        closure: &'closure ResolvedPackageSourceClosure,
        root: &'closure crate::declarations::PackageKey,
    ) -> Self {
        let (reachable_mask, reachable) = crate::resolution::graph::reachable_package_mask(
            closure.graph(),
            root,
            |requester, dependency| dependency.purpose().is_product() || requester == root,
        );
        Self {
            closure,
            root,
            reachable_mask: reachable_mask.into(),
            reachable: reachable.into(),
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

    // Captures the root's canonical build-source metadata once per `(identity, source_root)`
    // pair into `root_binding` and reuses it across passes for that root.
    pub(crate) fn compilation_inputs_reusing(
        &self,
        root_binding: &mut Option<PackageSourceBinding>,
        nested_captures: &mut package_compilation::NestedCaptureMemo,
    ) -> Result<PackageCompilationInputs, Vec<PackageCompilationInputError>> {
        let closure = self.closure;
        let root = self.root;
        let reachable = &self.reachable;
        let mut packages = Vec::with_capacity(reachable.len());
        let custodies = closure.custodies();
        let graph_packages = closure.graph().packages();
        debug_assert_eq!(custodies.len(), graph_packages.len());
        for (slot, custody) in custodies.iter().enumerate() {
            if !self.reachable_mask.get(slot).copied().unwrap_or(false) {
                continue;
            }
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
            } else if custody.captured_source().is_some() {
                custody.bind_captured_source(binding).map_err(|reason| {
                    vec![PackageCompilationInputError::InvalidSourceRoot {
                        identity: custody.key().identity(),
                        path: Box::from(custody.snapshot_root()),
                        reason: reason.into_boxed_str(),
                    }]
                })?
            } else {
                binding
            };
            packages.push(resolved);
        }
        let mut dependencies = Vec::with_capacity(reachable.len());
        for (slot, package) in graph_packages.iter().enumerate() {
            if !self.reachable_mask.get(slot).copied().unwrap_or(false) {
                continue;
            }
            let requester = package.source().key().identity();
            let custody = &custodies[slot];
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
                reason: reason.into_boxed_str(),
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
        PackageCompilationInputs::new_with_nested_captures(
            root.identity(),
            root_role,
            packages,
            dependencies,
            nested_captures,
        )?
        .with_dependency_acquisitions(acquisitions)
    }
}

// Checks endpoints first so out-of-range keys and 1–2 element scopes skip binary search.

fn binding_with_canonical_source_metadata(
    custody: &crate::resolution::source::PackageSourceCustody,
    binding: PackageSourceBinding,
) -> Result<PackageSourceBinding, PackageCompilationInputError> {
    let invalid = |reason: String| PackageCompilationInputError::InvalidSourceRoot {
        identity: custody.key().identity(),
        path: Box::from(custody.snapshot_root()),
        reason: format!("invalid canonical build-source metadata: {reason}").into_boxed_str(),
    };
    if custody.captured_source().is_some() {
        return custody.bind_captured_source(binding).map_err(invalid);
    }
    binding.with_canonical_source_metadata().map_err(invalid)
}
