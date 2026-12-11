// Dependency graph queries, cycle detection, and `PackageDependencyClosure`
// projection over `PackageCompilationInputs`. Durable closures project only
// product-scope edges reachable from a package root, while build-scope edges
// remain compilation-local nameability for the root's build entry.

use super::construction::is_snake_case;
use super::{PackageCompilationInputs, PackageCompilationSourceRecord, PackageDependencyBinding};
use crate::BuildDeclarationKind;
use crate::build_declarations::DependencyPurpose;
use declaration_scope::PackageDeclarationScope;
use semantic_vocabulary::PackageKeyIdentity;
use std::collections::BTreeMap;

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct PackageDependencyClosure {
    root: PackageKeyIdentity,
    root_role: BuildDeclarationKind,
    packages: Vec<PackageKeyIdentity>,
    dependencies: Vec<PackageDependencyBinding>,
}

impl PackageDependencyClosure {
    pub fn declaration_permissions(&self) -> PackageDeclarationScope {
        PackageDeclarationScope::from_direct_dependencies(
            &self.packages,
            self.dependencies
                .iter()
                .map(|edge| (edge.requester, edge.target)),
        )
    }

    pub const fn root(&self) -> PackageKeyIdentity {
        self.root
    }

    pub const fn root_role(&self) -> BuildDeclarationKind {
        self.root_role
    }

    pub fn packages(&self) -> &[PackageKeyIdentity] {
        &self.packages
    }

    pub fn dependencies(&self) -> &[PackageDependencyBinding] {
        &self.dependencies
    }

    #[doc(hidden)]
    pub fn from_canonical_parts(
        root: PackageKeyIdentity,
        root_role: BuildDeclarationKind,
        packages: Vec<PackageKeyIdentity>,
        dependencies: Vec<PackageDependencyBinding>,
    ) -> Result<Self, &'static str> {
        if root_role == BuildDeclarationKind::Workspace {
            return Err("package dependency closure root has workspace role");
        }
        if packages.is_empty() {
            return Err("package dependency closure has no packages");
        }
        if packages.windows(2).any(|pair| pair[0] >= pair[1]) {
            return Err("internal compiler error: package dependency list is not in sorted order");
        }
        let Ok(root_index) = packages.binary_search(&root) else {
            return Err("package dependency closure does not contain its root package");
        };

        let package_count = packages.len();
        let mut offsets = vec![0usize; package_count + 1];
        let mut targets = Vec::with_capacity(dependencies.len());
        let mut inbound = vec![0usize; package_count];
        let mut prior_coordinate: Option<(PackageKeyIdentity, &str)> = None;
        for dependency in &dependencies {
            if dependency.purpose != DependencyPurpose::Product {
                return Err("package dependency closure retains only product-scope edges");
            }
            let coordinate = (dependency.requester, dependency.alias.as_str());
            if prior_coordinate.is_some_and(|prior| prior >= coordinate) {
                return Err(
                    "internal compiler error: package dependency edges are not in sorted order",
                );
            }
            prior_coordinate = Some(coordinate);
            if !is_snake_case(&dependency.alias) {
                return Err("package dependency closure contains a noncanonical alias");
            }
            let (Ok(requester_index), Ok(target_index)) = (
                packages.binary_search(&dependency.requester),
                packages.binary_search(&dependency.target),
            ) else {
                return Err("package dependency closure contains an open edge");
            };
            offsets[requester_index + 1] += 1;
            targets.push(target_index);
            let Some(next_inbound) = inbound[target_index].checked_add(1) else {
                return Err("package dependency closure contains a cycle");
            };
            inbound[target_index] = next_inbound;
        }
        for package_index in 0..package_count {
            offsets[package_index + 1] += offsets[package_index];
        }

        // Reachability from root over flat CSR adjacency.
        let mut visited = vec![false; package_count];
        let mut stack = Vec::with_capacity(package_count);
        visited[root_index] = true;
        stack.push(root_index);
        let mut reached = 1usize;
        while let Some(node_index) = stack.pop() {
            for &target_index in &targets[offsets[node_index]..offsets[node_index + 1]] {
                if !visited[target_index] {
                    visited[target_index] = true;
                    reached += 1;
                    stack.push(target_index);
                }
            }
        }
        if reached != package_count {
            return Err("package dependency closure contains an unreachable package");
        }

        // Kahn's topological sort over flat CSR adjacency to detect cycles.
        for (package_index, &count) in inbound.iter().enumerate() {
            if count == 0 {
                stack.push(package_index);
            }
        }
        let mut ordered = 0usize;
        while let Some(node_index) = stack.pop() {
            ordered += 1;
            for &target_index in &targets[offsets[node_index]..offsets[node_index + 1]] {
                inbound[target_index] -= 1;
                if inbound[target_index] == 0 {
                    stack.push(target_index);
                }
            }
        }
        if ordered != package_count {
            return Err("package dependency closure contains a cycle");
        }

        Ok(Self {
            root,
            root_role,
            packages,
            dependencies,
        })
    }
}

impl PackageCompilationInputs {
    pub fn package_uses(
        &self,
        purpose: DependencyPurpose,
    ) -> impl Iterator<Item = PackageDependencyBinding> {
        self.source
            .packages
            .iter()
            .flat_map(move |(&requester, record)| {
                let edges = match purpose {
                    DependencyPurpose::Build => &record.build_dependencies,
                    DependencyPurpose::Product => &record.dependencies,
                };
                edges.iter().map(move |(alias, edge)| {
                    PackageDependencyBinding::for_purpose(requester, alias, edge.target, purpose)
                        .with_max_reach(edge.max_reach.clone())
                })
            })
    }

    /// Follow the edges this execution can use. A Build starts with its frozen
    /// Build imports, while every supplied library imports its own Product dependencies.
    pub fn execution_service_edges(
        &self,
        purpose: DependencyPurpose,
    ) -> Vec<semantic_vocabulary::dependency_reach::DependencyServiceEdge> {
        let package_count = self.source.packages.len();
        let mut identities = Vec::with_capacity(package_count);
        let mut records = Vec::with_capacity(package_count);
        for (&identity, record) in &self.source.packages {
            identities.push(identity);
            records.push(record);
        }
        let Ok(root_index) = identities.binary_search(&self.root()) else {
            return Vec::new();
        };
        let mut edges = Vec::new();
        let mut pending = vec![root_index];
        let mut visited = vec![false; package_count];
        while let Some(requester_index) = pending.pop() {
            if visited[requester_index] {
                continue;
            }
            visited[requester_index] = true;
            let requester = identities[requester_index];
            let record = records[requester_index];
            let dependencies = match self.declaration_selection_purpose(requester, purpose) {
                DependencyPurpose::Build => &record.build_dependencies,
                DependencyPurpose::Product => &record.dependencies,
            };
            for (alias, dependency) in dependencies {
                edges.push(
                    semantic_vocabulary::dependency_reach::DependencyServiceEdge {
                        requester: Some(requester),
                        package: dependency.target,
                        alias: alias.clone(),
                        max_reach: dependency.max_reach.clone(),
                    },
                );
                if let Ok(target_index) = identities.binary_search(&dependency.target) {
                    pending.push(target_index);
                }
            }
        }
        edges
    }

    pub fn dependency_max_reach(
        &self,
        requester: PackageKeyIdentity,
        purpose: DependencyPurpose,
        alias: &str,
    ) -> Option<&semantic_vocabulary::dependency_reach::DependencyReach> {
        let record = self.source.packages.get(&requester)?;
        let edges = match purpose {
            DependencyPurpose::Build => &record.build_dependencies,
            DependencyPurpose::Product => &record.dependencies,
        };
        edges.get(alias).map(|edge| &edge.max_reach)
    }

    pub(crate) fn declaration_selection_purpose(
        &self,
        requester: PackageKeyIdentity,
        requested: DependencyPurpose,
    ) -> DependencyPurpose {
        use semantic_vocabulary::source_selections::SelectionPurpose;
        let purpose = match requested {
            DependencyPurpose::Build => SelectionPurpose::Build,
            DependencyPurpose::Product => SelectionPurpose::Product,
        }
        .for_declaring_package(Some(self.root()), requester);
        match purpose {
            SelectionPurpose::Build => DependencyPurpose::Build,
            SelectionPurpose::Product => DependencyPurpose::Product,
        }
    }

    /// A Build uses its own Build edges. Imported source always uses its supplier's Product edges.
    pub fn declaration_scope(&self, purpose: DependencyPurpose) -> PackageDeclarationScope {
        let packages = &self.source.packages;
        let edges = packages.iter().flat_map(|(&requester, record)| {
            let dependencies = match self.declaration_selection_purpose(requester, purpose) {
                DependencyPurpose::Build => &record.build_dependencies,
                DependencyPurpose::Product => &record.dependencies,
            };
            dependencies
                .values()
                .map(move |edge| (requester, edge.target))
        });
        PackageDeclarationScope::from_direct_dependencies(packages.keys(), edges)
            .with_package_names(
                packages
                    .iter()
                    .map(|(&id, record)| (id, record.canonical_name.clone()))
                    .collect(),
            )
    }
    pub fn direct_dependencies(
        &self,
        purpose: DependencyPurpose,
    ) -> impl Iterator<Item = (&str, PackageKeyIdentity)> {
        self.source
            .packages
            .get(&self.source.root)
            .into_iter()
            .flat_map(move |root| {
                let dependencies = match purpose {
                    DependencyPurpose::Product => &root.dependencies,
                    DependencyPurpose::Build => &root.build_dependencies,
                };
                dependencies
                    .iter()
                    .map(|(alias, target)| (alias.as_str(), target.target))
            })
    }

    pub fn dependencies(
        &self,
    ) -> impl Iterator<Item = (PackageKeyIdentity, &str, PackageKeyIdentity)> {
        self.source.packages.iter().flat_map(|(requester, record)| {
            record
                .dependencies
                .iter()
                .map(|(alias, target)| (*requester, alias.as_str(), target.target))
        })
    }

    pub(crate) fn build_dependencies(
        &self,
    ) -> impl Iterator<Item = (PackageKeyIdentity, &str, PackageKeyIdentity)> {
        self.source.packages.iter().flat_map(|(requester, record)| {
            record
                .build_dependencies
                .iter()
                .map(|(alias, target)| (*requester, alias.as_str(), target.target))
        })
    }

    pub fn dependency_closure(&self) -> PackageDependencyClosure {
        self.dependency_closure_for(self.source.root)
    }

    fn reachable_product_indices(
        &self,
        root: PackageKeyIdentity,
    ) -> (
        Vec<PackageKeyIdentity>,
        Vec<&PackageCompilationSourceRecord>,
        Vec<bool>,
    ) {
        let package_count = self.source.packages.len();
        let mut identities = Vec::with_capacity(package_count);
        let mut records = Vec::with_capacity(package_count);
        for (&identity, record) in &self.source.packages {
            identities.push(identity);
            records.push(record);
        }
        let mut visited = vec![false; package_count];
        if let Ok(root_index) = identities.binary_search(&root) {
            visited[root_index] = true;
            let mut pending = vec![root_index];
            while let Some(package_index) = pending.pop() {
                for edge in records[package_index].dependencies.values() {
                    if let Ok(target_index) = identities.binary_search(&edge.target)
                        && !visited[target_index]
                    {
                        visited[target_index] = true;
                        pending.push(target_index);
                    }
                }
            }
        }
        (identities, records, visited)
    }

    pub(super) fn product_dependencies_of(
        &self,
        root: PackageKeyIdentity,
    ) -> Vec<PackageKeyIdentity> {
        let (identities, _, visited) = self.reachable_product_indices(root);
        let reachable: Vec<PackageKeyIdentity> = identities
            .into_iter()
            .zip(visited)
            .filter_map(|(identity, is_visited)| is_visited.then_some(identity))
            .collect();
        if reachable.is_empty() {
            vec![root]
        } else {
            reachable
        }
    }

    #[doc(hidden)]
    pub(crate) fn dependency_closure_for(
        &self,
        root: PackageKeyIdentity,
    ) -> PackageDependencyClosure {
        let (identities, records, visited) = self.reachable_product_indices(root);
        let mut packages = Vec::new();
        let mut dependencies = Vec::new();
        for package_index in 0..identities.len() {
            if !visited[package_index] {
                continue;
            }
            let requester = identities[package_index];
            packages.push(requester);
            for (alias, edge) in &records[package_index].dependencies {
                if identities
                    .binary_search(&edge.target)
                    .is_ok_and(|target_index| visited[target_index])
                {
                    dependencies.push(
                        PackageDependencyBinding::for_purpose(
                            requester,
                            alias,
                            edge.target,
                            DependencyPurpose::Product,
                        )
                        .with_max_reach(edge.max_reach.clone()),
                    );
                }
            }
        }
        PackageDependencyClosure {
            root,
            root_role: if root == self.source.root {
                self.source.root_role
            } else {
                BuildDeclarationKind::Package
            },
            packages,
            dependencies,
        }
    }

    #[doc(hidden)]
    pub fn dependency_target_for_purpose(
        &self,
        requester: PackageKeyIdentity,
        purpose: DependencyPurpose,
        alias: &str,
    ) -> Option<PackageKeyIdentity> {
        let record = self.source.packages.get(&requester)?;
        match purpose {
            DependencyPurpose::Product => record.dependencies.get(alias),
            DependencyPurpose::Build => record.build_dependencies.get(alias),
        }
        .map(|edge| edge.target)
    }
}

pub(super) fn dependency_cycle(
    packages: &BTreeMap<PackageKeyIdentity, PackageCompilationSourceRecord>,
) -> Option<Vec<PackageKeyIdentity>> {
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    enum Visit {
        Unvisited,
        Active,
        Complete,
    }

    fn visit(
        package_index: usize,
        identities: &[PackageKeyIdentity],
        records: &[&PackageCompilationSourceRecord],
        states: &mut [Visit],
        stack: &mut Vec<PackageKeyIdentity>,
    ) -> Option<Vec<PackageKeyIdentity>> {
        match states[package_index] {
            Visit::Complete => return None,
            Visit::Active => {
                let identity = identities[package_index];
                let start_index = stack.iter().position(|entry| *entry == identity)?;
                let mut cycle = stack[start_index..].to_vec();
                cycle.push(identity);
                return Some(cycle);
            }
            Visit::Unvisited => {}
        }

        states[package_index] = Visit::Active;
        stack.push(identities[package_index]);
        let record = records[package_index];
        for target in record
            .dependencies
            .values()
            .chain(record.build_dependencies.values())
            .map(|edge| edge.target)
        {
            if let Ok(target_index) = identities.binary_search(&target)
                && let Some(cycle) = visit(target_index, identities, records, states, stack)
            {
                return Some(cycle);
            }
        }
        stack.pop();
        states[package_index] = Visit::Complete;
        None
    }

    let mut identities = Vec::with_capacity(packages.len());
    let mut records = Vec::with_capacity(packages.len());
    for (&identity, record) in packages {
        identities.push(identity);
        records.push(record);
    }
    let mut states = vec![Visit::Unvisited; identities.len()];
    let mut stack = Vec::with_capacity(identities.len());
    for package_index in 0..identities.len() {
        if let Some(cycle) = visit(
            package_index,
            &identities,
            &records,
            &mut states,
            &mut stack,
        ) {
            return Some(cycle);
        }
    }
    None
}

#[cfg(test)]
mod selection_authority_tests {
    use super::*;
    use crate::PackageSourceBinding;

    #[test]
    fn sealed_product_authority_retains_direct_edges_only() {
        let identity = |byte| PackageKeyIdentity::from_digest([byte; 32]).unwrap();
        let [root, dependency, transitive, absent] = [1, 2, 3, 4].map(identity);
        let graph = PackageDependencyClosure::from_canonical_parts(
            root,
            BuildDeclarationKind::Application,
            vec![root, dependency, transitive],
            vec![
                PackageDependencyBinding::for_purpose(
                    root,
                    "dependency",
                    dependency,
                    DependencyPurpose::Product,
                ),
                PackageDependencyBinding::for_purpose(
                    dependency,
                    "transitive",
                    transitive,
                    DependencyPurpose::Product,
                ),
            ],
        )
        .expect("canonical Product closure");
        let captured = graph.declaration_permissions();
        assert!(captured.allows_declaration_selection(root, root));
        assert!(captured.allows_declaration_selection(root, dependency));
        assert!(captured.allows_declaration_selection(dependency, transitive));
        assert!(!captured.allows_declaration_selection(root, transitive));
        assert!(!captured.allows_declaration_selection(absent, absent));
        assert!(!captured.allows_declaration_selection(root, absent));
    }

    #[test]
    fn canonical_closure_csr_validates_dags_and_refuses_invalid_graphs() {
        let identity = |byte| PackageKeyIdentity::from_digest([byte; 32]).unwrap();
        let [p1, p2, p3, p4] = [1, 2, 3, 4].map(identity);
        let edge = |req, alias, tgt, purpose| {
            PackageDependencyBinding::for_purpose(req, alias, tgt, purpose)
        };

        // Valid diamond DAG with parallel aliases (p1 -> p2 under two aliases).
        let diamond = PackageDependencyClosure::from_canonical_parts(
            p1,
            BuildDeclarationKind::Application,
            vec![p1, p2, p3, p4],
            vec![
                edge(p1, "dep_a", p2, DependencyPurpose::Product),
                edge(p1, "dep_a_alt", p2, DependencyPurpose::Product),
                edge(p1, "dep_b", p3, DependencyPurpose::Product),
                edge(p2, "leaf", p4, DependencyPurpose::Product),
                edge(p3, "leaf", p4, DependencyPurpose::Product),
            ],
        );
        assert!(diamond.is_ok());

        // Workspace root refused.
        assert!(
            PackageDependencyClosure::from_canonical_parts(
                p1,
                BuildDeclarationKind::Workspace,
                vec![p1],
                vec![],
            )
            .is_err()
        );
        // Unsorted packages refused.
        assert!(
            PackageDependencyClosure::from_canonical_parts(
                p1,
                BuildDeclarationKind::Package,
                vec![p2, p1],
                vec![],
            )
            .is_err()
        );
        // Missing root refused.
        assert!(
            PackageDependencyClosure::from_canonical_parts(
                p1,
                BuildDeclarationKind::Package,
                vec![p2, p3],
                vec![],
            )
            .is_err()
        );
        // Unreachable package refused.
        assert_eq!(
            PackageDependencyClosure::from_canonical_parts(
                p1,
                BuildDeclarationKind::Package,
                vec![p1, p2, p3],
                vec![edge(p1, "dep_a", p2, DependencyPurpose::Product)],
            ),
            Err("package dependency closure contains an unreachable package")
        );
        // Cycle refused.
        assert_eq!(
            PackageDependencyClosure::from_canonical_parts(
                p1,
                BuildDeclarationKind::Package,
                vec![p1, p2],
                vec![
                    edge(p1, "dep_a", p2, DependencyPurpose::Product),
                    edge(p2, "back", p1, DependencyPurpose::Product),
                ],
            ),
            Err("package dependency closure contains a cycle")
        );
    }

    #[test]
    fn source_purposes_keep_root_build_and_dependency_product_edges_separate() {
        let directory = platform_custody::temporary_directory::TemporaryDirectory::create(
            "purpose-declaration-authority",
            false,
        )
        .expect("temporary package roots");
        let identity = |byte| PackageKeyIdentity::from_digest([byte; 32]).unwrap();
        let root = identity(1);
        let helper = identity(2);
        let product = identity(3);
        let helper_dependency = identity(4);
        let packages = [
            (root, "root"),
            (helper, "helper"),
            (product, "product"),
            (helper_dependency, "helper_dependency"),
        ]
        .into_iter()
        .map(|(owner, name)| {
            let path = directory.path().join(name);
            std::fs::create_dir(&path).expect("package source root");
            PackageSourceBinding::new(owner, name, path)
        })
        .collect();
        let inputs = PackageCompilationInputs::new(
            root,
            BuildDeclarationKind::Application,
            packages,
            vec![
                PackageDependencyBinding::for_purpose(
                    root,
                    "service",
                    helper,
                    DependencyPurpose::Build,
                ),
                PackageDependencyBinding::for_purpose(
                    root,
                    "service",
                    product,
                    DependencyPurpose::Product,
                ),
                PackageDependencyBinding::for_purpose(
                    helper,
                    "helper_dependency",
                    helper_dependency,
                    DependencyPurpose::Product,
                ),
            ],
        )
        .expect("closed purpose-specific package graph");
        let build = inputs.declaration_scope(DependencyPurpose::Build);
        let selected_product = inputs.declaration_scope(DependencyPurpose::Product);
        assert_eq!(
            inputs.dependency_target_for_purpose(root, DependencyPurpose::Build, "service"),
            Some(helper)
        );
        assert_eq!(
            inputs.dependency_target_for_purpose(root, DependencyPurpose::Product, "service"),
            Some(product)
        );
        assert!(build.allows_declaration_selection(root, helper));
        assert!(!build.allows_declaration_selection(root, product));
        assert!(selected_product.allows_declaration_selection(root, product));
        assert!(!selected_product.allows_declaration_selection(root, helper));
        assert!(build.allows_declaration_selection(helper, helper_dependency));
        assert!(!build.allows_declaration_selection(helper, product));
        assert!(!build.allows_declaration_selection(identity(5), identity(5)));
    }

    #[test]
    fn component_selections_follow_the_supplying_products_own_dependencies() {
        let directory = platform_custody::temporary_directory::TemporaryDirectory::create(
            "component-supplier-graph",
            false,
        )
        .unwrap();
        let [root, component, leaf, sibling, helper] =
            [1, 2, 3, 4, 5].map(|byte| PackageKeyIdentity::from_digest([byte; 32]).unwrap());
        let packages = [
            (root, "root"),
            (component, "component"),
            (leaf, "leaf"),
            (sibling, "sibling"),
            (helper, "helper"),
        ]
        .map(|(identity, name)| {
            let path = directory.path().join(name);
            std::fs::create_dir(&path).unwrap();
            PackageSourceBinding::new(identity, name, path)
        });
        let edges = [
            (root, "component", component, DependencyPurpose::Product),
            (root, "sibling", sibling, DependencyPurpose::Product),
            (component, "leaf", leaf, DependencyPurpose::Product),
            (root, "helper", helper, DependencyPurpose::Build),
        ]
        .map(|(from, name, to, purpose)| {
            PackageDependencyBinding::for_purpose(from, name, to, purpose)
        });
        let inputs = PackageCompilationInputs::new(
            root,
            BuildDeclarationKind::Application,
            packages.into(),
            edges.into(),
        )
        .unwrap();
        let description = |supplier| {
            crate::IndependentComponentDescription::new(
                component,
                terminal_psi::TerminalPsiIdentity {
                    vocabulary_marker: terminal_psi::VocabularyMarker::CURRENT,
                    program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([7; 32]),
                },
                [supplier].into(),
                Vec::new(),
            )
        };
        assert!(
            inputs
                .clone()
                .with_independent_component_descriptions(vec![description(leaf)])
                .is_ok()
        );
        for supplier in [component, sibling, helper, root] {
            assert_eq!(
                inputs
                    .clone()
                    .with_independent_component_descriptions(vec![description(supplier)]),
                Err(vec![
                    crate::PackageCompilationInputError::ForeignComponentSupplier {
                        package: component,
                        supplier,
                    }
                ])
            );
        }
    }

    #[test]
    fn dependency_closure_and_service_edges_follow_reachable_graph_only() {
        let directory = platform_custody::temporary_directory::TemporaryDirectory::create(
            "closure-and-service-edges",
            false,
        )
        .unwrap();
        let [root, component, leaf, sibling, helper] =
            [1, 2, 3, 4, 5].map(|byte| PackageKeyIdentity::from_digest([byte; 32]).unwrap());
        let packages = [
            (root, "root"),
            (component, "component"),
            (leaf, "leaf"),
            (sibling, "sibling"),
            (helper, "helper"),
        ]
        .map(|(identity, name)| {
            let path = directory.path().join(name);
            std::fs::create_dir(&path).unwrap();
            PackageSourceBinding::new(identity, name, path)
        });
        let edges = [
            (root, "component", component, DependencyPurpose::Product),
            (root, "sibling", sibling, DependencyPurpose::Product),
            (component, "leaf", leaf, DependencyPurpose::Product),
            (root, "helper", helper, DependencyPurpose::Build),
            (helper, "leaf", leaf, DependencyPurpose::Product),
        ]
        .map(|(from, name, to, purpose)| {
            PackageDependencyBinding::for_purpose(from, name, to, purpose)
        });
        let inputs = PackageCompilationInputs::new(
            root,
            BuildDeclarationKind::Application,
            packages.into(),
            edges.into(),
        )
        .unwrap();

        let component_closure = inputs.dependency_closure_for(component);
        assert_eq!(component_closure.packages(), &[component, leaf]);
        assert_eq!(
            component_closure
                .dependencies()
                .iter()
                .map(|edge| (edge.requester(), edge.alias(), edge.target()))
                .collect::<Vec<_>>(),
            vec![(component, "leaf", leaf)]
        );

        let root_closure = inputs.dependency_closure();
        assert_eq!(root_closure.packages(), &[root, component, leaf, sibling]);
        assert_eq!(
            root_closure
                .dependencies()
                .iter()
                .map(|edge| (edge.requester(), edge.alias(), edge.target()))
                .collect::<Vec<_>>(),
            vec![
                (root, "component", component),
                (root, "sibling", sibling),
                (component, "leaf", leaf),
            ]
        );

        let build_edges: Vec<_> = inputs
            .execution_service_edges(DependencyPurpose::Build)
            .into_iter()
            .map(|edge| (edge.requester, edge.alias, edge.package))
            .collect();
        assert_eq!(
            build_edges,
            vec![
                (Some(root), "helper".to_owned(), helper),
                (Some(helper), "leaf".to_owned(), leaf),
            ]
        );
        assert_eq!(inputs.identity_digest(), inputs.clone().identity_digest());
    }
}
