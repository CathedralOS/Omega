// Inventories a package's captured `.omg` units to discover unimported
// operator-family homes and caches each standalone parse so first admission can
// relocate its syntax in place under the admitted `SourceId` without re-parsing.

use super::frontier::RegisteredPackageRoot;
use build_consent::source_acquisition::capture::SourceFileSystem;
use diagnostics::Diagnostic;
use source_admission::LoadedSource;
use source_compiler::RetainedSourceParse;
use source_compiler::{CompilationSources, CompileTimings};
use source_provenance::DependencyScope;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use worker_budget::prelude::*;

#[derive(Clone, Debug, PartialEq, Eq, record_storage::Record)]
pub(crate) struct LogicalSourceInventory {
    filesystem: SourceFileSystem, // Capture snapshot this inventory was parsed from; triggers refresh if it changes.
    excluded_paths: Vec<PathBuf>, // Sorted unique nested package roots and Build-selected files omitted from Product discovery.
    units: Vec<LogicalSourceUnit>, // Capture-ordered units for deterministic operator-home selection.
    by_path: Vec<u32>, // Indices into `units`, sorted by path, for O(log n) cached-parse lookup.
}

#[derive(Clone, Debug, PartialEq, Eq, record_storage::Record)]
struct LogicalSourceUnit {
    path: PathBuf,
    declares_operator_family: bool,
    syntax: Option<Arc<RetainedSourceParse>>, // Private-coordinate parse, moved out on first admission so `ParsedUnit::into_coordinates` relocates in place.
}

pub(crate) trait LogicalSourceDiscovery {
    #[cfg(test)]
    fn operator_family_sources(
        &mut self,
        root: &Path,
        source: &Path,
        filesystem: &SourceFileSystem,
        excluded_paths: &[PathBuf],
        catalogue: &mut CompilationSources,
    ) -> Result<Vec<PathBuf>, Vec<Diagnostic>> {
        self.operator_family_sources_for_owner(
            None,
            root,
            source,
            filesystem,
            excluded_paths,
            None,
            catalogue,
        )
        .map(Option::unwrap_or_default)
    }

    fn operator_family_sources_for_owner(
        &mut self,
        owner_index: Option<usize>,
        root: &Path,
        source: &Path,
        filesystem: &SourceFileSystem,
        excluded_paths: &[PathBuf],
        shared: Option<&crate::source_assembly::SharedLogicalInventories>,
        catalogue: &mut CompilationSources,
    ) -> Result<Option<Vec<PathBuf>>, Vec<Diagnostic>>;
}

impl LogicalSourceDiscovery for Vec<RegisteredPackageRoot> {
    fn operator_family_sources_for_owner(
        &mut self,
        owner_index: Option<usize>,
        root: &Path,
        source: &Path,
        filesystem: &SourceFileSystem,
        excluded_paths: &[PathBuf],
        shared: Option<&crate::source_assembly::SharedLogicalInventories>,
        catalogue: &mut CompilationSources,
    ) -> Result<Option<Vec<PathBuf>>, Vec<Diagnostic>> {
        // A Product may select one of its own Build files; include the same
        // operator homes as any other admitted Product unit.
        let selected_build = match owner_index {
            Some(index) => self[index].contains_build_file(source),
            None => self
                .iter()
                .any(|owner| owner.root == root && owner.contains_build_file(source)),
        };
        let inventory = owner_inventory_at(
            self,
            owner_index,
            root,
            filesystem,
            excluded_paths,
            shared,
            catalogue,
        )?;
        if !selected_build && !inventory.contains_path(source) {
            // An excluded file cannot discharge the next unit's discovery.
            return Ok(None);
        }
        Ok(Some(
            inventory
                .units
                .iter()
                // Closed operator families span their owning package even when
                // unimported. Queue those units without exposing namespaces;
                // resolution handles home and duplicate checks.
                .filter(|unit| unit.declares_operator_family)
                .map(|unit| unit.path.clone())
                .collect(),
        ))
    }
}

pub(super) fn owner_inventory<'a>(
    owners: &'a mut Vec<RegisteredPackageRoot>,
    root: &Path,
    filesystem: &SourceFileSystem,
    excluded_paths: &[PathBuf],
    shared: Option<&crate::source_assembly::SharedLogicalInventories>,
    catalogue: &mut CompilationSources,
) -> Result<&'a LogicalSourceInventory, Vec<Diagnostic>> {
    owner_inventory_at(
        owners,
        None,
        root,
        filesystem,
        excluded_paths,
        shared,
        catalogue,
    )
}

fn owner_inventory_at<'a>(
    owners: &'a mut Vec<RegisteredPackageRoot>,
    owner_index: Option<usize>,
    root: &Path,
    filesystem: &SourceFileSystem,
    excluded_paths: &[PathBuf],
    shared: Option<&crate::source_assembly::SharedLogicalInventories>,
    catalogue: &mut CompilationSources,
) -> Result<&'a LogicalSourceInventory, Vec<Diagnostic>> {
    let owner = match owner_index {
        Some(index) => &mut owners[index],
        None => RegisteredPackageRoot::for_root(owners, root),
    };
    if excluded_paths.is_empty()
        && owner.build_files.is_empty()
        && owner.logical_inventory.as_ref().is_some_and(|inventory| {
            inventory.filesystem == *filesystem && inventory.excluded_paths.is_empty()
        })
    {
        return Ok(owner
            .logical_inventory
            .as_ref()
            .expect("owner inventory was retained"));
    }
    let mut combined_excluded = Vec::with_capacity(excluded_paths.len() + owner.build_files.len());
    combined_excluded.extend(excluded_paths.iter().cloned());
    combined_excluded.extend(owner.build_files.iter().cloned());
    if combined_excluded.len() > 1 {
        if !combined_excluded.is_sorted() {
            combined_excluded.sort();
        }
        // Ancestors sort before their descendants. Keep the outermost
        // boundary so a single predecessor lookup answers membership.
        combined_excluded.dedup_by(|path, previous| path.starts_with(previous));
    }
    if owner.logical_inventory.as_ref().is_none_or(|inventory| {
        inventory.filesystem != *filesystem || inventory.excluded_paths != combined_excluded
    }) {
        let exclusive_mount = shared
            .and_then(|_| {
                filesystem
                    .exclusive_captured_mount_excluding(root, &combined_excluded)
                    .ok()
            })
            .flatten();
        if let (Some(shared), Some((mount_root, tree))) = (shared, exclusive_mount.as_ref()) {
            let shared_hit = {
                let entries = shared.read().unwrap_or_else(|error| error.into_inner());
                let start = entries.partition_point(|entry| entry.root.as_path() < root);
                entries[start..]
                    .iter()
                    .take_while(|entry| entry.root == root)
                    .find(|entry| {
                        entry.mount_root == *mount_root
                            && (Arc::ptr_eq(&entry.tree, tree) || entry.tree == *tree)
                    })
                    .map(|entry| {
                        (
                            Arc::clone(&entry.boundaries),
                            Arc::clone(&entry.units),
                            Arc::clone(&entry.by_path),
                        )
                    })
            };
            if let Some((boundaries, units, by_path)) = &shared_hit
                && can_filter_base_inventory(root, boundaries, &combined_excluded)
            {
                owner.logical_inventory = Some(filter_shared_inventory(
                    filesystem,
                    combined_excluded,
                    units,
                    by_path,
                ));
                return Ok(owner
                    .logical_inventory
                    .as_ref()
                    .expect("owner inventory was retained"));
            }
            if shared_hit.is_none()
                && let Ok(base_filesystem) =
                    SourceFileSystem::from_captures(vec![(mount_root.clone(), Arc::clone(tree))])
                && let Ok((base_parsed, base_boundaries)) =
                    LogicalSourceInventory::parse_with_boundaries(
                        root,
                        &base_filesystem,
                        &[],
                        catalogue,
                    )
            {
                let shared_units: Arc<[crate::source_assembly::SharedLogicalInventoryUnit]> =
                    base_parsed
                        .units
                        .iter()
                        .filter_map(|unit| {
                            unit.syntax.as_ref().map(|syntax| {
                                crate::source_assembly::SharedLogicalInventoryUnit {
                                    path: unit.path.clone(),
                                    declares_operator_family: unit.declares_operator_family,
                                    syntax: Arc::clone(syntax),
                                }
                            })
                        })
                        .collect();
                if shared_units.len() == base_parsed.units.len() {
                    let boundaries_arc: Arc<[PathBuf]> = Arc::from(base_boundaries);
                    let by_path_arc: Arc<[u32]> = Arc::from(base_parsed.by_path.as_slice());
                    {
                        let mut entries = shared.write().unwrap_or_else(|error| error.into_inner());
                        let start = entries.partition_point(|entry| entry.root.as_path() < root);
                        let already_present = entries[start..]
                            .iter()
                            .take_while(|entry| entry.root == root)
                            .any(|entry| {
                                entry.mount_root == *mount_root
                                    && (Arc::ptr_eq(&entry.tree, tree) || entry.tree == *tree)
                            });
                        if !already_present {
                            entries.insert(
                                start,
                                crate::source_assembly::SharedLogicalInventoryRecord {
                                    root: root.to_path_buf(),
                                    mount_root: mount_root.clone(),
                                    tree: Arc::clone(tree),
                                    boundaries: Arc::clone(&boundaries_arc),
                                    units: Arc::clone(&shared_units),
                                    by_path: Arc::clone(&by_path_arc),
                                },
                            );
                        }
                    }
                    if can_filter_base_inventory(root, &boundaries_arc, &combined_excluded) {
                        owner.logical_inventory = Some(filter_shared_inventory(
                            filesystem,
                            combined_excluded,
                            &shared_units,
                            &by_path_arc,
                        ));
                        return Ok(owner
                            .logical_inventory
                            .as_ref()
                            .expect("owner inventory was retained"));
                    }
                }
            }
        }
        let parsed =
            LogicalSourceInventory::parse(root, filesystem, &combined_excluded, catalogue)?;
        owner.logical_inventory = Some(parsed);
    }
    Ok(owner
        .logical_inventory
        .as_ref()
        .expect("owner inventory was retained"))
}

/// Sorted, disjoint subtrees occupy contiguous ranges in component order.
fn excluded_by(roots: &[PathBuf], path: &Path) -> bool {
    let end = roots.partition_point(|root| root.as_path() <= path);
    roots[..end]
        .last()
        .is_some_and(|root| path.starts_with(root))
}

/// Base inventories exclude every discovered nested `build.omg` subpackage
/// directory. Filtering a base inventory by `excluded_paths` is exact unless
/// `excluded_paths` excludes a nested `sub/build.omg` file without excluding
/// its owning `sub/` directory (which can only happen for a non-root Build
/// entry file inside a subdirectory).
fn can_filter_base_inventory(
    root: &Path,
    boundaries: &[PathBuf],
    excluded_paths: &[PathBuf],
) -> bool {
    if excluded_paths.is_empty() || boundaries.is_empty() {
        return true;
    }
    for boundary in boundaries {
        if boundary == root {
            continue;
        }
        if !excluded_by(excluded_paths, boundary)
            && excluded_by(
                excluded_paths,
                &boundary.join(crate::build_declarations::BUILD_FILE_NAME),
            )
        {
            return false;
        }
    }
    true
}

fn filter_shared_inventory(
    filesystem: &SourceFileSystem,
    excluded_paths: Vec<PathBuf>,
    shared_units: &[crate::source_assembly::SharedLogicalInventoryUnit],
    shared_by_path: &[u32],
) -> LogicalSourceInventory {
    if excluded_paths.is_empty() {
        return LogicalSourceInventory {
            filesystem: filesystem.clone(),
            excluded_paths,
            units: shared_units
                .iter()
                .map(|unit| LogicalSourceUnit {
                    path: unit.path.clone(),
                    declares_operator_family: unit.declares_operator_family,
                    syntax: Some(Arc::clone(&unit.syntax)),
                })
                .collect(),
            by_path: shared_by_path.to_vec(),
        };
    }
    let mut old_to_new: Vec<Option<u32>> = vec![None; shared_units.len()];
    let mut units = Vec::with_capacity(shared_units.len());
    for (old_index, unit) in shared_units.iter().enumerate() {
        if excluded_by(&excluded_paths, &unit.path) {
            continue;
        }
        let new_index = units.len() as u32;
        old_to_new[old_index] = Some(new_index);
        units.push(LogicalSourceUnit {
            path: unit.path.clone(),
            declares_operator_family: unit.declares_operator_family,
            syntax: Some(Arc::clone(&unit.syntax)),
        });
    }
    let mut by_path = Vec::with_capacity(units.len());
    for &old_index in shared_by_path {
        if let Some(new_index) = old_to_new[old_index as usize] {
            by_path.push(new_index);
        }
    }
    LogicalSourceInventory {
        filesystem: filesystem.clone(),
        excluded_paths,
        units,
        by_path,
    }
}

impl LogicalSourceInventory {
    pub(super) fn subject_paths(&self) -> impl Iterator<Item = PathBuf> + '_ {
        self.units.iter().map(|unit| unit.path.clone())
    }

    fn parse(
        root: &Path,
        filesystem: &SourceFileSystem,
        excluded_paths: &[PathBuf],
        catalogue: &mut CompilationSources,
    ) -> Result<Self, Vec<Diagnostic>> {
        Self::parse_with_boundaries(root, filesystem, excluded_paths, catalogue)
            .map(|(inventory, _)| inventory)
    }

    fn parse_with_boundaries(
        root: &Path,
        filesystem: &SourceFileSystem,
        excluded_paths: &[PathBuf],
        catalogue: &mut CompilationSources,
    ) -> Result<(Self, Vec<PathBuf>), Vec<Diagnostic>> {
        let inventory = filesystem.captured_files(root).map_err(|error| {
            vec![
                Diagnostic::error(format!(
                    "cannot discover logical modules in {}: {error}",
                    root.display()
                ))
                .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
            ]
        })?;
        // Registered roots and the Build handoff have already established their
        // exclusions. Only the remaining captured units enter declaration indexing.
        let mut paths = inventory
            .into_iter()
            .filter(|path| {
                matches!(
                    path.extension().and_then(|extension| extension.to_str()),
                    Some("omg")
                ) && !excluded_by(excluded_paths, path)
            })
            .collect::<Vec<_>>();
        let load_one = |path: &PathBuf| {
            filesystem
                .read_to_string(path)
                .map(|source| LoadedSource {
                    path: path.clone(),
                    source,
                    scope: DependencyScope::Product,
                    ..Default::default()
                })
                .map_err(|error| {
                    Diagnostic::error(format!(
                        "cannot read captured logical source {}: {error}",
                        path.display()
                    ))
                    .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid)
                })
        };
        // An unregistered subpackage can own an entire subtree. Read its
        // default entry before considering descendants. A same-named ordinary
        // module stays in the inventory and reuses the catalogue's parsed unit.
        let mut entries: Vec<_> = paths
            .iter()
            .filter(|path| {
                path.file_name()
                    .is_some_and(|name| name == crate::build_declarations::BUILD_FILE_NAME)
            })
            .collect();
        entries.sort_unstable_by_key(|path| path.components().count());
        let mut ordinary = Vec::new();
        let mut boundaries = Vec::<PathBuf>::new();
        for path in entries {
            if excluded_by(&boundaries, path) {
                continue;
            }
            let source = load_one(path).map_err(|error| vec![error])?;
            let parsed = catalogue.parsed_units(
                std::slice::from_ref(&source),
                &mut CompileTimings::default(),
            )?;
            let [unit] = parsed.as_slice() else {
                return Err(vec![Diagnostic::error(
                    "the source catalogue lost a package entry",
                )]);
            };
            if unit.free_machines("build").next().is_some() {
                // Entries are visited shallowest first. A parent would have
                // excluded this entry already, and no child can precede it.
                let boundary = path
                    .parent()
                    .filter(|parent| *parent != root)
                    .unwrap_or(path);
                let slot = boundaries.partition_point(|root| root.as_path() < boundary);
                boundaries.insert(slot, boundary.to_owned());
            } else {
                ordinary.push(source);
            }
        }
        paths.retain(|path| !excluded_by(&boundaries, path));
        ordinary.sort_unstable_by(|left, right| left.path.cmp(&right.path));
        let load_one = |path: &PathBuf| match ordinary.binary_search_by(|unit| unit.path.cmp(path))
        {
            Ok(index) => Ok(ordinary[index].clone()),
            Err(_) => load_one(path),
        };
        // The parser owns coordinates for retained units and remaps them at adoption.
        let loaded = if paths.len() >= 16 && worker_budget::current_workers() > 1 {
            paths
                .par_iter()
                .map(load_one)
                .collect::<Result<Vec<_>, _>>()
                .map_err(|error| vec![error])?
        } else {
            paths
                .iter()
                .map(load_one)
                .collect::<Result<Vec<_>, _>>()
                .map_err(|error| vec![error])?
        };
        let parsed = catalogue.parsed_units(&loaded, &mut CompileTimings::default())?;
        let mut result = Self {
            filesystem: filesystem.clone(),
            excluded_paths: excluded_paths.to_vec(),
            units: Vec::with_capacity(parsed.len()),
            by_path: Vec::new(),
        };
        for (path, unit) in paths.into_iter().zip(parsed) {
            let declares_operator_family = unit.declares_operator_family();
            result.units.push(LogicalSourceUnit {
                path,
                declares_operator_family,
                syntax: Some(unit),
            });
        }
        let count = u32::try_from(result.units.len()).map_err(|_| {
            vec![
                Diagnostic::error(format!(
                    "{} holds more logical sources than discovery can index",
                    root.display()
                ))
                .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
            ]
        })?;
        result.by_path = (0..count).collect();
        result.by_path.sort_by(|left, right| {
            result.units[*left as usize]
                .path
                .cmp(&result.units[*right as usize].path)
        });
        Ok((result, boundaries))
    }

    fn find_path_position(&self, path: &Path) -> Option<usize> {
        lookup_sorted_by(&self.by_path, |unit| {
            self.units[*unit as usize].path.as_path().cmp(path)
        })
    }

    fn contains_path(&self, path: &Path) -> bool {
        self.find_path_position(path).is_some()
    }

    #[cfg(test)]
    fn retained(&self, path: &Path) -> Option<&Arc<RetainedSourceParse>> {
        let position = self.find_path_position(path)?;
        self.units[self.by_path[position] as usize].syntax.as_ref()
    }

    fn take_retained(&mut self, path: &Path) -> Option<Arc<RetainedSourceParse>> {
        let position = self.find_path_position(path)?;
        self.units[self.by_path[position] as usize].syntax.take()
    }
}

fn lookup_sorted_by<T>(
    slice: &[T],
    mut compare: impl FnMut(&T) -> std::cmp::Ordering,
) -> Option<usize> {
    let first = slice.first()?;
    match compare(first) {
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return None;
    }
    match compare(&slice[last_index]) {
        std::cmp::Ordering::Equal => Some(last_index),
        std::cmp::Ordering::Less => None,
        std::cmp::Ordering::Greater => (last_index > 1)
            .then(|| {
                slice[1..last_index]
                    .binary_search_by(compare)
                    .ok()
                    .map(|offset| 1 + offset)
            })
            .flatten(),
    }
}

/// Returns the cached parse for `path` if an owner's inventory holds it.
/// Callers reuse it only when bytes match (`SourceInput::append_reusing`).
#[cfg(test)]
pub(crate) fn retained_unit<'a>(
    owners: &'a [RegisteredPackageRoot],
    path: &Path,
) -> Option<&'a Arc<RetainedSourceParse>> {
    owners
        .iter()
        .filter(|owner| path.starts_with(&owner.root))
        .filter_map(|owner| owner.logical_inventory.as_ref())
        .find_map(|inventory| inventory.retained(path))
}

/// Moves the cached parse for `path` out of its owner's inventory so first
/// admission can relocate `SyntaxTrees` in place without cloning.
pub(crate) fn take_retained_unit(
    owners: &mut [RegisteredPackageRoot],
    path: &Path,
) -> Option<Arc<RetainedSourceParse>> {
    owners
        .iter_mut()
        .filter(|owner| owner.logical_inventory.is_some() && path.starts_with(&owner.root))
        .filter_map(|owner| owner.logical_inventory.as_mut())
        .find_map(|inventory| inventory.take_retained(path))
}

#[cfg(test)]
mod tests {
    use super::*;
    use build_consent::source_acquisition::capture::{CapturedSourceNode, CapturedSourceTree};
    use std::collections::BTreeMap;
    use std::sync::Arc;

    fn capture_root() -> PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR")).join("logical-test-capture")
    }

    fn captured(rows: &[(&str, &str)]) -> SourceFileSystem {
        let mut entries = BTreeMap::new();
        for (name, body) in rows {
            let path = PathBuf::from(name);
            let mut parent = path.parent();
            while let Some(directory) = parent.filter(|path| !path.as_os_str().is_empty()) {
                entries.insert(directory.to_path_buf(), CapturedSourceNode::Directory);
                parent = directory.parent();
            }
            entries.insert(
                path,
                CapturedSourceNode::File {
                    bytes: Arc::from(body.as_bytes()),
                    executable: false,
                },
            );
        }
        let mut filesystem = SourceFileSystem::default();
        filesystem
            .add_capture(
                capture_root(),
                Arc::new(CapturedSourceTree::new(entries).unwrap()),
            )
            .unwrap();
        filesystem
    }

    mod parsed_unit_table {
        use super::*;
        use source_admission::SourceOrigin;
        use source_compiler::SourcePreparation;

        const TEXT: &str = "public machine answer() -> u64 { 42u64 }";
        const CHANGED_TEXT: &str = "public machine result() -> u64 { 42u64 }";

        fn discover_dependency(
            preparation: &SourcePreparation,
            filesystem: &SourceFileSystem,
            filename: &str,
        ) -> Arc<RetainedSourceParse> {
            // Each package assembles its own source selection, even when both
            // packages depend on the same captured source.
            let mut owners = Vec::new();
            let mut catalogue = preparation.catalogue().unwrap();
            let root = capture_root();
            owner_inventory(&mut owners, &root, filesystem, &[], None, &mut catalogue)
                .unwrap()
                .retained(&root.join(filename))
                .unwrap()
                .clone()
        }

        #[test]
        fn two_packages_in_one_build_share_a_dependency_parse() {
            let invocation = SourcePreparation::default();
            let dependency = captured(&[("unit.omg", TEXT)]);
            let first = discover_dependency(&invocation, &dependency, "unit.omg");
            invocation.release_retained_frontends();
            let second = discover_dependency(&invocation.clone(), &dependency, "unit.omg");
            assert!(Arc::ptr_eq(&first, &second));
        }

        #[test]
        fn two_builds_in_one_process_parse_the_same_dependency_separately() {
            let dependency = captured(&[("unit.omg", TEXT)]);
            let first = discover_dependency(&SourcePreparation::default(), &dependency, "unit.omg");
            let second =
                discover_dependency(&SourcePreparation::default(), &dependency, "unit.omg");
            assert!(!Arc::ptr_eq(&first, &second));
        }

        #[test]
        fn changed_bytes_miss_at_the_same_path() {
            let invocation = SourcePreparation::default();
            let first =
                discover_dependency(&invocation, &captured(&[("unit.omg", TEXT)]), "unit.omg");
            let second = discover_dependency(
                &invocation,
                &captured(&[("unit.omg", CHANGED_TEXT)]),
                "unit.omg",
            );
            assert!(!Arc::ptr_eq(&first, &second));
            assert_eq!(second.free_machines("result").count(), 1);
        }

        #[test]
        fn changed_path_misses_with_identical_bytes() {
            let invocation = SourcePreparation::default();
            let first =
                discover_dependency(&invocation, &captured(&[("first.omg", TEXT)]), "first.omg");
            let second = discover_dependency(
                &invocation,
                &captured(&[("second.omg", TEXT)]),
                "second.omg",
            );
            assert!(!Arc::ptr_eq(&first, &second));
        }

        #[test]
        fn changed_parser_origin_misses_with_identical_path_and_bytes() {
            let mut catalogue = CompilationSources::default();
            let toolchain = LoadedSource {
                path: capture_root().join("unit.omg"),
                source: Arc::from(TEXT),
                origin: Some(SourceOrigin::Toolchain),
                ..Default::default()
            };
            let first = catalogue
                .toolchain_parsed_units(
                    std::slice::from_ref(&toolchain),
                    &mut CompileTimings::default(),
                )
                .unwrap()
                .pop()
                .flatten()
                .unwrap();
            let authored = LoadedSource {
                origin: Some(SourceOrigin::User),
                ..toolchain
            };
            assert!(catalogue.lookup_cached_parse(&authored).is_none());
            let second = catalogue
                .parsed_units(&[authored], &mut CompileTimings::default())
                .unwrap();
            assert!(!Arc::ptr_eq(&first, &second[0]));
        }
    }

    fn owner_with_build_file(file: &str) -> Vec<RegisteredPackageRoot> {
        let root = capture_root();
        let mut owners = Vec::new();
        RegisteredPackageRoot::for_root(&mut owners, &root).extend_build_files([root.join(file)]);
        owners
    }

    // Eligible units keep their cached parse for admission; build files and
    // paths outside the inventory are parsed by admission directly.
    #[test]
    fn discovery_retains_each_unit_parse_for_admission() {
        let filesystem = captured(&[
            ("odd.omg", "public data Record {}"),
            ("api/renamed.omg", "public machine value() -> u8 { 7 }"),
            ("prepare.omg", "not product source syntax"),
        ]);
        let mut discovery = owner_with_build_file("prepare.omg");
        discovery
            .operator_family_sources(
                &capture_root(),
                &capture_root().join("api/renamed.omg"),
                &filesystem,
                &[],
                &mut CompilationSources::default(),
            )
            .unwrap();
        let retained = retained_unit(&discovery, &capture_root().join("api/renamed.omg"))
            .expect("discovery retained the unit it parsed");
        assert_eq!(retained.free_machines("value").count(), 1);
        assert!(!retained.declares_operator_family());
        assert!(retained_unit(&discovery, &capture_root().join("odd.omg")).is_some());
        assert!(retained_unit(&discovery, &capture_root().join("prepare.omg")).is_none());
        assert!(retained_unit(&discovery, Path::new("/elsewhere/odd.omg")).is_none());
    }

    #[test]
    fn product_declaration_inventory_includes_unimported_operator_homes() {
        let filesystem = captured(&[
            ("root.omg", "machine main() {}"),
            ("units/units.omg", "public domain u32::Distance;"),
            (
                "operations/operators.omg",
                "use units/units.omg; public machine + |units|::Distance::add(left: u32 in |units|::Distance, right: u32 in |units|::Distance) -> u32 in |units|::Distance { left }",
            ),
            ("unrelated/ordinary.omg", "machine helper() {}"),
            (
                "child/foreign/foreign.omg",
                "public machine + Unknown::add(value: u32) {}",
            ),
            ("prepare.omg", "not Product syntax"),
        ]);
        let root = capture_root();
        let mut owners = owner_with_build_file("prepare.omg");
        let excluded = [root.join("child")];
        for selected in ["units/units.omg", "prepare.omg"] {
            assert_eq!(
                owners
                    .operator_family_sources(
                        &root,
                        &root.join(selected),
                        &filesystem,
                        &excluded,
                        &mut CompilationSources::default(),
                    )
                    .unwrap(),
                ["operations/operators.omg"].map(|path| root.join(path)),
                "each admitted Product unit acquires its package's operator declarations",
            );
        }
        assert_eq!(owners.len(), 1, "reuse the actual owner's cached inventory");
    }

    #[test]
    fn operator_homes_enter_the_queue_once_per_product_traversal() {
        use crate::source_imports::SourceStorage;
        use DependencyScope::{Build, Product};

        let root = capture_root();
        let mut storage = SourceStorage::for_compilation(root.clone(), root.join("core"));
        storage.filesystem = captured(&[
            ("unit.omg", "public domain u32::Distance;"),
            ("other.omg", "machine other() {}"),
            (
                "operators.omg",
                "public machine + Distance::add(left: u32, right: u32) -> u32 { left }",
            ),
        ]);
        let mut catalogue = CompilationSources::default();
        let mut visit = |name: &str, scope, expanded: &mut Vec<PathBuf>| {
            storage
                .operator_family_sources_for_frontier(
                    &[(root.join(name), scope)],
                    expanded,
                    &mut catalogue,
                )
                .unwrap()
        };
        let mut expanded = Vec::new();
        assert!(visit("unit.omg", Build, &mut expanded).is_empty());
        assert!(visit("outside.omg", Product, &mut expanded).is_empty());
        let homes = [(root.join("operators.omg"), Product)];
        assert_eq!(visit("unit.omg", Product, &mut expanded), homes);
        assert!(visit("other.omg", Product, &mut expanded).is_empty());
        assert_eq!(visit("other.omg", Product, &mut Vec::new()), homes);
    }

    #[test]
    fn exclusions_cover_descendants_but_preserve_similarly_named_siblings() {
        let root = capture_root();
        let filesystem = captured(&[
            ("child/deeper/invalid.omg", "not valid"),
            ("child/later.omg", "not valid"),
            ("child_sibling/owned.omg", "public data Owned {}"),
            ("second/invalid.omg", "not valid"),
        ]);
        let mut owners = Vec::new();
        let excluded = ["second", "child/deeper", "child"].map(|name| root.join(name));
        let inventory = owner_inventory(
            &mut owners,
            &root,
            &filesystem,
            &excluded,
            None,
            &mut CompilationSources::default(),
        )
        .unwrap();
        assert_eq!(
            inventory.subject_paths().collect::<Vec<_>>(),
            [root.join("child_sibling/owned.omg")]
        );
    }

    #[test]
    fn owner_inventory_refreshes_when_capture_or_exclusions_change() {
        let first = captured(&[("one.omg", "public data One {}")]);
        let second = captured(&[
            ("hidden/one.omg", "public data One {}"),
            ("two.omg", "public data Two {}"),
            ("child/three.omg", "public data Three {}"),
        ]);
        let root = &capture_root();
        let mut owners = Vec::<RegisteredPackageRoot>::new();
        let child_excluded = [root.join("child")];
        for (filesystem, excluded, present, absent) in [
            (&first, &[][..], "one.omg", "two.omg"),
            (&second, &[][..], "child/three.omg", "one.omg"),
            (&second, &child_excluded[..], "two.omg", "child/three.omg"),
            (&second, &[][..], "child/three.omg", "one.omg"),
        ] {
            let inventory = owner_inventory(
                &mut owners,
                root,
                filesystem,
                excluded,
                None,
                &mut CompilationSources::default(),
            )
            .unwrap();
            assert!(inventory.retained(&root.join(present)).is_some());
            assert!(inventory.retained(&root.join(absent)).is_none());
        }
        assert_eq!(
            owners.len(),
            1,
            "capture refresh retains its existing owner row"
        );
    }

    #[test]
    fn shared_logical_inventories_reuse_across_distinct_sibling_filesystems() {
        let root = capture_root();
        let sibling_a = Path::new(env!("CARGO_MANIFEST_DIR")).join("logical-test-sibling-a");
        let sibling_b = Path::new(env!("CARGO_MANIFEST_DIR")).join("logical-test-sibling-b");
        let tree_entries = BTreeMap::from([(
            PathBuf::from("unit.omg"),
            CapturedSourceNode::File {
                bytes: Arc::from(b"public machine answer() -> u64 { 42u64 }".as_slice()),
                executable: false,
            },
        )]);
        let shared_tree = Arc::new(CapturedSourceTree::new(tree_entries).unwrap());
        let empty_tree = Arc::new(CapturedSourceTree::new(BTreeMap::new()).unwrap());

        let mut fs_a = SourceFileSystem::default();
        fs_a.add_capture(root.clone(), Arc::clone(&shared_tree))
            .unwrap();
        fs_a.add_capture(sibling_a, Arc::clone(&empty_tree))
            .unwrap();

        let mut fs_b = SourceFileSystem::default();
        fs_b.add_capture(root.clone(), Arc::clone(&shared_tree))
            .unwrap();
        fs_b.add_capture(sibling_b, empty_tree).unwrap();

        let shared = crate::source_assembly::SharedLogicalInventories::default();
        let mut catalogue = CompilationSources::default();
        let mut owners_a = Vec::new();
        let first = owner_inventory(
            &mut owners_a,
            &root,
            &fs_a,
            &[],
            Some(&shared),
            &mut catalogue,
        )
        .unwrap()
        .retained(&root.join("unit.omg"))
        .unwrap()
        .clone();

        // A second package with a distinct sibling mount still shares the exact inventory entry.
        let mut owners_b = Vec::new();
        let second = owner_inventory(
            &mut owners_b,
            &root,
            &fs_b,
            &[],
            Some(&shared),
            &mut CompilationSources::default(),
        )
        .unwrap()
        .retained(&root.join("unit.omg"))
        .unwrap()
        .clone();
        assert!(Arc::ptr_eq(&first, &second));
    }

    #[test]
    fn owned_inventory_does_not_parse_another_packages_source() {
        let filesystem = captured(&[
            ("unit.omg", "public data Record {}"),
            ("child/not-ours.omg", "deliberately invalid foreign source"),
        ]);
        let inventory = LogicalSourceInventory::parse(
            &capture_root(),
            &filesystem,
            &[capture_root().join("child")],
            &mut CompilationSources::default(),
        )
        .unwrap();
        assert!(
            inventory
                .retained(&capture_root().join("unit.omg"))
                .is_some()
        );
        assert!(
            inventory
                .retained(&capture_root().join("child/not-ours.omg"))
                .is_none()
        );
    }

    #[test]
    fn discovery_coordinates_do_not_escape_into_checked_source_ids() {
        let filesystem = captured(&[("bad.omg", "machine")]);
        let errors = LogicalSourceInventory::parse(
            &capture_root(),
            &filesystem,
            &[],
            &mut CompilationSources::default(),
        )
        .unwrap_err();
        assert!(errors.iter().all(|error| error.source_span.is_none()));
        assert!(errors.iter().any(|error| {
            error
                .message
                .starts_with(&format!("{}:1:", capture_root().join("bad.omg").display()))
        }));
    }

    #[test]
    fn missing_capture_cannot_fall_back_to_live_directory_membership() {
        let error = SourceFileSystem::default()
            .captured_files(&capture_root())
            .unwrap_err();
        assert_eq!(error.kind(), std::io::ErrorKind::PermissionDenied);
    }
}
