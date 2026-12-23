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
        // Fast path: answer membership and operator-family paths directly from
        // the shared base inventory record without cloning every unit's `PathBuf`
        // into `owner.logical_inventory`. Operator-candidate parses already live
        // in the shared `CompilationSources` table.
        if let Some(shared) = shared
            && let Some(owner) = match owner_index {
                Some(index) => self.get(index),
                None => self.iter().find(|owner| owner.root == root),
            }
            && owner.logical_inventory.is_none()
        {
            let combined_excluded = build_combined_excluded(excluded_paths, &owner.build_files);
            if let Ok(Some((mount_root, tree))) =
                filesystem.exclusive_captured_mount_excluding(root, &combined_excluded)
            {
                let fast_answer = {
                    let entries = shared.read().unwrap_or_else(|error| error.into_inner());
                    let start = entries.partition_point(|entry| entry.root.as_path() < root);
                    entries[start..]
                        .iter()
                        .take_while(|entry| entry.root == root)
                        .find(|entry| {
                            entry.mount_root == mount_root
                                && (Arc::ptr_eq(&entry.tree, &tree) || entry.tree == tree)
                        })
                        .and_then(|entry| {
                            if !can_filter_base_inventory(
                                root,
                                &entry.boundaries,
                                &combined_excluded,
                            ) {
                                return None;
                            }
                            let contains = !excluded_by(&combined_excluded, source)
                                && lookup_sorted_by(&entry.by_path, |&unit| {
                                    entry.units[unit as usize].path.as_path().cmp(source)
                                })
                                .is_some();
                            if !selected_build && !contains {
                                return Some(None);
                            }
                            if entry.operator_family_indices.is_empty() {
                                return Some(Some(Vec::new()));
                            }
                            let paths = entry
                                .operator_family_indices
                                .iter()
                                .filter_map(|&unit_index| {
                                    let path = &entry.units[unit_index as usize].path;
                                    (!excluded_by(&combined_excluded, path)).then(|| path.clone())
                                })
                                .collect();
                            Some(Some(paths))
                        })
                };
                if let Some(result) = fast_answer {
                    return Ok(result);
                }
            }
        }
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
                        .map(|unit| crate::source_assembly::SharedLogicalInventoryUnit {
                            path: unit.path.clone(),
                            declares_operator_family: unit.declares_operator_family,
                            syntax: unit.syntax.as_ref().map(Arc::clone),
                        })
                        .collect();
                if shared_units.len() == base_parsed.units.len() {
                    let boundaries_arc: Arc<[PathBuf]> = Arc::from(base_boundaries);
                    let by_path_arc: Arc<[u32]> = Arc::from(base_parsed.by_path.as_slice());
                    let operator_family_indices: Arc<[u32]> = shared_units
                        .iter()
                        .enumerate()
                        .filter(|(_, unit)| unit.declares_operator_family)
                        .map(|(index, _)| index as u32)
                        .collect();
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
                                    operator_family_indices,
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

pub(super) fn fast_operator_family_lookup(
    entries: &[crate::source_assembly::SharedLogicalInventoryRecord],
    root: &Path,
    mount_root: &Path,
    tree: &Arc<build_consent::source_acquisition::capture::CapturedSourceTree>,
    combined_excluded: &[PathBuf],
    source: &Path,
    selected_build: bool,
) -> Option<Option<Vec<PathBuf>>> {
    let start = entries.partition_point(|entry| entry.root.as_path() < root);
    entries[start..]
        .iter()
        .take_while(|entry| entry.root == root)
        .find(|entry| {
            entry.mount_root == mount_root
                && (Arc::ptr_eq(&entry.tree, tree) || entry.tree == *tree)
        })
        .and_then(|entry| {
            if !can_filter_base_inventory(root, &entry.boundaries, combined_excluded) {
                return None;
            }
            let contains = !excluded_by(combined_excluded, source)
                && lookup_sorted_by(&entry.by_path, |&unit| {
                    entry.units[unit as usize].path.as_path().cmp(source)
                })
                .is_some();
            if !selected_build && !contains {
                return Some(None);
            }
            if entry.operator_family_indices.is_empty() {
                return Some(Some(Vec::new()));
            }
            let paths = entry
                .operator_family_indices
                .iter()
                .filter_map(|&unit_index| {
                    let path = &entry.units[unit_index as usize].path;
                    (!excluded_by(combined_excluded, path)).then(|| path.clone())
                })
                .collect();
            Some(Some(paths))
        })
}

pub(super) struct PendingSharedInventory {
    pub(super) root: PathBuf,
    pub(super) mount_root: PathBuf,
    pub(super) tree: Arc<build_consent::source_acquisition::capture::CapturedSourceTree>,
}

/// Populate `shared` base inventories for multiple independent package roots in
/// one batched pass: file enumeration and operator-family byte scanning run in
/// parallel across workers, while `build.omg` boundary probes and operator-family
/// candidate parses are batched into single `catalogue.parsed_units` calls.
pub(super) fn prepopulate_shared_inventories_batch(
    pending: Vec<PendingSharedInventory>,
    shared: &crate::source_assembly::SharedLogicalInventories,
    catalogue: &mut CompilationSources,
) {
    use worker_budget::prelude::*;
    if pending.is_empty() {
        return;
    }
    let core_root = super::bundled_core_root().ok();
    let origin_for = |root: &Path, path: &Path| {
        if let Some(core) = core_root.as_deref().filter(|core| *core == root) {
            super::frontier::core_source_origin(core, path)
        } else {
            source_admission::SourceOrigin::User
        }
    };

    struct PreparedRoot {
        root: PathBuf,
        mount_root: PathBuf,
        tree: Arc<build_consent::source_acquisition::capture::CapturedSourceTree>,
        paths: Vec<(PathBuf, PathBuf)>, // (absolute, relative_to_mount_root)
        depth_entries: Vec<(usize, usize)>, // (relative_depth, index into `paths`)
        boundaries: Vec<PathBuf>,
        ordinary_parsed: Vec<(usize, Arc<RetainedSourceParse>)>, // (index into `paths`, parsed)
    }

    let prepare_root = |item: PendingSharedInventory| -> Option<PreparedRoot> {
        let relative_root = item.root.strip_prefix(&item.mount_root).ok()?;
        let paths: Vec<(PathBuf, PathBuf)> = item
            .tree
            .entries_under(relative_root)
            .filter_map(|(relative, node)| {
                if !matches!(
                    node,
                    build_consent::source_acquisition::capture::CapturedSourceNode::File { .. }
                ) {
                    return None;
                }
                if !matches!(
                    relative
                        .extension()
                        .and_then(|extension| extension.to_str()),
                    Some("omg")
                ) {
                    return None;
                }
                Some((item.mount_root.join(relative), relative.to_path_buf()))
            })
            .collect();
        let root_depth = item.root.components().count();
        let mut depth_entries: Vec<(usize, usize)> = paths
            .iter()
            .enumerate()
            .filter(|(_, (path, _))| {
                path.file_name()
                    .is_some_and(|name| name == crate::build_declarations::BUILD_FILE_NAME)
            })
            .map(|(index, (path, _))| (path.components().count().saturating_sub(root_depth), index))
            .collect();
        depth_entries.sort_unstable_by_key(|(depth, _)| *depth);
        Some(PreparedRoot {
            root: item.root,
            mount_root: item.mount_root,
            tree: item.tree,
            paths,
            depth_entries,
            boundaries: Vec::new(),
            ordinary_parsed: Vec::new(),
        })
    };

    let mut prepared: Vec<PreparedRoot> =
        if pending.len() >= 2 && worker_budget::current_workers() > 1 {
            pending.into_par_iter().filter_map(prepare_root).collect()
        } else {
            pending.into_iter().filter_map(prepare_root).collect()
        };
    if prepared.is_empty() {
        return;
    }

    // Parse all `build.omg` entries in one LPT-sorted parallel batch, then walk
    // each root's already-sorted `depth_entries` shallowest-first so nested
    // subpackage boundaries match depth-by-depth discovery with one barrier.
    let mut build_entries: Vec<(usize, usize, LoadedSource)> = Vec::new();
    for (root_index, state) in prepared.iter().enumerate() {
        for &(_, path_index) in &state.depth_entries {
            let (path, relative) = &state.paths[path_index];
            let Some(source) = state
                .tree
                .file_bytes(relative)
                .ok()
                .and_then(|bytes| std::str::from_utf8(bytes).ok())
            else {
                // Leave failed roots for the canonical path to diagnose deterministically.
                return;
            };
            build_entries.push((
                root_index,
                path_index,
                LoadedSource {
                    path: path.clone(),
                    source: Arc::from(source),
                    origin: Some(origin_for(&state.root, path)),
                    scope: DependencyScope::Product,
                    ..Default::default()
                },
            ));
        }
    }
    if !build_entries.is_empty() {
        if build_entries.len() > 1 {
            build_entries.sort_unstable_by(|left, right| {
                right
                    .2
                    .source
                    .len()
                    .cmp(&left.2.source.len())
                    .then_with(|| left.0.cmp(&right.0))
                    .then_with(|| left.1.cmp(&right.1))
            });
        }
        let mut build_targets: Vec<(usize, usize)> = Vec::with_capacity(build_entries.len());
        let mut build_sources: Vec<LoadedSource> = Vec::with_capacity(build_entries.len());
        for (root_index, path_index, loaded) in build_entries {
            build_targets.push((root_index, path_index));
            build_sources.push(loaded);
        }
        let Ok(parsed_batch) =
            catalogue.parsed_units(&build_sources, &mut CompileTimings::default())
        else {
            return;
        };
        if parsed_batch.len() != build_targets.len() {
            return;
        }
        let flags: Vec<(bool, bool)> =
            if parsed_batch.len() >= 4 && worker_budget::current_workers() > 1 {
                parsed_batch
                    .par_iter()
                    .map(|unit| {
                        let _ = unit.declares_operator_family();
                        (unit.free_machines("build").next().is_some(), true)
                    })
                    .collect()
            } else {
                parsed_batch
                    .iter()
                    .map(|unit| (unit.free_machines("build").next().is_some(), true))
                    .collect()
            };
        let mut parsed_slots: Vec<Vec<(usize, Arc<RetainedSourceParse>, bool)>> =
            vec![Vec::new(); prepared.len()];
        for (((root_index, path_index), unit), (is_boundary, _)) in
            build_targets.into_iter().zip(parsed_batch).zip(flags)
        {
            parsed_slots[root_index].push((path_index, unit, is_boundary));
        }
        for (state, mut units) in prepared.iter_mut().zip(parsed_slots) {
            if units.is_empty() {
                continue;
            }
            if units.len() > 1 {
                units.sort_unstable_by_key(|&(path_index, _, _)| path_index);
            }
            for &(_, path_index) in &state.depth_entries {
                let path = &state.paths[path_index].0;
                if excluded_by(&state.boundaries, path) {
                    continue;
                }
                let Ok(position) = units.binary_search_by_key(&path_index, |&(slot, _, _)| slot)
                else {
                    continue;
                };
                let (_, ref unit, is_boundary) = units[position];
                if is_boundary {
                    let boundary = path
                        .parent()
                        .filter(|parent| *parent != state.root.as_path())
                        .unwrap_or(path.as_path());
                    let slot = state
                        .boundaries
                        .partition_point(|existing| existing.as_path() < boundary);
                    state.boundaries.push(boundary.to_owned());
                    state.boundaries[slot..].rotate_right(1);
                } else {
                    state.ordinary_parsed.push((path_index, Arc::clone(unit)));
                }
            }
        }
    }

    // Filter excluded subpackage boundaries and scan remaining `.omg` files for
    // operator-family declarations in parallel across all roots.
    struct ScannedRoot {
        root: PathBuf,
        mount_root: PathBuf,
        tree: Arc<build_consent::source_acquisition::capture::CapturedSourceTree>,
        boundaries: Vec<PathBuf>,
        paths: Vec<PathBuf>,
        retained_by_index: Vec<Option<Arc<RetainedSourceParse>>>,
        candidates: Vec<(usize, LoadedSource)>,
    }

    let scan_root = |state: PreparedRoot| -> Option<ScannedRoot> {
        let mut ordinary_by_slot: Vec<Option<Arc<RetainedSourceParse>>> =
            vec![None; state.paths.len()];
        for (path_index, unit) in state.ordinary_parsed {
            ordinary_by_slot[path_index] = Some(unit);
        }
        let mut paths = Vec::with_capacity(state.paths.len());
        let mut retained_by_index: Vec<Option<Arc<RetainedSourceParse>>> =
            Vec::with_capacity(state.paths.len());
        let mut candidates = Vec::new();
        for (original_index, (path, relative)) in state.paths.into_iter().enumerate() {
            if excluded_by(&state.boundaries, &path) {
                continue;
            }
            let unit_index = paths.len();
            if let Some(unit) = ordinary_by_slot[original_index].take() {
                paths.push(path);
                retained_by_index.push(Some(unit));
                continue;
            }
            let raw_bytes = state.tree.file_bytes(&relative).ok()?;
            if might_declare_operator_family_bytes(raw_bytes) {
                let text = std::str::from_utf8(raw_bytes).ok()?;
                candidates.push((
                    unit_index,
                    LoadedSource {
                        path: path.clone(),
                        source: Arc::from(text),
                        origin: Some(origin_for(&state.root, &path)),
                        scope: DependencyScope::Product,
                        ..Default::default()
                    },
                ));
            }
            paths.push(path);
            retained_by_index.push(None);
        }
        Some(ScannedRoot {
            root: state.root,
            mount_root: state.mount_root,
            tree: state.tree,
            boundaries: state.boundaries,
            paths,
            retained_by_index,
            candidates,
        })
    };

    let mut scanned: Vec<ScannedRoot> =
        if prepared.len() >= 2 && worker_budget::current_workers() > 1 {
            prepared.into_par_iter().filter_map(scan_root).collect()
        } else {
            prepared.into_iter().filter_map(scan_root).collect()
        };
    if scanned.is_empty() {
        return;
    }

    let mut candidate_entries: Vec<(usize, usize, LoadedSource)> = Vec::new();
    for (root_index, state) in scanned.iter_mut().enumerate() {
        for (unit_index, loaded) in state.candidates.drain(..) {
            candidate_entries.push((root_index, unit_index, loaded));
        }
    }
    if candidate_entries.len() > 1 {
        candidate_entries.sort_unstable_by(|left, right| {
            right
                .2
                .source
                .len()
                .cmp(&left.2.source.len())
                .then_with(|| left.0.cmp(&right.0))
                .then_with(|| left.1.cmp(&right.1))
        });
    }
    let mut all_candidate_sources: Vec<LoadedSource> = Vec::with_capacity(candidate_entries.len());
    let mut all_candidate_targets: Vec<(usize, usize)> =
        Vec::with_capacity(candidate_entries.len());
    for (root_index, unit_index, loaded) in candidate_entries {
        all_candidate_sources.push(loaded);
        all_candidate_targets.push((root_index, unit_index));
    }
    if !all_candidate_sources.is_empty() {
        let Ok(parsed_candidates) =
            catalogue.parsed_units(&all_candidate_sources, &mut CompileTimings::default())
        else {
            return;
        };
        if parsed_candidates.len() != all_candidate_targets.len() {
            return;
        }
        if parsed_candidates.len() >= 4 && worker_budget::current_workers() > 1 {
            parsed_candidates.par_iter().for_each(|unit| {
                let _ = unit.declares_operator_family();
            });
        }
        for ((root_index, unit_index), unit) in
            all_candidate_targets.into_iter().zip(parsed_candidates)
        {
            scanned[root_index].retained_by_index[unit_index] = Some(unit);
        }
    }

    let build_record =
        |state: ScannedRoot| -> Option<crate::source_assembly::SharedLogicalInventoryRecord> {
            let count = u32::try_from(state.paths.len()).ok()?;
            let shared_units: Arc<[crate::source_assembly::SharedLogicalInventoryUnit]> = state
                .paths
                .into_iter()
                .zip(state.retained_by_index)
                .map(|(path, maybe_unit)| {
                    let declares_operator_family = maybe_unit
                        .as_ref()
                        .is_some_and(|unit| unit.declares_operator_family());
                    crate::source_assembly::SharedLogicalInventoryUnit {
                        path,
                        declares_operator_family,
                        syntax: maybe_unit,
                    }
                })
                .collect();
            let mut by_path: Vec<u32> = (0..count).collect();
            by_path.sort_unstable_by(|&left, &right| {
                shared_units[left as usize]
                    .path
                    .cmp(&shared_units[right as usize].path)
            });
            let operator_family_indices: Arc<[u32]> = shared_units
                .iter()
                .enumerate()
                .filter(|(_, unit)| unit.declares_operator_family)
                .map(|(index, _)| index as u32)
                .collect();
            Some(crate::source_assembly::SharedLogicalInventoryRecord {
                root: state.root,
                mount_root: state.mount_root,
                tree: state.tree,
                boundaries: Arc::from(state.boundaries),
                units: shared_units,
                by_path: Arc::from(by_path),
                operator_family_indices,
            })
        };
    let records: Vec<_> = if scanned.len() >= 16 && worker_budget::current_workers() > 1 {
        scanned.into_par_iter().filter_map(build_record).collect()
    } else {
        scanned.into_iter().filter_map(build_record).collect()
    };

    let mut entries = shared.write().unwrap_or_else(|error| error.into_inner());
    let mut appended = false;
    for record in records {
        let start = entries.partition_point(|entry| entry.root.as_path() < record.root.as_path());
        let already_present = entries[start..]
            .iter()
            .take_while(|entry| entry.root == record.root)
            .any(|entry| {
                entry.mount_root == record.mount_root
                    && (Arc::ptr_eq(&entry.tree, &record.tree) || entry.tree == record.tree)
            });
        if !already_present {
            entries.push(record);
            appended = true;
        }
    }
    if appended {
        entries.sort_by(|left, right| left.root.cmp(&right.root));
    }
}

pub(super) fn build_combined_excluded(
    excluded_paths: &[PathBuf],
    build_files: &[PathBuf],
) -> Vec<PathBuf> {
    if excluded_paths.is_empty() && build_files.is_empty() {
        return Vec::new();
    }
    let mut combined = Vec::with_capacity(excluded_paths.len() + build_files.len());
    combined.extend(excluded_paths.iter().cloned());
    combined.extend(build_files.iter().cloned());
    if combined.len() > 1 {
        if !combined.is_sorted() {
            combined.sort();
        }
        combined.dedup_by(|path, previous| path.starts_with(previous));
    }
    combined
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
                    syntax: unit.syntax.as_ref().map(Arc::clone),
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
            syntax: unit.syntax.as_ref().map(Arc::clone),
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

/// Conservative byte-level check for whether `source` could contain a
/// `machine <operator>` declaration (`Machine::spelling.is_some()`).
///
/// The parser only parses an operator spelling when the keyword `machine` is
/// followed (after whitespace and comments) by a punctuation token other than
/// `;` (never an identifier start). Any file returning `false` is guaranteed
/// to have `declares_operator_family() == false`; any potential match or
/// truncated `machine` keyword returns `true` so the full parser decides.
fn is_operator_spelling_start(byte: u8) -> bool {
    matches!(
        byte,
        b'+' | b'-'
            | b'*'
            | b'/'
            | b'%'
            | b'='
            | b'!'
            | b'<'
            | b'>'
            | b'&'
            | b'|'
            | b'^'
            | b'~'
            | b'['
    )
}

fn skip_trivia_and_comments(bytes: &[u8], start: usize) -> Option<usize> {
    let mut cursor = start;
    loop {
        while cursor < bytes.len() && matches!(bytes[cursor], b' ' | b'\t' | b'\r' | b'\n') {
            cursor += 1;
        }
        if cursor + 1 < bytes.len() && bytes[cursor] == b'/' && bytes[cursor + 1] == b'/' {
            cursor += 2;
            while cursor < bytes.len() && bytes[cursor] != b'\n' {
                cursor += 1;
            }
            continue;
        }
        if cursor + 1 < bytes.len() && bytes[cursor] == b'/' && bytes[cursor + 1] == b'*' {
            cursor += 2;
            let mut comment_depth = 1usize;
            while cursor + 1 < bytes.len() && comment_depth > 0 {
                if bytes[cursor] == b'/' && bytes[cursor + 1] == b'*' {
                    comment_depth += 1;
                    cursor += 2;
                } else if bytes[cursor] == b'*' && bytes[cursor + 1] == b'/' {
                    comment_depth -= 1;
                    cursor += 2;
                } else {
                    cursor += 1;
                }
            }
            if comment_depth > 0 {
                return None;
            }
            continue;
        }
        return Some(cursor);
    }
}

#[inline]
fn find_byte_from(haystack: &[u8], needle: u8, start: usize) -> Option<usize> {
    let bytes = &haystack[start..];
    let len = bytes.len();
    let mut offset = 0usize;
    let broadcast = u64::from_ne_bytes([needle; 8]);
    while offset + 8 <= len {
        let word = u64::from_ne_bytes([
            bytes[offset],
            bytes[offset + 1],
            bytes[offset + 2],
            bytes[offset + 3],
            bytes[offset + 4],
            bytes[offset + 5],
            bytes[offset + 6],
            bytes[offset + 7],
        ]);
        let diff = word ^ broadcast;
        let zero_mask = diff.wrapping_sub(0x0101_0101_0101_0101) & !diff & 0x8080_8080_8080_8080;
        if zero_mask != 0 {
            let lane = if cfg!(target_endian = "little") {
                (zero_mask.trailing_zeros() / 8) as usize
            } else {
                (zero_mask.leading_zeros() / 8) as usize
            };
            return Some(start + offset + lane);
        }
        offset += 8;
    }
    while offset < len {
        if bytes[offset] == needle {
            return Some(start + offset);
        }
        offset += 1;
    }
    None
}

fn might_contain_operator_machine_keyword(bytes: &[u8]) -> bool {
    const KEYWORD: &[u8] = b"machine";
    if bytes.len() < KEYWORD.len() {
        return false;
    }
    let is_word_byte = |byte: u8| byte.is_ascii_alphanumeric() || byte == b'_' || byte >= 0x80;
    let mut cursor = 0usize;
    while let Some(position) = find_byte_from(bytes, b'm', cursor) {
        let keyword_end = position + KEYWORD.len();
        if keyword_end > bytes.len() {
            return false;
        }
        if &bytes[position..keyword_end] == KEYWORD {
            let prev_ok = position == 0 || !is_word_byte(bytes[position - 1]);
            let next_ok = keyword_end == bytes.len() || !is_word_byte(bytes[keyword_end]);
            if prev_ok && next_ok {
                let Some(after_trivia) = skip_trivia_and_comments(bytes, keyword_end) else {
                    return true;
                };
                let Some(&next_byte) = bytes.get(after_trivia) else {
                    return true;
                };
                if is_operator_spelling_start(next_byte) {
                    if next_byte == b'|' {
                        let mut alias_end = after_trivia + 1;
                        while alias_end < bytes.len() && is_word_byte(bytes[alias_end]) {
                            alias_end += 1;
                        }
                        if alias_end > after_trivia + 1
                            && alias_end + 2 < bytes.len()
                            && &bytes[alias_end..alias_end + 3] == b"|::"
                        {
                            cursor = keyword_end;
                            continue;
                        }
                    }
                    return true;
                }
            }
            cursor = keyword_end;
        } else {
            cursor = position + 1;
        }
    }
    false
}

fn might_declare_operator_family_bytes(bytes: &[u8]) -> bool {
    // Fast SWAR rejection for the overwhelming majority of files that contain
    // no `machine <op>` token sequence anywhere (even inside comments/strings).
    // Only files matching this conservative filter run the exact brace/comment/
    // string scan so top-level operator declarations are classified identically.
    if !might_contain_operator_machine_keyword(bytes) {
        return false;
    }
    const KEYWORD: &[u8] = b"machine";
    let is_word_byte = |byte: u8| byte.is_ascii_alphanumeric() || byte == b'_' || byte >= 0x80;
    let mut cursor = 0usize;
    let mut brace_depth = 0usize;
    while cursor < bytes.len() {
        let byte = bytes[cursor];
        if byte == b'/' && cursor + 1 < bytes.len() && bytes[cursor + 1] == b'/' {
            cursor += 2;
            while cursor < bytes.len() && bytes[cursor] != b'\n' {
                cursor += 1;
            }
            continue;
        }
        if byte == b'/' && cursor + 1 < bytes.len() && bytes[cursor + 1] == b'*' {
            cursor += 2;
            let mut comment_depth = 1usize;
            while cursor + 1 < bytes.len() && comment_depth > 0 {
                if bytes[cursor] == b'/' && bytes[cursor + 1] == b'*' {
                    comment_depth += 1;
                    cursor += 2;
                } else if bytes[cursor] == b'*' && bytes[cursor + 1] == b'/' {
                    comment_depth -= 1;
                    cursor += 2;
                } else {
                    cursor += 1;
                }
            }
            if comment_depth > 0 {
                return true;
            }
            continue;
        }
        if byte == b'"' {
            cursor += 1;
            while cursor < bytes.len() {
                if bytes[cursor] == b'\\' {
                    cursor = cursor.saturating_add(2);
                } else if bytes[cursor] == b'"' {
                    cursor += 1;
                    break;
                } else {
                    cursor += 1;
                }
            }
            continue;
        }
        if byte == b'\'' {
            if cursor + 2 < bytes.len() && bytes[cursor + 1] == b'\\' {
                cursor += 3;
                if cursor < bytes.len() && bytes[cursor] == b'\'' {
                    cursor += 1;
                }
                continue;
            }
            if cursor + 2 < bytes.len() && bytes[cursor + 2] == b'\'' {
                cursor += 3;
                continue;
            }
            cursor += 1;
            continue;
        }
        if byte == b'{' {
            brace_depth += 1;
            cursor += 1;
            continue;
        }
        if byte == b'}' {
            brace_depth = brace_depth.saturating_sub(1);
            cursor += 1;
            continue;
        }
        if brace_depth == 0
            && byte == b'm'
            && cursor + KEYWORD.len() <= bytes.len()
            && &bytes[cursor..cursor + KEYWORD.len()] == KEYWORD
        {
            let prev_ok = cursor == 0 || !is_word_byte(bytes[cursor - 1]);
            let keyword_end = cursor + KEYWORD.len();
            let next_ok = keyword_end == bytes.len() || !is_word_byte(bytes[keyword_end]);
            if prev_ok && next_ok {
                let Some(after_trivia) = skip_trivia_and_comments(bytes, keyword_end) else {
                    return true;
                };
                let Some(&next_byte) = bytes.get(after_trivia) else {
                    return true;
                };
                if is_operator_spelling_start(next_byte) {
                    if next_byte == b'|' {
                        let mut alias_end = after_trivia + 1;
                        while alias_end < bytes.len() && is_word_byte(bytes[alias_end]) {
                            alias_end += 1;
                        }
                        if alias_end > after_trivia + 1
                            && alias_end + 2 < bytes.len()
                            && &bytes[alias_end..alias_end + 3] == b"|::"
                        {
                            cursor = keyword_end;
                            continue;
                        }
                    }
                    return true;
                }
            }
            cursor = keyword_end;
            continue;
        }
        cursor += 1;
    }
    false
}

fn might_declare_operator_family(source: &str) -> bool {
    might_declare_operator_family_bytes(source.as_bytes())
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
        let core_root = super::bundled_core_root().ok();
        let origin_for = |path: &Path| {
            if let Some(core) = core_root.as_deref().filter(|core| root == *core) {
                super::frontier::core_source_origin(core, path)
            } else {
                source_admission::SourceOrigin::User
            }
        };
        let load_one = |path: &PathBuf| {
            filesystem
                .read_to_string(path)
                .map(|source| LoadedSource {
                    path: path.clone(),
                    source,
                    origin: Some(origin_for(path)),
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
        // default entry shallowest-first in per-depth batches before
        // considering descendants. A same-named ordinary module stays in the
        // inventory and keeps its already-parsed unit.
        let mut entries: Vec<(usize, &PathBuf)> = paths
            .iter()
            .filter(|path| {
                path.file_name()
                    .is_some_and(|name| name == crate::build_declarations::BUILD_FILE_NAME)
            })
            .map(|path| (path.components().count(), path))
            .collect();
        entries.sort_unstable_by_key(|(depth, _)| *depth);
        let mut ordinary_parsed: Vec<(PathBuf, Arc<RetainedSourceParse>)> = Vec::new();
        let mut boundaries = Vec::<PathBuf>::new();
        let mut entry_offset = 0usize;
        while entry_offset < entries.len() {
            let depth = entries[entry_offset].0;
            let mut depth_end = entry_offset + 1;
            while depth_end < entries.len() && entries[depth_end].0 == depth {
                depth_end += 1;
            }
            let mut depth_sources = Vec::new();
            let mut depth_paths = Vec::new();
            for &(_, path) in &entries[entry_offset..depth_end] {
                if excluded_by(&boundaries, path) {
                    continue;
                }
                depth_sources.push(load_one(path).map_err(|error| vec![error])?);
                depth_paths.push(path);
            }
            if !depth_sources.is_empty() {
                let parsed =
                    catalogue.parsed_units(&depth_sources, &mut CompileTimings::default())?;
                if parsed.len() != depth_paths.len() {
                    return Err(vec![Diagnostic::error(
                        "the source catalogue lost a package entry",
                    )]);
                }
                for (path, unit) in depth_paths.into_iter().zip(parsed) {
                    if unit.free_machines("build").next().is_some() {
                        // Entries are visited shallowest first. A parent would have
                        // excluded this entry already, and no child can precede it.
                        let boundary = path
                            .parent()
                            .filter(|parent| *parent != root)
                            .unwrap_or(path);
                        let slot =
                            boundaries.partition_point(|existing| existing.as_path() < boundary);
                        boundaries.insert(slot, boundary.to_owned());
                    } else {
                        ordinary_parsed.push((path.clone(), unit));
                    }
                }
            }
            entry_offset = depth_end;
        }
        paths.retain(|path| !excluded_by(&boundaries, path));
        ordinary_parsed.sort_unstable_by(|left, right| left.0.cmp(&right.0));
        // Only files whose source text can possibly contain an operator-family
        // declaration (`machine <op>`) need eager parsing during package
        // inventory discovery. Ordinary modules are parsed lazily on admission.
        let mut candidate_indices = Vec::new();
        let mut candidate_sources = Vec::new();
        let mut retained_by_index: Vec<Option<Arc<RetainedSourceParse>>> = vec![None; paths.len()];
        for (unit_index, path) in paths.iter().enumerate() {
            if let Ok(ordinary_index) =
                ordinary_parsed.binary_search_by(|(existing, _)| existing.cmp(path))
            {
                retained_by_index[unit_index] =
                    Some(Arc::clone(&ordinary_parsed[ordinary_index].1));
                continue;
            }
            let loaded = load_one(path).map_err(|error| vec![error])?;
            if might_declare_operator_family(&loaded.source) {
                candidate_indices.push(unit_index);
                candidate_sources.push(loaded);
            }
        }
        if !candidate_sources.is_empty() {
            let parsed =
                catalogue.parsed_units(&candidate_sources, &mut CompileTimings::default())?;
            for (unit_index, unit) in candidate_indices.into_iter().zip(parsed) {
                retained_by_index[unit_index] = Some(unit);
            }
        }
        let mut result = Self {
            filesystem: filesystem.clone(),
            excluded_paths: excluded_paths.to_vec(),
            units: Vec::with_capacity(paths.len()),
            by_path: Vec::new(),
        };
        for (path, maybe_unit) in paths.into_iter().zip(retained_by_index) {
            let declares_operator_family = maybe_unit
                .as_ref()
                .is_some_and(|unit| unit.declares_operator_family());
            result.units.push(LogicalSourceUnit {
                path,
                declares_operator_family,
                syntax: maybe_unit,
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

    pub(super) fn holds_retained(&self, path: &Path) -> bool {
        self.find_path_position(path)
            .is_some_and(|position| self.units[self.by_path[position] as usize].syntax.is_some())
    }

    pub(super) fn take_retained(&mut self, path: &Path) -> Option<Arc<RetainedSourceParse>> {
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
            let mut catalogue = preparation.catalogue().unwrap();
            let path = capture_root().join(filename);
            let source = filesystem.read_to_string(&path).unwrap();
            let loaded = LoadedSource {
                path,
                source,
                scope: DependencyScope::Product,
                ..Default::default()
            };
            catalogue
                .parsed_units(&[loaded], &mut CompileTimings::default())
                .unwrap()
                .pop()
                .unwrap()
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

    // Operator-home candidates retain their parsed unit for admission while
    // ordinary modules avoid eager parsing until imported.
    #[test]
    fn discovery_retains_operator_candidate_parses_and_skips_ordinary_modules() {
        let filesystem = captured(&[
            ("odd.omg", "public data Record {}"),
            ("api/renamed.omg", "public machine value() -> u8 { 7 }"),
            (
                "ops.omg",
                "public machine + Distance::add(left: u32, right: u32) -> u32 { left }",
            ),
            ("prepare.omg", "not product source syntax"),
        ]);
        let mut discovery = owner_with_build_file("prepare.omg");
        let found = discovery
            .operator_family_sources(
                &capture_root(),
                &capture_root().join("api/renamed.omg"),
                &filesystem,
                &[],
                &mut CompilationSources::default(),
            )
            .unwrap();
        assert_eq!(found, vec![capture_root().join("ops.omg")]);
        let retained = retained_unit(&discovery, &capture_root().join("ops.omg"))
            .expect("discovery retained the operator candidate it parsed");
        assert!(retained.declares_operator_family());
        assert!(retained_unit(&discovery, &capture_root().join("api/renamed.omg")).is_none());
        assert!(retained_unit(&discovery, &capture_root().join("odd.omg")).is_none());
        assert!(retained_unit(&discovery, &capture_root().join("prepare.omg")).is_none());
        assert!(retained_unit(&discovery, Path::new("/elsewhere/odd.omg")).is_none());
    }

    #[test]
    fn operator_family_prefilter_is_conservative_for_all_operator_forms() {
        assert!(!might_declare_operator_family(
            "public data Record { x: u64; }"
        ));
        assert!(!might_declare_operator_family(
            "public machine answer() -> u64 { 42 }"
        ));
        assert!(!might_declare_operator_family(
            "public machine _helper() {}"
        ));
        assert!(!might_declare_operator_family("machine_name + 1"));
        assert!(!might_declare_operator_family("my_machine + 1"));
        assert!(might_declare_operator_family(
            "public machine + Distance::add() {}"
        ));
        assert!(might_declare_operator_family(
            "public machine /* note */ * Distance::mul() {}"
        ));
        assert!(might_declare_operator_family(
            "public machine /* a /* b */ c */ == Eq::eq() {}"
        ));
        assert!(might_declare_operator_family(
            "public machine // comment
 - Neg::neg() {}"
        ));
        assert!(might_declare_operator_family("machine"));
        assert!(might_declare_operator_family("machine /* unclosed"));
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
            assert!(inventory.contains_path(&root.join(present)));
            assert!(!inventory.contains_path(&root.join(absent)));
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
                bytes: Arc::from(
                    b"public machine + add(left: u64, right: u64) -> u64 { left }".as_slice(),
                ),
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
            (
                "child/not-ours.omg",
                "machine + deliberately invalid foreign source",
            ),
        ]);
        let inventory = LogicalSourceInventory::parse(
            &capture_root(),
            &filesystem,
            &[capture_root().join("child")],
            &mut CompilationSources::default(),
        )
        .unwrap();
        assert!(inventory.contains_path(&capture_root().join("unit.omg")));
        assert!(!inventory.contains_path(&capture_root().join("child/not-ours.omg")));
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

    #[test]
    fn operator_family_prefilter_distinguishes_top_level_operators_from_named_and_nested_items() {
        assert!(might_declare_operator_family(
            "public machine +(a: i32, b: i32) -> i32 { a }"
        ));
        assert!(might_declare_operator_family(
            "machine /* comment */ [](x: i32) -> i32 { x }"
        ));
        assert!(might_declare_operator_family("machine"));
        assert!(!might_declare_operator_family(
            "public machine add(a: i32, b: i32) -> i32 { a }"
        ));
        assert!(!might_declare_operator_family(
            r#"// machine +(a: i32)
"machine +(a: i32)"
public machine plain() {}"#
        ));
        assert!(!might_declare_operator_family(
            r#"data Box { field: i32 }
public machine run() { let text = "machine +"; }"#
        ));
    }

    #[test]
    fn operator_family_sources_fast_path_matches_full_inventory() {
        let root = capture_root();
        let excluded = vec![root.join("child")];

        // Case A: package without operator families -> no retained syntax, fast path answers
        // membership and empty operator list without cloning `LogicalSourceInventory`.
        let plain_fs = captured(&[
            (
                "unit.omg",
                "public machine helper(value: i32) -> i32 { value }",
            ),
            (
                "child/sub.omg",
                "public machine * mul(left: i32, right: i32) -> i32 { left }",
            ),
        ]);
        let plain_shared = crate::source_assembly::SharedLogicalInventories::default();
        let mut prime_owners = Vec::new();
        let _ = owner_inventory(
            &mut prime_owners,
            &root,
            &plain_fs,
            &excluded,
            Some(&plain_shared),
            &mut CompilationSources::default(),
        )
        .unwrap();
        let mut fast_owners = prime_owners.clone();
        fast_owners[0].logical_inventory = None;

        let fast_paths = fast_owners
            .operator_family_sources_for_owner(
                Some(0),
                &root,
                &root.join("unit.omg"),
                &plain_fs,
                &excluded,
                Some(&plain_shared),
                &mut CompilationSources::default(),
            )
            .unwrap();
        assert_eq!(fast_paths, Some(Vec::new()));
        assert!(
            fast_owners[0].logical_inventory.is_none(),
            "fast path must not materialize a cloned per-owner LogicalSourceInventory when no retained syntax exists"
        );
        let outside = fast_owners
            .operator_family_sources_for_owner(
                Some(0),
                &root,
                &root.join("child/sub.omg"),
                &plain_fs,
                &excluded,
                Some(&plain_shared),
                &mut CompilationSources::default(),
            )
            .unwrap();
        assert_eq!(outside, None);

        // Case B: package declaring an operator family -> returns exact operator file path.
        let ops_fs = captured(&[
            (
                "unit.omg",
                "public machine helper(value: i32) -> i32 { value }",
            ),
            (
                "ops.omg",
                "public machine + add(left: i32, right: i32) -> i32 { left }",
            ),
            (
                "child/sub.omg",
                "public machine * mul(left: i32, right: i32) -> i32 { left }",
            ),
        ]);
        let ops_shared = crate::source_assembly::SharedLogicalInventories::default();
        let mut ops_owners = Vec::new();
        let _ = owner_inventory(
            &mut ops_owners,
            &root,
            &ops_fs,
            &excluded,
            Some(&ops_shared),
            &mut CompilationSources::default(),
        )
        .unwrap();
        ops_owners[0].logical_inventory = None;
        let ops_paths = ops_owners
            .operator_family_sources_for_owner(
                Some(0),
                &root,
                &root.join("unit.omg"),
                &ops_fs,
                &excluded,
                Some(&ops_shared),
                &mut CompilationSources::default(),
            )
            .unwrap();
        assert_eq!(ops_paths, Some(vec![root.join("ops.omg")]));
        assert!(
            ops_owners[0].logical_inventory.is_none(),
            "fast path must also serve operator-bearing shared inventories without cloning LogicalSourceInventory"
        );
    }
}
