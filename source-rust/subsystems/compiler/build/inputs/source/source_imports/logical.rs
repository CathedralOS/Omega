//! Inventories operator families across a package's captured source units.
//!
//! Discovery parses each unit standalone without admitting it into the checked
//! source set; selected paths go through scope, owner, and stratum checks
//! afterward.
//!
//! Each parsed unit is cached beside its record. When admission later selects
//! the same bytes, it reuses the cached syntax (`retained_unit`) under the
//! admitted source ID instead of re-lexing and re-parsing. Owner, scope,
//! stratum, and bindings are still decided by admission.

use super::frontier::RegisteredPackageRoot;
use build_consent::source_acquisition::capture::SourceFileSystem;
use diagnostics::Diagnostic;
use source_admission::LoadedSource;
use source_compiler::RetainedSourceParse;
use source_compiler::{CompilationSources, CompileTimings};
use source_provenance::DependencyScope;
use source_text::SourceId;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use worker_budget::prelude::*;

#[derive(Clone, Debug, PartialEq, Eq, record_storage::Record)]
pub(crate) struct LogicalSourceInventory {
    filesystem: SourceFileSystem,
    excluded_paths: Vec<PathBuf>,
    units: Vec<LogicalSourceUnit>,
    /// Indices into `units`, sorted by path, for lookup of cached parses.
    /// `units` keeps capture order for deterministic selection.
    by_path: Vec<u32>,
}

#[derive(Clone, Debug, PartialEq, Eq, record_storage::Record)]
struct LogicalSourceUnit {
    path: PathBuf,
    declares_operator_family: bool,
    /// Parsed syntax under discovery's private source coordinates, moved out
    /// on first admission so `ParsedUnit::into_coordinates` relocates in place.
    syntax: Option<Arc<RetainedSourceParse>>,
}

pub(crate) trait LogicalSourceDiscovery {
    fn operator_family_sources(
        &mut self,
        root: &Path,
        source: &Path,
        filesystem: &SourceFileSystem,
        excluded_paths: Vec<PathBuf>,
        catalogue: &mut CompilationSources,
    ) -> Result<Vec<PathBuf>, Vec<Diagnostic>>;
}

impl LogicalSourceDiscovery for Vec<RegisteredPackageRoot> {
    fn operator_family_sources(
        &mut self,
        root: &Path,
        source: &Path,
        filesystem: &SourceFileSystem,
        excluded_paths: Vec<PathBuf>,
        catalogue: &mut CompilationSources,
    ) -> Result<Vec<PathBuf>, Vec<Diagnostic>> {
        // A Product may select one of its own Build files; include the same
        // operator homes as any other admitted Product unit.
        let selected_build = self
            .iter()
            .any(|owner| owner.root == root && owner.build_files.contains(source));
        let inventory = owner_inventory(self, root, filesystem, excluded_paths, catalogue)?;
        if !selected_build && !inventory.contains_path(source) {
            return Ok(Vec::new());
        }
        Ok(inventory
            .units
            .iter()
            // Closed operator families span their owning package even when
            // unimported. Queue those units without exposing namespaces;
            // resolution handles home and duplicate checks.
            .filter(|unit| unit.declares_operator_family)
            .map(|unit| unit.path.clone())
            .collect())
    }
}

fn owner_inventory<'a>(
    owners: &'a mut Vec<RegisteredPackageRoot>,
    root: &Path,
    filesystem: &SourceFileSystem,
    mut excluded_paths: Vec<PathBuf>,
    catalogue: &mut CompilationSources,
) -> Result<&'a LogicalSourceInventory, Vec<Diagnostic>> {
    let owner = RegisteredPackageRoot::for_root(owners, root);
    excluded_paths.extend(owner.build_files.iter().cloned());
    excluded_paths.sort();
    excluded_paths.dedup();
    if owner.logical_inventory.as_ref().is_none_or(|inventory| {
        inventory.filesystem != *filesystem || inventory.excluded_paths != excluded_paths
    }) {
        owner.logical_inventory = Some(LogicalSourceInventory::parse(
            root,
            filesystem,
            &excluded_paths,
            catalogue,
        )?);
    }
    Ok(owner
        .logical_inventory
        .as_ref()
        .expect("owner inventory was retained"))
}

impl LogicalSourceInventory {
    fn parse(
        root: &Path,
        filesystem: &SourceFileSystem,
        excluded_paths: &[PathBuf],
        catalogue: &mut CompilationSources,
    ) -> Result<Self, Vec<Diagnostic>> {
        let inventory = filesystem.captured_files(root).map_err(|error| {
            vec![
                Diagnostic::error(format!(
                    "cannot discover logical modules in {}: {error}",
                    root.display()
                ))
                .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
            ]
        })?;
        // Nested package roots come from the admitted graph, never from
        // filename conventions or a second discovery pass.
        let paths = inventory
            .iter()
            .filter(|path| {
                matches!(
                    path.extension().and_then(|extension| extension.to_str()),
                    Some("omg")
                ) && !excluded_paths
                    .iter()
                    .any(|package| path.starts_with(package))
            })
            .cloned()
            .collect::<Vec<_>>();
        let load_one = |(index, path): (usize, &PathBuf)| {
            filesystem
                .read_to_string(path)
                .map(|source| LoadedSource {
                    // Count private IDs down from `usize::MAX` so they
                    // never collide with default parser spans; adoption
                    // remaps only this unit's ID.
                    source_id: SourceId(usize::MAX - index),
                    path: path.clone(),
                    source,
                    origin: None,
                    scope: DependencyScope::Product,
                })
                .map_err(|error| {
                    Diagnostic::error(format!(
                        "cannot read captured logical source {}: {error}",
                        path.display()
                    ))
                    .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid)
                })
        };
        let loaded = if paths.len() >= 16 && worker_budget::current_workers() > 1 {
            paths
                .par_iter()
                .enumerate()
                .map(load_one)
                .collect::<Result<Vec<_>, _>>()
                .map_err(|error| vec![error])?
        } else {
            paths
                .iter()
                .enumerate()
                .map(load_one)
                .collect::<Result<Vec<_>, _>>()
                .map_err(|error| vec![error])?
        };
        // `SourceInput` formats parse diagnostics against these private IDs.
        // Private IDs never enter checked sources; adoption rebinds the cached
        // parse to admitted coordinates first.
        let mut parsed: Vec<Option<Arc<RetainedSourceParse>>> = loaded
            .iter()
            .map(|file| catalogue.lookup_cached_parse(&file.path, &file.source))
            .collect();
        let table_lookup_indices: Vec<usize> = parsed
            .iter()
            .enumerate()
            .filter_map(|(i, unit)| unit.is_none().then_some(i))
            .collect();
        if !table_lookup_indices.is_empty() {
            let lookup_keys: Vec<(PathBuf, Arc<str>)> = table_lookup_indices
                .iter()
                .map(|&i| (loaded[i].path.clone(), Arc::clone(&loaded[i].source)))
                .collect();
            for (i, retained) in table_lookup_indices
                .into_iter()
                .zip(super::parsed_unit_table::lookup_parsed_units(&lookup_keys))
            {
                if let Some(unit) = retained {
                    parsed[i] = Some(unit);
                }
            }
        }
        let missing: Vec<usize> = parsed
            .iter()
            .enumerate()
            .filter_map(|(i, unit)| unit.is_none().then_some(i))
            .collect();
        if !missing.is_empty() {
            let inputs = missing.iter().map(|&i| loaded[i].clone()).collect();
            let freshly_parsed = source_compiler::SourceInput(inputs)
                .into_parsed_units(&mut CompileTimings::default())?;
            let mut to_retain = Vec::with_capacity(missing.len());
            for (i, unit) in missing.into_iter().zip(freshly_parsed) {
                let unit = Arc::new(unit);
                to_retain.push((
                    loaded[i].path.clone(),
                    Arc::clone(&loaded[i].source),
                    Arc::clone(&unit),
                ));
                parsed[i] = Some(unit);
            }
            super::parsed_unit_table::retain_parsed_units(to_retain);
        }
        let mut result = Self {
            filesystem: filesystem.clone(),
            excluded_paths: excluded_paths.to_vec(),
            units: Vec::with_capacity(parsed.len()),
            by_path: Vec::new(),
        };
        for (path, unit) in paths.into_iter().zip(parsed) {
            let unit = unit.expect("each logical source has its parsed unit");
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
        Ok(result)
    }

    fn contains_path(&self, path: &Path) -> bool {
        self.by_path
            .binary_search_by(|unit| self.units[*unit as usize].path.as_path().cmp(path))
            .is_ok()
    }

    fn retained(&self, path: &Path) -> Option<&Arc<RetainedSourceParse>> {
        let position = self
            .by_path
            .binary_search_by(|unit| self.units[*unit as usize].path.as_path().cmp(path))
            .ok()?;
        self.units[self.by_path[position] as usize].syntax.as_ref()
    }

    fn take_retained(&mut self, path: &Path) -> Option<Arc<RetainedSourceParse>> {
        let position = self
            .by_path
            .binary_search_by(|unit| self.units[*unit as usize].path.as_path().cmp(path))
            .ok()?;
        self.units[self.by_path[position] as usize].syntax.take()
    }
}

/// Returns the cached parse for `path` if an owner's inventory holds it.
/// Callers reuse it only when bytes match (`SourceInput::append_reusing`).
#[cfg_attr(not(test), allow(dead_code))]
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
        .filter(|owner| path.starts_with(&owner.root))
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

    fn owner_with_build_file(file: &str) -> Vec<RegisteredPackageRoot> {
        let root = capture_root();
        let mut owners = Vec::new();
        RegisteredPackageRoot::for_root(&mut owners, &root)
            .build_files
            .insert(root.join(file));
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
                vec![],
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
        for selected in ["units/units.omg", "prepare.omg"] {
            assert_eq!(
                owners
                    .operator_family_sources(
                        &root,
                        &root.join(selected),
                        &filesystem,
                        vec![root.join("child")],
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
    fn owner_inventory_refreshes_when_capture_or_exclusions_change() {
        let first = captured(&[("one.omg", "public data One {}")]);
        let second = captured(&[
            ("hidden/one.omg", "public data One {}"),
            ("two.omg", "public data Two {}"),
            ("child/three.omg", "public data Three {}"),
        ]);
        let root = &capture_root();
        let mut owners = Vec::<RegisteredPackageRoot>::new();
        for (filesystem, excluded, present, absent) in [
            (&first, vec![], "one.omg", "two.omg"),
            (&second, vec![], "child/three.omg", "one.omg"),
            (
                &second,
                vec![root.join("child")],
                "two.omg",
                "child/three.omg",
            ),
            (&second, vec![], "child/three.omg", "one.omg"),
        ] {
            let inventory = owner_inventory(
                &mut owners,
                root,
                filesystem,
                excluded,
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
