/*
Support submodule of `boundary` that indexes `build.omg` package roots under
`source/subsystems/`, validates direct registrations, cycles, and nested-root
overlaps, and checks cross-subsystem dependency grants.
*/
mod contracts;

use super::{SOURCE_PACKAGE_DIRS, source_graph::Module, source_pipeline, under};
use std::collections::VecDeque;
use std::path::Path;

// An import whose target sits under a different `build.omg` root than its
// declared provider; only an error if some Build root activates both packages.
struct NestedImport<'source> {
    consumer: usize, // Index in `Packages.0` of the importing package.
    child: usize,    // Index in `Packages.0` of the nested package owning `target`.
    file: &'source str,
    line: usize,
    target: String,
}

struct Package<'source> {
    directory: &'source str,
    manifest: &'source Module,
}

// Sorted by `Package.directory` so `index()` can binary-search.
pub(super) struct Packages<'source>(Vec<Package<'source>>);

impl<'source> Packages<'source> {
    pub(super) fn collect(files: &'source [Module]) -> Self {
        let mut packages: Vec<_> = files
            .iter()
            .filter_map(|manifest| {
                let directory = manifest.file.strip_suffix("/build.omg")?;
                Some(Package {
                    directory,
                    manifest,
                })
            })
            .collect();
        packages.sort_unstable_by_key(|package| package.directory);
        Self(packages)
    }

    fn index(&self, directory: &str) -> Option<usize> {
        self.0
            .binary_search_by(|package| package.directory.cmp(directory))
            .ok()
    }

    fn owner(&self, file: &str) -> Option<usize> {
        Path::new(file)
            .ancestors()
            .skip(1)
            .find_map(|parent| self.index(parent.to_str()?))
    }

    pub(super) fn name(&self, directory: &str) -> Option<&str> {
        self.index(directory)
            .and_then(|index| self.0[index].manifest.product.as_deref())
            .or_else(|| catalog_name(directory))
    }

    pub(super) fn provider(&self, file: &str, name: &str) -> Option<&str> {
        let owner = &self.0[self.owner(file)?];
        let mut matches = owner
            .manifest
            .paths
            .iter()
            .filter(|edge| self.name(&edge.directory) == Some(name));
        let first = matches.next()?;
        matches.next().is_none().then_some(first.directory.as_str())
    }

    pub(super) fn validate(&self, modules: &[Module], violations: &mut Vec<String>) {
        let mut edges = vec![Vec::new(); self.0.len()];
        let mut nested = Vec::new();
        for (index, package) in self.0.iter().enumerate() {
            let file = &package.manifest.file;
            if let Some(name) = package.manifest.product.as_deref()
                && let Some(&(canonical, _)) = SOURCE_PACKAGE_DIRS
                    .iter()
                    .find(|(_, reserved)| *reserved == name)
                && package.directory != canonical
            {
                violations.push(format!(
                    "{file}: package `{name}` is owned by `{canonical}`"
                ));
            }
            if package.manifest.product.is_none() {
                violations.push(format!("{file}: missing unambiguous package declaration"));
            }
            for edge in &package.manifest.paths {
                if let Some(target) = self.index(&edge.directory) {
                    edges[index].push(target);
                } else if !under(&edge.directory, &["source/foundation", "source/library"])
                    || catalog_name(&edge.directory).is_none()
                {
                    violations.push(format!(
                        "{file}:{}: unresolved Build package path `{}`",
                        edge.site, edge.directory
                    ));
                }
                if let Some(name) = self.name(&edge.directory)
                    && self.provider(file, name).is_none()
                {
                    violations.push(format!(
                        "{file}:{}: ambiguous direct dependency `{name}`",
                        edge.site
                    ));
                }
            }
        }
        for module in modules {
            let file = &module.file;
            let Some(owner) = self.owner(file) else {
                violations.push(format!("{file}: no enclosing build.omg"));
                continue;
            };
            let root = self.0[owner].directory;
            for import in &module.imports {
                let (provider, directory) = match import.package.as_deref() {
                    Some("omega") => continue,
                    Some(name) => {
                        let Some(directory) = self.provider(file, name) else {
                            violations.push(format!("{file}:{}: no unique direct registration for `{{{name}}}` in {root}/build.omg", import.line));
                            continue;
                        };
                        let Some(provider) = self.index(directory) else {
                            continue;
                        };
                        source_pipeline::check_package_import(
                            file,
                            import.line,
                            directory,
                            violations,
                        );
                        (provider, directory)
                    }
                    None => (owner, root),
                };
                let target = format!("{directory}/{}", import.path);
                if modules
                    .binary_search_by(|module| module.file.cmp(&target))
                    .is_err()
                {
                    violations.push(format!(
                        "{file}:{}: unresolved import `{target}`",
                        import.line
                    ));
                }
                // A named file below an independent build is legal. It only
                // overlaps when the same Build also acquires the nested package.
                if let Some(actual) = self.owner(&target)
                    && actual != provider
                {
                    nested.push(NestedImport {
                        consumer: owner,
                        child: actual,
                        file,
                        line: import.line,
                        target,
                    });
                }
            }
        }
        self.check_paths(&edges, nested, violations);
    }

    fn check_paths(
        &self,
        edges: &[Vec<usize>],
        mut nested: Vec<NestedImport<'_>>,
        violations: &mut Vec<String>,
    ) {
        // `usize::MAX` marks unvisited nodes in the current BFS; `parents[start] = start`
        // anchors path reconstruction back to the root package.
        let mut parents = vec![usize::MAX; edges.len()];
        let mut queue = VecDeque::new();
        for (start, package) in self.0.iter().enumerate() {
            if edges[start].is_empty() {
                continue;
            }
            parents.fill(usize::MAX);
            parents[start] = start;
            queue.push_back(start);
            while let Some(current) = queue.pop_front() {
                for &target in &edges[current] {
                    if target != start && parents[target] != usize::MAX {
                        continue;
                    }
                    let provider = self.0[target].directory;
                    if target == start || forbidden_path(package.directory, provider) {
                        let mut path = vec![provider];
                        let mut cursor = current;
                        while cursor != start {
                            path.push(self.0[cursor].directory);
                            cursor = parents[cursor];
                        }
                        path.push(package.directory);
                        path.reverse();
                        let reason = if target == start {
                            "dependency cycle"
                        } else {
                            "forbidden dependency chain"
                        };
                        violations.push(format!(
                            "{}: {reason}: {}",
                            package.manifest.file,
                            path.join(" -> ")
                        ));
                    }
                    if target != start {
                        parents[target] = current;
                        queue.push_back(target);
                    }
                }
            }
            // A sibling can activate the nested package through another
            // branch. Report each overlap once, with a witnessing root.
            nested.retain(|import| {
                if parents[import.consumer] == usize::MAX || parents[import.child] == usize::MAX {
                    return true;
                }
                violations.push(format!("{}:{}: import `{}` crosses active nested package root `{}` in `{}`; use its declared package",
                    import.file, import.line, import.target, self.0[import.child].directory, package.directory));
                false
            });
        }
    }
}

fn catalog_name(directory: &str) -> Option<&'static str> {
    SOURCE_PACKAGE_DIRS
        .iter()
        .find(|(path, _)| *path == directory)
        .map(|&(_, name)| name)
}

fn forbidden_path(consumer: &str, provider: &str) -> bool {
    const SOURCE: &str = "source/subsystems/source";
    const FRONTEND: &str = "source/subsystems/compiler/source-to-psi";
    const NATIVE: &str = "source/subsystems/compiler/psi-to-code";
    const INTERPRETER: &str = "source/subsystems/interpreter";
    const PSI: &str = "source/subsystems/compiler/psi";
    const PACKAGES: &str = "source/subsystems/package-manager";
    // External foundation and library packages can appear in the evaluated
    // graph. Retain them as intermediate nodes without treating them as stages.
    if !under(provider, &["source/subsystems"]) {
        return false;
    }
    if source_pipeline::forbidden_stage_edge(consumer, provider) {
        return true;
    }
    if under(consumer, &[PSI]) {
        under(provider, &[SOURCE, FRONTEND, NATIVE, INTERPRETER, PACKAGES])
    } else if under(consumer, &[NATIVE]) {
        under(provider, &[SOURCE, FRONTEND, INTERPRETER, PACKAGES])
    } else if under(consumer, &[FRONTEND]) {
        under(provider, &[NATIVE, INTERPRETER, PACKAGES])
    } else if under(consumer, &[SOURCE]) {
        !under(provider, &[SOURCE])
    } else if under(consumer, &[PACKAGES]) {
        under(provider, &[SOURCE, FRONTEND, NATIVE, INTERPRETER])
    } else if under(consumer, &[INTERPRETER]) {
        under(provider, &[SOURCE, FRONTEND, NATIVE])
    } else {
        false
    }
}

impl Packages<'_> {
    pub(super) fn permits_dependency(
        &self,
        file: &str,
        dependency: &str,
        imported: Option<&str>,
    ) -> bool {
        // Only an assembling package can import its registered children.
        // Its grants do not extend to other packages inside that directory.
        let owner = self.owner(file).map(|index| self.0[index].directory);
        let composition = match owner {
            Some(
                root @ ("source/subsystems/compiler/psi"
                | "source/subsystems/compiler/psi/semantics"
                | "source/subsystems/compiler/psi/semantics/proofs"
                | "source/subsystems/package-manager"
                | "source/subsystems/source"),
            ) => under(dependency, &[root]),
            Some(
                "source/subsystems/compiler/psi/artifact/wire"
                | "source/subsystems/compiler/psi/artifact/codec",
            ) => dependency.starts_with("source/subsystems/compiler/psi/artifact/wire/"),
            // The trust-boundary verifier composes canonical Psi packages under compiler/psi.
            Some("source/subsystems/compiler/psi/verify") => {
                dependency.starts_with("source/subsystems/compiler/psi/")
            }
            // Canonical Psi semantics verifiers compose leaf subpackages under compiler/psi/semantics
            // without pulling back the enclosing psi/semantics umbrella.
            Some(
                "source/subsystems/compiler/psi/semantics/verifiers/callables_packages_and_content_verifier"
                | "source/subsystems/compiler/psi/semantics/verifiers/dataflow_and_cells_verifier"
                | "source/subsystems/compiler/psi/semantics/verifiers/ownership_and_sync_verifier",
            ) => {
                dependency != "source/subsystems/compiler/psi/semantics"
                    && under(dependency, &["source/subsystems/compiler/psi/semantics"])
            }
            // The execution entry consumes saved Psi, never the writer's private publication records.
            Some(root @ "source/subsystems/interpreter") => {
                under(dependency, &[root])
                    || matches!(
                        dependency,
                        "source/subsystems/compiler/psi/artifact/codec"
                            | "source/subsystems/compiler/psi/artifact/wire"
                            | "source/subsystems/compiler/psi/artifact/declaration-encoding"
                            | "source/subsystems/compiler/psi/artifact/wire/codecs/structural/field_wire"
                            | "source/subsystems/compiler/psi/artifact/wire/codecs/structural/type_wire"
                    )
            }
            // Assemble directly registered children within one subsystem.
            // Resolve the parent through Build roots, not a path prefix. A
            // more specific subsystem contract still governs restricted leaves.
            Some(root)
                if under(
                    root,
                    &[
                        "source/subsystems/compiler/psi/semantics",
                        "source/subsystems/package-manager",
                    ],
                ) =>
            {
                self.index(dependency).is_some()
                    && self
                        .owner(dependency)
                        .is_some_and(|parent| self.0[parent].directory == root)
                    && [file, dependency].into_iter().all(|path| {
                        super::SOURCE_SUBSYSTEM_RULES
                            .iter()
                            .find(|(scope, _, _)| under(path, &[*scope]))
                            .is_some_and(|(scope, _, _)| {
                                matches!(
                                    *scope,
                                    "source/subsystems/compiler/psi"
                                        | "source/subsystems/package-manager"
                                )
                            })
                    })
            }
            // The interpreter facade composes canonical interpreter subpackages without pulling
            // back the enclosing interpreter umbrella or any compiler/source subsystem.
            Some("source/subsystems/interpreter/facade") => {
                dependency != "source/subsystems/interpreter"
                    && under(dependency, &["source/subsystems/interpreter"])
            }
            // The native driver consumes saved Psi artifacts alongside its canonical backend packages.
            Some(
                "source/subsystems/compiler/psi-to-code"
                | "source/subsystems/compiler/psi-to-code/driver/alpha_native_pipeline"
                | "source/subsystems/compiler/psi-to-code/driver/canonical_native_pipeline"
                | "source/subsystems/compiler/psi-to-code/driver/psiart_to_admitted_input"
                | "source/subsystems/compiler/psi-to-code/driver/saved_psi_to_native",
            ) => matches!(
                dependency,
                "source/subsystems/compiler/psi/artifact/codec"
                    | "source/subsystems/compiler/psi/artifact/wire"
            ),
            _ => false,
        };
        composition
            || owner
                .is_some_and(|consumer| contracts::permits(consumer, dependency, file, imported))
            || (under(file, &["source/subsystems/compiler/build"])
                && under(dependency, &["source/subsystems/compiler/build"]))
            || source_pipeline::local_dependency(file, dependency)
            || SHARED_INPUTS
                .iter()
                .any(|&(consumer, provider)| dependency == provider && under(file, &[consumer]))
    }
}

// Cross-owner data inputs are explicit. In particular, the build model and
// artifact store are leaf packages, not the Build driver or its evaluators.
const SHARED_INPUTS: &[(&str, &str)] = &[
    (
        "source/subsystems/compiler/source-to-psi",
        "source/subsystems/compiler/psi/layouts/geometry",
    ),
    (
        "source/subsystems/compiler/psi-to-code",
        "source/subsystems/compiler/psi/layouts/geometry",
    ),
    (
        "source/subsystems/compiler/source-to-psi/representations/typed-trees/type_records/type_system_indices",
        "source/subsystems/compiler/psi/semantics/default-integer-layouts",
    ),
    (
        "source/subsystems/compiler/source-to-psi/compile_time_invocations/fixed_layouts/reflection",
        "source/subsystems/compiler/psi/semantics/default-integer-layouts",
    ),
    (
        "source/subsystems/compiler/psi-to-code/targets/calling-conventions",
        "source/subsystems/compiler/psi/semantics/default-integer-layouts",
    ),
    (
        "source/subsystems/compiler/build/evaluation/host/requests",
        "source/subsystems/compiler/source-to-psi/representations/source-files/custody",
    ),
    (
        "source/subsystems/compiler/build/evaluation/host/requests",
        "source/subsystems/compiler/psi",
    ),
    (
        "source/subsystems/compiler/build",
        "source/subsystems/compiler/psi-to-code/targets/target",
    ),
    (
        "source/subsystems/compiler/build",
        "source/subsystems/compiler/psi/execution-inputs/target-layouts",
    ),
    (
        "source/subsystems/compiler/psi/artifact/wire",
        "source/subsystems/compiler/psi/semantics/execution/control-graph",
    ),
    (
        "source/subsystems/compiler/source-to-psi/driver/parse_source_batch",
        "source/subsystems/compiler/build/inputs/source/core-artifact-store",
    ),
    (
        "source/subsystems/compiler/source-to-psi/representations/evaluation-receipts",
        "source/subsystems/compiler/build/model",
    ),
    (
        "source/subsystems/package-manager/project/bundled-build-store",
        "source/subsystems/compiler/build/inputs/declarations/build-declarations-and-library",
    ),
    (
        "source/subsystems/package-manager/project/bundled-build-store",
        "source/subsystems/package-manager/source-acquisition/local",
    ),
    (
        "source/subsystems/interpreter/host/native-sponsor",
        "source/subsystems/interpreter/host/native-worker",
    ),
    (
        "source/subsystems/compiler/source-to-psi/pipeline/00_ingest/00_source-files-to-tokens",
        "source/subsystems/source/lexer-literals",
    ),
    (
        "source/subsystems/compiler/source-to-psi/source-syntax",
        "source/subsystems/source/lexer-literals",
    ),
];

#[test]
fn semantics_composes_immediate_children_without_granting_sibling_access() {
    let root = "source/subsystems/compiler/psi/semantics/invocations/calls";
    let solver = format!("{root}/callable-solver");
    let reachable = format!("{root}/callable-reachable");
    let detail = format!("{solver}/detail");
    let ram = "source/subsystems/compiler/psi/semantics/access/ram";
    let internal = format!("{ram}/internal");
    let manifests = [root, &solver, &reachable, &detail, ram, &internal].map(|directory| Module {
        file: format!("{directory}/build.omg"),
        imports: vec![],
        product: None,
        paths: vec![],
    });
    let packages = Packages::collect(&manifests);
    let entry = format!("{root}/calls_entrypoints.omg");
    assert!(packages.permits_dependency(&entry, &solver, Some("callable_solver.omg")));
    assert!(packages.permits_dependency(&format!("{root}/build.omg"), &reachable, None));
    assert!(!packages.permits_dependency(&format!("{solver}/build.omg"), &reachable, None));
    assert!(!packages.permits_dependency(&entry, &format!("{root}-other"), None));
    assert!(!packages.permits_dependency(&entry, &detail, None));
    assert!(packages.permits_dependency(&format!("{solver}/build.omg"), &detail, None));
    assert!(!packages.permits_dependency(&format!("{ram}/build.omg"), &internal, None));
}

#[test]
fn transaction_assembles_its_children_without_importing_review_or_compiler_packages() {
    let root = "source/subsystems/package-manager/transaction";
    let proposal = format!("{root}/planning-and-proposal");
    let compare = "source/subsystems/package-manager/review/compare";
    let compiler = "source/subsystems/compiler/psi/semantics";
    let manifests = [root, &proposal, compare, compiler].map(|directory| Module {
        file: format!("{directory}/build.omg"),
        imports: vec![],
        product: None,
        paths: vec![],
    });
    let packages = Packages::collect(&manifests);
    let file = format!("{root}/build.omg");
    assert!(packages.permits_dependency(&file, &proposal, None));
    assert!(!packages.permits_dependency(&file, compare, None));
    assert!(!packages.permits_dependency(&file, compiler, None));
}

#[test]
fn fixed_layout_consumers_share_integer_geometry_without_opening_semantics() {
    let root = "source/subsystems/compiler/source-to-psi/compile_time_invocations/fixed_layouts";
    let reflection = format!("{root}/reflection");
    let schema = format!("{root}/schema");
    let semantics = "source/subsystems/compiler/psi/semantics";
    let integers = format!("{semantics}/default-integer-layouts");
    let indices = "source/subsystems/compiler/source-to-psi/representations/typed-trees/type_records/type_system_indices".to_owned();
    let manifests = [&reflection, &schema, &indices, &integers].map(|directory| Module {
        file: format!("{directory}/build.omg"),
        imports: vec![],
        product: None,
        paths: vec![],
    });
    let packages = Packages::collect(&manifests);
    for (consumer, module) in [
        (&reflection, "reflection.omg"),
        (&indices, "typed_syntax_side_table.omg"),
    ] {
        let file = format!("{consumer}/build.omg");
        assert!(packages.permits_dependency(&file, &integers, None));
        assert!(packages.permits_dependency(
            &format!("{consumer}/{module}"),
            &integers,
            Some("default_integer_layouts.omg")
        ));
        assert!(!packages.permits_dependency(&file, semantics, None));
    }
    assert!(!packages.permits_dependency(&format!("{schema}/build.omg"), &integers, None));
}
