// Console adapter for `omega packages graph`: evaluates one or more
// `build.omg` roots via `OfflineCheckBatch` / `open_check_subjects` and
// prints their deterministic package dependency closures in TSV format.

use crate::arguments::packages::GraphArguments;
use package_compilation::PackageCompilationInputs;
use package_compilation::build_declarations::DependencyPurpose;
use package_compilation::build_execution::BuildSnapshotRequest;
use package_manager::project::{
    CheckSubject, GraphSubject, OfflineCheckBatch, RootBuildInputs, open_graph_subjects,
};
use std::fmt::Write as _;
use std::io::Write as _;
use std::path::{Component, Path};

pub(crate) fn run_graph(request: GraphArguments) {
    match emit_graph(&request) {
        Ok(report) => {
            let stdout = std::io::stdout();
            let mut lock = stdout.lock();
            if let Err(error) = lock.write_all(report.as_bytes()) {
                eprintln!("failed to write package graph: {error}");
                std::process::exit(1);
            }
        }
        Err(error) => {
            eprintln!("{error}");
            std::process::exit(1);
        }
    }
}

fn emit_graph(request: &GraphArguments) -> Result<String, String> {
    let canonical_root = match &request.root {
        Some(root) => Some(root.canonicalize().map_err(|error| error.to_string())?),
        None => None,
    };
    let scratch = platform_custody::temporary_directory::TemporaryDirectory::create(
        "omega-packages-graph",
        false,
    )
    .map_err(|error| error.to_string())?;

    let mut report_buffer = String::new();
    let _ = writeln!(report_buffer, "TARGETS\t{}", request.targets.len());
    for (target_index, target) in request.targets.iter().enumerate() {
        let _ = writeln!(
            report_buffer,
            "TARGET\t{target_index}\t{}",
            target.target_name()
        );
    }

    let mut batch = (request.entries.len() > 1).then(OfflineCheckBatch::default);
    for (entry_index, entry_path) in request.entries.iter().enumerate() {
        let candidate = match &canonical_root {
            Some(root) => root.join(entry_path),
            None => entry_path.clone(),
        };
        let canonical_entry = match candidate.canonicalize() {
            Ok(path) => path,
            Err(error) => {
                let reason = format!("{}: {error}", entry_path.display());
                let _ = writeln!(
                    report_buffer,
                    "ENTRY_OPEN_ERR\t{entry_index}\t{}\t{}",
                    escape_tsv(&entry_path.display().to_string()),
                    escape_tsv(&reason)
                );
                if let Some(active_batch) = &mut batch {
                    *active_batch = OfflineCheckBatch::default();
                }
                let _ = writeln!(report_buffer, "ENTRY_END\t{entry_index}\t0");
                continue;
            }
        };
        let entry_directory = scratch.path().join(entry_index.to_string());
        std::fs::create_dir(&entry_directory).map_err(|error| error.to_string())?;
        let snapshot = (request.profile.is_some() || !request.arguments.is_empty()).then(|| {
            BuildSnapshotRequest::for_activation(false)
                .with_invocation(request.profile.clone(), request.arguments.clone())
        });
        let inputs = RootBuildInputs {
            snapshot,
            ..Default::default()
        };
        let prior_reused = batch.as_ref().map_or(0, OfflineCheckBatch::reused_handoffs);
        let opened: Result<Vec<GraphSubject>, String> = match &mut batch {
            Some(active_batch) => active_batch
                .open(
                    &canonical_entry,
                    &request.targets,
                    &entry_directory,
                    inputs,
                    &|_| Ok(()),
                )
                .map(|iter| {
                    iter.map(|subject: CheckSubject| GraphSubject {
                        entry: subject.entry,
                        targets: subject.products.map(|products| {
                            let rows = request
                                .targets
                                .iter()
                                .map(|&target| {
                                    let result = products.settle_rechecks(target).and_then(|_| {
                                        let product = products.select(target)?;
                                        let pkg_inputs =
                                            product.package_inputs().cloned().ok_or_else(|| {
                                                vec![diagnostics::Diagnostic::error(
                                                    "no package inputs",
                                                )]
                                            })?;
                                        Ok(package_manager::project::GraphProduct {
                                            inputs: pkg_inputs,
                                            dependency_validation: product
                                                .evaluated()
                                                .dependency_validation
                                                .clone(),
                                        })
                                    });
                                    (target, result)
                                })
                                .collect();
                            package_manager::project::ProjectGraph(rows)
                        }),
                    })
                    .collect()
                })
                .map_err(format_messages),
            None => open_graph_subjects(
                &canonical_entry,
                &request.targets,
                true,
                false,
                &entry_directory,
                inputs,
                &|_| Ok(()),
            )
            .map_err(format_messages),
        };
        let mut reset_batch = false;
        match opened {
            Err(reason) => {
                let display_entry = strip_display(canonical_root.as_deref(), &canonical_entry);
                let _ = writeln!(
                    report_buffer,
                    "ENTRY_OPEN_ERR\t{entry_index}\t{}\t{}",
                    escape_tsv(&display_entry),
                    escape_tsv(&reason)
                );
                reset_batch = true;
            }
            Ok(subjects) if subjects.is_empty() => {
                let display_entry = strip_display(canonical_root.as_deref(), &canonical_entry);
                let _ = writeln!(
                    report_buffer,
                    "ENTRY_OPEN_ERR\t{entry_index}\t{}\t{}",
                    escape_tsv(&display_entry),
                    escape_tsv("Build produced no checkable subjects")
                );
                reset_batch = true;
            }
            Ok(subjects) => {
                for subject in subjects {
                    let subject_display = strip_display(canonical_root.as_deref(), &subject.entry);
                    let _ = writeln!(
                        report_buffer,
                        "SUBJECT_BEGIN\t{entry_index}\t{}",
                        escape_tsv(&subject_display)
                    );
                    match subject.targets {
                        Err(errors) => {
                            let reason = format_messages(errors);
                            let _ = writeln!(report_buffer, "SUBJECT_ERR\t{}", escape_tsv(&reason));
                            reset_batch = true;
                        }
                        Ok(graph) => {
                            for (target_index, &target) in request.targets.iter().enumerate() {
                                let _ = writeln!(
                                    report_buffer,
                                    "TARGET_BEGIN\t{target_index}\t{}",
                                    target.target_name()
                                );
                                let Some((_, target_result)) =
                                    graph.0.iter().find(|(profile, _)| *profile == target)
                                else {
                                    let _ =
                                        writeln!(report_buffer, "TARGET_ERR\tmissing target graph");
                                    reset_batch = true;
                                    let _ = writeln!(report_buffer, "TARGET_END");
                                    continue;
                                };
                                let graph_product = match target_result {
                                    Ok(selected) => selected,
                                    Err(errors) => {
                                        let _ = writeln!(
                                            report_buffer,
                                            "TARGET_ERR\t{}",
                                            escape_tsv(&format_messages(errors.clone()))
                                        );
                                        reset_batch = true;
                                        let _ = writeln!(report_buffer, "TARGET_END");
                                        continue;
                                    }
                                };
                                emit_closure(
                                    "main",
                                    None,
                                    &graph_product.inputs,
                                    canonical_root.as_deref(),
                                    &mut report_buffer,
                                );
                                for validation in &graph_product.dependency_validation {
                                    emit_closure(
                                        "validation",
                                        Some((&graph_product.inputs, validation.purpose)),
                                        &validation.inputs,
                                        canonical_root.as_deref(),
                                        &mut report_buffer,
                                    );
                                }
                                let _ = writeln!(report_buffer, "TARGET_END");
                            }
                        }
                    }
                    let _ = writeln!(report_buffer, "SUBJECT_END");
                }
            }
        }
        let reused_delta = if let Some(active_batch) = &mut batch {
            let delta = active_batch.reused_handoffs().saturating_sub(prior_reused);
            if reset_batch {
                *active_batch = OfflineCheckBatch::default();
            }
            delta
        } else {
            0
        };
        let _ = writeln!(report_buffer, "ENTRY_END\t{entry_index}\t{reused_delta}");
    }
    Ok(report_buffer)
}

fn emit_closure(
    kind: &str,
    parent: Option<(&PackageCompilationInputs, DependencyPurpose)>,
    inputs: &PackageCompilationInputs,
    canonical_root: Option<&Path>,
    report_buffer: &mut String,
) {
    match collect_closure_lines(kind, parent, inputs, canonical_root) {
        Ok(lines) => report_buffer.push_str(&lines),
        Err(reason) => {
            let _ = writeln!(report_buffer, "CLOSURE_ERR\t{}", escape_tsv(&reason));
        }
    }
}

fn collect_closure_lines(
    kind: &str,
    parent: Option<(&PackageCompilationInputs, DependencyPurpose)>,
    inputs: &PackageCompilationInputs,
    canonical_root: Option<&Path>,
) -> Result<String, String> {
    let mut nodes = Vec::new();
    for (key, path) in inputs.packages() {
        let physical = path
            .canonicalize()
            .map_err(|error| format!("cannot resolve {}: {error}", path.display()))?;
        let relative = match canonical_root {
            Some(root) => physical.strip_prefix(root).ok().map(normalize_lexical),
            None => Some(normalize_lexical(&physical)),
        };
        let physical_text = physical.display().to_string();
        let name = inputs.package_name(key).map(str::to_owned);
        nodes.push((key, relative, physical_text, name));
    }
    nodes.sort_unstable_by_key(|node| node.0);
    let index_of = |key| {
        nodes
            .binary_search_by_key(&key, |node| node.0)
            .map_err(|_| "unresolved evaluated dependency endpoint".to_owned())
    };
    let validation_owner = match parent {
        Some((caller, purpose)) => {
            let location = caller
                .package_root(caller.root())
                .ok_or_else(|| "missing validation owner".to_owned())?
                .canonicalize()
                .map_err(|error| error.to_string())?;
            let directory = match canonical_root {
                Some(root) => normalize_lexical(
                    location
                        .strip_prefix(root)
                        .map_err(|_| "validation owner outside repository".to_owned())?,
                ),
                None => normalize_lexical(&location),
            };
            let owner_name = caller
                .package_name(caller.root())
                .ok_or_else(|| "unnamed validation owner".to_owned())?
                .to_owned();
            let target_index = index_of(inputs.root())?;
            Some((directory, owner_name, purpose.name(), target_index))
        }
        None => None,
    };

    let mut edges = Vec::new();
    for purpose in DependencyPurpose::ALL {
        for edge in inputs.package_uses(purpose) {
            let caller = index_of(edge.requester())?;
            let target = index_of(edge.target())?;
            edges.push((caller, target, purpose.is_product(), purpose.name()));
        }
    }

    let mut lines = String::new();
    let _ = writeln!(lines, "CLOSURE_BEGIN\t{kind}");
    if let Some((directory, owner_name, purpose_name, target_index)) = validation_owner {
        let _ = writeln!(
            lines,
            "VALIDATION\t{}\t{}\t{purpose_name}\t{target_index}",
            escape_tsv(&directory),
            escape_tsv(&owner_name)
        );
    }
    for (node_index, (_, relative, physical_text, name)) in nodes.iter().enumerate() {
        let (outside_flag, path_field) = match relative {
            Some(relative_path) => (0u8, relative_path.as_str()),
            None => (1u8, physical_text.as_str()),
        };
        let (has_name, name_field) = match name.as_deref() {
            Some(text) => (1u8, text),
            None => (0u8, ""),
        };
        let _ = writeln!(
            lines,
            "NODE\t{node_index}\t{outside_flag}\t{}\t{has_name}\t{}",
            escape_tsv(path_field),
            escape_tsv(name_field)
        );
    }
    for (caller, target, is_product, purpose_name) in edges {
        let product_flag = u8::from(is_product);
        let _ = writeln!(
            lines,
            "EDGE\t{caller}\t{target}\t{product_flag}\t{purpose_name}"
        );
    }
    let _ = writeln!(lines, "CLOSURE_END");
    Ok(lines)
}

fn format_messages(errors: Vec<impl std::fmt::Display>) -> String {
    errors
        .iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join("\n")
}

fn strip_display(root: Option<&Path>, path: &Path) -> String {
    match root {
        Some(base) => path
            .strip_prefix(base)
            .unwrap_or(path)
            .display()
            .to_string(),
        None => path.display().to_string(),
    }
}

fn normalize_lexical(path: &Path) -> String {
    let mut parts = Vec::new();
    for component in path.components() {
        if let Component::Normal(segment) = component {
            parts.push(segment.to_string_lossy().into_owned());
        }
    }
    parts.join("/")
}

fn escape_tsv(text: &str) -> String {
    let mut escaped = String::with_capacity(text.len());
    for character in text.chars() {
        match character {
            '\\' => escaped.push_str("\\\\"),
            '\t' => escaped.push_str("\\t"),
            '\n' => escaped.push_str("\\n"),
            '\r' => escaped.push_str("\\r"),
            other => escaped.push(other),
        }
    }
    escaped
}
