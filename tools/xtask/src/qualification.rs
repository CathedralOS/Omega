/*
Bounded, exact-source compiler qualification (`mbx xtask qualify`).

We verify a clean, committed checkout end to end and retain every piece of
evidence in a fresh `--output` directory:

1. Record `source-before.json`, refuse any uncommitted tracked changes, audit
   `optimization_inventory`, and archive `HEAD` to `source.zip` with its SHA-256.
2. Run the Rust optimizer, proof, wire, selector, and published-object suites
   (`optimizer::verify`).
3. Build and digest-pin the current-source producer (`producer::prepare`).
4. Run the seeded differential arithmetic check and the Omega verifier suites
   (`bridge::verify`) on the producer host (even when `--target` is Wasm).
5. Verify each requested sample (1..=200 exact `samples/...` paths) via
   `samples::verify_sample`, requiring `pass (`, `rejected`, or `incomplete`.
6. Re-verify the producer binary and compare `source-after.json` against
   `source-before.json` so any mid-run source or binary mutation fails the run.

Also exposes `qualify arithmetic <omega-path> <new-dir> [seed]` to run the
focused differential arithmetic check against a caller-selected compiler.
*/

/*
Scope boundary:

Full qualification refuses dirty working trees, existing output directories,
duplicate or path-escaping sample selections, more than `SELECTION_BUDGET`
(200) samples per request, and positive samples that lack a host `ProgramEntry`
or authored `// Expected exit:`. The focused `arithmetic` subcommand keeps its
evidence separate because it trusts a caller-supplied compiler binary.
*/

use std::collections::BTreeSet;
use std::fs;
use std::path::{Component, Path, PathBuf};
use std::process::{Command, Stdio};

use serde_json::json;

use crate::{execution, producer, samples};
mod bridge;
mod optimizer;

/// The most sample programs one request may name.
const SELECTION_BUDGET: usize = 200;

fn exact_paths(text: &str, prefix: &str) -> Result<Vec<String>, String> {
    let mut paths = BTreeSet::new();
    for value in text.split(',') {
        let value = value.trim();
        if value.is_empty()
            || !value.starts_with(prefix)
            || value.contains('\\')
            || value.split('/').any(|part| matches!(part, "" | "." | ".."))
            || Path::new(value)
                .components()
                .any(|p| !matches!(p, Component::Normal(_)))
        {
            return Err(format!("expected an exact {prefix} path, got {value:?}"));
        }
        if !paths.insert(value.to_owned()) {
            return Err(format!("duplicate requested path: {value}"));
        }
    }
    Ok(paths.into_iter().collect())
}

fn execute(
    root: &Path,
    directory: &Path,
    selection: &[String],
    target: &str,
) -> Result<(), String> {
    let source = producer::source_identity(root)?;
    execution::write_json(&directory.join("source-before.json"), &source)?;
    if source["tracked_changes"] != "" {
        return Err("qualification requires a clean committed source tree".to_owned());
    }
    let inventory = crate::optimization_inventory::audit(root)?;
    execution::write_json(&directory.join("optimization-inventory.json"), &inventory)?;
    let archive = directory.join("source.zip");
    let status = execution::run(
        Command::new("git")
            .args(["archive", "--format=zip", "-o"])
            .arg(&archive)
            .arg("HEAD")
            .current_dir(root)
            .stdin(Stdio::null()),
        directory,
        "source-archive",
    )?;
    if !status.success() {
        return Err("could not retain exact source archive".to_owned());
    }
    execution::write_json(
        &directory.join("source-archive-metadata.json"),
        &json!({"source": source, "path": archive, "sha256": execution::digest(&archive)?}),
    )?;
    optimizer::verify(root, directory)?;
    let prepared = producer::prepare(root, &directory.join("producer"))?;
    let library = root.join("source/library");
    let result = (|| {
        prepared.verify()?;
        bridge::verify(root, directory, &prepared.cli, producer::host_target())?;
        let mut failures = Vec::new();
        let mut observations = Vec::new();
        for path in selection {
            let project = samples::project_at(&root.join(path), root)?;
            prepared.verify()?;
            let result = samples::verify_sample(
                &prepared.cli,
                &library,
                &project,
                target,
                &directory.join("samples").join(path),
            );
            match result {
                Ok(state)
                    if state.starts_with("pass (")
                        || matches!(state.as_str(), "rejected" | "incomplete") =>
                {
                    observations.push(json!({"project": path, "outcome": state}))
                }
                Ok(state) => {
                    failures.push(format!("{path} did not execute: {state}"));
                    observations.push(json!({"project": path, "error": state}));
                }
                Err(error) => {
                    failures.push(format!("{path}: {error}"));
                    observations.push(json!({"project": path, "error": error}));
                }
            }
        }
        execution::write_json(&directory.join("sample-rows.json"), &observations)?;
        if failures.is_empty() {
            Ok(())
        } else {
            Err(failures.join("\n"))
        }
    })();
    let verified = prepared.verify();
    let after = producer::source_identity(root)?;
    execution::write_json(&directory.join("source-after.json"), &after)?;
    let mut errors = Vec::new();
    if let Err(error) = result {
        errors.push(error);
    }
    if let Err(error) = verified {
        errors.push(error);
    }
    if source != after {
        errors.push(
            "source changed during qualification; before/after identities retained".to_owned(),
        );
    }
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors.join("; "))
    }
}

const ARITHMETIC_USAGE: &str =
    "mbx xtask qualify arithmetic <omega-path> <new-directory> [decimal-seed]";

// The focused run uses a caller-selected compiler. Keep its evidence distinct
// from full qualification, which prepares and verifies its own producer.
fn arithmetic_run(root: &Path, args: &[String]) -> Result<(), String> {
    let (cli, output, seed) = match args {
        [cli, output] => (cli, output, bridge::arithmetic::DEFAULT_SEED),
        [cli, output, seed] => (
            cli,
            output,
            seed.parse::<u64>()
                .map_err(|_| "expected a decimal u64 seed")?,
        ),
        _ => return Err(ARITHMETIC_USAGE.to_owned()),
    };
    let host = producer::host_target();
    if host == "unsupported" {
        return Err("arithmetic comparison requires a hosted target".to_owned());
    }
    let cli = fs::canonicalize(cli).map_err(|error| format!("{cli}: {error}"))?;
    let directory = std::path::absolute(output).map_err(|error| error.to_string())?;
    fs::create_dir(&directory).map_err(|error| format!("reserve {output}: {error}"))?;
    execution::write_json(
        &directory.join("arithmetic-request.json"),
        &json!({
            "host": host, "seed": seed, "cli": cli, "sha256": execution::digest(&cli)?
        }),
    )?;
    println!(
        "Arithmetic comparison on {host} with seed {seed} in {}",
        directory.display()
    );
    bridge::arithmetic::verify(root, &directory, &cli, host, seed)?;
    println!("Arithmetic comparisons passed with optimizations enabled and disabled");
    Ok(())
}

pub fn run(args: &[String]) -> Result<(), u8> {
    let result = (|| {
        let root = crate::repository::current()?;
        if args.first().is_some_and(|command| command == "arithmetic") {
            return arithmetic_run(&root, &args[1..]);
        }
        let mut selection = Vec::new();
        let mut directory = None;
        let mut target = producer::host_target().to_owned();
        let mut argument_index = 0;
        let mut options = BTreeSet::new();
        while argument_index < args.len() {
            if matches!(args[argument_index].as_str(), "--help" | "-h") {
                println!(
                    "usage: mbx xtask qualify --samples samples/path,... --output <new-directory> [--target <host>]\n       {ARITHMETIC_USAGE}"
                );
                return Ok(());
            }
            let option = args[argument_index].as_str();
            if !options.insert(option) {
                return Err(format!("duplicate qualification option: {option}"));
            }
            argument_index += 1;
            let option_value = args
                .get(argument_index)
                .ok_or_else(|| format!("{option} requires a value"))?;
            match option {
                "--samples" => selection = exact_paths(option_value, "samples/")?,
                "--target" => target = option_value.clone(),
                "--output" => directory = Some(PathBuf::from(option_value)),
                _ => return Err(format!("unknown qualification option: {option}")),
            }
            argument_index += 1;
        }
        let count = selection.len();
        if count == 0 || count > SELECTION_BUDGET {
            return Err(
                "request 1 through 200 exact programs before preparing a producer".to_owned(),
            );
        }
        let wasm_target = samples::is_wasm_target(&target);
        if (target != producer::host_target() && !wasm_target) || target == "unsupported" {
            return Err(format!(
                "requested {target} does not match this hosted executor or a supported Wasm target"
            ));
        }
        if wasm_target {
            samples::discover_wasmtime().map_err(|reason| {
                format!("wasmtime unavailable for --target {target}: {reason}")
            })?;
        }
        for path in &selection {
            let project = samples::project_at(&root.join(path), &root)?;
            let entry = project
                .entry
                .as_deref()
                .ok_or_else(|| format!("{path}: missing entry"))?;
            if project.role == "intended-invalid" {
                if project.rejection.is_empty() && project.rejection_any.is_empty() {
                    return Err(format!("{path}: missing intended-rejection fragments"));
                }
            } else if !project.expects_incomplete()
                && (!matches!(project.role.as_str(), "program" | "example")
                    || !samples::bound_targets(&project.directory)?.contains(&target)
                    || samples::parse_header_oracle(entry)?.0.is_none())
            {
                return Err(format!(
                    "{path}: requires a host ProgramEntry and authored Expected exit"
                ));
            }
        }
        let directory = directory.ok_or("--output is required")?;
        let directory = if directory.is_absolute() {
            directory
        } else {
            root.join(directory)
        };
        if directory.exists() {
            return Err(format!(
                "{} already exists; retain each execution separately",
                directory.display()
            ));
        }
        fs::create_dir_all(directory.parent().ok_or("output has no parent")?)
            .map_err(|e| e.to_string())?;
        fs::create_dir(&directory)
            .map_err(|e| format!("reserve new output {}: {e}", directory.display()))?;
        execution::write_json(
            &directory.join("request.json"),
            &json!({"target": target, "selection": {"samples": selection}}),
        )?;
        let outcome = execute(&root, &directory, &selection, &target);
        execution::write_json(
            &directory.join("summary.json"),
            &json!({"success": outcome.is_ok(), "error": outcome.as_ref().err(), "target": target, "requested_programs": count}),
        )?;
        outcome
    })();
    result.map_err(|error| {
        eprintln!("qualify: {error}");
        1u8
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn rejects_ambiguous_and_escaping_requests() {
        assert!(exact_paths("samples/a", "samples/").is_ok());
        assert!(exact_paths("samples/a/../b", "samples/").is_err());
        assert!(exact_paths("samples/a,samples/a", "samples/").is_err());
        assert!(exact_paths("/samples/a", "samples/").is_err());
    }
}
