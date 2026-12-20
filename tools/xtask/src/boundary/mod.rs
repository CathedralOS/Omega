/*
We enforce the repository's compiler and runtime architecture boundaries from
`mbx xtask check-boundary`. The entry point runs in three modes:

- Default (full audit): runs `optimization_inventory::audit`, queries
  `cargo metadata --no-deps --format-version 1` for workspace path edges, and
  checks Rust pipeline layout and stage ordering (`linear_pipeline`), driver
  entry ownership (`driver_calls`), direct forbidden dependencies and obsolete
  allowances (`forbidden_rules`, `native_stages`), `Psi` IR module ownership
  (`psi_ir`), cross-pipeline firewalls (`pipeline_dependency_violations`),
  Omega-written subsystem graphs and pipeline layout (`source_graph`,
  `source_packages`, `source_pipeline`), single-form stage arities, a single
  parallel scan of `source-rust/` for retired calls and spellings, and
  transitive Cargo reachability across native forms and `PERMITTED_OWNERS`.
- `--ownership`: stops after `source_violations`, covering ownership, layout,
  and stage-reader checks without the Rust text scan or transitive native-form
  walks.
- `--evaluate <build.omg>...`: runs the real package planner (`evaluated`) on
  concrete subsystem roots. Because only this mode needs the planner crate, it
  lives behind the `evaluated-boundary` Cargo feature and re-execs `mbx` when
  invoked from a default `xtask` binary.
*/

/*
Scope boundary: for Rust crates we inspect Cargo's declared path dependencies
(normal, build, optional, and target-specific) plus `syn`/lexical source scans;
we do not run `rustc` or build call graphs, and most production rules ignore
`dev` dependencies (except product issuers, `_recycling`, and source/Psi tests
importing native compilation). For Omega packages under `source/subsystems/`,
the default pass resolves static `use` statements and literal `build.omg`
registrations only; dynamic or profile-selected `build.omg` graphs require
`--evaluate`.
*/

mod dependencies;
mod driver_calls;
#[cfg(feature = "evaluated-boundary")]
mod evaluated;
mod files;
mod linear_pipeline;
mod native_stages;
mod package_dirs;
mod paths;
mod psi_ir;
mod representations;
mod rust_audit;
mod source_graph;
mod source_packages;
mod source_pipeline;
mod subsystems;
#[cfg(test)]
mod tests;

use dependencies::*;
use files::*;
use package_dirs::SOURCE_PACKAGE_DIRS;
use paths::*;
use rust_audit::*;
use std::path::Path;
use std::process::Command;
use subsystems::*;

fn under(relative: &str, owners: &[&str]) -> bool {
    owners.iter().any(|owner| {
        owner.is_empty()
            || relative == *owner
            || relative
                .strip_prefix(owner)
                .is_some_and(|rest| rest.starts_with('/'))
    })
}

fn normalize_lexical(path: &Path) -> String {
    let mut parts: Vec<String> = Vec::new();
    for component in path.components() {
        match component {
            std::path::Component::ParentDir => {
                parts.pop();
            }
            std::path::Component::CurDir => {}
            std::path::Component::Normal(name) => {
                parts.push(name.to_string_lossy().into_owned());
            }
            _ => {}
        }
    }
    parts.join("/")
}

pub fn run(args: &[String]) -> Result<(), u8> {
    if matches!(args.first(), Some(flag) if flag == "--evaluate") {
        #[cfg(feature = "evaluated-boundary")]
        return evaluated::run(&args[1..]);
        #[cfg(not(feature = "evaluated-boundary"))]
        {
            // Only the invocation that executes Build needs the production planner.
            let status = Command::new("mbx")
                .args([
                    "run",
                    "--release",
                    "-p",
                    "xtask",
                    "--features",
                    "evaluated-boundary",
                    "--",
                    "check-boundary",
                ])
                .args(args)
                .status()
                .map_err(|error| {
                    eprintln!("cannot launch evaluated boundary check: {error}");
                    2
                })?;
            return if status.success() { Ok(()) } else { Err(1) };
        }
    }
    let ownership_only = match args {
        [] => false,
        [flag] if flag == "--ownership" => true,
        _ => {
            eprintln!(
                "usage: mbx xtask check-boundary [--ownership | --evaluate <build.omg>... [--target <name> | --all-hosted] [--profile <name>] [-- <build args>...]]"
            );
            return Err(2);
        }
    };
    let root = crate::repo_root()?;
    crate::optimization_inventory::audit(&root).map_err(|error| {
        eprintln!("optimization inventory: {error}");
        1
    })?;
    let output = Command::new("cargo")
        .args(["metadata", "--no-deps", "--format-version", "1"])
        .current_dir(&root)
        .output();
    let output = match output {
        Ok(output) if output.status.success() => output,
        Ok(output) => {
            eprintln!(
                "native boundary could not be checked: {}",
                String::from_utf8_lossy(&output.stderr).trim()
            );
            return Err(2);
        }
        Err(error) => {
            eprintln!("native boundary could not be checked: {error}");
            return Err(2);
        }
    };
    let metadata: Metadata = match serde_json::from_slice(&output.stdout) {
        Ok(metadata) => metadata,
        Err(error) => {
            eprintln!("native boundary could not be checked: {error}");
            return Err(2);
        }
    };

    let check_all = || -> Result<Vec<String>, String> {
        let mut violations = linear_pipeline::layout_violations(&root)?;
        violations.extend(linear_pipeline::violations(&metadata)?);
        violations.extend(driver_calls::violations(&root)?);
        let rules = forbidden_rules();
        violations.extend(forbidden_dependency_violations(&metadata, &rules)?);
        violations.extend(stale_allowance_violations(&metadata, &rules)?);
        violations.extend(psi_ir::violations(&root)?);
        violations.extend(pipeline_dependency_violations(&metadata)?);
        violations.extend(source_violations(&root));
        if ownership_only {
            return Ok(violations);
        }
        violations.extend(single_form_entry_violations(&root));
        violations.extend(source_rust_audit_violations(&root));
        violations.extend(representations::violations(&metadata)?);
        violations.extend(runtime_violations(&metadata)?);
        Ok(violations)
    };

    match check_all() {
        Ok(violations) if violations.is_empty() && ownership_only => {
            println!("compiler ownership and stage-reader checks pass");
            Ok(())
        }
        Ok(violations) if violations.is_empty() => {
            println!(
                "native/runtime boundaries: source-free dependencies, ownership and representation checks pass"
            );
            Ok(())
        }
        Ok(violations) => {
            println!("native/runtime architecture violations:");
            for violation in violations {
                println!("{violation}");
            }
            Err(1)
        }
        Err(error) => {
            eprintln!("native boundary could not be checked: {error}");
            Err(2)
        }
    }
}
