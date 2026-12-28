//! Observe the ordinary Linux hosted Build at the handoff to Product compilation.
use package_compilation::build_declarations::{BuildDeclaration, DependencyPurpose};
use package_manager::project::open_product;
use project_build::PlannedProduct;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use target::TargetProfile;

enum OutputMode {
    Plan {
        test_group_requests_out: Option<PathBuf>,
        dependency_reach_out: Option<PathBuf>,
    },
    TestGroupRequests,
    DependencyReach,
}

fn parse_args() -> Result<(PathBuf, PathBuf, OutputMode), String> {
    let usage = "expected SNAPSHOT OUTPUT [--test-group-requests|--dependency-reach|--test-group-requests-out PATH|--dependency-reach-out PATH]";
    let mut args = env::args_os().skip(1);
    let snapshot = PathBuf::from(args.next().ok_or(usage)?);
    let output = PathBuf::from(args.next().ok_or(usage)?);
    let mut standalone: Option<&'static str> = None;
    let mut test_group_requests_out = None;
    let mut dependency_reach_out = None;
    while let Some(flag) = args.next() {
        if flag == "--test-group-requests" {
            if standalone.is_some()
                || test_group_requests_out.is_some()
                || dependency_reach_out.is_some()
            {
                return Err(usage.into());
            }
            standalone = Some("test-group-requests");
        } else if flag == "--dependency-reach" {
            if standalone.is_some()
                || test_group_requests_out.is_some()
                || dependency_reach_out.is_some()
            {
                return Err(usage.into());
            }
            standalone = Some("dependency-reach");
        } else if flag == "--test-group-requests-out" {
            if standalone.is_some() || test_group_requests_out.is_some() {
                return Err(usage.into());
            }
            test_group_requests_out = Some(PathBuf::from(args.next().ok_or(usage)?));
        } else if flag == "--dependency-reach-out" {
            if standalone.is_some() || dependency_reach_out.is_some() {
                return Err(usage.into());
            }
            dependency_reach_out = Some(PathBuf::from(args.next().ok_or(usage)?));
        } else {
            return Err(usage.into());
        }
    }
    let mode = match standalone {
        Some("test-group-requests") => OutputMode::TestGroupRequests,
        Some("dependency-reach") => OutputMode::DependencyReach,
        _ => OutputMode::Plan {
            test_group_requests_out,
            dependency_reach_out,
        },
    };
    Ok((snapshot, output, mode))
}

fn collect_test_group_requests(
    product: &PlannedProduct,
    relative: &dyn Fn(&Path) -> Result<String, String>,
) -> Result<Vec<String>, String> {
    // At this boundary the Build has returned. Product typing later rejoins
    // the requirement and adapter in the selecting machine's Product scope.
    let evaluated = product.evaluated();
    let files = &product.source().parsed.files;
    let mut rows = Vec::new();
    for (ordinal, event) in evaluated
        .configuration
        .product_selection_requests
        .iter()
        .filter(|event| event.test_group.is_some())
        .enumerate()
    {
        let site = event.request.source_span;
        let author = event
            .selecting_machine
            .ok_or("test group has no selecting machine")?;
        let group = event
            .test_group
            .as_ref()
            .ok_or("test group has no settings")?;
        let source = files
            .file_at(site)
            .ok_or("test group has no Build source")?;
        let author_source = files
            .file_at(author)
            .ok_or("selecting machine has no source")?;
        let mut row = format!(
            "test-group-request\t{ordinal}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
            relative(&source.path)?,
            site.span.start,
            site.span.end,
            relative(&author_source.path)?,
            author.span.start,
            author.span.end,
            author_source.text_at(author.span),
            group.disabled
        );
        for operand in event.request.operands.iter() {
            let file = files
                .file_at(operand.source_span)
                .ok_or("test operand has no Build source")?;
            let span = operand.source_span.span;
            if file.text_at(span).is_empty() {
                return Err(format!(
                    "operand {} has an empty authored occurrence",
                    operand.path
                ));
            }
            row.push_str(&format!(
                "\t{}\t{}\t{}\t{}",
                relative(&file.path)?,
                span.start,
                span.end,
                operand.path
            ));
        }
        rows.push(row);
    }
    Ok(rows)
}

fn collect_dependency_reach(product: &PlannedProduct) -> Result<Vec<String>, String> {
    let packages = product
        .package_inputs()
        .ok_or("missing evaluated package graph")?;
    let mut rows = Vec::new();
    for (owner, alias, supplier) in packages.dependencies() {
        let reach = packages
            .dependency_max_reach(owner, DependencyPurpose::Product, alias)
            .ok_or("missing Product dependency ceiling")?;
        let owner = packages.package_name(owner).ok_or("missing requester")?;
        let supplier = packages.package_name(supplier).ok_or("missing supplier")?;
        let edge = format!("{owner}\t{alias}\t{supplier}");
        rows.push(format!("edge\t{edge}"));
        for identity in reach.services() {
            rows.push(format!("service\t{edge}\t{identity}"));
        }
        for path in reach.deferred_service_paths() {
            rows.push(format!("deferred\t{edge}\t{path}"));
        }
    }
    rows.sort();
    Ok(rows)
}

fn collect_plan_rows(
    product: &PlannedProduct,
    relative: &dyn Fn(&Path) -> Result<String, String>,
) -> Result<Vec<String>, String> {
    let evaluated = product.evaluated();
    let mut rows = Vec::new();
    for (ordinal, (entry, _)) in evaluated.preparations.iter().enumerate() {
        rows.push(format!("successor\t{ordinal}\t{}", entry.as_str()));
    }
    let Some(BuildDeclaration::Application(app)) = &evaluated.configuration.project_declaration
    else {
        return Err("hosted Build did not produce an Application".into());
    };
    rows.push(format!("application\t{}", app.name.as_str()));
    let selections = &evaluated.configuration.settings.optimizations;
    let mask = selections
        .as_slice()
        .iter()
        .fold(0u64, |bits, rule| bits | (1u64 << (*rule as u8)));
    rows.push(format!("optimization-mask\t{mask}"));
    for rule in selections.as_slice() {
        rows.push(format!("optimization\t{}", rule.build_case_name()));
    }
    let packages = product
        .package_inputs()
        .ok_or("missing evaluated package graph")?;
    let name = |key| packages.package_name(key).ok_or("missing package name");
    for (key, path) in packages.packages() {
        rows.push(format!("package\t{}\t{}", name(key)?, relative(path)?));
    }
    for (owner, alias, supplier) in packages.dependencies() {
        rows.push(format!(
            "edge\t{}\t{alias}\t{}",
            name(owner)?,
            name(supplier)?
        ));
    }
    for file in product.source().parsed.files.selected_files() {
        let path = if file.origin.is_toolchain() && file.path.is_relative() {
            format!("compiler/{}", file.path.display())
        } else {
            relative(&file.path)?
        };
        let owner = file
            .package_identity
            .and_then(|key| packages.package_name(key))
            .unwrap_or("-");
        let digest = wire::crypto::sha256::Sha256::digest(file.source.as_bytes());
        rows.push(format!(
            "source\t{path}\t{owner}\t{:?}\t{:?}\t{}",
            file.dependency_scope,
            file.origin,
            wire::digest_encoder::hex(&digest)
        ));
    }
    rows.sort();
    Ok(rows)
}

fn write_rows(path: &Path, rows: &[String]) -> Result<(), String> {
    let mut text = String::new();
    for row in rows {
        text.push_str(row);
        text.push('\n');
    }
    fs::write(path, text).map_err(|error| format!("failed to write {}: {error}", path.display()))
}

fn main() -> Result<(), String> {
    let (snapshot, output, mode) = parse_args()?;
    let snapshot = snapshot.canonicalize().map_err(|error| error.to_string())?;
    let library = PathBuf::from(env::var_os("OMEGA_LIBRARY_ROOT").ok_or("set OMEGA_LIBRARY_ROOT")?)
        .canonicalize()
        .map_err(|error| error.to_string())?;
    let product = open_product(
        &snapshot.join("source/application/build.omg"),
        TargetProfile::LinuxX64,
        true,
        &output,
        None,
    )
    .map_err(|error| format!("{error:?}"))?;
    let relative = |path: &Path| -> Result<String, String> {
        if let Ok(file) = path.strip_prefix(&library) {
            return Ok(format!("installed/{}", file.display()));
        }
        path.strip_prefix(&snapshot)
            .map(|source_path| source_path.display().to_string())
            .map_err(|_| {
                format!(
                    "source outside snapshot and installation: {}",
                    path.display()
                )
            })
    };
    match mode {
        OutputMode::TestGroupRequests => {
            for row in collect_test_group_requests(&product, &relative)? {
                println!("{row}");
            }
        }
        OutputMode::DependencyReach => {
            for row in collect_dependency_reach(&product)? {
                println!("{row}");
            }
        }
        OutputMode::Plan {
            test_group_requests_out,
            dependency_reach_out,
        } => {
            if let Some(path) = test_group_requests_out {
                let rows = collect_test_group_requests(&product, &relative)?;
                write_rows(&path, &rows)?;
            }
            if let Some(path) = dependency_reach_out {
                let rows = collect_dependency_reach(&product)?;
                write_rows(&path, &rows)?;
            }
            for row in collect_plan_rows(&product, &relative)? {
                println!("{row}");
            }
        }
    }
    Ok(())
}
