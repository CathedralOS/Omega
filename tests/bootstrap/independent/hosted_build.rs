//! Observe the ordinary Linux hosted Build at the handoff to Product compilation.
use package_compilation::build_declarations::BuildDeclaration;
use package_manager::project::open_product;
use std::env;
use std::path::{Path, PathBuf};
use target::TargetProfile;

fn main() -> Result<(), String> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    let [snapshot, output] = args.as_slice() else {
        return Err("expected a source snapshot directory and a Build output directory".into());
    };
    let snapshot = PathBuf::from(snapshot)
        .canonicalize()
        .map_err(|e| e.to_string())?;
    let library = PathBuf::from(env::var_os("OMEGA_LIBRARY_ROOT").ok_or("set OMEGA_LIBRARY_ROOT")?)
        .canonicalize()
        .map_err(|e| e.to_string())?;
    let product = open_product(
        &snapshot.join("source/application/build.omg"),
        TargetProfile::LinuxX64,
        true,
        Path::new(output),
        None,
    )
    .map_err(|e| format!("{e:?}"))?;
    let relative = |path: &Path| -> Result<String, String> {
        if let Ok(file) = path.strip_prefix(&library) {
            return Ok(format!("installed/{}", file.display()));
        }
        path.strip_prefix(&snapshot)
            .map(|p| p.display().to_string())
            .map_err(|_| {
                format!(
                    "source outside snapshot and installation: {}",
                    path.display()
                )
            })
    };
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
    let selections = &evaluated.configuration.config.settings.optimizations;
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
    for row in rows {
        println!("{row}");
    }
    Ok(())
}
