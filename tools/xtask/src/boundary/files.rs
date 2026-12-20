use std::fs;
use std::path::{Path, PathBuf};
pub(super) fn collect_files_with_ext(
    dir: &Path,
    ext: &str,
    out: &mut Vec<PathBuf>,
    violations: &mut Vec<String>,
) {
    let entries = match fs::read_dir(dir) {
        Ok(entries) => entries,
        Err(error) => {
            violations.push(format!("{}: {error}", dir.display()));
            return;
        }
    };
    let mut entries_with_type = Vec::new();
    for entry in entries {
        match entry {
            Ok(entry) => {
                let path = entry.path();
                let is_dir = match entry.file_type() {
                    Ok(ft) if ft.is_symlink() => path.is_dir(),
                    Ok(ft) => ft.is_dir(),
                    Err(error) => {
                        violations.push(format!("{}: {error}", path.display()));
                        continue;
                    }
                };
                entries_with_type.push((path, is_dir));
            }
            Err(error) => violations.push(format!("{}: {error}", dir.display())),
        }
    }
    entries_with_type.sort_by(|a, b| a.0.cmp(&b.0));
    for (path, is_dir) in entries_with_type {
        if is_dir {
            if path.file_name().is_some_and(|name| name != "_recycling") {
                collect_files_with_ext(&path, ext, out, violations);
            }
        } else if path.extension().is_some_and(|e| e == ext) {
            out.push(path);
        }
    }
}

pub(super) fn collect_rs_files(dir: &Path, out: &mut Vec<PathBuf>, violations: &mut Vec<String>) {
    collect_files_with_ext(dir, "rs", out, violations);
}

pub(super) fn read_audited_source(
    path: &Path,
    relative: &str,
    violations: &mut Vec<String>,
) -> Option<String> {
    match fs::read_to_string(path) {
        Ok(text) => Some(text),
        Err(error) => {
            violations.push(format!("{relative}: {error}"));
            None
        }
    }
}
