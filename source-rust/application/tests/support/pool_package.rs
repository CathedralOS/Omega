//! Stage an ordinary sibling path dependency alongside a temporary application.
use std::{fs, path::Path};

pub fn stage(root: &Path, package: &str) {
    let source = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../source/hosted")
        .join(package);
    let destination = root.join(package);
    fs::create_dir(&destination).unwrap();
    for entry in fs::read_dir(source).unwrap() {
        let path = entry.unwrap().path();
        if path.extension().is_some_and(|ext| ext == "omg") {
            fs::copy(&path, destination.join(path.file_name().unwrap())).unwrap();
        }
    }
}
