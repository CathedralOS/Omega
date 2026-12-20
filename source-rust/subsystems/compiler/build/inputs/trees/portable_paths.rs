// We validate canonical relative paths, portable filename components, and
// root-confined relative symlink targets for physical capture and host
// materialization.

use crate::build_output::staged_output_tree::{MAX_STAGED_OUTPUT_PATH_BYTES, diagnostics};
use diagnostics::Diagnostic;
use std::path::{Component, Path};

pub(crate) fn canonical_relative_path(
    relative: &Path,
    diagnostic_path: &Path,
) -> Result<Vec<u8>, Vec<Diagnostic>> {
    let mut output = Vec::with_capacity(relative.as_os_str().len());
    for component in relative.components() {
        let Component::Normal(component) = component else {
            return Err(diagnostics(format!(
                "build staged-output entry `{}` has a non-canonical relative path",
                diagnostic_path.display()
            )));
        };
        let component = component.to_str().ok_or_else(|| {
            diagnostics(format!(
                "build staged-output entry `{}` has a non-UTF-8 path component",
                diagnostic_path.display()
            ))
        })?;
        validate_portable_component(component.as_bytes(), diagnostic_path)?;
        if !output.is_empty() {
            output.push(b'/');
        }
        output.extend_from_slice(component.as_bytes());
    }
    if output.is_empty() {
        return Err(diagnostics("build staged-output entry has an empty path"));
    }
    Ok(output)
}

pub(crate) fn validate_canonical_symlink_target(
    bytes: &[u8],
    link_relative_path: &[u8],
    diagnostic_path: &Path,
) -> Result<(), Vec<Diagnostic>> {
    if std::str::from_utf8(bytes).is_err() {
        return Err(diagnostics(format!(
            "build staged-output symlink `{}` has a non-UTF-8 target",
            diagnostic_path.display()
        )));
    }
    if bytes.is_empty() || bytes.starts_with(b"/") || bytes.contains(&b'\\') || bytes.contains(&0) {
        return Err(diagnostics(format!(
            "build staged-output symlink `{}` must have a nonempty relative slash-separated target",
            diagnostic_path.display()
        )));
    }
    // Start at the link's parent directory depth (slash count) so any `..` at
    // depth 0 proves the target traverses above the Output root.
    let mut resolved_depth = link_relative_path
        .iter()
        .filter(|&&byte| byte == b'/')
        .count();
    for component in bytes.split(|byte| *byte == b'/') {
        if component.is_empty() || component == b"." {
            return Err(diagnostics(format!(
                "build staged-output symlink `{}` has a non-canonical target",
                diagnostic_path.display()
            )));
        }
        if component == b".." {
            if resolved_depth == 0 {
                return Err(diagnostics(format!(
                    "build staged-output symlink `{}` escapes the Output root",
                    diagnostic_path.display()
                )));
            }
            resolved_depth -= 1;
        } else {
            validate_portable_component(component, diagnostic_path)?;
            resolved_depth += 1;
        }
    }
    Ok(())
}

pub(crate) fn validate_portable_component(
    component: &[u8],
    diagnostic_path: &Path,
) -> Result<(), Vec<Diagnostic>> {
    if component.is_empty()
        || component == b"."
        || component == b".."
        || component.iter().any(|byte| {
            *byte < 0x20
                || matches!(
                    *byte,
                    b'/' | b'\\' | b':' | b'*' | b'?' | b'"' | b'<' | b'>' | b'|'
                )
        })
        || matches!(component.last(), Some(b'.' | b' '))
    {
        return Err(diagnostics(format!(
            "build staged-output entry `{}` has a non-portable path component",
            diagnostic_path.display()
        )));
    }
    // Windows reserves DOS device names regardless of extension or trailing
    // spaces before the first dot (e.g. `NUL.txt`, `CON .txt`), so strip
    // trailing ASCII spaces from the stem before checking.
    let mut stem = component
        .split(|byte| *byte == b'.')
        .next()
        .unwrap_or(component);
    while let Some(b' ') = stem.last() {
        stem = &stem[..stem.len() - 1];
    }
    let reserved_device = match stem.len() {
        3 => {
            stem.eq_ignore_ascii_case(b"CON")
                || stem.eq_ignore_ascii_case(b"PRN")
                || stem.eq_ignore_ascii_case(b"AUX")
                || stem.eq_ignore_ascii_case(b"NUL")
        }
        4 => {
            matches!(stem[3], b'1'..=b'9')
                && (stem[..3].eq_ignore_ascii_case(b"COM")
                    || stem[..3].eq_ignore_ascii_case(b"LPT"))
        }
        6 => stem.eq_ignore_ascii_case(b"CONIN$"),
        7 => stem.eq_ignore_ascii_case(b"CONOUT$"),
        _ => false,
    };
    if reserved_device {
        return Err(diagnostics(format!(
            "build staged-output entry `{}` uses a reserved portable device name",
            diagnostic_path.display()
        )));
    }
    Ok(())
}

pub(crate) fn reserve_path_bytes(
    current: usize,
    additional: usize,
) -> Result<usize, Vec<Diagnostic>> {
    current
        .checked_add(additional)
        .filter(|total| *total <= MAX_STAGED_OUTPUT_PATH_BYTES)
        .ok_or_else(|| {
            diagnostics(format!(
                "build staged-output tree exceeds its {MAX_STAGED_OUTPUT_PATH_BYTES}-byte path and symlink-target ceiling"
            ))
        })
}

#[cfg(test)]
mod tests {
    use super::validate_portable_component;
    use std::path::Path;

    #[test]
    fn rejects_portability_collisions() {
        assert!(validate_portable_component(b"NUL.txt", Path::new("NUL.txt")).is_err());
        assert!(validate_portable_component(b"CON .txt", Path::new("CON .txt")).is_err());
        assert!(validate_portable_component(b"nul   .omg", Path::new("nul   .omg")).is_err());
        assert!(validate_portable_component(b"COM1 .bin", Path::new("COM1 .bin")).is_err());
        assert!(validate_portable_component(b"CONIN$ .log", Path::new("CONIN$ .log")).is_err());
        assert!(validate_portable_component(b"COM1", Path::new("COM1")).is_err());
        assert!(validate_portable_component(b"a/b", Path::new("a/b")).is_err());
        assert!(validate_portable_component(b"trailing.", Path::new("trailing.")).is_err());
        assert!(validate_portable_component(b"COM0 .txt", Path::new("COM0 .txt")).is_ok());
    }
}
