/*
Support module for `samples`: parses `rejection_at` manifest entries and checks
that a negative sample's pinned diagnostic fragments appear on the error block
located at the exact declared `file:line:column`.
*/
use super::{SampleProject, match_rejection_fragments, rejection_message};
use std::num::NonZeroUsize;
use std::path::{Component, Path, PathBuf};

#[derive(Debug, Clone, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Site {
    file: PathBuf, // Sample-relative path (normal components only, validated in `from_manifest`).
    line: NonZeroUsize, // 1-based line number expected in the diagnostic location.
    column: NonZeroUsize, // 1-based column number expected in the diagnostic location.
}

impl Site {
    pub(super) fn from_manifest(
        meta: &serde_json::Value,
        path: &Path,
    ) -> Result<Option<Self>, String> {
        let Some(value) = meta.get("rejection_at") else {
            return Ok(None);
        };
        let site: Self = serde_json::from_value(value.clone())
            .map_err(|e| format!("{}: rejection_at: {e}", path.display()))?;
        if site.file.as_os_str().is_empty()
            || !site
                .file
                .components()
                .all(|c| matches!(c, Component::Normal(_)))
        {
            return Err(format!(
                "{}: rejection_at needs a sample-relative file",
                path.display()
            ));
        }
        Ok(Some(site))
    }

    pub(super) fn judge(&self, project: &SampleProject, diagnostics: &str) -> Result<(), String> {
        let expected_path = project.directory.join(&self.file);
        // Windows strips the verbatim prefix when it renders a diagnostic.
        #[cfg(windows)]
        let expected_path = {
            let text = expected_path.to_string_lossy();
            if let Some(share) = text.strip_prefix(r"\\?\UNC\") {
                PathBuf::from(format!(r"\\{share}"))
            } else if let Some(path) = text.strip_prefix(r"\\?\") {
                PathBuf::from(path)
            } else {
                expected_path
            }
        };
        let expected_coordinates = format!(":{}:{}", self.line, self.column);
        let matches_expected_site = |position: &str| {
            position
                .strip_suffix(&expected_coordinates)
                .is_some_and(|path| Path::new(path) == expected_path)
        };
        let relative_site = format!("{}:{}:{}", self.file.display(), self.line, self.column);
        let lines: Vec<_> = diagnostics.lines().map(str::trim).collect();
        let blocks = lines.chunk_by(|_, next| {
            !["error:", "warning:", "note:"]
                .iter()
                .any(|severity| next.starts_with(severity))
        });
        for block in blocks {
            let Some(error) = block[0].strip_prefix("error: ") else {
                continue;
            };
            // The gate passes the project path to the CLI. Its full path
            // distinguishes imported files with the same basename.
            let error_at_expected_site = error
                .match_indices(": ")
                .any(|(end, _)| matches_expected_site(&error[..end]))
                || block[1..].iter().any(|line| {
                    let location = line.strip_prefix("at ").or_else(|| {
                        line.strip_prefix("in package `")?
                            .split_once("`, ")
                            .map(|(_, path)| path)
                    });
                    location.is_some_and(matches_expected_site)
                });
            if error_at_expected_site {
                let reason = block
                    .iter()
                    .filter_map(|line| rejection_message(line))
                    .collect::<Vec<_>>()
                    .join("\n");
                if match_rejection_fragments(project, &reason, diagnostics).is_ok() {
                    return Ok(());
                }
            }
        }
        Err(format!(
            "missing expected rejection at {relative_site} in: {diagnostics}"
        ))
    }
}

#[cfg(test)]
mod tests {
    use crate::{
        execution,
        samples::{judge_rejection, project_at},
    };
    use std::fs;

    #[test]
    fn matches_the_reason_and_the_source_position_on_the_same_error() {
        let directory = execution::reserve_directory(&std::env::temp_dir()).unwrap();
        fs::write(directory.join("build.omg"), "").unwrap();
        fs::write(directory.join("sample.json"), r#"{"role":"intended-invalid","rejection_contains":["transferred"],"rejection_at":{"file":"main.omg","line":34,"column":28}}"#).unwrap();
        let project = project_at(&directory, &directory).unwrap();
        let position = format!("{}:34:28", directory.join("main.omg").display());
        for message in [
            format!("error: transferred\n    in package `probe`, {position}"),
            format!("error: transferred\n    at {position}"),
            format!("error: {position}: transferred"),
            format!(
                "error: transferred\n    at {}/./main.omg:34:28",
                directory.display()
            ),
        ] {
            judge_rejection(&project, Some(1), &message).unwrap();
        }
        for message in [
            format!("error: transferred\n    at {position}1"),
            format!("error: transferred\n    at {position}1\nerror: unrelated\n    at {position}"),
            format!("error: unrelated\n    at {position}\nwarning: transferred"),
            format!("error: transferred\nnote: earlier use\n    at {position}"),
            "error: transferred\n    in package `other`, main.omg:34:28".to_owned(),
        ] {
            assert!(
                judge_rejection(&project, Some(1), &message).is_err(),
                "{message}"
            );
        }
        let cache = crate::samples::SampleGateCache {
            dir: directory.clone(),
            base_digest: "compiler and library".to_owned(),
        };
        let checked_key = cache.key_for(&project, None).unwrap();
        let mut previous = project;
        previous.rejection_at = None;
        assert_ne!(checked_key, cache.key_for(&previous, None).unwrap());
        fs::remove_dir_all(directory).unwrap();
    }
}
