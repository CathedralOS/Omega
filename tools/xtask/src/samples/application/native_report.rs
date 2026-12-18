/*
Support module for `samples::application`: parses the requested native build
report (both JSON and line-oriented formats) to extract the published
executable path, process-exit admission, trap presentation, and exit-site
records.
*/
use serde::Deserialize;

#[derive(Debug, Deserialize)]
pub(crate) struct Publication {
    pub executable: String,   // Path relative to the build scratch directory.
    pub process_exit: String, // One of `"excluded"`, `"possible"`, or `"unknown"`.
    pub trap: String,         // Expected host trap presentation (e.g. `"signal 4"`) or `"unknown"`.
    #[serde(skip)]
    pub records: String, // Raw report text; only the line-oriented producer currently emits exit-site records.
}

#[derive(Deserialize)]
struct Report {
    status: String,
    native: Publication,
}

pub(super) fn read(text: &str) -> Result<Publication, String> {
    let publication = if text.trim_start().starts_with('{') {
        let report: Report =
            serde_json::from_str(text).map_err(|e| format!("invalid native build report: {e}"))?;
        if report.status != "ok" {
            return Err("native publication did not succeed".into());
        }
        report.native
    } else {
        Publication {
            executable: report_value(text, "published native output to ")?.to_owned(),
            process_exit: report_value(text, "process-exit-")?.to_owned(),
            trap: report_value(text, "trap-presentation: ")?.to_owned(),
            records: text.to_owned(),
        }
    };
    if !matches!(
        publication.process_exit.as_str(),
        "excluded" | "possible" | "unknown"
    ) {
        return Err(format!(
            "unknown process-exit admission {}",
            publication.process_exit
        ));
    }
    if publication.executable.is_empty() || publication.trap.is_empty() {
        return Err("missing native publication evidence".into());
    }
    Ok(publication)
}

/// Read only the requested build report, never a path printed by the guest.
fn report_value<'a>(report: &'a str, prefix: &str) -> Result<&'a str, String> {
    let mut lines = report.lines().filter_map(|line| line.strip_prefix(prefix));
    let value = lines
        .next()
        .ok_or_else(|| format!("missing {prefix} in build report"))?;
    if lines.next().is_some() {
        return Err(format!("ambiguous {prefix} in build report"));
    }
    Ok(value)
}

#[cfg(test)]
mod tests {
    use super::read;

    #[test]
    fn read_native_publication_in_both_build_report_formats() {
        let lines = "published native output to a b/program\nprocess-exit-possible\ntrap-presentation: signal 4\nlinux-exit-site 0x123..0x125\n";
        let json = r#"{"status":"ok","native":{"executable":"a b/program","trap":"signal 4","process_exit":"possible"}}"#;
        for report in [read(lines).unwrap(), read(json).unwrap()] {
            assert_eq!(report.executable, "a b/program");
            assert_eq!(report.trap, "signal 4");
            assert_eq!(report.process_exit, "possible");
        }
        assert_eq!(read(lines).unwrap().records, lines);
        assert!(read(json).unwrap().records.is_empty());
    }

    #[test]
    fn reject_missing_failed_or_ambiguous_publication() {
        let json = r#"{"status":"ok","native":{"executable":"out","trap":"unknown","process_exit":"unknown"}}"#;
        for bad in [
            json.replace("ok", "fail"),
            json.replace("process_exit", "missing"),
            json.replace("unknown", "bad"),
            json.replace(r#""executable":"out""#,r#""executable":"first","executable":"out""#),
            r#"{"status":"ok","input":"published native output to guessed"}"#.into(),
            "published native output to first\npublished native output to second\nprocess-exit-excluded\ntrap-presentation: signal 4".into()
        ] {
            assert!(read(&bad).is_err(), "{bad}");
        }
    }
}
