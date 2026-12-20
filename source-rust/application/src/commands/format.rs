// Console adapter for `omega source format`. The source subsystem owns
// formatting and file updates. Check mode only reports changed inputs.

use crate::arguments::FormatInput;
use std::io::{self, Read, Write};
use std::path::PathBuf;
use std::process::ExitCode;

pub(crate) fn run(input: &FormatInput, check: bool) -> ExitCode {
    let result = match input {
        FormatInput::StandardInput => format_stdin(check),
        FormatInput::Paths(paths) => format_files(paths, check),
    };
    result.unwrap_or_else(|error| {
        eprintln!("{error}");
        ExitCode::FAILURE
    })
}

fn format_files(paths: &[PathBuf], check: bool) -> Result<ExitCode, String> {
    let report = omega_source::format_paths(paths, check)?;
    if check && !report.changed_files.is_empty() {
        for path in &report.changed_files {
            eprintln!("needs formatting: {}", path.display());
        }
        return Ok(ExitCode::FAILURE);
    }
    Ok(ExitCode::SUCCESS)
}

fn format_stdin(check: bool) -> Result<ExitCode, String> {
    let mut source = String::new();
    io::stdin()
        .read_to_string(&mut source)
        .map_err(|error| format!("failed to read stdin: {error}"))?;
    let formatted = omega_source::format_text(&source)?;
    if !check {
        io::stdout()
            .write_all(formatted.as_bytes())
            .map_err(|error| format!("failed to write stdout: {error}"))?;
    } else if formatted != source {
        eprintln!("needs formatting: <stdin>");
        return Ok(ExitCode::FAILURE);
    }
    Ok(ExitCode::SUCCESS)
}
