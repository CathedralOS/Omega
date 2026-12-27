// Writes the per-run observation directory (`stdout`, `stderr`, entry RAM, and `termination.tsv`) for `omega run --outputs <new-dir>`.

#[path = "termination.rs"]
mod termination;
use std::{
    fs,
    io::{self, Write},
    path::Path,
};
pub use termination::{PsiTermination, TerminalOutcome};

pub fn write(directory: &Path, outcome: &TerminalOutcome) -> io::Result<bool> {
    fs::create_dir(directory)?;
    if let TerminalOutcome::Completed(observation) = outcome {
        write_outputs(
            directory,
            &observation.stdout,
            &observation.stderr,
            &observation.private_entry_ram,
        )?;
    }
    let termination = PsiTermination::of(outcome);
    let (kind, detail) = termination.columns();
    let record = if matches!(termination, PsiTermination::Returned) {
        format!("psi\t{kind}\n")
    } else {
        let mut line = String::with_capacity("psi\t".len() + kind.len() + 1 + detail.len() + 1);
        line.push_str("psi\t");
        line.push_str(kind);
        line.push('\t');
        append_sanitized_tsv_field(&mut line, &detail);
        line.push('\n');
        line
    };
    // Write the termination record last so a partial stream write cannot leave
    // a directory that looks like a certified run.
    create_new_file(&directory.join("termination.tsv"), record.as_bytes())?;
    Ok(termination.complete())
}

fn append_sanitized_tsv_field(output: &mut String, field: &str) {
    if field
        .bytes()
        .any(|byte| matches!(byte, b'\t' | b'\r' | b'\n'))
    {
        for character in field.chars() {
            output.push(match character {
                '\t' | '\r' | '\n' => ' ',
                other => other,
            });
        }
    } else {
        output.push_str(field);
    }
}

fn create_new_file(path: &Path, bytes: &[u8]) -> io::Result<()> {
    fs::File::create_new(path)?.write_all(bytes)
}

fn write_outputs(
    directory: &Path,
    stdout: &[u8],
    stderr: &[u8],
    memory: &[(u32, Vec<u8>)],
) -> io::Result<()> {
    create_new_file(&directory.join("stdout"), stdout)?;
    create_new_file(&directory.join("stderr"), stderr)?;
    for (position, contents) in memory {
        create_new_file(
            &directory.join(format!("entry-ram.{position}.bin")),
            contents,
        )?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{TerminalOutcome, write};
    use platform_custody::temporary_directory::TemporaryDirectory;
    use std::io::ErrorKind;

    #[test]
    fn observation_write_sanitizes_multiline_and_tab_details_and_refuses_existing_directory() {
        let temporary_directory = TemporaryDirectory::create("observation-tsv", false).unwrap();
        let output_directory = temporary_directory.path().join("run-out");

        let outcome = TerminalOutcome::Failed("line one\tcol\r\nline two".to_owned());
        let complete = write(&output_directory, &outcome).unwrap();
        assert!(!complete);

        let recorded = std::fs::read_to_string(output_directory.join("termination.tsv")).unwrap();
        assert_eq!(recorded, "psi\tfailed\tline one col  line two\n");
        assert_eq!(recorded.lines().count(), 1);
        assert_eq!(recorded.trim_end_matches('\n').split('\t').count(), 3);

        let existing = write(&output_directory, &outcome).unwrap_err();
        assert_eq!(existing.kind(), ErrorKind::AlreadyExists);
    }
}
