// Writes the per-run observation directory (`stdout`, `stderr`, entry RAM, and `termination.tsv`) for `omega run --outputs <new-dir>`.

#[path = "termination.rs"]
mod termination;
use std::{fs, io, path::Path};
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
        format!("psi\t{kind}\t{detail}\n")
    };
    // Write the termination record last so a partial stream write cannot leave
    // a directory that looks like a certified run.
    fs::write(directory.join("termination.tsv"), record)?;
    Ok(termination.complete())
}

fn write_outputs(
    directory: &Path,
    stdout: &[u8],
    stderr: &[u8],
    memory: &[(u32, Vec<u8>)],
) -> io::Result<()> {
    fs::write(directory.join("stdout"), stdout)?;
    fs::write(directory.join("stderr"), stderr)?;
    for (position, contents) in memory {
        fs::write(
            directory.join(format!("entry-ram.{position}.bin")),
            contents,
        )?;
    }
    Ok(())
}
