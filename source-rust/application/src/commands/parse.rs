// Console adapter for `omega source parse`. Successful checks are silent.

use std::path::Path;
use std::process::ExitCode;

pub(crate) fn run(path: &Path) -> ExitCode {
    match omega_source::parse_file(path) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}
