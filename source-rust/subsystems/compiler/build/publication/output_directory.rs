// Guards caller-visible build directories with persistent source-root ownership
// (`.omega-owner`) and live single-process occupancy locks (`.omega-occupant`).
//
// Two different source roots defaulting to the same output path, one directory
// reached through different path spellings (symlinks, `..` segments, or shared
// mounts), or two concurrent `omega` processes targeting the same directory
// would otherwise overwrite or interleave each other's outputs. We write two
// marker files inside the canonical directory:
// - `.omega-owner` (`OWNER_FILE`): records the canonical `root <path>` of the
//   source project that owns this build directory. It persists across
//   invocations (even if a compile is interrupted), so a later compile from a
//   different source root is refused with `BuildDirConflict::AliasedRoot`
//   before touching existing artifacts. Because only the process holding the
//   occupancy marker reads or creates ownership, concurrent callers cannot
//   observe a partial owner record.
// - `.omega-occupant` (`OCCUPANT_FILE`): created atomically with
//   `File::create_new` for the duration of the compile and unlinked when
//   `BuildDirOccupancy` drops. A second concurrent compile sees `AlreadyExists`
//   and fails immediately with `BuildDirConflict::Occupied`, surfacing the live
//   PID, host, and timestamp from the marker.
//
// Between resolving `build_dir` and creating `.omega-occupant`, an external
// process could rename the directory away or retarget a symlink ancestor. We
// capture `DirectoryIdentity` (both the canonical path spelling and the OS
// filesystem object `(dev, ino)` / file index from
// `platform_custody::filesystem_object_identity`) before `create_new`, and
// re-query `directory_identity(build_dir)` in `confirm_admitted` immediately
// after writing `.omega-occupant`. If the identity changed
// (`BuildDirConflict::MovedDuringAdmission`), we unlink our marker from the old
// directory and abort before publishing into an unverified location.

use std::fs::{self, File};
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

const OWNER_FILE: &str = ".omega-owner";
const OCCUPANT_FILE: &str = ".omega-occupant";
const OWNER_MAGIC: &str = "omega-build-directory-owner 1";
const OCCUPANT_MAGIC: &str = "omega-build-directory-occupant 1";

/// Use a caller-selected directory or put the output beside the input program.
pub fn base(root: &Path, requested: Option<&Path>) -> PathBuf {
    requested
        .map(Path::to_path_buf)
        .unwrap_or_else(|| root.parent().unwrap_or_else(|| Path::new("")).join("build"))
}

#[derive(Debug, PartialEq, Eq)]
pub enum BuildDirConflict {
    AliasedRoot {
        build_dir: Box<Path>,
        recorded: Box<str>,
        requested: Box<str>,
    },
    InvalidOwner {
        build_dir: Box<Path>,
    },
    Occupied {
        build_dir: Box<Path>,
        detail: Box<str>,
    },
    IdentityUnavailable {
        build_dir: Box<Path>,
        detail: Box<str>,
    },
    MovedDuringAdmission {
        build_dir: Box<Path>,
        observed: Box<Path>,
    },
}

impl std::fmt::Display for BuildDirConflict {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::AliasedRoot {
                build_dir,
                recorded,
                requested,
            } => write!(
                formatter,
                "build directory `{}` is already the output of a different source root \
                 `{recorded}` (this invocation compiles `{requested}`); \
                 pass a separate --build-dir or remove the directory",
                build_dir.display()
            ),
            Self::InvalidOwner { build_dir } => write!(
                formatter,
                "build directory `{}` has an unreadable or incomplete owner record",
                build_dir.display()
            ),
            Self::Occupied { build_dir, detail } => write!(
                formatter,
                "another compilation is already using build directory `{}` ({detail}); \
                 if that compile is gone, remove `{OCCUPANT_FILE}`",
                build_dir.display()
            ),
            Self::IdentityUnavailable { build_dir, detail } => write!(
                formatter,
                "cannot verify the filesystem identity of build directory `{}` ({detail})",
                build_dir.display()
            ),
            Self::MovedDuringAdmission {
                build_dir,
                observed,
            } => write!(
                formatter,
                "build directory `{}` moved or was replaced during acquisition \
                 (the spelling now resolves to `{}`); a renamed or symlinked \
                 ancestor changed underneath the admission check — retry, or \
                 use the canonical spelling directly",
                build_dir.display(),
                observed.display()
            ),
        }
    }
}

impl std::error::Error for BuildDirConflict {}

#[derive(Debug)]
pub struct BuildDirOccupancy {
    occupant: Box<Path>,  // Path to `.omega-occupant`, unlinked on `Drop`.
    directory: Box<Path>, // Canonical directory path that records and downstream artifact writes bind to.
}

impl BuildDirOccupancy {
    pub fn directory(&self) -> &Path {
        &self.directory
    }
}

impl Drop for BuildDirOccupancy {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.occupant);
    }
}

pub fn acquire(build_dir: &Path, root_path: &Path) -> Result<BuildDirOccupancy, BuildDirConflict> {
    if fs::create_dir_all(build_dir).is_err() {
        return Err(occupied_io(build_dir));
    }
    let root = display_path(canonicalize_or_literal(root_path));
    let admitted = directory_identity(build_dir)?;
    let occupant = admitted.canonical.join(OCCUPANT_FILE);
    match File::create_new(&occupant) {
        Ok(mut marker) => {
            use std::fmt::Write as _;
            let host = host_name();
            let mut record =
                String::with_capacity(OCCUPANT_MAGIC.len() + root.len() + host.len() + 64);
            let _ = writeln!(record, "{OCCUPANT_MAGIC}");
            let _ = writeln!(record, "root {root}");
            let _ = writeln!(record, "pid {}", std::process::id());
            let _ = writeln!(record, "host {host}");
            let _ = writeln!(record, "unix_ms {}", unix_millis());
            let _ = marker.write_all(record.as_bytes());
            if let Err(conflict) = confirm_admitted(build_dir, &admitted) {
                let _ = fs::remove_file(&occupant);
                return Err(conflict);
            }
            let occupancy = BuildDirOccupancy {
                occupant: occupant.into_boxed_path(),
                directory: admitted.canonical,
            };
            check_owner(occupancy.directory(), &root)?;
            Ok(occupancy)
        }
        Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {
            let detail = fs::read_to_string(&occupant)
                .map(|contents| {
                    let mut joined = String::with_capacity(contents.len());
                    for (index, line) in contents.lines().skip(1).enumerate() {
                        if index > 0 {
                            joined.push_str(", ");
                        }
                        joined.push_str(line);
                    }
                    joined.into_boxed_str()
                })
                .unwrap_or_else(|_| Box::from("unreadable occupant record"));
            Err(BuildDirConflict::Occupied {
                build_dir: admitted.canonical,
                detail,
            })
        }
        Err(_) => Err(occupied_io(build_dir)),
    }
}

#[derive(Debug, PartialEq, Eq)]
struct DirectoryIdentity {
    canonical: Box<Path>, // Canonicalized path spelling at admission time.
    object: (u64, u64), // OS filesystem identity `(dev, ino)` / file index to detect directory replacement.
}

fn directory_identity(spelled: &Path) -> Result<DirectoryIdentity, BuildDirConflict> {
    let unavailable = |error: io::Error| BuildDirConflict::IdentityUnavailable {
        build_dir: Box::from(spelled),
        detail: error.to_string().into_boxed_str(),
    };
    let canonical = fs::canonicalize(spelled).map_err(unavailable)?;
    let object = platform_custody::filesystem_object_identity(&canonical).map_err(unavailable)?;
    Ok(DirectoryIdentity {
        canonical: canonical.into_boxed_path(),
        object,
    })
}

fn confirm_admitted(spelled: &Path, admitted: &DirectoryIdentity) -> Result<(), BuildDirConflict> {
    let observed = directory_identity(spelled)?;
    if observed != *admitted {
        return Err(BuildDirConflict::MovedDuringAdmission {
            build_dir: admitted.canonical.clone(),
            observed: observed.canonical,
        });
    }
    Ok(())
}

fn check_owner(build_dir: &Path, root: &str) -> Result<(), BuildDirConflict> {
    let owner = build_dir.join(OWNER_FILE);
    let invalid = || BuildDirConflict::InvalidOwner {
        build_dir: Box::from(build_dir),
    };
    let mut expected = String::with_capacity(OWNER_MAGIC.len() + 7 + root.len());
    expected.push_str(OWNER_MAGIC);
    expected.push_str("\nroot ");
    expected.push_str(root);
    expected.push('\n');
    match fs::read_to_string(&owner) {
        Ok(contents) if contents == expected => Ok(()),
        Ok(contents) => {
            let recorded = contents
                .strip_prefix(OWNER_MAGIC)
                .and_then(|body| body.strip_prefix("\nroot "))
                .and_then(|path| path.strip_suffix('\n'))
                .filter(|path| !path.is_empty())
                .ok_or_else(invalid)?;
            Err(BuildDirConflict::AliasedRoot {
                build_dir: Box::from(build_dir),
                recorded: Box::from(recorded),
                requested: Box::from(root),
            })
        }
        Err(error) if error.kind() == io::ErrorKind::NotFound => {
            let mut marker = File::create_new(owner).map_err(|_| invalid())?;
            marker.write_all(expected.as_bytes()).map_err(|_| invalid())
        }
        Err(_) => Err(invalid()),
    }
}

fn occupied_io(build_dir: &Path) -> BuildDirConflict {
    BuildDirConflict::Occupied {
        build_dir: Box::from(build_dir),
        detail: Box::from("cannot create the occupancy record"),
    }
}

fn canonicalize_or_literal(path: &Path) -> PathBuf {
    fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf())
}

fn display_path(path: PathBuf) -> String {
    path.display().to_string()
}

fn unix_millis() -> u128 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|duration| duration.as_millis())
        .unwrap_or(0)
}

fn host_name() -> String {
    std::env::var("HOSTNAME")
        .or_else(|_| std::env::var("COMPUTERNAME"))
        .unwrap_or_else(|_| "-".to_owned())
}

#[cfg(test)]
mod tests {
    use super::*;
    use platform_custody::temporary_directory::TemporaryDirectory;

    #[test]
    fn occupancy_is_temporary_and_the_source_owner_persists() {
        let temp = TemporaryDirectory::create("build-output-owner", false).unwrap();
        let root = temp.path().join("saved.psi");
        let directory = base(&root, None);
        assert_eq!(directory, temp.path().join("build"));
        let first = acquire(&directory, &root).unwrap();
        assert_eq!(first.directory(), directory.canonicalize().unwrap());
        assert!(matches!(
            acquire(&directory, &root),
            Err(BuildDirConflict::Occupied { .. })
        ));
        drop(first);
        let other = temp.path().join("other.psi");
        assert!(matches!(
            acquire(&directory, &other),
            Err(BuildDirConflict::AliasedRoot { .. })
        ));
        assert!(acquire(&directory, &root).is_ok());
        assert_eq!(base(&root, Some(&other)), other);
    }

    #[test]
    fn missing_build_directory_has_no_admissible_identity() {
        let temp = TemporaryDirectory::create("missing-build-directory-identity", false).unwrap();
        let missing = temp.path().join("missing");
        assert!(matches!(
            directory_identity(&missing),
            Err(BuildDirConflict::IdentityUnavailable { build_dir, .. }) if build_dir.as_ref() == missing.as_path()
        ));
    }

    #[test]
    fn incomplete_owner_cannot_authorize_publication() {
        let temp = TemporaryDirectory::create("invalid-build-output-owner", false).unwrap();
        fs::write(temp.path().join(OWNER_FILE), OWNER_MAGIC).unwrap();
        assert!(matches!(
            acquire(temp.path(), Path::new("saved.psi")),
            Err(BuildDirConflict::InvalidOwner { .. })
        ));
        assert!(!temp.path().join(OCCUPANT_FILE).exists());
    }
}
