// Extra runtime directory handles for a Build activation, backed by a live
// bound directory, a private staging subtree, or a read-only captured snapshot.
use super::BuildMachineFilesystemScope;
use build_consent::build_output::{
    CapturedBuildSourceInput, SourceSnapshotEntry, SourceSnapshotError,
};
use build_consent::filesystem_authority::FilesystemObservationProvider;
use build_model::accounting::EvaluationInvocationAccount;
use platform_custody::{bound_directory::BoundDirectory, directory_mappings::DirectoryMappings};
use std::io::{self, Read, Write};
use std::sync::Arc;

pub type BuildDirectoryMappings = DirectoryMappings<BuildDirectory>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BuildDirectory(Backing);

#[derive(Clone, Debug, PartialEq, Eq)]
enum Backing {
    Live(BoundDirectory), // Caller-granted live host directory; reads and writes go straight through.
    Staging {
        directory: BoundDirectory, // Private staging directory handle.
        scope: Arc<BuildMachineFilesystemScope>, // Carried so writes route through staged-output accounting.
    },
    Captured {
        source: CapturedBuildSourceInput, // Immutable captured package snapshot; all writes fail closed.
        prefix: Vec<u8>,                  // Relative path prefix within `source` (empty for root).
    },
}

pub(super) enum FileReader {
    Live(std::fs::File),
    Captured(std::io::Cursor<build_consent::source_acquisition::capture::SlabBytes>),
}

impl Read for FileReader {
    fn read(&mut self, buffer: &mut [u8]) -> io::Result<usize> {
        match self {
            Self::Live(file) => file.read(buffer),
            Self::Captured(cursor) => cursor.read(buffer),
        }
    }
}

impl BuildDirectory {
    pub(crate) fn caller(directory: BoundDirectory) -> Self {
        Self(Backing::Live(directory))
    }

    pub fn live_bound(&self) -> Option<&BoundDirectory> {
        match &self.0 {
            Backing::Live(directory) => Some(directory),
            Backing::Staging { .. } | Backing::Captured { .. } => None,
        }
    }

    pub(super) fn output(directory: BoundDirectory, scope: BuildMachineFilesystemScope) -> Self {
        Self(Backing::Staging {
            directory,
            scope: Arc::new(scope),
        })
    }

    pub(super) fn captured(source: &CapturedBuildSourceInput, path: &[u8]) -> io::Result<Self> {
        if source.lookup(path).map_err(snapshot_error)? != SourceSnapshotEntry::Directory {
            return Err(io::ErrorKind::NotADirectory.into());
        }
        Ok(Self(Backing::Captured {
            source: source.clone(),
            prefix: path.into(),
        }))
    }

    pub fn subtree(&self, relative: &[u8]) -> io::Result<Self> {
        if relative.is_empty() {
            return Ok(self.clone());
        }
        match &self.0 {
            Backing::Live(directory) => Ok(Self::caller(directory.subtree(relative)?)),
            Backing::Captured { source, prefix } => {
                let mut path = prefix.clone();
                if !path.is_empty() {
                    path.push(b'/');
                }
                path.extend_from_slice(relative);
                Self::captured(source, &path)
            }
            Backing::Staging { directory, scope } => {
                let directory = directory.subtree(relative)?;
                let mut scope = (**scope).clone();
                scope.build_dir = scope
                    .build_dir
                    .join(std::str::from_utf8(relative).map_err(|_| io::ErrorKind::InvalidInput)?)
                    .into_boxed_path();
                Ok(Self::output(directory, scope))
            }
        }
    }

    pub(super) fn provider(&self) -> FilesystemObservationProvider {
        match self.0 {
            Backing::Captured { .. } => FilesystemObservationProvider::Captured,
            Backing::Live(_) | Backing::Staging { .. } => FilesystemObservationProvider::RealScoped,
        }
    }

    pub(super) fn open_read(&self, path: &[u8]) -> io::Result<FileReader> {
        match &self.0 {
            Backing::Live(directory) | Backing::Staging { directory, .. } => {
                directory.open_read(path).map(FileReader::Live)
            }
            Backing::Captured { source, prefix } => {
                let combined;
                let path = if prefix.is_empty() {
                    path
                } else {
                    combined = [prefix.as_slice(), b"/", path].concat();
                    &combined
                };
                let bytes = source.open_file(path).map_err(snapshot_error)?;
                Ok(FileReader::Captured(std::io::Cursor::new(bytes.clone())))
            }
        }
    }

    pub(super) fn write(
        &self,
        account: &EvaluationInvocationAccount,
        path: &[u8],
        bytes: &[u8],
    ) -> Result<io::Result<usize>, String> {
        let result = match &self.0 {
            Backing::Live(directory) => directory
                .open_write(path)
                .and_then(|mut file| file.write_all(bytes)),
            Backing::Staging { scope, directory } => scope
                .runtime_at(directory.clone(), account.clone())
                .write_staged_file(path, bytes)?
                .map_err(io::Error::from),
            Backing::Captured { .. } => Err(io::ErrorKind::PermissionDenied.into()),
        };
        Ok(result.map(|()| bytes.len()))
    }

    pub(super) fn create_dir(
        &self,
        account: &EvaluationInvocationAccount,
        path: &[u8],
    ) -> Result<io::Result<usize>, String> {
        let result = match &self.0 {
            Backing::Live(directory) => directory.create_dir(path),
            Backing::Staging { scope, directory } => scope
                .runtime_at(directory.clone(), account.clone())
                .create_staged_directory(path)?
                .map_err(io::Error::from),
            Backing::Captured { .. } => Err(io::ErrorKind::PermissionDenied.into()),
        };
        Ok(result.map(|()| 0))
    }
}

fn snapshot_error(error: SourceSnapshotError) -> io::Error {
    use io::ErrorKind;
    match error {
        SourceSnapshotError::NotFound => ErrorKind::NotFound,
        SourceSnapshotError::NotDirectory => ErrorKind::NotADirectory,
        SourceSnapshotError::NotFile => ErrorKind::IsADirectory,
        SourceSnapshotError::SymlinkTraversal => ErrorKind::PermissionDenied,
        SourceSnapshotError::InvalidPath
        | SourceSnapshotError::NotSymlink
        | SourceSnapshotError::InvalidRange => ErrorKind::InvalidInput,
    }
    .into()
}
