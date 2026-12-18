// Digest-checked output replacement (`RecordFileRoot::publish_output`) for
// `record_file`, keeping any existing file intact until staged bytes verify.
use super::{
    CapabilityFile, RecordFileError, RecordFileLimits, RecordFileRoot, io_at, single_file_name,
    stage,
};
use std::io::{Read, Seek};
use std::path::Path;

impl RecordFileRoot {
    pub fn publish_output(
        &self,
        relative_output_path: &Path,
        bytes: &[u8],
    ) -> Result<(), RecordFileError> {
        let output_file_name = single_file_name(relative_output_path)?;
        let path = self.display_path.join(output_file_name);
        let limits = RecordFileLimits {
            maximum_bytes: bytes.len(),
        };
        let Some((mut previous_file, previous_metadata)) =
            self.open_regular_optional(output_file_name, &path)?
        else {
            return self.write_new(relative_output_path, bytes, limits);
        };

        // A replacement may be much smaller than its predecessor. Retain
        // just the previous digest while the new output is being staged.
        let previous_digest =
            digest_file_contents(&mut previous_file, previous_metadata.len(), &path)?;
        let staged_output =
            stage::prepare(self, bytes, limits, Some(previous_metadata.permissions()))?;
        if digest_file_contents(&mut previous_file, previous_metadata.len(), &path)?
            != previous_digest
        {
            return Err(RecordFileError::ContentsChanged { path });
        }
        self.verify_regular(output_file_name, &previous_file, &path)?;
        stage::replace(
            self,
            staged_output,
            output_file_name,
            &path,
            bytes,
            limits,
            true,
        )
    }
}

fn digest_file_contents(
    file: &mut CapabilityFile,
    expected_byte_count: u64,
    path: &Path,
) -> Result<[u8; 32], RecordFileError> {
    io_at(file.rewind(), path)?;
    let mut hasher = wire::crypto::blake3::Hasher::new();
    // Read up to `expected_byte_count + 1` bytes so concurrent growth beyond
    // the observed length is caught without streaming an unbounded file.
    let digested_byte_count = io_at(
        std::io::copy(
            &mut file.take(expected_byte_count.saturating_add(1)),
            &mut hasher,
        ),
        path,
    )?;
    if digested_byte_count != expected_byte_count {
        return Err(RecordFileError::ContentsChanged {
            path: path.to_owned(),
        });
    }
    Ok(hasher.finalize().into())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::temporary_directory::TemporaryDirectory;

    #[test]
    fn a_smaller_output_can_replace_a_large_existing_file() {
        let output_directory =
            TemporaryDirectory::create("psi-replace-large-output", false).unwrap();
        let output_file_name = Path::new("game.psi");
        let path = output_directory.path().join(output_file_name);
        let root = RecordFileRoot::open_directory(output_directory.path()).unwrap();
        root.publish_output(output_file_name, b"previous").unwrap();
        std::fs::OpenOptions::new()
            .write(true)
            .open(&path)
            .unwrap()
            .set_len(64 * 1024 * 1024 + 1)
            .unwrap();
        root.publish_output(output_file_name, b"new").unwrap();
        assert_eq!(std::fs::read(path).unwrap(), b"new");
    }
}
