// Staging, ordered multi-file installation, and exact-byte replay of
// replaceable output files for `filesystem`.

use std::io::{Read, Write};
use std::sync::atomic::{AtomicU64, Ordering};

const MAXIMUM_STAGE_ATTEMPTS: usize = 1024;
static NEXT_STAGE_SEQUENCE: AtomicU64 = AtomicU64::new(0);

pub fn publish_exact_file_bytes(
    destination_path: &std::path::Path,
    bytes: &[u8],
) -> Result<(), String> {
    publish_exact_file_sections(destination_path, &[bytes], false)
}

/// Stages, replays, installs, and re-verifies a single file directly from
/// borrowed section slices without concatenating or cloning them into one buffer.
pub fn publish_exact_file_sections(
    destination_path: &std::path::Path,
    sections: &[&[u8]],
    executable: bool,
) -> Result<(), String> {
    let staged_path = create_and_replay_staged_sections(destination_path, sections, executable)?;
    if let Err(error) = install_staged(&staged_path, destination_path) {
        let _ = std::fs::remove_file(&staged_path);
        return Err(error);
    }
    if let Err(mut error) = verify_exact_file_sections(
        destination_path,
        sections,
        "published native output bytes failed exact replay",
    ) {
        match std::fs::remove_file(destination_path) {
            Ok(()) => {}
            Err(cleanup_error) if cleanup_error.kind() == std::io::ErrorKind::NotFound => {}
            Err(cleanup_error) => error.push_str(&format!(
                "; failed to remove incomplete publication {}: {cleanup_error}",
                destination_path.display()
            )),
        }
        return Err(error);
    }
    Ok(())
}

pub struct StagedFile {
    staged: std::path::PathBuf, // Sibling `.<name>.<pid>.<seq>.tmp` path created exclusively without following symlinks.
    destination: std::path::PathBuf, // Final target path installed by rename.
    bytes: Vec<u8>,             // Owned for post-install replay after producer buffers drop.
}

fn push_u64_decimal(buffer: &mut [u8], cursor: &mut usize, mut value: u64) {
    let mut digit_bytes = [0u8; 20];
    let mut digit_count = 0usize;
    loop {
        digit_bytes[digit_count] = b'0' + (value % 10) as u8;
        digit_count += 1;
        value /= 10;
        if value == 0 {
            break;
        }
    }
    for digit_index in 0..digit_count {
        buffer[*cursor] = digit_bytes[digit_count - 1 - digit_index];
        *cursor += 1;
    }
}

fn format_pid_seq_tmp_suffix(process_id: u32, sequence: u64, buffer: &mut [u8; 40]) -> &str {
    let mut cursor = 0usize;
    buffer[cursor] = b'.';
    cursor += 1;
    push_u64_decimal(buffer, &mut cursor, u64::from(process_id));
    buffer[cursor] = b'.';
    cursor += 1;
    push_u64_decimal(buffer, &mut cursor, sequence);
    buffer[cursor..cursor + 4].copy_from_slice(b".tmp");
    cursor += 4;
    std::str::from_utf8(&buffer[..cursor]).expect("ASCII decimal suffix is valid UTF-8")
}

// Build the staging name directly in `OsString` so non-UTF-8 native filenames
// (invalid bytes on Unix or lone UTF-16 surrogates on Windows) never collide
// through lossy U+FFFD conversion.
fn stage_path_for_sequence(
    path: &std::path::Path,
    sequence: u64,
) -> Result<std::path::PathBuf, String> {
    let parent = path
        .parent()
        .ok_or_else(|| "native publication path has no parent directory".to_owned())?;
    let file_name = path
        .file_name()
        .ok_or_else(|| "native publication path has no file name".to_owned())?;
    let mut suffix_buffer = [0u8; 40];
    let suffix = format_pid_seq_tmp_suffix(std::process::id(), sequence, &mut suffix_buffer);
    let mut staged_name = std::ffi::OsString::with_capacity(1 + file_name.len() + suffix.len());
    staged_name.push(".");
    staged_name.push(file_name);
    staged_name.push(suffix);
    Ok(parent.join(staged_name))
}

#[cfg(windows)]
const FILE_FLAG_OPEN_REPARSE_POINT: u32 = 0x0020_0000;
#[cfg(windows)]
const FILE_ATTRIBUTE_REPARSE_POINT: u32 = 0x0000_0400;

fn open_for_exact_replay(path: &std::path::Path) -> std::io::Result<std::fs::File> {
    let mut options = std::fs::OpenOptions::new();
    options.read(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK);
    }
    #[cfg(windows)]
    {
        use std::os::windows::fs::OpenOptionsExt;
        options.custom_flags(FILE_FLAG_OPEN_REPARSE_POINT);
    }
    options.open(path)
}

fn is_plain_regular_file(metadata: &std::fs::Metadata) -> bool {
    #[cfg(windows)]
    {
        use std::os::windows::fs::MetadataExt;
        if metadata.file_attributes() & FILE_ATTRIBUTE_REPARSE_POINT != 0 {
            return false;
        }
    }
    metadata.is_file()
}

fn verify_exact_file_contents(
    path: &std::path::Path,
    expected_bytes: &[u8],
    mismatch_message: &str,
) -> Result<(), String> {
    verify_exact_file_sections(path, &[expected_bytes], mismatch_message)
}

fn verify_exact_file_sections(
    path: &std::path::Path,
    sections: &[&[u8]],
    mismatch_message: &str,
) -> Result<(), String> {
    let expected_length = sections.iter().try_fold(0u64, |total, section| {
        u64::try_from(section.len())
            .ok()
            .and_then(|byte_count| total.checked_add(byte_count))
            .ok_or_else(|| mismatch_message.to_owned())
    })?;
    let mut file = open_for_exact_replay(path)
        .map_err(|error| format!("failed to replay {}: {error}", path.display()))?;
    let metadata = file
        .metadata()
        .map_err(|error| format!("failed to replay {}: {error}", path.display()))?;
    if !is_plain_regular_file(&metadata) || metadata.len() != expected_length {
        return Err(mismatch_message.to_owned());
    }
    let mut replay_buffer = vec![0u8; 64 * 1024];
    for section in sections {
        for expected_chunk in section.chunks(replay_buffer.len()) {
            let replayed_chunk = &mut replay_buffer[..expected_chunk.len()];
            match file.read_exact(replayed_chunk) {
                Ok(()) => {}
                Err(error) if error.kind() == std::io::ErrorKind::UnexpectedEof => {
                    return Err(mismatch_message.to_owned());
                }
                Err(error) => {
                    return Err(format!("failed to replay {}: {error}", path.display()));
                }
            }
            if replayed_chunk != expected_chunk {
                return Err(mismatch_message.to_owned());
            }
        }
    }
    // Confirm EOF after the last expected chunk so concurrent appends after
    // `metadata()` are caught.
    loop {
        match file.read(&mut replay_buffer[..1]) {
            Ok(0) => break,
            Ok(_) => return Err(mismatch_message.to_owned()),
            Err(error) if error.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(error) => {
                return Err(format!("failed to replay {}: {error}", path.display()));
            }
        }
    }
    Ok(())
}

fn create_new_staged_file(staged: &std::path::Path) -> std::io::Result<std::fs::File> {
    let mut options = std::fs::OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.custom_flags(libc::O_NOFOLLOW);
    }
    options.open(staged)
}

#[cfg(unix)]
fn make_open_file_executable(file: &std::fs::File, path: &std::path::Path) -> Result<(), String> {
    use std::os::unix::fs::PermissionsExt;

    file.set_permissions(std::fs::Permissions::from_mode(0o755))
        .map_err(|error| format!("failed to make {} executable: {error}", path.display()))
}

#[cfg(not(unix))]
fn make_open_file_executable(_file: &std::fs::File, _path: &std::path::Path) -> Result<(), String> {
    Ok(())
}

fn create_and_replay_staged(
    destination_path: &std::path::Path,
    bytes: &[u8],
    executable: bool,
) -> Result<std::path::PathBuf, String> {
    create_and_replay_staged_sections(destination_path, &[bytes], executable)
}

fn create_and_replay_staged_sections(
    destination_path: &std::path::Path,
    sections: &[&[u8]],
    executable: bool,
) -> Result<std::path::PathBuf, String> {
    let mut staged_and_file = None;
    for _ in 0..MAXIMUM_STAGE_ATTEMPTS {
        let sequence = NEXT_STAGE_SEQUENCE.fetch_add(1, Ordering::Relaxed);
        let candidate = stage_path_for_sequence(destination_path, sequence)?;
        match create_new_staged_file(&candidate) {
            Ok(file) => {
                staged_and_file = Some((candidate, file));
                break;
            }
            Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(error) => {
                return Err(format!("failed to stage {}: {error}", candidate.display()));
            }
        }
    }
    let Some((staged, mut file)) = staged_and_file else {
        return Err(format!(
            "failed to stage {}: staging name space exhausted",
            destination_path.display()
        ));
    };
    let write_result = sections
        .iter()
        .try_for_each(|section| file.write_all(section))
        .and_then(|()| file.flush())
        .map_err(|error| format!("failed to stage {}: {error}", staged.display()))
        .and_then(|()| {
            if executable {
                make_open_file_executable(&file, &staged)
            } else {
                Ok(())
            }
        });
    drop(file);
    if let Err(error) = write_result {
        let _ = std::fs::remove_file(&staged);
        return Err(error);
    }
    if let Err(error) = verify_exact_file_sections(
        &staged,
        sections,
        "staged native output bytes failed exact replay",
    ) {
        let _ = std::fs::remove_file(&staged);
        return Err(error);
    }
    Ok(staged)
}

pub fn stage_exact_bytes(
    path: &std::path::Path,
    bytes: &[u8],
    executable: bool,
) -> Result<StagedFile, String> {
    let staged = create_and_replay_staged(path, bytes, executable)?;
    Ok(StagedFile {
        staged,
        destination: path.to_path_buf(),
        bytes: bytes.to_vec(),
    })
}

fn replay_installed_product(product: &StagedFile) -> Result<(), String> {
    verify_exact_file_contents(
        &product.destination,
        &product.bytes,
        "published native output bytes failed exact replay",
    )
}

// Install every staged member in order and replay each installed file. If any
// step fails, we unlink only the members already installed by this attempt and
// clean up any remaining un-installed staged files so new bytes never sit beside
// an older companion; untouched later destinations stay intact, and overwritten
// destinations are not restored.
pub fn install_staged_files(products: &[StagedFile]) -> Result<(), String> {
    let mut installed_count = 0;
    for product in products {
        let installation = install_staged(&product.staged, &product.destination).and_then(|()| {
            installed_count += 1;
            replay_installed_product(product)
        });
        if let Err(mut error) = installation {
            for installed_product in &products[..installed_count] {
                match std::fs::remove_file(&installed_product.destination) {
                    Ok(()) => {}
                    Err(cleanup_error) if cleanup_error.kind() == std::io::ErrorKind::NotFound => {}
                    Err(cleanup_error) => error.push_str(&format!(
                        "; failed to remove incomplete publication {}: {cleanup_error}",
                        installed_product.destination.display()
                    )),
                }
            }
            for remaining_product in &products[installed_count..] {
                let _ = std::fs::remove_file(&remaining_product.staged);
            }
            return Err(error);
        }
    }
    Ok(())
}

#[cfg(unix)]
fn install_staged(staged: &std::path::Path, path: &std::path::Path) -> Result<(), String> {
    std::fs::rename(staged, path)
        .map_err(|error| format!("failed to publish {}: {error}", path.display()))
}

// Windows `std::fs::rename` does not replace an existing file atomically, so we
// remove any prior destination (including dangling symlinks) without following it.
#[cfg(not(unix))]
fn install_staged(staged: &std::path::Path, path: &std::path::Path) -> Result<(), String> {
    match std::fs::symlink_metadata(path) {
        Ok(_) => std::fs::remove_file(path)
            .map_err(|error| format!("failed to replace {}: {error}", path.display()))?,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
        Err(error) => {
            return Err(format!("failed to inspect {}: {error}", path.display()));
        }
    }
    std::fs::rename(staged, path)
        .map_err(|error| format!("failed to publish {}: {error}", path.display()))
}

#[cfg(unix)]
pub fn make_executable(path: &std::path::Path) -> Result<(), String> {
    let file = open_for_exact_replay(path)
        .map_err(|error| format!("failed to make {} executable: {error}", path.display()))?;
    let metadata = file
        .metadata()
        .map_err(|error| format!("failed to make {} executable: {error}", path.display()))?;
    if !metadata.is_file() {
        return Err(format!(
            "failed to make {} executable: target is not a regular file",
            path.display()
        ));
    }
    make_open_file_executable(&file, path)
}

#[cfg(not(unix))]
pub fn make_executable(_path: &std::path::Path) -> Result<(), String> {
    Ok(())
}

#[cfg(all(test, any(unix, windows)))]
mod tests {
    use super::*;
    use crate::temporary_directory::TemporaryDirectory;
    use std::ffi::OsString;

    fn publish_pair(binary: &std::path::Path, companion: &std::path::Path) {
        let products = [
            stage_exact_bytes(binary, b"program", false).unwrap(),
            stage_exact_bytes(companion, b"proof", false).unwrap(),
        ];
        install_staged_files(&products).unwrap();
        assert_eq!(std::fs::read(binary).unwrap(), b"program");
        assert_eq!(std::fs::read(companion).unwrap(), b"proof");
    }

    #[test]
    fn distinct_native_filenames_keep_their_own_staged_contents() {
        #[cfg(windows)]
        let native_name = {
            use std::os::windows::ffi::OsStringExt;
            OsString::from_wide(&[0xd800])
        };
        #[cfg(unix)]
        let native_name = {
            use std::os::unix::ffi::OsStringExt;
            OsString::from_vec(vec![0xff])
        };
        let directory = TemporaryDirectory::create("native-output-names", false).unwrap();
        let binary = directory.path().join(native_name);
        let companion = directory.path().join("omega-output");
        let replacement = directory.path().join("\u{fffd}");
        assert_ne!(
            stage_path_for_sequence(&binary, 0).unwrap(),
            stage_path_for_sequence(&replacement, 0).unwrap()
        );

        // Probe the volume independently. APFS can reject the name before staging.
        #[cfg(target_os = "macos")]
        match std::fs::File::create_new(&binary) {
            Ok(file) => {
                drop(file);
                std::fs::remove_file(&binary).unwrap();
            }
            Err(error) if matches!(error.raw_os_error(), Some(libc::EINVAL | libc::EILSEQ)) => {
                assert!(stage_exact_bytes(&binary, b"program", false).is_err());
                assert_eq!(std::fs::read_dir(directory.path()).unwrap().count(), 0);
                return;
            }
            Err(error) => panic!("unexpected native filename error: {error}"),
        }
        publish_pair(&binary, &companion);
    }

    #[test]
    fn unicode_and_replacement_character_outputs_do_not_collide() {
        let directory = TemporaryDirectory::create("unicode-outputs", false).unwrap();
        publish_pair(
            &directory.path().join("omega-λ"),
            &directory.path().join("omega-\u{fffd}"),
        );
    }

    #[test]
    fn failed_replay_removes_installed_members_and_leaves_later_outputs_untouched() {
        let directory = TemporaryDirectory::create("failed-replay", false).unwrap();
        let paths = ["program", "proof", "manifest"].map(|name| directory.path().join(name));
        std::fs::write(&paths[2], b"old").unwrap();
        let products = paths
            .each_ref()
            .map(|path| stage_exact_bytes(path, b"new", false).unwrap());
        // A same-length change after staging must be caught by post-install replay.
        std::fs::write(&products[1].staged, b"bad").unwrap();
        let error = install_staged_files(&products).unwrap_err();
        assert!(error.contains("failed exact replay"), "{error}");
        assert!(!paths[0].try_exists().unwrap());
        assert!(!paths[1].try_exists().unwrap());
        assert!(!products[2].staged.try_exists().unwrap());
        assert_eq!(std::fs::read(&paths[2]).unwrap(), b"old");
    }

    #[test]
    fn streaming_publish_exact_file_bytes_verifies_multi_chunk_payloads() {
        let directory = TemporaryDirectory::create("streaming-publish", false).unwrap();
        let output = directory.path().join("artifact.bin");
        let payload: Vec<u8> = (0..20_000usize)
            .map(|byte_index| (byte_index % 251) as u8)
            .collect();
        publish_exact_file_bytes(&output, &payload).unwrap();
        assert_eq!(std::fs::read(&output).unwrap(), payload);
        assert!(verify_exact_file_contents(&output, &payload[..19_999], "mismatch").is_err());
    }

    #[test]
    fn repeated_staging_uses_distinct_paths_and_failed_publish_cleans_staged_file() {
        let directory = TemporaryDirectory::create("distinct-staging", false).unwrap();
        let destination = directory.path().join("artifact.bin");
        let first = stage_exact_bytes(&destination, b"first", false).unwrap();
        let second = stage_exact_bytes(&destination, b"second", false).unwrap();
        assert_ne!(first.staged, second.staged);
        assert_eq!(std::fs::read(&first.staged).unwrap(), b"first");
        assert_eq!(std::fs::read(&second.staged).unwrap(), b"second");
        std::fs::remove_file(&first.staged).unwrap();
        std::fs::remove_file(&second.staged).unwrap();

        let existing_directory = directory.path().join("occupied_dir");
        std::fs::create_dir(&existing_directory).unwrap();
        assert!(publish_exact_file_bytes(&existing_directory, b"payload").is_err());
        let remaining: Vec<_> = std::fs::read_dir(directory.path())
            .unwrap()
            .map(|entry| entry.unwrap().file_name())
            .collect();
        assert_eq!(remaining, vec![OsString::from("occupied_dir")]);
    }

    #[cfg(unix)]
    #[test]
    fn staging_skips_preexisting_symlinks_and_replay_refuses_symlinks_and_fifos() {
        use std::ffi::CString;
        use std::os::unix::ffi::OsStrExt;
        use std::os::unix::fs::{PermissionsExt, symlink};

        let directory = TemporaryDirectory::create("nofollow-staging", false).unwrap();
        let victim = directory.path().join("victim.txt");
        std::fs::write(&victim, b"untouched").unwrap();
        let destination = directory.path().join("program");

        // Plant symlinks on the next two staging sequence slots and verify staging
        // never follows or overwrites `victim`.
        let next_sequence = NEXT_STAGE_SEQUENCE.load(Ordering::Relaxed);
        let trap_a = stage_path_for_sequence(&destination, next_sequence).unwrap();
        let trap_b = stage_path_for_sequence(&destination, next_sequence + 1).unwrap();
        symlink(&victim, &trap_a).unwrap();
        symlink(&victim, &trap_b).unwrap();
        assert_eq!(
            create_new_staged_file(&trap_a).unwrap_err().kind(),
            std::io::ErrorKind::AlreadyExists
        );

        let staged = stage_exact_bytes(&destination, b"binary", true).unwrap();
        assert_ne!(staged.staged, trap_a);
        assert_ne!(staged.staged, trap_b);
        assert_eq!(std::fs::read(&victim).unwrap(), b"untouched");
        assert_eq!(
            std::fs::symlink_metadata(&staged.staged)
                .unwrap()
                .permissions()
                .mode()
                & 0o777,
            0o755
        );
        install_staged_files(&[staged]).unwrap();
        assert_eq!(std::fs::read(&destination).unwrap(), b"binary");

        // Replay must refuse symlinks without following them.
        let link = directory.path().join("replay_link");
        symlink(&victim, &link).unwrap();
        assert!(verify_exact_file_contents(&link, b"untouched", "mismatch").is_err());

        // Replay must reject FIFOs without blocking.
        let fifo = directory.path().join("replay_fifo");
        let fifo_c_string = CString::new(fifo.as_os_str().as_bytes()).unwrap();
        assert_eq!(unsafe { libc::mkfifo(fifo_c_string.as_ptr(), 0o600) }, 0);
        assert!(verify_exact_file_contents(&fifo, b"", "mismatch").is_err());

        // `make_executable` must set 0o755 on a regular file, refuse symlinks
        // without changing the target mode, and refuse FIFOs/directories without blocking.
        std::fs::set_permissions(&victim, std::fs::Permissions::from_mode(0o600)).unwrap();
        assert!(make_executable(&link).is_err());
        assert_eq!(
            std::fs::symlink_metadata(&victim)
                .unwrap()
                .permissions()
                .mode()
                & 0o777,
            0o600
        );
        assert!(make_executable(&fifo).is_err());
        assert!(make_executable(directory.path()).is_err());
        make_executable(&victim).unwrap();
        assert_eq!(
            std::fs::symlink_metadata(&victim)
                .unwrap()
                .permissions()
                .mode()
                & 0o777,
            0o755
        );
    }
}
