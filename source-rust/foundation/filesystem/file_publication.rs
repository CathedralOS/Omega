// Staging, ordered multi-file installation, and exact-byte replay of
// replaceable output files for `filesystem`.

use std::io::Read;

pub fn publish_exact_file_bytes(
    destination_path: &std::path::Path,
    bytes: &[u8],
) -> Result<(), String> {
    let staged_path = stage_path_for(destination_path)?;
    write_and_replay_staged(&staged_path, bytes, false)?;
    install_staged(&staged_path, destination_path)?;
    if let Err(mut error) = verify_exact_file_contents(
        destination_path,
        bytes,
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
    staged: std::path::PathBuf, // Sibling `.<name>.<pid>.tmp` path; process-scoped, so callers must serialize shared destinations.
    destination: std::path::PathBuf, // Final target path installed by rename.
    bytes: Vec<u8>,             // Owned for post-install replay after producer buffers drop.
}

fn format_pid_tmp_suffix(process_id: u32, buffer: &mut [u8; 20]) -> &str {
    let mut digit_bytes = [0u8; 10];
    let mut digit_count = 0usize;
    let mut remaining = process_id;
    loop {
        digit_bytes[digit_count] = b'0' + (remaining % 10) as u8;
        digit_count += 1;
        remaining /= 10;
        if remaining == 0 {
            break;
        }
    }
    buffer[0] = b'.';
    for digit_index in 0..digit_count {
        buffer[1 + digit_index] = digit_bytes[digit_count - 1 - digit_index];
    }
    let suffix_start = 1 + digit_count;
    buffer[suffix_start..suffix_start + 4].copy_from_slice(b".tmp");
    std::str::from_utf8(&buffer[..suffix_start + 4]).expect("ASCII decimal suffix is valid UTF-8")
}

// Build the staging name directly in `OsString` so non-UTF-8 native filenames
// (invalid bytes on Unix or lone UTF-16 surrogates on Windows) never collide
// through lossy U+FFFD conversion.
fn stage_path_for(path: &std::path::Path) -> Result<std::path::PathBuf, String> {
    let parent = path
        .parent()
        .ok_or_else(|| "native publication path has no parent directory".to_owned())?;
    let file_name = path
        .file_name()
        .ok_or_else(|| "native publication path has no file name".to_owned())?;
    let mut suffix_buffer = [0u8; 20];
    let suffix = format_pid_tmp_suffix(std::process::id(), &mut suffix_buffer);
    let mut staged_name = std::ffi::OsString::with_capacity(1 + file_name.len() + suffix.len());
    staged_name.push(".");
    staged_name.push(file_name);
    staged_name.push(suffix);
    Ok(parent.join(staged_name))
}

fn verify_exact_file_contents(
    path: &std::path::Path,
    expected_bytes: &[u8],
    mismatch_message: &str,
) -> Result<(), String> {
    let mut file = std::fs::File::open(path)
        .map_err(|error| format!("failed to replay {}: {error}", path.display()))?;
    let metadata = file
        .metadata()
        .map_err(|error| format!("failed to replay {}: {error}", path.display()))?;
    if metadata.len() != expected_bytes.len() as u64 {
        return Err(mismatch_message.to_owned());
    }
    let mut replay_buffer = [0u8; 8192];
    for expected_chunk in expected_bytes.chunks(replay_buffer.len()) {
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
    // Confirm EOF after the last expected chunk so concurrent appends after
    // `metadata()` are caught.
    if file
        .read(&mut replay_buffer[..1])
        .map_err(|error| format!("failed to replay {}: {error}", path.display()))?
        != 0
    {
        return Err(mismatch_message.to_owned());
    }
    Ok(())
}

fn write_and_replay_staged(
    staged: &std::path::Path,
    bytes: &[u8],
    executable: bool,
) -> Result<(), String> {
    let _ = std::fs::remove_file(staged);
    std::fs::write(staged, bytes)
        .map_err(|error| format!("failed to stage {}: {error}", staged.display()))?;
    if let Err(error) = verify_exact_file_contents(
        staged,
        bytes,
        "staged native output bytes failed exact replay",
    ) {
        let _ = std::fs::remove_file(staged);
        return Err(error);
    }
    if executable && let Err(error) = make_executable(staged) {
        let _ = std::fs::remove_file(staged);
        return Err(error);
    }
    Ok(())
}

pub fn stage_exact_bytes(
    path: &std::path::Path,
    bytes: &[u8],
    executable: bool,
) -> Result<StagedFile, String> {
    let staged = stage_path_for(path)?;
    write_and_replay_staged(&staged, bytes, executable)?;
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
// step fails, we unlink only the members already installed by this attempt so
// new bytes never sit beside an older companion; untouched later destinations
// stay intact, and overwritten destinations are not restored.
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
// remove any prior destination first.
#[cfg(not(unix))]
fn install_staged(staged: &std::path::Path, path: &std::path::Path) -> Result<(), String> {
    if path.exists() {
        std::fs::remove_file(path)
            .map_err(|error| format!("failed to replace {}: {error}", path.display()))?;
    }
    std::fs::rename(staged, path)
        .map_err(|error| format!("failed to publish {}: {error}", path.display()))
}

#[cfg(unix)]
pub fn make_executable(path: &std::path::Path) -> Result<(), String> {
    use std::os::unix::fs::PermissionsExt;

    std::fs::set_permissions(path, std::fs::Permissions::from_mode(0o755))
        .map_err(|error| format!("failed to make {} executable: {error}", path.display()))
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
            stage_path_for(&binary).unwrap(),
            stage_path_for(&replacement).unwrap()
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
}
