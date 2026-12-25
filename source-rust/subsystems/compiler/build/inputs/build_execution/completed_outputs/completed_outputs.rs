// We detach settled required build outputs from scratch staging into an
// immutable, content-addressed `RetainedBuildOutputs` set bound to its
// `BuildObservationIdentity`.
//
// `from_observation` selects only settled `required_output_settlements` from
// the staged output tree and builds a binary manifest prefixed with
// `OMEGA-COMPLETED-BUILD-OUTPUTS-V1\0`, followed by the observation identity,
// tree digest, file count, and each file's relative path, byte length, and
// content digest. The SHA-256 digest of that manifest names the published
// directory `<build_dir>/completed/<hex>`.
//
// On `publish`, we create `<build_dir>/completed/<hex>` with `create_dir`.
// If we won the race (`fresh`), we materialize `files/` first and then publish
// `manifest.bin` atomically. If the directory already exists, we never assume
// a name collision is intact: we delegate to `verification::verify_existing_set`
// to verify `manifest.bin` and every file byte-for-byte before reusing it.

// Provenance:
// - Capability-relative existing-set verification lives in `verification.rs`.

use super::{BuildObservationIdentity, BuildObservationSummary};
use build_consent::build_output::{BuildStagedOutputEntryKind, BuildStagedOutputTree};
use std::path::Path;

mod verification;

#[derive(Debug)]
pub struct RetainedBuildOutputs {
    observation: BuildObservationIdentity,
    tree: BuildStagedOutputTree,
    manifest: Vec<u8>,  // `OMEGA-COMPLETED-BUILD-OUTPUTS-V1\0` wire manifest.
    identity: [u8; 32], // Content digest of `manifest`; hex-encoded as the directory name.
    published_directory: Option<Box<Path>>, // Set once `publish` succeeds; prevents double publication.
}

impl RetainedBuildOutputs {
    pub fn from_observation(observation: &BuildObservationSummary) -> Result<Option<Self>, String> {
        let files = observation
            .required_output_settlements()
            .iter()
            .map(|settlement| {
                (
                    settlement.relative_path(),
                    settlement.staged_file.as_slice(),
                )
            })
            .collect::<Vec<_>>();
        if files.is_empty() {
            return Ok(None);
        }
        let tree = observation
            .staged_output_tree()
            .ok_or("completed build outputs have no retained staged content")?
            .select_files(&files)
            .map_err(|diagnostics| {
                diagnostics
                    .into_iter()
                    .map(|diagnostic| diagnostic.message)
                    .collect::<Vec<_>>()
                    .join("\n")
            })?;
        let observation = observation.identity();
        let mut manifest = b"OMEGA-COMPLETED-BUILD-OUTPUTS-V1\0".to_vec();
        manifest.extend_from_slice(observation.as_bytes());
        manifest.extend_from_slice(&tree.digest());
        crate::codec_bytes::push_encoded(&mut manifest, (files.len() as u64).to_le_bytes());
        for entry in tree.entries() {
            if let BuildStagedOutputEntryKind::File { bytes, .. } = entry.kind() {
                crate::codec_bytes::push_encoded(
                    &mut manifest,
                    (entry.relative_path().len() as u64).to_le_bytes(),
                );
                manifest.extend_from_slice(entry.relative_path());
                crate::codec_bytes::push_encoded(&mut manifest, (bytes.len() as u64).to_le_bytes());
                manifest.extend_from_slice(&crate::digest_encoder::content_identity(bytes));
            }
        }
        let identity = crate::digest_encoder::content_identity(&manifest);
        Ok(Some(Self {
            observation,
            tree,
            manifest,
            identity,
            published_directory: None,
        }))
    }

    pub const fn observation_identity(&self) -> BuildObservationIdentity {
        self.observation
    }
    pub const fn identity(&self) -> &[u8; 32] {
        &self.identity
    }
    pub fn files(&self) -> &BuildStagedOutputTree {
        &self.tree
    }
    pub(crate) fn manifest_bytes(&self) -> &[u8] {
        &self.manifest
    }
    pub fn published_directory(&self) -> Option<&Path> {
        self.published_directory.as_deref()
    }

    pub fn publish(&mut self, build_directory: &Path) -> Result<(), String> {
        if self.published_directory.is_some() {
            return Err("internal compiler error: completed outputs were already recorded".into());
        }
        let name = crate::digest_encoder::hex(self.identity());
        let sets = build_directory.join("completed");
        std::fs::create_dir_all(&sets)
            .map_err(|error| format!("cannot create completed-output directory: {error}"))?;
        let directory = sets.join(&name);
        let fresh = match std::fs::create_dir(&directory) {
            Ok(()) => true,
            Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => false,
            Err(error) => return Err(format!("cannot create completed-output set: {error}")),
        };
        let files = directory.join("files");
        let manifest = directory.join("manifest.bin");
        if fresh {
            std::fs::create_dir(&files)
                .map_err(|error| format!("cannot create completed-output files: {error}"))?;
            self.files()
                .materialize_into(&files)
                .map_err(|error| error.to_string())?;
            platform_custody::file_publication::publish_exact_file_bytes(
                &manifest,
                self.manifest_bytes(),
            )?;
        } else {
            verification::verify_existing_set(
                build_directory,
                &name,
                self.files(),
                self.manifest_bytes(),
            )?;
        }
        self.published_directory = Some(directory.into_boxed_path());
        Ok(())
    }
}
