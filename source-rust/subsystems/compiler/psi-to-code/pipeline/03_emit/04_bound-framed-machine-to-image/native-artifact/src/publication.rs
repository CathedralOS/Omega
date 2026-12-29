// Support module for `native-artifact`: prepares and seals domain-separated publication and installation receipts for direct native executables, dynamic ELF images, and Wasm modules.

use crate::digest_encoder::DomainDigestEncoder;
use crate::{RetainedDynamicElfArtifact, RetainedNativeArtifact};
use std::path::{Path, PathBuf};
use std::sync::Arc;

macro_rules! publication_digest {
    ($name:ident) => {
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub struct $name([u8; 32]);

        impl $name {
            pub const fn from_digest(digest: [u8; 32]) -> Self {
                Self(digest)
            }

            pub const fn as_bytes(&self) -> &[u8; 32] {
                &self.0
            }
        }
    };
}

pub(crate) use publication_digest;

// Hash of the artifact identity, semantic bytes, target, symbols and backend reports.
publication_digest!(NativePublicationInputsDigest);
publication_digest!(NativePublicationEvidenceDigest);
publication_digest!(ExecutableContainerDigest);
publication_digest!(ExecutableInstallationEvidenceDigest);
publication_digest!(PackageComponentDigest);
publication_digest!(NativePackageEvidenceDigest);

pub fn executable_installation_evidence_digest(
    publication_evidence_digest: NativePublicationEvidenceDigest,
    callback_placement_identity_report_fingerprint: u64,
    output_path: &std::path::Path,
    container_byte_count: usize,
    container_digest: ExecutableContainerDigest,
) -> ExecutableInstallationEvidenceDigest {
    let mut digest =
        DomainDigestEncoder::new(b"omega.installed-executable-publication-evidence.blake3.v1\0");
    let path = output_path.as_os_str().as_encoded_bytes();
    let mut prefix = [0u8; 49];
    prefix[0..32].copy_from_slice(publication_evidence_digest.as_bytes());
    prefix[32..40].copy_from_slice(&callback_placement_identity_report_fingerprint.to_le_bytes());
    prefix[40] = 0;
    prefix[41..49].copy_from_slice(&(path.len() as u64).to_le_bytes());
    digest.raw(&prefix);
    digest.raw(path);
    let mut suffix = [0u8; 40];
    suffix[0..8].copy_from_slice(&(container_byte_count as u64).to_le_bytes());
    suffix[8..40].copy_from_slice(container_digest.as_bytes());
    digest.raw(&suffix);
    ExecutableInstallationEvidenceDigest::from_digest(digest.finish())
}

fn hash_domain_prefixed_parallel(
    domain: &[u8],
    prefix: &[u8],
    body: &[u8],
    suffix: &[u8],
) -> [u8; 32] {
    use wire::crypto::blake3::{CHUNK_LEN_BYTES, Hasher, hash_full_chunks_range};
    use worker_budget::prelude::*;

    let header_len = domain.len() + prefix.len();
    let workers = worker_budget::current_workers();
    if header_len > CHUNK_LEN_BYTES || body.len() < 128 * 1024 || workers <= 1 {
        let mut digest = DomainDigestEncoder::new(domain);
        digest.raw(prefix);
        digest.raw(body);
        digest.raw(suffix);
        return digest.finish();
    }
    let first_chunk_fill = CHUNK_LEN_BYTES - header_len;
    let remaining = &body[first_chunk_fill..];
    let full_chunks = if suffix.is_empty() {
        (remaining.len().saturating_sub(1)) / CHUNK_LEN_BYTES
    } else {
        remaining.len() / CHUNK_LEN_BYTES
    };
    if full_chunks < workers * 4 {
        let mut digest = DomainDigestEncoder::new(domain);
        digest.raw(prefix);
        digest.raw(body);
        digest.raw(suffix);
        return digest.finish();
    }

    let chunks_per_worker = full_chunks.div_ceil(workers);
    let mut chaining_values = vec![[0u32; 8]; full_chunks];
    chaining_values
        .par_chunks_mut(chunks_per_worker)
        .enumerate()
        .for_each(|(slice_index, out_chaining_values)| {
            let chunk_offset = slice_index * chunks_per_worker;
            let byte_start = chunk_offset * CHUNK_LEN_BYTES;
            let byte_end = byte_start + out_chaining_values.len() * CHUNK_LEN_BYTES;
            // Chunk 0 carries `domain || prefix || body[..first_chunk_fill]`.
            hash_full_chunks_range(
                &remaining[byte_start..byte_end],
                (chunk_offset + 1) as u64,
                out_chaining_values,
            );
        });

    let mut hasher = Hasher::new();
    hasher.update(domain);
    hasher.update(prefix);
    hasher.update(&body[..first_chunk_fill]);
    hasher.add_full_chunk_chaining_values(&chaining_values);
    hasher.update(&remaining[full_chunks * CHUNK_LEN_BYTES..]);
    hasher.update(suffix);
    hasher.finalize().into()
}

pub(crate) fn native_publication_inputs_digest(
    native_artifact_identity: &[u8; 32],
    semantic_bytes: &[u8],
    target: target::NativeTarget,
    final_image_symbol_digest: image::FinalImageSymbolDigest,
    inventory_digest: image::PlacedExecutableRegionInventoryDigest,
    inventory_report_fingerprint: u64,
) -> NativePublicationInputsDigest {
    // Provider boundary reports are already bound by the artifact identity.
    let mut prefix = [0u8; 40];
    prefix[0..32].copy_from_slice(native_artifact_identity);
    prefix[32..40].copy_from_slice(&(semantic_bytes.len() as u64).to_le_bytes());
    let mut suffix = [0u8; 90];
    suffix[0..18].copy_from_slice(&target.wire_identity_bytes());
    suffix[18..50].copy_from_slice(final_image_symbol_digest.as_bytes());
    suffix[50..82].copy_from_slice(inventory_digest.as_bytes());
    suffix[82..90].copy_from_slice(&inventory_report_fingerprint.to_le_bytes());
    NativePublicationInputsDigest::from_digest(hash_domain_prefixed_parallel(
        b"omega.native-publication-inputs.blake3.v3\0",
        &prefix,
        semantic_bytes,
        &suffix,
    ))
}

pub(crate) fn native_publication_evidence_digest(
    native_artifact_identity: &[u8; 32],
    publication_inputs_digest: NativePublicationInputsDigest,
    callback_placement_identity_report_fingerprint: u64,
    inventory_digest: image::PlacedExecutableRegionInventoryDigest,
    inventory_report_fingerprint: u64,
    container_byte_count: usize,
    container_digest: ExecutableContainerDigest,
) -> NativePublicationEvidenceDigest {
    let mut digest = DomainDigestEncoder::new(b"omega.native-publication-evidence.blake3.v2\0");
    let mut payload = [0u8; 152];
    payload[0..32].copy_from_slice(native_artifact_identity);
    payload[32..64].copy_from_slice(publication_inputs_digest.as_bytes());
    payload[64..96].copy_from_slice(inventory_digest.as_bytes());
    payload[96..104].copy_from_slice(&callback_placement_identity_report_fingerprint.to_le_bytes());
    payload[104..112].copy_from_slice(&inventory_report_fingerprint.to_le_bytes());
    payload[112..120].copy_from_slice(&(container_byte_count as u64).to_le_bytes());
    payload[120..152].copy_from_slice(container_digest.as_bytes());
    digest.raw(&payload);
    NativePublicationEvidenceDigest::from_digest(digest.finish())
}

pub fn executable_container_digest(bytes: &[u8]) -> ExecutableContainerDigest {
    let length_prefix = (bytes.len() as u64).to_le_bytes();
    ExecutableContainerDigest::from_digest(hash_domain_prefixed_parallel(
        b"omega.published-executable-container.blake3.v1\0",
        &length_prefix,
        bytes,
        &[],
    ))
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExecutablePublicationReceipt {
    pub(crate) output_path: Arc<Path>, // Installed filesystem path bound into `installation_evidence_digest`.
    pub(crate) native_artifact_identity: [u8; 32], // Identity of the retained native artifact being published.
    pub(crate) publication_inputs_digest: NativePublicationInputsDigest, // Digest over artifact identity, semantic bytes, target, symbols, and inventory.
    pub(crate) callback_placement_identity_report_fingerprint: u64, // Fingerprint of the callback placement report.
    pub(crate) inventory_digest: image::PlacedExecutableRegionInventoryDigest, // Digest of placed executable regions in the container.
    pub(crate) inventory_report_fingerprint: u64, // Fingerprint of the executable-region inventory report.
    pub(crate) publication_evidence_digest: NativePublicationEvidenceDigest, // Digest sealing artifact, inputs, inventory, and container bytes.
    pub(crate) container_byte_count: usize, // Exact byte length of the emitted executable container.
    pub(crate) container_digest: ExecutableContainerDigest, // Domain-separated digest of the emitted container bytes.
    pub(crate) installation_evidence_digest: ExecutableInstallationEvidenceDigest, // Final digest binding `publication_evidence_digest` to `output_path`.
}

impl ExecutablePublicationReceipt {
    pub fn new(
        output_path: impl Into<Arc<Path>>,
        native_artifact_identity: [u8; 32],
        publication_inputs_digest: NativePublicationInputsDigest,
        callback_placement_identity_report_fingerprint: u64,
        inventory_digest: image::PlacedExecutableRegionInventoryDigest,
        inventory_report_fingerprint: u64,
        publication_evidence_digest: NativePublicationEvidenceDigest,
        container_byte_count: usize,
        container_digest: ExecutableContainerDigest,
        installation_evidence_digest: ExecutableInstallationEvidenceDigest,
    ) -> Self {
        Self {
            output_path: output_path.into(),
            native_artifact_identity,
            publication_inputs_digest,
            callback_placement_identity_report_fingerprint,
            inventory_digest,
            inventory_report_fingerprint,
            publication_evidence_digest,
            container_byte_count,
            container_digest,
            installation_evidence_digest,
        }
    }

    pub fn output_path(&self) -> &std::path::Path {
        &self.output_path
    }

    pub const fn publication_inputs_digest(&self) -> NativePublicationInputsDigest {
        self.publication_inputs_digest
    }

    pub const fn native_artifact_identity(&self) -> &[u8; 32] {
        &self.native_artifact_identity
    }

    pub const fn callback_placement_identity_report_fingerprint(&self) -> u64 {
        self.callback_placement_identity_report_fingerprint
    }

    pub const fn inventory_digest(&self) -> image::PlacedExecutableRegionInventoryDigest {
        self.inventory_digest
    }

    pub const fn inventory_report_fingerprint(&self) -> u64 {
        self.inventory_report_fingerprint
    }

    pub const fn publication_evidence_digest(&self) -> NativePublicationEvidenceDigest {
        self.publication_evidence_digest
    }

    pub const fn container_byte_count(&self) -> usize {
        self.container_byte_count
    }

    pub const fn container_digest(&self) -> ExecutableContainerDigest {
        self.container_digest
    }

    pub const fn installation_evidence_digest(&self) -> ExecutableInstallationEvidenceDigest {
        self.installation_evidence_digest
    }

    pub fn has_consistent_installation_identity(&self) -> bool {
        self.publication_evidence_digest
            == native_publication_evidence_digest(
                &self.native_artifact_identity,
                self.publication_inputs_digest,
                self.callback_placement_identity_report_fingerprint,
                self.inventory_digest,
                self.inventory_report_fingerprint,
                self.container_byte_count,
                self.container_digest,
            )
            && self.installation_evidence_digest
                == executable_installation_evidence_digest(
                    self.publication_evidence_digest,
                    self.callback_placement_identity_report_fingerprint,
                    &self.output_path,
                    self.container_byte_count,
                    self.container_digest,
                )
    }
}

pub struct PreparedExecutablePublication<'artifact> {
    artifact: &'artifact RetainedNativeArtifact,
    container_digest: ExecutableContainerDigest,
    publication_inputs_digest: NativePublicationInputsDigest,
}

impl<'artifact> PreparedExecutablePublication<'artifact> {
    pub fn new(artifact: &'artifact RetainedNativeArtifact) -> Result<Self, String> {
        let output = artifact.image().output();
        // Reject directory separators or traversal components so publication
        // only names a single local filename within the caller's target directory.
        if Path::new(output.file_name.as_ref()).components().count() != 1 {
            return Err("native artifact supplied a non-local output filename".to_owned());
        }
        let native_artifact_identity = *artifact.identity().as_bytes();
        let (container_digest, publication_inputs_digest) = worker_budget::join(
            || executable_container_digest(&output.bytes),
            || {
                native_publication_inputs_digest(
                    &native_artifact_identity,
                    artifact.semantic_bytes(),
                    artifact.target(),
                    artifact.image().final_image_symbol_digest(),
                    output.executable_regions.inventory_digest,
                    output.executable_regions.inventory_report_fingerprint,
                )
            },
        );
        Ok(Self {
            artifact,
            container_digest,
            publication_inputs_digest,
        })
    }

    pub const fn container_digest(&self) -> ExecutableContainerDigest {
        self.container_digest
    }

    pub fn into_receipt(
        self,
        output_path: PathBuf,
    ) -> Result<ExecutablePublicationReceipt, String> {
        let artifact = self.artifact;
        let output = artifact.image().output();
        let native_artifact_identity = *artifact.identity().as_bytes();
        let publication_inputs_digest = self.publication_inputs_digest;
        let publication_evidence_digest = native_publication_evidence_digest(
            &native_artifact_identity,
            publication_inputs_digest,
            output.callback_placement_identity_report_fingerprint,
            output.executable_regions.inventory_digest,
            output.executable_regions.inventory_report_fingerprint,
            output.bytes.len(),
            self.container_digest,
        );
        let installation_evidence_digest = executable_installation_evidence_digest(
            publication_evidence_digest,
            output.callback_placement_identity_report_fingerprint,
            &output_path,
            output.bytes.len(),
            self.container_digest,
        );
        Ok(ExecutablePublicationReceipt::new(
            output_path,
            native_artifact_identity,
            publication_inputs_digest,
            output.callback_placement_identity_report_fingerprint,
            output.executable_regions.inventory_digest,
            output.executable_regions.inventory_report_fingerprint,
            publication_evidence_digest,
            output.bytes.len(),
            self.container_digest,
            installation_evidence_digest,
        ))
    }
}

pub struct PreparedDynamicElfPublication<'artifact> {
    artifact: &'artifact RetainedDynamicElfArtifact,
    container_digest: ExecutableContainerDigest,
}

impl<'artifact> PreparedDynamicElfPublication<'artifact> {
    pub fn new(artifact: &'artifact RetainedDynamicElfArtifact) -> Result<Self, String> {
        let output = artifact.image().output();
        if Path::new(output.file_name.as_ref()).components().count() != 1 {
            return Err("dynamic ELF artifact supplied a non-local output filename".to_owned());
        }
        Ok(Self {
            artifact,
            container_digest: executable_container_digest(&output.bytes),
        })
    }

    pub const fn container_digest(&self) -> ExecutableContainerDigest {
        self.container_digest
    }

    pub fn into_receipt(self, output_path: impl Into<Arc<Path>>) -> DynamicElfPublicationReceipt {
        let container_byte_count = self.artifact.image().output().bytes.len();
        let dynamic_elf_artifact_identity = *self.artifact.identity().as_bytes();
        DynamicElfPublicationReceipt {
            output_path: output_path.into(),
            dynamic_elf_artifact_identity,
            container_byte_count,
            container_digest: self.container_digest,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DynamicElfPublicationReceipt {
    output_path: Arc<Path>, // Installed filesystem path for the dynamic ELF image.
    dynamic_elf_artifact_identity: [u8; 32], // Identity of the retained dynamic ELF artifact.
    container_byte_count: usize, // Exact byte length of the emitted ELF container.
    container_digest: ExecutableContainerDigest, // Domain-separated digest of the ELF container bytes.
}

impl DynamicElfPublicationReceipt {
    pub fn output_path(&self) -> &Path {
        &self.output_path
    }

    pub const fn dynamic_elf_artifact_identity(&self) -> &[u8; 32] {
        &self.dynamic_elf_artifact_identity
    }

    pub const fn container_byte_count(&self) -> usize {
        self.container_byte_count
    }

    pub const fn container_digest(&self) -> ExecutableContainerDigest {
        self.container_digest
    }
}

pub struct PreparedWasmPublication<'artifact> {
    artifact: &'artifact crate::RetainedWasmArtifact,
    container_digest: ExecutableContainerDigest,
}

impl<'artifact> PreparedWasmPublication<'artifact> {
    pub fn new(artifact: &'artifact crate::RetainedWasmArtifact) -> Result<Self, String> {
        artifact.validate().map_err(|error| error.to_owned())?;
        if Path::new(artifact.file_name()).components().count() != 1 {
            return Err("wasm artifact supplied a non-local output filename".to_owned());
        }
        Ok(Self {
            artifact,
            container_digest: executable_container_digest(artifact.wasm_bytes()),
        })
    }

    pub const fn container_digest(&self) -> ExecutableContainerDigest {
        self.container_digest
    }

    pub fn into_receipt(self, output_path: impl Into<Arc<Path>>) -> WasmPublicationReceipt {
        let output_path = output_path.into();
        let container_byte_count = self.artifact.wasm_bytes().len();
        let wasm_artifact_identity = *self.artifact.identity().as_bytes();
        let installation_evidence_digest = wasm_installation_evidence_digest(
            &wasm_artifact_identity,
            &output_path,
            container_byte_count,
            self.container_digest,
        );
        WasmPublicationReceipt {
            output_path,
            wasm_artifact_identity,
            container_byte_count,
            container_digest: self.container_digest,
            installation_evidence_digest,
        }
    }
}

fn wasm_installation_evidence_digest(
    wasm_artifact_identity: &[u8; 32],
    output_path: &Path,
    container_byte_count: usize,
    container_digest: ExecutableContainerDigest,
) -> [u8; 32] {
    let mut digest = crate::digest_encoder::DomainDigestEncoder::new(
        b"omega.installed-wasm-publication-evidence.blake3.v1\0",
    );
    let path = output_path.as_os_str().as_encoded_bytes();
    let mut prefix = [0u8; 40];
    prefix[0..32].copy_from_slice(wasm_artifact_identity);
    prefix[32..40].copy_from_slice(&(path.len() as u64).to_le_bytes());
    digest.raw(&prefix);
    digest.raw(path);
    let mut suffix = [0u8; 40];
    suffix[0..8].copy_from_slice(&(container_byte_count as u64).to_le_bytes());
    suffix[8..40].copy_from_slice(container_digest.as_bytes());
    digest.raw(&suffix);
    digest.finish()
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WasmPublicationReceipt {
    output_path: Arc<Path>, // Installed filesystem path bound into `installation_evidence_digest`.
    wasm_artifact_identity: [u8; 32], // Identity of the retained Wasm artifact.
    container_byte_count: usize, // Exact byte length of the emitted Wasm module.
    container_digest: ExecutableContainerDigest, // Domain-separated digest of the Wasm bytes.
    installation_evidence_digest: [u8; 32], // Domain-separated digest binding identity, path, and container.
}

impl WasmPublicationReceipt {
    pub fn output_path(&self) -> &Path {
        &self.output_path
    }

    pub const fn wasm_artifact_identity(&self) -> &[u8; 32] {
        &self.wasm_artifact_identity
    }

    pub const fn container_byte_count(&self) -> usize {
        self.container_byte_count
    }

    pub const fn container_digest(&self) -> ExecutableContainerDigest {
        self.container_digest
    }

    pub const fn installation_evidence_digest(&self) -> &[u8; 32] {
        &self.installation_evidence_digest
    }
}

#[cfg(test)]
mod tests;
