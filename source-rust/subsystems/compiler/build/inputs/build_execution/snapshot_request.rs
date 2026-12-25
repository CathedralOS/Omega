// Initial entry selection, immutable arguments, directory mappings, and
// source/output capture grants for one Build activation.

use crate::BuildSourceCaptureRequest;
use diagnostics::Diagnostic;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BuildSnapshotRequest {
    profile_name: Option<Box<str>>, // Root entry override; never inherited by child activations.
    arguments: std::sync::Arc<[std::sync::Arc<str>]>, // Invocation arguments; never inherited by child activations.
    directories: super::BuildDirectoryMappings, // Extra live or successor directories scoped to this activation.
    delegated_filesystem: Option<super::DelegatedFilesystem>, // Optional parent-delegated filesystem authority.
    required_outputs: Vec<Vec<u8>>, // Package-relative paths declared as required outputs before evaluation.
    product_source_directory: Option<Vec<u8>>, // Canonical staging-relative directory promoted as a Product source overlay; empty selects staging root.
    capture: BuildSnapshotCapture, // Governs which source files are admitted into the Build's read view.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BuildSnapshotCapture {
    RequiredSources,                   // Local Build entry and its admitted source files.
    PackageInventory,                  // Resolver-supplied dependency snapshot.
    Scoped(BuildSourceCaptureRequest), // Explicit invocation inventory of files and subtrees.
}

impl BuildSnapshotRequest {
    /// Resolved dependencies receive their sealed package inventory. A local
    /// invocation without an explicit inventory can read its required source.
    pub fn for_activation(dependency_activation: bool) -> Self {
        Self::new(if dependency_activation {
            BuildSnapshotCapture::PackageInventory
        } else {
            BuildSnapshotCapture::RequiredSources
        })
    }

    pub fn new(capture: BuildSnapshotCapture) -> Self {
        Self {
            profile_name: None,
            arguments: Default::default(),
            required_outputs: Vec::new(),
            capture,
            directories: Default::default(),
            delegated_filesystem: None,
            product_source_directory: None,
        }
    }

    pub fn scoped(
        required_outputs: impl IntoIterator<Item = Vec<u8>>,
        capture: BuildSourceCaptureRequest,
    ) -> Self {
        Self {
            profile_name: None,
            arguments: Default::default(),
            required_outputs: required_outputs.into_iter().collect(),
            capture: BuildSnapshotCapture::Scoped(capture),
            directories: Default::default(),
            delegated_filesystem: None,
            product_source_directory: None,
        }
    }

    /// Select a root entry independently of the target profile. Neither
    /// this selection nor its inputs are inherited by other activations.
    pub fn with_invocation(mut self, profile_name: Option<String>, arguments: Vec<String>) -> Self {
        self.profile_name = profile_name.map(String::into_boxed_str);
        self.arguments = arguments.into_iter().map(std::sync::Arc::from).collect();
        self
    }

    pub fn profile_name(&self) -> Option<&str> {
        self.profile_name.as_deref()
    }

    pub fn arguments(&self) -> std::sync::Arc<[std::sync::Arc<str>]> {
        self.arguments.clone()
    }

    /// Extra live directories belong only to this Build activation.
    pub fn with_directories(
        mut self,
        directories: platform_custody::directory_mappings::DirectoryMappings,
    ) -> Self {
        self.directories = directories.map_backings(super::BuildDirectory::caller);
        self
    }

    pub fn with_successor_directories(
        mut self,
        directories: super::BuildDirectoryMappings,
    ) -> Self {
        self.directories = directories;
        self
    }

    pub fn directories(&self) -> &super::BuildDirectoryMappings {
        &self.directories
    }

    pub fn with_delegated_filesystem(mut self, filesystem: super::DelegatedFilesystem) -> Self {
        self.delegated_filesystem = Some(filesystem);
        self
    }

    pub fn delegated_filesystem(&self) -> Option<&super::DelegatedFilesystem> {
        self.delegated_filesystem.as_ref()
    }

    /// The caller selects a directory of this activation's private staging as
    /// a source overlay for its immediate Product. An empty path selects the
    /// staging root. Other staged files remain outside the source view.
    pub fn with_product_source_directory(
        mut self,
        directory: Vec<u8>,
    ) -> Result<Self, Vec<Diagnostic>> {
        if !build_consent::filesystem_authority::canonical_filesystem_metadata_path_is_canonical(
            &directory, true,
        ) {
            return Err(vec![
                Diagnostic::error(
                    "Product source directory must be relative to the activation's private staging",
                )
                .with_refusal_kind(diagnostics::BuildRefusalKind::OutputCustodyInvalid),
            ]);
        }
        self.product_source_directory = Some(directory);
        Ok(self)
    }

    pub fn product_source_directory(&self) -> Option<&[u8]> {
        self.product_source_directory.as_deref()
    }

    pub fn required_outputs(&self) -> &[Vec<u8>] {
        &self.required_outputs
    }

    pub const fn capture(&self) -> &BuildSnapshotCapture {
        &self.capture
    }
}
