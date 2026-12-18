// Durable build observation records produced when a Build evaluation settles
// its filesystem, generated-source, and required-output obligations.

use build_consent::build_output::BuildStagedOutputTree;
pub use build_consent::build_output::{
    BuildCanonicalSourceMetadataIdentity, BuildCapturedSourceInventory,
};

pub use build_consent::filesystem_authority::{
    FilesystemGrantAccess as BuildFilesystemGrantAccess,
    FilesystemGrantRefusal as BuildFilesystemGrantRefusal,
    FilesystemGrantRefusalReason as BuildFilesystemGrantRefusalReason,
    FilesystemLogicalHandleIdentity as BuildFilesystemLogicalHandleIdentity,
    FilesystemLogicalHandleInput as BuildFilesystemLogicalHandleInput,
    FilesystemLogicalHandleInputResolution as BuildFilesystemLogicalHandleInputResolution,
    FilesystemLogicalHandleKind as BuildFilesystemLogicalHandleKind,
    FilesystemLogicalHandleOutput as BuildFilesystemLogicalHandleOutput,
    FilesystemLogicalHandleOutputSource as BuildFilesystemLogicalHandleOutputSource,
    FilesystemObservationProvider as BuildFilesystemProvider,
    FilesystemOperationResult as BuildFilesystemOperationResult,
};
pub use build_model::contracts::BuildEvaluationUsage;

// @Volatile: Bump whenever the persisted observation layout or hashed fields change.
pub const BUILD_OBSERVATION_SCHEMA_VERSION: u32 = 86;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, record_storage::Record)]
pub struct BuildActivation {
    pub(crate) root_package_identity: Option<semantic_vocabulary::PackageKeyIdentity>, // `None` for anonymous builds outside a package.
    pub(crate) root_role: Option<crate::BuildDeclarationKind>, // Declared root role when known at activation time.
    pub(crate) build_execution_profile: Option<target::TargetProfile>, // Target profile the Build itself ran under, if profiled.
}

impl BuildActivation {
    pub const fn root_package_identity(&self) -> Option<semantic_vocabulary::PackageKeyIdentity> {
        self.root_package_identity
    }

    pub const fn root_role(&self) -> Option<crate::BuildDeclarationKind> {
        self.root_role
    }

    pub const fn build_execution_profile(&self) -> Option<target::TargetProfile> {
        self.build_execution_profile
    }
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct BuildFilesystemAuthorizedPath {
    pub(crate) operand_ordinal: u8,
    pub(crate) access: BuildFilesystemGrantAccess,
    pub(crate) root: BuildFilesystemRoot,
    pub(crate) relative_path: Vec<u8>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum BuildFilesystemRoot {
    Source,
    Output,
    /// Relative to the guest root among this activation's live directory grants.
    MappedDirectories,
}

impl BuildFilesystemAuthorizedPath {
    pub const fn operand_ordinal(&self) -> u8 {
        self.operand_ordinal
    }

    pub const fn access(&self) -> BuildFilesystemGrantAccess {
        self.access
    }

    pub const fn root(&self) -> BuildFilesystemRoot {
        self.root
    }

    pub fn relative_path(&self) -> &[u8] {
        &self.relative_path
    }
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct BuildFilesystemOperationAttempt {
    pub(crate) operation_tag: u16,
    pub(crate) provider: BuildFilesystemProvider,
    pub(crate) result: BuildFilesystemOperationResult,
    pub(crate) post_error: i32,
    pub(crate) authorized_paths: Vec<BuildFilesystemAuthorizedPath>,
    pub(crate) logical_handle_inputs: Vec<BuildFilesystemLogicalHandleInput>,
    pub(crate) logical_handle_output: Option<BuildFilesystemLogicalHandleOutput>,
    pub(crate) retired_logical_handles: Vec<BuildFilesystemLogicalHandleIdentity>,
    pub(crate) grant_refusals: Vec<BuildFilesystemGrantRefusal>,
}

impl BuildFilesystemOperationAttempt {
    pub const fn operation_tag(&self) -> u16 {
        self.operation_tag
    }

    pub const fn provider(&self) -> BuildFilesystemProvider {
        self.provider
    }

    pub const fn result(&self) -> BuildFilesystemOperationResult {
        self.result
    }

    pub const fn post_error(&self) -> i32 {
        self.post_error
    }

    pub fn authorized_paths(&self) -> &[BuildFilesystemAuthorizedPath] {
        &self.authorized_paths
    }

    pub fn logical_handle_inputs(&self) -> &[BuildFilesystemLogicalHandleInput] {
        &self.logical_handle_inputs
    }

    pub const fn logical_handle_output(&self) -> Option<BuildFilesystemLogicalHandleOutput> {
        self.logical_handle_output
    }

    pub fn retired_logical_handles(&self) -> &[BuildFilesystemLogicalHandleIdentity] {
        &self.retired_logical_handles
    }

    pub fn grant_refusals(&self) -> &[BuildFilesystemGrantRefusal] {
        &self.grant_refusals
    }
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct BuildObservationSummary {
    pub(crate) filesystem_host_observed: bool, // True when the Build touched a host filesystem provider rather than pure virtual execution.
    pub(crate) filesystem_operation_schema_version: u32, // Schema version of `filesystem_operation_attempts` rows.
    pub(crate) filesystem_operation_attempts: Vec<BuildFilesystemOperationAttempt>, // Recorded filesystem calls in execution order.
    pub(crate) canonical_source_metadata_identity: Option<BuildCanonicalSourceMetadataIdentity>, // Present when canonical `Build::Source` metadata was observed.
    pub(crate) activation: BuildActivation, // Package, role, and host profile that ran this Build.
    pub(crate) captured_source_inventory: Option<BuildCapturedSourceInventory>, // Inventory commitment when the Build read from a captured source snapshot.
    pub(super) product_source_tree: Option<BuildStagedOutputTree>, // Optional staged directory promoted as a source overlay for the immediate Product.
    pub(super) generated_sources: Vec<build_consent::build_output::PackageGeneratedSource>, // Generated `.omg` files emitted for Product compilation.
    pub(crate) required_output_settlements: Vec<BuildRequiredOutputSettlement>, // Completed `BuildOutput::require` obligations in issue order.
    pub(crate) staged_output_tree: Option<BuildStagedOutputTree>, // Sealed private staging tree, when any staged output was created.
    pub(crate) build_log: Vec<u8>, // Captured `BuildLog` bytes emitted during evaluation.
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct BuildRequiredOutputSettlement {
    pub(crate) relative_path: Vec<u8>, // Declared required-output path relative to the Output root.
    pub(super) staged_file: Vec<u8>,   // Exact sealed path inside staged-output custody.
    pub(crate) sealed_attempt_ordinal: u64, // Operation attempt ordinal at which the staged file was sealed.
}

impl BuildRequiredOutputSettlement {
    pub fn relative_path(&self) -> &[u8] {
        &self.relative_path
    }

    pub const fn sealed_attempt_ordinal(&self) -> u64 {
        self.sealed_attempt_ordinal
    }
}

impl BuildObservationSummary {
    pub const fn schema_version(&self) -> u32 {
        BUILD_OBSERVATION_SCHEMA_VERSION
    }

    pub const fn filesystem_host_observed(&self) -> bool {
        self.filesystem_host_observed
    }

    pub const fn filesystem_operation_schema_version(&self) -> u32 {
        self.filesystem_operation_schema_version
    }

    pub const fn canonical_source_metadata_identity(
        &self,
    ) -> Option<BuildCanonicalSourceMetadataIdentity> {
        self.canonical_source_metadata_identity
    }

    pub const fn activation(&self) -> BuildActivation {
        self.activation
    }

    pub const fn captured_source_inventory(&self) -> Option<BuildCapturedSourceInventory> {
        self.captured_source_inventory
    }

    pub const fn staged_output_tree(&self) -> Option<&BuildStagedOutputTree> {
        self.staged_output_tree.as_ref()
    }

    pub fn build_log(&self) -> &[u8] {
        &self.build_log
    }

    pub fn product_source_tree(&self) -> Option<&BuildStagedOutputTree> {
        self.product_source_tree.as_ref()
    }

    pub fn generated_sources(&self) -> &[build_consent::build_output::PackageGeneratedSource] {
        &self.generated_sources
    }

    pub fn required_output_settlements(&self) -> &[BuildRequiredOutputSettlement] {
        &self.required_output_settlements
    }

    pub fn filesystem_operation_attempts(&self) -> &[BuildFilesystemOperationAttempt] {
        &self.filesystem_operation_attempts
    }
}
