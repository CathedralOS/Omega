// Caller-supplied package source, dependency, and independent-component
// binding carriers for one package compilation.

use crate::build_declarations::DependencyPurpose;
use crate::package::canonical_source_root;
use crate::source::source_snapshot;
use build_consent::filesystem_authority::CanonicalFilesystemMetadataIndex;
use record_storage::{Record, RecordError, RecordReader, RecordWriter};
use semantic_vocabulary::PackageKeyIdentity;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use terminal_psi::TerminalPsiIdentity;

#[derive(Debug, Clone)]
pub struct PackageSourceBinding {
    pub(in crate::package) build_entries: crate::package::PackageBuildEntries, // Entered Build files verified against `captured_source`.
    pub(in crate::package) identity: PackageKeyIdentity,
    pub(in crate::package) canonical_name: Box<str>, // Must be lowercase `snake_case`; validated during graph construction.
    pub(in crate::package) resolution: Option<[u8; 32]>, // Optional `ImmutableSourceResolution` digest from the resolver.
    pub(in crate::package) source_root: Box<Path>, // Physical root (or logical root when `captured_source` is set).
    pub(in crate::package) local_lineage:
        Option<build_consent::source_acquisition::ExternalLocalLineage>, // Authored directory preserved across immutable snapshots for overlap checks.
    pub(in crate::package) preparing_source: Option<crate::CapturedLocalSource>, // Original acquisition before a Build returned a successor directory.
    pub(in crate::package) canonical_source_metadata: Option<CanonicalFilesystemMetadataIndex>, // Allowed only on the root package when `captured_source` is absent.
    pub(in crate::package) captured_source:
        Option<Arc<build_consent::source_acquisition::capture::CapturedSourceTree>>,
    pub(in crate::package) captured_build_source:
        Option<build_consent::build_output::CapturedBuildSourceInput>, // Retained Build input derived from `captured_source`.
}

impl PartialEq for PackageSourceBinding {
    fn eq(&self, other: &Self) -> bool {
        let same_captured = match (&self.captured_source, &other.captured_source) {
            (Some(left), Some(right)) => Arc::ptr_eq(left, right) || left == right,
            (None, None) => true,
            _ => false,
        };
        self.identity == other.identity
            && self.canonical_name == other.canonical_name
            && self.resolution == other.resolution
            && self.source_root == other.source_root
            && self.local_lineage == other.local_lineage
            && self.build_entries == other.build_entries
            && self.preparing_source == other.preparing_source
            && self.canonical_source_metadata == other.canonical_source_metadata
            && self.captured_build_source == other.captured_build_source
            && same_captured
    }
}

impl Eq for PackageSourceBinding {}

impl PackageSourceBinding {
    pub fn new(
        identity: PackageKeyIdentity,
        canonical_name: impl Into<String>,
        source_root: PathBuf,
    ) -> Self {
        Self {
            build_entries: Default::default(),
            identity,
            canonical_name: canonical_name.into().into_boxed_str(),
            resolution: None,
            source_root: source_root.into_boxed_path(),
            local_lineage: None,
            preparing_source: None,
            canonical_source_metadata: None,
            captured_source: None,
            captured_build_source: None,
        }
    }

    /// A returned directory changes what the compiler reads. The original package
    /// still determines whether two acquisitions overlapped on the host.
    pub fn with_preparing_source(mut self, source: Option<crate::CapturedLocalSource>) -> Self {
        self.preparing_source = source;
        self
    }

    /// Reuse the root's prepared compiler input only for the same acquisition
    /// and the same directory returned by the Build.
    pub fn can_reuse_for(
        &self,
        requested: &Self,
        entries: &crate::package::PackageBuildEntries,
        selected: Option<&Arc<build_consent::source_acquisition::capture::CapturedSourceTree>>,
    ) -> bool {
        let same_captured = match (self.captured_source.as_ref(), selected) {
            (Some(left), Some(right)) => Arc::ptr_eq(left, right) || left == right,
            (None, None) => true,
            _ => false,
        };
        self.identity == requested.identity
            && self.canonical_name == requested.canonical_name
            && self.resolution == requested.resolution
            && self.source_root == requested.source_root
            && self.local_lineage == requested.local_lineage
            && self.preparing_source == requested.preparing_source
            && &self.build_entries == entries
            && same_captured
    }

    pub fn with_build_entries(
        mut self,
        entries: crate::package::PackageBuildEntries,
    ) -> Result<Self, String> {
        let tree = self
            .captured_source
            .as_deref()
            .ok_or("entered Build files require a captured package")?;
        entries.require_capture(tree)?;
        self.build_entries = entries;
        Ok(self)
    }

    /// The resolver keeps each local package in a separate immutable snapshot.
    /// Preserve its authored directory for comparing ownership across snapshots.
    pub fn with_local_lineage(
        mut self,
        lineage: &build_consent::source_acquisition::ExternalLocalLineage,
    ) -> Self {
        self.local_lineage = Some(lineage.clone());
        self
    }

    pub fn with_resolution(
        mut self,
        resolution: &build_consent::source_acquisition::ImmutableSourceResolution,
    ) -> Self {
        self.resolution = Some(resolution.identity_digest());
        self
    }

    pub fn with_captured_source(
        mut self,
        tree: Arc<build_consent::source_acquisition::capture::CapturedSourceTree>,
    ) -> Result<Self, String> {
        self.build_entries.require_capture(&tree)?;
        let input = source_snapshot::retained_source_input_cached(&tree)?;
        self.canonical_source_metadata = None;
        self.captured_source = Some(tree);
        self.captured_build_source = Some(input);
        Ok(self)
    }

    pub fn with_canonical_source_metadata(mut self) -> Result<Self, String> {
        if self.captured_source.is_some() {
            return Ok(self);
        }
        let canonical_root = canonical_source_root(&self.source_root)?;
        self.canonical_source_metadata = Some(source_snapshot::capture(&canonical_root)?);
        Ok(self)
    }

    pub const fn identity(&self) -> PackageKeyIdentity {
        self.identity
    }

    pub fn canonical_name(&self) -> &str {
        &self.canonical_name
    }

    pub fn build_entries(&self) -> &crate::package::PackageBuildEntries {
        &self.build_entries
    }

    pub fn source_root(&self) -> &Path {
        &self.source_root
    }

    pub fn canonical_source_metadata(&self) -> Option<&CanonicalFilesystemMetadataIndex> {
        self.canonical_source_metadata.as_ref().or_else(|| {
            self.captured_build_source
                .as_ref()
                .map(|input| input.canonical_source_metadata())
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct PackageDependencyBinding {
    pub(in crate::package) max_reach: semantic_vocabulary::dependency_reach::DependencyReach,
    pub(in crate::package) requester: PackageKeyIdentity,
    pub(in crate::package) alias: Box<str>,
    pub(in crate::package) target: PackageKeyIdentity,
    pub(in crate::package) purpose: DependencyPurpose,
}

impl PackageDependencyBinding {
    pub fn new(
        requester: PackageKeyIdentity,
        alias: impl Into<String>,
        target: PackageKeyIdentity,
    ) -> Self {
        Self::for_purpose(requester, alias, target, DependencyPurpose::Product)
    }

    pub fn for_purpose(
        requester: PackageKeyIdentity,
        alias: impl Into<String>,
        target: PackageKeyIdentity,
        purpose: DependencyPurpose,
    ) -> Self {
        Self {
            requester,
            alias: alias.into().into_boxed_str(),
            max_reach: Default::default(),
            target,
            purpose,
        }
    }

    pub fn with_max_reach(
        mut self,
        max_reach: semantic_vocabulary::dependency_reach::DependencyReach,
    ) -> Self {
        self.max_reach = max_reach;
        self
    }

    pub fn max_reach(&self) -> &semantic_vocabulary::dependency_reach::DependencyReach {
        &self.max_reach
    }

    pub const fn requester(&self) -> PackageKeyIdentity {
        self.requester
    }

    pub fn alias(&self) -> &str {
        &self.alias
    }

    pub const fn target(&self) -> PackageKeyIdentity {
        self.target
    }

    pub const fn purpose(&self) -> DependencyPurpose {
        self.purpose
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IndependentComponentDescription {
    package: PackageKeyIdentity, // Dependency package compiled as its own independent component.
    expected_subject: TerminalPsiIdentity, // Expected checked Terminal Psi identity verified at settlement.
    /// Independent selections of this package's checked Product for the same target (sorted, unique).
    independent_suppliers: Vec<PackageKeyIdentity>,
    description: Arc<[u8]>, // Unverified component description bytes checked by downstream settlement.
}

impl Record for IndependentComponentDescription {
    fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> {
        output.record(|output| {
            self.package.write(output)?;
            self.expected_subject.write(output)?;
            output.sequence(self.independent_suppliers.len())?;
            for supplier in &self.independent_suppliers {
                supplier.write(output)?;
            }
            self.description.write(output)
        })
    }

    fn read<Context>(input: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        input.record(|input| {
            let package = PackageKeyIdentity::read(input)?;
            let expected_subject = TerminalPsiIdentity::read(input)?;
            let length = input.sequence::<PackageKeyIdentity>()?;
            let mut independent_suppliers: Vec<PackageKeyIdentity> = Vec::with_capacity(length);
            for _ in 0..length {
                let supplier = PackageKeyIdentity::read(input)?;
                if independent_suppliers
                    .last()
                    .is_none_or(|last| *last < supplier)
                {
                    independent_suppliers.push(supplier);
                } else {
                    match crate::package::search_sorted(&independent_suppliers, &supplier) {
                        Ok(_) => return Err(input.error("duplicate set entry")),
                        Err(index) => independent_suppliers.insert(index, supplier),
                    }
                }
            }
            let description = Arc::<[u8]>::read(input)?;
            Ok(Self {
                package,
                expected_subject,
                independent_suppliers,
                description,
            })
        })
    }
}

impl IndependentComponentDescription {
    pub fn new(
        package: PackageKeyIdentity,
        expected_subject: TerminalPsiIdentity,
        independent_suppliers: impl IntoIterator<Item = PackageKeyIdentity>,
        description: Vec<u8>,
    ) -> Self {
        let mut independent_suppliers: Vec<PackageKeyIdentity> =
            independent_suppliers.into_iter().collect();
        if independent_suppliers.len() > 1
            && !independent_suppliers
                .windows(2)
                .all(|pair| pair[0] < pair[1])
        {
            if !independent_suppliers.is_sorted() {
                independent_suppliers.sort_unstable();
            }
            independent_suppliers.dedup();
        }
        Self {
            package,
            expected_subject,
            independent_suppliers,
            description: Arc::from(description),
        }
    }

    pub const fn package(&self) -> PackageKeyIdentity {
        self.package
    }

    pub const fn expected_subject(&self) -> TerminalPsiIdentity {
        self.expected_subject
    }

    pub fn independent_suppliers(&self) -> &[PackageKeyIdentity] {
        &self.independent_suppliers
    }

    pub fn description(&self) -> &[u8] {
        &self.description
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn independent_component_suppliers_canonicalize_sorted_and_unsorted_inputs() {
        let package = PackageKeyIdentity::from_digest([1u8; 32]).unwrap();
        let subject = TerminalPsiIdentity {
            vocabulary_marker: terminal_psi::VocabularyMarker::CURRENT,
            program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([2u8; 32]),
        };
        let a = PackageKeyIdentity::from_digest([3u8; 32]).unwrap();
        let b = PackageKeyIdentity::from_digest([4u8; 32]).unwrap();
        let c = PackageKeyIdentity::from_digest([5u8; 32]).unwrap();

        let sorted = IndependentComponentDescription::new(package, subject, [a, b, c], vec![1]);
        assert_eq!(sorted.independent_suppliers(), &[a, b, c]);

        let unsorted_dup =
            IndependentComponentDescription::new(package, subject, [c, a, b, a, c], vec![1]);
        assert_eq!(unsorted_dup.independent_suppliers(), &[a, b, c]);
    }
}
