// Linear `Extent` capability carrier, binary split-lineage tracking, and authority-conserving split, partition, attenuate, merge, and loan operations.

pub(crate) mod diagnostic {
    pub(crate) fn validate_range(base: u64, length: u64) -> Result<(), ExtentDiagnostic> {
        if length == 0 {
            return Err(ExtentDiagnostic(
                "root extent must carry nonempty authority".into(),
            ));
        }
        base.checked_add(length)
            .ok_or_else(|| ExtentDiagnostic("extent range overflows address width".into()))?;
        Ok(())
    }

    pub(crate) fn nonzero_identity(identity: u64, name: &str) -> Result<(), ExtentDiagnostic> {
        if identity == 0 {
            return Err(ExtentDiagnostic(
                format!("normalized {name} identity cannot be zero").into(),
            ));
        }
        Ok(())
    }

    pub(crate) use access_vocabulary::extent_contracts::ExtentDiagnostic;
}

use crate::extents::extent::diagnostic::ExtentDiagnostic;
use crate::extents::loans::ExtentLoan;
#[cfg(test)]
use crate::extents::roots::root_origins::ExtentProgramLocalOrigin;
use crate::extents::roots::root_origins::{ExtentProviderIssuance, ExtentRootOrigin};
use access_vocabulary::extent_contracts::{
    AddressSpaceId, ExtentLineageId, ExtentProvenanceId, ExtentRights, MappingEraId,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum SplitBranch {
    Lower,
    Upper,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct SplitPath {
    bits: u64, // Inline bit-packed binary split history (LSB = most recent branch) for depths 0..=64.
    depth: u8, // Number of bits stored in `bits`; reaches 64 before spilling to `overflow`.
    overflow: Vec<SplitBranch>, // Heap spill for splits deeper than 64 levels.
}

impl SplitPath {
    pub(crate) const fn new() -> Self {
        Self {
            bits: 0,
            depth: 0,
            overflow: Vec::new(),
        }
    }

    pub(crate) fn push(&mut self, branch: SplitBranch) {
        if self.depth < 64 {
            let bit = u64::from(matches!(branch, SplitBranch::Upper));
            self.bits = (self.bits << 1) | bit;
            self.depth += 1;
        } else {
            self.overflow.push(branch);
        }
    }

    pub(crate) fn last(&self) -> Option<SplitBranch> {
        if let Some(&branch) = self.overflow.last() {
            return Some(branch);
        }
        if self.depth == 0 {
            return None;
        }
        Some(if self.bits & 1 == 0 {
            SplitBranch::Lower
        } else {
            SplitBranch::Upper
        })
    }

    pub(crate) fn pop(&mut self) -> Option<SplitBranch> {
        if let Some(branch) = self.overflow.pop() {
            return Some(branch);
        }
        if self.depth == 0 {
            return None;
        }
        let branch = if self.bits & 1 == 0 {
            SplitBranch::Lower
        } else {
            SplitBranch::Upper
        };
        self.bits >>= 1;
        self.depth -= 1;
        Some(branch)
    }

    pub(crate) fn are_merge_siblings(&self, other: &Self) -> bool {
        match (self.overflow.is_empty(), other.overflow.is_empty()) {
            (true, true) => {
                self.depth > 0
                    && self.depth == other.depth
                    && (self.bits >> 1) == (other.bits >> 1)
                    && (self.bits & 1) != (other.bits & 1)
            }
            (false, false) => {
                self.depth == 64
                    && other.depth == 64
                    && self.bits == other.bits
                    && self
                        .overflow
                        .split_last()
                        .zip(other.overflow.split_last())
                        .is_some_and(|((ab, ap), (bb, bp))| ab != bb && ap == bp)
            }
            _ => false,
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Lineage {
    pub(crate) root: ExtentLineageId,
    pub(crate) path: SplitPath,
}

impl Lineage {
    pub(crate) const fn root(root: ExtentLineageId) -> Self {
        Self {
            root,
            path: SplitPath::new(),
        }
    }

    pub(crate) fn split_children(self) -> (Self, Self) {
        let mut lower_path = self.path.clone();
        lower_path.push(SplitBranch::Lower);
        let mut upper_path = self.path;
        upper_path.push(SplitBranch::Upper);
        (
            Self {
                root: self.root,
                path: lower_path,
            },
            Self {
                root: self.root,
                path: upper_path,
            },
        )
    }

    #[cfg(test)]
    pub(crate) fn into_parent(mut self) -> Self {
        self.path.pop();
        self
    }

    pub(crate) fn parent_clone(&self) -> Self {
        let mut path = self.path.clone();
        path.pop();
        Self {
            root: self.root,
            path,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExtentSharingMode {
    Exclusive,
    PeerShared,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Extent {
    pub(crate) base: u64,
    pub(crate) length: u64, // Always nonzero for minted roots and valid splits; `base + length` never overflows `u64`.
    pub(crate) address_space: AddressSpaceId,
    pub(crate) rights: ExtentRights, // Monotonically attenuable; never widened.
    pub(crate) provenance: ExtentProvenanceId,
    pub(crate) era: MappingEraId,
    pub(crate) origin: ExtentRootOrigin,
    pub(crate) lineage: Lineage, // Root lineage plus binary split path; only exact split siblings may merge.
    pub(crate) sharing: ExtentSharingMode, // `PeerShared` forbids minting exclusive (`loan_mut`) borrows.
}

impl Extent {
    get_fields!(copy &self;
        base: u64,
        length: u64,
        address_space: AddressSpaceId,
        provenance: ExtentProvenanceId,
        era: MappingEraId,
        origin: ExtentRootOrigin,
        sharing: ExtentSharingMode,
    );
    get_fields!(ref &self; rights: ExtentRights);

    pub const fn end(&self) -> u64 {
        self.base + self.length
    }

    pub const fn provider_issuance(&self) -> Option<ExtentProviderIssuance> {
        self.origin.provider_issuance()
    }

    #[cfg(test)]
    pub const fn program_local_origin(&self) -> Option<ExtentProgramLocalOrigin> {
        self.origin.program_local()
    }

    pub const fn lineage_root(&self) -> ExtentLineageId {
        self.lineage.root
    }

    #[cfg(test)]
    pub fn split_at(self, lower_length: u64) -> Result<(Self, Self), SplitError> {
        if lower_length == 0 || lower_length >= self.length {
            return Err(SplitError {
                extent: self,
                diagnostic: ExtentDiagnostic(
                    "split point must produce two nonempty child extents".into(),
                ),
            });
        }

        Ok(self.split_at_validated(lower_length))
    }

    #[cfg(test)]
    fn split_at_validated(self, lower_length: u64) -> (Self, Self) {
        debug_assert!(lower_length > 0 && lower_length < self.length);

        let upper_base = self.base + lower_length;
        let upper_length = self.length - lower_length;
        let (lower_lineage, upper_lineage) = self.lineage.split_children();

        let lower = Self {
            length: lower_length,
            rights: self.rights.clone(),
            lineage: lower_lineage,
            ..self
        };
        let upper = Self {
            base: upper_base,
            length: upper_length,
            lineage: upper_lineage,
            ..self
        };
        (lower, upper)
    }

    #[cfg(test)]
    pub fn partition_owned(
        self,
        offset: u64,
        length: u64,
    ) -> Result<OwnedExtentPartition, OwnedPartitionError> {
        if length == 0 {
            return Err(OwnedPartitionError {
                extent: self,
                diagnostic: ExtentDiagnostic(
                    "owned subextent must carry nonempty authority".into(),
                ),
            });
        }
        let Some(end) = offset.checked_add(length) else {
            return Err(OwnedPartitionError {
                extent: self,
                diagnostic: ExtentDiagnostic("owned subextent range overflows".into()),
            });
        };
        if end > self.length {
            let parent_length = self.length;
            return Err(OwnedPartitionError {
                extent: self,
                diagnostic: ExtentDiagnostic(
                    format!("owned subextent {offset}..{end} exceeds {parent_length}-byte parent")
                        .into(),
                ),
            });
        }

        let (before, selected, after) = match (offset, end == self.length) {
            (0, true) => (None, self, None),
            (0, false) => {
                let (selected, after) = self.split_at_validated(length);
                (None, selected, Some(after))
            }
            (_, true) => {
                let (before, selected) = self.split_at_validated(offset);
                (Some(before), selected, None)
            }
            (_, false) => {
                let (before, tail) = self.split_at_validated(offset);
                let (selected, after) = tail.split_at_validated(length);
                (Some(before), selected, Some(after))
            }
        };
        Ok(OwnedExtentPartition {
            before,
            selected,
            after,
        })
    }

    #[cfg(test)]
    pub fn attenuate(self, rights: ExtentRights) -> Result<Self, AttenuationError> {
        if !self.rights.contains(&rights) {
            return Err(AttenuationError {
                extent: self,
                diagnostic: ExtentDiagnostic("attenuation cannot add extent rights".into()),
            });
        }
        Ok(Self { rights, ..self })
    }

    #[cfg(test)]
    pub fn merge(self, other: Self) -> Result<Self, Box<MergeError>> {
        if let Err(diagnostic) = validate_merge(&self, &other) {
            return Err(Box::new(MergeError {
                first: self,
                second: other,
                diagnostic,
            }));
        }

        let (lower, upper) = if self.base < other.base {
            (self, other)
        } else {
            (other, self)
        };
        let parent_lineage = lower.lineage.into_parent();
        Ok(Self {
            length: lower.length + upper.length,
            lineage: parent_lineage,
            ..lower
        })
    }

    pub fn loan(&self, offset: u64, length: u64) -> Result<ExtentLoan<'_>, ExtentDiagnostic> {
        ExtentLoan::shared(self, offset, length)
    }

    pub fn loan_mut(
        &mut self,
        offset: u64,
        length: u64,
    ) -> Result<ExtentLoan<'_>, ExtentDiagnostic> {
        if self.sharing == ExtentSharingMode::PeerShared {
            return Err(ExtentDiagnostic(
                "a writable peer cannot mint an exclusive borrow".into(),
            ));
        }
        ExtentLoan::exclusive(self, offset, length)
    }
}

#[cfg(test)]
#[derive(Debug)]
pub struct OwnedExtentPartition {
    before: Option<Extent>,
    selected: Extent,
    after: Option<Extent>,
}

#[cfg(test)]
impl OwnedExtentPartition {
    pub const fn before(&self) -> Option<&Extent> {
        self.before.as_ref()
    }

    get_fields!(ref &self; selected: Extent);

    pub const fn after(&self) -> Option<&Extent> {
        self.after.as_ref()
    }

    pub fn into_parts(self) -> (Option<Extent>, Extent, Option<Extent>) {
        (self.before, self.selected, self.after)
    }

    pub fn rejoin(self) -> Extent {
        let mut restored = self.selected;
        if let Some(after) = self.after {
            restored = restored
                .merge(after)
                .expect("private owned partition retains exact upper sibling");
        }
        if let Some(before) = self.before {
            restored = before
                .merge(restored)
                .expect("private owned partition retains exact lower sibling");
        }
        restored
    }
}

#[cfg(test)]
fn validate_merge(first: &Extent, second: &Extent) -> Result<(), ExtentDiagnostic> {
    if first.address_space != second.address_space
        || first.rights != second.rights
        || first.provenance != second.provenance
        || first.era != second.era
        || first.sharing != second.sharing
    {
        return Err(ExtentDiagnostic(
            "merge requires identical space, rights, provenance, era, and sharing".into(),
        ));
    }
    if first.lineage.root != second.lineage.root {
        return Err(ExtentDiagnostic(
            "numeric adjacency cannot merge independent authority lineages".into(),
        ));
    }
    if first.origin != second.origin {
        return Err(ExtentDiagnostic(
            "merge requires identical exact root-origin evidence".into(),
        ));
    }
    if first.lineage.path.last().is_none() || second.lineage.path.last().is_none() {
        return Err(ExtentDiagnostic(
            "root extents have no merge sibling".into(),
        ));
    }
    if !first.lineage.path.are_merge_siblings(&second.lineage.path) {
        return Err(ExtentDiagnostic(
            "merge requires the two children of one conserved split".into(),
        ));
    }

    let (lower, upper) = if first.base < second.base {
        (first, second)
    } else {
        (second, first)
    };
    let Some(lower_end) = lower.base.checked_add(lower.length) else {
        return Err(ExtentDiagnostic("lower extent range overflows".into()));
    };
    if lower_end != upper.base
        || !matches!(lower.lineage.path.last(), Some(SplitBranch::Lower))
        || !matches!(upper.lineage.path.last(), Some(SplitBranch::Upper))
    {
        return Err(ExtentDiagnostic(
            "merge children do not restore their split geometry".into(),
        ));
    }
    lower
        .length
        .checked_add(upper.length)
        .ok_or_else(|| ExtentDiagnostic("merged extent length overflows".into()))?;
    Ok(())
}

#[cfg(test)]
conserved_error!(
    #[derive(Debug, PartialEq, Eq)]
    pub struct SplitError { extent: Extent } => into_extent
);

#[cfg(test)]
conserved_error!(
    #[derive(Debug, PartialEq, Eq)]
    pub struct OwnedPartitionError { extent: Extent } => into_extent
);

#[cfg(test)]
conserved_error!(
    #[derive(Debug, PartialEq, Eq)]
    pub struct AttenuationError { extent: Extent } => into_extent
);

#[cfg(test)]
conserved_error!(
    #[derive(Debug, PartialEq, Eq)]
    pub struct MergeError { first: Extent, second: Extent } => into_extents
);
