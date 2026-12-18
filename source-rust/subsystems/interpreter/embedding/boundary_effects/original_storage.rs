// Host-facing request, root, loan, and reference types for exporting original
// guest storage allocations to an effect handler.

use crate::{TerminalScalarBacking, TerminalScalarValue};
use semantic_vocabulary::{CanonicalStructuralPathSegment, StructuralTypeId};
use std::rc::Rc;
use terminal_psi::{StructuralAccess, TerminalPsiIdentity};

pub(crate) struct OriginalByteCell {
    pub(crate) owner: crate::storage::byte_sequences::ByteSequenceView,
    pub(crate) backing: Rc<dyn TerminalScalarBacking>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TerminalOriginalStorageRoot {
    pub(crate) artifact: TerminalPsiIdentity,
    pub(crate) namespace: u64, // Exposure namespace separating distinct execution instances or raw byte allocations.
    pub(crate) allocation: u64, // Guest opaque_identity of the enclosing allocation (1 for raw byte allocations).
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct OriginalStorageAllocation {
    pub(crate) root: TerminalOriginalStorageRoot,
    pub(crate) structural_type: StructuralTypeId,
}
impl TerminalOriginalStorageRoot {
    pub fn artifact(&self) -> TerminalPsiIdentity {
        self.artifact
    }
    pub fn namespace(&self) -> u64 {
        self.namespace
    }
    pub fn allocation(&self) -> u64 {
        self.allocation
    }
}

#[derive(Debug)]
pub struct TerminalOriginalScalarValue {
    pub(crate) path: Vec<CanonicalStructuralPathSegment>,
    pub(crate) value: TerminalScalarValue,
    pub(crate) backing: Option<Rc<dyn TerminalScalarBacking>>,
}
impl TerminalOriginalScalarValue {
    pub fn path(&self) -> &[CanonicalStructuralPathSegment] {
        &self.path
    }
    pub fn value(&self) -> TerminalScalarValue {
        self.value.clone()
    }
    pub fn backing(&self) -> Option<&Rc<dyn TerminalScalarBacking>> {
        self.backing.as_ref()
    }
}

#[derive(Debug)]
pub struct TerminalOriginalStorageRequest {
    pub(crate) root: TerminalOriginalStorageRoot,
    pub(crate) structural_type: StructuralTypeId,
    pub(crate) argument_index: usize,
    pub(crate) referent: Vec<CanonicalStructuralPathSegment>,
    pub(crate) access: StructuralAccess,
    pub(crate) values: Vec<TerminalOriginalScalarValue>,
    pub(crate) allocation_contents: Vec<TerminalOriginalScalarValue>, // Sibling scalars in the same allocation outside `values`.
    pub(crate) argument_path: Vec<CanonicalStructuralPathSegment>, // Empty for top-level argument requests; non-empty for nested reference targets.
    pub(crate) view_type: StructuralTypeId,
    pub(crate) references: Vec<TerminalOriginalReferenceValue>,
    pub(crate) scalar_projection: Option<
        Vec<(
            Vec<CanonicalStructuralPathSegment>,
            Vec<CanonicalStructuralPathSegment>,
        )>,
    >, // Sorted by view path; maps presented view paths to enclosing allocation paths.
    pub(crate) byte_extent: Option<usize>, // Set only for raw immutable byte allocations not backed by a structural array.
    pub(crate) byte_window: Option<(usize, usize)>, // (offset, length) within the underlying byte allocation.
}
impl TerminalOriginalStorageRequest {
    pub fn byte_extent(&self) -> Option<usize> {
        self.byte_extent
    }
    pub fn root(&self) -> TerminalOriginalStorageRoot {
        self.root
    }
    pub fn structural_type(&self) -> StructuralTypeId {
        self.structural_type
    }
    pub fn argument_index(&self) -> usize {
        self.argument_index
    }
    pub fn referent(&self) -> &[CanonicalStructuralPathSegment] {
        &self.referent
    }
    pub fn access(&self) -> StructuralAccess {
        self.access
    }
    pub fn argument_path(&self) -> &[CanonicalStructuralPathSegment] {
        &self.argument_path
    }
    pub fn view_type(&self) -> StructuralTypeId {
        self.view_type
    }
    pub fn references(&self) -> &[TerminalOriginalReferenceValue] {
        &self.references
    }
    pub fn loan(&self) -> TerminalOriginalStorageLoan {
        TerminalOriginalStorageLoan {
            root: self.root,
            referent: self.referent.clone(),
            scalar_projection: self.scalar_projection.clone(),
            byte_window: self.byte_window,
        }
    }
    pub fn values(&self) -> &[TerminalOriginalScalarValue] {
        &self.values
    }
    pub fn allocation_contents(&self) -> &[TerminalOriginalScalarValue] {
        &self.allocation_contents
    }
}

#[derive(Debug, Clone)]
pub struct TerminalOriginalStorageLoan {
    pub(crate) root: TerminalOriginalStorageRoot,
    pub(crate) referent: Vec<CanonicalStructuralPathSegment>,
    pub(crate) scalar_projection: Option<
        Vec<(
            Vec<CanonicalStructuralPathSegment>,
            Vec<CanonicalStructuralPathSegment>,
        )>,
    >, // Sorted by view path; when None, view paths append directly onto `referent`.
    pub(crate) byte_window: Option<(usize, usize)>,
}
impl TerminalOriginalStorageLoan {
    pub fn byte_window(&self) -> Option<(usize, usize)> {
        self.byte_window
    }
    pub fn root(&self) -> TerminalOriginalStorageRoot {
        self.root
    }
    pub fn referent(&self) -> &[CanonicalStructuralPathSegment] {
        &self.referent
    }

    pub fn scalar_path(
        &self,
        view_path: &[CanonicalStructuralPathSegment],
    ) -> Option<Vec<CanonicalStructuralPathSegment>> {
        if let Some(projection) = &self.scalar_projection {
            let first = projection.first()?;
            match view_path.cmp(first.0.as_slice()) {
                std::cmp::Ordering::Less => return None,
                std::cmp::Ordering::Equal => return Some(first.1.clone()),
                std::cmp::Ordering::Greater => {}
            }
            let last_index = projection.len() - 1;
            if last_index == 0 {
                return None;
            }
            let last = &projection[last_index];
            match view_path.cmp(last.0.as_slice()) {
                std::cmp::Ordering::Greater => return None,
                std::cmp::Ordering::Equal => return Some(last.1.clone()),
                std::cmp::Ordering::Less => {}
            }
            if last_index <= 1 {
                return None;
            }
            let offset = projection[1..last_index]
                .binary_search_by(|(path, _)| path.as_slice().cmp(view_path))
                .ok()?;
            Some(projection[offset + 1].1.clone())
        } else {
            let mut path = Vec::with_capacity(self.referent.len() + view_path.len());
            path.extend_from_slice(&self.referent);
            path.extend_from_slice(view_path);
            Some(path)
        }
    }
}

pub type TerminalOriginalScalarBackings = Vec<Vec<Rc<dyn TerminalScalarBacking>>>;

#[derive(Debug)]
pub struct TerminalOriginalReferenceValue {
    pub(crate) path: Vec<CanonicalStructuralPathSegment>,
    pub(crate) target: TerminalOriginalStorageLoan,
    pub(crate) referent_type: StructuralTypeId,
    pub(crate) access: StructuralAccess,
}
impl TerminalOriginalReferenceValue {
    pub fn path(&self) -> &[CanonicalStructuralPathSegment] {
        &self.path
    }
    pub fn target(&self) -> &TerminalOriginalStorageLoan {
        &self.target
    }
    pub fn referent_type(&self) -> StructuralTypeId {
        self.referent_type
    }
    pub fn access(&self) -> StructuralAccess {
        self.access
    }
}
