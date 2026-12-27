// Host-facing structural loan buffer (`TerminalBoundaryStructuralBuffer`) and
// reference selection token (`TerminalBoundaryReferenceSelection`), gating mutations to mutable borrows.

use crate::boundary::effects::TerminalEffectRejection;
use crate::boundary::effects::original_storage::TerminalOriginalStorageLoan;
use crate::storage::structural_storage::contents::TerminalBoundaryStorageValue;
use semantic_vocabulary::{CanonicalStructuralPathSegment as Path, StructuralTypeId};
use std::sync::Arc;
use terminal_psi::{StructuralAccess, StructuralPathSegment};

#[derive(Debug)]
pub struct TerminalBoundaryStructuralBuffer {
    pub(crate) original_storage: Option<TerminalOriginalStorageLoan>,
    pub(crate) identity: Arc<()>, // Pointer-compared token pairing this buffer with its `StructuralLoanBinding` or `OwnedPayloadSnapshot`.
    pub(crate) argument_index: usize,
    pub(crate) access: StructuralAccess,
    pub(crate) structural_type: StructuralTypeId,
    pub(crate) values: Arc<[TerminalBoundaryStorageValue]>,
    pub(crate) references: Vec<BoundaryReferenceReplacement>, // Unique per destination path; only accepted when `access == MutableBorrow`.
}

#[derive(Debug, Clone)]
pub struct TerminalBoundaryReferenceSelection {
    pub(crate) identity: Arc<()>, // Pointer-compared in `PartialEq` so selections from distinct captures never alias.
    pub(crate) argument_index: usize,
    pub(crate) path: Vec<Path>,
    pub(crate) access: StructuralAccess,
}

impl PartialEq for TerminalBoundaryReferenceSelection {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.identity, &other.identity)
            && self.argument_index == other.argument_index
            && self.path == other.path
            && self.access == other.access
    }
}
impl Eq for TerminalBoundaryReferenceSelection {}

#[derive(Debug)]
pub(crate) struct BoundaryReferenceReplacement {
    pub path: Vec<StructuralPathSegment>,
    pub source: TerminalBoundaryReferenceSelection,
    pub write: ReferenceOutputWrite,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ReferenceOutputWrite {
    Descriptor,
    Address,
}

impl TerminalBoundaryStructuralBuffer {
    pub fn original_storage(&self) -> Option<&TerminalOriginalStorageLoan> {
        self.original_storage.as_ref()
    }
    pub fn argument_index(&self) -> usize {
        self.argument_index
    }
    pub fn access(&self) -> StructuralAccess {
        self.access
    }
    pub fn structural_type(&self) -> StructuralTypeId {
        self.structural_type
    }
    pub fn values(&self) -> &[TerminalBoundaryStorageValue] {
        &self.values
    }

    pub fn replace_reference(
        &mut self,
        path: &[StructuralPathSegment],
        source: TerminalBoundaryReferenceSelection,
    ) -> Result<(), TerminalEffectRejection> {
        self.stage_reference_replacement(path, source, ReferenceOutputWrite::Descriptor)
    }

    pub fn replace_reference_address(
        &mut self,
        path: &[StructuralPathSegment],
        source: TerminalBoundaryReferenceSelection,
    ) -> Result<(), TerminalEffectRejection> {
        self.stage_reference_replacement(path, source, ReferenceOutputWrite::Address)
    }

    fn stage_reference_replacement(
        &mut self,
        path: &[StructuralPathSegment],
        source: TerminalBoundaryReferenceSelection,
        write: ReferenceOutputWrite,
    ) -> Result<(), TerminalEffectRejection> {
        if self.access != StructuralAccess::MutableBorrow
            || self
                .references
                .iter()
                .any(|replacement| replacement.path == path)
        {
            return Err(TerminalEffectRejection::new(
                "reference output is not one unique mutable slot",
            ));
        }
        self.references.push(BoundaryReferenceReplacement {
            path: path.to_vec(),
            source,
            write,
        });
        Ok(())
    }

    pub fn replace(
        &mut self,
        values: Vec<TerminalBoundaryStorageValue>,
    ) -> Result<(), TerminalEffectRejection> {
        if self.access != StructuralAccess::MutableBorrow {
            return Err(TerminalEffectRejection::new(
                "owned or shared boundary storage cannot be replaced",
            ));
        }
        self.values = Arc::from(values);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_buffer(access: StructuralAccess) -> TerminalBoundaryStructuralBuffer {
        TerminalBoundaryStructuralBuffer {
            original_storage: None,
            identity: Arc::new(()),
            argument_index: 0,
            access,
            structural_type: StructuralTypeId::new(1).unwrap(),
            values: Arc::from([]),
            references: Vec::new(),
        }
    }

    fn sample_selection(identity: &Arc<()>) -> TerminalBoundaryReferenceSelection {
        TerminalBoundaryReferenceSelection {
            identity: Arc::clone(identity),
            argument_index: 0,
            path: Vec::new(),
            access: StructuralAccess::SharedBorrow,
        }
    }

    #[test]
    fn structural_buffer_requires_mutable_borrow_and_unique_reference_slots() {
        let mut shared = sample_buffer(StructuralAccess::SharedBorrow);
        assert!(shared.replace(Vec::new()).is_err());
        let selection = sample_selection(&shared.identity);
        assert!(shared.replace_reference(&[], selection).is_err());

        let mut mutable = sample_buffer(StructuralAccess::MutableBorrow);
        let selection = sample_selection(&mutable.identity);
        let field_a = [StructuralPathSegment::FixedIndex(0)];
        mutable
            .replace_reference(&field_a, selection.clone())
            .unwrap();
        assert!(
            mutable
                .replace_reference_address(&field_a, selection)
                .is_err()
        );
        mutable.replace(Vec::new()).unwrap();
    }
}
