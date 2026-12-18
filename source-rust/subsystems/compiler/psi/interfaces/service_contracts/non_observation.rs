// Reachability walk over boundary structural parameters to detect write-only borrows requiring checked non-observation.

use super::super::BoundaryMachineDeclaration;
use crate::{
    ByteSequenceCarrier, StructuralAccess, StructuralTypeDeclaration, StructuralTypeShape,
};
use semantic_vocabulary::StructuralTypeId;

// Hybrid visited set: `StructuralTypeId` is 1-based and normally small, so IDs below
// `DENSE_TYPE_LIMIT` hit a flat `Vec<bool>` in O(1) while any out-of-range IDs spill
// into a sorted `Vec<StructuralTypeId>` instead of allocating an unbounded bitset.
const DENSE_TYPE_LIMIT: usize = 65_536;

#[derive(Default)]
struct DenseTypeSet {
    dense: Vec<bool>,
    sparse: Vec<StructuralTypeId>,
}

impl DenseTypeSet {
    fn insert(&mut self, id: StructuralTypeId) -> bool {
        let raw = id.get() - 1;
        if raw < DENSE_TYPE_LIMIT as u64 {
            let index = raw as usize;
            if index >= self.dense.len() {
                self.dense.resize(index + 1, false);
            }
            if self.dense[index] {
                return false;
            }
            self.dense[index] = true;
            true
        } else if self.sparse.is_empty() {
            self.sparse.push(id);
            true
        } else {
            let last_index = self.sparse.len() - 1;
            match self.sparse[last_index].cmp(&id) {
                std::cmp::Ordering::Less => {
                    self.sparse.push(id);
                    true
                }
                std::cmp::Ordering::Equal => false,
                std::cmp::Ordering::Greater => match self.sparse[0].cmp(&id) {
                    std::cmp::Ordering::Greater => {
                        self.sparse.insert(0, id);
                        true
                    }
                    std::cmp::Ordering::Equal => false,
                    std::cmp::Ordering::Less => {
                        if last_index == 1 {
                            self.sparse.insert(1, id);
                            true
                        } else {
                            match self.sparse[1..last_index].binary_search(&id) {
                                Ok(_) => false,
                                Err(slot) => {
                                    self.sparse.insert(1 + slot, id);
                                    true
                                }
                            }
                        }
                    }
                },
            }
        }
    }
}

impl BoundaryMachineDeclaration {
    pub fn requires_checked_non_observation<'types>(
        &self,
        lookup: impl Fn(StructuralTypeId) -> Option<&'types StructuralTypeDeclaration>,
    ) -> bool {
        if self.structural_parameters.is_empty() {
            return false;
        }
        if self
            .structural_parameters
            .iter()
            .any(|parameter| parameter.access == StructuralAccess::WriteOnlyBorrow)
        {
            return true;
        }
        let mut pending: Vec<_> = self
            .structural_parameters
            .iter()
            .map(|parameter| parameter.structural_type)
            .collect();
        let mut visited = DenseTypeSet::default();
        while let Some(current) = pending.pop() {
            if !visited.insert(current) {
                continue;
            }
            let Some(declaration) = lookup(current) else {
                continue;
            };
            let mut fields_require = |fields: &[crate::StructuralFieldDeclaration]| {
                for field in fields.iter().filter(|field| !field.relevance.is_erased()) {
                    if field
                        .field_type
                        .byte_sequence_carrier()
                        .is_some_and(write_only_bytes)
                    {
                        return true;
                    }
                    if let Some(child) = field.field_type.as_structural() {
                        pending.push(child);
                    }
                }
                false
            };
            match &declaration.shape {
                StructuralTypeShape::Reference { referent, access } => {
                    if *access == StructuralAccess::WriteOnlyBorrow {
                        return true;
                    }
                    pending.push(*referent);
                }
                StructuralTypeShape::ElementView { element, access } => {
                    if *access == Some(StructuralAccess::WriteOnlyBorrow) {
                        return true;
                    }
                    pending.push(*element);
                }
                StructuralTypeShape::ByteSequence(carrier) if write_only_bytes(*carrier) => {
                    return true;
                }
                StructuralTypeShape::Record { fields, .. } if fields_require(fields) => {
                    return true;
                }
                StructuralTypeShape::Sum { cases }
                    if cases.iter().any(|case| fields_require(&case.fields)) =>
                {
                    return true;
                }
                StructuralTypeShape::Mixed { fields, cases }
                    if fields_require(fields)
                        || cases.iter().any(|case| fields_require(&case.fields)) =>
                {
                    return true;
                }
                // A zero-length fixed array holds no elements and cannot expose a write-only borrow.
                StructuralTypeShape::FixedArray { element, length }
                    if *length != crate::ArrayExtent::Literal(0) =>
                {
                    pending.push(*element);
                }
                _ => {}
            }
        }
        false
    }
}

const fn write_only_bytes(carrier: ByteSequenceCarrier) -> bool {
    matches!(
        carrier,
        ByteSequenceCarrier::BorrowedView {
            access: Some(StructuralAccess::WriteOnlyBorrow)
        } | ByteSequenceCarrier::BoundedView {
            access: Some(StructuralAccess::WriteOnlyBorrow),
            ..
        }
    )
}
