// Memoizes and evaluates whether a structural type's storage graph is statically incapable of retaining a loan.

use crate::StructuralTypes;
use semantic_vocabulary::StructuralTypeId;
use terminal_psi::{StructuralFieldDeclaration, StructuralFieldType, StructuralTypeShape};

#[derive(Default)]
pub(crate) struct EstablishedLoanFreedom {
    dense: Vec<u8>, // Indexed by raw `StructuralTypeId` (< `DENSE_LIMIT`): 0 = unknown, 1 = false, 2 = true.
    sparse_slots: Option<std::sync::Arc<[Option<(StructuralTypeId, bool)>]>>, // Power-of-two open-addressed table for IDs >= `DENSE_LIMIT`; resized at 75% load.
    sparse_count: usize, // Occupied entries in `sparse_slots`.
}

impl EstablishedLoanFreedom {
    const DENSE_LIMIT: usize = 4096;

    fn get(&self, id: StructuralTypeId) -> Option<bool> {
        if let Ok(index) = usize::try_from(id.get())
            && index < Self::DENSE_LIMIT
        {
            return match self.dense.get(index).copied().unwrap_or(0) {
                1 => Some(false),
                2 => Some(true),
                _ => None,
            };
        }
        let slots = self.sparse_slots.as_ref()?;
        let slot_mask = slots.len() - 1;
        let mut slot_position = (mix_structural_type_id(id) as usize) & slot_mask;
        while let Some((candidate, value)) = slots[slot_position] {
            if candidate == id {
                return Some(value);
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
        None
    }

    fn set(&mut self, id: StructuralTypeId, value: bool) {
        if let Ok(index) = usize::try_from(id.get())
            && index < Self::DENSE_LIMIT
        {
            if index >= self.dense.len() {
                self.dense.resize(index + 1, 0);
            }
            self.dense[index] = if value { 2 } else { 1 };
            return;
        }
        let capacity = self.sparse_slots.as_ref().map_or(0, |slots| slots.len());
        if capacity == 0 {
            self.grow_sparse(32);
        } else if (self.sparse_count + 1) * 4 >= capacity * 3 {
            self.grow_sparse(capacity * 2);
        }
        let slots = self
            .sparse_slots
            .as_mut()
            .and_then(std::sync::Arc::get_mut)
            .expect("sparse loan-freedom table initialized");
        let slot_mask = slots.len() - 1;
        let mut slot_position = (mix_structural_type_id(id) as usize) & slot_mask;
        loop {
            match slots[slot_position] {
                None => {
                    slots[slot_position] = Some((id, value));
                    self.sparse_count += 1;
                    return;
                }
                Some((existing_id, _)) if existing_id == id => {
                    slots[slot_position] = Some((id, value));
                    return;
                }
                Some(_) => slot_position = (slot_position + 1) & slot_mask,
            }
        }
    }

    fn grow_sparse(&mut self, next_capacity: usize) {
        let mut next_slots = vec![None; next_capacity];
        let slot_mask = next_capacity - 1;
        if let Some(previous_slots) = self.sparse_slots.take() {
            for entry in previous_slots.iter().flatten().copied() {
                let mut slot_position = (mix_structural_type_id(entry.0) as usize) & slot_mask;
                while next_slots[slot_position].is_some() {
                    slot_position = (slot_position + 1) & slot_mask;
                }
                next_slots[slot_position] = Some(entry);
            }
        }
        self.sparse_slots = Some(std::sync::Arc::from(next_slots));
    }
}

// SplitMix64 finalizer to spread sequential or strided sparse IDs across power-of-two slots.
#[inline]
fn mix_structural_type_id(id: StructuralTypeId) -> u64 {
    let mut state = id.get();
    state ^= state >> 30;
    state = state.wrapping_mul(0xbf58476d1ce4e5b9);
    state ^= state >> 27;
    state = state.wrapping_mul(0x94d049bb133111eb);
    state ^ (state >> 31)
}

pub(crate) fn storage_cannot_retain_loan(
    types: &(impl StructuralTypes + ?Sized),
    structural_type: StructuralTypeId,
    established: &mut EstablishedLoanFreedom,
) -> bool {
    if let Some(result) = established.get(structural_type) {
        return result;
    }
    // Seed `false` before recursing so any recursive structural type cycle
    // breaks immediately and fails closed instead of looping infinitely.
    established.set(structural_type, false);
    let Some(declaration) = types.declaration(structural_type) else {
        return false;
    };
    let result = match &declaration.shape {
        StructuralTypeShape::PrimitiveScalar(_) | StructuralTypeShape::AtomicCell(_) => true,
        StructuralTypeShape::ByteSequence(carrier) => !carrier.is_borrowed(),
        StructuralTypeShape::Record { fields, .. } => {
            fields_cannot_retain_loan(types, fields, established)
        }
        StructuralTypeShape::FixedArray { element, .. } => {
            storage_cannot_retain_loan(types, *element, established)
        }
        StructuralTypeShape::Sum { cases } => cases
            .iter()
            .all(|case| fields_cannot_retain_loan(types, &case.fields, established)),
        StructuralTypeShape::Mixed { fields, cases }
        | StructuralTypeShape::TargetSum { fields, cases, .. } => {
            fields_cannot_retain_loan(types, fields, established)
                && cases
                    .iter()
                    .all(|case| fields_cannot_retain_loan(types, &case.fields, established))
        }
        StructuralTypeShape::TypeParameter
        | StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::ElementView { .. } => false,
    };
    established.set(structural_type, result);
    result
}

fn fields_cannot_retain_loan(
    types: &(impl StructuralTypes + ?Sized),
    fields: &[StructuralFieldDeclaration],
    established: &mut EstablishedLoanFreedom,
) -> bool {
    fields.iter().all(|field| match &field.field_type {
        StructuralFieldType::Scalar(_)
        | StructuralFieldType::Atomic(_)
        | StructuralFieldType::AtomicBoundedInteger(_)
        | StructuralFieldType::RefinedScalar(_)
        | StructuralFieldType::BoundedInteger(_)
        | StructuralFieldType::IeeeFloat(_) => true,
        StructuralFieldType::ByteSequence(carrier)
        | StructuralFieldType::PredicateByteSequence { carrier, .. } => !carrier.is_borrowed(),
        StructuralFieldType::Structural(child) => {
            storage_cannot_retain_loan(types, *child, established)
        }
        StructuralFieldType::Erased { .. } => field.relevance.is_erased(),
    })
}

#[cfg(test)]
mod tests {
    use super::EstablishedLoanFreedom;
    use semantic_vocabulary::StructuralTypeId;

    #[test]
    fn established_loan_freedom_handles_dense_and_sparse_ids() {
        let mut table = EstablishedLoanFreedom::default();
        let dense_id = StructuralTypeId::new(17).unwrap();
        assert_eq!(table.get(dense_id), None);
        table.set(dense_id, false);
        assert_eq!(table.get(dense_id), Some(false));
        table.set(dense_id, true);
        assert_eq!(table.get(dense_id), Some(true));
        assert!(table.sparse_slots.is_none());

        for step in (0..40u64).rev() {
            let sparse_id = StructuralTypeId::new(10_000 + step * 9).unwrap();
            assert_eq!(table.get(sparse_id), None);
            table.set(sparse_id, step % 2 == 0);
        }
        assert!(
            table
                .sparse_slots
                .as_ref()
                .is_some_and(|slots| slots.len() >= 64)
        );
        let overwritten = StructuralTypeId::new(10_000 + 11 * 9).unwrap();
        assert_eq!(table.get(overwritten), Some(false));
        table.set(overwritten, true);
        assert_eq!(table.get(overwritten), Some(true));
        assert_eq!(table.get(StructuralTypeId::new(99_999).unwrap()), None);
    }
}
