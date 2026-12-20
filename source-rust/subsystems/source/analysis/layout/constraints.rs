// Marks record declarations whose field order is fixed by ABI, native-layout, access-view, opaque-carrier, or toolchain contracts.
//
// Constraints are recorded by `declaration_identity` because reordering fields
// on a source declaration changes all of its specializations. Starting from
// every externally visible contract root, we walk transitively through
// references, fixed arrays, element views, and structural fields so nested
// records inside an ABI-visible carrier are also protected.

use terminal_psi::{BoundaryMachineResult, Psi, StructuralRecordStorage, StructuralTypeShape};

pub(super) fn declarations(module: &Psi, peak: &mut usize) -> Vec<bool> {
    let mut pending = Vec::new();
    for boundary in &module.interfaces.boundary_machines {
        pending.extend(boundary.attachment);
        pending.extend(
            boundary
                .structural_parameters
                .iter()
                .map(|parameter| parameter.structural_type),
        );
        if let BoundaryMachineResult::Structural(result) = &boundary.result {
            pending.push(result.structural_type);
        }
    }
    for signature in &module.interfaces.calling_abi_signatures {
        if let Ok(storage) = &signature.storage {
            pending.extend(storage.result);
            for parameter in &storage.parameters {
                pending.push(parameter.structural_type);
                pending.extend(parameter.callback_backing);
            }
        }
    }
    for application in &module.layouts.target_layout_applications {
        pending.extend([application.record, application.schema]);
    }
    pending.extend(
        module
            .layouts
            .native_layouts
            .records()
            .filter(|record| !record.policy_identity.is_absent())
            .map(|record| record.record),
    );
    for plan in &module.access.access_view_plans {
        pending.extend([plan.carrier, plan.schema]);
    }
    pending.extend(
        module
            .access
            .access_lifecycle_plans
            .iter()
            .map(|plan| plan.schema),
    );
    pending.extend(
        module
            .types
            .opaque_representations
            .iter()
            .map(|row| row.carrier),
    );
    for declaration in &module.types.structural_types {
        // A toolchain contract is shared with the native ABI. Its hermetic owner
        // is retained even when this particular entry makes no foreign call.
        if module
            .identities
            .text(declaration.declaration_identity)
            .is_some_and(|owner| owner.starts_with("toolchain-contract::"))
        {
            pending.push(declaration.id);
        }
        match declaration.shape {
            StructuralTypeShape::Record {
                storage: StructuralRecordStorage::Packed,
                ..
            } => {}
            StructuralTypeShape::Record { .. } | StructuralTypeShape::TargetSum { .. } => {
                pending.push(declaration.id)
            }
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::ElementView { .. }
            | StructuralTypeShape::FixedArray { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => {}
        }
    }

    let mut constrained = vec![false; module.identities.entries().len()];
    let declarations = &module.types.structural_types;
    let first = declarations.first().map_or(0, |record| record.id.get());
    let mut visited = vec![false; declarations.len()];
    while let Some(owner) = pending.pop() {
        let Some(slot) = owner
            .get()
            .checked_sub(first)
            .and_then(|offset| usize::try_from(offset).ok())
            .filter(|&index| declarations.get(index).is_some_and(|decl| decl.id == owner))
            .or_else(|| declarations.iter().position(|decl| decl.id == owner))
        else {
            continue;
        };
        if std::mem::replace(&mut visited[slot], true) {
            continue;
        }
        let declaration = &declarations[slot];
        if !declaration.declaration_identity.is_absent()
            && let Some(marked) = constrained.get_mut(declaration.declaration_identity.0 as usize)
        {
            *marked = true;
        }
        match &declaration.shape {
            StructuralTypeShape::Reference { referent, .. } => pending.push(*referent),
            StructuralTypeShape::FixedArray { element, .. }
            | StructuralTypeShape::ElementView { element, .. } => pending.push(*element),
            shape @ StructuralTypeShape::Opaque
            | shape @ StructuralTypeShape::BorrowingOpaque { .. }
            | shape @ StructuralTypeShape::PrimitiveScalar(_)
            | shape @ StructuralTypeShape::ByteSequence(_)
            | shape @ StructuralTypeShape::Record { .. }
            | shape @ StructuralTypeShape::Sum { .. }
            | shape @ StructuralTypeShape::Mixed { .. }
            | shape @ StructuralTypeShape::TargetSum { .. }
            | shape @ StructuralTypeShape::AtomicCell(_)
            | shape @ StructuralTypeShape::TypeParameter => pending.extend(
                shape
                    .fields()
                    .filter_map(|field| field.field_type.as_structural()),
            ),
        }
    }
    // None of these buffers shrink during the walk.
    use super::super::timings::bytes;
    *peak = bytes(&pending) + bytes(&visited) + bytes(&constrained);
    constrained
}
