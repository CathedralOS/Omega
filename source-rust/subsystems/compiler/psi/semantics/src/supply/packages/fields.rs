//! Detect reads, stores and transfers crossing a package witness boundary.
use arena::IdSet;

use super::*;

pub(super) fn nominal_uses(
    module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
    ty: StructuralTypeId,
    witness: StructuralTypeId,
) -> bool {
    let identity = |id| {
        type_index
            .find(id)
            .and_then(|row| module.identities.text(row.identity))
    };
    identity(ty)
        .zip(identity(witness))
        .is_some_and(|(carrier, witness)| {
            application_identity::type_identity::package_applications::uses(carrier, witness)
        })
}

#[derive(Clone, Copy)]
enum WitnessWork {
    Structural(StructuralTypeId),
    Callable(semantic_vocabulary::CallableContractId),
}

// Identify every operation that enters a public package field. A producer
// cannot extract the uninstantiated reference or overwrite just the callback
// by leaving its opening out of the evidence table. Whole-package transport
// needs no conversion and does not enter a field.
pub(super) fn uses_witness(
    module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
    field: &StructuralFieldType,
    witness: StructuralTypeId,
) -> bool {
    uses_any_witness(module, type_index, field, std::slice::from_ref(&witness))
}

pub(super) fn uses_any_witness(
    module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
    field: &StructuralFieldType,
    witnesses: &[StructuralTypeId],
) -> bool {
    if witnesses.is_empty() {
        return false;
    }
    let initial =
        match field {
            StructuralFieldType::Scalar(ScalarType::Callable(id)) => {
                let Some(contract) = module.execution.callables.contract(*id) else {
                    return false;
                };
                if contract.structural_parameters.is_empty()
                    && contract.proof_result.structural().is_none()
                {
                    return false;
                }
                WitnessWork::Callable(*id)
            }
            StructuralFieldType::Structural(id) => {
                if witnesses.iter().any(|&witness| {
                    *id == witness || nominal_uses(module, type_index, *id, witness)
                }) {
                    return true;
                }
                let Some(row) = type_index.find(*id) else {
                    return false;
                };
                let has_nested = match &row.shape {
                    StructuralTypeShape::Reference { .. }
                    | StructuralTypeShape::FixedArray { .. } => true,
                    shape => shape.fields().any(|field| {
                        matches!(
                            field.field_type,
                            StructuralFieldType::Structural(_)
                                | StructuralFieldType::Scalar(ScalarType::Callable(_))
                        )
                    }),
                };
                if !has_nested {
                    return false;
                }
                WitnessWork::Structural(*id)
            }
            _ => return false,
        };
    let mut pending = vec![initial];
    let mut seen_types: IdSet<StructuralTypeId> = IdSet::new();
    let mut seen_callables: IdSet<semantic_vocabulary::CallableContractId> = IdSet::new();
    while let Some(item) = pending.pop() {
        match item {
            WitnessWork::Callable(id) => {
                let Some(contract) = module.execution.callables.contract(id) else {
                    continue;
                };
                if !seen_callables.insert(id) {
                    continue;
                }
                pending.extend(
                    contract
                        .structural_parameters
                        .iter()
                        .map(|p| WitnessWork::Structural(p.structural_type)),
                );
                if let Some(result) = contract.proof_result.structural() {
                    pending.push(WitnessWork::Structural(result.structural_type));
                }
            }
            WitnessWork::Structural(id) => {
                if witnesses
                    .iter()
                    .any(|&witness| id == witness || nominal_uses(module, type_index, id, witness))
                {
                    return true;
                }
                let Some(row) = type_index.find(id) else {
                    continue;
                };
                if !seen_types.insert(id) {
                    continue;
                }
                match &row.shape {
                    StructuralTypeShape::Reference { referent, .. } => {
                        pending.push(WitnessWork::Structural(*referent))
                    }
                    StructuralTypeShape::FixedArray { element, .. } => {
                        pending.push(WitnessWork::Structural(*element))
                    }
                    shape => {
                        for field in shape.fields() {
                            match field.field_type {
                                StructuralFieldType::Scalar(ScalarType::Callable(cid)) => {
                                    pending.push(WitnessWork::Callable(cid))
                                }
                                StructuralFieldType::Structural(sid) => {
                                    pending.push(WitnessWork::Structural(sid))
                                }
                                _ => (),
                            }
                        }
                    }
                }
            }
        }
    }
    false
}

pub(super) fn field_needs_opening(
    module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
    record: StructuralTypeId,
    field: &StructuralFieldDeclaration,
) -> bool {
    let Ok(schema) = schema(module, record) else {
        return false;
    };
    match &field.field_type {
        StructuralFieldType::Scalar(ScalarType::Callable(contract)) => {
            module.execution.callables.contract(*contract).is_none()
                || uses_any_witness(module, type_index, &field.field_type, &schema.witnesses)
        }
        StructuralFieldType::Structural(ty) => {
            let Some(row) = type_index.find(*ty) else {
                return true;
            };
            // An unrestricted tag or metadata record carries no package
            // permission of its own. A linear field can additionally carry
            // the witness in custody qualifications on its enclosing path.
            !row.is_copyable() && !matches!(row.shape, StructuralTypeShape::Reference { .. })
                || uses_any_witness(module, type_index, &field.field_type, &schema.witnesses)
        }
        _ => false,
    }
}

/// The package member that owns this loan and the path to its reference
/// within the member's concrete initializer.
pub(super) struct HiddenReferenceField<'path> {
    pub record: StructuralTypeId,
    pub field: StructuralFieldId,
    pub path: &'path [StructuralPathSegment],
    pub access: StructuralAccess,
    pub referent: StructuralTypeId,
}

pub(super) fn hidden_reference_field<'path>(
    module: &TerminalModule,
    root: StructuralTypeId,
    path: &'path [StructuralPathSegment],
) -> Option<HiddenReferenceField<'path>> {
    if module.execution.packages.schemas.is_empty() {
        return None;
    }
    let type_index = StructuralTypeIndex::new(&module.types.structural_types);
    hidden_reference_field_indexed(module, &type_index, root, path)
}

pub(super) fn hidden_reference_field_indexed<'path>(
    module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
    root: StructuralTypeId,
    path: &'path [StructuralPathSegment],
) -> Option<HiddenReferenceField<'path>> {
    if module.execution.packages.schemas.is_empty() || path.is_empty() {
        return None;
    }
    if !crate::projection_stays_in_inline_storage(type_index, root, path) {
        return None;
    }
    // The first protected field owns the loan. Keep validating its suffix
    // before granting the release exemption.
    let mut owner = None;
    let mut tail_start = 0;
    let tip = crate::structural::primitive_place::projection_tip_with_policy(
        type_index,
        root,
        path,
        |current, segment| {
            if owner.is_some() {
                return true;
            }
            tail_start += 1;
            let StructuralPathSegment::Field(identity) = segment else {
                // A case selector alone cannot name a package record.
                return !matches!(segment, StructuralPathSegment::Case(_));
            };
            let Some(record) = current else {
                return false;
            };
            let Ok(package) = schema(module, record) else {
                return true;
            };
            let Ok(fields) = fields_indexed(type_index, record) else {
                return false;
            };
            let Some(field) = fields.iter().find(|field| field.identity == *identity) else {
                return false;
            };
            if field_needs_opening(module, type_index, record, field) {
                owner = Some((package, field.id));
            }
            true
        },
    )?;
    let (package, field) = owner?;
    let reference = match tip {
        Some(id) => type_index.unique(id)?,
        None => crate::runtime_structural_path_tip(type_index, root, path)?,
    };
    let StructuralTypeShape::Reference { referent, access } = reference.shape else {
        return None;
    };
    package
        .witnesses
        .contains(&referent)
        .then_some(HiddenReferenceField {
            record: package.record,
            field,
            path: &path[tail_start..],
            access,
            referent,
        })
}

pub(super) fn enters_package(
    module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
    machine: &TerminalMachine,
    operand: terminal_psi::OperationProjection<'_>,
) -> bool {
    if module.execution.packages.schemas.is_empty()
        || (operand.path.is_empty() && operand.field.is_none())
    {
        return false;
    }
    let Some(root) = machine.structural_place_type(operand.root) else {
        return false;
    };
    // A scalar projection can have an inline carrier. Only that case needs
    // a separate lookup of the prefix to recover the owner's declaration.
    let owner_at = |declared, length| match declared {
        Some(owner) => type_index.unique(owner),
        None => crate::runtime_structural_path_tip(type_index, root, &operand.path[..length]),
    };
    let mut entered = false;
    let mut position = 0;
    let tip = crate::structural::primitive_place::projection_tip_with_policy(
        type_index,
        root,
        operand.path,
        |declared, segment| {
            // Check the field before descending, including scalar fields and
            // protected prefixes whose remaining steps cannot be resolved.
            if let StructuralPathSegment::Field(identity) = segment
                && let Some(owner) = owner_at(declared, position)
                && let StructuralTypeShape::Record { fields, .. } = &owner.shape
                && let Some(field) = fields.iter().find(|field| field.identity == *identity)
                && field_needs_opening(module, type_index, owner.id, field)
            {
                entered = true;
                return false;
            }
            position += 1;
            true
        },
    );
    if entered {
        return true;
    }
    // A separate operation field uses its declared ID. Runtime steps use identity.
    if let (Some(id), Some(declared)) = (operand.field, tip)
        && let Some(owner) = owner_at(declared, operand.path.len())
        && let StructuralTypeShape::Record { fields, .. } = &owner.shape
        && let Some(field) = fields.iter().find(|field| field.id == id)
    {
        return field_needs_opening(module, type_index, owner.id, field);
    }
    false
}

pub(super) fn check_field_accesses(
    module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
    event: Option<&TerminalPackageEvent>,
    checked: &CheckedPackageSites,
) -> Result<(), &'static str> {
    if module.execution.packages.schemas.is_empty() {
        return Ok(());
    }
    use terminal_psi::StructuralStorageUse as Use;
    // Last use ends the stored permission itself. Ordinary affine checking
    // still requires an owned, live carrier and restores each actual lender.
    if let OperationKind::ReleaseReference { source, path } = &operation.kind
        && let Some(root) = machine.structural_place_type(*source)
        && hidden_reference_field_indexed(module, type_index, root, path).is_some()
    {
        return Ok(());
    }
    let tested_argument = |projection: terminal_psi::OperationProjection<'_>| {
        let OperationKind::CallMachine {
            structural_arguments,
            ..
        } = &operation.kind
        else {
            return false;
        };
        structural_arguments.iter().enumerate().any(|(i, arg)| {
            projection.field.is_none()
                && arg.place == projection.root
                && crate::structural_paths_select_same_location(&arg.path, projection.path)
                && checked
                    .borrowed_argument(machine.id, operation.id, i)
                    .is_some()
        })
    };
    for (operand, _) in operation.kind.storage_uses() {
        match operand {
            Use::Projection(projection)
                if enters_package(module, type_index, machine, projection) =>
            {
                match event {
                    Some(TerminalPackageEvent::Project { .. }) => (),
                    Some(TerminalPackageEvent::Store { .. })
                        if checked
                            .stored_field_type(machine.id, operation.id)
                            .is_some() => {}
                    Some(TerminalPackageEvent::Invoke { .. }) if tested_argument(projection) => (),
                    _ => {
                        return Err("operation enters a package field without its checked opening");
                    }
                }
            }
            Use::Element { descriptor, .. }
                if enters_package(module, type_index, machine, descriptor) =>
            {
                return Err("element operation reads an unopened package field");
            }
            Use::Canonical { root, path } | Use::ObservedField { root, path, .. } => {
                let Some(ty) = machine.structural_place_type(root) else {
                    continue;
                };
                for i in 0..=path.len() {
                    let field = match path.get(i) {
                        Some(semantic_vocabulary::CanonicalStructuralPathSegment::Field(id)) => {
                            Some(*id)
                        }
                        None => match operand {
                            Use::ObservedField { field, .. } => Some(field),
                            _ => None,
                        },
                        _ => None,
                    };
                    if let Some(id) = field
                        && let Some(row) =
                            crate::canonical_structural_path_tip(type_index, ty, &path[..i])
                        && fields_indexed(type_index, row.id).is_ok_and(|fields| {
                            fields.iter().find(|f| f.id == id).is_some_and(|field| {
                                field_needs_opening(module, type_index, row.id, field)
                            })
                        })
                    {
                        return Err(
                            "canonical operation enters a package field without its opening",
                        );
                    }
                }
            }
            _ => (),
        }
    }
    Ok(())
}
