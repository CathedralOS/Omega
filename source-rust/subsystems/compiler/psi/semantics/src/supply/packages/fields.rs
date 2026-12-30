// Support file for `packages`: detects witness reachability through types and
// callables, and enforces that reads, stores, and transfers never enter a
// witness-protected package field without a checked opening.

use super::*;

pub(super) fn nominal_uses(
    module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
    type_id: StructuralTypeId,
    witness: StructuralTypeId,
) -> bool {
    let identity = |id| {
        type_index
            .find(id)
            .and_then(|row| module.identities.text(row.identity))
    };
    identity(type_id)
        .zip(identity(witness))
        .is_some_and(|(carrier, witness)| {
            application_identity::type_identity::package_applications::uses(carrier, witness)
        })
}

#[derive(Clone, Copy, Default)]
struct WitnessWord {
    seen: u64,
    pending: u64,
    next: usize,
}

// Each bit names a declaration position, with callables following structural
// types. Only words with pending bits are linked in the intrusive worklist
// (`head` / `next` are one-based so 0 means empty).
#[derive(Default)]
struct WitnessWork {
    head: usize,         // 1-based word index of worklist head, or 0 when empty.
    inline_index: usize, // Word index stored in `inline` before spilling to `words`.
    inline: WitnessWord, // Single-word inline buffer avoiding heap allocation for 1-word graphs.
    words: std::sync::Arc<[WitnessWord]>,
    word_count: usize,
}

impl WitnessWork {
    fn word(&mut self, index: usize) -> &mut WitnessWord {
        // Even a leaf near the end of a large module stays inline.
        if self.words.is_empty() {
            if self.inline.seen == 0 {
                self.inline_index = index;
            }
            if index == self.inline_index {
                return &mut self.inline;
            }
            let mut words = vec![WitnessWord::default(); self.word_count];
            words[self.inline_index] = self.inline;
            self.words = std::sync::Arc::from(words);
        }
        &mut std::sync::Arc::get_mut(&mut self.words).expect("WitnessWork words uniquely owned")
            [index]
    }

    fn insert(&mut self, slot: usize) {
        let index = slot / 64;
        let bit = 1u64 << (slot % 64);
        let head = self.head;
        let word = self.word(index);
        if word.seen & bit != 0 {
            return;
        }
        word.seen |= bit;
        word.pending |= bit;
        if word.pending == bit {
            word.next = head;
            self.head = index + 1;
        }
    }

    fn pop(&mut self) -> Option<usize> {
        let index = self.head.checked_sub(1)?;
        let word = self.word(index);
        let slot = index * 64 + word.pending.trailing_zeros() as usize;
        word.pending &= word.pending - 1;
        if word.pending == 0 {
            self.head = word.next;
        }
        Some(slot)
    }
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
    let type_count = type_index.len();
    let callables = &module.execution.callables;
    let mut work = WitnessWork {
        word_count: (type_count + callables.contracts.len()).div_ceil(64),
        ..WitnessWork::default()
    };
    let visit_type = |work: &mut WitnessWork, id| {
        // Direct witness equality does not require a declaration.
        if witnesses.contains(&id) {
            return true;
        }
        if let Some(position) = type_index.position(id) {
            work.insert(position);
        }
        false
    };
    let visit_field = |work: &mut WitnessWork, field: &StructuralFieldType| match field {
        StructuralFieldType::Structural(id) => visit_type(work, *id),
        StructuralFieldType::Scalar(ScalarType::Callable(id)) => {
            // contract() validates the one-based ordinal and the row's ID.
            if callables.contract(*id).is_some() {
                work.insert(type_count + (id.get() - 1) as usize);
            }
            false
        }
        _ => false,
    };

    if visit_field(&mut work, field) {
        return true;
    }
    while let Some(slot) = work.pop() {
        if slot >= type_count {
            let contract = &callables.contracts[slot - type_count];
            if contract
                .structural_parameters
                .iter()
                .any(|parameter| visit_type(&mut work, parameter.structural_type))
                || contract
                    .proof_result
                    .structural()
                    .is_some_and(|result| visit_type(&mut work, result.structural_type))
            {
                return true;
            }
            continue;
        }
        let row = type_index.get(slot);
        if witnesses
            .iter()
            .any(|&witness| nominal_uses(module, type_index, row.id, witness))
        {
            return true;
        }
        let found = match &row.shape {
            StructuralTypeShape::Reference { referent, .. } => visit_type(&mut work, *referent),
            StructuralTypeShape::FixedArray { element, .. } => visit_type(&mut work, *element),
            shape => shape
                .fields()
                .any(|field| visit_field(&mut work, &field.field_type)),
        };
        if found {
            return true;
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
    pub record: StructuralTypeId, // Enclosing package record type.
    pub field: StructuralFieldId, // First protected field along the path that owns the loan.
    pub path: &'path [StructuralPathSegment], // Suffix inside `field` reaching the inline reference.
    pub access: StructuralAccess,             // Access mode of the stored reference.
    pub referent: StructuralTypeId,           // Abstract witness referent hidden by the package.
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
                && fields.iter().any(|field| {
                    field.identity == *identity
                        && field_needs_opening(module, type_index, owner.id, field)
                })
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
    {
        return fields.iter().any(|field| {
            field.id == id && field_needs_opening(module, type_index, owner.id, field)
        });
    }
    false
}

fn canonical_enters_package(
    module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
    mut owner: StructuralTypeId,
    path: &[semantic_vocabulary::CanonicalStructuralPathSegment],
    observed: Option<StructuralFieldId>,
) -> bool {
    use semantic_vocabulary::CanonicalStructuralPathSegment as Segment;

    // Resolve only the steps since the previous record. A case selector
    // and its payload field form one step and cannot own a package field.
    let mut start = 0;
    for position in 0..=path.len() {
        let field_id = match path.get(position) {
            Some(Segment::Field(id))
                if !matches!(path[..position].last(), Some(Segment::Case(_))) =>
            {
                *id
            }
            None => match observed {
                Some(id) => id,
                None => return false,
            },
            Some(
                Segment::Field(..)
                | Segment::FixedIndex(..)
                | Segment::Case(..)
                | Segment::Referent,
            ) => continue,
        };
        let Some(row) =
            crate::canonical_structural_path_tip(type_index, owner, &path[start..position])
        else {
            return false;
        };
        if let StructuralTypeShape::Record { fields, .. } = &row.shape
            && fields.iter().any(|field| {
                field.id == field_id && field_needs_opening(module, type_index, row.id, field)
            })
        {
            return true;
        }
        owner = row.id;
        start = position;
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
        structural_arguments
            .iter()
            .enumerate()
            .any(|(argument_index, arg)| {
                projection.field.is_none()
                    && arg.place == projection.root
                    && crate::structural_paths_select_same_location(&arg.path, projection.path)
                    && checked
                        .borrowed_argument(machine.id, operation.id, argument_index)
                        .is_some()
            })
    };
    let check = |operand: Use<'_>| {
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
                let observed = match operand {
                    Use::ObservedField { field, .. } => Some(field),
                    _ => None,
                };
                if let Some(owner) = machine.structural_place_type(root)
                    && canonical_enters_package(module, type_index, owner, path, observed)
                {
                    return Err("canonical operation enters a package field without its opening");
                }
            }
            _ => (),
        }
        Ok(())
    };
    let mut outcome = Ok(());
    operation.kind.visit_storage_uses_with_arguments(
        |_| true,
        |operand, _| {
            if outcome.is_ok() {
                outcome = check(operand);
            }
        },
    );
    outcome
}
