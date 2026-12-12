use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::{StructuralRuntimePlace, TerminalStructuralValue};
use crate::embedding::program::TerminalProgram;
use crate::engine::execution::TerminalExecution;
use crate::storage::primitive_storage::PrimitiveStorageEndpoint;
use crate::storage::scalar_storage::{ScalarCell, ScalarLoanAccess, ScalarLoanScope};
use crate::storage::storage_addresses::{ScalarStorageAddress, ScalarStorageAddressKey};
use crate::storage::structural_storage::contents::{self, StorageLeafKind};
use semantic_vocabulary::{CanonicalStructuralPathSegment, ScalarType, StructuralTypeId};
use terminal_psi::{StructuralAccess, StructuralFieldType};

pub(crate) struct PreparedScalarArgument {
    index: usize,
    root: StructuralRuntimePlace,
    access: StructuralAccess,
    cells: Vec<PreparedScalarCell>,
}

struct PreparedScalarCell {
    source: ScalarStorageAddressKey,
    path: Vec<CanonicalStructuralPathSegment>,
    scalar: ScalarType,
    stored_scalar: ScalarType,
    restriction: Option<StructuralFieldType>,
    address: ScalarStorageAddress,
    parent_addresses: Vec<ScalarStorageAddress>,
}

impl PreparedScalarCell {
    fn loan_access(&self, borrow: StructuralAccess) -> ScalarLoanAccess {
        ScalarLoanAccess {
            borrow,
            atomic: self
                .restriction
                .as_ref()
                .and_then(StructuralFieldType::atomic_cell_type),
        }
    }
}

pub(crate) struct LentScalarArgument {
    index: usize,
    access: StructuralAccess,
    cells: Vec<(PreparedScalarCell, ScalarCell)>,
}

fn reject() -> TerminalInterpretError {
    TerminalInterpretError::UnsupportedSemanticVariant(
        "component borrowed input needs its original materialized storage carrier",
    )
}

fn scalar_key(
    endpoint: &PrimitiveStorageEndpoint,
) -> Result<ScalarStorageAddressKey, TerminalInterpretError> {
    match endpoint {
        PrimitiveStorageEndpoint::Scalar(home) => Ok(ScalarStorageAddressKey::Scalar(home.clone())),
        PrimitiveStorageEndpoint::ScalarField(field) => {
            Ok(ScalarStorageAddressKey::Field(field.clone()))
        }
        _ => Err(reject()),
    }
}

fn parent(key: &ScalarStorageAddressKey) -> &StructuralRuntimePlace {
    match key {
        ScalarStorageAddressKey::Scalar(home) => home,
        ScalarStorageAddressKey::Field(field) => &field.parent,
    }
}

fn cell(
    source: &TerminalExecution<'_>,
    key: &ScalarStorageAddressKey,
) -> Result<Option<ScalarCell>, TerminalInterpretError> {
    match key {
        ScalarStorageAddressKey::Scalar(home) => source.primitive_cell(home),
        ScalarStorageAddressKey::Field(field) => source.scalar_field_cell(field),
    }
}

fn cell_mut<'source>(
    source: &'source mut TerminalExecution<'_>,
    key: &ScalarStorageAddressKey,
) -> Result<Option<&'source mut ScalarCell>, TerminalInterpretError> {
    match key {
        ScalarStorageAddressKey::Scalar(home) => source.primitive_cell_mut(home),
        ScalarStorageAddressKey::Field(field) => source.scalar_field_cell_mut(field),
    }
}

impl TerminalExecution<'_> {
    pub(crate) fn prepare_component_scalar_argument(
        &self,
        value: &TerminalStructuralValue,
        index: usize,
        access: StructuralAccess,
        provider: &TerminalProgram<'_>,
        destination_type: StructuralTypeId,
    ) -> Result<PreparedScalarArgument, TerminalInterpretError> {
        let description = contents::describe_loan(self, value, access)?;
        if description.requires_erased_establishment || description.leaves.is_empty() {
            return Err(reject());
        }
        let root = StructuralRuntimePlace::from(value);
        let mapping = self.component_contents_mapping(provider);
        let mut cells = Vec::with_capacity(description.leaves.len());
        for leaf in description.leaves {
            let StorageLeafKind::Scalar {
                destination,
                scalar,
                restriction,
                stored_scalar,
            } = leaf.kind
            else {
                return Err(reject());
            };
            let source = scalar_key(&destination)?;
            let actual = cell(self, &source)?.ok_or_else(reject)?;
            if actual.scalar_type() != stored_scalar {
                return Err(malformed());
            }
            let source_parent = parent(&source);
            if source_parent.opaque_identity != root.opaque_identity
                || !source_parent.path.starts_with(&root.path)
            {
                return Err(reject());
            }
            let parent_addresses = (root.path.len()..=source_parent.path.len())
                .map(|length| {
                    self.scalar_storage_address(&ScalarStorageAddressKey::Scalar(
                        StructuralRuntimePlace {
                            opaque_identity: root.opaque_identity,
                            path: source_parent.path[..length].to_vec(),
                        },
                    ))
                })
                .collect::<Result<_, _>>()?;
            cells.push(PreparedScalarCell {
                path: mapping
                    .rehome_path(value.structural_type, destination_type, &leaf.path)?
                    .0,
                scalar,
                stored_scalar,
                restriction,
                address: self.scalar_storage_address(&source)?,
                source,
                parent_addresses,
            });
        }
        Ok(PreparedScalarArgument {
            index,
            root,
            access,
            cells,
        })
    }
}

impl PreparedScalarArgument {
    pub(crate) fn mutated_home(&self) -> Option<&StructuralRuntimePlace> {
        if self.cells.is_empty() {
            return None;
        }
        if self.access == StructuralAccess::MutableBorrow
            || self
                .cells
                .iter()
                .any(|cell| cell.loan_access(self.access).writable())
        {
            Some(&self.root)
        } else {
            None
        }
    }

    pub(crate) fn lend(
        self,
        source: &mut TerminalExecution<'_>,
        lifetime: &ScalarLoanScope,
        views: &mut Vec<(ScalarStorageAddressKey, ScalarLoanAccess, ScalarCell)>,
    ) -> Result<LentScalarArgument, TerminalInterpretError> {
        let mut cells = Vec::with_capacity(self.cells.len());
        for prepared in self.cells {
            let access = prepared.loan_access(self.access);
            let borrowed = if let Some((last_key, prior, previous)) = views.last() {
                match prepared.source.cmp(last_key) {
                    std::cmp::Ordering::Greater => {
                        let original = cell_mut(source, &prepared.source)?.ok_or(malformed())?;
                        let borrowed = lifetime.lend(original, access)?;
                        views.push((prepared.source.clone(), access, borrowed.clone()));
                        borrowed
                    }
                    std::cmp::Ordering::Equal => {
                        if !access.may_alias(*prior) {
                            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                                "component inputs overlap an exclusive scalar home",
                            ));
                        }
                        previous.clone()
                    }
                    std::cmp::Ordering::Less => match find_sorted_position(views, |entry| {
                        entry.0.cmp(&prepared.source)
                    }) {
                        Ok(position) => {
                            let (_, prior, previous) = &views[position];
                            if !access.may_alias(*prior) {
                                return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                                    "component inputs overlap an exclusive scalar home",
                                ));
                            }
                            previous.clone()
                        }
                        Err(position) => {
                            let original = cell_mut(source, &prepared.source)?.ok_or(malformed())?;
                            let borrowed = lifetime.lend(original, access)?;
                            views.insert(
                                position,
                                (prepared.source.clone(), access, borrowed.clone()),
                            );
                            borrowed
                        }
                    },
                }
            } else {
                let original = cell_mut(source, &prepared.source)?.ok_or(malformed())?;
                let borrowed = lifetime.lend(original, access)?;
                views.push((prepared.source.clone(), access, borrowed.clone()));
                borrowed
            };
            cells.push((prepared, borrowed));
        }
        Ok(LentScalarArgument {
            index: self.index,
            access: self.access,
            cells,
        })
    }
}

impl LentScalarArgument {
    pub(crate) fn establish(
        &self,
        child: &mut TerminalExecution<'_>,
    ) -> Result<(), TerminalInterpretError> {
        let entry = child.program.verified_machine(child.current_machine)?;
        let parameter = entry
            .structural_parameters
            .get(self.index)
            .ok_or(malformed())?;
        if parameter.access != self.access {
            return Err(malformed());
        }
        let value = child.structural_value(parameter.place)?;
        let root = StructuralRuntimePlace::from(value);
        let description = contents::describe_loan(child, value, self.access)?;
        if description.requires_erased_establishment || description.leaves.len() != self.cells.len()
        {
            return Err(reject());
        }
        let mut destinations: Vec<(Vec<CanonicalStructuralPathSegment>, Option<StorageLeafKind>)> =
            Vec::with_capacity(description.leaves.len());
        for leaf in description.leaves {
            if destinations
                .last()
                .is_none_or(|(last, _)| last.as_slice() < leaf.path.as_slice())
            {
                destinations.push((leaf.path, Some(leaf.kind)));
            } else {
                match find_sorted_position(&destinations, |(candidate, _)| {
                    candidate.as_slice().cmp(leaf.path.as_slice())
                }) {
                    Ok(_) => return Err(malformed()),
                    Err(position) => destinations.insert(position, (leaf.path, Some(leaf.kind))),
                }
            }
        }
        let mut bindings = Vec::with_capacity(self.cells.len());
        let mut addresses: Vec<(ScalarStorageAddressKey, ScalarStorageAddress)> =
            Vec::with_capacity(self.cells.len());
        for (cell_index, (prepared, original)) in self.cells.iter().enumerate() {
            let destination_slot = if destinations
                .get(cell_index)
                .is_some_and(|(candidate, _)| candidate.as_slice() == prepared.path.as_slice())
            {
                Some(cell_index)
            } else {
                find_sorted_position(&destinations, |(candidate, _)| {
                    candidate.as_slice().cmp(prepared.path.as_slice())
                })
                .ok()
            };
            let Some(StorageLeafKind::Scalar {
                destination,
                scalar,
                restriction,
                stored_scalar,
            }) = destination_slot.and_then(|slot| destinations[slot].1.take())
            else {
                return Err(reject());
            };
            if scalar != prepared.scalar
                || stored_scalar != prepared.stored_scalar
                || restriction != prepared.restriction
            {
                return Err(reject());
            }
            let key = scalar_key(&destination)?;
            let existing = match &key {
                ScalarStorageAddressKey::Scalar(home) => {
                    child.structural_primitive_storage.get(home)
                }
                ScalarStorageAddressKey::Field(field) => child.structural_scalar_fields.get(field),
            };
            let needs_binding = if let Some(existing) = existing {
                if self.access != StructuralAccess::SharedBorrow || existing != original {
                    return Err(malformed());
                }
                false
            } else {
                true
            };
            let destination_parent = parent(&key);
            if destination_parent.opaque_identity != root.opaque_identity
                || !destination_parent.path.starts_with(&root.path)
                || destination_parent.path.len() - root.path.len() + 1
                    != prepared.parent_addresses.len()
            {
                return Err(malformed());
            }
            for (suffix, original_address) in prepared.parent_addresses.iter().enumerate() {
                let home = StructuralRuntimePlace {
                    opaque_identity: root.opaque_identity,
                    path: destination_parent.path[..root.path.len() + suffix].to_vec(),
                };
                insert_address(
                    &mut addresses,
                    ScalarStorageAddressKey::Scalar(home),
                    original_address,
                )?;
            }
            if needs_binding {
                insert_address(&mut addresses, key.clone(), &prepared.address)?;
                bindings.push((key, original.clone()));
            } else {
                insert_address(&mut addresses, key, &prepared.address)?;
            }
        }
        if destinations.iter().any(|(_, kind)| kind.is_some()) {
            return Err(malformed());
        }
        for (key, address) in &addresses {
            if let Some(existing) = child.component_borrowed_addresses.get(key)
                && (self.access != StructuralAccess::SharedBorrow || existing != address)
            {
                return Err(malformed());
            }
        }
        for (key, original) in bindings {
            match key {
                ScalarStorageAddressKey::Scalar(home) => {
                    child
                        .structural_primitive_storage
                        .insert_cell(home, original)?;
                }
                ScalarStorageAddressKey::Field(field) => {
                    child
                        .structural_scalar_fields
                        .insert_cell(field, original)?;
                }
            }
        }
        for (key, address) in addresses {
            if !child.component_borrowed_addresses.contains_key(&key) {
                child.component_borrowed_addresses.insert(key, address)?;
            }
        }
        Ok(())
    }
}

fn find_sorted_position<T>(
    entries: &[T],
    mut cmp: impl FnMut(&T) -> std::cmp::Ordering,
) -> Result<usize, usize> {
    let Some(first) = entries.first() else {
        return Err(0);
    };
    match cmp(first) {
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Greater => return Err(0),
        std::cmp::Ordering::Less => {}
    }
    let last_index = entries.len() - 1;
    if last_index == 0 {
        return Err(1);
    }
    match cmp(&entries[last_index]) {
        std::cmp::Ordering::Equal => return Ok(last_index),
        std::cmp::Ordering::Less => return Err(entries.len()),
        std::cmp::Ordering::Greater => {}
    }
    if last_index <= 1 {
        return Err(1);
    }
    match entries[1..last_index].binary_search_by(cmp) {
        Ok(offset) => Ok(offset + 1),
        Err(offset) => Err(offset + 1),
    }
}

fn insert_address(
    addresses: &mut Vec<(ScalarStorageAddressKey, ScalarStorageAddress)>,
    key: ScalarStorageAddressKey,
    original: &ScalarStorageAddress,
) -> Result<(), TerminalInterpretError> {
    match addresses.last() {
        None => {
            addresses.push((key, original.clone()));
            return Ok(());
        }
        Some((last, last_address)) => match last.cmp(&key) {
            std::cmp::Ordering::Less => {
                addresses.push((key, original.clone()));
                return Ok(());
            }
            std::cmp::Ordering::Equal => {
                if last_address != original {
                    return Err(malformed());
                }
                return Ok(());
            }
            std::cmp::Ordering::Greater => {}
        },
    }
    match find_sorted_position(addresses, |(candidate, _)| candidate.cmp(&key)) {
        Ok(position) => {
            if &addresses[position].1 != original {
                return Err(malformed());
            }
        }
        Err(position) => {
            addresses.insert(position, (key, original.clone()));
        }
    }
    Ok(())
}
