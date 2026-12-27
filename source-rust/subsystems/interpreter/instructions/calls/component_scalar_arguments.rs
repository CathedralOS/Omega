// Prepares, lends, and binds borrowed scalar leaves across component calls with inline-small lookup tables.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::{
    StructuralFieldNamespace, StructuralRuntimePlace, TerminalStructuralValue,
};
use crate::embedding::program::TerminalProgram;
use crate::engine::execution::TerminalExecution;
use crate::storage::primitive_storage::PrimitiveStorageEndpoint;
use crate::storage::scalar_storage::{ScalarCell, ScalarLoanAccess, ScalarLoanScope};
use crate::storage::storage_addresses::{ScalarStorageAddress, ScalarStorageAddressKey};
use crate::storage::structural_storage::contents::{self, StorageLeafKind};
use semantic_vocabulary::{CanonicalStructuralPathSegment, ScalarType, StructuralTypeId};
use std::hash::BuildHasher;
use terminal_psi::{StructuralAccess, StructuralFieldType};

// :SmallOpenTable Below 16 entries `InlineProbeTable` scans entries linearly to
// skip heap slot allocation; past 16 entries it allocates a power-of-two
// open-addressed index table at <= 50% load factor.

fn hash_runtime_coordinates(place: &StructuralRuntimePlace) -> u64 {
    let segment_hash = arena::BuildIndexHasher.hash_one(place.path.as_slice());
    arena::BuildIndexHasher.hash_one((place.opaque_identity, segment_hash))
}

fn hash_address_key(key: &ScalarStorageAddressKey) -> u64 {
    match key {
        ScalarStorageAddressKey::Scalar(home) => {
            arena::BuildIndexHasher.hash_one((0u8, hash_runtime_coordinates(home)))
        }
        ScalarStorageAddressKey::Field(field) => {
            let namespace_tag = match field.namespace {
                StructuralFieldNamespace::Member => 1u8,
                StructuralFieldNamespace::CasePayload => 2u8,
            };
            arena::BuildIndexHasher.hash_one((
                namespace_tag,
                hash_runtime_coordinates(&field.parent),
                field.field,
            ))
        }
    }
}

fn hash_canonical_segments(segments: &[CanonicalStructuralPathSegment]) -> u64 {
    arena::BuildIndexHasher.hash_one(segments)
}

// :SmallOpenTable
#[derive(Default)]
pub(crate) struct LentScalarViewTable {
    entries: arena::InlineProbeTable<(ScalarStorageAddressKey, ScalarLoanAccess, ScalarCell)>, // Key + prior loan access + lent cell.
}

impl LentScalarViewTable {
    fn find_with_hash(
        &self,
        key_hash: u64,
        key: &ScalarStorageAddressKey,
    ) -> Option<&(ScalarStorageAddressKey, ScalarLoanAccess, ScalarCell)> {
        self.entries
            .get(key_hash, |(existing, _, _)| existing == key)
    }

    fn insert_new(
        &mut self,
        key_hash: u64,
        key: ScalarStorageAddressKey,
        access: ScalarLoanAccess,
        cell: ScalarCell,
    ) {
        let _ = self.entries.push_unchecked(key_hash, (key, access, cell));
    }
}

// :SmallOpenTable
struct DestinationLeafTable {
    entries: arena::InlineProbeTable<(
        Vec<CanonicalStructuralPathSegment>,
        Option<StorageLeafKind>, // Taken as each prepared cell matches; `None` catches duplicate claims.
    )>,
    remaining: usize, // Must reach zero after matching every prepared cell so no guest leaf is left unbound.
}

impl DestinationLeafTable {
    fn with_capacity(capacity: usize) -> Self {
        Self {
            entries: arena::InlineProbeTable::with_capacity(capacity),
            remaining: 0,
        }
    }

    fn insert_unique(
        &mut self,
        segments: Vec<CanonicalStructuralPathSegment>,
        kind: StorageLeafKind,
    ) -> Result<(), TerminalInterpretError> {
        let key_hash = hash_canonical_segments(&segments);
        if self
            .entries
            .contains(key_hash, |(existing, _)| existing == &segments)
        {
            return Err(malformed());
        }
        let _ = self
            .entries
            .push_unchecked(key_hash, (segments, Some(kind)));
        self.remaining += 1;
        Ok(())
    }

    // Source and destination descriptions walk the same structural layout in order,
    // so checking `hint_index` first avoids hashing on the common aligned case.
    fn take_with_hint(
        &mut self,
        hint_index: usize,
        segments: &[CanonicalStructuralPathSegment],
    ) -> Option<StorageLeafKind> {
        let destination_slot = if self
            .entries
            .get_by_index(hint_index)
            .is_some_and(|(candidate, _)| candidate.as_slice() == segments)
        {
            Some(hint_index)
        } else {
            let key_hash = hash_canonical_segments(segments);
            self.entries
                .get_index(key_hash, |(existing, _)| existing.as_slice() == segments)
        };
        let kind =
            destination_slot.and_then(|slot| self.entries.get_by_index_mut(slot)?.1.take())?;
        self.remaining -= 1;
        Some(kind)
    }
}

// :SmallOpenTable
struct ScalarAddressTable {
    entries: arena::InlineProbeTable<(ScalarStorageAddressKey, ScalarStorageAddress)>,
}

impl ScalarAddressTable {
    fn with_capacity(capacity: usize) -> Self {
        Self {
            entries: arena::InlineProbeTable::with_capacity(capacity),
        }
    }

    fn insert(
        &mut self,
        key: ScalarStorageAddressKey,
        original: &ScalarStorageAddress,
    ) -> Result<(), TerminalInterpretError> {
        let key_hash = hash_address_key(&key);
        if let Some((_, existing)) = self
            .entries
            .get(key_hash, |(existing_key, _)| existing_key == &key)
        {
            if existing != original {
                return Err(malformed());
            }
            return Ok(());
        }
        let _ = self
            .entries
            .push_unchecked(key_hash, (key, original.clone()));
        Ok(())
    }
}

pub(crate) struct PreparedScalarArgument {
    index: usize,                 // Position in the callee's `structural_parameters`.
    root: StructuralRuntimePlace, // Caller argument root reported if any lent leaf is writable.
    access: StructuralAccess,
    cells: Vec<PreparedScalarCell>,
}

struct PreparedScalarCell {
    source: ScalarStorageAddressKey,
    path: Vec<CanonicalStructuralPathSegment>, // Leaf path already rehomed into the guest's type IDs.
    scalar: ScalarType,
    stored_scalar: ScalarType,
    restriction: Option<StructuralFieldType>,
    address: ScalarStorageAddress,
    parent_addresses: Vec<ScalarStorageAddress>, // One address per prefix from `root` to `parent(&source)` so intermediate `StorageAddress` queries agree with the caller.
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
        PrimitiveStorageEndpoint::CaseTagByte { .. }
        | PrimitiveStorageEndpoint::RepresentationByte(_)
        | PrimitiveStorageEndpoint::Projection { .. }
        | PrimitiveStorageEndpoint::ArrayElement { .. }
        | PrimitiveStorageEndpoint::OwnedArrayElement { .. }
        | PrimitiveStorageEndpoint::ViewByte { .. } => Err(reject()),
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
        views: &mut LentScalarViewTable,
    ) -> Result<LentScalarArgument, TerminalInterpretError> {
        let mut cells = Vec::with_capacity(self.cells.len());
        for prepared in self.cells {
            let access = prepared.loan_access(self.access);
            let key_hash = hash_address_key(&prepared.source);
            let borrowed = match views.find_with_hash(key_hash, &prepared.source) {
                Some((_, prior, previous)) => {
                    if !access.may_alias(*prior) {
                        return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                            "component inputs overlap an exclusive scalar home",
                        ));
                    }
                    previous.clone()
                }
                None => {
                    let original = cell_mut(source, &prepared.source)?.ok_or(malformed())?;
                    let borrowed = lifetime.lend(original, access)?;
                    views.insert_new(key_hash, prepared.source.clone(), access, borrowed.clone());
                    borrowed
                }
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
        let mut destinations = DestinationLeafTable::with_capacity(description.leaves.len());
        for leaf in description.leaves {
            destinations.insert_unique(leaf.path, leaf.kind)?;
        }
        let mut bindings = Vec::with_capacity(self.cells.len());
        let mut addresses = ScalarAddressTable::with_capacity(self.cells.len());
        for (cell_index, (prepared, original)) in self.cells.iter().enumerate() {
            let Some(StorageLeafKind::Scalar {
                destination,
                scalar,
                restriction,
                stored_scalar,
            }) = destinations.take_with_hint(cell_index, &prepared.path)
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
                addresses.insert(ScalarStorageAddressKey::Scalar(home), original_address)?;
            }
            if needs_binding {
                addresses.insert(key.clone(), &prepared.address)?;
                bindings.push((key, original.clone()));
            } else {
                addresses.insert(key, &prepared.address)?;
            }
        }
        if destinations.remaining != 0 {
            return Err(malformed());
        }
        // Validate every staged address against existing guest borrowings before
        // inserting any cell or address so a conflict leaves the child untouched.
        for (key, address) in addresses.entries.as_slice() {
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
        for (key, address) in addresses.entries.into_vec() {
            if !child.component_borrowed_addresses.contains_key(&key) {
                child.component_borrowed_addresses.insert(key, address)?;
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{IntegerSign, IntegerType};

    #[test]
    fn destination_leaf_table_rehashes_and_drains_cleanly() {
        let scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
        let mut table = DestinationLeafTable::with_capacity(36);
        let mut paths = Vec::new();
        for step in (1u64..=36).rev() {
            let path = vec![CanonicalStructuralPathSegment::FixedIndex(step)];
            let endpoint = PrimitiveStorageEndpoint::Scalar(StructuralRuntimePlace {
                opaque_identity: step,
                path: Vec::new(),
            });
            table
                .insert_unique(
                    path.clone(),
                    StorageLeafKind::Scalar {
                        destination: endpoint,
                        scalar,
                        restriction: None,
                        stored_scalar: scalar,
                    },
                )
                .unwrap();
            assert!(
                table
                    .insert_unique(
                        path.clone(),
                        StorageLeafKind::Scalar {
                            destination: PrimitiveStorageEndpoint::Scalar(StructuralRuntimePlace {
                                opaque_identity: step,
                                path: Vec::new(),
                            }),
                            scalar,
                            restriction: None,
                            stored_scalar: scalar,
                        },
                    )
                    .is_err()
            );
            paths.push(path);
        }
        assert!(table.entries.is_promoted());
        assert_eq!(table.remaining, 36);
        for (step_index, path) in paths.iter().rev().enumerate() {
            assert!(table.take_with_hint(step_index, path).is_some());
            assert!(table.take_with_hint(step_index, path).is_none());
        }
        assert_eq!(table.remaining, 0);
    }
}
