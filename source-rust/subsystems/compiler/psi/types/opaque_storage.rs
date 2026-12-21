// Temporary hiding (`take_opaque_storage_shapes`) and restoration (`OpaqueStorageShapes::restore`) of opaque types' physical shapes during guest checking.

use crate::*;

/// Physical members hidden while checking guest operations. An opaque value
/// keeps its own identity and ownership throughout the check.
#[must_use = "restore physical storage before publishing the checked module"]
pub struct OpaqueStorageShapes(Vec<OpaqueStorageShape>);

struct OpaqueStorageShape {
    index: usize,
    id: semantic_vocabulary::StructuralTypeId,
    shape: crate::StructuralTypeShape,
    restriction: Option<crate::StructuralFieldType>,
}

impl OpaqueStorageShapes {
    pub fn restore(self, module: &mut Psi) -> Result<(), &'static str> {
        if self.0.iter().any(|saved| {
            module
                .types
                .structural_types
                .get(saved.index)
                .is_none_or(|row| {
                    row.id != saved.id
                        || row.shape != crate::StructuralTypeShape::Opaque
                        || row.scalar_restriction.is_some()
                })
        }) {
            return Err("opaque declaration changed while checking guest operations");
        }
        for saved in self.0 {
            let row = &mut module.types.structural_types[saved.index];
            row.shape = saved.shape;
            row.scalar_restriction = saved.restriction;
        }
        Ok(())
    }
}

fn find_structural_type_sorted(
    types: &[crate::StructuralTypeDeclaration],
    id: semantic_vocabulary::StructuralTypeId,
) -> Option<usize> {
    if types.is_empty() {
        return None;
    }
    // Fast path for dense 1-based structural type tables before falling back to binary search.
    if let Some(slot) = id
        .get()
        .checked_sub(1)
        .and_then(|slot| usize::try_from(slot).ok())
        && types.get(slot).is_some_and(|row| row.id == id)
    {
        return Some(slot);
    }
    let first = types[0].id;
    if id <= first {
        return (id == first).then_some(0);
    }
    let last_index = types.len() - 1;
    let last = types[last_index].id;
    if id >= last {
        return (id == last).then_some(last_index);
    }
    if last_index <= 1 {
        return None;
    }
    types[1..last_index]
        .binary_search_by_key(&id, |row| row.id)
        .ok()
        .map(|offset| 1 + offset)
}

fn find_unique_structural_type(
    types: &[crate::StructuralTypeDeclaration],
    id: semantic_vocabulary::StructuralTypeId,
    strictly_sorted: bool,
) -> Option<usize> {
    if strictly_sorted {
        return find_structural_type_sorted(types, id);
    }
    let mut matches = types
        .iter()
        .enumerate()
        .filter_map(|(index, row)| (row.id == id).then_some(index));
    let first = matches.next()?;
    matches.next().is_none().then_some(first)
}

impl Psi {
    /// The wire retains physical storage on both members of a selected pair.
    /// The guest may transport the opaque member, but only the carrier's own
    /// type grants access to its fields. Move the physical shapes out while
    /// checking guest code so every constructor, projection and proof sees
    /// the nominal declaration, including through nested aggregates.
    pub fn take_opaque_storage_shapes(&mut self) -> Result<OpaqueStorageShapes, &'static str> {
        let strictly_sorted = self
            .types
            .structural_types
            .windows(2)
            .all(|pair| pair[0].id < pair[1].id);
        let mut shapes = Vec::with_capacity(self.types.opaque_representations.len());
        for relation in &self.types.opaque_representations {
            let index = find_unique_structural_type(
                &self.types.structural_types,
                relation.opaque,
                strictly_sorted,
            )
            .ok_or("opaque representation lost its unique storage declaration")?;
            let row = &self.types.structural_types[index];
            if shapes
                .last()
                .is_some_and(|previous: &OpaqueStorageShape| previous.id >= row.id)
            {
                return Err("opaque representations repeat or reorder a storage declaration");
            }
            if !row.requires.is_empty() || row.quotient_carrier.is_some() {
                return Err(
                    "opaque data cannot supply a visible carrier or authored value predicate",
                );
            }
            shapes.push(OpaqueStorageShape {
                index,
                id: row.id,
                shape: crate::StructuralTypeShape::Opaque,
                restriction: None,
            });
        }
        // Validate every row before mutating `structural_types` so a failure leaves the module untouched.
        for saved in &mut shapes {
            let row = &mut self.types.structural_types[saved.index];
            std::mem::swap(&mut row.shape, &mut saved.shape);
            saved.restriction = row.scalar_restriction.take();
        }
        Ok(OpaqueStorageShapes(shapes))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::StructuralTypeId;

    fn record_type(raw: u64) -> crate::StructuralTypeDeclaration {
        crate::StructuralTypeDeclaration {
            id: StructuralTypeId::new(raw).unwrap(),
            identity: crate::TerminalIdentityIndex::ABSENT,
            declaration_identity: crate::TerminalIdentityIndex::ABSENT,
            shape: crate::StructuralTypeShape::Record {
                fields: Vec::new(),
                storage: crate::StructuralRecordStorage::Packed,
            },
            multiplicity: crate::StructuralMultiplicity::Unrestricted,
            owns_linear_claim: false,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            quotient_carrier: None,
            scalar_restriction: None,
            requires: Vec::new(),
        }
    }

    fn opaque_row(
        opaque: StructuralTypeId,
        carrier: StructuralTypeId,
    ) -> crate::TerminalOpaqueRepresentation {
        crate::TerminalOpaqueRepresentation {
            opaque,
            carrier,
            opaque_storage_identity: crate::TerminalIdentityIndex::ABSENT,
            carrier_storage_identity: crate::TerminalIdentityIndex::ABSENT,
            application: application_identity::opaque_representations::SelectedOpaqueApplication {
                opaque_identity: "pkg::Opaque".into(),
                carrier_identity: "pkg::Carrier".into(),
                conformance_identity: "pkg::Conf".into(),
                application_report_fingerprint: 1,
                conformance_application_commitment: [1u8; 32],
                identity_encoding: vec![1],
                schema_version: 1,
                origin: application_identity::opaque_representations::OpaqueRepresentationApplicationOrigin::NamedConformance,
                lifecycle: application_identity::opaque_representations::OpaqueRepresentationLifecycleDisposition::Inert,
                copy_disposition: application_identity::opaque_representations::OpaqueRepresentationCopyDisposition::PlacementOnly,
                selected_application_commitment: [1u8; 32],
            },
        }
    }

    #[test]
    fn duplicate_opaque_storage_declaration_is_rejected_without_mutating_module() {
        let mut module = Psi::declarations();
        let opaque_id = StructuralTypeId::new(1).unwrap();
        let carrier_id = StructuralTypeId::new(2).unwrap();
        module.types.structural_types = vec![record_type(1), record_type(1), record_type(2)];
        module
            .types
            .opaque_representations
            .push(opaque_row(opaque_id, carrier_id));
        assert_eq!(
            module.take_opaque_storage_shapes().err(),
            Some("opaque representation lost its unique storage declaration")
        );
        assert!(matches!(
            module.types.structural_types[0].shape,
            crate::StructuralTypeShape::Record { .. }
        ));
        assert!(matches!(
            module.types.structural_types[1].shape,
            crate::StructuralTypeShape::Record { .. }
        ));
    }

    #[test]
    fn unsorted_unique_structural_types_hide_and_restore_cleanly() {
        let mut module = Psi::declarations();
        let opaque_id = StructuralTypeId::new(1).unwrap();
        let carrier_id = StructuralTypeId::new(2).unwrap();
        module.types.structural_types = vec![record_type(2), record_type(1)];
        module
            .types
            .opaque_representations
            .push(opaque_row(opaque_id, carrier_id));
        let saved = module.take_opaque_storage_shapes().unwrap();
        assert_eq!(
            module.types.structural_types[1].shape,
            crate::StructuralTypeShape::Opaque
        );
        saved.restore(&mut module).unwrap();
        assert!(matches!(
            module.types.structural_types[1].shape,
            crate::StructuralTypeShape::Record { .. }
        ));
    }
}
