// Collect structural type and array-extent dependencies reachable from
// `StructuralStorageUse` operands and inline fields.

use crate::StructuralDeclarations;
use crate::canonical_storage_dependencies;
use crate::descriptors::descriptor_results::FlatIdMap;
use crate::projection_storage_dependencies;
use crate::slot_worklist::SlotWorklist;
use semantic_vocabulary::{ScalarType, StructuralTypeId};
use std::borrow::Cow;
use terminal_psi::{
    StructuralFieldDeclaration, StructuralFieldType, StructuralStorageUse,
    StructuralTypeDeclaration, TerminalMachine,
};

struct DeclarationMapLookup<'m, D: ?Sized>(&'m D);

impl<D: ?Sized> Clone for DeclarationMapLookup<'_, D> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<D: ?Sized> Copy for DeclarationMapLookup<'_, D> {}

impl<'a, 'm, D> StructuralDeclarations<'a> for DeclarationMapLookup<'m, D>
where
    D: StructuralDeclarationMap<'a> + ?Sized,
{
    fn unique(&self, id: StructuralTypeId) -> Option<&'a StructuralTypeDeclaration> {
        self.0.lookup_declaration(id)
    }

    fn representation_view(
        &self,
        view: StructuralTypeId,
        stored: Option<ScalarType>,
    ) -> Option<&'a StructuralTypeDeclaration> {
        terminal_psi::types::representation_views::declaration(
            self.0.lookup_declaration(view).into_iter(),
            view,
            stored,
        )
    }

    fn inline_carrier(
        &self,
        field: &StructuralFieldDeclaration,
    ) -> Option<&'a StructuralTypeDeclaration> {
        crate::inline_carrier_declaration(
            field
                .inline_carrier
                .and_then(|id| self.0.lookup_declaration(id))
                .into_iter(),
            field,
        )
    }

    fn leaf_declaration(
        &self,
        field_type: &StructuralFieldType,
    ) -> Option<&'a StructuralTypeDeclaration> {
        if let StructuralFieldType::Structural(id) = field_type {
            return self.0.lookup_declaration(*id);
        }
        self.0.lookup_leaf(field_type)
    }
}

type DeclarationRows<'map, 'a> = Cow<'map, [(StructuralTypeId, &'a StructuralTypeDeclaration)]>;

pub trait StructuralDeclarationMap<'a> {
    fn lookup_declaration(&self, id: StructuralTypeId) -> Option<&'a StructuralTypeDeclaration>;
    fn lookup_leaf(&self, field: &StructuralFieldType) -> Option<&'a StructuralTypeDeclaration>;
    fn declarations_by_id(&self) -> DeclarationRows<'_, 'a>;
}

impl<'a, K: Ord + From<StructuralTypeId>> StructuralDeclarationMap<'a>
    for std::collections::BTreeMap<K, &'a StructuralTypeDeclaration>
{
    fn lookup_declaration(&self, id: StructuralTypeId) -> Option<&'a StructuralTypeDeclaration> {
        self.get(&K::from(id)).copied()
    }

    fn lookup_leaf(&self, field: &StructuralFieldType) -> Option<&'a StructuralTypeDeclaration> {
        field.leaf_declaration(self.values().copied())
    }

    fn declarations_by_id(&self) -> DeclarationRows<'_, 'a> {
        let mut rows: Vec<_> = self
            .iter()
            .filter_map(|(key, &row)| (*key == K::from(row.id)).then_some((row.id, row)))
            .collect();
        // The map's key type can order its entries differently from the IDs.
        rows.sort_unstable_by_key(|row| row.0);
        Cow::Owned(rows)
    }
}

impl<'a> StructuralDeclarationMap<'a>
    for FlatIdMap<StructuralTypeId, &'a StructuralTypeDeclaration>
{
    fn lookup_declaration(&self, id: StructuralTypeId) -> Option<&'a StructuralTypeDeclaration> {
        self.get(&id).copied()
    }

    fn lookup_leaf(&self, field: &StructuralFieldType) -> Option<&'a StructuralTypeDeclaration> {
        field.leaf_declaration(self.iter().map(|(_, &row)| row))
    }

    fn declarations_by_id(&self) -> DeclarationRows<'_, 'a> {
        Cow::Borrowed(self.as_slice())
    }
}

pub fn inline_storage_extent_dependencies<'a>(
    roots: impl IntoIterator<Item = StructuralTypeId>,
    declarations: &(impl StructuralDeclarationMap<'a> + ?Sized),
) -> Result<Vec<semantic_vocabulary::ScalarApplicationId>, String> {
    // Track dense declaration slots, even when a producer assigned sparse IDs.
    // Repeated roots and fields never occupy a second pending slot.
    let rows = declarations.declarations_by_id();
    let enqueue = |pending: &mut SlotWorklist, id: StructuralTypeId| -> Result<(), String> {
        // Most producers assign dense 1-based IDs, so check `id - 1` in O(1)
        // before falling back to binary search for sparse IDs.
        let slot = usize::try_from(id.get() - 1)
            .ok()
            .filter(|&slot| rows.get(slot).is_some_and(|row| row.0 == id))
            .or_else(|| rows.binary_search_by_key(&id, |row| row.0).ok())
            .ok_or_else(|| format!("inline storage has no declaration for {id:?}"))?;
        pending.enqueue_slot(slot);
        Ok(())
    };
    let mut pending = SlotWorklist::default();
    for root in roots {
        enqueue(&mut pending, root)?;
    }
    let mut applications = Vec::new();
    while let Some(slot) = pending.pop() {
        let shape = &rows[slot].1.shape;
        if let terminal_psi::StructuralTypeShape::FixedArray { element, length } = shape {
            if let terminal_psi::ArrayExtent::Application(application) = length {
                applications.push(*application);
            }
            enqueue(&mut pending, *element)?;
        }
        for field in shape.fields().filter(|field| !field.relevance.is_erased()) {
            if let StructuralFieldType::Structural(child) = field.field_type {
                enqueue(&mut pending, child)?;
            }
        }
    }
    if applications.len() > 1 && applications.windows(2).any(|pair| pair[0] >= pair[1]) {
        applications.sort_unstable();
        applications.dedup();
    }
    Ok(applications)
}

/// A consumer may use fixed transport words for a particular root occurrence.
/// Its projected fields, referents and elements still need their own layouts,
/// even when the path reaches the same declared type again.
pub fn storage_operand_dependencies<'a>(
    machine: &TerminalMachine,
    declarations: &(impl StructuralDeclarationMap<'a> + ?Sized),
    storage: StructuralStorageUse<'_>,
    roots: &mut impl Extend<StructuralTypeId>,
    include_root: impl Fn(semantic_vocabulary::PlaceId) -> bool,
) -> Result<(), String> {
    let place_type = |place| {
        machine
            .structural_place_type(place)
            .ok_or_else(|| format!("storage operand {place:?} has no declared carrier"))
    };
    let lookup = DeclarationMapLookup(declarations);
    match storage {
        StructuralStorageUse::Place(place) => {
            let root = place_type(place)?;
            if include_root(place) {
                roots.extend(std::iter::once(root));
            }
        }
        StructuralStorageUse::Type(structural_type) => {
            roots.extend(std::iter::once(structural_type));
        }
        StructuralStorageUse::Projection(projection) => {
            projection_storage_dependencies(
                lookup,
                place_type(projection.root)?,
                projection.path,
                roots,
                include_root(projection.root),
            )
            .ok_or_else(|| format!("malformed storage projection {projection:?}"))?;
        }
        StructuralStorageUse::Canonical { root, path } => {
            canonical_storage_dependencies(
                lookup,
                place_type(root)?,
                path,
                roots,
                include_root(root),
            )
            .ok_or_else(|| {
                format!("malformed declaration-ID storage projection at {root:?}: {path:?}")
            })?;
        }
        StructuralStorageUse::ObservedField { root, path, .. } => {
            let carrier = place_type(root)?;
            if include_root(root) {
                roots.extend(std::iter::once(carrier));
            }
            let observed = match declarations
                .lookup_declaration(carrier)
                .map(|row| &row.shape)
            {
                // `ObservedField` projects through a reference carrier onto its
                // referent, so we walk the canonical path from the referent type.
                Some(terminal_psi::StructuralTypeShape::Reference { referent, .. }) => *referent,
                _ => carrier,
            };
            canonical_storage_dependencies(
                lookup,
                observed,
                path,
                roots,
                observed != carrier || include_root(root),
            )
            .ok_or_else(|| {
                format!("malformed scalar-field carrier projection at {root:?}: {path:?}")
            })?;
        }
        StructuralStorageUse::Element { descriptor, path } => {
            let descriptor_type = projection_storage_dependencies(
                lookup,
                place_type(descriptor.root)?,
                descriptor.path,
                roots,
                include_root(descriptor.root),
            )
            .flatten()
            .ok_or_else(|| format!("element access has no descriptor at {descriptor:?}"))?;
            let Some(terminal_psi::StructuralTypeShape::ElementView { element, .. }) = declarations
                .lookup_declaration(descriptor_type)
                .map(|row| &row.shape)
            else {
                return Err(format!(
                    "element access carrier {descriptor_type:?} is not a view"
                ));
            };
            projection_storage_dependencies(lookup, *element, path, roots, true).ok_or_else(
                || {
                    format!(
                        "malformed element storage projection below {descriptor_type:?}: {path:?}"
                    )
                },
            )?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{ScalarApplicationId, StructuralFieldId};
    use terminal_psi::{ArrayExtent, BindingRelevance, StructuralTypeShape, TerminalIdentityIndex};

    fn id(value: u64) -> StructuralTypeId {
        StructuralTypeId::new(value).unwrap()
    }

    fn declaration(value: u64, shape: StructuralTypeShape) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            requires: Vec::new(),
            id: id(value),
            identity: TerminalIdentityIndex::ABSENT,
            shape,
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
        }
    }

    #[test]
    fn inline_extents_visit_the_last_field_after_repeated_edges() {
        let sparse = (1u64 << 48) + 1;
        let fields = (1..=34)
            .map(|ordinal| StructuralFieldDeclaration {
                declaration_identity: Default::default(),
                inline_carrier: None,
                id: StructuralFieldId::new(ordinal).unwrap(),
                identity: TerminalIdentityIndex::ABSENT,
                relevance: if ordinal == 34 {
                    BindingRelevance::Erased
                } else {
                    BindingRelevance::Relevant
                },
                field_type: StructuralFieldType::Structural(id(match ordinal {
                    33 => sparse,
                    34 => 77,
                    _ => 1,
                })),
                storage: None,
            })
            .collect();
        let root = declaration(
            1,
            StructuralTypeShape::Record {
                fields,
                storage: terminal_psi::StructuralRecordStorage::Packed,
            },
        );
        let application = ScalarApplicationId::new(51).unwrap();
        let child = declaration(
            sparse,
            StructuralTypeShape::FixedArray {
                element: root.id,
                length: ArrayExtent::Application(application),
            },
        );
        let entries = [(root.id, &root), (child.id, &child)];
        let flat = entries.into_iter().collect::<FlatIdMap<_, _>>();
        let tree = std::collections::BTreeMap::from(entries);
        for map in [&flat as &dyn StructuralDeclarationMap, &tree] {
            assert_eq!(
                inline_storage_extent_dependencies([root.id; 64], map).unwrap(),
                [application]
            );
            assert!(inline_storage_extent_dependencies([id(77)], map).is_err());
        }
    }

    #[test]
    fn inline_extents_sort_unique_applications_across_a_long_cycle() {
        let declarations: Vec<_> = (1..=300)
            .map(|value| {
                declaration(
                    value,
                    StructuralTypeShape::FixedArray {
                        element: id(if value == 300 { 1 } else { value + 1 }),
                        length: ArrayExtent::Application(
                            ScalarApplicationId::new(if value == 300 { 2 } else { 9 }).unwrap(),
                        ),
                    },
                )
            })
            .collect();
        let map = declarations
            .iter()
            .map(|row| (row.id, row))
            .collect::<FlatIdMap<_, _>>();
        assert_eq!(
            inline_storage_extent_dependencies([id(1)], &map).unwrap(),
            [
                ScalarApplicationId::new(2).unwrap(),
                ScalarApplicationId::new(9).unwrap()
            ]
        );
    }
}
