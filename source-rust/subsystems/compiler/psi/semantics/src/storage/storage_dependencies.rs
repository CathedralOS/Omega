use crate::StructuralDeclarations;
use crate::canonical_storage_dependencies;
use crate::descriptors::descriptor_results::FlatIdMap;
use crate::projection_storage_dependencies;
use semantic_vocabulary::{ScalarType, StructuralTypeId};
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
        let all = self.0.all_declarations();
        field_type.leaf_declaration(all.into_iter())
    }
}

pub trait StructuralDeclarationMap<'a> {
    fn lookup_declaration(&self, id: StructuralTypeId) -> Option<&'a StructuralTypeDeclaration>;
    fn all_declarations(&self) -> Vec<&'a StructuralTypeDeclaration>;
}

impl<'a, K: Ord + From<StructuralTypeId>> StructuralDeclarationMap<'a>
    for std::collections::BTreeMap<K, &'a StructuralTypeDeclaration>
{
    fn lookup_declaration(&self, id: StructuralTypeId) -> Option<&'a StructuralTypeDeclaration> {
        self.get(&K::from(id)).copied()
    }

    fn all_declarations(&self) -> Vec<&'a StructuralTypeDeclaration> {
        self.values().copied().collect()
    }
}

impl<'a> StructuralDeclarationMap<'a>
    for FlatIdMap<StructuralTypeId, &'a StructuralTypeDeclaration>
{
    fn lookup_declaration(&self, id: StructuralTypeId) -> Option<&'a StructuralTypeDeclaration> {
        self.get(&id).copied()
    }

    fn all_declarations(&self) -> Vec<&'a StructuralTypeDeclaration> {
        self.iter().map(|(_, &declaration)| declaration).collect()
    }
}

pub fn inline_storage_extent_dependencies<'a>(
    roots: impl IntoIterator<Item = StructuralTypeId>,
    declarations: &(impl StructuralDeclarationMap<'a> + ?Sized),
) -> Result<Vec<semantic_vocabulary::ScalarApplicationId>, String> {
    let mut pending = roots.into_iter().collect::<Vec<_>>();
    let mut visited = arena::IdSet::<StructuralTypeId>::new();
    let mut applications = Vec::new();
    while let Some(subject) = pending.pop() {
        if !visited.insert(subject) {
            continue;
        }
        let declaration = declarations
            .lookup_declaration(subject)
            .ok_or_else(|| format!("inline storage has no declaration for {subject:?}"))?;
        if let terminal_psi::StructuralTypeShape::FixedArray { element, length } = declaration.shape
        {
            if let terminal_psi::ArrayExtent::Application(application) = length {
                applications.push(application);
            }
            pending.push(element);
        }
        for field in declaration
            .shape
            .direct_fields()
            .into_iter()
            .flatten()
            .chain(
                declaration
                    .shape
                    .sum_cases()
                    .into_iter()
                    .flatten()
                    .flat_map(|case| &case.fields),
            )
            .filter(|field| !field.relevance.is_erased())
        {
            if let terminal_psi::StructuralFieldType::Structural(child) = field.field_type {
                pending.push(child);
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
