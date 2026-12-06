use crate::canonical_storage_dependencies;
use crate::descriptors::descriptor_results::FlatIdMap;
use crate::projection_storage_dependencies;
use semantic_vocabulary::StructuralTypeId;
use terminal_psi::{StructuralStorageUse, StructuralTypeDeclaration, TerminalMachine};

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
    let mut visited = Vec::new();
    let mut applications = Vec::new();
    while let Some(subject) = pending.pop() {
        match visited.binary_search(&subject) {
            Ok(_) => continue,
            Err(index) => visited.insert(index, subject),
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
    applications.sort_unstable();
    applications.dedup();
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
            let all = declarations.all_declarations();
            projection_storage_dependencies(
                all.iter().copied(),
                place_type(projection.root)?,
                projection.path,
                roots,
                include_root(projection.root),
            )
            .ok_or_else(|| format!("malformed storage projection {projection:?}"))?;
        }
        StructuralStorageUse::Canonical { root, path } => {
            let all = declarations.all_declarations();
            canonical_storage_dependencies(
                all.iter().copied(),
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
            let all = declarations.all_declarations();
            canonical_storage_dependencies(
                all.iter().copied(),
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
            let all = declarations.all_declarations();
            let descriptor_type = projection_storage_dependencies(
                all.iter().copied(),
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
            projection_storage_dependencies(all.iter().copied(), *element, path, roots, true)
                .ok_or_else(|| {
                    format!(
                        "malformed element storage projection below {descriptor_type:?}: {path:?}"
                    )
                })?;
        }
    }
    Ok(())
}
