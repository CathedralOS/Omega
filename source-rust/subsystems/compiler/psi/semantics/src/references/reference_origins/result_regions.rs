// Validates public input-region paths and inventories known reference leaves
// and unknown-contents carriers inside a structural result type.

use semantic_vocabulary::StructuralTypeId;
use terminal_psi::{
    ReferenceOriginProjection, StructuralAccess, StructuralPathSegment, StructuralTypeDeclaration,
    StructuralTypeShape,
};

pub(crate) fn validate_input_region<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    root: StructuralTypeId,
    access: StructuralAccess,
    path: &[StructuralPathSegment],
    required: StructuralAccess,
) -> Result<(), &'static str> {
    if !required.admits(access) {
        return Err("dynamic reference region exceeds input access");
    }
    let mut borrowed = access != StructuralAccess::Owned
        || (path.is_empty()
            && crate::runtime_structural_path_tip(types.clone(), root, &[]).is_some_and(|row| {
                matches!(row.shape, StructuralTypeShape::BorrowingOpaque { .. })
            }));
    for (position, segment) in path.iter().enumerate() {
        let field_view = crate::runtime_structural_field(types.clone(), root, &path[..=position])
            .and_then(|field| field.field_type.byte_sequence_carrier());
        let view_access = match field_view {
            Some(
                terminal_psi::ByteSequenceCarrier::BorrowedView { access }
                | terminal_psi::ByteSequenceCarrier::BoundedView { access, .. },
            ) => Some(access.ok_or("stored byte view has no declared access")?),
            _ => crate::runtime_structural_path_tip(types.clone(), root, &path[..=position])
                .and_then(|row| match row.shape {
                    StructuralTypeShape::ElementView { .. } => Some(StructuralAccess::SharedBorrow),
                    StructuralTypeShape::ByteSequence(
                        terminal_psi::ByteSequenceCarrier::BorrowedView { access }
                        | terminal_psi::ByteSequenceCarrier::BoundedView { access, .. },
                    ) => Some(access.unwrap_or(StructuralAccess::SharedBorrow)),
                    _ => None,
                }),
        };
        if let Some(view_access) = view_access {
            if !required.admits_referent(view_access) {
                return Err("dynamic reference region exceeds stored view access");
            }
            borrowed = true;
        }
        match segment {
            StructuralPathSegment::Field(_)
            | StructuralPathSegment::Case(_)
            | StructuralPathSegment::FixedIndex(_) => {}
            StructuralPathSegment::Referent => {
                let prefix =
                    crate::runtime_structural_path_tip(types.clone(), root, &path[..position])
                        .ok_or("dynamic input region crossing has no typed carrier")?;
                if let StructuralTypeShape::Reference { access, .. } = prefix.shape {
                    if !required.admits_referent(access) {
                        return Err("dynamic reference region exceeds stored reference access");
                    }
                    borrowed = true;
                } else if position + 1 != path.len() {
                    return Err("dynamic input region has a nonterminal storage marker");
                }
            }
            _ => return Err("dynamic input region is not an exact public storage path"),
        }
    }
    let origin = path
        .iter()
        .cloned()
        .map(ReferenceOriginProjection::Exact)
        .collect::<Vec<_>>();
    let storage_path = crate::reference_source_storage_path(types.clone(), root, path);
    let inline_view = crate::runtime_structural_field(types.clone(), root, storage_path)
        .and_then(|field| field.field_type.byte_sequence_carrier())
        .is_some_and(|carrier| {
            matches!(
                carrier,
                terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                    | terminal_psi::ByteSequenceCarrier::BoundedView { .. }
            )
        });
    if !inline_view {
        super::reference_origin_type(types, root, &origin)
            .ok_or("dynamic input region path has no typed endpoint")?;
    }
    if !borrowed {
        return Err("dynamic result cannot borrow private owned parameter storage");
    }
    Ok(())
}

/// Enumerating known references never proves an unknown packet empty.
pub(crate) fn reference_leaves<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    root: StructuralTypeId,
    maximum_leaves: usize,
) -> Option<Vec<ReferenceLeaf>> {
    let inventory = reference_inventory(types, root, maximum_leaves)?;
    inventory
        .unknown_contents
        .is_empty()
        .then_some(inventory.references)
}

pub(crate) struct ReferenceInventory {
    pub references: Vec<ReferenceLeaf>, // Enumerated reference leaves in sorted path order.
    pub unknown_contents: Vec<UnknownReferenceContents>, // Carriers whose contained references are opaque or symbolically sized, in sorted path order.
}

/// The exact value whose contained references cannot yet be enumerated.
/// Its path stops at the carrier and grants no access to a referent.
pub(crate) struct UnknownReferenceContents {
    pub path: Vec<StructuralPathSegment>, // Path to the opaque/symbolic carrier itself.
    pub structural_type: StructuralTypeId,
}

/// References stored in a value. A slice descriptor borrows its
/// elements from separate storage, and descriptor flow tracks that loan.
pub(crate) fn reference_inventory<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    root: StructuralTypeId,
    maximum_leaves: usize,
) -> Option<ReferenceInventory> {
    collect_reference_inventory(types, root, maximum_leaves, false)
}

pub(crate) fn reference_inventory_indexed(
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    root: StructuralTypeId,
    maximum_leaves: usize,
) -> Option<ReferenceInventory> {
    collect_reference_inventory_with(
        |id| types.find(id),
        |id| types.contains_reference(id),
        root,
        maximum_leaves,
        false,
    )
}

impl ReferenceInventory {
    /// At a call, the caller can lend an intact shared array before its length
    /// is known. The array itself must stay available until the call returns.
    pub(crate) fn for_restoration(
        types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
        body: &terminal_psi::TerminalMachine,
        source: semantic_vocabulary::PlaceId,
        path: &[StructuralPathSegment],
        selected: StructuralTypeId,
    ) -> Option<Self> {
        let shared_input = terminal_psi::StructuralParameterDeclaration::find_by_place(
            &body.structural_parameters,
            source,
        )
        .filter(|input| input.access == StructuralAccess::SharedBorrow)
        .is_some_and(|input| {
            crate::descriptor_results::descriptor_contents_query(
                types.types(),
                source,
                input.structural_type,
                path,
                None,
            )
            .and_then(|query| query.inline_layout(types.types(), input.structural_type))
            .is_some_and(|layout| layout.is_inline())
        });
        collect_reference_inventory_with(
            |id| types.find(id),
            |id| types.contains_reference(id),
            selected,
            usize::MAX,
            shared_input,
        )
    }
}

fn collect_reference_inventory<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    root: StructuralTypeId,
    maximum_leaves: usize,
    shared_input: bool,
) -> Option<ReferenceInventory> {
    collect_reference_inventory_with(
        |id| types.find_declaration(id),
        |root| {
            terminal_psi::structural_type_contains_reference_by(
                |id| types.find_declaration(id),
                root,
            )
        },
        root,
        maximum_leaves,
        shared_input,
    )
}

fn collect_reference_inventory_with<'types>(
    find: impl Fn(StructuralTypeId) -> Option<&'types StructuralTypeDeclaration>,
    contains_reference: impl Fn(StructuralTypeId) -> bool,
    root: StructuralTypeId,
    maximum_leaves: usize,
    shared_input: bool,
) -> Option<ReferenceInventory> {
    let mut output = Vec::new();
    let mut unknown_contents = Vec::new();
    let mut pending = vec![(root, Vec::new())];
    while let Some((current, path)) = pending.pop() {
        if !contains_reference(current) {
            continue;
        }
        let declaration = find(current)?;
        if declaration.shape.carries_hidden_contents()
            || (shared_input
                && matches!(declaration.shape, StructuralTypeShape::FixedArray { length, .. }
                    if length.literal().is_none()))
        {
            if output.len() + unknown_contents.len() == maximum_leaves {
                return None;
            }
            unknown_contents.push(UnknownReferenceContents {
                path,
                structural_type: current,
            });
            continue;
        }
        let mut push_field = |case: Option<semantic_vocabulary::StructuralCaseId>,
                              field: &terminal_psi::StructuralFieldDeclaration|
         -> Option<()> {
            let Some(child) = field.field_type.as_structural() else {
                return Some(());
            };
            if !contains_reference(child) {
                return Some(());
            }
            if pending
                .len()
                .checked_add(output.len())?
                .checked_add(unknown_contents.len())?
                >= maximum_leaves
            {
                return None;
            }
            let mut child_path = Vec::with_capacity(path.len() + 1 + usize::from(case.is_some()));
            child_path.extend_from_slice(&path);
            if let Some(case) = case {
                child_path.push(StructuralPathSegment::Case(case));
            }
            child_path.push(terminal_psi::StructuralPathSegment::Field(field.identity));
            pending.push((child, child_path));
            Some(())
        };
        match &declaration.shape {
            terminal_psi::StructuralTypeShape::ElementView { .. } => continue,
            terminal_psi::StructuralTypeShape::Reference { .. } => {
                if output.len() + unknown_contents.len() == maximum_leaves {
                    return None;
                }
                output.push(ReferenceLeaf {
                    path,
                    structural_type: current,
                });
                continue;
            }
            terminal_psi::StructuralTypeShape::Record { fields, .. } => {
                for field in fields.iter().rev() {
                    push_field(None, field)?;
                }
            }
            terminal_psi::StructuralTypeShape::Sum { cases } => {
                for case in cases.iter().rev() {
                    for field in case.fields.iter().rev() {
                        push_field(Some(case.id), field)?;
                    }
                }
            }
            terminal_psi::StructuralTypeShape::Mixed { fields, cases }
            | terminal_psi::StructuralTypeShape::TargetSum { fields, cases, .. } => {
                for field in fields.iter().rev() {
                    push_field(None, field)?;
                }
                for case in cases.iter().rev() {
                    for field in case.fields.iter().rev() {
                        push_field(Some(case.id), field)?;
                    }
                }
            }
            terminal_psi::StructuralTypeShape::FixedArray {
                element,
                length: terminal_psi::ArrayExtent::Literal(length),
            } => {
                let count = usize::try_from(*length).ok()?;
                if pending
                    .len()
                    .checked_add(output.len())?
                    .checked_add(unknown_contents.len())?
                    .checked_add(count)?
                    > maximum_leaves
                {
                    return None;
                }
                pending.reserve(count);
                for element_index in (0..*length).rev() {
                    let mut child_path = Vec::with_capacity(path.len() + 1);
                    child_path.extend_from_slice(&path);
                    child_path.push(terminal_psi::StructuralPathSegment::FixedIndex(
                        element_index,
                    ));
                    pending.push((*element, child_path));
                }
                continue;
            }
            _ => return None,
        }
    }

    if output.len() > 1 && !output.windows(2).all(|pair| pair[0].path < pair[1].path) {
        output.sort_unstable_by(|left, right| left.path.cmp(&right.path));
        if output.windows(2).any(|pair| {
            pair[0].path == pair[1].path && pair[0].structural_type != pair[1].structural_type
        }) {
            return None;
        }
        output.dedup_by(|left, right| left.path == right.path);
    }
    if unknown_contents.len() > 1
        && !unknown_contents
            .windows(2)
            .all(|pair| pair[0].path < pair[1].path)
    {
        unknown_contents.sort_unstable_by(|left, right| left.path.cmp(&right.path));
        if unknown_contents.windows(2).any(|pair| {
            pair[0].path == pair[1].path && pair[0].structural_type != pair[1].structural_type
        }) {
            return None;
        }
        unknown_contents.dedup_by(|left, right| left.path == right.path);
    }
    Some(ReferenceInventory {
        references: output,
        unknown_contents,
    })
}

pub(crate) struct ReferenceLeaf {
    pub path: Vec<StructuralPathSegment>, // Exact path from the root value to this stored reference.
    pub structural_type: StructuralTypeId, // Declaration id of the `Reference` shape at `path`.
}
