// Inductive reborrow containment and window-extension checks over storage backings for views, references, and loans.

use super::super::Lineage;
use super::backing::Backing;
use semantic_vocabulary::{PlaceId, StructuralTypeId};
use terminal_semantics::borrowed_storage::Projection;
use terminal_semantics::descriptor_lifetimes::DescriptorPosition;
use terminal_semantics::descriptor_results::DescriptorCallOrigin;

/// Checks whether `child` extends `parent`'s captured array window by an
/// inline member selection on the same root source.
pub(in crate::storage::places) fn projection_extends_window(
    parent: &Projection,
    child: &Projection,
    is_valid_position: impl Fn(DescriptorPosition) -> bool,
    type_index: &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
    root_type: StructuralTypeId,
) -> bool {
    let Some(original) = parent.captured_array_window(type_index, root_type, &is_valid_position)
    else {
        return false;
    };
    let Some(selected) = child.captured_array_window(type_index, root_type, &is_valid_position)
    else {
        return false;
    };
    let Some(suffix) = selected.selection().strip_prefix(original.selection()) else {
        return false;
    };
    parent.then(&Projection::new(suffix)) == *child
}

/// Checks whether a single storage `owner` covers at least one region in `child`.
pub(in crate::storage::places) fn backing_owner_covers_any<E>(
    owner: &Backing,
    child: &Backing,
    fixed_array_length: &mut impl FnMut(&Lineage) -> Result<Option<u64>, E>,
    window_extends: &mut impl FnMut(PlaceId, &Projection, &Projection) -> Result<bool, E>,
) -> Result<bool, E> {
    for child_region in child.regions_slice() {
        if owner
            .regions_slice()
            .iter()
            .any(|parent_region| Backing::region_covers_reborrow(parent_region, child_region))
            || owner.covers_complete_fixed_array_region(child_region, fixed_array_length)?
        {
            return Ok(true);
        }
        if let Some(DescriptorCallOrigin::Argument {
            source: child_source,
            projection: child_proj,
        }) = &child_region.origin
        {
            for parent_region in owner.regions_slice() {
                if let Some(DescriptorCallOrigin::Argument {
                    source: parent_source,
                    projection: parent_proj,
                }) = &parent_region.origin
                    && parent_source == child_source
                    && window_extends(*parent_source, parent_proj, child_proj)?
                {
                    return Ok(true);
                }
            }
        }
    }
    Ok(false)
}

/// Checks whether every region in `child` is covered by `owners` under
/// backing reborrow containment (including window narrowing, captured
/// selector prefixing, runtime-to-fixed expansion, and complete fixed-array
/// coverage).
pub(in crate::storage::places) fn backing_covered_by_owners<E>(
    child: &Backing,
    owners: &[&Backing],
    require_bijective_owners: bool,
    mut fixed_array_length: impl FnMut(&Lineage) -> Result<Option<u64>, E>,
    mut window_extends: impl FnMut(PlaceId, &Projection, &Projection) -> Result<bool, E>,
) -> Result<bool, E> {
    if child.regions_slice().is_empty() || owners.is_empty() {
        return Ok(false);
    }
    let mut owner_matched = vec![false; owners.len()];
    for child_region in child.regions_slice() {
        let mut matched_any = false;
        for (owner_index, owner) in owners.iter().enumerate() {
            let direct_or_window = owner
                .regions_slice()
                .iter()
                .any(|parent_region| Backing::region_covers_reborrow(parent_region, child_region));
            let extended_window = if !direct_or_window
                && let Some(DescriptorCallOrigin::Argument {
                    source: child_source,
                    projection: child_proj,
                }) = &child_region.origin
            {
                let mut found = false;
                for parent_region in owner.regions_slice() {
                    if let Some(DescriptorCallOrigin::Argument {
                        source: parent_source,
                        projection: parent_proj,
                    }) = &parent_region.origin
                        && parent_source == child_source
                        && window_extends(*parent_source, parent_proj, child_proj)?
                    {
                        found = true;
                        break;
                    }
                }
                found
            } else {
                false
            };
            let complete_array = if !direct_or_window && !extended_window {
                owner.covers_complete_fixed_array_region(child_region, &mut fixed_array_length)?
            } else {
                false
            };
            if direct_or_window || extended_window || complete_array {
                owner_matched[owner_index] = true;
                matched_any = true;
            }
        }
        if !matched_any {
            return Ok(false);
        }
    }
    Ok(!require_bijective_owners || owner_matched.into_iter().all(|matched| matched))
}
