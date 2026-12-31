// Validates the boundary shape DAG and opaque-representation occurrences for `PackagePolicyCallingPlan`.

use super::{PackagePolicyCallingPlan, PackagePolicyNativeParameterOrigin};
use crate::record::validation::ordered;
use crate::record::{
    PackageReviewBoundaryShapeClass as Shape, PackageReviewBoundaryShapeGraph,
    PackageReviewOpaqueRepresentationMovementRole as Role,
    PackageReviewOpaqueRepresentationPathElement as Path,
};

pub(super) fn validate(policy: &PackagePolicyCallingPlan) -> Result<(), &'static str> {
    let graph = &policy.shape_graph;
    // Capping shapes and fields at 256 lets 3-color DFS and interval overlap checks use fixed stack arrays without heap allocation.
    if graph.shapes.len() > 256 || graph.fields.len() > 256 {
        return Err("calling shape graph exceeds the supported normalized capacity");
    }
    let mut colors = [0u8; 256];
    let mut occupied = [(0u32, 0u32); 256];
    for index in 0..graph.shapes.len() {
        visit(graph, index, &mut colors, &mut occupied)?;
    }
    if graph
        .parameters
        .iter()
        .chain(graph.result.iter())
        .any(|root| usize::from(*root) >= graph.shapes.len())
    {
        return Err("calling shape root is out of bounds");
    }
    Ok(())
}

fn visit(
    graph: &PackageReviewBoundaryShapeGraph,
    index: usize,
    colors: &mut [u8; 256],
    occupied: &mut [(u32, u32); 256],
) -> Result<(), &'static str> {
    let shape = graph
        .shapes
        .get(index)
        .ok_or("calling child shape is out of bounds")?;
    if colors[index] == 2 {
        return Ok(());
    }
    if colors[index] == 1 {
        return Err("calling shape graph contains a cycle");
    }
    if !shape.alignment.is_power_of_two() {
        return Err("calling shape alignment is invalid");
    }
    colors[index] = 1;
    match shape.class {
        Shape::FixedArray {
            element,
            length,
            element_stride,
        } => {
            visit(graph, usize::from(element), colors, occupied)?;
            let child = &graph.shapes[usize::from(element)];
            let stride = element_stride.unwrap_or(child.byte_size);
            if stride < child.byte_size
                || child.alignment == 0
                || stride % child.alignment != 0
                || u32::from(stride) * u32::from(length) != u32::from(shape.byte_size)
                || (child.alignment != shape.alignment && !(length == 0 && shape.alignment == 1))
            {
                return Err("calling array geometry differs from its element");
            }
        }
        Shape::Record {
            first_field,
            field_count,
        } => {
            let fields = graph
                .fields
                .get(usize::from(first_field)..usize::from(first_field) + usize::from(field_count))
                .ok_or("calling record field span is out of bounds")?;
            for field in fields {
                visit(graph, usize::from(field.shape), colors, occupied)?;
            }
            let mut occupied_len = 0usize;
            let mut prev_end = 0u32;
            let mut in_order = true;
            for field in fields {
                let child = &graph.shapes[usize::from(field.shape)];
                let start = u32::from(field.byte_offset);
                let end = start + u32::from(child.byte_size);
                if end > u32::from(shape.byte_size) {
                    return Err("calling record field exceeds its parent extent");
                }
                if start < end {
                    if occupied_len > 0 && start < prev_end {
                        in_order = false;
                    }
                    occupied[occupied_len] = (start, end);
                    occupied_len += 1;
                    prev_end = end;
                }
            }
            if !in_order && occupied_len > 1 {
                // Authored records keep declaration order even when storage is reordered.
                let used = &mut occupied[..occupied_len];
                used.sort_unstable();
                if used.windows(2).any(|pair| pair[1].0 < pair[0].1) {
                    return Err("calling record fields overlap");
                }
            }
        }
        Shape::Integer | Shape::Float | Shape::Reference => {}
    }
    colors[index] = 2;
    Ok(())
}

pub(super) fn validate_opaque(policy: &PackagePolicyCallingPlan) -> Result<(), &'static str> {
    let mut occurrence_count = 0usize;
    for use_ in &policy.opaque_uses {
        occurrence_count = occurrence_count
            .checked_add(use_.occurrences.len())
            .ok_or("calling opaque occurrence count overflows")?;
    }
    if policy.opaque_uses.len() > 256 || occurrence_count > 256 {
        return Err("calling opaque catalog exceeds normalized shape capacity");
    }
    ordered(&policy.opaque_uses)?;
    // Above 8 occurrences across multiple opaque uses, check if keys are strictly ascending; if not, sort once to locate the earliest cross-owner collision.
    let first_shared_owner = if occurrence_count > 8 && policy.opaque_uses.len() > 1 {
        let mut strictly_ascending = true;
        let mut previous_key: Option<(&Role, &[Path])> = None;
        'ascending: for use_ in &policy.opaque_uses {
            for occurrence in &use_.occurrences {
                let current_key = (&occurrence.role, occurrence.path.as_slice());
                if previous_key.is_some_and(|prior_key| prior_key >= current_key) {
                    strictly_ascending = false;
                    break 'ascending;
                }
                previous_key = Some(current_key);
            }
        }
        if strictly_ascending {
            None
        } else {
            let mut indexed: Vec<_> = Vec::with_capacity(occurrence_count);
            for (use_index, use_) in policy.opaque_uses.iter().enumerate() {
                for (occurrence_index, occurrence) in use_.occurrences.iter().enumerate() {
                    indexed.push((
                        (&occurrence.role, occurrence.path.as_slice()),
                        use_index,
                        occurrence_index,
                    ));
                }
            }
            indexed.sort_unstable();
            let mut earliest: Option<(usize, usize)> = None;
            let mut run_start = 0usize;
            while run_start < indexed.len() {
                let key = indexed[run_start].0;
                let min_use = indexed[run_start].1;
                let mut cursor = run_start + 1;
                while cursor < indexed.len() && indexed[cursor].0 == key {
                    if indexed[cursor].1 > min_use {
                        let position = (indexed[cursor].1, indexed[cursor].2);
                        earliest = Some(earliest.map_or(position, |best| best.min(position)));
                    }
                    cursor += 1;
                }
                run_start = cursor;
            }
            earliest
        }
    } else {
        None
    };
    for (index, use_) in policy.opaque_uses.iter().enumerate() {
        // Opaque selections belong to the nongeneric authoritative build, not the boundary requirement's lifetime telescope.
        if !use_.application.lifetime_arguments.is_empty()
            || !use_.application.trait_lifetime_arguments.is_empty()
        {
            return Err("calling opaque selection has no build lifetime telescope");
        }
        use_.opaque.validate_resolved()?;
        use_.carrier.validate_resolved()?;
        use_.application.declaration.validate_resolved()?;
        use_.application.trait_identity.validate_resolved()?;
        if use_.selection_owner == crate::record::PackageReviewNominalOwner::Unresolved {
            return Err("calling opaque selection owner is unresolved");
        }
        ordered(&use_.occurrences)?;
        if use_.occurrences.is_empty()
            || (index > 0 && policy.opaque_uses[index - 1].opaque == use_.opaque)
        {
            return Err("calling opaque selection or occurrences are repeated or absent");
        }
        for (occ_index, occurrence) in use_.occurrences.iter().enumerate() {
            let shared_owner = if occurrence_count <= 8 || policy.opaque_uses.len() <= 1 {
                policy.opaque_uses[..index].iter().any(|prior| {
                    prior
                        .occurrences
                        .iter()
                        .any(|prior| prior.role == occurrence.role && prior.path == occurrence.path)
                })
            } else {
                first_shared_owner == Some((index, occ_index))
            };
            if shared_owner {
                return Err("opaque value in call has more than one named owner");
            }
            let (mut root, placement) = match occurrence.role {
                Role::Parameter {
                    formal_ordinal,
                    native_ordinal,
                } => {
                    let formal = policy
                        .semantic_parameters
                        .get(formal_ordinal as usize)
                        .ok_or("calling opaque formal is out of bounds")?;
                    let native = policy
                        .native_parameters
                        .get(native_ordinal as usize)
                        .ok_or("calling opaque native parameter is out of bounds")?;
                    if !matches!(native.origin, PackagePolicyNativeParameterOrigin::SemanticFormal { formal_ordinal: candidate, .. } if candidate == formal_ordinal)
                    {
                        return Err("calling opaque native parameter has another semantic origin");
                    }
                    (
                        formal.shape_root,
                        &policy.physical.parameters[native_ordinal as usize],
                    )
                }
                Role::Result => (
                    policy
                        .shape_graph
                        .result
                        .ok_or("calling opaque result is absent")?,
                    policy
                        .physical
                        .result
                        .as_ref()
                        .ok_or("calling opaque result placement is absent")?,
                ),
            };
            if placement != &occurrence.placement {
                return Err("calling opaque occurrence changed its complete placement");
            }
            for element in &occurrence.path {
                root = match (element, policy.shape_graph.shapes[usize::from(root)].class) {
                    (Path::FixedArrayElement, Shape::FixedArray { element, .. }) => element,
                    (
                        Path::RecordField { ordinal },
                        Shape::Record {
                            first_field,
                            field_count,
                        },
                    ) if *ordinal < field_count => {
                        policy.shape_graph.fields[usize::from(first_field) + usize::from(*ordinal)]
                            .shape
                    }
                    _ => return Err("calling opaque occurrence has an invalid shape path"),
                };
            }
            if root != occurrence.carrier_shape_root {
                return Err(
                    "internal compiler error: opaque call occurrence changed its base type",
                );
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::record::{PackageReviewBoundaryShape, PackageReviewBoundaryShapeField};

    #[test]
    fn record_fields_occupy_disjoint_byte_ranges_in_any_order() {
        let mut graph = PackageReviewBoundaryShapeGraph {
            shapes: vec![
                PackageReviewBoundaryShape {
                    class: Shape::Record {
                        first_field: 0,
                        field_count: 3,
                    },
                    byte_size: 16,
                    alignment: 4,
                },
                PackageReviewBoundaryShape {
                    class: Shape::Integer,
                    byte_size: 4,
                    alignment: 4,
                },
            ],
            fields: [8, 0, 4]
                .map(|byte_offset| PackageReviewBoundaryShapeField {
                    shape: 1,
                    byte_offset,
                })
                .into(),
            parameters: vec![0],
            result: None,
        };
        let check = |graph: &PackageReviewBoundaryShapeGraph| {
            visit(graph, 0, &mut [0; 256], &mut [(0, 0); 256])
        };
        assert_eq!(
            check(&graph),
            Ok(()),
            "fields may be reordered, adjacent and padded"
        );
        // A zero-length array has no occupied bytes inside a sibling range.
        graph.shapes.push(PackageReviewBoundaryShape {
            class: Shape::FixedArray {
                element: 1,
                length: 0,
                element_stride: None,
            },
            byte_size: 0,
            alignment: 4,
        });
        graph.fields[2] = PackageReviewBoundaryShapeField {
            shape: 2,
            byte_offset: 8,
        };
        assert_eq!(check(&graph), Ok(()));
        graph.fields[2].shape = 1;
        graph.fields[2].byte_offset = 1;
        assert!(
            check(&graph).is_err(),
            "a field partially overlaps a sibling"
        );
        graph.fields[2].byte_offset = 8;
        assert!(
            check(&graph).is_err(),
            "a nonadjacent sibling already occupies these bytes"
        );
    }
}
