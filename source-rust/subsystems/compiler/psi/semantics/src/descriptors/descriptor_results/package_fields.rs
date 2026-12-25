// Support for descriptor_results: maps constructor operands onto the concrete field coordinates of their public package storage row.
use super::*;

impl DescriptorFlowStep {
    /// A nominal member has a stable declaration, but its field ID belongs to one
    /// storage row. Copy each subtree to the coordinates used by the receiving row.
    /// Whole identical subtrees retain their ordinary value and membership facts.
    pub(super) fn copy_package_field(
        &mut self,
        types: &crate::descriptor_lifetimes::locations::StructuralTypeIndex<'_>,
        source: (DescriptorLocation, StructuralTypeId),
        destination: (DescriptorLocation, StructuralTypeId),
    ) -> Option<()> {
        let (source, source_root) = source;
        let (destination, destination_root) = destination;
        let from = types.descriptor_location_type(source_root, &source.path);
        let to = types.descriptor_location_type(destination_root, &destination.path);
        if from == to {
            self.copy_value(source, destination);
            return Some(());
        }
        let mut paths = Vec::new();
        package_field_paths(
            types,
            from?,
            to?,
            &mut Vec::new(),
            &mut Vec::new(),
            &mut Vec::new(),
            &mut paths,
        )?;
        for (input, output) in paths {
            let mut from_path = Vec::with_capacity(source.path.len() + input.len());
            from_path.extend_from_slice(&source.path);
            from_path.extend(input);
            let mut to_path = Vec::with_capacity(destination.path.len() + output.len());
            to_path.extend_from_slice(&destination.path);
            to_path.extend(output);
            self.copy_value(
                DescriptorLocation {
                    root: source.root,
                    path: from_path,
                },
                DescriptorLocation {
                    root: destination.root,
                    path: to_path,
                },
            );
        }
        Some(())
    }
}

type FieldPathPair = (Vec<DescriptorPathSegment>, Vec<DescriptorPathSegment>);

/// Return corresponding subtrees in the concrete and public storage rows. Package
/// substitution checks their types and contracts. This walk only locates the copies.
fn package_field_paths(
    types: &crate::descriptor_lifetimes::locations::StructuralTypeIndex<'_>,
    actual: StructuralTypeId,
    public: StructuralTypeId,
    ancestors: &mut Vec<StructuralTypeId>,
    prefix_a: &mut Vec<DescriptorPathSegment>,
    prefix_b: &mut Vec<DescriptorPathSegment>,
    paths: &mut Vec<FieldPathPair>,
) -> Option<()> {
    if actual == public {
        paths.push((prefix_a.clone(), prefix_b.clone()));
        return Some(());
    }
    // Cyclic structural declarations cannot be finitely unrolled into concrete
    // field-path pairs, so fail closed.
    if ancestors.contains(&public) {
        return None;
    }
    ancestors.push(public);
    let from = types.unique(actual)?;
    let to = types.unique(public)?;
    match (&from.shape, &to.shape) {
        (
            StructuralTypeShape::Record { fields: inputs, .. },
            StructuralTypeShape::Record {
                fields: outputs, ..
            },
        ) => {
            if from.declaration_identity.is_absent()
                || from.declaration_identity != to.declaration_identity
                || inputs.len() != outputs.len()
            {
                return None;
            }
            for (input, output) in inputs.iter().zip(outputs) {
                if input.declaration_identity.is_absent()
                    || input.declaration_identity != output.declaration_identity
                    || input.relevance != output.relevance
                {
                    return None;
                }
                if output.relevance.is_erased() {
                    continue;
                }
                prefix_a.push(DescriptorPathSegment::Field(input.id));
                prefix_b.push(DescriptorPathSegment::Field(output.id));
                match (
                    input.field_type.as_structural(),
                    output.field_type.as_structural(),
                ) {
                    (Some(input_type), Some(output_type)) => package_field_paths(
                        types,
                        input_type,
                        output_type,
                        ancestors,
                        prefix_a,
                        prefix_b,
                        paths,
                    )?,
                    (None, None) => paths.push((prefix_a.clone(), prefix_b.clone())),
                    _ => return None,
                }
                prefix_a.pop();
                prefix_b.pop();
            }
        }
        (
            StructuralTypeShape::FixedArray {
                element: input_element,
                length,
            },
            StructuralTypeShape::FixedArray {
                element: output_element,
                length: size,
            },
        ) if length == size => {
            let mut elements = Vec::new();
            package_field_paths(
                types,
                *input_element,
                *output_element,
                ancestors,
                &mut Vec::new(),
                &mut Vec::new(),
                &mut elements,
            )?;
            if elements
                .iter()
                .all(|(input_path, output_path)| input_path == output_path)
            {
                paths.push((prefix_a.clone(), prefix_b.clone()));
            } else {
                // Use the same finite expansion admitted by descriptor dataflow.
                let count = usize::try_from(length.literal()?).ok()?;
                let extra = count.checked_mul(elements.len())?;
                if extra.checked_add(paths.len())? > 4096 {
                    return None;
                }
                paths.reserve(extra);
                for index in 0..count {
                    let seg = DescriptorPathSegment::FixedIndex(index as u64);
                    for (input, output) in &elements {
                        let mut full_a = Vec::with_capacity(prefix_a.len() + 1 + input.len());
                        full_a.extend_from_slice(prefix_a);
                        full_a.push(seg);
                        full_a.extend_from_slice(input);
                        let mut full_b = Vec::with_capacity(prefix_b.len() + 1 + output.len());
                        full_b.extend_from_slice(prefix_b);
                        full_b.push(seg);
                        full_b.extend_from_slice(output);
                        paths.push((full_a, full_b));
                    }
                }
            }
        }
        // A reference stores its descriptor. Its pointee is separate storage.
        (StructuralTypeShape::Reference { .. }, StructuralTypeShape::Reference { .. }) => {
            paths.push((prefix_a.clone(), prefix_b.clone()))
        }
        _ => return None,
    }
    ancestors.pop();
    Some(())
}
