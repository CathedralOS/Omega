// Support for descriptor_results::payload::history: collects initial `PayloadScalarObservation` entry identities for owned structural parameters within a finite walk budget.

use super::super::payload_predicates::observation_type_indexed;
use super::super::{PayloadEntryScalarIdentity, PayloadScalarObservation};
use crate::descriptors::descriptor_lifetimes::{DescriptorPathSegment, StructuralTypeIndex};
use semantic_vocabulary::{PlaceId, StructuralTypeId};
use terminal_psi::{
    StructuralAccess, StructuralParameterDeclaration, StructuralTypeDeclaration,
    StructuralTypeShape,
};

pub(crate) fn collect(
    types: &[StructuralTypeDeclaration],
    parameters: &[StructuralParameterDeclaration],
) -> Vec<(PlaceId, Vec<PayloadScalarObservation>)> {
    if !parameters
        .iter()
        .any(|parameter| parameter.access == StructuralAccess::Owned)
    {
        return Vec::new();
    }
    let type_index = StructuralTypeIndex::new(types);
    parameters
        .iter()
        .filter_map(|parameter| {
            if parameter.access != StructuralAccess::Owned {
                return None;
            }
            let snapshots = for_parameter(&type_index, parameter.place, parameter.structural_type)?;
            Some((parameter.place, snapshots))
        })
        .collect()
}

fn for_parameter(
    type_index: &StructuralTypeIndex<'_>,
    root: PlaceId,
    structural_type: StructuralTypeId,
) -> Option<Vec<PayloadScalarObservation>> {
    struct Walk<'a> {
        type_index: &'a StructuralTypeIndex<'a>,
        root: PlaceId,
        structural_type: StructuralTypeId,
        path: Vec<DescriptorPathSegment>,
        ancestors: Vec<StructuralTypeId>,
        snapshots: Vec<PayloadScalarObservation>,
        remaining: usize,
    }

    impl Walk<'_> {
        fn append(&mut self, scalar_type: semantic_vocabulary::ScalarType) {
            let path = self.path.clone();
            self.snapshots.push(PayloadScalarObservation {
                path: path.clone(),
                value: None,
                entry: Some(PayloadEntryScalarIdentity {
                    root: self.root,
                    path,
                    scalar_type,
                }),
            });
        }

        // Cap traversal at 4096 nodes, depth 64, and acyclic types so cyclic or
        // huge structural declarations fail closed rather than blowing up.
        fn visit(&mut self, carrier: StructuralTypeId) -> Option<()> {
            self.remaining = self.remaining.checked_sub(1)?;
            if self.ancestors.len() > 64 || self.ancestors.contains(&carrier) {
                return None;
            }
            let declaration = self.type_index.find(carrier)?;
            if let StructuralTypeShape::PrimitiveScalar(scalar_type) = declaration.shape {
                if observation_type_indexed(self.type_index, self.structural_type, &self.path)
                    == Some(scalar_type)
                {
                    self.append(scalar_type);
                }
                return Some(());
            }
            self.ancestors.push(carrier);
            if let Some(fields) = declaration.shape.direct_fields() {
                for field in fields.iter().filter(|field| !field.relevance.is_erased()) {
                    self.path.push(DescriptorPathSegment::Field(field.id));
                    if let Some(child) = field.field_type.as_structural() {
                        self.visit(child)?;
                    } else if let Some(scalar_type) =
                        observation_type_indexed(self.type_index, self.structural_type, &self.path)
                    {
                        self.append(scalar_type);
                    }
                    self.path.pop();
                }
            }
            if let StructuralTypeShape::FixedArray { element, length } = declaration.shape {
                let length = length.literal()?;
                if length > self.remaining as u64 {
                    return None;
                }
                for index in 0..length {
                    self.path.push(DescriptorPathSegment::FixedIndex(index));
                    self.visit(element)?;
                    self.path.pop();
                }
            }
            self.ancestors.pop();
            Some(())
        }
    }

    let mut walk = Walk {
        type_index,
        root,
        structural_type,
        path: Vec::new(),
        ancestors: Vec::new(),
        snapshots: Vec::new(),
        remaining: 4096,
    };
    walk.visit(structural_type)?;
    Some(walk.snapshots)
}
