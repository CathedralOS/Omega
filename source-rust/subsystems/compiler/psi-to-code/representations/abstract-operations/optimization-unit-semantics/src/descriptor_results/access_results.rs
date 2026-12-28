// Summarizes and reconciles access-reference result slots from descriptor origins into captured backings or incoming arguments.

use abstract_operations::AbstractOperation;
use semantic_vocabulary::{MachineId, OperationId, StructuralTypeId};
use terminal_psi::{
    StructuralArgument, StructuralParameterDeclaration, StructuralPathSegment, StructuralTypeShape,
};
use terminal_semantics::borrowed_storage::Projection;
use terminal_semantics::descriptor_lifetimes::descriptor_path;
use terminal_semantics::descriptor_results::{DescriptorResultSlot, DescriptorStoredOrigin};

#[derive(Debug, PartialEq, Eq)]
pub enum Source {
    Captured(abstract_operations::AccessReferenceBacking),
    Incoming(StructuralArgument),
}

#[derive(Debug, PartialEq, Eq)]
pub struct ResultSlot {
    pub path: Vec<StructuralPathSegment>,
    pub sources: Vec<Option<Source>>, // `None` marks an unresolved or invalid origin so `derive` fails closed instead of ignoring it.
}

pub fn summarize<'operation>(
    types: &abstract_operations::StructuralTypeCatalog,
    boundaries: &[terminal_psi::BoundaryMachineDeclaration],
    parameters: &[StructuralParameterDeclaration],
    result_type: StructuralTypeId,
    slots: &[DescriptorResultSlot],
    formation: impl Fn(MachineId, OperationId) -> Option<&'operation AbstractOperation>,
) -> Option<Vec<ResultSlot>> {
    let type_index =
        terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(types.as_slice());
    slots
        .iter()
        .map(|slot| {
            let path = descriptor_path(types, result_type, &slot.path)?;
            let StructuralTypeShape::Reference { referent, access } =
                terminal_semantics::runtime_structural_path_tip(&type_index, result_type, &path)?
                    .shape
            else {
                return None;
            };
            let sources = slot
                .origins
                .iter()
                .map(|origin| match origin {
                    DescriptorStoredOrigin::AccessFormation {
                        machine,
                        operation,
                        place,
                        carrier,
                        projection,
                    } => {
                        if projection != &Projection::new(&[]) || *carrier != referent {
                            return None;
                        }
                        let formation = formation(*machine, *operation)?;
                        if let AbstractOperation::BoundaryCall {
                            psi_operation,
                            boundary,
                            result: abstract_operations::AbstractBoundaryResult::Structural(result),
                            ..
                        } = formation
                        {
                            let declaration =
                                terminal_psi::find_boundary_machine(boundaries, *boundary)?;
                            let (_, backing) = crate::access_references::borrowed_view_formation(
                                types,
                                declaration,
                                result,
                            )?;
                            if psi_operation != operation
                                || result.place != *place
                                || backing.carrier() != *carrier
                            {
                                return None;
                            }
                            return Some(Some(Source::Captured(backing)));
                        }
                        let AbstractOperation::EstablishAccessReference {
                            psi_operation,
                            result,
                            correspondence,
                            ..
                        } = formation
                        else {
                            return None;
                        };
                        if psi_operation != operation
                            || result.place != *place
                            || correspondence.carrier() != *carrier
                            || !terminal_psi::find_structural_type(types, result.structural_type)
                                .is_some_and(|declaration| {
                                    matches!(declaration.shape,
                                StructuralTypeShape::Reference { referent, .. }
                                    if referent == *carrier)
                                })
                        {
                            return None;
                        }
                        Some(Some(Source::Captured(correspondence.clone())))
                    }
                    DescriptorStoredOrigin::Parameter {
                        position,
                        projection,
                    } => {
                        if projection != &Projection::new(&[]) {
                            return None;
                        }
                        let parameter = parameters.get(*position)?;
                        if parameter.structural_type != referent || !access.admits(parameter.access)
                        {
                            return None;
                        }
                        Some(Some(Source::Incoming(StructuralArgument {
                            place: parameter.place,
                            path: terminal_psi::ThinList::new(),
                            access,
                        })))
                    }
                    DescriptorStoredOrigin::IncomingSlot { position, path } => {
                        let parameter = parameters.get(*position)?;
                        let mut path = descriptor_path(types, parameter.structural_type, path)?;
                        let StructuralTypeShape::Reference {
                            referent: incoming,
                            access: ceiling,
                        } = terminal_semantics::runtime_structural_path_tip(
                            &type_index,
                            parameter.structural_type,
                            &path,
                        )?
                        .shape
                        else {
                            return None;
                        };
                        if incoming != referent || !access.admits(ceiling) {
                            return None;
                        }
                        path.push(StructuralPathSegment::Referent);
                        Some(Some(Source::Incoming(StructuralArgument {
                            place: parameter.place,
                            path: path.into(),
                            access,
                        })))
                    }
                    DescriptorStoredOrigin::Empty => Some(None),
                    DescriptorStoredOrigin::Invocation { .. }
                    | DescriptorStoredOrigin::Provider(_)
                    | DescriptorStoredOrigin::NativeAddress { .. }
                    | DescriptorStoredOrigin::IncomingContents { .. }
                    | DescriptorStoredOrigin::ProducedContents(_)
                    | DescriptorStoredOrigin::OwnerBacking(_)
                    | DescriptorStoredOrigin::Literal { .. }
                    | DescriptorStoredOrigin::Carried { .. } => None,
                })
                // Drop `Empty` origins (`Some(None)`) because they contribute no backing,
                // but preserve unrecognized/malformed origins (`None`) as `Some(None)` so
                // `derive` sees an incomplete slot and refuses to guess.
                .filter_map(|source| match source {
                    Some(None) => None,
                    Some(Some(source)) => Some(Some(source)),
                    None => Some(None),
                })
                .collect();
            Some(ResultSlot { path, sources })
        })
        .collect()
}

pub fn resolve<Interpretation: PartialEq>(
    slots: &[ResultSlot],
    path: &[StructuralPathSegment],
    incoming: impl Fn(&StructuralArgument) -> Option<Interpretation>,
    captured: impl Fn(&abstract_operations::AccessReferenceBacking) -> Interpretation,
) -> Option<Result<Interpretation, ConflictingInterpretations>> {
    let mut matching = slots.iter().filter(|slot| slot.path == path);
    let slot = matching.next()?;
    if matching.next().is_some() {
        return Some(Err(ConflictingInterpretations));
    }
    derive(slot.sources.iter().map(|source| match source {
        Some(Source::Captured(correspondence)) => Some(captured(correspondence)),
        Some(Source::Incoming(source)) => incoming(source),
        None => None,
    }))
}

#[derive(Debug, PartialEq, Eq)]
pub struct ConflictingInterpretations;

fn derive<Interpretation: PartialEq>(
    alternatives: impl IntoIterator<Item = Option<Interpretation>>,
) -> Option<Result<Interpretation, ConflictingInterpretations>> {
    let mut selected = None;
    let mut incomplete = false;
    for candidate in alternatives {
        let Some(candidate) = candidate else {
            incomplete = true;
            continue;
        };
        if selected
            .as_ref()
            .is_some_and(|selected| selected != &candidate)
        {
            return Some(Err(ConflictingInterpretations));
        }
        selected = Some(candidate);
    }
    if incomplete { None } else { selected.map(Ok) }
}

pub fn agree<Interpretation: PartialEq>(
    alternatives: impl IntoIterator<Item = Option<Interpretation>>,
) -> Option<Interpretation> {
    let mut selected = None;
    for candidate in alternatives {
        let candidate = candidate?;
        if selected
            .as_ref()
            .is_some_and(|selected| selected != &candidate)
        {
            return None;
        }
        selected = Some(candidate);
    }
    selected
}

// Fail closed whenever the private derivation found conflicting interpretations
// or disagrees with the public contract.
pub fn reconcile<Interpretation: PartialEq>(
    public: Option<Interpretation>,
    private: Option<Result<Interpretation, ConflictingInterpretations>>,
) -> Option<Interpretation> {
    match (public, private) {
        (_, Some(Err(ConflictingInterpretations))) => None,
        (Some(public), Some(Ok(private))) => (public == private).then_some(private),
        (Some(interpretation), None) | (None, Some(Ok(interpretation))) => Some(interpretation),
        (None, None) => None,
    }
}
