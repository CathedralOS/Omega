use super::{
    Operation, OperationKind, ProviderWriteEffect, StructuralAccess, StructuralTypeShape,
    TerminalMachine, TerminalModule,
};
use super::{owned_shared_byte_descriptor_shape, plain_owned_shape};
use crate::exactly_one::exactly_one;
use semantic_vocabulary::{PlaceId, ScalarType, StructuralTypeId};
use terminal_psi::{
    BoundaryContentGuarantee, BoundaryMachineDeclaration, BoundaryMachineResult, OperationResult,
    StructuralArgument, StructuralTypeDeclaration,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BoundaryCompletionResult {
    Unit,
    Scalar(ScalarType),
    Structural(StructuralTypeId),
}

pub fn boundary_call_preserves_descriptor_storage(
    module: &TerminalModule,
    machine: &TerminalMachine,
    operation: &Operation,
) -> bool {
    let OperationKind::BoundaryCall {
        boundary,
        structural_arguments,
        completion_receipts,
        ..
    } = &operation.kind
    else {
        return false;
    };
    let Some(declaration) =
        exactly_one(module.interfaces.boundary_machines.iter(), |declaration| {
            declaration.id == *boundary
        })
    else {
        return false;
    };
    if declaration.declaration.as_ref().is_some_and(|d| {
        matches!(
            d.execution,
            terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                language_core::sealed_intrinsics::ActivationOperation::Park
            )
        )
    }) {
        // A checked park moves the request and retains its shared anchor.
        // Neither the carrier's pointer nor the byte it names is rewritten.
        return checked_park_anchor(module, machine, operation, declaration).is_some();
    }
    let result = match &operation.result {
        OperationResult::Unit => BoundaryCompletionResult::Unit,
        OperationResult::Scalar(result) => BoundaryCompletionResult::Scalar(result.scalar_type),
        OperationResult::Structural(result) => {
            BoundaryCompletionResult::Structural(result.structural_type)
        }
    };
    boundary_completion_preserves_descriptor_storage(
        module.types.structural_types.iter(),
        declaration,
        result,
        !completion_receipts.is_empty(),
        structural_arguments,
        |place| machine.structural_place_type(place),
    )
}

/// Classify whether a `BoundaryCall` can mutate caller Omega storage.
///
/// Mirrors Stage 06's write log (`log.rs`):
/// - `CheckedBoundaryExecution::AccessView` (`view_from_profile`,
///   `view_mut_from_profile`, `view_resident_mut`) never mutates its
///   `toolchain::Extent` descriptor argument.
/// - Generated `AccessView` read accessors and general read-only boundaries
///   without native write reach mutate no caller storage.
/// - Generated `AccessView` write accessors mutate only external/resident
///   memory when their carrier originates from an `AccessView` provider
///   (resolved during replay in `write_frames.rs`); RAM views stay opaque.
pub fn boundary_call_write_effect(
    module: &TerminalModule,
    machine: &TerminalMachine,
    operation: &Operation,
) -> ProviderWriteEffect {
    use semantic_vocabulary::dependency_reach::UnsafeAtom::{
        BorrowMutabilityUpgrade, RawMemoryWrite,
    };

    let OperationKind::BoundaryCall {
        boundary,
        structural_arguments,
        completion_receipts,
        ..
    } = &operation.kind
    else {
        return ProviderWriteEffect::Opaque;
    };
    let Some(declaration) =
        exactly_one(module.interfaces.boundary_machines.iter(), |declaration| {
            declaration.id == *boundary
        })
    else {
        return ProviderWriteEffect::Opaque;
    };
    if !completion_receipts.is_empty()
        || !declaration.reference_outputs.is_empty()
        || declaration.structural_parameters.len() != structural_arguments.len()
    {
        return ProviderWriteEffect::Opaque;
    }
    let reach = declaration.published_service_ceiling.as_slice();
    if !reach.is_empty() {
        let has_native_write = [BorrowMutabilityUpgrade, RawMemoryWrite]
            .iter()
            .any(|atom| {
                module
                    .core_unsafe_service(*atom)
                    .ok()
                    .is_some_and(|row| reach.binary_search(&row.id).is_ok())
            });
        if has_native_write {
            return ProviderWriteEffect::Opaque;
        }
    }
    let types = &module.types.structural_types;
    let is_access_view_execution = declaration
        .declaration
        .as_ref()
        .is_some_and(|decl| decl.execution == terminal_psi::CheckedBoundaryExecution::AccessView);
    if is_access_view_execution {
        let preserves_all = structural_arguments
            .iter()
            .zip(&declaration.structural_parameters)
            .all(|(argument, parameter)| {
                if argument.access != parameter.access {
                    return false;
                }
                match argument.access {
                    StructuralAccess::SharedBorrow => true,
                    StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow => machine
                        .structural_place_type(argument.place)
                        .and_then(|root| {
                            crate::runtime_structural_path_tip(types.iter(), root, &argument.path)
                        })
                        .is_some_and(|tip| {
                            module.identities.text(tip.declaration_identity)
                                == Some("toolchain::Extent")
                        }),
                    StructuralAccess::Owned => machine
                        .structural_place_type(argument.place)
                        .and_then(|root| {
                            crate::runtime_structural_path_tip(types.iter(), root, &argument.path)
                        })
                        .is_some_and(|tip| plain_owned_shape(types.iter(), tip.id)),
                }
            });
        return if preserves_all {
            ProviderWriteEffect::None
        } else {
            ProviderWriteEffect::Opaque
        };
    }

    let mut matching_accessors = module.access.access_view_plans.iter().flat_map(|plan| {
        plan.fields.iter().flat_map(move |field| {
            field
                .operations
                .iter()
                .filter(move |op| op.boundary == *boundary)
                .map(move |op| (plan, op.kind))
        })
    });
    if let (Some((plan, kind)), None) = (matching_accessors.next(), matching_accessors.next()) {
        match kind {
            terminal_psi::TerminalAccessorKind::Read => {
                let shared_only = structural_arguments
                    .iter()
                    .zip(&declaration.structural_parameters)
                    .all(|(argument, parameter)| {
                        argument.access == StructuralAccess::SharedBorrow
                            && parameter.access == StructuralAccess::SharedBorrow
                    });
                if shared_only {
                    return ProviderWriteEffect::None;
                }
            }
            terminal_psi::TerminalAccessorKind::Write => {
                let value_arg_is_plain = match structural_arguments.as_slice() {
                    [_] => true,
                    [_, value] => {
                        value.access == StructuralAccess::Owned
                            && machine
                                .structural_place_type(value.place)
                                .and_then(|root| {
                                    crate::runtime_structural_path_tip(
                                        types.iter(),
                                        root,
                                        &value.path,
                                    )
                                })
                                .is_some_and(|tip| plain_owned_shape(types.iter(), tip.id))
                    }
                    _ => false,
                };
                if let (Some(argument), Some(parameter)) = (
                    structural_arguments.first(),
                    declaration.structural_parameters.first(),
                ) && argument.access == StructuralAccess::MutableBorrow
                    && parameter.access == StructuralAccess::MutableBorrow
                    && value_arg_is_plain
                    && matches!(declaration.result, BoundaryMachineResult::Unit)
                    && plain_owned_shape(types.iter(), plan.carrier)
                {
                    return ProviderWriteEffect::AccessViewWrite;
                }
            }
            _ => {}
        }
    }

    let is_plain_provider = declaration.declaration.as_ref().is_some_and(|decl| {
        decl.execution == terminal_psi::CheckedBoundaryExecution::Provider
            && !decl.source.published_may_suspend
            && !decl.source.published_may_block
    });
    let non_escaping_header = declaration.published_service_ceiling.is_empty()
        && declaration.fixed_service_reach.is_empty()
        && declaration.published_synchronous_entries.is_empty()
        && declaration.attachment.is_none()
        && !declaration.service_reach_is_installation_bound;
    let result_is_plain = match (&declaration.result, &operation.result) {
        (BoundaryMachineResult::Unit, OperationResult::Unit) => true,
        (BoundaryMachineResult::Scalar(expected), OperationResult::Scalar(actual)) => {
            expected.scalar_type == actual.scalar_type
        }
        (BoundaryMachineResult::Structural(expected), OperationResult::Structural(actual)) => {
            expected.structural_type == actual.structural_type
                && plain_owned_shape(types.iter(), actual.structural_type)
        }
        _ => false,
    };
    let inputs_read_only = is_plain_provider
        && non_escaping_header
        && result_is_plain
        && !declaration
            .content_guarantees
            .iter()
            .any(|guarantee| matches!(guarantee, BoundaryContentGuarantee::RetainedBorrow(_)))
        && structural_arguments
            .iter()
            .zip(&declaration.structural_parameters)
            .all(|(argument, parameter)| {
                argument.access == StructuralAccess::SharedBorrow
                    && parameter.access == StructuralAccess::SharedBorrow
            });
    if inputs_read_only {
        ProviderWriteEffect::None
    } else {
        ProviderWriteEffect::Opaque
    }
}

pub(super) fn checked_park_anchor(
    module: &TerminalModule,
    machine: &TerminalMachine,
    operation: &Operation,
    boundary: &BoundaryMachineDeclaration,
) -> Option<crate::calls::owned_activation::ParkShape> {
    let OperationKind::BoundaryCall {
        boundary: selected,
        structural_arguments,
        completion_receipts,
        ..
    } = &operation.kind
    else {
        return None;
    };
    let [actual] = structural_arguments.as_slice() else {
        return None;
    };
    let [formal] = boundary.structural_parameters.as_slice() else {
        return None;
    };
    if *selected != boundary.id
        || actual.access != StructuralAccess::Owned
        // Elaboration records consumption of the request's one root claim.
        // The ownership checker verifies its identity. It is not a write to
        // either the held reference or the slot to which it points.
        || !(completion_receipts.is_empty() || matches!(completion_receipts.as_slice(),
            [receipt] if receipt.argument_index == 0 && receipt.path.is_empty()))
        || !matches!(
            boundary.declaration.as_ref()?.execution,
            terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                language_core::sealed_intrinsics::ActivationOperation::Park
            )
        )
    {
        return None;
    }
    let shape = crate::calls::owned_activation::park_shape(module, boundary).ok()?;
    let ty = crate::runtime_structural_path_tip(
        module.types.structural_types.iter(),
        machine.structural_place_type(actual.place)?,
        &actual.path,
    )?;
    (ty.id == formal.structural_type).then_some(shape)
}

pub fn boundary_completion_preserves_descriptor_storage<'types>(
    types: impl Iterator<Item = &'types StructuralTypeDeclaration> + Clone,
    declaration: &BoundaryMachineDeclaration,
    result: BoundaryCompletionResult,
    has_completion_receipts: bool,
    arguments: &[StructuralArgument],
    place_type: impl Fn(PlaceId) -> Option<StructuralTypeId>,
) -> bool {
    if has_completion_receipts
        || declaration.structural_parameters.len() != arguments.len()
        || declaration
            .content_guarantees
            .iter()
            .any(|guarantee| matches!(guarantee, BoundaryContentGuarantee::RetainedBorrow(_)))
        || !match (&declaration.result, result) {
            (BoundaryMachineResult::Unit, BoundaryCompletionResult::Unit) => true,
            (BoundaryMachineResult::Scalar(expected), BoundaryCompletionResult::Scalar(actual)) => {
                expected.scalar_type == actual
            }
            (
                BoundaryMachineResult::Structural(expected),
                BoundaryCompletionResult::Structural(actual),
            ) => {
                expected.structural_type == actual
                    && (plain_owned_shape(types.clone(), actual)
                        || (declaration.result_lifetimes.is_some()
                            && owned_shared_byte_descriptor_shape(types.clone(), actual)))
            }
            _ => false,
        }
    {
        return false;
    }
    arguments
        .iter()
        .zip(&declaration.structural_parameters)
        .all(|(argument, parameter)| {
            if argument.access != parameter.access {
                return false;
            }
            if argument.access == StructuralAccess::SharedBorrow {
                return true;
            }
            let Some(root) = place_type(argument.place) else {
                return false;
            };
            let Some(selected) =
                crate::runtime_structural_path_tip(types.clone(), root, &argument.path)
            else {
                return false;
            };
            if argument.access == StructuralAccess::Owned {
                // A moved immutable descriptor aggregate carries its
                // loans into the declared result frontier. With no
                // retained-borrow outcome, moving its carrier does not
                // make those loans escape beyond the result's use.
                return declaration.result_lifetimes.is_some()
                    && owned_shared_byte_descriptor_shape(types.clone(), selected.id);
            }
            if argument.path.is_empty() {
                match &selected.shape {
                    StructuralTypeShape::ByteSequence(carrier) if carrier.is_borrowed() => {
                        return true;
                    }
                    StructuralTypeShape::ElementView { element, .. } => {
                        return plain_owned_shape(types.clone(), *element);
                    }
                    _ => {}
                }
            }
            plain_owned_shape(types.clone(), selected.id)
        })
}
