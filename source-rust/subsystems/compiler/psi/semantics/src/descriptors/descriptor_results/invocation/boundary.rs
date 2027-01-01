// Support for descriptor_results::invocation: classifies boundary-call write effects, descriptor-storage preservation, and unique checked provider bodies.

use super::{
    Operation, OperationKind, ProviderWriteEffect, StructuralAccess, StructuralTypeShape,
    TerminalMachine, TerminalModule,
};
use super::{owned_shared_byte_descriptor_shape, plain_owned_shape};
use semantic_vocabulary::{PlaceId, ScalarType, StructuralTypeId};
use terminal_psi::{
    BoundaryContentGuarantee, BoundaryMachineDeclaration, BoundaryMachineResult, OperationResult,
    StructuralArgument,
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
    let Some(declaration) = module.boundary_machine(*boundary) else {
        return false;
    };
    if declaration
        .declaration
        .as_ref()
        .is_some_and(|checked_declaration| {
            matches!(
                checked_declaration.execution,
                terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                    language_core::sealed_intrinsics::ActivationOperation::Park
                        | language_core::sealed_intrinsics::ActivationOperation::ParkShared
                )
            )
        })
    {
        // A checked park moves the request and retains its shared anchor.
        // Neither the carrier's pointer nor the byte it names is rewritten.
        return checked_park_anchor(module, machine, operation, declaration).is_some();
    }
    if declaration
        .declaration
        .as_ref()
        .is_some_and(|checked_declaration| {
            matches!(
                checked_declaration.execution,
                terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                    language_core::sealed_intrinsics::ActivationOperation::LeaseGet
                        | language_core::sealed_intrinsics::ActivationOperation::LeaseGetMutable
                )
            )
        })
    {
        // Reading the published payload reference from a SuspensionLease never
        // mutates the lease handle or its retained backing descriptor.
        return true;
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

pub(crate) fn boundary_call_preserves_descriptor_storage_indexed(
    module: &TerminalModule,
    types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
    check_completion_receipts: bool,
    place_type: impl Fn(PlaceId) -> Option<StructuralTypeId>,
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
    let Some(declaration) = module.boundary_machine(*boundary) else {
        return false;
    };
    if declaration
        .declaration
        .as_ref()
        .is_some_and(|checked_declaration| {
            matches!(
                checked_declaration.execution,
                terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                    language_core::sealed_intrinsics::ActivationOperation::Park
                        | language_core::sealed_intrinsics::ActivationOperation::ParkShared
                )
            )
        })
    {
        return checked_park_anchor(module, machine, operation, declaration).is_some();
    }
    if declaration
        .declaration
        .as_ref()
        .is_some_and(|checked_declaration| {
            matches!(
                checked_declaration.execution,
                terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                    language_core::sealed_intrinsics::ActivationOperation::LeaseGet
                        | language_core::sealed_intrinsics::ActivationOperation::LeaseGetMutable
                )
            )
        })
    {
        return true;
    }
    let result = match &operation.result {
        OperationResult::Unit => BoundaryCompletionResult::Unit,
        OperationResult::Scalar(result) => BoundaryCompletionResult::Scalar(result.scalar_type),
        OperationResult::Structural(result) => {
            BoundaryCompletionResult::Structural(result.structural_type)
        }
    };
    boundary_completion_preserves_descriptor_storage(
        types,
        declaration,
        result,
        check_completion_receipts && !completion_receipts.is_empty(),
        structural_arguments,
        place_type,
    )
}

/// Classify whether a `BoundaryCall` can mutate caller Omega storage.
///
/// Mirrors Stage 06's write log (`log.rs`):
/// - `CheckedBoundaryExecution::AccessView` (`view_from_profile`,
///   `view_mut_from_profile`, `view_resident_mut`) never mutates its
///   `toolchain::BackedRange` descriptor argument.
/// - Generated `AccessView` read accessors and general read-only boundaries
///   without native write reach mutate no caller storage.
/// - Generated `AccessView` write accessors mutate only external/resident
///   memory when their carrier originates from an `AccessView` provider
///   (resolved during dataflow analysis in `write_frames.rs`); RAM views stay opaque.
pub fn boundary_call_write_effect(
    module: &TerminalModule,
    machine: &TerminalMachine,
    operation: &Operation,
) -> ProviderWriteEffect {
    boundary_call_write_effect_for_row(module, machine, operation, true)
}

/// Same classification as [`boundary_call_write_effect`], but allows
/// `RowPurpose::WriteFrame` to pass `allow_checked_provider = false`.
///
/// Stage 05 (`publish_write_frames`) and Stage 06 (`validate_write_frames`)
/// derive and check `published_writes` before `external_providers::publish`
/// and `static_contracts::publish` populate `module.interfaces.external_providers`
/// and `module.interfaces.provider_candidates`. Skipping `selected_checked_provider_body`
/// for write-frame rows keeps wire-decode `validate_write_frames` identical to
/// Stage 05/06 while `RowPurpose::Analysis(_)` retains `CheckedProvider` for
/// post-discharge descriptor dataflow.
pub(crate) fn boundary_call_write_effect_for_row(
    module: &TerminalModule,
    machine: &TerminalMachine,
    operation: &Operation,
    allow_checked_provider: bool,
) -> ProviderWriteEffect {
    let types = crate::descriptors::descriptor_lifetimes::StructuralTypeIndex::new(
        &module.types.structural_types,
    );
    let unsafe_write_services = crate::module_analyses::resolve_unsafe_write_services(module);
    boundary_call_write_effect_for_row_indexed(
        module,
        &types,
        unsafe_write_services,
        machine,
        operation,
        allow_checked_provider,
        |place| machine.structural_place_type(place),
    )
}

pub(crate) fn boundary_call_write_effect_for_row_indexed(
    module: &TerminalModule,
    types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    unsafe_write_services: [Option<semantic_vocabulary::ServiceId>; 2],
    machine: &TerminalMachine,
    operation: &Operation,
    allow_checked_provider: bool,
    place_type: impl Fn(PlaceId) -> Option<StructuralTypeId>,
) -> ProviderWriteEffect {
    boundary_call_write_effect_for_row_indexed_with_providers(
        module,
        types,
        unsafe_write_services,
        None,
        machine,
        operation,
        allow_checked_provider,
        place_type,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn boundary_call_write_effect_for_row_indexed_with_providers(
    module: &TerminalModule,
    types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    unsafe_write_services: [Option<semantic_vocabulary::ServiceId>; 2],
    boundary_providers: Option<&crate::module_analyses::BoundaryProviderIndex>,
    machine: &TerminalMachine,
    operation: &Operation,
    allow_checked_provider: bool,
    place_type: impl Fn(PlaceId) -> Option<StructuralTypeId>,
) -> ProviderWriteEffect {
    let OperationKind::BoundaryCall {
        boundary,
        structural_arguments,
        completion_receipts,
        ..
    } = &operation.kind
    else {
        return ProviderWriteEffect::Opaque;
    };
    let Some(declaration) = module.boundary_machine(*boundary) else {
        return ProviderWriteEffect::Opaque;
    };
    if !declaration.reference_outputs.is_empty()
        || declaration.structural_parameters.len() != structural_arguments.len()
    {
        return ProviderWriteEffect::Opaque;
    }
    // Pure compiler-supplied custody transitions (`retire_empty`, `split`,
    // `merge`, `adopt_zeroed`, `retire_plain`) carry erased content-transfer
    // receipts after Stage 05 claim publication. They consume only owned
    // residents/each custody, have no service reach, and perform no caller-storage writes.
    let is_pure_core_custody = declaration.declaration.as_ref().is_some_and(|decl| {
        use language_core::sealed_intrinsics::CoreResidentOperation;
        matches!(
            decl.execution,
            terminal_psi::CheckedBoundaryExecution::CoreEach(_)
                | terminal_psi::CheckedBoundaryExecution::CoreResident(
                    CoreResidentOperation::Initialize
                        | CoreResidentOperation::InitializePinned
                        | CoreResidentOperation::MoveOut
                        | CoreResidentOperation::DestroyTake
                        | CoreResidentOperation::StackBackingClose
                        | CoreResidentOperation::AdoptZeroed
                        | CoreResidentOperation::ZeroInitialize
                        | CoreResidentOperation::RetirePlain
                        | CoreResidentOperation::Relocate
                )
        )
    });
    if is_pure_core_custody
        && declaration.published_service_ceiling.is_empty()
        && structural_arguments
            .iter()
            .zip(&declaration.structural_parameters)
            .all(|(argument, parameter)| {
                argument.access == parameter.access
                    && matches!(
                        argument.access,
                        StructuralAccess::Owned | StructuralAccess::SharedBorrow
                    )
            })
    {
        return ProviderWriteEffect::None;
    }
    // The sealed begin step observes Pending and constructs a fresh permit.
    // It neither writes the caller's storage nor invokes the selected
    // controller. The separate controller call keeps its own write frame.
    if declaration.declaration.as_ref().is_some_and(|checked| {
        matches!(
            checked.execution,
            terminal_psi::CheckedBoundaryExecution::StaticInterruptBeginCompletion
        )
    }) && has_closed_service_reach(declaration)
        && !declaration.service_reach_is_installation_bound
        && completion_receipts.is_empty()
        && declaration.scalar_parameters.is_empty()
        && matches!(structural_arguments.as_slice(), [actual] if actual.access == StructuralAccess::SharedBorrow)
        && declaration.structural_parameters[0].access == StructuralAccess::SharedBorrow
        && matches!((&declaration.result, &operation.result),
            (BoundaryMachineResult::Structural(expected), OperationResult::Structural(actual))
            if actual.structural_type == expected.structural_type
                && actual.multiplicity == terminal_psi::StructuralMultiplicity::Linear)
    {
        return ProviderWriteEffect::None;
    }
    // Generated `AccessView` field accessors (`read`, `write`, `swap`, `take`)
    // may carry erased completion receipts transferring an owned linear field
    // value (`argument_index == 1`) into external/resident storage. Check them
    // before the general `!completion_receipts.is_empty()` cutoff while keeping
    // service-reach and plain-carrier checks intact.
    if !module.access.access_view_plans.is_empty() {
        let matched_accessor = match boundary_providers {
            Some(index) => index
                .unique_access_view_accessor(*boundary)
                .map(|(plan_index, kind)| (&module.access.access_view_plans[plan_index], kind)),
            None => {
                let mut matching_accessors =
                    module.access.access_view_plans.iter().flat_map(|plan| {
                        plan.fields.iter().flat_map(move |field| {
                            field
                                .operations
                                .iter()
                                .filter(move |entry| entry.boundary == *boundary)
                                .map(move |entry| (plan, entry.kind))
                        })
                    });
                match (matching_accessors.next(), matching_accessors.next()) {
                    (Some(entry), None) => Some(entry),
                    _ => None,
                }
            }
        };
        if let Some((plan, kind)) = matched_accessor
            && declaration.published_service_ceiling.is_empty()
        {
            match kind {
                terminal_psi::TerminalAccessorKind::Read => {
                    let shared_only = completion_receipts.is_empty()
                        && structural_arguments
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
                terminal_psi::TerminalAccessorKind::Write
                | terminal_psi::TerminalAccessorKind::Swap
                | terminal_psi::TerminalAccessorKind::Take => {
                    let receipts_ok = match kind {
                        terminal_psi::TerminalAccessorKind::Take => completion_receipts.is_empty(),
                        terminal_psi::TerminalAccessorKind::Write
                        | terminal_psi::TerminalAccessorKind::Swap => completion_receipts
                            .iter()
                            .all(|receipt| receipt.argument_index == 1 && receipt.path.is_empty()),
                        terminal_psi::TerminalAccessorKind::Read => false,
                    };
                    let value_arg_is_plain = match structural_arguments.as_slice() {
                        [_] => true,
                        [_, value] => {
                            value.access == StructuralAccess::Owned
                                && place_type(value.place)
                                    .and_then(|root| {
                                        crate::runtime_structural_path_tip(types, root, &value.path)
                                    })
                                    .is_some_and(|tip| {
                                        super::plain_owned_shape_indexed(types, tip.id)
                                    })
                        }
                        _ => false,
                    };
                    if receipts_ok
                        && let (Some(argument), Some(parameter)) = (
                            structural_arguments.first(),
                            declaration.structural_parameters.first(),
                        )
                        && argument.access == StructuralAccess::MutableBorrow
                        && parameter.access == StructuralAccess::MutableBorrow
                        && value_arg_is_plain
                        && match &declaration.result {
                            BoundaryMachineResult::Unit => {
                                kind == terminal_psi::TerminalAccessorKind::Write
                            }
                            BoundaryMachineResult::Scalar(_) => {
                                kind != terminal_psi::TerminalAccessorKind::Write
                            }
                            BoundaryMachineResult::Structural(result) => {
                                kind != terminal_psi::TerminalAccessorKind::Write
                                    && super::plain_owned_shape_indexed(
                                        types,
                                        result.structural_type,
                                    )
                            }
                        }
                        && super::plain_owned_shape_indexed(types, plan.carrier)
                    {
                        return ProviderWriteEffect::AccessViewWrite;
                    }
                }
            }
        }
    }
    if declaration.declaration.as_ref().is_some_and(|decl| {
        matches!(
            decl.execution,
            terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                language_core::sealed_intrinsics::ActivationOperation::Park
                    | language_core::sealed_intrinsics::ActivationOperation::ParkShared
            )
        )
    }) && checked_park_anchor(module, machine, operation, declaration).is_some()
    {
        return ProviderWriteEffect::None;
    }
    if !completion_receipts.is_empty() {
        // A receipt accounts for consumed custody. For a closed call taking
        // only owned arguments, use the selected body's actual write effects
        // once provider selection is available. Frame publication and its
        // independent validation must still use the pre-selection ceiling.
        if allow_checked_provider
            && has_closed_service_reach(declaration)
            && !declaration.service_reach_is_installation_bound
            && !structural_arguments.is_empty()
            && structural_arguments
                .iter()
                .zip(&declaration.structural_parameters)
                .all(|(actual, formal)| {
                    actual.access == StructuralAccess::Owned
                        && formal.access == StructuralAccess::Owned
                })
            && let Some(callee) = match boundary_providers {
                Some(index) => index.checked_provider_body(declaration.id),
                None => selected_checked_provider_body(module, declaration),
            }
        {
            return ProviderWriteEffect::CheckedProvider(callee);
        }
        return ProviderWriteEffect::Opaque;
    }
    let reach = declaration.published_service_ceiling.as_slice();
    if !reach.is_empty()
        && unsafe_write_services
            .into_iter()
            .flatten()
            .any(|service_id| reach.binary_search(&service_id).is_ok())
    {
        return ProviderWriteEffect::Opaque;
    }
    if declaration.declaration.as_ref().is_some_and(|decl| {
        matches!(
            decl.execution,
            terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                language_core::sealed_intrinsics::ActivationOperation::LeaseGet
                    | language_core::sealed_intrinsics::ActivationOperation::LeaseGetMutable
            ) | terminal_psi::CheckedBoundaryExecution::CoreResident(
                language_core::sealed_intrinsics::CoreResidentOperation::BorrowShared
                    | language_core::sealed_intrinsics::CoreResidentOperation::BorrowMut
                    | language_core::sealed_intrinsics::CoreResidentOperation::BorrowPinnedMut
                    | language_core::sealed_intrinsics::CoreResidentOperation::PinnedAsRef
                    | language_core::sealed_intrinsics::CoreResidentOperation::BorrowSlice
                    | language_core::sealed_intrinsics::CoreResidentOperation::BorrowSliceMut
                    | language_core::sealed_intrinsics::CoreResidentOperation::AdoptZeroed
                    | language_core::sealed_intrinsics::CoreResidentOperation::RetirePlain
            ) | terminal_psi::CheckedBoundaryExecution::CoreResidentPinnedFieldMut { .. }
                | terminal_psi::CheckedBoundaryExecution::CoreEach(
                    language_core::sealed_intrinsics::CoreEachOperation::BorrowOne
                        | language_core::sealed_intrinsics::CoreEachOperation::BorrowOneMut
                        | language_core::sealed_intrinsics::CoreEachOperation::SparseBorrowOne
                        | language_core::sealed_intrinsics::CoreEachOperation::SparseBorrowOneMut,
                )
        )
    }) {
        return ProviderWriteEffect::None;
    }
    let is_access_view_execution = declaration.declaration.as_ref().is_some_and(|decl| {
        matches!(
            decl.execution,
            terminal_psi::CheckedBoundaryExecution::AccessView
        )
    });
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
                    StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow => {
                        place_type(argument.place)
                            .and_then(|root| {
                                crate::runtime_structural_path_tip(types, root, &argument.path)
                            })
                            .is_some_and(|tip| {
                                let ident = module.identities.text(tip.declaration_identity);
                                matches!(ident, Some("toolchain::BackedRange"))
                            })
                    }
                    StructuralAccess::Owned => place_type(argument.place)
                        .and_then(|root| {
                            crate::runtime_structural_path_tip(types, root, &argument.path)
                        })
                        .is_some_and(|tip| super::plain_owned_shape_indexed(types, tip.id)),
                }
            });
        return if preserves_all {
            ProviderWriteEffect::None
        } else {
            ProviderWriteEffect::Opaque
        };
    }

    // Waiting on a copied integer hands the provider no caller storage.
    // The published service and synchronous-entry ceilings are checked below.
    let numeric = |scalar| {
        matches!(scalar, semantic_vocabulary::ScalarType::Integer(integer)
        if !integer.is_address())
    };
    let waits_without_storage = structural_arguments.is_empty()
        && declaration.scalar_parameters.iter().copied().all(numeric)
        && match &declaration.result {
            terminal_psi::BoundaryMachineResult::Unit => true,
            terminal_psi::BoundaryMachineResult::Scalar(result) => numeric(result.scalar_type),
            _ => false,
        };
    let is_plain_provider = declaration.declaration.as_ref().is_some_and(|decl| {
        matches!(
            decl.execution,
            terminal_psi::CheckedBoundaryExecution::Provider
                | terminal_psi::CheckedBoundaryExecution::NumericPrimitive
                | terminal_psi::CheckedBoundaryExecution::LayoutTargetFacts
        ) && !decl.source.published_may_suspend
            && (!decl.source.published_may_block || waits_without_storage)
    });
    let inputs_read_only = is_plain_provider
        && has_closed_service_reach(declaration)
        && !declaration.service_reach_is_installation_bound
        && !declaration
            .content_guarantees
            .iter()
            .any(|guarantee| matches!(guarantee, BoundaryContentGuarantee::RetainedBorrow(_)))
        && match (&declaration.result, &operation.result) {
            (BoundaryMachineResult::Unit, OperationResult::Unit) => true,
            (BoundaryMachineResult::Scalar(expected), OperationResult::Scalar(actual)) => {
                expected.scalar_type == actual.scalar_type
            }
            (BoundaryMachineResult::Structural(expected), OperationResult::Structural(actual)) => {
                expected.structural_type == actual.structural_type
                    && super::plain_owned_shape_indexed(types, actual.structural_type)
            }
            _ => false,
        }
        && structural_arguments
            .iter()
            .zip(&declaration.structural_parameters)
            .all(
                |(argument, parameter)| match (argument.access, parameter.access) {
                    (StructuralAccess::SharedBorrow, StructuralAccess::SharedBorrow) => true,
                    (StructuralAccess::Owned, StructuralAccess::Owned) => {
                        place_type(argument.place)
                            .and_then(|root| {
                                crate::runtime_structural_path_tip(types, root, &argument.path)
                            })
                            .is_some_and(|tip| super::plain_owned_shape_indexed(types, tip.id))
                    }
                    _ => false,
                },
            );
    if inputs_read_only {
        ProviderWriteEffect::None
    } else if allow_checked_provider
        && let Some(callee) = match boundary_providers {
            Some(index) => index.checked_provider_body(declaration.id),
            None => selected_checked_provider_body(module, declaration),
        }
    {
        ProviderWriteEffect::CheckedProvider(callee)
    } else {
        ProviderWriteEffect::Opaque
    }
}

/// The boundary declares no service reach, synchronous entries, or attachment.
pub(super) fn has_closed_service_reach(declaration: &BoundaryMachineDeclaration) -> bool {
    declaration.published_service_ceiling.is_empty()
        && declaration.fixed_service_reach.is_empty()
        && declaration.published_synchronous_entries.is_empty()
        && declaration.attachment.is_none()
}

/// If `module.interfaces.provider_selections` uniquely binds `declaration`
/// across all targets in `module` to a single checked Omega provider machine in
/// `module.machines` (with no competing external provider and exact signature
/// agreement), return that machine's ID for write-frame inference.
pub fn selected_checked_provider_body(
    module: &TerminalModule,
    declaration: &BoundaryMachineDeclaration,
) -> Option<semantic_vocabulary::MachineId> {
    let mut chosen = None;
    selected_provider_choices(module, declaration, |_, identity, provider| {
        let key = (identity, provider);
        match chosen {
            Some(previous) if previous != key => None,
            _ => {
                chosen = Some(key);
                Some(())
            }
        }
    })?;
    let (identity, provider) = chosen?;
    checked_candidate_body(module, declaration, identity, provider)
}

/// An access check can judge each installed implementation independently.
/// Memory summaries that require a single callee still go through
/// `selected_checked_provider_body`.
pub fn selected_checked_provider_bodies(
    module: &TerminalModule,
    declaration: &BoundaryMachineDeclaration,
) -> Option<Vec<semantic_vocabulary::MachineId>> {
    checked_provider_bodies(module, declaration).filter(|bodies| !bodies.is_empty())
}

/// An empty set means there is no installation for this requirement. Source
/// operand checks can still use its public contract. It supplies no callee
/// for effect inference and no evidence that a target can execute the call.
pub(crate) fn checked_provider_bodies(
    module: &TerminalModule,
    declaration: &BoundaryMachineDeclaration,
) -> Option<Vec<semantic_vocabulary::MachineId>> {
    let mut installations: Vec<(&str, _)> = Vec::new();
    selected_provider_choices(module, declaration, |target, identity, provider| {
        let key = (identity, provider);
        if let Some(&(last_target, last_key)) = installations.last() {
            if target > last_target {
                installations.push((target, key));
                return Some(());
            }
            if target == last_target {
                return (last_key == key).then_some(());
            }
        } else {
            installations.push((target, key));
            return Some(());
        }
        match installations.binary_search_by_key(&target, |&(existing_target, _)| existing_target) {
            Ok(entry_index) if installations[entry_index].1 != key => None,
            Ok(_) => Some(()),
            Err(entry_index) => {
                installations.insert(entry_index, (target, key));
                Some(())
            }
        }
    })?;
    let mut providers: Vec<_> = installations.into_iter().map(|(_, key)| key).collect();
    if providers.len() > 1 && !providers.windows(2).all(|pair| pair[0] < pair[1]) {
        if !providers.is_sorted() {
            providers.sort_unstable();
        }
        providers.dedup();
    }
    let mut bodies = Vec::with_capacity(providers.len());
    for (identity, provider) in providers {
        bodies.push(checked_candidate_body(
            module,
            declaration,
            identity,
            provider,
        )?);
    }
    if bodies.len() > 1 && !bodies.windows(2).all(|pair| pair[0] < pair[1]) {
        if !bodies.is_sorted() {
            bodies.sort_unstable();
        }
        bodies.dedup();
    }
    Some(bodies)
}

fn selected_provider_choices<'a>(
    module: &'a TerminalModule,
    declaration: &BoundaryMachineDeclaration,
    mut visit: impl FnMut(
        &'a str,
        terminal_psi::TerminalIdentityIndex,
        terminal_psi::TerminalIdentityIndex,
    ) -> Option<()>,
) -> Option<()> {
    if !declaration
        .declaration
        .as_ref()
        .is_some_and(|decl| decl.execution == terminal_psi::CheckedBoundaryExecution::Provider)
    {
        return None;
    }
    if module
        .interfaces
        .external_providers
        .iter()
        .any(|ext| ext.requirement_identity == declaration.identity)
    {
        return None;
    }
    let service_id = declaration.owning_service?;
    let service_identity = module
        .interfaces
        .services
        .iter()
        .find(|service| service.id == service_id)?
        .identity;
    let service_text = module.identities.text(service_identity)?;
    let mut matched = false;
    let mut complete = true;
    for choice in &module.interfaces.provider_selections {
        let Ok(schema) =
            module.service_schema(choice.schema_declaration, choice.schema_application)
        else {
            complete = false;
            continue;
        };
        let covers_service = module.identities.text(choice.schema_application)
            == Some(service_text)
            || schema.surface.receiver_applications.iter().any(|app| {
                schema.surface.identity_text(app.application) == service_text
                    || schema.surface.identity_text(app.trait_name) == service_text
            });
        if !covers_service {
            continue;
        }
        visit(
            &choice.target,
            choice.provider_identity,
            choice.provider_declaration,
        )?;
        matched = true;
    }
    // A malformed schema cannot prove the absence of a selection.
    (matched || complete).then_some(())
}

fn checked_candidate_body(
    module: &TerminalModule,
    declaration: &BoundaryMachineDeclaration,
    provider_identity: terminal_psi::TerminalIdentityIndex,
    provider_declaration: terminal_psi::TerminalIdentityIndex,
) -> Option<semantic_vocabulary::MachineId> {
    let mut candidates = module
        .interfaces
        .provider_candidates
        .iter()
        .filter(|row| {
            row.boundary == declaration.id
                && row.provider_identity == provider_identity
                && row.provider_declaration.identity() == provider_declaration
        })
        .map(|row| row.candidate);
    let candidate = candidates.next()?;
    if candidates.any(|other| other != candidate) {
        return None;
    }
    let mut bodies = module.machines.iter().filter(|body| body.id == candidate);
    let body = bodies.next()?;
    let has_address_parameter = body
        .parameters
        .iter()
        .any(|actual| matches!(actual.scalar_type, ScalarType::Integer(int) if int.is_address()));
    // An address parameter lets a provider body reach arbitrary caller memory
    // unless its service ceiling excludes native writes and no operation uses
    // native borrow authority or port/register writes.
    let address_parameters_isolated = || {
        use semantic_vocabulary::dependency_reach::UnsafeAtom::{
            BorrowMutabilityUpgrade, RawMemoryWrite,
        };
        let reach = body.contract.published_service_ceiling.as_slice();
        let no_native_write_reach = reach.is_empty()
            || ![BorrowMutabilityUpgrade, RawMemoryWrite]
                .iter()
                .any(|atom| {
                    module
                        .core_unsafe_service(*atom)
                        .ok()
                        .is_some_and(|row| reach.binary_search(&row.id).is_ok())
                });
        no_native_write_reach
            && body.operations().all(|operation| {
                matches!(
                    crate::storage::native_borrows::required_authority(module, operation),
                    Ok(None)
                ) && !matches!(
                    operation.kind,
                    OperationKind::PortWrite { .. } | OperationKind::RegisterAccess { .. }
                )
            })
    };
    if bodies.next().is_some()
        || !declaration.result.matches_machine_result(&body.result)
        || body.parameters.len() != declaration.scalar_parameters.len()
        || !body
            .parameters
            .iter()
            .zip(&declaration.scalar_parameters)
            .all(|(actual, expected)| actual.scalar_type == *expected)
        || (has_address_parameter && !address_parameters_isolated())
        || body.structural_parameters.len() != declaration.structural_parameters.len()
        || !body
            .structural_parameters
            .iter()
            .zip(&declaration.structural_parameters)
            .all(|(actual, expected)| {
                actual.position == expected.position
                    && actual.structural_type == expected.structural_type
                    && actual.access == expected.access
                    && actual.multiplicity == expected.multiplicity
            })
    {
        return None;
    }
    Some(candidate)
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
    let [actual, ..] = structural_arguments.as_slice() else {
        return None;
    };
    let [formal, ..] = boundary.structural_parameters.as_slice() else {
        return None;
    };
    let execution = boundary.declaration.as_ref()?.execution;
    let is_plain_park = execution
        == terminal_psi::CheckedBoundaryExecution::OwnedActivation(
            language_core::sealed_intrinsics::ActivationOperation::Park,
        );
    let is_lease_park = matches!(
        execution,
        terminal_psi::CheckedBoundaryExecution::OwnedActivation(
            language_core::sealed_intrinsics::ActivationOperation::ParkShared
                | language_core::sealed_intrinsics::ActivationOperation::ParkMutable
        )
    );
    let expected_arguments = if is_plain_park {
        1
    } else if is_lease_park {
        2
    } else {
        return None;
    };
    if *selected != boundary.id
        || structural_arguments.len() != expected_arguments
        || boundary.structural_parameters.len() != expected_arguments
        || actual.access != StructuralAccess::Owned
        // Elaboration records consumption of the request's one root claim.
        // The ownership checker verifies its identity. It is not a write to
        // either the held reference or the slot to which it points.
        || !(completion_receipts.is_empty() || matches!(completion_receipts.as_slice(),
            [receipt] if receipt.argument_index == 0 && receipt.path.is_empty()))
    {
        return None;
    }
    let shape = if is_plain_park {
        crate::calls::owned_activation::park_shape(module, boundary).ok()?
    } else {
        let lease = crate::calls::owned_activation::lease_park_shape(module, boundary).ok()?;
        crate::calls::owned_activation::ParkShape {
            anchor: lease.anchor,
            anchor_identity: lease.anchor_identity,
            reply: lease.reply,
        }
    };
    let value_type = crate::runtime_structural_path_tip(
        module.types.structural_types.iter(),
        machine.structural_place_type(actual.place)?,
        &actual.path,
    )?;
    (value_type.id == formal.structural_type).then_some(shape)
}

pub fn boundary_completion_preserves_descriptor_storage<'types>(
    types: impl crate::StructuralDeclarations<'types>,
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
    {
        return false;
    }
    let Some(plain_result) = (match (&declaration.result, result) {
        (BoundaryMachineResult::Unit, BoundaryCompletionResult::Unit) => Some(true),
        (BoundaryMachineResult::Scalar(expected), BoundaryCompletionResult::Scalar(actual))
            if expected.scalar_type == actual =>
        {
            Some(true)
        }
        (
            BoundaryMachineResult::Structural(expected),
            BoundaryCompletionResult::Structural(actual),
        ) if expected.structural_type == actual => {
            if plain_owned_shape(types.clone(), actual) {
                Some(true)
            } else if declaration.result_lifetimes.is_some()
                && owned_shared_byte_descriptor_shape(types.clone(), actual)
            {
                Some(false)
            } else {
                None
            }
        }
        _ => None,
    }) else {
        return false;
    };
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
                // loans into the declared result frontier. When the call
                // returns no borrowed storage and every mutable referent in
                // the moved carrier holds no descriptors, no loan can escape
                // past the call's return.
                return (declaration.result_lifetimes.is_some()
                    && owned_shared_byte_descriptor_shape(types.clone(), selected.id))
                    || (plain_result
                        && declaration.reference_outputs.is_empty()
                        && super::owned_shape::owned_plain_referent_shape(
                            types.clone(),
                            selected.id,
                        ));
            }
            if argument.path.is_empty() {
                match &selected.shape {
                    StructuralTypeShape::ByteSequence(carrier) if carrier.is_borrowed() => {
                        return true;
                    }
                    StructuralTypeShape::ElementView { element, .. } => {
                        return plain_owned_shape(types.clone(), *element);
                    }
                    StructuralTypeShape::Opaque
                    | StructuralTypeShape::BorrowingOpaque { .. }
                    | StructuralTypeShape::Reference { .. }
                    | StructuralTypeShape::PrimitiveScalar(_)
                    | StructuralTypeShape::ByteSequence(_)
                    | StructuralTypeShape::Record { .. }
                    | StructuralTypeShape::FixedArray { .. }
                    | StructuralTypeShape::Sum { .. }
                    | StructuralTypeShape::Mixed { .. }
                    | StructuralTypeShape::TargetSum { .. }
                    | StructuralTypeShape::AtomicCell(_)
                    | StructuralTypeShape::TypeParameter => {}
                }
            }
            plain_owned_shape(types.clone(), selected.id)
        })
}
