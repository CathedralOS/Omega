// Support module in `machine::operation` that exhaustively dispatches every `terminal_psi::OperationKind` to its inline lowering arm or specialized scalar, storage, call, or effect submodule.

use crate::abstract_lowering::operations::ValueTypeTable;

use abstract_operations::AbstractOperation;
use terminal_psi::{OperationKind, TerminalMachine};

use super::{
    LoweredAffineLocal, StructuralLiteral, arithmetic, boolean, borrowed_windows, calls, effects,
    ieee_float, integer_bitwise, integer_constants_and_relations, integer_conversion, shifts,
    structural_establishment, structural_leaf_copy, structural_result, structural_scalar_fields,
    trapping_integer, unsigned_scalar,
};
use crate::abstract_lowering::operations::LoweringError;

#[allow(clippy::too_many_arguments)]
pub(super) fn lower(
    operation: &terminal_psi::Operation,
    block: &terminal_psi::Block,
    machine: &TerminalMachine,
    module: &terminal_psi::TerminalModule,
    packages: &terminal_semantics::packages::CheckedPackageSites,
    type_index: &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
    structural_types: &[terminal_psi::StructuralTypeDeclaration],
    atomics: &mut crate::abstract_lowering::operations::storage::atomic_events::PreparedEvents,
    scalar_applications: Option<&psi_scalar_applications::ScalarApplicationValues>,
    access_view_plans: &[terminal_psi::TerminalAccessViewPlan],
    value_types: &ValueTypeTable,
    byte_sequence_literals: &[StructuralLiteral<'_>],
    unit_affine_locals: &[StructuralLiteral<'_>],
    lowered_unit_affine_locals: &mut Vec<LoweredAffineLocal>,
) -> Result<AbstractOperation, LoweringError> {
    match &operation.kind {
        OperationKind::CpuSupports { feature } => Ok(AbstractOperation::RegisterAccess {
            psi_operation: operation.id,
            service: None,
            event: terminal_psi::RegisterAccessEvent::CpuFeatureProbe(*feature),
            result: operation.result.scalar().map(Into::into),
        }),
        OperationKind::FixedArrayLength { source } => {
            let invalid = |reason| LoweringError::InvalidFixedArrayLength {
                operation: operation.id,
                reason,
            };
            let extent = terminal_semantics::fixed_array_length(type_index, machine, operation)
                .map_err(invalid)?;
            let length = extent
                .literal()
                .ok_or_else(|| invalid("the selected target has not closed the array extent"))?;
            let result = operation.result.expect_scalar();
            Ok(AbstractOperation::IntegerConstant {
                observed: Some(source.clone()),
                psi_operation: operation.id,
                result: result.id,
                scalar_type: result.scalar_type,
                value: semantic_vocabulary::IntegerValue::Unsigned(length.into()),
            })
        }
        OperationKind::ReadScalarApplication { application } => {
            super::scalar_applications::lower(operation, *application, scalar_applications)
        }
        OperationKind::EstablishActivationClaim {
            bound,
            committed,
            backing_type,
            established_case,
            rejected_case,
        } => {
            terminal_semantics::activation_storage::activation_claim_shape(module, operation)
                .map_err(|_| LoweringError::InvalidActivationStorage(operation.id))?;
            let result = structural_result(operation, LoweringError::InvalidActivationStorage)?;
            Ok(AbstractOperation::EstablishActivationClaim {
                psi_operation: operation.id,
                result,
                bound: *bound,
                committed: *committed,
                backing_type: *backing_type,
                established_case: *established_case,
                rejected_case: *rejected_case,
            })
        }
        OperationKind::ReleaseActivationClaim { source, claim } => {
            Ok(AbstractOperation::ReleaseActivationClaim {
                psi_operation: operation.id,
                source: source.clone(),
                claim: *claim,
            })
        }
        OperationKind::SplitActivationClaim {
            source,
            claim,
            bound_at,
            committed_at,
            covered_case,
            rejected_case,
        } => {
            let result = structural_result(operation, LoweringError::InvalidActivationStorage)?;
            Ok(AbstractOperation::SplitActivationClaim {
                psi_operation: operation.id,
                result,
                source: source.clone(),
                claim: *claim,
                bound_at: *bound_at,
                committed_at: *committed_at,
                covered_case: *covered_case,
                rejected_case: *rejected_case,
            })
        }
        OperationKind::MergeActivationClaim {
            lower,
            upper,
            lower_claim,
            upper_claim,
            covered_case,
            rejected_case,
        } => {
            let result = structural_result(operation, LoweringError::InvalidActivationStorage)?;
            Ok(AbstractOperation::MergeActivationClaim {
                psi_operation: operation.id,
                result,
                lower: lower.clone(),
                upper: upper.clone(),
                lower_claim: *lower_claim,
                upper_claim: *upper_claim,
                covered_case: *covered_case,
                rejected_case: *rejected_case,
            })
        }
        OperationKind::EstablishAccessReference { source, resident } => {
            let Some(result) = operation.result.structural().cloned() else {
                return Err(LoweringError::UnsupportedReferenceCustody(operation.id));
            };
            let Some(terminal_psi::StructuralTypeShape::Reference { referent, .. }) =
                terminal_psi::find_structural_type(structural_types, result.structural_type)
                    .map(|row| &row.shape)
            else {
                return Err(LoweringError::UnsupportedReferenceCustody(operation.id));
            };
            // Exactly one access-view plan must match the referent carrier; an
            // absent or ambiguous plan refuses custody lowering.
            let mut selected = access_view_plans
                .iter()
                .filter(|plan| plan.carrier == *referent);
            let (Some(plan), None) = (selected.next(), selected.next()) else {
                return Err(LoweringError::UnsupportedReferenceCustody(operation.id));
            };
            let correspondence = if let Some(roles) = resident {
                let root = super::primitive_storage::parameter(machine, source.place)
                    .map(|parameter| parameter.structural_type)
                    .or_else(|| {
                        machine
                            .structural_place(source.place)?
                            .kind
                            .produced_structural_type()
                    })
                    .ok_or(LoweringError::UnsupportedReferenceCustody(operation.id))?;
                let owner =
                    terminal_semantics::runtime_structural_path_tip(type_index, root, &source.path)
                        .ok_or(LoweringError::UnsupportedReferenceCustody(operation.id))?;
                abstract_operations::AccessReferenceBacking::Resident(
                    abstract_operations::ResidentReferenceBacking {
                        owner: owner.id,
                        schema: plan.schema,
                        carrier: plan.carrier,
                        roles: *roles,
                        placement_commitment: plan.placement.content_interpretation().commitment(),
                    },
                )
            } else {
                abstract_operations::AccessReferenceBacking::OrdinaryRam(
                    terminal_semantics::access_ram_plan_correspondence(
                        structural_types,
                        access_view_plans,
                        plan,
                        plan.schema,
                    )
                    .map_err(|_| LoweringError::UnsupportedReferenceCustody(operation.id))?,
                )
            };
            Ok(AbstractOperation::EstablishAccessReference {
                psi_operation: operation.id,
                result,
                source: source.clone(),
                correspondence,
            })
        }
        OperationKind::SelectMachine { .. } | OperationKind::CallMachine { .. } => {
            calls::lower(operation, machine, module, packages)
        }
        OperationKind::MachineAddress { machine: selected } => {
            let result = operation
                .result
                .scalar()
                .filter(|result| {
                    matches!(
                        result.scalar_type,
                        semantic_vocabulary::ScalarType::Integer(ty) if ty.is_address()
                    )
                })
                .ok_or(LoweringError::UnsupportedReferenceCustody(operation.id))?;
            Ok(AbstractOperation::MachineAddress {
                psi_operation: operation.id,
                result: abstract_operations::AbstractResult {
                    value: result.id,
                    scalar_type: result.scalar_type,
                },
                machine: *selected,
            })
        }
        OperationKind::StorageAddress { source } | OperationKind::StorageAlignment { source } => {
            let query = if matches!(operation.kind, OperationKind::StorageAddress { .. }) {
                terminal_psi::StorageLocationQuery::Address
            } else {
                terminal_psi::StorageLocationQuery::Alignment
            };
            let result = operation
                .result
                .scalar()
                .filter(|result| query.admits_result(result.scalar_type))
                .ok_or(LoweringError::UnsupportedReferenceCustody(operation.id))?;
            if source.access != terminal_psi::StructuralAccess::SharedBorrow {
                return Err(LoweringError::UnsupportedReferenceCustody(operation.id));
            }
            let root = super::primitive_storage::parameter(machine, source.place)
                .map(|parameter| parameter.structural_type)
                .or_else(|| {
                    machine
                        .structural_place(source.place)?
                        .kind
                        .produced_structural_type()
                })
                .ok_or(LoweringError::UnsupportedReferenceCustody(operation.id))?;
            if terminal_semantics::primitive_read_projection_type(type_index, root, &source.path)
                .is_none()
                && terminal_semantics::runtime_structural_path_tip(type_index, root, &source.path)
                    .is_none()
            {
                return Err(LoweringError::UnsupportedReferenceCustody(operation.id));
            }
            Ok(AbstractOperation::ObserveStorageLocation {
                query,
                psi_operation: operation.id,
                result: result.into(),
                source: source.place,
                path: source.path.to_vec(),
            })
        }
        OperationKind::BorrowAt {
            address,
            element_count,
        } => {
            let result = operation
                .result
                .structural()
                .cloned()
                .ok_or(LoweringError::UnsupportedReferenceCustody(operation.id))?;
            Ok(AbstractOperation::BorrowAt {
                psi_operation: operation.id,
                result,
                address: *address,
                element_count: *element_count,
            })
        }
        OperationKind::UpgradeMutability { source } => {
            let result = operation
                .result
                .structural()
                .cloned()
                .ok_or(LoweringError::UnsupportedReferenceCustody(operation.id))?;
            Ok(AbstractOperation::UpgradeMutability {
                psi_operation: operation.id,
                result,
                source: source.clone(),
            })
        }
        OperationKind::EstablishReference { source, storage } => {
            let Some(result) = operation.result.structural().cloned() else {
                return Err(LoweringError::UnsupportedReferenceCustody(operation.id));
            };
            Ok(AbstractOperation::EstablishReference {
                psi_operation: operation.id,
                result,
                source: source.clone(),
                storage: *storage,
            })
        }
        OperationKind::ReleaseReference { source, path } => {
            Ok(AbstractOperation::ReleaseReference {
                psi_operation: operation.id,
                source: *source,
                path: path.clone(),
            })
        }
        OperationKind::StructuralCaseMembership { source, path, case } => {
            let result = operation
                .result
                .scalar()
                .filter(|result| result.scalar_type.is_boolean())
                .ok_or(LoweringError::InvalidStructuralCaseMembership(operation.id))?;
            Ok(AbstractOperation::StructuralCaseMembership {
                psi_operation: operation.id,
                result: result.into(),
                source: *source,
                path: path.clone(),
                case: *case,
            })
        }
        OperationKind::EstablishPrimitiveLocal { .. }
        | OperationKind::PrimitiveScalarRead { .. } => {
            super::primitive_storage::lower(operation, machine, packages, type_index, value_types)
        }
        OperationKind::StructuralByteSequenceFieldLength {
            source,
            path,
            field,
        } => {
            let result = unsigned_scalar(operation, 64, LoweringError::InvalidByteSequenceLength)?;
            Ok(AbstractOperation::StructuralByteSequenceFieldLength {
                psi_operation: operation.id,
                result: result.into(),
                source: *source,
                path: path.clone(),
                field: *field,
            })
        }
        OperationKind::StructuralByteSequenceFieldRead {
            source,
            path,
            field,
            index,
            length,
            obligation,
        } => {
            let result = unsigned_scalar(
                operation,
                8,
                LoweringError::UnsupportedStructuralByteSequenceFieldRead,
            )?;
            Ok(AbstractOperation::StructuralByteSequenceFieldRead {
                psi_operation: operation.id,
                result: result.into(),
                source: *source,
                path: path.clone(),
                field: *field,
                index: *index,
                length: *length,
                obligation: *obligation,
            })
        }
        OperationKind::ByteSequencePredicate { operand, predicate } => {
            let result = operation
                .result
                .scalar()
                .filter(|result| result.scalar_type.is_boolean())
                .ok_or(LoweringError::InvalidByteSequencePredicate(operation.id))?;
            Ok(AbstractOperation::ByteSequencePredicate {
                psi_operation: operation.id,
                result: result.into(),
                operand: operand.clone(),
                predicate: *predicate,
            })
        }
        OperationKind::ByteSequenceEqual { left, right } => {
            let result = operation
                .result
                .scalar()
                .filter(|result| result.scalar_type.is_boolean())
                .ok_or(LoweringError::InvalidByteSequenceEqual(operation.id))?;
            Ok(AbstractOperation::ByteSequenceEqual {
                psi_operation: operation.id,
                result: result.into(),
                left: left.clone(),
                right: right.clone(),
            })
        }
        OperationKind::StructuralByteSequenceFieldByteStore {
            destination,
            path,
            field,
            index,
            value,
            length,
            obligation,
        } => {
            if operation.result != terminal_psi::OperationResult::Unit {
                return Err(LoweringError::InvalidStructuralByteSequenceFieldStore(
                    operation.id,
                ));
            }
            Ok(AbstractOperation::StructuralByteSequenceFieldByteStore {
                psi_operation: operation.id,
                destination: *destination,
                path: path.clone(),
                field: *field,
                index: *index,
                value: *value,
                length: *length,
                obligation: *obligation,
            })
        }
        OperationKind::ByteSequenceWrite {
            destination,
            index,
            value,
            length,
            obligation,
        } => {
            if operation.result != terminal_psi::OperationResult::Unit {
                return Err(LoweringError::InvalidByteSequenceWrite(operation.id));
            }
            Ok(AbstractOperation::ByteSequenceWrite {
                psi_operation: operation.id,
                destination: destination.clone(),
                index: *index,
                value: *value,
                length: *length,
                obligation: *obligation,
            })
        }
        OperationKind::ByteSequenceStore {
            destination,
            source,
            length,
            obligation,
        } => {
            if operation.result != terminal_psi::OperationResult::Unit {
                return Err(LoweringError::InvalidStructuralByteSequenceFieldStore(
                    operation.id,
                ));
            }
            Ok(AbstractOperation::ByteSequenceStore {
                psi_operation: operation.id,
                destination: *destination,
                source: *source,
                length: *length,
                obligation: *obligation,
            })
        }
        OperationKind::StructuralByteViewFieldStore {
            destination,
            path,
            field,
            source,
            predicate_obligation,
        } => {
            if operation.result != terminal_psi::OperationResult::Unit {
                return Err(LoweringError::InvalidStructuralByteViewFieldStore(
                    operation.id,
                ));
            }
            Ok(AbstractOperation::StructuralByteViewFieldStore {
                psi_operation: operation.id,
                destination: *destination,
                path: path.clone(),
                field: *field,
                source: *source,
                predicate_obligation: *predicate_obligation,
            })
        }
        OperationKind::StructuralByteSequenceFieldStore {
            destination,
            path,
            field,
            source,
            length,
            obligation,
        } => {
            if operation.result != terminal_psi::OperationResult::Unit {
                return Err(LoweringError::InvalidStructuralByteSequenceFieldStore(
                    operation.id,
                ));
            }
            Ok(AbstractOperation::StructuralByteSequenceFieldStore {
                psi_operation: operation.id,
                destination: *destination,
                path: path.clone(),
                field: *field,
                source: *source,
                length: *length,
                obligation: *obligation,
            })
        }
        OperationKind::ByteSequenceRead {
            source,
            index,
            length,
            obligation,
        } => {
            let result = unsigned_scalar(operation, 8, LoweringError::InvalidByteSequenceRead)
                .or_else(|_| unsigned_scalar(operation, 32, LoweringError::InvalidByteSequenceRead))
                .or_else(|_| {
                    unsigned_scalar(operation, 64, LoweringError::InvalidByteSequenceRead)
                })?;
            Ok(AbstractOperation::ByteSequenceRead {
                psi_operation: operation.id,
                result: result.into(),
                source: source.clone(),
                index: *index,
                length: *length,
                obligation: *obligation,
            })
        }
        OperationKind::ByteSequenceSubslice {
            source,
            start,
            end,
            length,
            obligation,
        } => {
            let result = operation
                .result
                .structural()
                .ok_or(LoweringError::InvalidByteSequenceSubslice(operation.id))?;
            Ok(AbstractOperation::ByteSequenceSubslice {
                psi_operation: operation.id,
                result: result.clone(),
                source: source.clone(),
                start: *start,
                end: *end,
                length: *length,
                obligation: *obligation,
            })
        }
        OperationKind::ByteSequenceLength { source } => {
            let result = unsigned_scalar(operation, 64, LoweringError::InvalidByteSequenceLength)?;
            Ok(AbstractOperation::ByteSequenceLength {
                psi_operation: operation.id,
                result: result.into(),
                source: source.clone(),
            })
        }
        terminal_psi::element_view_establish_pair_pattern!(
            destination,
            source,
            element,
            region,
        ) => {
            let result =
                structural_result(operation, LoweringError::InvalidElementViewEstablishment)?;
            if result.place != *destination {
                return Err(LoweringError::InvalidElementViewEstablishment(operation.id));
            }
            Ok(AbstractOperation::EstablishElementView {
                psi_operation: operation.id,
                result,
                destination: *destination,
                source: source.clone(),
                element: *element,
                region: *region,
            })
        }
        OperationKind::ElementViewLength { source } => {
            let result = unsigned_scalar(operation, 64, LoweringError::InvalidElementViewLength)?;
            Ok(AbstractOperation::ElementViewLength {
                psi_operation: operation.id,
                result: result.into(),
                source: source.clone(),
            })
        }
        OperationKind::ElementViewRead {
            source,
            index,
            length,
            obligation,
            path,
        } => {
            let result = operation
                .result
                .scalar()
                .ok_or(LoweringError::InvalidElementViewRead(operation.id))?;
            Ok(AbstractOperation::ElementViewRead {
                psi_operation: operation.id,
                result: result.into(),
                source: source.clone(),
                index: *index,
                length: *length,
                obligation: *obligation,
                path: path.clone(),
            })
        }
        OperationKind::ElementViewWrite {
            path,
            destination,
            index,
            value,
            length,
            obligation,
        } => Ok(AbstractOperation::ElementViewWrite {
            path: path.clone(),
            psi_operation: operation.id,
            destination: destination.clone(),
            index: *index,
            value: *value,
            length: *length,
            obligation: *obligation,
        }),
        OperationKind::ElementViewSubslice {
            source,
            start,
            end,
            length,
            obligation,
        } => {
            let result = operation
                .result
                .structural()
                .ok_or(LoweringError::InvalidElementViewSubslice(operation.id))?;
            Ok(AbstractOperation::ElementViewSubslice {
                psi_operation: operation.id,
                result: result.clone(),
                source: source.clone(),
                start: *start,
                end: *end,
                length: *length,
                obligation: *obligation,
            })
        }
        OperationKind::ElementViewFixedArray {
            source,
            length,
            extent,
            obligation,
        } => {
            let Some(result) = operation.result.structural().cloned() else {
                return Err(LoweringError::UnsupportedReferenceCustody(operation.id));
            };
            Ok(AbstractOperation::ElementViewFixedArray {
                psi_operation: operation.id,
                result,
                source: source.clone(),
                length: *length,
                extent: *extent,
                obligation: *obligation,
            })
        }
        OperationKind::EstablishScalarArray { .. }
        | OperationKind::EstablishStructuralArray { .. }
        | OperationKind::EstablishScalarCase { .. }
        | OperationKind::EstablishStructuralCase { .. }
        | OperationKind::EstablishNativeCodeLayout { .. }
        | OperationKind::EstablishByteSequenceLiteral { .. }
        | OperationKind::EstablishByteSequenceConcatenation { .. }
        | OperationKind::EstablishTrivialAffineLocal { .. }
        | OperationKind::EstablishZeroedStructural { .. }
        | OperationKind::EstablishStructuralLocal { .. }
        | OperationKind::EstablishRecord { .. } => structural_establishment::lower(
            operation,
            block,
            machine,
            packages,
            structural_types,
            byte_sequence_literals,
            unit_affine_locals,
            lowered_unit_affine_locals,
        ),
        OperationKind::CallUnit { .. }
        | OperationKind::CallStructuralScalar { .. }
        | terminal_psi::call_structural_pair_pattern!(..)
        | OperationKind::BoundaryCall { .. }
        | OperationKind::Call { .. } => calls::lower(operation, machine, module, packages),
        OperationKind::PortWrite { .. }
        | OperationKind::RegisterAccess { .. }
        | OperationKind::ActivateTaskRegister { .. }
        | OperationKind::ReadTaskRegister { .. }
        | OperationKind::ReloadSegmentDescriptors { .. }
        | OperationKind::ReadSegmentSelector { .. }
        | OperationKind::GlobalDescriptorTable { .. }
        | OperationKind::FxState { .. }
        | OperationKind::WriteOnlyPrimitiveStore { .. } => {
            effects::lower(operation, machine, type_index, value_types)
        }
        OperationKind::StructuralScalarFieldStore { .. }
        | OperationKind::ScalarStructuralField { .. } => structural_scalar_fields::lower(
            operation,
            machine,
            type_index,
            module,
            packages,
            value_types,
        ),
        terminal_psi::move_or_store_structural_field_pattern!() => {
            borrowed_windows::lower(operation, machine, type_index, packages, value_types)
        }
        OperationKind::TransformContent {
            source,
            parents,
            derivations,
        } => {
            let result =
                operation
                    .result
                    .structural()
                    .ok_or(LoweringError::InvalidOwnedValueTransfer {
                        machine: machine.id,
                        operation: operation.id,
                        reason: "content transformation has no structural result",
                    })?;
            Ok(AbstractOperation::TransformContent {
                psi_operation: operation.id,
                result: result.clone(),
                source: source.clone(),
                parents: parents.clone(),
                derivations: derivations.clone(),
            })
        }
        OperationKind::MoveStructuralValue { source } => {
            let result =
                operation
                    .result
                    .structural()
                    .ok_or(LoweringError::InvalidOwnedValueTransfer {
                        machine: machine.id,
                        operation: operation.id,
                        reason: "owned transfer has no structural result",
                    })?;
            // When a checked package projection exposes a different structural
            // type than the underlying declared field, retain the storage type
            // so downstream layout lowering copies the exact storage footprint.
            let package_storage_type = if let Some(field) =
                packages.projected_field(machine.id, operation.id)
            {
                if packages
                    .field_type(machine.id, operation.id, field)
                    .and_then(terminal_psi::StructuralFieldType::as_structural)
                    != Some(result.structural_type)
                {
                    return Err(LoweringError::InvalidOwnedValueTransfer {
                        machine: machine.id,
                        operation: operation.id,
                        reason: "move result differs from its checked package projection",
                    });
                }
                let signature = crate::abstract_lowering::operations::storage::borrowed_windows::source_signature(
                        machine,
                        value_types,
                        source.place,
                    )
                    .ok_or(LoweringError::InvalidOwnedValueTransfer {
                        machine: machine.id,
                        operation: operation.id,
                        reason: "move source has no retained signature",
                    })?;
                let selected_type = terminal_semantics::runtime_structural_copy_type(
                    type_index,
                    signature.structural_type,
                    &source.path,
                    Some(result.structural_type),
                )
                .ok_or(LoweringError::InvalidOwnedValueTransfer {
                    machine: machine.id,
                    operation: operation.id,
                    reason: "move path does not select a readable declared field",
                })?;
                (selected_type != result.structural_type).then_some(selected_type)
            } else {
                None
            };
            Ok(AbstractOperation::MoveStructuralValue {
                psi_operation: operation.id,
                result: result.clone(),
                source: source.clone(),
                package_storage_type,
                reclassify_storage: false,
            })
        }
        OperationKind::DecomposeStructuralValue { subject } => {
            if operation.result != terminal_psi::OperationResult::Unit {
                return Err(LoweringError::InvalidOwnedValueTransfer {
                    machine: machine.id,
                    operation: operation.id,
                    reason: "decomposition must have a Unit result",
                });
            }
            terminal_semantics::nominal_cleanup::decomposition(module, machine.id, subject)
                .map_err(|reason| LoweringError::InvalidOwnedValueTransfer {
                    machine: machine.id,
                    operation: operation.id,
                    reason,
                })?;
            Ok(AbstractOperation::DecomposeStructuralValue {
                psi_operation: operation.id,
                subject: subject.clone(),
            })
        }
        OperationKind::PackedIntegerUnary {
            operation: unary,
            source,
        } => {
            let result =
                operation
                    .result
                    .structural()
                    .ok_or(LoweringError::InvalidOwnedValueTransfer {
                        machine: machine.id,
                        operation: operation.id,
                        reason: "packed integer unary operation requires a structural result",
                    })?;
            Ok(AbstractOperation::PackedIntegerUnary {
                psi_operation: operation.id,
                result: result.clone(),
                operation: *unary,
                source: source.clone(),
            })
        }
        OperationKind::PackedIntegerBinary {
            operation: binary,
            left,
            right,
        } => {
            let result =
                operation
                    .result
                    .structural()
                    .ok_or(LoweringError::InvalidOwnedValueTransfer {
                        machine: machine.id,
                        operation: operation.id,
                        reason: "packed integer arithmetic requires a structural result",
                    })?;
            Ok(AbstractOperation::PackedIntegerBinary {
                psi_operation: operation.id,
                result: result.clone(),
                operation: *binary,
                left: left.clone(),
                right: right.clone(),
            })
        }
        OperationKind::PackedFloatUnary {
            operation: unary,
            source,
        } => {
            let result =
                operation
                    .result
                    .structural()
                    .ok_or(LoweringError::InvalidOwnedValueTransfer {
                        machine: machine.id,
                        operation: operation.id,
                        reason: "packed float unary operation requires a structural result",
                    })?;
            Ok(AbstractOperation::PackedFloatUnary {
                psi_operation: operation.id,
                result: result.clone(),
                operation: *unary,
                source: source.clone(),
            })
        }
        OperationKind::PackedFloatBinary {
            operation: binary,
            left,
            right,
        } => {
            let result =
                operation
                    .result
                    .structural()
                    .ok_or(LoweringError::InvalidOwnedValueTransfer {
                        machine: machine.id,
                        operation: operation.id,
                        reason: "packed float arithmetic requires a structural result",
                    })?;
            Ok(AbstractOperation::PackedFloatBinary {
                psi_operation: operation.id,
                result: result.clone(),
                operation: *binary,
                left: left.clone(),
                right: right.clone(),
            })
        }
        OperationKind::PackedIntegerTernary {
            operation: ternary,
            a: first_operand,
            b: second_operand,
            c: third_operand,
        } => {
            let result =
                operation
                    .result
                    .structural()
                    .ok_or(LoweringError::InvalidOwnedValueTransfer {
                        machine: machine.id,
                        operation: operation.id,
                        reason: "packed integer ternary operation requires a structural result",
                    })?;
            Ok(AbstractOperation::PackedIntegerTernary {
                psi_operation: operation.id,
                result: result.clone(),
                operation: *ternary,
                a: first_operand.clone(),
                b: second_operand.clone(),
                c: third_operand.clone(),
            })
        }
        OperationKind::PackedFloatTernary {
            operation: ternary,
            a: first_operand,
            b: second_operand,
            c: third_operand,
        } => {
            let result =
                operation
                    .result
                    .structural()
                    .ok_or(LoweringError::InvalidOwnedValueTransfer {
                        machine: machine.id,
                        operation: operation.id,
                        reason: "packed float ternary arithmetic requires a structural result",
                    })?;
            Ok(AbstractOperation::PackedFloatTernary {
                psi_operation: operation.id,
                result: result.clone(),
                operation: *ternary,
                a: first_operand.clone(),
                b: second_operand.clone(),
                c: third_operand.clone(),
            })
        }
        OperationKind::StructuralLeafCopy { source, path } => structural_leaf_copy::lower(
            operation,
            machine,
            module,
            structural_types,
            type_index,
            packages,
            value_types,
            *source,
            abstract_operations::StructuralCopyPath::Ordinary(path.clone()),
        ),
        OperationKind::StructuralCaseLeafCopy { source, path } => structural_leaf_copy::lower(
            operation,
            machine,
            module,
            structural_types,
            type_index,
            packages,
            value_types,
            *source,
            abstract_operations::StructuralCopyPath::Case(path.clone()),
        ),
        OperationKind::IntegerConstant { .. } => integer_constants_and_relations::lower(operation),
        OperationKind::IeeeFloatCompare { .. }
        | OperationKind::FloatResultPolicy { .. }
        | OperationKind::IeeeFloatConstant { .. }
        | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. } => {
            ieee_float::lower(operation, value_types)
        }
        OperationKind::BooleanConstant { .. }
        | OperationKind::BooleanNot { .. }
        | OperationKind::BooleanEqual { .. } => boolean::lower(operation),
        OperationKind::IntegerEqual { .. }
        | terminal_psi::integer_less_or_equal_pair_pattern!(..) => {
            integer_constants_and_relations::lower(operation)
        }
        OperationKind::IntegerBitwiseNot { .. } | OperationKind::IntegerBitOp { .. } => {
            integer_bitwise::lower(operation)
        }
        OperationKind::IntegerWiden { .. }
        | OperationKind::IntegerExactCast { .. }
        | OperationKind::ScalarRepresentationView { .. } => {
            integer_conversion::lower(operation, value_types)
        }
        OperationKind::IntegerBitwiseAnd { .. }
        | OperationKind::IntegerBitwiseOr { .. }
        | OperationKind::IntegerBitwiseXor { .. } => integer_bitwise::lower(operation),
        OperationKind::WrappingIntegerShiftLeft { .. }
        | OperationKind::WrappingIntegerShiftRight { .. }
        | OperationKind::ExactIntegerShiftLeft { .. }
        | OperationKind::ExactIntegerShiftRight { .. } => shifts::lower(operation, value_types),
        terminal_psi::integer_arithmetic_operations!() => arithmetic::lower(operation),
        OperationKind::TrappingInteger { .. } => trapping_integer::lower(operation, value_types),
        OperationKind::AtomicFence { ordering } => {
            Ok(abstract_operations::AbstractOperation::AtomicEvent {
                psi_operation: operation.id,
                event: abstract_operations::AbstractAtomicEvent::Fence {
                    ordering: *ordering,
                },
                resident_obligation: None,
                reads_from: None,
                modification_after: None,
            })
        }
        OperationKind::AtomicAccess { .. } => {
            let (caller, site, event) = atomics.next().expect("missing prepared atomic access");
            assert_eq!((caller, site), (machine.id, operation.id));
            event
        }
        OperationKind::ScalarSelect {
            condition,
            when_true,
            when_false,
        } => {
            let result = operation
                .result
                .scalar()
                .ok_or(LoweringError::UnsupportedSecretOperation(operation.id))?;
            Ok(AbstractOperation::ScalarSelect {
                psi_operation: operation.id,
                result: result.into(),
                condition: *condition,
                when_true: *when_true,
                when_false: *when_false,
            })
        }
        OperationKind::ScalarClassify { value } => {
            let result = operation
                .result
                .scalar()
                .ok_or(LoweringError::UnsupportedSecretOperation(operation.id))?;
            Ok(AbstractOperation::ScalarClassify {
                psi_operation: operation.id,
                result: result.into(),
                value: *value,
            })
        }
        OperationKind::ScalarDeclassify { value, .. } => {
            let result = operation
                .result
                .scalar()
                .ok_or(LoweringError::UnsupportedSecretOperation(operation.id))?;
            Ok(AbstractOperation::ScalarDeclassify {
                psi_operation: operation.id,
                result: result.into(),
                value: *value,
            })
        }
        OperationKind::ReclassifyStorage { source } => {
            let result = operation
                .result
                .structural()
                .ok_or(LoweringError::UnsupportedSecretOperation(operation.id))?;
            Ok(AbstractOperation::MoveStructuralValue {
                psi_operation: operation.id,
                result: result.clone(),
                source: source.clone(),
                package_storage_type: None,
                reclassify_storage: true,
            })
        }
    }
}
