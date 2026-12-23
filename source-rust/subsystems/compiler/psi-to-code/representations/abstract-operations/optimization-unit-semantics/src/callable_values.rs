// We project a `PsiOptimizationUnit`'s current Abstract operations and its
// reconstructed reference-flow graph into `terminal_semantics::callable_values`'s
// `CallableValueProgram`. For each function we classify every scalar parameter,
// block parameter, and node definition (constructed descriptor, opened stored
// callable, invocation result, or stored callable), record package record-field
// and opened-call sites, project primary and owned-cleanup invocations, and
// finish by refining local package arguments from collected reference-field
// initializers.

// Tests live in `callable_values/tests.rs` and exercise the production
// optimized projection from actual entry roots without eligible-code rosters.

use std::borrow::Cow;

use abstract_operations::{AbstractCallTarget, AbstractOperation as O};
use optimization_unit::{PsiOptimizationFunction, PsiOptimizationUnit};
use terminal_semantics::callable_values::{
    CallableDefinition, CallableInvocationSite, CallableInvocationTarget, CallableValueBody,
    CallableValueProgram, CallableValueResult, PackageReferenceInitializer,
    opened_stored_callable_definition, project_callable_invocation_indexed,
    project_owned_cleanup_invocation_indexed, stored_callable_definition,
};

pub fn optimized_callable_values(
    unit: &PsiOptimizationUnit,
) -> CallableValueResult<CallableValueProgram<'_>> {
    optimized_callable_values_reusing(unit, None, &[])
}

pub fn optimized_callable_values_reusing<'unit>(
    unit: &'unit PsiOptimizationUnit,
    reusable: Option<crate::descriptor_results::ReusableReferenceGraph>,
    invalidated_machines: &[semantic_vocabulary::MachineId],
) -> CallableValueResult<CallableValueProgram<'unit>> {
    project(
        &unit.callables,
        unit.structural_types.as_slice(),
        &unit.boundary_machines,
        &unit.functions,
        reusable,
        invalidated_machines,
    )
}

fn project<'a, 'f>(
    catalog: &'a terminal_psi::TerminalCallableCatalog,
    structural_types: &'a [terminal_psi::StructuralTypeDeclaration],
    boundaries: &[terminal_psi::BoundaryMachineDeclaration],
    functions: &'f [PsiOptimizationFunction],
    reusable: Option<crate::descriptor_results::ReusableReferenceGraph>,
    invalidated_machines: &[semantic_vocabulary::MachineId],
) -> CallableValueResult<CallableValueProgram<'a>> {
    let mut graph = crate::descriptor_results::optimized_reference_catalog_graph_reusing(
        functions,
        boundaries,
        structural_types,
        catalog,
        |_, node| Some(Cow::Borrowed(&node.operation)),
        reusable,
        invalidated_machines,
    )
    .ok_or("callable provenance cannot reconstruct current Abstract storage flow")?;
    let type_index =
        terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(structural_types);
    let project_one = |(function, flow): (
        &'f PsiOptimizationFunction,
        &terminal_semantics::descriptor_results::DescriptorMachine,
    )|
     -> CallableValueResult<(
        (semantic_vocabulary::MachineId, CallableValueBody),
        Option<(
            semantic_vocabulary::MachineId,
            Vec<PackageReferenceInitializer<'f>>,
        )>,
    )> {
        if flow.id != function.machine {
            return Err("callable provenance function lost its current Abstract storage flow");
        }
        let mut reference_fields = Vec::new();
        let mut cleanups = Vec::new();
        let mut body = CallableValueBody {
            scalar_result: function.result.scalar().map(|result| result.scalar_type),
            structural_result: function
                .result
                .structural()
                .map(|result| result.structural_type),
            structural_parameters: function
                .structural_parameters
                .iter()
                .map(|parameter| (parameter.structural_type, parameter.access))
                .collect(),
            ..Default::default()
        };
        body.scalar_parameters.reserve(function.parameters.len());
        for (position, parameter) in function.parameters.iter().enumerate() {
            body.scalar_parameters
                .push((parameter.value, parameter.scalar_type));
            body.insert_value(
                parameter.value,
                parameter.scalar_type,
                CallableDefinition::Formal(position),
                false,
            )?;
        }
        for block in &function.blocks {
            for parameter in &block.parameters {
                body.insert_value(
                    parameter.value,
                    parameter.scalar_type,
                    CallableDefinition::Incoming(block.id),
                    block.id == function.entry,
                )?;
            }
            for (index, node) in block.nodes.iter().enumerate() {
                let position = (
                    block.id,
                    u32::try_from(index).map_err(|_| "callable Abstract position overflow")?,
                );
                match &node.operation {
                    O::EstablishRecord {
                        result,
                        instantiated,
                        fields,
                        ..
                    } => {
                        for (field, actual) in instantiated.fields() {
                            if let Some(reference) = actual.as_structural()
                                && type_index.find(reference).is_some_and(|ty| {
                                    matches!(
                                        ty.shape,
                                        terminal_psi::StructuralTypeShape::Reference {
                                            access: terminal_psi::StructuralAccess::MutableBorrow
                                                | terminal_psi::StructuralAccess::SharedBorrow,
                                            ..
                                        }
                                    )
                                })
                                && let Some(input) = fields
                                    .iter()
                                    .find(|init| init.field == *field)
                                    .and_then(|init| init.value.as_structural())
                            {
                                reference_fields.push(PackageReferenceInitializer {
                                    at: position,
                                    record: result.structural_type,
                                    field: *field,
                                    reference,
                                    input,
                                });
                            }
                            body.package_sites.record_field(
                                structural_types,
                                position,
                                result,
                                *field,
                                actual,
                            )?;
                        }
                    }
                    O::StructuralScalarFieldStore {
                        destination,
                        path,
                        field,
                        opened_callable: Some(opened),
                        value,
                        ..
                    } => {
                        let actual = semantic_vocabulary::ScalarType::Callable(*opened);
                        if value.scalar_type != actual {
                            return Err(
                                "package callable store changed its checked value contract",
                            );
                        }
                        body.package_sites.stored_field(
                            structural_types,
                            position,
                            (destination.place(), destination.structural_type()),
                            (path, *field),
                            &terminal_psi::StructuralFieldType::Scalar(actual),
                        )?;
                    }
                    O::CallStructural {
                        psi_operation,
                        callee: AbstractCallTarget::Callable { contract, .. },
                        opening: Some(opening),
                        ..
                    } => {
                        body.package_sites.opened_call(
                            catalog,
                            *psi_operation,
                            *contract,
                            opening.admitted_contracts.clone(),
                            opening.stored_arguments.iter().copied(),
                        )?;
                    }
                    O::EstablishActivationClaim { .. }
                    | O::ReleaseActivationClaim { .. }
                    | O::SplitActivationClaim { .. }
                    | O::MergeActivationClaim { .. }
                    | O::EstablishNativeCodeLayout { .. }
                    | O::MachineAddress { .. }
                    | O::ActivateTaskRegister { .. }
                    | O::ReloadSegmentDescriptors { .. }
                    | O::ReadSegmentSelector { .. }
                    | O::ReadTaskRegister { .. }
                    | O::GlobalDescriptorTable { .. }
                    | O::FxState { .. }
                    | O::ObserveStorageLocation { .. }
                    | O::EstablishScalarArray { .. }
                    | O::EstablishStructuralArray { .. }
                    | O::EstablishPrimitiveLocal { .. }
                    | O::PrimitiveLocalStore { .. }
                    | O::PrimitiveScalarRead { .. }
                    | O::StructuralCaseMembership { .. }
                    | O::ByteSequenceSubslice { .. }
                    | O::ByteSequenceRead { .. }
                    | O::ByteSequencePredicate { .. }
                    | O::ByteSequenceEqual { .. }
                    | O::ByteSequenceWrite { .. }
                    | O::StructuralByteSequenceFieldByteStore { .. }
                    | O::ByteSequenceStore { .. }
                    | O::StructuralByteSequenceFieldStore { .. }
                    | O::StructuralByteViewFieldStore { .. }
                    | O::StructuralByteSequenceFieldRead { .. }
                    | O::StructuralByteSequenceFieldLength { .. }
                    | O::ByteSequenceLength { .. }
                    | O::EstablishElementView { .. }
                    | O::ElementViewLength { .. }
                    | O::ElementViewRead { .. }
                    | O::ElementViewWrite { .. }
                    | O::ElementViewSubslice { .. }
                    | O::ElementViewFixedArray { .. }
                    | O::WriteOnlyPrimitiveStore { .. }
                    | O::StructuralScalarFieldStore { .. }
                    | O::MoveStructuralField { .. }
                    | O::MoveStructuralValue { .. }
                    | O::DecomposeStructuralValue { .. }
                    | O::TransformContent { .. }
                    | O::PackedIntegerUnary { .. }
                    | O::PackedIntegerBinary { .. }
                    | O::PackedFloatUnary { .. }
                    | O::PackedFloatBinary { .. }
                    | O::PackedIntegerTernary { .. }
                    | O::PackedFloatTernary { .. }
                    | O::StructuralLeafCopy { .. }
                    | O::StoreStructuralField { .. }
                    | O::AtomicEvent { .. }
                    | O::EstablishCase { .. }
                    | O::EstablishByteSequenceConcatenation { .. }
                    | O::EstablishByteSequenceLiteral { .. }
                    | O::EstablishTrivialAffineLocal { .. }
                    | O::EstablishZeroedStructural { .. }
                    | O::EstablishStructuralLocal { .. }
                    | O::CallStructural { .. }
                    | O::SelectMachine { .. }
                    | O::BoundaryCall { .. }
                    | O::PortWrite { .. }
                    | O::RegisterAccess { .. }
                    | O::Call { .. }
                    | O::IntegerConstant { .. }
                    | O::IeeeFloatConstant { .. }
                    | O::FloatResultPolicy { .. }
                    | O::NearestIeeeFloatFusedMultiplyAdd { .. }
                    | O::IeeeFloatCompare { .. }
                    | O::BooleanConstant { .. }
                    | O::StructuralScalarFieldRead { .. }
                    | O::BooleanNot { .. }
                    | O::BooleanEqual { .. }
                    | O::IntegerEqual { .. }
                    | O::IntegerLessThan { .. }
                    | O::IntegerLessOrEqual { .. }
                    | O::IntegerBitwiseNot { .. }
                    | O::IntegerBitOp { .. }
                    | O::IntegerWiden { .. }
                    | O::IntegerExactCast { .. }
                    | O::ScalarRepresentationView { .. }
                    | O::IntegerBitwiseAnd { .. }
                    | O::IntegerBitwiseOr { .. }
                    | O::IntegerBitwiseXor { .. }
                    | O::IntegerShift { .. }
                    | O::IntegerArithmetic { .. }
                    | O::TrappingInteger { .. }
                    | O::Jump { .. }
                    | O::Conditional { .. }
                    | O::StructuralCase { .. }
                    | O::Return { .. }
                    | O::ReturnUnit { .. }
                    | O::ReturnStructural { .. }
                    | O::EstablishAccessReference { .. }
                    | O::BorrowAt { .. }
                    | O::UpgradeMutability { .. }
                    | O::EstablishReference { .. }
                    | O::ReleaseReference { .. }
                    | O::EliminateEmpty { .. }
                    | O::InvokeNoNormal { .. }
                    | O::ExternalCompletion { .. }
                    | O::Crash { .. }
                    | O::PrivilegeExit { .. } => {}
                }
                if let Some((_, result)) = node.operation.structural_result() {
                    body.retain_structural_result(position, result.place);
                }
                let mut is_primary_invocation = false;
                if let Some((target, scalar, structural)) = invocation(&node.operation) {
                    let site = match node.operation {
                        O::InvokeNoNormal { psi_edge, .. } => {
                            semantic_vocabulary::InvocationSite::InvokeNoNormal(psi_edge)
                        }
                        O::ExternalCompletion { psi_edge, .. } => {
                            semantic_vocabulary::InvocationSite::ExternalCompletion(psi_edge)
                        }
                        O::EstablishActivationClaim { .. }
                        | O::ReleaseActivationClaim { .. }
                        | O::SplitActivationClaim { .. }
                        | O::MergeActivationClaim { .. }
                        | O::EstablishNativeCodeLayout { .. }
                        | O::MachineAddress { .. }
                        | O::ActivateTaskRegister { .. }
                        | O::ReloadSegmentDescriptors { .. }
                        | O::ReadSegmentSelector { .. }
                        | O::ReadTaskRegister { .. }
                        | O::GlobalDescriptorTable { .. }
                        | O::FxState { .. }
                        | O::ObserveStorageLocation { .. }
                        | O::EstablishScalarArray { .. }
                        | O::EstablishStructuralArray { .. }
                        | O::EstablishPrimitiveLocal { .. }
                        | O::PrimitiveLocalStore { .. }
                        | O::PrimitiveScalarRead { .. }
                        | O::StructuralCaseMembership { .. }
                        | O::ByteSequenceSubslice { .. }
                        | O::ByteSequenceRead { .. }
                        | O::ByteSequencePredicate { .. }
                        | O::ByteSequenceEqual { .. }
                        | O::ByteSequenceWrite { .. }
                        | O::StructuralByteSequenceFieldByteStore { .. }
                        | O::ByteSequenceStore { .. }
                        | O::StructuralByteSequenceFieldStore { .. }
                        | O::StructuralByteViewFieldStore { .. }
                        | O::StructuralByteSequenceFieldRead { .. }
                        | O::StructuralByteSequenceFieldLength { .. }
                        | O::ByteSequenceLength { .. }
                        | O::EstablishElementView { .. }
                        | O::ElementViewLength { .. }
                        | O::ElementViewRead { .. }
                        | O::ElementViewWrite { .. }
                        | O::ElementViewSubslice { .. }
                        | O::ElementViewFixedArray { .. }
                        | O::WriteOnlyPrimitiveStore { .. }
                        | O::StructuralScalarFieldStore { .. }
                        | O::MoveStructuralField { .. }
                        | O::MoveStructuralValue { .. }
                        | O::DecomposeStructuralValue { .. }
                        | O::TransformContent { .. }
                        | O::PackedIntegerUnary { .. }
                        | O::PackedIntegerBinary { .. }
                        | O::PackedFloatUnary { .. }
                        | O::PackedFloatBinary { .. }
                        | O::PackedIntegerTernary { .. }
                        | O::PackedFloatTernary { .. }
                        | O::StructuralLeafCopy { .. }
                        | O::StoreStructuralField { .. }
                        | O::AtomicEvent { .. }
                        | O::EstablishCase { .. }
                        | O::EstablishByteSequenceConcatenation { .. }
                        | O::EstablishByteSequenceLiteral { .. }
                        | O::EstablishTrivialAffineLocal { .. }
                        | O::EstablishZeroedStructural { .. }
                        | O::EstablishStructuralLocal { .. }
                        | O::EstablishRecord { .. }
                        | O::CallStructural { .. }
                        | O::SelectMachine { .. }
                        | O::BoundaryCall { .. }
                        | O::PortWrite { .. }
                        | O::RegisterAccess { .. }
                        | O::Call { .. }
                        | O::IntegerConstant { .. }
                        | O::IeeeFloatConstant { .. }
                        | O::FloatResultPolicy { .. }
                        | O::NearestIeeeFloatFusedMultiplyAdd { .. }
                        | O::IeeeFloatCompare { .. }
                        | O::BooleanConstant { .. }
                        | O::StructuralScalarFieldRead { .. }
                        | O::BooleanNot { .. }
                        | O::BooleanEqual { .. }
                        | O::IntegerEqual { .. }
                        | O::IntegerLessThan { .. }
                        | O::IntegerLessOrEqual { .. }
                        | O::IntegerBitwiseNot { .. }
                        | O::IntegerBitOp { .. }
                        | O::IntegerWiden { .. }
                        | O::IntegerExactCast { .. }
                        | O::ScalarRepresentationView { .. }
                        | O::IntegerBitwiseAnd { .. }
                        | O::IntegerBitwiseOr { .. }
                        | O::IntegerBitwiseXor { .. }
                        | O::IntegerShift { .. }
                        | O::IntegerArithmetic { .. }
                        | O::TrappingInteger { .. }
                        | O::Jump { .. }
                        | O::Conditional { .. }
                        | O::StructuralCase { .. }
                        | O::Return { .. }
                        | O::ReturnUnit { .. }
                        | O::ReturnStructural { .. }
                        | O::EstablishAccessReference { .. }
                        | O::BorrowAt { .. }
                        | O::UpgradeMutability { .. }
                        | O::EstablishReference { .. }
                        | O::ReleaseReference { .. }
                        | O::EliminateEmpty { .. }
                        | O::Crash { .. }
                        | O::PrivilegeExit { .. } => {
                            semantic_vocabulary::InvocationSite::Operation(
                                node.operation.psi_operation().ok_or(
                                    "callable Abstract invocation lost its operation identity",
                                )?,
                            )
                        }
                    };
                    let site = CallableInvocationSite::Invocation(site);
                    match project_callable_invocation_indexed(
                        structural_types,
                        &type_index,
                        flow,
                        site,
                        match node.operation {
                            O::BoundaryCall { boundary, .. }
                            | O::ExternalCompletion { boundary, .. } => Some(boundary),
                            O::EstablishActivationClaim { .. }
                            | O::ReleaseActivationClaim { .. }
                            | O::SplitActivationClaim { .. }
                            | O::MergeActivationClaim { .. }
                            | O::EstablishNativeCodeLayout { .. }
                            | O::MachineAddress { .. }
                            | O::ActivateTaskRegister { .. }
                            | O::ReloadSegmentDescriptors { .. }
                            | O::ReadSegmentSelector { .. }
                            | O::ReadTaskRegister { .. }
                            | O::GlobalDescriptorTable { .. }
                            | O::FxState { .. }
                            | O::ObserveStorageLocation { .. }
                            | O::EstablishScalarArray { .. }
                            | O::EstablishStructuralArray { .. }
                            | O::EstablishPrimitiveLocal { .. }
                            | O::PrimitiveLocalStore { .. }
                            | O::PrimitiveScalarRead { .. }
                            | O::StructuralCaseMembership { .. }
                            | O::ByteSequenceSubslice { .. }
                            | O::ByteSequenceRead { .. }
                            | O::ByteSequencePredicate { .. }
                            | O::ByteSequenceEqual { .. }
                            | O::ByteSequenceWrite { .. }
                            | O::StructuralByteSequenceFieldByteStore { .. }
                            | O::ByteSequenceStore { .. }
                            | O::StructuralByteSequenceFieldStore { .. }
                            | O::StructuralByteViewFieldStore { .. }
                            | O::StructuralByteSequenceFieldRead { .. }
                            | O::StructuralByteSequenceFieldLength { .. }
                            | O::ByteSequenceLength { .. }
                            | O::EstablishElementView { .. }
                            | O::ElementViewLength { .. }
                            | O::ElementViewRead { .. }
                            | O::ElementViewWrite { .. }
                            | O::ElementViewSubslice { .. }
                            | O::ElementViewFixedArray { .. }
                            | O::WriteOnlyPrimitiveStore { .. }
                            | O::StructuralScalarFieldStore { .. }
                            | O::MoveStructuralField { .. }
                            | O::MoveStructuralValue { .. }
                            | O::DecomposeStructuralValue { .. }
                            | O::TransformContent { .. }
                            | O::PackedIntegerUnary { .. }
                            | O::PackedIntegerBinary { .. }
                            | O::PackedFloatUnary { .. }
                            | O::PackedFloatBinary { .. }
                            | O::PackedIntegerTernary { .. }
                            | O::PackedFloatTernary { .. }
                            | O::StructuralLeafCopy { .. }
                            | O::StoreStructuralField { .. }
                            | O::AtomicEvent { .. }
                            | O::EstablishCase { .. }
                            | O::EstablishByteSequenceConcatenation { .. }
                            | O::EstablishByteSequenceLiteral { .. }
                            | O::EstablishTrivialAffineLocal { .. }
                            | O::EstablishZeroedStructural { .. }
                            | O::EstablishStructuralLocal { .. }
                            | O::EstablishRecord { .. }
                            | O::CallStructural { .. }
                            | O::SelectMachine { .. }
                            | O::PortWrite { .. }
                            | O::RegisterAccess { .. }
                            | O::Call { .. }
                            | O::IntegerConstant { .. }
                            | O::IeeeFloatConstant { .. }
                            | O::FloatResultPolicy { .. }
                            | O::NearestIeeeFloatFusedMultiplyAdd { .. }
                            | O::IeeeFloatCompare { .. }
                            | O::BooleanConstant { .. }
                            | O::StructuralScalarFieldRead { .. }
                            | O::BooleanNot { .. }
                            | O::BooleanEqual { .. }
                            | O::IntegerEqual { .. }
                            | O::IntegerLessThan { .. }
                            | O::IntegerLessOrEqual { .. }
                            | O::IntegerBitwiseNot { .. }
                            | O::IntegerBitOp { .. }
                            | O::IntegerWiden { .. }
                            | O::IntegerExactCast { .. }
                            | O::ScalarRepresentationView { .. }
                            | O::IntegerBitwiseAnd { .. }
                            | O::IntegerBitwiseOr { .. }
                            | O::IntegerBitwiseXor { .. }
                            | O::IntegerShift { .. }
                            | O::IntegerArithmetic { .. }
                            | O::TrappingInteger { .. }
                            | O::Jump { .. }
                            | O::Conditional { .. }
                            | O::StructuralCase { .. }
                            | O::Return { .. }
                            | O::ReturnUnit { .. }
                            | O::ReturnStructural { .. }
                            | O::EstablishAccessReference { .. }
                            | O::BorrowAt { .. }
                            | O::UpgradeMutability { .. }
                            | O::EstablishReference { .. }
                            | O::ReleaseReference { .. }
                            | O::EliminateEmpty { .. }
                            | O::InvokeNoNormal { .. }
                            | O::Crash { .. }
                            | O::PrivilegeExit { .. } => None,
                        },
                        position,
                        target,
                        scalar,
                        structural,
                    ) {
                        Ok(call) => {
                            is_primary_invocation =
                                matches!(site, CallableInvocationSite::Invocation(_));
                            body.retain_invocation(site, position, Ok(call))?;
                        }
                        Err(reason) => {
                            is_primary_invocation =
                                matches!(site, CallableInvocationSite::Invocation(_));
                            body.retain_invocation(site, position, Err(reason))?;
                        }
                    }
                }
                for result in &node.definitions {
                    let definition = match &node.operation {
                        O::SelectMachine { descriptor, .. } => {
                            CallableDefinition::Constructed(*descriptor)
                        }
                        // An opened read narrows a public stored callable contract to a concrete
                        // result contract; verify the storage flow still reports that exact public
                        // contract so rewrites cannot silently widen or drop it.
                        O::PrimitiveScalarRead { storage_scalar, .. }
                            if *storage_scalar != result.scalar_type =>
                        {
                            let definition = opened_stored_callable_definition(
                                structural_types,
                                flow,
                                position,
                                result.value,
                            )?;
                            if !matches!(&definition, CallableDefinition::Stored { storage_contract: Some(public), .. }
                                if semantic_vocabulary::ScalarType::Callable(*public) == *storage_scalar)
                            {
                                return Err("opened callable read changed its stored contract");
                            }
                            definition
                        }
                        _ if is_primary_invocation => CallableDefinition::Invocation(position),
                        O::EstablishActivationClaim { .. }
                        | O::ReleaseActivationClaim { .. }
                        | O::SplitActivationClaim { .. }
                        | O::MergeActivationClaim { .. }
                        | O::EstablishNativeCodeLayout { .. }
                        | O::MachineAddress { .. }
                        | O::ActivateTaskRegister { .. }
                        | O::ReloadSegmentDescriptors { .. }
                        | O::ReadSegmentSelector { .. }
                        | O::ReadTaskRegister { .. }
                        | O::GlobalDescriptorTable { .. }
                        | O::FxState { .. }
                        | O::ObserveStorageLocation { .. }
                        | O::EstablishScalarArray { .. }
                        | O::EstablishStructuralArray { .. }
                        | O::EstablishPrimitiveLocal { .. }
                        | O::PrimitiveLocalStore { .. }
                        | O::PrimitiveScalarRead { .. }
                        | O::StructuralCaseMembership { .. }
                        | O::ByteSequenceSubslice { .. }
                        | O::ByteSequenceRead { .. }
                        | O::ByteSequencePredicate { .. }
                        | O::ByteSequenceEqual { .. }
                        | O::ByteSequenceWrite { .. }
                        | O::StructuralByteSequenceFieldByteStore { .. }
                        | O::ByteSequenceStore { .. }
                        | O::StructuralByteSequenceFieldStore { .. }
                        | O::StructuralByteViewFieldStore { .. }
                        | O::StructuralByteSequenceFieldRead { .. }
                        | O::StructuralByteSequenceFieldLength { .. }
                        | O::ByteSequenceLength { .. }
                        | O::EstablishElementView { .. }
                        | O::ElementViewLength { .. }
                        | O::ElementViewRead { .. }
                        | O::ElementViewWrite { .. }
                        | O::ElementViewSubslice { .. }
                        | O::ElementViewFixedArray { .. }
                        | O::WriteOnlyPrimitiveStore { .. }
                        | O::StructuralScalarFieldStore { .. }
                        | O::MoveStructuralField { .. }
                        | O::MoveStructuralValue { .. }
                        | O::DecomposeStructuralValue { .. }
                        | O::TransformContent { .. }
                        | O::PackedIntegerUnary { .. }
                        | O::PackedIntegerBinary { .. }
                        | O::PackedFloatUnary { .. }
                        | O::PackedFloatBinary { .. }
                        | O::PackedIntegerTernary { .. }
                        | O::PackedFloatTernary { .. }
                        | O::StructuralLeafCopy { .. }
                        | O::StoreStructuralField { .. }
                        | O::AtomicEvent { .. }
                        | O::EstablishCase { .. }
                        | O::EstablishByteSequenceConcatenation { .. }
                        | O::EstablishByteSequenceLiteral { .. }
                        | O::EstablishTrivialAffineLocal { .. }
                        | O::EstablishZeroedStructural { .. }
                        | O::EstablishStructuralLocal { .. }
                        | O::EstablishRecord { .. }
                        | O::CallStructural { .. }
                        | O::BoundaryCall { .. }
                        | O::PortWrite { .. }
                        | O::RegisterAccess { .. }
                        | O::Call { .. }
                        | O::IntegerConstant { .. }
                        | O::IeeeFloatConstant { .. }
                        | O::FloatResultPolicy { .. }
                        | O::NearestIeeeFloatFusedMultiplyAdd { .. }
                        | O::IeeeFloatCompare { .. }
                        | O::BooleanConstant { .. }
                        | O::StructuralScalarFieldRead { .. }
                        | O::BooleanNot { .. }
                        | O::BooleanEqual { .. }
                        | O::IntegerEqual { .. }
                        | O::IntegerLessThan { .. }
                        | O::IntegerLessOrEqual { .. }
                        | O::IntegerBitwiseNot { .. }
                        | O::IntegerBitOp { .. }
                        | O::IntegerWiden { .. }
                        | O::IntegerExactCast { .. }
                        | O::ScalarRepresentationView { .. }
                        | O::IntegerBitwiseAnd { .. }
                        | O::IntegerBitwiseOr { .. }
                        | O::IntegerBitwiseXor { .. }
                        | O::IntegerShift { .. }
                        | O::IntegerArithmetic { .. }
                        | O::TrappingInteger { .. }
                        | O::Jump { .. }
                        | O::Conditional { .. }
                        | O::StructuralCase { .. }
                        | O::Return { .. }
                        | O::ReturnUnit { .. }
                        | O::ReturnStructural { .. }
                        | O::EstablishAccessReference { .. }
                        | O::BorrowAt { .. }
                        | O::UpgradeMutability { .. }
                        | O::EstablishReference { .. }
                        | O::ReleaseReference { .. }
                        | O::EliminateEmpty { .. }
                        | O::InvokeNoNormal { .. }
                        | O::ExternalCompletion { .. }
                        | O::Crash { .. }
                        | O::PrivilegeExit { .. } => {
                            stored_callable_definition(flow, position, result.value)
                                .unwrap_or(CallableDefinition::Unsupported)
                        }
                    };
                    body.insert_value(result.value, result.scalar_type, definition, false)?;
                }
                for (edge, actions) in node.operation.cleanup_rosters() {
                    if body
                        .retain_cleanup_actions(edge, actions.to_vec())
                        .is_some()
                    {
                        return Err("callable cleanup has an ambiguous owning edge");
                    }
                    let successor = node
                        .successors
                        .iter()
                        .position(|successor| successor.psi_edge == edge);
                    for (ordinal, action) in actions.iter().enumerate() {
                        if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(cleanup) =
                            action
                        {
                            cleanups.push((
                                function.machine,
                                position,
                                edge,
                                successor,
                                u32::try_from(ordinal)
                                    .map_err(|_| "callable cleanup ordinal overflow")?,
                                cleanup,
                            ));
                        }
                    }
                }
                match &node.operation {
                    O::Return { value, .. } => body.scalar_returns.push(*value),
                    O::ReturnStructural { source, .. } => {
                        body.structural_returns.push((position, *source))
                    }
                    O::EstablishActivationClaim { .. }
                    | O::ReleaseActivationClaim { .. }
                    | O::SplitActivationClaim { .. }
                    | O::MergeActivationClaim { .. }
                    | O::EstablishNativeCodeLayout { .. }
                    | O::MachineAddress { .. }
                    | O::ActivateTaskRegister { .. }
                    | O::ReloadSegmentDescriptors { .. }
                    | O::ReadSegmentSelector { .. }
                    | O::ReadTaskRegister { .. }
                    | O::GlobalDescriptorTable { .. }
                    | O::FxState { .. }
                    | O::ObserveStorageLocation { .. }
                    | O::EstablishScalarArray { .. }
                    | O::EstablishStructuralArray { .. }
                    | O::EstablishPrimitiveLocal { .. }
                    | O::PrimitiveLocalStore { .. }
                    | O::PrimitiveScalarRead { .. }
                    | O::StructuralCaseMembership { .. }
                    | O::ByteSequenceSubslice { .. }
                    | O::ByteSequenceRead { .. }
                    | O::ByteSequencePredicate { .. }
                    | O::ByteSequenceEqual { .. }
                    | O::ByteSequenceWrite { .. }
                    | O::StructuralByteSequenceFieldByteStore { .. }
                    | O::ByteSequenceStore { .. }
                    | O::StructuralByteSequenceFieldStore { .. }
                    | O::StructuralByteViewFieldStore { .. }
                    | O::StructuralByteSequenceFieldRead { .. }
                    | O::StructuralByteSequenceFieldLength { .. }
                    | O::ByteSequenceLength { .. }
                    | O::EstablishElementView { .. }
                    | O::ElementViewLength { .. }
                    | O::ElementViewRead { .. }
                    | O::ElementViewWrite { .. }
                    | O::ElementViewSubslice { .. }
                    | O::ElementViewFixedArray { .. }
                    | O::WriteOnlyPrimitiveStore { .. }
                    | O::StructuralScalarFieldStore { .. }
                    | O::MoveStructuralField { .. }
                    | O::MoveStructuralValue { .. }
                    | O::DecomposeStructuralValue { .. }
                    | O::TransformContent { .. }
                    | O::PackedIntegerUnary { .. }
                    | O::PackedIntegerBinary { .. }
                    | O::PackedFloatUnary { .. }
                    | O::PackedFloatBinary { .. }
                    | O::PackedIntegerTernary { .. }
                    | O::PackedFloatTernary { .. }
                    | O::StructuralLeafCopy { .. }
                    | O::StoreStructuralField { .. }
                    | O::AtomicEvent { .. }
                    | O::EstablishCase { .. }
                    | O::EstablishByteSequenceConcatenation { .. }
                    | O::EstablishByteSequenceLiteral { .. }
                    | O::EstablishTrivialAffineLocal { .. }
                    | O::EstablishZeroedStructural { .. }
                    | O::EstablishStructuralLocal { .. }
                    | O::EstablishRecord { .. }
                    | O::CallStructural { .. }
                    | O::SelectMachine { .. }
                    | O::BoundaryCall { .. }
                    | O::PortWrite { .. }
                    | O::RegisterAccess { .. }
                    | O::Call { .. }
                    | O::IntegerConstant { .. }
                    | O::IeeeFloatConstant { .. }
                    | O::FloatResultPolicy { .. }
                    | O::NearestIeeeFloatFusedMultiplyAdd { .. }
                    | O::IeeeFloatCompare { .. }
                    | O::BooleanConstant { .. }
                    | O::StructuralScalarFieldRead { .. }
                    | O::BooleanNot { .. }
                    | O::BooleanEqual { .. }
                    | O::IntegerEqual { .. }
                    | O::IntegerLessThan { .. }
                    | O::IntegerLessOrEqual { .. }
                    | O::IntegerBitwiseNot { .. }
                    | O::IntegerBitOp { .. }
                    | O::IntegerWiden { .. }
                    | O::IntegerExactCast { .. }
                    | O::ScalarRepresentationView { .. }
                    | O::IntegerBitwiseAnd { .. }
                    | O::IntegerBitwiseOr { .. }
                    | O::IntegerBitwiseXor { .. }
                    | O::IntegerShift { .. }
                    | O::IntegerArithmetic { .. }
                    | O::TrappingInteger { .. }
                    | O::Jump { .. }
                    | O::Conditional { .. }
                    | O::StructuralCase { .. }
                    | O::ReturnUnit { .. }
                    | O::EstablishAccessReference { .. }
                    | O::BorrowAt { .. }
                    | O::UpgradeMutability { .. }
                    | O::EstablishReference { .. }
                    | O::ReleaseReference { .. }
                    | O::EliminateEmpty { .. }
                    | O::InvokeNoNormal { .. }
                    | O::ExternalCompletion { .. }
                    | O::Crash { .. }
                    | O::PrivilegeExit { .. } => {}
                }
            }
        }
        body.retain_unexposed_call_inputs(flow, catalog, |(id, index)| {
            let node = function.block(id)?.nodes.get(index as usize)?;
            let mut operands =
                crate::unit_validation::function_structure::operation_place_inputs(&node.operation);
            for edge in &node.successors {
                operands.extend(
                    edge.structural_bindings
                        .iter()
                        .map(|binding| binding.argument.place),
                );
                operands.extend(edge.cleanup_actions.iter().map(|action| action.place()));
            }
            Some(operands)
        });
        for (_, position, edge, successor, ordinal, cleanup) in cleanups {
            let site = CallableInvocationSite::CleanupAction {
                edge,
                action_ordinal: ordinal,
            };
            let call = project_owned_cleanup_invocation_indexed(
                structural_types,
                &type_index,
                flow,
                position,
                edge,
                successor,
                ordinal,
                cleanup,
            );
            match call {
                Ok(call) => {
                    body.retain_invocation(site, position, Ok(call))?;
                }
                Err(reason) => {
                    body.retain_invocation(site, position, Err(reason))?;
                }
            }
        }
        let initializers =
            (!reference_fields.is_empty()).then_some((function.machine, reference_fields));
        Ok(((function.machine, body), initializers))
    };
    // Fan out per-function projection only when both the worker budget and
    // function count justify parallel dispatch overhead.
    let projected = if worker_budget::current_workers() > 1 && functions.len() >= 2 {
        use worker_budget::prelude::*;
        let mut order: Vec<(usize, usize)> = functions
            .iter()
            .enumerate()
            .map(|(index, function)| {
                let nodes: usize = function.blocks.iter().map(|block| block.nodes.len()).sum();
                let weight = function
                    .blocks
                    .len()
                    .saturating_mul(16)
                    .saturating_add(nodes);
                (weight, index)
            })
            .collect();
        order.sort_unstable_by(|left, right| {
            right.0.cmp(&left.0).then_with(|| left.1.cmp(&right.1))
        });
        order
            .par_iter()
            .with_max_len(1)
            .map(|&(_, index)| project_one((&functions[index], &graph[index])))
            .collect::<CallableValueResult<Vec<_>>>()?
    } else {
        functions
            .iter()
            .zip(graph.iter())
            .map(project_one)
            .collect::<CallableValueResult<Vec<_>>>()?
    };
    let mut bodies = Vec::with_capacity(projected.len());
    let mut package_initializers = Vec::new();
    for (body_row, initializers) in projected {
        bodies.push(body_row);
        if let Some(row) = initializers {
            package_initializers.push(row);
        }
    }
    bodies.sort_unstable_by_key(|(id, _)| *id);
    if bodies.windows(2).any(|pair| pair[0].0 == pair[1].0) {
        return Err("callable provenance has duplicate Abstract machine identities");
    }
    if graph.len() > 1 && !graph.is_sorted_by_key(|row| row.id) {
        graph.sort_unstable_by_key(|row| row.id);
    }
    let mut program = CallableValueProgram {
        catalog,
        structural_types,
        graph,
        bodies,
    };
    package_initializers.sort_unstable_by_key(|row| row.0);
    program.refine_local_package_arguments(&package_initializers);
    Ok(program)
}

fn invocation(
    kind: &O,
) -> Option<(
    CallableInvocationTarget,
    &[semantic_vocabulary::ValueId],
    &[terminal_psi::StructuralArgument],
)> {
    match kind {
        O::Call {
            callee, arguments, ..
        } => Some((CallableInvocationTarget::Machine(*callee), arguments, &[])),
        O::CallStructural {
            callee,
            arguments,
            structural_arguments,
            ..
        } => {
            let target = match *callee {
                AbstractCallTarget::Machine(machine) => CallableInvocationTarget::Machine(machine),
                AbstractCallTarget::Callable { callee, contract } => {
                    CallableInvocationTarget::Value(callee, contract)
                }
            };
            Some((target, arguments, structural_arguments))
        }
        O::InvokeNoNormal {
            callee,
            arguments,
            structural_arguments,
            ..
        } => Some((
            CallableInvocationTarget::Machine(*callee),
            arguments,
            structural_arguments,
        )),
        O::BoundaryCall {
            arguments,
            structural_arguments,
            ..
        }
        | O::ExternalCompletion {
            arguments,
            structural_arguments,
            ..
        } => Some((
            CallableInvocationTarget::Opaque,
            arguments,
            structural_arguments,
        )),
        O::EstablishActivationClaim { .. }
        | O::ReleaseActivationClaim { .. }
        | O::SplitActivationClaim { .. }
        | O::MergeActivationClaim { .. }
        | O::EstablishNativeCodeLayout { .. }
        | O::MachineAddress { .. }
        | O::ActivateTaskRegister { .. }
        | O::ReloadSegmentDescriptors { .. }
        | O::ReadSegmentSelector { .. }
        | O::ReadTaskRegister { .. }
        | O::GlobalDescriptorTable { .. }
        | O::FxState { .. }
        | O::ObserveStorageLocation { .. }
        | O::EstablishScalarArray { .. }
        | O::EstablishStructuralArray { .. }
        | O::EstablishPrimitiveLocal { .. }
        | O::PrimitiveLocalStore { .. }
        | O::PrimitiveScalarRead { .. }
        | O::StructuralCaseMembership { .. }
        | O::ByteSequenceSubslice { .. }
        | O::ByteSequenceRead { .. }
        | O::ByteSequencePredicate { .. }
        | O::ByteSequenceEqual { .. }
        | O::ByteSequenceWrite { .. }
        | O::StructuralByteSequenceFieldByteStore { .. }
        | O::ByteSequenceStore { .. }
        | O::StructuralByteSequenceFieldStore { .. }
        | O::StructuralByteViewFieldStore { .. }
        | O::StructuralByteSequenceFieldRead { .. }
        | O::StructuralByteSequenceFieldLength { .. }
        | O::ByteSequenceLength { .. }
        | O::EstablishElementView { .. }
        | O::ElementViewLength { .. }
        | O::ElementViewRead { .. }
        | O::ElementViewWrite { .. }
        | O::ElementViewSubslice { .. }
        | O::ElementViewFixedArray { .. }
        | O::WriteOnlyPrimitiveStore { .. }
        | O::StructuralScalarFieldStore { .. }
        | O::MoveStructuralField { .. }
        | O::MoveStructuralValue { .. }
        | O::DecomposeStructuralValue { .. }
        | O::TransformContent { .. }
        | O::PackedIntegerUnary { .. }
        | O::PackedIntegerBinary { .. }
        | O::PackedFloatUnary { .. }
        | O::PackedFloatBinary { .. }
        | O::PackedIntegerTernary { .. }
        | O::PackedFloatTernary { .. }
        | O::StructuralLeafCopy { .. }
        | O::StoreStructuralField { .. }
        | O::AtomicEvent { .. }
        | O::EstablishCase { .. }
        | O::EstablishByteSequenceConcatenation { .. }
        | O::EstablishByteSequenceLiteral { .. }
        | O::EstablishTrivialAffineLocal { .. }
        | O::EstablishZeroedStructural { .. }
        | O::EstablishStructuralLocal { .. }
        | O::EstablishRecord { .. }
        | O::SelectMachine { .. }
        | O::PortWrite { .. }
        | O::RegisterAccess { .. }
        | O::IntegerConstant { .. }
        | O::IeeeFloatConstant { .. }
        | O::FloatResultPolicy { .. }
        | O::NearestIeeeFloatFusedMultiplyAdd { .. }
        | O::IeeeFloatCompare { .. }
        | O::BooleanConstant { .. }
        | O::StructuralScalarFieldRead { .. }
        | O::BooleanNot { .. }
        | O::BooleanEqual { .. }
        | O::IntegerEqual { .. }
        | O::IntegerLessThan { .. }
        | O::IntegerLessOrEqual { .. }
        | O::IntegerBitwiseNot { .. }
        | O::IntegerBitOp { .. }
        | O::IntegerWiden { .. }
        | O::IntegerExactCast { .. }
        | O::ScalarRepresentationView { .. }
        | O::IntegerBitwiseAnd { .. }
        | O::IntegerBitwiseOr { .. }
        | O::IntegerBitwiseXor { .. }
        | O::IntegerShift { .. }
        | O::IntegerArithmetic { .. }
        | O::TrappingInteger { .. }
        | O::Jump { .. }
        | O::Conditional { .. }
        | O::StructuralCase { .. }
        | O::Return { .. }
        | O::ReturnUnit { .. }
        | O::ReturnStructural { .. }
        | O::EstablishAccessReference { .. }
        | O::BorrowAt { .. }
        | O::UpgradeMutability { .. }
        | O::EstablishReference { .. }
        | O::ReleaseReference { .. }
        | O::EliminateEmpty { .. }
        | O::Crash { .. }
        | O::PrivilegeExit { .. } => None,
    }
}

#[cfg(test)]
mod tests;
